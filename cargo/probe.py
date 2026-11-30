#!/usr/bin/env python3
# probe.py EXPAND_DIR ROOT_BIN_NAME: run `flint check` on every crate in the root binary's build (standalone,
# from rustc's macro-expanded source) and tally how far each gets and why it stops.
#   stages: parse-fail | globals-fail (parsed, but item signatures/types did not resolve) | lowered (all
#   concrete functions type-checked and lowered to C) | partial (some functions failed to lower)
import collections, concurrent.futures as cf, json, os, re, subprocess, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import crates as C
FLINT = os.environ.get("FLINT") or os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "target/release/flint")

def bundle(cr, k, outdir):
    # the crate and everything it depends on, linked into one flat program
    order = C.closure(cr, k)
    g = os.path.join(outdir, k + ".graph")
    C.write_graph(cr, order, g)
    out = os.path.join(outdir, k + ".bundle.rs")
    r = subprocess.run([FLINT, "link", g, "-o", out], capture_output=True, text=True)
    return out if r.returncode == 0 else None

def crate_of_line(path, line):
    # which crate's section of a bundle a line is in
    name = None
    with open(path, errors="replace") as f:
        for n, l in enumerate(f, 1):
            if l.startswith("// ---- crate "):
                name = l.split()[3]
            if n >= line:
                break
    return name

def run_check(path, name, edition):
    t = time.time()
    r = subprocess.run(["perl", "-e", "alarm 120; exec @ARGV", FLINT, "check", path, "--crate-name", name, "--edition", edition, "--cache", "/tmp/flint-probe-cache"], capture_output=True, text=True, errors="replace")
    err = r.stderr
    out = {"secs": round(time.time() - t, 2), "errors": [], "ok": 0, "failed": 0}
    m = re.search(r"flint-check: lowered (\d+) fns, (\d+) failed", err)
    out["errors"] = [l[len("flint-check: error: "):] for l in err.splitlines() if l.startswith("flint-check: error: ")]
    if m:
        out["ok"], out["failed"] = int(m.group(1)), int(m.group(2))
        out["stage"] = "lowered" if out["failed"] == 0 and not out["errors"] else "partial"
    else:
        out["stage"] = "globals-fail" if "flint-check: parsed" in err else "parse-fail"
        msg = next((l for l in err.splitlines() if l.startswith("error") or "panicked" in l or "overflow" in l), None)
        if msg is None:
            msg = "killed (timeout)" if r.returncode in (142, -14) else (err.strip().splitlines() or ["exit %d" % r.returncode])[-1]
        out["errors"].append(msg)
    return out

def norm(msg):
    m = re.sub(r"\(line \d+\)", "", msg)
    m = re.sub(r"at byte \d+", "", m)
    m = re.sub(r"^(error: )?in fn [^ ]*?: ", "", m)
    m = re.sub(r"^(error: )?in (const|static) [^ ]*?: ", "", m)
    found = re.search(r"\(found .*\)$", m)
    m = re.sub(r"\(found .*\)$", "", m)
    m = re.sub(r"`[^`]*`", "`X`", m)
    m = re.sub(r"\"[^\"]*\"", '"X"', m)
    m = re.sub(r"\b(unknown type|unknown struct|on|type|for) [A-Za-z_][\w:<>, &\[\]()]*", r"\1 T", m)
    m = re.sub(r"\d+", "N", m)
    if found:
        m += re.sub(r'"[^"]*"', lambda x: x.group(0) if len(x.group(0)) < 6 else '"X"', found.group(0))
    return m.strip()[:120]

def main():
    exp, root = sys.argv[1], sys.argv[2]
    cr = C.load(exp)
    roots = [k for k, m in cr.items() if m["name"] == root and "bin" in m["types"]]
    order = C.closure(cr, roots[0])
    if os.environ.get("ONLY"):
        order = [k for k in order if re.search(os.environ["ONLY"], cr[k]["name"])]
    res = {}
    t0 = time.time()
    bdir = exp.rstrip("/") + "-bundles"
    os.makedirs(bdir, exist_ok=True)
    def one(k):
        if not os.environ.get("BUNDLE"):
            return run_check(cr[k]["rs"], cr[k]["name"], cr[k]["edition"])
        b = bundle(cr, k, bdir)
        if b is None:
            return {"stage": "link-fail", "errors": ["link failed"], "ok": 0, "failed": 0}
        r = run_check(b, cr[k]["name"], cr[k]["edition"])
        m = re.search(r"\(line (\d+)\)", r["errors"][0]) if r["errors"] else None
        r["in_crate"] = crate_of_line(b, int(m.group(1))) if m else None
        return r
    with cf.ThreadPoolExecutor(int(os.environ.get("J", "6"))) as ex:
        futs = {ex.submit(one, k): k for k in order}
        for f in cf.as_completed(futs):
            res[futs[f]] = f.result()
    stages = collections.Counter(r["stage"] for r in res.values())
    ok = sum(r["ok"] for r in res.values())
    bad = sum(r["failed"] for r in res.values())
    print("crates: %d  %s  | functions lowered %d, failed %d | %.0fs" % (len(order), dict(stages), ok, bad, time.time() - t0))
    first = collections.Counter(norm(r["errors"][0]) for r in res.values() if r["errors"])
    allc = collections.Counter()
    for r in res.values():
        for c in set(norm(e) for e in r["errors"]):
            allc[c] += 1
    print("-- first failure per crate (crates):")
    for c, n in first.most_common(int(os.environ.get("TOP", "15"))):
        print("%4d  %s" % (n, c))
    print("-- any failure (crates affected):")
    for c, n in allc.most_common(int(os.environ.get("TOP", "15"))):
        print("%4d  %s" % (n, c))
    if os.environ.get("BUNDLE"):
        own = sum(1 for k, r in res.items() if r.get("in_crate") and r["in_crate"] != cr[k]["name"])
        print("-- bundled: %d crates stop on a failure inside one of their dependencies" % own)
    json.dump({k: dict(r, name=cr[k]["name"]) for k, r in res.items()}, open(exp.rstrip("/") + ("-bprobe.json" if os.environ.get("BUNDLE") else "-probe.json"), "w"), indent=1)

main()
