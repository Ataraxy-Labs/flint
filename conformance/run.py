#!/usr/bin/env python3
"""Run rustc's own run-pass UI tests through flint and compare against rustc.
run.py LIST_FILE [-j N] [--limit N]   -> results.json + a summary of failure causes."""
import json, os, re, subprocess, sys, tempfile, concurrent.futures as cf, collections, hashlib
HERE = os.path.dirname(os.path.abspath(__file__))
FLINT = os.environ.get("FLINT") or os.path.join(os.path.dirname(HERE), "target/release/flint")
CACHE = os.path.join(HERE, "rustc_cache.json")
args = sys.argv[1:]
lst = args[0]
jobs = int(args[args.index("-j") + 1]) if "-j" in args else 8
limit = int(args[args.index("--limit") + 1]) if "--limit" in args else None
files = [l.strip() for l in open(lst) if l.strip()][:limit]
root = os.path.dirname(lst) if os.path.isabs(files[0]) else "/private/tmp/claude-501/-Users-rohansharma/860c0df6-b728-4eb5-9216-d76b768ca9c7/scratchpad/rustsrc"
rcache = json.load(open(CACHE)) if os.path.exists(CACHE) else {}

def run(cmd, cwd, timeout=10):
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, timeout=timeout)
        return p.returncode, p.stdout.decode("utf8", "replace"), p.stderr.decode("utf8", "replace")
    except subprocess.TimeoutExpired:
        return "timeout", "", ""

def edition(src):
    m = re.search(r"^//@ *edition: *(\d+)", src, re.M)
    return m.group(1) if m else "2015"

def one(rel):
    path = os.path.join(root, rel)
    src = open(path, encoding="utf8", errors="replace").read()
    key = hashlib.sha1(src.encode()).hexdigest()
    with tempfile.TemporaryDirectory() as d:
        if key in rcache:
            ref = rcache[key]
        else:
            rc, _, err = run(["rustc", "--edition", edition(src), "-O", "-A", "warnings", "-o", "r", path], d, 60)
            if rc != 0:
                ref = {"skip": "rustc rejects: " + (err.strip().splitlines() or ["?"])[0][:120]}
            else:
                code, out, _ = run(["./r"], d)
                ref = {"code": code, "out": out}
        if "skip" in ref:
            return rel, key, ref, {"status": "skip"}
        rc, _, err = run([FLINT, "build", path, "-o", "f", "--cache", os.path.join(HERE, "cache")], d, 120)
        if rc != 0:
            msg = err.strip().splitlines()
            first = msg[0] if msg else "?"
            kind = "cc" if "internal error" in first else "compile"
            return rel, key, ref, {"status": kind, "msg": first[:300], "detail": "\n".join(msg[1:4])[:300]}
        code, out, _ = run(["./f"], d)
        if code == "timeout":
            return rel, key, ref, {"status": "timeout"}
        if code == ref["code"] and out == ref["out"]:
            return rel, key, ref, {"status": "pass"}
        return rel, key, ref, {"status": "diff", "msg": f"exit {code} vs {ref['code']}", "detail": out[:200]}

results = {}
with cf.ThreadPoolExecutor(jobs) as ex:
    for n, (rel, key, ref, res) in enumerate(ex.map(one, files)):
        rcache[key] = ref
        results[rel] = res
        if n % 200 == 0:
            print(f"  {n}/{len(files)}", flush=True)
json.dump(rcache, open(CACHE, "w"))
json.dump(results, open(os.path.join(HERE, "results.json"), "w"), indent=1)
c = collections.Counter(r["status"] for r in results.values())
ran = len(results) - c["skip"]
print(f"\n== {len(results)} tests, {c['skip']} skipped (rustc itself rejects them as written)")
print(f"== flint passes {c['pass']} / {ran} = {100 * c['pass'] / max(ran, 1):.1f}%   compile errors {c['compile']}  C-backend errors {c['cc']}  wrong output {c['diff']}  timeouts {c['timeout']}")
# group compile errors by their message shape
def shape(m):
    m = re.sub(r"`[^`]*`", "`_`", m)
    m = re.sub(r"at byte \d+.*", "", m)
    m = re.sub(r"\(line \d+\)", "", m)
    m = re.sub(r"in fn [^:]+:", "", m)
    m = re.sub(r"found [A-Za-z]+\(.*?\)", "found X", m)
    m = re.sub(r"\d+", "N", m)
    return m.strip()[:110]
g = collections.Counter(shape(r["msg"]) for r in results.values() if r["status"] in ("compile", "cc"))
print("\n== top failure causes:")
for m, k in g.most_common(40):
    print(f"  {k:4d}  {m}")
