#!/usr/bin/env python3
"""flint cargo build [--release | --profile P] [-j N] [--bin NAME] [--no-race] [--both] [--verify ARGS] [--json FILE]

Builds a cargo workspace's binaries with flint, racing plain cargo, so it is never slower than cargo:

  cargo side   `cargo build` exactly as the user would run it (its own target dir, untouched).
  flint side   1. `cargo check` with expand-wrapper.py as RUSTC_WRAPPER (target/flint/check): build scripts run,
                  proc macros run, and every crate's fully macro-expanded source is saved
                  (target/flint/expand). Cargo only re-runs rustc for crates whose inputs changed and their
                  dependents, so only those are re-expanded.
               2. per binary: its crate closure -> `flint link` (one flat program, names resolved and made
                  unique) -> `flint build` (per-function lowering cache + per-chunk object cache) with the
                  native libraries build scripts produced.

The first side to produce a binary wins; flint's binary only counts if every step succeeded (any crate flint
cannot compile makes the flint side fail, and cargo's binary is the result). Both sides' wall time and peak
memory (max RSS of each step) are reported. The losing side is stopped as soon as a winner exists, unless
--both is given. --verify ARGS waits for both sides, runs both binaries with ARGS and compares exit code and
stdout. --no-race runs the flint side alone and cargo only if flint fails.
"""
import json, os, re, shlex, shutil, signal, subprocess, sys, threading, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import crates as C  # noqa: E402

FLINT = os.environ.get("FLINT") or os.path.join(os.path.dirname(HERE), "target/release/flint")


def run_measured(cmd, log, env=None, cwd=None, stop=None):
    """run cmd, its output to log; (exit code, wall seconds, max RSS bytes of the process tree)"""
    t = time.time()
    env = dict(env if env is not None else os.environ)
    for k in ("CARGO_MAKEFLAGS", "MAKEFLAGS", "MFLAGS"):
        env.pop(k, None)  # a jobserver inherited from an outer make/cargo is not ours to use
    with open(log, "ab") as f:
        f.write(("$ " + " ".join(shlex.quote(c) for c in cmd) + "\n").encode())
        f.flush()
        p = subprocess.Popen(cmd, stdout=f, stderr=subprocess.STDOUT, env=env, cwd=cwd, start_new_session=True)
        if stop is not None:
            stop.append(p)
        _, status, ru = os.wait4(p.pid, 0)
    code = os.waitstatus_to_exitcode(status)
    # macOS reports ru_maxrss in bytes, Linux in KiB
    rss = ru.ru_maxrss if sys.platform == "darwin" else ru.ru_maxrss * 1024
    return code, time.time() - t, rss


def native_link_args(cr, order):
    """the -L / -l flags the crates' build scripts asked for, as linker flags"""
    out, seen = [], set()
    for k in order:
        a = cr[k]["args"]
        for i, x in enumerate(a):
            v = None
            if x in ("-L", "-l") and i + 1 < len(a):
                v = (x, a[i + 1])
            elif x.startswith("-L") and len(x) > 2:
                v = ("-L", x[2:])
            elif x.startswith("-l") and len(x) > 2:
                v = ("-l", x[2:])
            if not v:
                continue
            flag, val = v
            kind, _, name = val.rpartition("=")
            kind = kind.split(":")[0]
            if flag == "-L":
                if kind in ("", "native", "all", "dependency") and kind != "dependency":
                    f = ["-L" + name]
                elif kind == "framework":
                    f = ["-F" + name]
                else:
                    continue
            else:
                f = ["-framework", name] if kind == "framework" else ["-l" + name]
            key = " ".join(f)
            if key not in seen:
                seen.add(key)
                out.extend(f)
    return out


def workspace_bins(cr, ws, only=None):
    """the newest expansion of each binary crate whose source is inside the workspace"""
    best = {}
    for k, m in cr.items():
        if "bin" not in m["types"] or m["build_script"]:
            continue
        if not os.path.abspath(m["src"]).startswith(ws + os.sep):
            continue
        if only and m["name"] != only.replace("-", "_"):
            continue
        mt = os.path.getmtime(os.path.join(os.path.dirname(m["rs"]), k + ".json"))
        if m["name"] not in best or mt > best[m["name"]][0]:
            best[m["name"]] = (mt, k)
    return {n: k for n, (_, k) in best.items()}


def flint_side(o, res, stop):
    log = o["log_flint"]
    tgt = o["target"]
    exp = os.path.join(tgt, "flint", "expand")
    steps = res["steps"] = []
    env = dict(os.environ, RUSTC_WRAPPER=os.path.join(HERE, "expand-wrapper.py"), FLINT_EXPAND_DIR=exp, CARGO_TARGET_DIR=os.path.join(tgt, "flint", "check"))
    env.pop("RUSTC_WORKSPACE_WRAPPER", None)
    cmd = ["cargo", "check", "-j", str(o["jobs"])] + o["profile_args"] + o["cargo_args"]
    code, secs, rss = run_measured(cmd, log, env=env, cwd=o["ws"], stop=stop)
    steps.append(("expand (cargo check + -Zunpretty=expanded)", secs, rss, code))
    if code != 0:
        res["error"] = "cargo check failed"
        return
    cr = C.load(exp)
    bins = workspace_bins(cr, o["ws"], o.get("bin"))
    if not bins:
        res["error"] = "no binary crates found"
        return
    outdir = os.path.join(tgt, "flint", o["profile"])
    os.makedirs(outdir, exist_ok=True)
    res["bins"] = {}
    for name, k in sorted(bins.items()):
        order = C.closure(cr, k)
        bad = [cr[x]["name"] for x in order if not cr[x]["expand_ok"]]
        if bad:
            res["error"] = "rustc could not expand: " + ", ".join(bad)
            return
        g = os.path.join(outdir, name + ".graph")
        C.write_graph(cr, order, g)
        bundle = os.path.join(outdir, name + ".bundle.rs")
        code, secs, rss = run_measured([FLINT, "link", g, "-o", bundle], log, stop=stop)
        steps.append(("link %s (%d crates)" % (name, len(order)), secs, rss, code))
        if code != 0:
            res["error"] = "flint link failed for " + name
            return
        exe_name = cr[k]["name"]
        out = os.path.join(outdir, exe_name)
        ed = cr[k]["edition"]
        cmd = [FLINT, "build", bundle, "-o", out, "-O2" if o["profile"] != "dev" else "-O0", "-j", str(o["jobs"]), "--edition", ed, "--crate-name", exe_name, "--cache", os.path.join(tgt, "flint", "cache")]
        for a in native_link_args(cr, order):
            cmd += ["--link-arg", a]
        code, secs, rss = run_measured(cmd, log, stop=stop)
        steps.append(("flint build %s" % name, secs, rss, code))
        if code != 0:
            res["error"] = "flint build failed for %s: %s" % (name, last_error(log))
            return
        res["bins"][name] = out
    res["ok"] = True


def last_error(log):
    try:
        lines = open(log, errors="replace").read().splitlines()
    except OSError:
        return "?"
    errs = [l for l in lines if l.startswith("error") or "error:" in l]
    return (errs[-1] if errs else (lines[-1] if lines else "?"))[:300]


def cargo_side(o, res, stop):
    cmd = ["cargo", "build", "-j", str(o["jobs"])] + o["profile_args"] + o["cargo_args"]
    code, secs, rss = run_measured(cmd, o["log_cargo"], cwd=o["ws"], stop=stop)
    res["steps"] = [("cargo build", secs, rss, code)]
    res["ok"] = code == 0
    if not res["ok"]:
        res["error"] = "cargo build failed"


def main():
    a = sys.argv[1:]
    if a[:1] == ["build"]:
        a = a[1:]
    o = {"jobs": 8, "profile": "dev", "profile_args": [], "cargo_args": [], "race": True, "verify": None, "json": None, "both": False}
    i = 0
    while i < len(a):
        x = a[i]
        if x == "--release":
            o["profile"], o["profile_args"] = "release", ["--release"]
        elif x == "--profile":
            o["profile"], o["profile_args"] = a[i + 1], ["--profile", a[i + 1]]
            i += 1
        elif x == "-j":
            o["jobs"] = int(a[i + 1])
            i += 1
        elif x == "--bin":
            o["bin"] = a[i + 1]
            i += 1
        elif x == "--both":
            o["both"] = True
        elif x == "--no-race":
            o["race"] = False
        elif x == "--verify":
            o["verify"] = a[i + 1]
            i += 1
        elif x == "--json":
            o["json"] = a[i + 1]
            i += 1
        else:
            o["cargo_args"].append(x)
        i += 1
    o["ws"] = os.path.abspath(os.getcwd())
    o["target"] = os.path.abspath(os.environ.get("CARGO_TARGET_DIR", os.path.join(o["ws"], "target")))
    os.makedirs(os.path.join(o["target"], "flint"), exist_ok=True)
    o["log_flint"] = os.path.join(o["target"], "flint", "flint-side.log")
    o["log_cargo"] = os.path.join(o["target"], "flint", "cargo-side.log")
    for l in (o["log_flint"], o["log_cargo"]):
        open(l, "w").close()
    t0 = time.time()
    fres, cres = {"ok": False}, {"ok": False}
    stops = {"flint": [], "cargo": []}
    done = []
    lock = threading.Lock()

    def wrap(side, fn, r):
        try:
            fn(o, r, stops[side])
        except Exception as e:  # a broken flint side must never break the build
            r["ok"] = False
            r["error"] = "internal: %r" % (e,)
        r["wall"] = time.time() - t0
        with lock:
            done.append(side)

    th = [threading.Thread(target=wrap, args=("flint", flint_side, fres))]
    if o["race"]:
        th.append(threading.Thread(target=wrap, args=("cargo", cargo_side, cres)))
    for t in th:
        t.start()
    # the first side with a binary wins; the other is stopped unless both are wanted (--both / --verify)
    while any(t.is_alive() for t in th):
        time.sleep(0.05)
        with lock:
            first_ok = next((s for s in done if (fres if s == "flint" else cres)["ok"]), None)
        if first_ok and not o["both"] and not o["verify"]:
            loser = "cargo" if first_ok == "flint" else "flint"
            for p in stops[loser]:
                try:
                    os.killpg(p.pid, signal.SIGTERM)
                except OSError:
                    pass
            (cres if loser == "cargo" else fres).setdefault("error", "stopped: the other side finished first")
            break
    for t in th:
        t.join()
    if not o["race"] and not fres["ok"]:
        # no race: cargo only after flint failed
        wrap("cargo", cargo_side, cres)
    winner = None
    for side in done:
        r = fres if side == "flint" else cres
        if r["ok"]:
            winner = side
            break
    report(o, fres, cres, winner, time.time() - t0)
    if o["verify"] and fres.get("ok") and cres.get("ok"):
        verify(o, fres)
    sys.exit(0 if winner else 1)


def mb(b):
    return "%.0f MB" % (b / 1e6)


def report(o, fres, cres, winner, total):
    print("flint cargo build (%s profile)" % o["profile"])
    for side, r in (("flint", fres), ("cargo", cres)):
        if not r.get("steps"):
            continue
        status = "ok" if r.get("ok") else "FAILED: " + r.get("error", "?")
        peak = max((s[2] for s in r["steps"]), default=0)
        print("  %-5s %6.1fs  peak %s  %s" % (side, r.get("wall", 0), mb(peak), status))
        for name, secs, rss, code in r["steps"]:
            print("        %-52s %6.1fs  %8s  exit %d" % (name, secs, mb(rss), code))
    if winner == "flint":
        print("winner: flint ->", ", ".join(fres["bins"].values()))
    elif winner == "cargo":
        print("winner: cargo ->", os.path.join(o["target"], "release" if o["profile"] == "release" else ("debug" if o["profile"] == "dev" else o["profile"])))
    else:
        print("both sides failed")
    if o["json"]:
        json.dump({"flint": fres, "cargo": cres, "winner": winner, "total": total}, open(o["json"], "w"), indent=1)


def verify(o, fres):
    pdir = "release" if o["profile"] == "release" else ("debug" if o["profile"] == "dev" else o["profile"])
    for name, fexe in fres["bins"].items():
        cexe = os.path.join(o["target"], pdir, os.path.basename(fexe))
        args = shlex.split(o["verify"])
        rf = subprocess.run([fexe] + args, capture_output=True, cwd=o["ws"])
        rc = subprocess.run([cexe] + args, capture_output=True, cwd=o["ws"])
        same = rf.returncode == rc.returncode and rf.stdout == rc.stdout
        print("verify %s %s: %s" % (name, o["verify"], "same output as cargo's binary" if same else "DIFFERENT from cargo's binary"))


if __name__ == "__main__":
    main()
