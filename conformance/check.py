#!/usr/bin/env python3
"""check.py FILE...: compile each rustc UI test with flint, run it, and compare exit code and stdout with rustc's
recorded result (rustc_cache.json, keyed by the source's sha1). Exits 1 if any test differs. Used by .land/tests."""
import hashlib, json, os, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
FLINT = os.environ.get("FLINT") or os.path.join(os.path.dirname(HERE), "target/release/flint")
CACHE = json.load(open(os.path.join(HERE, "rustc_cache.json")))


def run(cmd, cwd, timeout):
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, timeout=timeout)
        return p.returncode, p.stdout.decode("utf8", "replace"), p.stderr.decode("utf8", "replace")
    except subprocess.TimeoutExpired:
        return "timeout", "", ""


def check(path):
    src = open(path, encoding="utf8", errors="replace").read()
    ref = CACHE.get(hashlib.sha1(src.encode()).hexdigest())
    if ref is None or "skip" in ref:
        return "SKIP"  # an auxiliary file another test includes (a module, an include! target), not a test itself
    with tempfile.TemporaryDirectory() as d:
        # the test's own edition directive (`//@ edition: 2024`), as compiletest passes it to rustc
        ed = re.search(r"^//@ *edition: *(\d+)", src, re.M)
        edition = ["--edition", ed.group(1)] if ed else []
        rc, _, err = run([FLINT, "build", os.path.abspath(path), "-o", "f", "--cache", os.path.join(d, "c")] + edition, d, 120)
        if rc != 0:
            return "flint failed to compile: " + "\n".join(err.strip().splitlines()[:4])
        code, out, _ = run(["./f"], d, 30)
        if code == "timeout":
            return "timed out"
        if code != ref["code"] or out != ref["out"]:
            return f"exit {code} vs rustc {ref['code']}; stdout {'matches' if out == ref['out'] else 'differs'}"
    return None


bad = 0
for f in sys.argv[1:]:
    why = check(f)
    if why == "SKIP":
        print(f"SKIP {f}: auxiliary file, not a test")
    elif why:
        bad += 1
        print(f"FAIL {f}: {why}")
    else:
        print(f"PASS {f}")
sys.exit(1 if bad else 0)
