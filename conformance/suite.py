#!/usr/bin/env python3
"""suite.py FLINT_BIN OUT.txt [-j N] [files...]: check.py over every conformance test in parallel, one line per test."""
import glob, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
binp, out = sys.argv[1], sys.argv[2]
rest = sys.argv[3:]
j = 32
if rest[:1] == ["-j"]:
    j = int(rest[1]); rest = rest[2:]
here = os.path.dirname(os.path.abspath(__file__))
files = rest or sorted(glob.glob(here + "/ui/**/*.rs", recursive=True))
def one(f):
    p = subprocess.run(["python3", here + "/check.py", f], capture_output=True, env=dict(os.environ, FLINT=binp))
    line = p.stdout.decode(errors="replace").strip().splitlines()
    return line[0] if line else "FAIL " + f + ": no output"
with ThreadPoolExecutor(j) as ex:
    res = list(ex.map(one, files))
open(out, "w").write("\n".join(res) + "\n")
print(sum(r.startswith("PASS") for r in res), "passed of", sum(not r.startswith("SKIP") for r in res))
