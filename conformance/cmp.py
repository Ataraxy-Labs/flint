#!/usr/bin/env python3
"""cmp.py BASE.txt NEW.txt: pass counts and every test that passed in BASE but not in NEW (or the reverse)."""
import sys
def load(p):
    r = {}
    for l in open(p):
        parts = l.split(" ", 1)
        if len(parts) == 2:
            r[parts[1].split(":")[0].strip().split("conformance/")[-1]] = parts[0]
    return r
a, b = load(sys.argv[1]), load(sys.argv[2])
print("base", sum(v == "PASS" for v in a.values()), "new", sum(v == "PASS" for v in b.values()))
for k in sorted(a):
    if a[k] == "PASS" and b.get(k) != "PASS": print("NEWLY FAILING", k)
for k in sorted(b):
    if b[k] == "PASS" and a.get(k) != "PASS": print("newly passing", k)
