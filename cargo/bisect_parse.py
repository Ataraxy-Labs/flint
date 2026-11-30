#!/usr/bin/env python3
# bisect_parse.py BUNDLE TARGET_LINE: find a small set of top-level items before TARGET_LINE that, kept with
# the item at TARGET_LINE, still make flint's parse fail there (debugging aid for context-dependent parse errors)
import os, re, subprocess, sys
src, target = sys.argv[1], int(sys.argv[2])
lines = open(src, errors="replace").read().split("\n")
FLINT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "target/release/flint")
starts = [i for i, l in enumerate(lines) if l and not l[0].isspace() and not l.startswith("}")]
ti = max(i for i in starts if i <= target - 1)
end = min([i for i in starts if i > ti] + [len(lines)])
item = lines[ti:end]
before = [(s, min([x for x in starts if x > s] + [len(lines)])) for s in starts if s < ti]
def fails(keep):
    text = []
    for s, e in keep:
        text += lines[s:e]
    text += item
    open("/tmp/bis.rs", "w").write("\n".join(text) + "\n")
    r = subprocess.run([FLINT, "check", "/tmp/bis.rs"], capture_output=True, text=True)
    return "expected" in r.stderr and "flint-check: parsed" not in r.stderr
if not fails([]):
    keep = before
    n = 2
    while len(keep) > 1:
        chunk = max(1, len(keep) // n)
        reduced = False
        for k in range(0, len(keep), chunk):
            cand = keep[:k] + keep[k + chunk:]
            if fails(cand):
                keep, reduced = cand, True
                n = max(n - 1, 2)
                break
        if not reduced:
            if chunk == 1:
                break
            n = min(len(keep), n * 2)
    print("needed items:")
    for s, e in keep:
        print("".join(lines[s:min(e, s + 3)])[:300])
else:
    print("fails alone")
fails([] if fails([]) else keep)
print(open("/tmp/bis.rs").read()[:3000])
