#!/usr/bin/env python3
# errs.py PROBE_JSON [REGEX] [N]: the raw error messages matching REGEX, most frequent first (counted per crate)
import collections, json, re, sys
res = json.load(open(sys.argv[1]))
pat = sys.argv[2] if len(sys.argv) > 2 else "."
n = int(sys.argv[3]) if len(sys.argv) > 3 else 30
c = collections.Counter(); ex = {}
for k, r in res.items():
    for e in set(re.sub(r"^(error: )?in (fn|const|static) [^ ]*?: ", "", re.sub(r" at byte \d+.*", "", e)) for e in r["errors"]):
        if re.search(pat, e):
            c[e] += 1; ex.setdefault(e, r["name"])
for e, k in c.most_common(n):
    print("%4d  %-90s %s" % (k, e[:90], ex[e]))
