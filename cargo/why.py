#!/usr/bin/env python3
# why.py EXPAND_DIR PATTERN: show the source line of each crate's first failure whose message matches PATTERN
import json, os, re, sys
exp, pat = sys.argv[1], sys.argv[2]
n = int(sys.argv[3]) if len(sys.argv) > 3 else 20
res = json.load(open(os.path.join(os.path.dirname(exp.rstrip("/")), os.path.basename(exp.rstrip("/")) + "-probe.json")))
for k, r in res.items():
    if r["stage"] != "lowered" and re.search(pat, r["msg"]):
        m = re.search(r"\(line (\d+)\)", r["msg"])
        line = ""
        if m:
            ls = open(os.path.join(exp, k + ".rs"), errors="replace").read().split("\n")
            line = ls[int(m.group(1)) - 1].strip()[:200]
        print("%-28s %s\n      %s" % (r["name"], r["msg"][:150], line))
        n -= 1
        if n == 0:
            break
