#!/usr/bin/env python3
# blockers.py EXPAND_DIR ROOT: the crates whose own code fails (bundled probe), ranked by how many crates of the
# root's build depend on them (fixing a crate low in the graph unblocks everything above it)
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import crates as C
exp, root = sys.argv[1], sys.argv[2]
cr = C.load(exp)
res = json.load(open(exp.rstrip("/") + "-bprobe.json"))
r = [k for k, m in cr.items() if m["name"] == root and "bin" in m["types"]][0]
order = C.closure(cr, r)
deps = {k: set(C.closure(cr, k)) for k in order}
own = {k for k in order if res.get(k, {}).get("stage") not in ("lowered",) and res.get(k, {}).get("in_crate") in (None, cr[k]["name"])}
rows = []
for k in own:
    users = sum(1 for u in order if k in deps[u])
    e = (res.get(k, {}).get("errors") or ["?"])[0]
    rows.append((users, cr[k]["name"], res.get(k, {}).get("stage"), e[:110]))
for row in sorted(rows, reverse=True)[:int(os.environ.get("TOP", "40"))]:
    print("%4d  %-22s %-12s %s" % row)
