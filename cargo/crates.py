# crates.py: read the expansion dir written by expand-wrapper.py and build the crate graph
import glob, json, os, re

def opt_all(args, name):
    out = []
    for i, a in enumerate(args):
        if a == name and i + 1 < len(args):
            out.append(args[i + 1])
        elif a.startswith(name + "="):
            out.append(a[len(name) + 1:])
    return out

def load(exp_dir):
    crates = {}
    for f in glob.glob(os.path.join(exp_dir, "*.json")):
        m = json.load(open(f))
        if "args" not in m:
            continue
        a = m["args"]
        m["types"] = opt_all(a, "--crate-type") or ["lib"]
        m["edition"] = (opt_all(a, "--edition") or ["2015"])[0]
        m["cfgs"] = opt_all(a, "--cfg")
        m["externs"] = []  # (alias, dep key)
        for e in opt_all(a, "--extern"):
            if "=" not in e:
                continue  # `--extern proc_macro`
            alias, path = e.split("=", 1)
            base = os.path.basename(path)
            mm = re.match(r"lib(.+?)\.(rlib|rmeta|dylib|so)$", base)
            if mm:
                m["externs"].append((alias, mm.group(1)))
        m["build_script"] = m["name"].startswith("build_script_")
        m["rs"] = os.path.join(exp_dir, m["key"] + ".rs")
        crates[m["key"]] = m
    return crates

def closure(crates, root):
    seen, order = set(), []
    def go(k):
        if k in seen or k not in crates:
            return
        seen.add(k)
        for _, d in crates[k]["externs"]:
            if "proc-macro" not in crates.get(d, {}).get("types", []):
                go(d)
        order.append(k)  # dependencies first
    go(root)
    return order

def write_graph(crates, order, path):
    # the `flint link` input: crates in dependency order, each with its extern edges
    with open(path, "w") as f:
        for k in order:
            m = crates[k]
            f.write("crate %s %s %s %s\n" % (k, m["name"], m["edition"], m["rs"]))
            for alias, d in m["externs"]:
                f.write("extern %s %s\n" % (alias, d))
