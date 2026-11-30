#!/usr/bin/env python3
# RUSTC_WRAPPER for `flint cargo`: for every library or binary crate cargo compiles, also save rustc's fully
# macro-expanded source (-Zunpretty=expanded: derives, macro_rules, proc macros and build-script outputs
# applied) plus the crate's command line, while the normal compile runs unchanged next to it.
#   FLINT_EXPAND_DIR=<dir> RUSTC_WRAPPER=expand-wrapper.py cargo check|build ...
# Cargo only runs rustc for crates whose inputs changed (and their dependents), so a crate is re-expanded
# exactly when it is recompiled; unchanged crates keep their saved expansion.
import json, os, subprocess, sys


def opt(args, name):
    for i, a in enumerate(args):
        if a == name and i + 1 < len(args):
            return args[i + 1]
        if a.startswith(name + "="):
            return a[len(name) + 1:]
    return None


def main():
    rustc, args = sys.argv[1], sys.argv[2:]
    out_dir = os.environ.get("FLINT_EXPAND_DIR")
    name = opt(args, "--crate-name")
    src = next((a for a in args if a.endswith(".rs") and not a.startswith("-")), None)
    ctype = opt(args, "--crate-type") or "lib"
    # build scripts and proc macros run inside cargo/rustc: flint never compiles them
    if not out_dir or not name or not src or name.startswith("build_script_") or ctype == "proc-macro":
        os.execvp(rustc, [rustc] + args)
    extra = ""
    for i, a in enumerate(args):
        v = args[i + 1] if a == "-C" and i + 1 < len(args) else (a[2:] if a.startswith("-C") else "")
        if v.startswith("extra-filename="):
            extra = v.split("=", 1)[1]
    key = name + extra
    os.makedirs(out_dir, exist_ok=True)
    # drop what makes rustc write artifacts; keep cfgs, editions, externs, -L
    xs, skip = [], False
    for i, a in enumerate(args):
        if skip:
            skip = False
            continue
        if a in ("--emit", "-o", "--out-dir", "--json", "--error-format", "--diagnostic-width"):
            skip = True
            continue
        if a.startswith(("--emit=", "--out-dir=", "--json=", "--error-format=", "--diagnostic-width=")):
            continue
        if a == "-C" and i + 1 < len(args) and args[i + 1].startswith(("incremental=", "linker", "link-arg")):
            skip = True
            continue
        xs.append(a)
    tmp = os.path.join(out_dir, "%s.rs.%d.tmp" % (key, os.getpid()))
    env = dict(os.environ, RUSTC_BOOTSTRAP="1")
    with open(tmp, "wb") as f:
        exp = subprocess.Popen([rustc] + xs + ["-Zunpretty=expanded"], env=env, stdout=f, stderr=subprocess.PIPE)
        real = subprocess.run([rustc] + args)
        err = exp.communicate()[1]
    os.replace(tmp, os.path.join(out_dir, key + ".rs"))
    meta = {
        "name": name, "key": key, "src": os.path.abspath(src), "cwd": os.getcwd(), "args": args,
        "expand_ok": exp.returncode == 0, "expand_err": err.decode(errors="replace")[-4000:],
        "env": {k: v for k, v in os.environ.items() if k.startswith(("CARGO_", "OUT_DIR"))},
    }
    with open(os.path.join(out_dir, key + ".json.tmp%d" % os.getpid()), "w") as f:
        json.dump(meta, f, indent=1)
    os.replace(os.path.join(out_dir, key + ".json.tmp%d" % os.getpid()), os.path.join(out_dir, key + ".json"))
    sys.exit(real.returncode)


main()
