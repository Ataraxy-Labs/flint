// wrap.rs: flint as cargo's RUSTC_WRAPPER (`flint cargo` sets FLINT_EXPAND_DIR and RUSTC_WRAPPER=flint).
//
// For every library or binary crate cargo compiles, save rustc's fully macro-expanded source
// (-Zunpretty=expanded: derives, macro_rules, proc macros and build-script outputs applied) and the crate's
// command line (KEY.args, one argument per line), while the normal compile runs next to it. Cargo only runs
// rustc for crates whose inputs changed (and their dependents), so a crate is re-expanded exactly when it is
// recompiled. Build scripts and proc macros run inside cargo/rustc: they are passed straight through.
// (cargo/expand-wrapper.py is the same thing in Python; this one starts in a millisecond.)

use std::process::{exit, Command, Stdio};

fn opt<'a>(args: &'a [String], name: &str) -> Option<&'a str> {
    let eq = format!("{}=", name);
    for (i, a) in args.iter().enumerate() {
        if a == name {
            return args.get(i + 1).map(|s| s.as_str());
        }
        if let Some(v) = a.strip_prefix(&eq) {
            return Some(v);
        }
    }
    None
}

pub fn main(rustc: &str, args: &[String]) -> ! {
    let run_plain = || -> ! {
        let st = Command::new(rustc).args(args).status();
        exit(st.ok().and_then(|s| s.code()).unwrap_or(1))
    };
    let Ok(out_dir) = std::env::var("FLINT_EXPAND_DIR") else { run_plain() };
    let name = opt(args, "--crate-name");
    let src = args.iter().find(|a| a.ends_with(".rs") && !a.starts_with('-'));
    let ctype = opt(args, "--crate-type").unwrap_or("lib");
    let (Some(name), Some(src)) = (name, src) else { run_plain() };
    if name.starts_with("build_script_") || ctype == "proc-macro" {
        run_plain();
    }
    let mut extra = String::new();
    for (i, a) in args.iter().enumerate() {
        let v = if a == "-C" { args.get(i + 1).map(|s| s.as_str()).unwrap_or("") } else { a.strip_prefix("-C").unwrap_or("") };
        if let Some(e) = v.strip_prefix("extra-filename=") {
            extra = e.to_string();
        }
    }
    let key = format!("{}{}", name, extra);
    let _ = std::fs::create_dir_all(&out_dir);
    // the expansion's command line: what makes rustc write artifacts is dropped
    let mut xs: Vec<&String> = Vec::new();
    let mut skip = false;
    for (i, a) in args.iter().enumerate() {
        if skip {
            skip = false;
            continue;
        }
        if matches!(a.as_str(), "--emit" | "-o" | "--out-dir" | "--json" | "--error-format" | "--diagnostic-width") {
            skip = true;
            continue;
        }
        if a.starts_with("--emit=") || a.starts_with("--out-dir=") || a.starts_with("--json=") || a.starts_with("--error-format=") || a.starts_with("--diagnostic-width=") {
            continue;
        }
        if a == "-C" && args.get(i + 1).map_or(false, |n| n.starts_with("incremental=") || n.starts_with("linker") || n.starts_with("link-arg")) {
            skip = true;
            continue;
        }
        xs.push(a);
    }
    let pid = std::process::id();
    let tmp = format!("{}/{}.rs.{}.tmp", out_dir, key, pid);
    let expand = std::fs::File::create(&tmp).ok().and_then(|f| Command::new(rustc).args(&xs).arg("-Zunpretty=expanded").env("RUSTC_BOOTSTRAP", "1").stdout(f).stderr(Stdio::piped()).spawn().ok());
    let real = Command::new(rustc).args(args).status();
    let mut expand_ok = false;
    let mut expand_err = String::new();
    if let Some(ch) = expand {
        if let Ok(o) = ch.wait_with_output() {
            expand_ok = o.status.success();
            let e = String::from_utf8_lossy(&o.stderr);
            expand_err = e.chars().rev().take(4000).collect::<Vec<_>>().into_iter().rev().collect();
        }
    }
    let _ = std::fs::rename(&tmp, format!("{}/{}.rs", out_dir, key));
    // KEY.json: what crates.py reads (name, key, src, cwd, args, expand_ok, expand_err)
    let jstr = |s: &str| {
        let mut o = String::from("\"");
        for c in s.chars() {
            match c {
                '"' => o.push_str("\\\""),
                '\\' => o.push_str("\\\\"),
                '\n' => o.push_str("\\n"),
                '\r' => o.push_str("\\r"),
                '\t' => o.push_str("\\t"),
                c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)),
                c => o.push(c),
            }
        }
        o.push('"');
        o
    };
    let cwd = std::env::current_dir().map(|p| p.display().to_string()).unwrap_or_default();
    let abs_src = if std::path::Path::new(src).is_absolute() { src.clone() } else { format!("{}/{}", cwd, src) };
    let json = format!(
        "{{\"name\": {}, \"key\": {}, \"src\": {}, \"cwd\": {}, \"args\": [{}], \"expand_ok\": {}, \"expand_err\": {}}}\n",
        jstr(name),
        jstr(&key),
        jstr(&abs_src),
        jstr(&cwd),
        args.iter().map(|a| jstr(a)).collect::<Vec<_>>().join(", "),
        expand_ok,
        jstr(&expand_err)
    );
    let jtmp = format!("{}/{}.json.tmp{}", out_dir, key, pid);
    if std::fs::write(&jtmp, json).is_ok() {
        let _ = std::fs::rename(&jtmp, format!("{}/{}.json", out_dir, key));
    }
    exit(real.ok().and_then(|s| s.code()).unwrap_or(1))
}
