// flint: a Rust-subset compiler whose unit of work is the function.
//
// Every function is type-checked and lowered to C on its own, fingerprinted (its C text + the program header),
// grouped into stable chunks, and each chunk is compiled to an object file once and kept in a content-addressed
// cache. Editing one function recompiles one chunk and relinks; nothing else is redone.
//
//   flint build file.rs [-o out] [-O0|-O1|-O2] [-j N] [--cache DIR] [--stats]

mod emit;
mod ext;
mod maps;
mod syntax;

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::process::{exit, Command};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

fn h64<T: Hash + ?Sized>(x: &T) -> u64 {
    let mut h = DefaultHasher::new();
    x.hash(&mut h);
    h.finish()
}

struct Opts {
    input: PathBuf,
    out: PathBuf,
    opt: String,
    jobs: usize,
    cache: PathBuf,
    stats: bool,
    emit_c: bool,
    run: Option<Vec<String>>, // `flint run`: arguments for the program
}

fn parse_args() -> Opts {
    let a: Vec<String> = std::env::args().collect();
    if a.len() < 3 || (a[1] != "build" && a[1] != "run") {
        eprintln!("usage: flint build|run FILE.rs|PROJECT_DIR [-o OUT] [-O0|-O1|-O2] [-j N] [--cache DIR] [--stats] [--emit-c] [-- ARGS]");
        exit(2);
    }
    // a Cargo project: build src/main.rs into target/flint/<name>
    let mut input = PathBuf::from(&a[2]);
    let mut out = input.with_extension("");
    let dir = if input.is_dir() { Some(input.clone()) } else if input.file_name().map_or(false, |f| f == "Cargo.toml") { input.parent().map(|p| p.to_path_buf()) } else { None };
    if let Some(dir) = dir {
        let toml = std::fs::read_to_string(dir.join("Cargo.toml")).unwrap_or_else(|_| {
            eprintln!("flint: no Cargo.toml in {}", dir.display());
            exit(2)
        });
        let mut name = "main".to_string();
        let mut section = String::new();
        for line in toml.lines() {
            let l = line.trim();
            if l.starts_with('[') {
                section = l.to_string();
            } else if section == "[package]" && l.starts_with("name") {
                name = l.split('=').nth(1).unwrap_or("").trim().trim_matches('"').to_string();
            } else if section == "[dependencies]" && !l.is_empty() && !l.starts_with('#') {
                eprintln!("flint: crates.io dependencies are not supported yet ({})", l);
                exit(2);
            }
        }
        input = dir.join("src/main.rs");
        out = dir.join("target/flint").join(&name);
        std::fs::create_dir_all(dir.join("target/flint")).ok();
    }
    let mut o = Opts {
        out,
        input,
        run: if a[1] == "run" { Some(vec![]) } else { None },
        opt: "-O1".into(),
        jobs: std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4),
        cache: dirs_cache(),
        stats: false,
        emit_c: false,
    };
    let mut i = 3;
    while i < a.len() {
        match a[i].as_str() {
            "-o" => {
                i += 1;
                o.out = PathBuf::from(&a[i]);
            }
            "-j" => {
                i += 1;
                o.jobs = a[i].parse().unwrap_or(o.jobs);
            }
            "--cache" => {
                i += 1;
                o.cache = PathBuf::from(&a[i]);
            }
            "--stats" => o.stats = true,
            "--" => {
                o.run = Some(a[i + 1..].to_vec());
                break;
            }
            "--emit-c" => o.emit_c = true,
            s if s.starts_with("-O") => o.opt = s.to_string(),
            s => {
                eprintln!("unknown option {}", s);
                exit(2);
            }
        }
        i += 1;
    }
    o
}

fn dirs_cache() -> PathBuf {
    let home = std::env::var("HOME").unwrap_or_else(|_| ".".into());
    PathBuf::from(home).join(".cache/flint")
}

// `mod name;` -> `mod name { <name.rs or name/mod.rs> }`, recursively
fn expand_mods(src: &str, dir: &Path, depth: usize) -> Result<String, String> {
    if depth > 16 {
        return Err("modules nested too deeply".into());
    }
    let mut out = String::with_capacity(src.len());
    for line in src.lines() {
        let t = line.trim();
        let t2 = t.strip_prefix("pub ").unwrap_or(t).strip_prefix("pub(crate) ").unwrap_or(t.strip_prefix("pub ").unwrap_or(t));
        if let Some(rest) = t2.strip_prefix("mod ") {
            if let Some(name) = rest.strip_suffix(';') {
                let name = name.trim();
                let (path, sub) = if dir.join(format!("{}.rs", name)).exists() {
                    (dir.join(format!("{}.rs", name)), dir.join(name))
                } else {
                    (dir.join(name).join("mod.rs"), dir.join(name))
                };
                let text = std::fs::read_to_string(&path).map_err(|e| format!("mod {}: cannot read {}: {}", name, path.display(), e))?;
                out.push_str(&format!("mod {} {{\n{}\n}}\n", name, expand_mods(&text, &sub, depth + 1)?));
                continue;
            }
        }
        out.push_str(line);
        out.push('\n');
    }
    Ok(out)
}

fn line_col(src: &str, msg: &str) -> String {
    // turn "at byte N" into "at line L"
    if let Some(p) = msg.find("at byte ") {
        let n: usize = msg[p + 8..].split(|c: char| !c.is_ascii_digit()).next().and_then(|s| s.parse().ok()).unwrap_or(0);
        let line = src[..n.min(src.len())].matches('\n').count() + 1;
        return format!("{} (line {})", msg, line);
    }
    msg.to_string()
}

fn main() {
    let o = parse_args();
    let t0 = Instant::now();
    let src = std::fs::read_to_string(&o.input).unwrap_or_else(|e| {
        eprintln!("flint: cannot read {}: {}", o.input.display(), e);
        exit(1)
    });
    let fail = |m: String| -> ! {
        eprintln!("error: {}", line_col(&src, &m));
        exit(1)
    };
    let src = expand_mods(&src, o.input.parent().unwrap_or(Path::new(".")), 0).unwrap_or_else(|e| fail(e));
    let fail = |m: String| -> ! {
        eprintln!("error: {}", line_col(&src, &m));
        exit(1)
    };
    let lx = syntax::lex(&src).unwrap_or_else(|e| fail(e));
    let prog = syntax::parse(&lx).unwrap_or_else(|e| fail(e));
    let g = emit::globals(&prog).unwrap_or_else(|e| fail(e));
    let header = emit::header(&prog, &g).unwrap_or_else(|e| fail(e));
    let t_front = t0.elapsed();

    // lower every concrete function, then every generic instance they ask for, until no new ones appear
    let hh = h64(&(&header, &o.opt));
    let mut emitted: Vec<emit::Unit> = Vec::new();
    let mut names: Vec<String> = Vec::new();
    let mut seen: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut work: Vec<(String, Vec<syntax::Ty>)> = Vec::new();
    let mut fnames: Vec<&String> = g.funcs.keys().collect();
    fnames.sort();
    for n in fnames {
        if g.funcs[n].generics.is_empty() {
            work.push((n.clone(), vec![]));
        }
    }
    work.reverse();
    while let Some((n, args)) = work.pop() {
        let key = emit::inst_name(&n, &args);
        if !seen.insert(key) {
            continue;
        }
        let f = &g.funcs[&n];
        let u = emit::emit_unit(f, &g, &args).unwrap_or_else(|e| {
            let shown: Vec<String> = args.iter().map(emit::show).collect();
            if shown.is_empty() {
                fail(format!("in fn {}: {}", n, e))
            } else {
                fail(format!("in fn {}::<{}>: {}", n, shown.join(", "), e))
            }
        });
        for r in &u.reqs {
            work.push(r.clone());
        }
        names.push(n.clone());
        emitted.push(u);
    }
    let protos: std::collections::HashMap<String, String> = emitted.iter().map(|u| (u.cname.clone(), u.proto.clone())).collect();
    // the C functions a piece of C text calls: `f_name(`
    let callees = |c: &str| -> Vec<String> {
        let mut v: Vec<String> = Vec::new();
        let b = c.as_bytes();
        let mut i = 0;
        while let Some(p) = c[i..].find("f_") {
            let st = i + p;
            let mut e = st + 2;
            while e < b.len() && (b[e].is_ascii_alphanumeric() || b[e] == b'_') {
                e += 1;
            }
            let boundary = st == 0 || !(b[st - 1].is_ascii_alphanumeric() || b[st - 1] == b'_');
            if boundary && protos.contains_key(&c[st..e]) {
                v.push(c[st..e].to_string());
            }
            i = e;
        }
        v.sort();
        v.dedup();
        v
    };
    // (name, C text, fingerprint, prototypes it needs). The fingerprint covers the body and the signatures it
    // uses, so changing one function's signature only dirties its callers.
    let mut units: Vec<(String, String, u64, Vec<String>)> = Vec::new();
    for u in &emitted {
        let need: Vec<String> = callees(&u.text).into_iter().filter(|n| *n != u.cname).collect();
        let sigs: Vec<&String> = need.iter().map(|n| &protos[n]).collect();
        let fp = h64(&(hh, &u.text, &sigs));
        units.push((u.cname.clone(), u.text.clone(), fp, need));
    }
    let entry = "int fl_argc; char** fl_argv;\nint main(int argc, char** argv) { fl_argc = argc; fl_argv = argv; f_main(); return 0; }\n".to_string();
    units.push(("<entry>".into(), entry.clone(), h64(&(hh, "entry", &protos["f_main"])), vec!["f_main".into()]));
    let t_lower = t0.elapsed();

    // stable chunks: a function always lands in the same chunk, so one edit dirties one chunk
    let k = (units.len() / 24).max(1);
    let mut chunks: Vec<Vec<usize>> = vec![Vec::new(); k];
    for (i, u) in units.iter().enumerate() {
        // a very large function gets a chunk of its own: compiled next to small ones, the C compiler inlines
        // them into it at every call site (a 20,000-line main with 23 neighbours took 103 s at -O1, alone 0.1 s)
        if u.1.len() > 64 * 1024 {
            chunks.push(vec![i]);
        } else {
            chunks[(h64(&u.0) % k as u64) as usize].push(i);
        }
    }
    chunks.retain(|c| !c.is_empty());
    std::fs::create_dir_all(&o.cache).ok();
    let cache = std::fs::canonicalize(&o.cache).unwrap_or(o.cache.clone());
    let objdir = cache.join("obj");
    std::fs::create_dir_all(&objdir).unwrap_or_else(|e| fail(format!("cache dir: {}", e)));
    let hpath = cache.join(format!("h-{:016x}.h", hh));
    if !hpath.exists() {
        std::fs::write(&hpath, &header).unwrap();
    }
    if o.emit_c {
        let mut all = header.clone();
        for u in &emitted {
            all.push_str(&u.proto);
            all.push_str(";\n");
        }
        for u in &units {
            all.push_str(&u.1);
        }
        std::fs::write(o.out.with_extension("c"), all).unwrap();
    }

    let jobs: Vec<(PathBuf, String, String)> = chunks
        .iter()
        .map(|c| {
            // tiering: a single huge function is compiled at -O0 (optimizers are superlinear in function size;
            // a 20,000-line main took 86 s at -O1), everything else at the requested level
            let opt = if c.len() == 1 && units[c[0]].1.len() > 64 * 1024 { "-O0".to_string() } else { o.opt.clone() };
            let fp = h64(&(c.iter().map(|&i| units[i].2).collect::<Vec<_>>(), &opt));
            let obj = objdir.join(format!("{:016x}.o", fp));
            let mut text = format!("#include \"{}\"\n", hpath.display());
            let mut need: Vec<&String> = c.iter().flat_map(|&i| units[i].3.iter()).collect();
            need.sort();
            need.dedup();
            for n in need {
                text.push_str(&protos[n]);
                text.push_str(";\n");
            }
            for &i in c {
                text.push_str(&units[i].1);
            }
            (obj, text, opt)
        })
        .collect();
    let todo: Vec<&(PathBuf, String, String)> = jobs.iter().filter(|(obj, _, _)| !obj.exists()).collect();
    let compiled = AtomicUsize::new(0);
    let next = AtomicUsize::new(0);
    let errors = std::sync::Mutex::new(Vec::new());
    std::thread::scope(|s| {
        for _ in 0..o.jobs.min(todo.len()).max(1) {
            s.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::SeqCst);
                if i >= todo.len() {
                    break;
                }
                let (obj, text, opt) = todo[i];
                let tmp_c = obj.with_extension(format!("{}.c", std::process::id()));
                let tmp_o = obj.with_extension(format!("{}.tmp.o", std::process::id()));
                std::fs::write(&tmp_c, text).unwrap();
                let out = Command::new("cc")
                    .args(["-c", opt.as_str(), "-fwrapv", "-fno-strict-aliasing", "-w", "-o"])
                    .arg(&tmp_o)
                    .arg(&tmp_c)
                    .output();
                if std::env::var_os("FLINT_KEEP_C").is_none() { let _ = std::fs::remove_file(&tmp_c); }
                match out {
                    Ok(r) if r.status.success() => {
                        std::fs::rename(&tmp_o, obj).unwrap();
                        compiled.fetch_add(1, Ordering::SeqCst);
                    }
                    Ok(r) => errors.lock().unwrap().push(String::from_utf8_lossy(&r.stderr).to_string()),
                    Err(e) => errors.lock().unwrap().push(format!("cannot run cc: {}", e)),
                }
            });
        }
    });
    let errs = errors.into_inner().unwrap();
    if !errs.is_empty() {
        eprintln!("flint: internal error, the C backend rejected generated code:\n{}", errs[0]);
        exit(1);
    }
    let t_cc = t0.elapsed();

    let mut link = Command::new("cc");
    link.arg("-o").arg(&o.out);
    for (obj, _, _) in &jobs {
        link.arg(obj);
    }
    link.arg("-lm");
    let r = link.output().unwrap_or_else(|e| fail(format!("cannot run linker: {}", e)));
    if !r.status.success() {
        fail(format!("link failed: {}", String::from_utf8_lossy(&r.stderr)));
    }
    let t_all = t0.elapsed();
    if o.stats {
        let ms = |d: std::time::Duration| d.as_secs_f64() * 1000.0;
        eprintln!(
            "flint: {} fns, {} chunks, {} compiled, {} cached | front {:.0}ms, lower {:.0}ms, cc {:.0}ms, link {:.0}ms, total {:.0}ms",
            emitted.len(),
            jobs.len(),
            compiled.load(Ordering::SeqCst),
            jobs.len() - compiled.load(Ordering::SeqCst),
            ms(t_front),
            ms(t_lower - t_front),
            ms(t_cc - t_lower),
            ms(t_all - t_cc),
            ms(t_all)
        );
    }
    if let Some(args) = &o.run {
        let exe = if o.out.is_absolute() || o.out.components().count() > 1 { o.out.clone() } else { Path::new(".").join(&o.out) };
        let st = Command::new(&exe).args(args).status().unwrap_or_else(|e| {
            eprintln!("flint: cannot run {}: {}", exe.display(), e);
            exit(1)
        });
        exit(st.code().unwrap_or(1));
    }
}
