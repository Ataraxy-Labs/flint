// flint: a Rust-subset compiler whose unit of work is the function.
//
// Every function is type-checked and lowered to C on its own, fingerprinted (its C text + the program header),
// grouped into stable chunks, and each chunk is compiled to an object file once and kept in a content-addressed
// cache. Editing one function recompiles one chunk and relinks; nothing else is redone.
//
//   flint build file.rs [-o out] [-O0|-O1|-O2] [-j N] [--cache DIR] [--stats]

mod emit;
mod ext;
mod link;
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
    check: bool,              // `flint check`: front end + lowering only, no C compile; a library needs no main
    link_args: Vec<String>,   // `--link-arg X`: passed to the linker (native libraries a crate's build script built)
    reachable: bool,          // `--reachable`: lower only the functions main reaches
}

fn parse_args() -> Opts {
    let a: Vec<String> = std::env::args().collect();
    if a.len() >= 2 && a[1] == "cargo" {
        // `flint cargo build ..`: the cargo driver (cargo/flint_cargo.py in flint's source tree)
        let exe = std::env::current_exe().unwrap_or_default();
        let script = std::env::var("FLINT_CARGO").map(PathBuf::from).unwrap_or_else(|_| exe.ancestors().nth(3).unwrap_or(Path::new(".")).join("cargo/flint_cargo.py"));
        let st = Command::new("python3").arg(&script).args(&a[2..]).env("FLINT", &exe).status();
        exit(st.ok().and_then(|s| s.code()).unwrap_or(1));
    }
    if a.len() >= 2 && a[1] == "link" {
        link::main(&a[2..]);
        exit(0);
    }
    if a.len() < 3 || (a[1] != "build" && a[1] != "run" && a[1] != "check") {
        eprintln!("usage: flint build|run|check FILE.rs|PROJECT_DIR [-o OUT] [-O0|-O1|-O2] [-j N] [--cache DIR] [--stats] [--emit-c] [--edition N] [-- ARGS]");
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
        check: a[1] == "check",
        link_args: vec![],
        reachable: std::env::var_os("FLINT_REACHABLE").is_some(),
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
            "--reachable" => o.reachable = true,
            "--link-arg" => {
                i += 1;
                o.link_args.push(a[i].clone());
            }
            "--crate-name" => {
                i += 1;
                let _ = emit::CRATE_NAME.set(a[i].replace('-', "_"));
            }
            "--" => {
                o.run = Some(a[i + 1..].to_vec());
                break;
            }
            "--emit-c" => o.emit_c = true,
            "--edition" => {
                i += 1;
                syntax::EDITION.store(a[i].parse().unwrap_or(2021), std::sync::atomic::Ordering::Relaxed);
            }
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
    // inline `mod name {` blocks: a `mod x;` inside one is looked up under name/
    let mut inline: Vec<(String, i32)> = Vec::new();
    let mut bdepth = 0i32;
    let mut path_attr: Option<String> = None;
    for line in src.lines() {
        let t = line.trim();
        let before = bdepth;
        bdepth += t.matches('{').count() as i32 - t.matches('}').count() as i32;
        while inline.last().map_or(false, |(_, d)| bdepth <= *d) {
            inline.pop();
        }
        if let Some(rest) = t.strip_prefix("pub ").unwrap_or(t).strip_prefix("mod ") {
            if let Some(name) = rest.trim_end().strip_suffix('{') {
                if bdepth > before {
                    inline.push((name.trim().to_string(), before));
                }
            }
        }
        let sub_dir: PathBuf = inline.iter().fold(dir.to_path_buf(), |p, (n, _)| p.join(n));
        let dir = sub_dir.as_path();
        let t2 = t.strip_prefix("pub ").unwrap_or(t).strip_prefix("pub(crate) ").unwrap_or(t.strip_prefix("pub ").unwrap_or(t));
        if let Some(p) = t.strip_prefix("#[path = \"").and_then(|r| r.strip_suffix("\"]")) {
            path_attr = Some(p.to_string());
            out.push('\n');
            continue;
        }
        if let Some(rest) = t2.strip_prefix("mod ") {
            if let Some(name) = rest.strip_suffix(';') {
                let name = name.trim();
                let attr = path_attr.take().map(|p| {
                    // #[path]: relative to the directory of the file holding the declaration
                    let a = dir.join(&p);
                    if a.exists() { a } else { dir.parent().map(|d| d.join(&p)).unwrap_or(a) }
                });
                let (path, sub) = if let Some(a) = attr {
                    let sub = a.with_extension("");
                    (a, sub)
                } else if dir.join(format!("{}.rs", name)).exists() {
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

// the lowering cache: units serialized as length-prefixed strings, all of a program's in one pack file
fn save_unit(u: &emit::Unit) -> String {
    let mut s = String::new();
    for part in [&u.cname, &u.proto, &u.text] {
        s.push_str(&format!("{}\n{}", part.len(), part));
    }
    s.push_str(&format!("{}\n", u.reqs.len()));
    for (n, a) in &u.reqs {
        let a = format!("{:?}", a);
        s.push_str(&format!("{}\n{}{}\n{}", n.len(), n, a.len(), a));
    }
    s
}

fn take_field(rest: &mut &str) -> Option<String> {
    let nl = rest.find('\n')?;
    let n: usize = rest[..nl].parse().ok()?;
    let v = rest.get(nl + 1..nl + 1 + n)?.to_string();
    *rest = &rest[nl + 1 + n..];
    Some(v)
}

fn load_unit(s: &str) -> Option<emit::Unit> {
    let mut rest = s;
    let cname = take_field(&mut rest)?;
    let proto = take_field(&mut rest)?;
    let text = take_field(&mut rest)?;
    let nl = rest.find('\n')?;
    let k: usize = rest[..nl].parse().ok()?;
    rest = &rest[nl + 1..];
    let mut reqs = Vec::new();
    for _ in 0..k {
        let n = take_field(&mut rest)?;
        let a = take_field(&mut rest)?;
        let inner = a.trim().strip_prefix('[')?.strip_suffix(']')?;
        let tys = if inner.trim().is_empty() { vec![] } else { emit::parse_ty_list(inner)? };
        reqs.push((n, tys));
    }
    Some(emit::Unit { cname, text, proto, reqs })
}

fn read_pack(path: &Path) -> std::collections::HashMap<u64, String> {
    let mut m = std::collections::HashMap::new();
    let Ok(s) = std::fs::read_to_string(path) else { return m };
    let mut rest = s.as_str();
    while !rest.is_empty() {
        let Some(k) = take_field(&mut rest) else { break };
        let Some(v) = take_field(&mut rest) else { break };
        if let Ok(k) = u64::from_str_radix(&k, 16) {
            m.insert(k, v);
        }
    }
    m
}

fn write_pack(path: &Path, entries: &[(u64, String)]) {
    let mut s = String::new();
    for (k, v) in entries {
        let k = format!("{:016x}", k);
        s.push_str(&format!("{}\n{}{}\n{}", k.len(), k, v.len(), v));
    }
    let tmp = path.with_extension(format!("{}.tmp", std::process::id()));
    if std::fs::write(&tmp, s).is_ok() {
        let _ = std::fs::rename(&tmp, path);
    }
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
    // deeply nested real-world code (long method chains, big match trees in generated code) recurses deeper
    // than the main thread's 8 MiB stack allows: run on a thread with room to spare (untouched stack costs nothing)
    let h = std::thread::Builder::new().stack_size(1 << 30).spawn(real_main).expect("cannot start the compiler thread");
    if h.join().is_err() {
        exit(101);
    }
}

fn real_main() {
    let o = parse_args();
    let t0 = Instant::now();
    let src = std::fs::read_to_string(&o.input).unwrap_or_else(|e| {
        eprintln!("flint: cannot read {}: {}", o.input.display(), e);
        exit(1)
    });
    let _ = emit::CRATE_NAME.set(o.input.file_stem().map(|s| s.to_string_lossy().replace('-', "_")).unwrap_or_else(|| "main".into()));
    let fail = |m: String| -> ! {
        eprintln!("error: {}", line_col(&src, &m));
        exit(1)
    };
    let src = expand_mods(&src, o.input.parent().unwrap_or(Path::new(".")), 0).unwrap_or_else(|e| fail(e));
    let fail = |m: String| -> ! {
        eprintln!("error: {}", line_col(&src, &m));
        exit(1)
    };
    syntax::set_source(&o.input.to_string_lossy(), &src);
    let lx = syntax::lex(&src).unwrap_or_else(|e| fail(e));
    let mut prog = syntax::parse(&lx).unwrap_or_else(|e| fail(e));
    syntax::add_range_prelude(&mut prog);
    syntax::add_manually_drop_prelude(&mut prog, &src);
    if prog.funcs.iter().any(|f| f.name == "main" && matches!(f.ret, syntax::Ty::Int("u8"))) {
        // fn main() -> ExitCode: exit with that code
        let extra = "fn main() { let __c = __flint_user_main(); std::process::exit(__c as i32); }";
        for f in prog.funcs.iter_mut() {
            if f.name == "main" {
                f.name = "__flint_user_main".into();
            }
        }
        let lx2 = syntax::lex(extra).unwrap_or_else(|e| fail(e));
        let p2 = syntax::parse(&lx2).unwrap_or_else(|e| fail(e));
        prog.funcs.extend(p2.funcs);
    }
    if prog.funcs.iter().any(|f| f.name == "main" && matches!(f.ret, syntax::Ty::Res(..))) {
        // fn main() -> Result<..>: run it from a wrapper that reports Err the way Rust does
        let extra = "fn main() { match __flint_user_main() { Ok(_) => {} Err(e) => { eprintln!(\"Error: {:?}\", e); std::process::exit(1); } } }";
        for f in prog.funcs.iter_mut() {
            if f.name == "main" {
                f.name = "__flint_user_main".into();
            }
        }
        let lx2 = syntax::lex(extra).unwrap_or_else(|e| fail(e));
        let p2 = syntax::parse(&lx2).unwrap_or_else(|e| fail(e));
        prog.funcs.extend(p2.funcs);
    }
    if prog.funcs.iter().any(|f| f.name == "main" && f.ret == syntax::Ty::Int("u8")) {
        // fn main() -> ExitCode: exit with the returned status
        let extra = "fn main() { let c = __flint_user_main(); std::process::exit(c as i32); }";
        for f in prog.funcs.iter_mut() {
            if f.name == "main" {
                f.name = "__flint_user_main".into();
            }
        }
        let lx2 = syntax::lex(extra).unwrap_or_else(|e| fail(e));
        let p2 = syntax::parse(&lx2).unwrap_or_else(|e| fail(e));
        prog.funcs.extend(p2.funcs);
    }
    if o.check {
        emit::LIB_MODE.store(true, Ordering::Relaxed);
        eprintln!("flint-check: parsed");
    }
    let g = emit::globals(&prog).unwrap_or_else(|e| fail(e));
    let header = match emit::header(&prog, &g) {
        Ok(h) => h,
        Err(e) if o.check => {
            eprintln!("flint-check: error: header: {}", e);
            String::new()
        }
        Err(e) => fail(e),
    };
    if o.check {
        eprintln!("flint-check: globals");
    }
    let t_front = t0.elapsed();

    // lower every concrete function, then every generic instance they ask for, until no new ones appear
    std::fs::create_dir_all(&o.cache).ok();
    let cache = std::fs::canonicalize(&o.cache).unwrap_or(o.cache.clone());
    let hh = h64(&(&header, &o.opt));
    // what any function body may depend on besides itself: signatures, types, traits, impls, consts, macros
    let iface = {
        let mut sigs: Vec<String> = g.funcs.values().map(|f| format!("{}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}", f.name, f.generics, f.params.iter().map(|p| &p.1).collect::<Vec<_>>(), f.ret, f.self_kind, f.self_ty, f.trait_name)).collect();
        sigs.sort();
        // trait default bodies are copied into impls, so they count as interface
        let traits: Vec<String> = prog.traits.iter().map(|t| format!("{:?}", t)).collect();
        // the compiler itself is part of the key: a rebuilt flint must not reuse code an older flint generated
        let me = std::env::current_exe().ok().and_then(|p| std::fs::metadata(p).ok()).map(|m| (m.len(), m.modified().ok().and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok()).map(|d| d.as_nanos()))).unwrap_or((0, None));
        h64(&(env!("CARGO_PKG_VERSION"), me, hh, sigs, traits, format!("{:?}{:?}{:?}", prog.structs, prog.enums, prog.impls)))
    };
    // one packed file per program: key -> serialized unit
    let pack_path = cache.join(format!("units-{:016x}.pack", h64(&std::fs::canonicalize(&o.input).unwrap_or(o.input.clone()))));
    let pack: std::collections::HashMap<u64, String> = read_pack(&pack_path);
    let mut new_pack: Vec<(u64, String)> = Vec::new();
    let mut lowered_cached = 0usize;
    let mut check_errs: Vec<String> = Vec::new();
    let mut emitted: Vec<emit::Unit> = Vec::new();
    let mut names: Vec<String> = Vec::new();
    let mut seen: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut work: Vec<(String, Vec<syntax::Ty>)> = Vec::new();
    let mut fnames: Vec<&String> = g.funcs.keys().collect();
    fnames.sort();
    // --reachable (whole-program builds of many crates): lower only what main reaches, not every function of
    // every library; a function nobody calls is never type-checked, the way an unused generic never is
    let reachable = o.reachable && !o.check && g.funcs.contains_key("main");
    for n in fnames {
        if g.funcs[n].generics.is_empty() && (!reachable || n == "main") {
            work.push((n.clone(), vec![]));
        }
    }
    work.reverse();
    // static initializers are lowered up front so the functions they (and consts) call join the worklist
    let sdefs = emit::static_defs(&prog, &g).unwrap_or_else(|e| fail(e));
    let init_reqs: Vec<(String, Vec<syntax::Ty>)> = g.init_reqs.borrow().clone();
    work.extend(init_reqs.iter().cloned());
    // reachable mode: the C names of concrete functions, to follow the calls a lowered unit makes
    let cmap: std::collections::HashMap<String, String> = if reachable { g.funcs.iter().filter(|(_, f)| f.generics.is_empty()).map(|(n, _)| (emit::inst_name(n, &[]), n.clone())).collect() } else { Default::default() };
    let refs = |c: &str, out: &mut Vec<(String, Vec<syntax::Ty>)>| {
        let b = c.as_bytes();
        let mut i = 0;
        while let Some(p) = c[i..].find("f_") {
            let st = i + p;
            let mut e = st + 2;
            while e < b.len() && (b[e].is_ascii_alphanumeric() || b[e] == b'_' || b[e] >= 0x80) {
                e += 1;
            }
            if (st == 0 || !(b[st - 1].is_ascii_alphanumeric() || b[st - 1] == b'_')) && e <= c.len() {
                if let Some(n) = c.get(st..e).and_then(|k| cmap.get(k)) {
                    out.push((n.clone(), vec![]));
                }
            }
            i = e;
        }
    };
    if reachable {
        refs(&header, &mut work);
        refs(&sdefs, &mut work);
    }
    while let Some((n, args)) = work.pop() {
        let key = emit::inst_name(&n, &args);
        if !seen.insert(key) {
            continue;
        }
        let f = &g.funcs[&n];
        let ukey = h64(&(iface, &n, format!("{:?}", args), f.src_hash, emit::CRATE_NAME.get()));
        if let Some(u) = pack.get(&ukey).and_then(|t| load_unit(t)) {
            new_pack.push((ukey, pack[&ukey].clone()));
            for r in &u.reqs {
                work.push(r.clone());
            }
            if reachable {
                refs(&u.text, &mut work);
            }
            lowered_cached += 1;
            names.push(n.clone());
            emitted.push(u);
            continue;
        }
        let closures_before = g.closure_defs.borrow().len();
        let res = emit::emit_unit(f, &g, &args);
        // a trait's default method nobody asked for whose where-clause this impl does not meet
        // (`fn clone_first(..) where Self::Item: Deref`): it is never callable, so it is not lowered
        if res.is_err() && args.is_empty() && syntax::COPIED_DEFAULTS.lock().unwrap().contains(&n) {
            continue;
        }
        if o.check {
            if let Err(e) = &res {
                // a library check keeps going: every function that does not lower is reported
                check_errs.push(format!("in fn {}: {}", n, e));
                continue;
            }
        }
        let u = res.unwrap_or_else(|e| {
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
        if reachable {
            refs(&u.text, &mut work);
        }
        // units that hand closures to generic functions refer to this build's closure numbering: never cache them
        let uses_closures = g.closure_defs.borrow().len() != closures_before || u.reqs.iter().any(|(_, a)| a.iter().any(|t| format!("{:?}", t).contains("Closure"))) || format!("{:?}", args).contains("Closure") || u.text.contains("T_env_");
        if !uses_closures {
            new_pack.push((ukey, save_unit(&u)));
        }
        names.push(n.clone());
        emitted.push(u);
    }
    write_pack(&pack_path, &new_pack);
    if o.check {
        for e in &check_errs {
            eprintln!("flint-check: error: {}", e);
        }
        eprintln!("flint-check: lowered {} fns, {} failed", emitted.len(), check_errs.len());
        return;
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
            while e < b.len() && (b[e].is_ascii_alphanumeric() || b[e] == b'_' || b[e] >= 0x80) {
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
    let entry = "int fl_argc; char** fl_argv; __thread void* fl_caller_loc; int fl_chan_lk; int fl_threads_running;\nint main(int argc, char** argv) { fl_argc = argc; fl_argv = argv; f_main(); return 0; }\n".to_string();
    let entry = entry.replace("int main(int argc, char** argv) { ", &format!("{}int main(int argc, char** argv) {{ fl_init_statics(); ", sdefs));
    let entry_needs: Vec<String> = callees(&entry);
    units.push(("<entry>".into(), entry.clone(), h64(&(hh, &entry, &protos["f_main"])), entry_needs));
    let t_lower = t0.elapsed();

    let init_names: Vec<String> = callees(&header);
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

    // what `cc` builds for is part of every object's identity: a cc started from a translated (x86_64) process on an
    // arm64 Mac targets x86_64, and an object cached for one architecture must never be linked into the other
    let cc_target = Command::new("cc").arg("-dumpmachine").output().map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string()).unwrap_or_default();
    let jobs: Vec<(PathBuf, String, String)> = chunks
        .iter()
        .map(|c| {
            // tiering: a single huge function is compiled at -O0 (optimizers are superlinear in function size;
            // a 20,000-line main took 86 s at -O1), everything else at the requested level
            let opt = if c.len() == 1 && units[c[0]].1.len() > 64 * 1024 { "-O0".to_string() } else { o.opt.clone() };
            let fp = h64(&(c.iter().map(|&i| units[i].2).collect::<Vec<_>>(), &opt, std::env::var("FLINT_CFLAGS").unwrap_or_default(), &cc_target));
            let obj = objdir.join(format!("{:016x}.o", fp));
            let mut text = format!("#include \"{}\"\n", hpath.display());
            let mut need: Vec<&String> = c.iter().flat_map(|&i| units[i].3.iter()).collect();
            // consts expand in place, so every chunk may call what their initializers call
            need.extend(init_names.iter());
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
                let extra: Vec<String> = std::env::var("FLINT_CFLAGS").map(|v| v.split_whitespace().map(String::from).collect()).unwrap_or_default();
                let out = Command::new("cc")
                    .args(&extra)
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
    if let Ok(v) = std::env::var("FLINT_CFLAGS") {
        link.args(v.split_whitespace());
    }
    link.arg("-o").arg(&o.out);
    for (obj, _, _) in &jobs {
        link.arg(obj);
    }
    link.arg("-lm");
    link.args(&o.link_args);
    let r = link.output().unwrap_or_else(|e| fail(format!("cannot run linker: {}", e)));
    if !r.status.success() {
        fail(format!("link failed: {}", String::from_utf8_lossy(&r.stderr)));
    }
    let t_all = t0.elapsed();
    if o.stats {
        let ms = |d: std::time::Duration| d.as_secs_f64() * 1000.0;
        eprintln!(
            "flint: {} fns ({} lowered from cache), {} chunks, {} compiled, {} cached | front {:.0}ms, lower {:.0}ms, cc {:.0}ms, link {:.0}ms, total {:.0}ms",
            emitted.len(),
            lowered_cached,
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
