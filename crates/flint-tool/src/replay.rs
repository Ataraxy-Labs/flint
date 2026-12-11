// Added by Ataraxy Labs, 2026. Licensed as the rest of this tree (LICENSE-*).
//! Whole-build replay for `flint build`.
//!
//! A build whose inputs match an earlier successful build puts that build's artifacts back into the target directory
//! without starting cargo. A second checkout of the same commit (a git worktree, an agent's copy, a fresh clone on the
//! same machine) then costs a read of git's index and a few hard links instead of hundreds of rustc processes, each of
//! which the per-unit store would answer one at a time. Whether the checkout is clean is answered by
//! [`crate::clean`] from the index and the files, with `git status` only when it cannot tell.
//!
//! ## The key
//!
//! Everything that can change what cargo produces, hashed in one pass before cargo would start:
//!
//! * the tree: the commit HEAD names (read from git's files), for a clean work tree only (an edit loop's dirty tree is neither replayed nor
//!   recorded), and where in the tree cargo runs (the tree's id names a checkout's content wherever it is);
//! * the command: cargo's arguments as flint passes them, the profile and targets;
//! * the compiler: `rustc -vV`, flint's own binary, and the compilation config the wrapper fingerprints
//!   ([`crate::front`]'s `config_id`: backend, unwinding, host code and the `FLINT_*` codegen settings);
//! * the environment cargo, rustc and build scripts read (`CARGO_*`, `RUSTFLAGS`, C toolchain variables, `PATH`, ...);
//! * cargo's configuration files from the invocation directory up, and `$CARGO_HOME`'s;
//! * the machine: OS, architecture and `/etc/os-release`.
//!
//! ## What a record holds, and what is checked again
//!
//! The artifacts cargo wrote into the profile directory (binaries and uplifted libraries; not dep-info, which names
//! the checkout's paths), each kept in the store by content. Also what the key cannot see, compared on every replay:
//! the files rustc read that git does not hold (ignored or outside the tree, except the registry, git checkouts and
//! the toolchain, which the lockfile and the compiler already name), the manifest above each of them (a path
//! dependency's features are not in the lockfile), the absolute paths build scripts asked to be watched
//! (`rerun-if-changed`), and the environment variables build scripts or `env!` read. A record whose artifacts
//! still contain the checkout's own path is bound to that checkout. Watched files inside git's own directories (a
//! version script watching HEAD, the refs, a worktree's `.git` pointer) are one value instead: the commit, the tags,
//! and the branch if a build script printed it, so every worktree at that commit replays.
//!
//! `FLINT_REPLAY=0` turns replay off.

use crate::clean::Verdict;
use crate::sha256::Sha256;
use crate::store::Output;
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::{OsStr, OsString};
use std::fs;
use std::io::{self, Read, Write};
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime};

const FORMAT: &str = "flint-replay-v2";

/// Environment variables that can change what a build produces, besides the ones a build script or `env!` declared
/// (those are recorded and compared on replay).
fn shapes_build(name: &str) -> bool {
    const EXACT: &[&str] = &[
        "PATH", "RUSTFLAGS", "RUSTDOCFLAGS", "RUSTC", "RUSTDOC", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "RUSTUP_TOOLCHAIN",
        "CC", "CXX", "AR", "LD", "CFLAGS", "CXXFLAGS", "CPPFLAGS", "LDFLAGS", "SOURCE_DATE_EPOCH", "ZERO_AR_DATE", "SDKROOT", "LIBRARY_PATH",
        "CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH", "MACOSX_DEPLOYMENT_TARGET", "OPENSSL_DIR", "OPENSSL_STATIC", "LD_RUN_PATH", "TOOLCHAINS",
    ];
    const PREFIX: &[&str] = &["CARGO_", "RUSTC_", "RUST_", "PKG_CONFIG", "CC_", "CXX_", "AR_", "CFLAGS_", "CXXFLAGS_", "TARGET_", "HOST_", "FLINT_"];
    const NOT: &[&str] = &[
        "FLINT_TIMINGS_LOG", "FLINT_VERBOSE", "FLINT_REPLAY", "FLINT_REPLAY_TRACE", "FLINT_KEY_TRACE", "FLINT_UPSTREAM_STORE",
        "CARGO_TERM_COLOR", "CARGO_TERM_PROGRESS_WHEN", "CARGO_TERM_PROGRESS_WIDTH",
        "CARGO_TERM_VERBOSE", "CARGO_TERM_QUIET", "RUST_LOG", "RUST_BACKTRACE", "RUST_LIB_BACKTRACE",
    ];
    !NOT.contains(&name)
        && (EXACT.contains(&name) || crate::wrapper::APPLE_TOOL_ENV.contains(&name) || PREFIX.iter().any(|p| name.starts_with(p)))
}

/// The environment that shapes a build, as the key takes it.
fn shaped_env(vars: impl Iterator<Item = (OsString, OsString)>) -> BTreeMap<OsString, OsString> {
    vars.filter(|(k, _)| k.to_str().is_some_and(shapes_build)).collect()
}

/// Arguments that change what cargo prints or where it writes in ways a replay does not reproduce.
fn replayable_args(cargo: &[String]) -> bool {
    !cargo.iter().any(|a| {
        let a = a.as_str();
        a.starts_with("--message-format") || a.starts_with("--unit-graph") || a.starts_with("--build-plan") || a.starts_with("--timings")
            || a.starts_with("--artifact-dir") || a.starts_with("--out-dir") || a.starts_with("--manifest-path")
            || a == "-Z" || a.starts_with("-Z") || a == "--help" || a == "-h"
            || a == "-v" || a == "-vv" || a == "--verbose"
    })
}

/// A planned replay of one `flint build`: its key, and where its artifacts go.
pub struct Replay {
    key: String,
    /// The same key with the checkout's root in it, for a record whose artifacts name the checkout.
    bound_key: String,
    store_root: PathBuf,
    git_root: PathBuf,
    /// Where relative paths in cargo's dep-info start.
    ws_root: PathBuf,
    target_dir: PathBuf,
    profile_dir: PathBuf,
    profile: String,
    quiet: bool,
    plan_ms: f64,
    /// How the tree was found clean, for `FLINT_REPLAY_TRACE`.
    clean_note: String,
    head: Option<String>,
    /// The record of an earlier build with this key, and where it is, if there is one.
    found: Option<(PathBuf, Record)>,
}

fn trace(msg: &str) {
    if std::env::var_os("FLINT_REPLAY_TRACE").is_some() {
        eprintln!("flint: replay: {msg}");
    }
}

fn git(dir: &Path, args: &[&str]) -> Option<Vec<u8>> {
    let out = Command::new("git").arg("-C").arg(dir).args(args).stdin(Stdio::null()).stderr(Stdio::null()).output().ok()?;
    out.status.success().then_some(out.stdout)
}

/// The git directory of the work tree holding `start`: its `.git`, or where a worktree's `.git` file points.
fn git_dir(start: &Path) -> Option<PathBuf> {
    let dot = start.ancestors().map(|d| d.join(".git")).find(|p| p.exists())?;
    if !dot.is_file() {
        return Some(dot);
    }
    let text = fs::read_to_string(&dot).ok()?;
    let p = PathBuf::from(text.trim().strip_prefix("gitdir:")?.trim());
    Some(if p.is_absolute() { p } else { dot.parent()?.join(p) })
}

/// Whether `git status` finds the work tree clean, but for what is under the target directory. `None` when git fails.
fn status_clean(git_root: &Path, target_rel: Option<&[u8]>) -> Option<bool> {
    let status = git(git_root, &["status", "--porcelain=v2", "-z", "--untracked-files=normal", "--no-renames"])?;
    Some(status.split(|&b| b == 0).filter(|e| !e.is_empty()).all(|entry| {
        let Some(path) = entry.strip_prefix(b"? ") else { return false };
        let path = path.strip_suffix(b"/").unwrap_or(path);
        target_rel.is_some_and(|t| path == t || (path.starts_with(t) && path.get(t.len()) == Some(&b'/')))
    }))
}

/// The path, with its parent's symbolic links resolved when it does not exist yet.
fn real_path(p: &Path) -> Option<PathBuf> {
    p.canonicalize().ok().or_else(|| Some(p.parent()?.canonicalize().ok()?.join(p.file_name()?)))
}

/// The commit HEAD names, read from git's own files (a worktree's `.git` file, a symbolic ref, packed refs) without
/// starting git.
fn head_commit(start: &Path) -> Option<String> {
    let gitdir = git_dir(start)?;
    let head = fs::read_to_string(gitdir.join("HEAD")).ok()?;
    let Some(name) = head.trim().strip_prefix("ref:").map(str::trim) else { return Some(head.trim().to_string()) };
    let common = common_dir(&gitdir);
    for dir in [&gitdir, &common] {
        if let Ok(sha) = fs::read_to_string(dir.join(name)) {
            return Some(sha.trim().to_string());
        }
    }
    let packed = fs::read_to_string(common.join("packed-refs")).ok()?;
    packed.lines().find_map(|l| l.split_once(' ').filter(|(_, n)| *n == name).map(|(sha, _)| sha.to_string()))
}

/// The directory a git directory keeps its refs in: a worktree's `commondir`, or the git directory itself.
fn common_dir(gitdir: &Path) -> PathBuf {
    match fs::read_to_string(gitdir.join("commondir")) {
        Ok(c) => {
            let p = PathBuf::from(c.trim());
            if p.is_absolute() { p } else { gitdir.join(p) }
        }
        Err(_) => gitdir.to_path_buf(),
    }
}

/// The branch HEAD names (`main` for `ref: refs/heads/main`), `None` when HEAD is detached.
fn head_branch(start: &Path) -> Option<String> {
    let head = fs::read_to_string(git_dir(start)?.join("HEAD")).ok()?;
    Some(head.trim().strip_prefix("ref:")?.trim().strip_prefix("refs/heads/")?.to_string())
}

/// Where a checkout stands, as a build script that reads git (`git describe`, `git log -1`, HEAD and the refs) sees
/// it: the commit HEAD names, every tag, and the branch when `branch`. Not the paths of git's own files, which differ
/// in every worktree of one repository: watching them would bind a record to the checkout that made it.
fn git_state(start: &Path, branch: bool) -> Option<String> {
    let gitdir = git_dir(start)?;
    let common = common_dir(&gitdir);
    let mut h = Sha256::new();
    h.field("git state v1");
    h.field(&head_commit(start)?);
    if branch {
        h.field(head_branch(start).as_deref().unwrap_or("(detached)"));
    }
    // tags: loose ones by name and target, then packed-refs' tag lines and peeled targets
    let mut loose = Vec::new();
    let mut dirs = vec![common.join("refs/tags")];
    while let Some(dir) = dirs.pop() {
        for e in fs::read_dir(&dir).into_iter().flatten().flatten() {
            let p = e.path();
            if e.file_type().is_ok_and(|t| t.is_dir()) {
                dirs.push(p);
            } else {
                let target = fs::read_to_string(&p).unwrap_or_default();
                loose.push(format!("{} {}", p.strip_prefix(&common).unwrap_or(&p).display(), target.trim()));
            }
        }
    }
    loose.sort();
    for l in &loose {
        h.field(l);
    }
    if let Ok(packed) = fs::read_to_string(common.join("packed-refs")) {
        for l in packed.lines().filter(|l| l.starts_with('^') || l.contains(" refs/tags/")) {
            h.field(l);
        }
    }
    Some(h.hex())
}

/// One cargo configuration file, and the files it includes (`include = [...]`, resolved from its own directory as
/// cargo does), by content: an included file shapes the build as much as the one naming it. A file reached twice is
/// counted once. Inside the tree it is named by where in the tree, outside it by its path.
fn hash_config(h: &mut Sha256, path: &Path, git_root: &Path, ws_root: &Path, seen: &mut BTreeSet<PathBuf>) -> Option<()> {
    let mut stack = vec![path.to_path_buf()];
    while let Some(path) = stack.pop() {
        let Ok(text) = fs::read(&path) else { continue };
        if !seen.insert(path.canonicalize().unwrap_or_else(|_| path.clone())) {
            continue;
        }
        let shown = path.strip_prefix(git_root).map_or_else(|_| path.to_string_lossy().into_owned(), |r| format!("ws:{}", r.display()));
        h.field(shown.as_bytes());
        h.update(&text);
        // the files its rustflags name (a linker script, a PGO profile) shape the build too
        hash_config_codegen(h, &String::from_utf8_lossy(&text), ws_root)?;
        let Some(doc) = std::str::from_utf8(&text).ok().and_then(|text| toml_edit::Document::parse(text).ok()) else { continue };
        let Some(includes) = doc.get("include").and_then(|i| i.as_array()) else { continue };
        // In the order they are named: the stack gives them back last first.
        let mut nested: Vec<PathBuf> =
            includes.iter().filter_map(|item| item.as_str()).map(|rel| path.parent().unwrap_or(Path::new(".")).join(rel)).collect();
        nested.reverse();
        stack.extend(nested);
    }
    Some(())
}

fn file_sha(path: &Path) -> io::Result<String> {
    let mut f = fs::File::open(path)?;
    let mut h = Sha256::new();
    let mut buf = vec![0u8; 1 << 20];
    loop {
        let n = f.read(&mut buf)?;
        if n == 0 {
            break;
        }
        h.update(&buf[..n]);
    }
    Ok(h.hex())
}

/// Hash the files codegen flags in `flags` name, as the unit key does: `flags` is `RUSTFLAGS` (split on whitespace)
/// or `CARGO_ENCODED_RUSTFLAGS` (split on the 0x1f separator). `None` when a named file cannot be read: no replay.
fn hash_codegen_files(h: &mut Sha256, flags: &str, separator: char, cwd: &Path) -> Option<()> {
    let tokens: Vec<&str> = if separator == '\x1f' {
        flags.split(separator).filter(|t| !t.is_empty()).collect()
    } else {
        flags.split_whitespace().collect()
    };
    let mut i = 0;
    let mut readable = true;
    while i < tokens.len() {
        let token = tokens[i];
        i += 1;
        let (flag, value) = match token {
            "-C" | "--codegen" | "-Z" => {
                let value = tokens.get(i)?;
                i += 1;
                (token, *value)
            }
            _ => match token.strip_prefix("--codegen=") {
                Some(value) => ("--codegen", value),
                None => match token.strip_prefix("-C") {
                    Some(value) => ("-C", value),
                    None => match token.strip_prefix("-Z") {
                        Some(value) => ("-Z", value),
                        None => continue,
                    },
                },
            },
        };
        crate::wrapper::codegen_inputs(flag, value, cwd, |digest| match digest {
            Some(digest) => h.field(digest),
            None => readable = false,
        });
        if !readable {
            return None;
        }
    }
    Some(())
}

/// Hash the files the rustflags a cargo configuration document sets name: `build.rustflags` and each
/// `target.<cfg>.rustflags`, as text or as the list of arguments cargo passes.
fn hash_config_codegen(h: &mut Sha256, text: &str, cwd: &Path) -> Option<()> {
    let Ok(doc) = toml_edit::Document::parse(text) else { return Some(()) };
    let mut flags = Vec::new();
    let mut take = |item: Option<&toml_edit::Item>| {
        match item.and_then(toml_edit::Item::as_value) {
            Some(toml_edit::Value::String(s)) => flags.push(s.value().clone()),
            Some(toml_edit::Value::Array(a)) => flags.push(a.iter().filter_map(|v| v.as_str()).collect::<Vec<_>>().join(" ")),
            _ => {}
        }
    };
    take(doc.get("build").and_then(|b| b.get("rustflags")));
    if let Some(targets) = doc.get("target").and_then(|t| t.as_table_like()) {
        for (_, target) in targets.iter() {
            take(target.get("rustflags"));
        }
    }
    for flags in flags {
        hash_codegen_files(h, &flags, ' ', cwd)?;
    }
    Some(())
}

/// The directory cargo writes this profile's artifacts to, when flint can know it without asking cargo: no config file
/// may name a target directory.
fn profile_dir(target_dir: &Path, profile: &str, targets: &[String]) -> Option<PathBuf> {
    let dir = match profile {
        "dev" | "test" => "debug",
        "bench" => "release",
        other => other,
    };
    match targets {
        [] => Some(target_dir.join(dir)),
        [one] => Some(target_dir.join(one).join(dir)),
        _ => None,
    }
}

impl Replay {
    /// The replay of this build, or `None` when it cannot have one (not a `build`, an output format a replay does not
    /// print, no git work tree, a target directory only cargo knows, ...).
    pub fn plan(parsed: &crate::front::CargoArgs, cwd: &Path, store_root: &Path, config: &str, rustc_version: &str) -> Option<Replay> {
        let began = Instant::now();
        if std::env::var("FLINT_REPLAY").is_ok_and(|v| v == "0") || parsed.no_store || parsed.timings_log.is_some() {
            return None;
        }
        if !matches!(parsed.subcommand.as_deref(), Some("build" | "b")) || !replayable_args(&parsed.cargo) {
            return None;
        }
        let ws_root = crate::front::workspace_root(cwd)?;
        let var = |name: &str| std::env::var_os(name).filter(|v| !v.is_empty());
        let named_target = parsed.cargo.iter().any(|a| a.starts_with("--target-dir"));
        if named_target || crate::front::config_names_target_dir(cwd) {
            return None;
        }
        let target_dir = match var("CARGO_TARGET_DIR").or_else(|| var("CARGO_BUILD_TARGET_DIR")) {
            Some(dir) => cwd.join(dir),
            None => ws_root.join("target"),
        };
        // `--target` on the command line, else Cargo's configuration (`[build]
        // target`, `CARGO_BUILD_TARGET`): Cargo writes the artifacts under the
        // target's directory either way, and a replay that looked in
        // `target/<profile>` would never find them.
        let mut targets = parsed.targets.clone();
        if targets.is_empty() {
            targets = crate::front::configured_targets(parsed).unwrap_or_default();
        }
        let profile_dir = profile_dir(&target_dir, &parsed.profile, &targets)?;
        // A target directory that has built this commit goes to cargo, whatever it holds: an edit loop, a changed
        // variable or a changed ignored file is cargo's to see, and cargo tracks them all. Replay is for a target that
        // has not built this commit (a new checkout, `rm -rf target`, HEAD moved). No git process runs.
        let head = head_commit(cwd);
        let head_file = profile_dir.join(".flint-replay-head");
        if head.is_some() && fs::read_to_string(&head_file).ok().as_deref() == head.as_deref() {
            return None;
        }
        // The commit names the tree (a second checkout of the same commit replays; two commits with one tree do not).
        let commit = head.clone()?;
        let git_root = cwd.ancestors().find(|d| d.join(".git").exists())?.canonicalize().ok()?;
        let cwd_real = cwd.canonicalize().ok()?;
        let mut h = Sha256::new();
        h.field(FORMAT);
        h.field(&commit);
        h.field(cwd_real.strip_prefix(&git_root).ok()?.to_string_lossy().as_bytes());
        // The lockfile names every dependency's version. Without one cargo resolves them again, perhaps to others; one
        // git ignores is not in the commit, so its bytes are.
        h.field("Cargo.lock");
        h.update(&fs::read(ws_root.join("Cargo.lock")).ok()?);
        let mut seen = BTreeSet::new();
        let mut args = parsed.cargo.iter().map(String::as_str);
        while let Some(arg) = args.next() {
            h.field(arg);
            // `--config <file>`: what the file says, not only its name
            let value = if arg == "--config" { args.clone().next() } else { arg.strip_prefix("--config=") };
            if let Some(v) = value {
                hash_config(&mut h, &cwd.join(v), &git_root, &ws_root, &mut seen)?;
                if !cwd.join(v).is_file()
                    && let Some((key, value)) = v.split_once('=')
                {
                    // an inline override (`--config KEY=VALUE`): the files it names
                    hash_config_codegen(&mut h, &format!("{key} = {value}"), &ws_root)?;
                }
            }
        }
        h.field(&parsed.profile);
        for t in &targets {
            h.field(t);
        }
        h.field(rustc_version);
        h.field(config);
        let exe = std::env::current_exe().ok()?;
        let md = fs::metadata(&exe).ok()?;
        h.field(&format!("{} {} {:?}", exe.display(), md.len(), md.modified().ok()));
        let env = shaped_env(std::env::vars_os());
        for (k, v) in &env {
            h.field(k.to_string_lossy().as_bytes());
            h.field(v.to_string_lossy().as_bytes());
            // Codegen flags in these name files (a linker script, a PGO profile): hash them as the unit key does.
            // A value that is not text cannot be split into flags: build instead.
            let separator = match k.to_str() {
                // Cargo reads the encoded variable instead when it is set.
                Some("RUSTFLAGS") if !env.contains_key(OsStr::new("CARGO_ENCODED_RUSTFLAGS")) => ' ',
                Some("CARGO_ENCODED_RUSTFLAGS") => '\x1f',
                _ => continue,
            };
            hash_codegen_files(&mut h, v.to_str()?, separator, &ws_root)?;
        }
        let cargo_home = var("CARGO_HOME").map(PathBuf::from).or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".cargo")));
        // Cargo's configuration from the invocation directory up and in $CARGO_HOME, by content (a file git ignores is
        // not in the commit): inside the tree named by where in the tree, outside it by its path.
        let configs = cwd_real.ancestors().map(|d| d.join(".cargo")).chain(cargo_home.iter().cloned());
        for dir in configs {
            for name in ["config.toml", "config"] {
                hash_config(&mut h, &dir.join(name), &git_root, &ws_root, &mut seen)?;
            }
        }
        h.field(std::env::consts::OS);
        h.field(std::env::consts::ARCH);
        if let Ok(os) = fs::read("/etc/os-release") {
            h.update(&os);
        }
        let key = h.hex();
        let mut b = Sha256::new();
        b.field(&key);
        b.field(git_root.to_string_lossy().as_bytes());
        let mut replay = Replay {
            key,
            bound_key: b.hex(),
            store_root: store_root.to_path_buf(),
            git_root,
            ws_root,
            target_dir,
            profile_dir,
            profile: parsed.profile.clone(),
            quiet: parsed.quiet,
            plan_ms: 0.0,
            clean_note: String::new(),
            head,
            found: None,
        };
        replay.found = [&replay.key, &replay.bound_key]
            .into_iter()
            .map(|k| replay.record_path(k))
            .find_map(|p| fs::read_to_string(&p).ok().and_then(|t| Record::parse(&t)).map(|r| (p, r)));
        // Only a clean tree is replayed (and recorded): the commit then names every file the checkout holds, wherever
        // it is. A record names the commit's tree, which lets the index answer without starting git.
        let checked = Instant::now();
        let target_rel = real_path(&replay.target_dir).and_then(|t| t.strip_prefix(&replay.git_root).ok().map(|r| r.as_os_str().as_bytes().to_vec()));
        let (verdict, hashed) = match (replay.found.as_ref().and_then(|(_, r)| r.tree.as_deref()), git_dir(cwd)) {
            (Some(tree), Some(gd)) => crate::clean::check(&replay.git_root, &gd, tree, target_rel.as_slice()),
            _ => (Verdict::Unknown, 0),
        };
        let clean = match verdict {
            Verdict::Clean => true,
            Verdict::Never => false,
            Verdict::Unknown => status_clean(&replay.git_root, target_rel.as_deref())?,
        };
        if !clean {
            // the builds that follow at this commit (an edit loop) go to cargo without this check
            let _ = fs::create_dir_all(&replay.profile_dir).and_then(|_| fs::write(&head_file, &commit));
            return None;
        }
        replay.clean_note = match verdict {
            Verdict::Clean => format!("clean by the index in {:.1} ms, {hashed} file(s) hashed", checked.elapsed().as_secs_f64() * 1e3),
            _ => format!("clean by git status in {:.1} ms", checked.elapsed().as_secs_f64() * 1e3),
        };
        replay.plan_ms = began.elapsed().as_secs_f64() * 1e3;
        Some(replay)
    }

    fn record_path(&self, key: &str) -> PathBuf {
        self.store_root.join("replay").join(&key[..2]).join(key)
    }

    /// An artifact kept by its content in the store's unified `v1/blobs/` pool,
    /// avoiding duplicate blob storage between unit builds and whole-build replay.
    fn blob_path(&self, sha: &str) -> PathBuf {
        self.store_root.join("v1").join("blobs").join(&sha[..2]).join(sha)
    }

    /// Put the artifacts of an earlier build with this key back, and say so as cargo would. `None` when there is no
    /// such build, or something the key cannot see has changed since: then cargo builds.
    pub fn try_replay(&self) -> Option<i32> {
        let t = Instant::now();
        let (record_path, rec) = self.found.as_ref()?;
        for (name, value) in &rec.env {
            if std::env::var_os(name).map(|v| v.to_string_lossy().into_owned()) != *value {
                trace(&format!("not replayed: {name} differs from the recorded build"));
                return None;
            }
        }
        for (path, recorded) in &rec.inputs {
            if let Some(what) = path.strip_prefix("git:") {
                if git_state(&self.git_root, what == "branch").as_ref() != Some(recorded) {
                    trace("not replayed: git's commit, tags or branch differ from the recorded build");
                    return None;
                }
                continue;
            }
            let real = match path.strip_prefix("ws:") {
                Some(rel) => self.git_root.join(rel),
                None => PathBuf::from(path),
            };
            if input_value(&real, &self.target_dir).as_ref() != Some(recorded) {
                trace(&format!("not replayed: {} differs from the recorded build", real.display()));
                return None;
            }
        }
        // A blob that is not the size it was kept at is not the build's: build instead.
        for a in &rec.artifacts {
            let blob = self.blob_path(&a.sha);
            if fs::metadata(&blob).map(|m| m.len()).ok() != Some(a.size) {
                trace(&format!("not replayed: {} is damaged", blob.display()));
                return None;
            }
        }
        let checked = t.elapsed();
        fs::create_dir_all(&self.profile_dir).ok()?;
        for a in &rec.artifacts {
            let blob = self.blob_path(&a.sha);
            let dest = self.profile_dir.join(&a.rel);
            let tmp = self.profile_dir.join(format!(".flint-replay-{}-{}-{}", std::process::id(), nonce(), a.rel));
            // Copy-on-write clone (APFS clonefile / Linux FICLONE), falling back
            // to a plain copy. Never hard-link into the store: post-build tools
            // (`chmod +w`, `codesign`, `strip`, `patchelf`) mutate the artifact
            // in place, which through a hard link corrupts the shared store blob
            // for every other checkout on the machine.
            use std::os::unix::fs::PermissionsExt;
            crate::store::clone_or_copy(&blob, &tmp).ok()?;
            // What reaches target/ is checked like a unit restore: a blob whose
            // content is not what its name says (bit rot, a same-size overwrite)
            // is not the build's, whatever FLINT_STORE_VERIFY says about
            // quarantining it.
            if file_sha(&tmp).ok().as_deref() != Some(a.sha.as_str()) {
                let _ = fs::remove_file(&tmp);
                trace(&format!("not replayed: {} is damaged", blob.display()));
                return None;
            }
            if fs::set_permissions(&tmp, fs::Permissions::from_mode(if a.exec { 0o755 } else { 0o644 })).is_err() {
                let _ = fs::remove_file(&tmp);
                return None;
            }
            if fs::rename(&tmp, &dest).is_err() {
                let _ = fs::remove_file(&tmp);
                return None;
            }
        }
        // later builds at this commit go to cargo; the record was used now (`flint store gc` ages records by use)
        if let Some(h) = &self.head {
            let _ = fs::write(self.profile_dir.join(".flint-replay-head"), h);
        }
        let _ = fs::File::options().write(true).open(record_path).and_then(|f| f.set_modified(SystemTime::now()));
        if std::env::var_os("FLINT_REPLAY_TRACE").is_some() {
            eprintln!(
                "flint: replay: plan {:.1} ms ({}), checks {:.1} ms, artifacts {:.1} ms",
                self.plan_ms,
                self.clean_note,
                checked.as_secs_f64() * 1e3,
                (t.elapsed() - checked).as_secs_f64() * 1e3
            );
        }
        if !self.quiet {
            eprintln!(
                "    Finished `{}` profile target(s) in {:.2}s (flint: replayed a build of this tree, {} artifact(s))",
                if self.profile == "dev" { "dev" } else { &self.profile },
                t.elapsed().as_secs_f64(),
                rec.artifacts.len()
            );
        }
        Some(0)
    }

    /// After a successful build: the builds that follow at this commit go to cargo, and the build is kept for replay
    /// with the artifacts cargo names. `list` runs the same command with `--message-format=json` (everything fresh
    /// now) and returns what cargo printed. A build that replaced a record whose inputs differed records again: the
    /// latest build of a key wins.
    pub fn after_build(&self, list: impl FnOnce() -> Option<String>) {
        if let Some(h) = &self.head {
            let _ = fs::write(self.profile_dir.join(".flint-replay-head"), h);
        }
        let t = Instant::now();
        let Some(json) = list() else { return trace("not recorded: cargo did not list the artifacts") };
        let Some(names) = artifact_names(&json, &self.profile_dir) else {
            return trace("not recorded: cargo named a runnable artifact outside the profile directory");
        };
        if names.is_empty() {
            return trace("not recorded: cargo named no artifact in the profile directory");
        }
        match self.keep(&names) {
            Ok(()) => trace(&format!("recorded {} artifact(s) in {:.1} ms", names.len(), t.elapsed().as_secs_f64() * 1e3)),
            Err(e) => trace(&format!("not recorded: {e}")),
        }
    }

    fn keep(&self, names: &[String]) -> Result<(), String> {
        let root = self.git_root.to_string_lossy().into_owned();
        let (inputs, env) = self.unseen_inputs(names)?;
        let mut artifacts = Vec::new();
        let mut bound = false;
        for name in names {
            let (out, has_root) = self.ingest(&self.profile_dir.join(name), name, root.as_bytes()).map_err(|e| format!("{name}: {e}"))?;
            bound |= has_root;
            artifacts.push(out);
        }
        // An input outside the tree is named by its absolute path. Another checkout at
        // another path may read another file through the same relative name (an
        // `include_str!` beside the tree, a path dependency), so the record is only
        // good where it was made.
        bound |= inputs.iter().any(|(path, _)| !path.starts_with("ws:") && !path.starts_with("git:"));
        // the commit's tree, which a later checkout's index is compared with
        let tree = self
            .head
            .as_deref()
            .and_then(|c| git(&self.git_root, &["rev-parse", "--verify", "--quiet", &format!("{c}^{{tree}}")]))
            .map(|o| String::from_utf8_lossy(&o).trim().to_string())
            .filter(|t| is_oid(t));
        let rec = Record { tree, artifacts, inputs, env };
        let path = self.record_path(if bound { &self.bound_key } else { &self.key });
        let write = || -> io::Result<()> {
            crate::store::create_private_dir_all(path.parent().unwrap())?;
            let tmp = path.with_extension(format!("tmp-{}-{}", std::process::id(), nonce()));
            crate::store::create_private_file(&tmp)?.write_all(rec.to_text().as_bytes())?;
            fs::rename(&tmp, &path).inspect_err(|_| {
                let _ = fs::remove_file(&tmp);
            })
        };
        write().map_err(|e| format!("{}: {e}", path.display()))
    }

    /// Keep one artifact as a read-only blob named by its content, in one pass over it: hash, copy, and look for the
    /// checkout's own path (an artifact that holds it is bound to the checkout).
    fn ingest(&self, path: &Path, name: &str, root: &[u8]) -> io::Result<(Output, bool)> {
        use std::os::unix::fs::PermissionsExt;
        let md = fs::metadata(path)?;
        let exec = md.permissions().mode() & 0o111 != 0;
        let dir = self.store_root.join("v1").join("tmp");
        crate::store::create_private_dir_all(&dir)?;
        let tmp = dir.join(format!(".replay-{}-{}", std::process::id(), nonce()));
        let mut dst = crate::store::create_private_file(&tmp)?;
        let copied = (|| -> io::Result<(String, bool)> {
            let mut src = fs::File::open(path)?;
            let mut h = Sha256::new();
            let mut buf = vec![0u8; 1 << 20];
            let mut edge: Vec<u8> = Vec::new();
            let mut has_root = false;
            loop {
                let n = src.read(&mut buf)?;
                if n == 0 {
                    break;
                }
                let chunk = &buf[..n];
                h.update(chunk);
                dst.write_all(chunk)?;
                if !has_root && !root.is_empty() {
                    // across the previous chunk's end, then within this one
                    edge.extend_from_slice(&chunk[..chunk.len().min(root.len() - 1)]);
                    has_root = memchr::memmem::find(&edge, root).is_some() || memchr::memmem::find(chunk, root).is_some();
                    edge.clear();
                    edge.extend_from_slice(&chunk[chunk.len().saturating_sub(root.len() - 1)..]);
                }
            }
            Ok((h.hex(), has_root))
        })();
        drop(dst);
        let (sha, has_root) = copied.inspect_err(|_| {
            let _ = fs::remove_file(&tmp);
        })?;
        let blob = self.blob_path(&sha);
        if blob.exists() {
            let _ = fs::remove_file(&tmp);
        } else {
            crate::store::create_private_dir_all(blob.parent().unwrap())?;
            fs::set_permissions(&tmp, fs::Permissions::from_mode(if exec { 0o555 } else { 0o444 }))?;
            fs::rename(&tmp, &blob)?;
        }
        Ok((Output { rel: name.to_string(), sha, size: md.len(), exec }, has_root))
    }

    /// What the key cannot see, in every target layout cargo has used: the files the artifacts were built from that
    /// git does not hold, and the environment variables the build read.
    fn unseen_inputs(&self, names: &[String]) -> Result<(Vec<(String, String)>, Vec<(String, Option<String>)>), String> {
        let tracked: std::collections::HashSet<Vec<u8>> = git(&self.git_root, &["ls-files", "-z"])
            .ok_or("git ls-files failed")?
            .split(|&b| b == 0)
            .filter(|p| !p.is_empty())
            .map(<[u8]>::to_vec)
            .collect();
        // Files: cargo's dep-info beside each top-level artifact names every file it was built from, the files build
        // scripts watch included, by absolute path. An artifact without one cannot be vouched for.
        let mut paths: BTreeSet<PathBuf> = BTreeSet::new();
        for name in names {
            let stem = Path::new(name).file_stem().ok_or("an artifact without a name")?;
            let mut d = stem.to_os_string();
            d.push(".d");
            let text = fs::read_to_string(self.profile_dir.join(&d)).map_err(|e| format!("cargo's dep-info for {name}: {e}"))?;
            for line in text.lines() {
                let Some((_, deps)) = line.split_once(": ") else { continue };
                for dep in split_deps(deps) {
                    let dep = PathBuf::from(dep);
                    if dep.is_absolute() {
                        paths.insert(dep);
                    } else if self.ws_root.join(&dep).exists() {
                        paths.insert(self.ws_root.join(dep));
                    } else {
                        return Err(format!("{} in cargo's dep-info has no known base", dep.display()));
                    }
                }
            }
        }
        // Variables: rustc's dep-info for each unit names those env! and option_env! read (deps/ in cargo's old
        // layout, build/<package>/<hash>/out/ in the new one); build scripts name theirs with rerun-if-env-changed
        // (build/<package>-<hash>/output, or build/<package>/<hash>/run/stdout). Names from stale units only make a
        // replay more careful.
        let branch = head_branch(&self.git_root);
        let (env, names_branch, watched) = unseen_from_dirs(&dep_dirs(&self.target_dir, &self.profile_dir), branch.as_deref(), &self.ws_root)?;
        let home = std::env::var_os("CARGO_HOME").map(PathBuf::from).or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".cargo")));
        let target = real_path(&self.target_dir).unwrap_or_else(|| self.target_dir.clone());
        let immutable = |p: &Path| {
            p.starts_with(&target)
                || home.as_ref().is_some_and(|h| p.starts_with(h.join("registry")) || p.starts_with(h.join("git")))
                || (p.components().any(|c| c.as_os_str() == "toolchains") && {
                    let s = p.to_string_lossy();
                    s.contains("/rustup/") || s.contains("/.rustup/")
                })
        };
        // git's own files (the worktree's `.git` pointer, HEAD, refs, packed-refs) stand for where the checkout is,
        // which one value says the same in every worktree of the repository
        let dot_git = self.git_root.join(".git");
        let common = git_dir(&self.git_root).map(|g| common_dir(&g)).and_then(|c| c.canonicalize().ok());
        let mut reads_git = false;
        let mut inputs = Vec::new();
        let mut read: BTreeSet<PathBuf> = BTreeSet::new();
        for p in paths.into_iter().chain(watched) {
            let p = real_path(&p).unwrap_or(p);
            if immutable(&p) {
                continue;
            }
            if p == dot_git || common.as_ref().is_some_and(|c| p.starts_with(c)) {
                reads_git = true;
                continue;
            }
            let name = match p.strip_prefix(&self.git_root) {
                Ok(rel) if tracked.contains(rel.as_os_str().as_bytes()) => continue,
                Ok(rel) => format!("ws:{}", rel.display()),
                Err(_) => p.to_string_lossy().into_owned(),
            };
            let value = input_value(&p, &self.target_dir).ok_or_else(|| format!("cannot read {}", p.display()))?;
            read.insert(p);
            inputs.push((name, value));
        }
        // The manifest of a package chooses the features, dependencies and cfg its sources are
        // compiled with. rustc's dep-info names the sources and not it, and Cargo.lock names
        // versions, not feature sets: a path dependency's default features can change with no
        // lockfile change. The nearest manifest above a file the build read is an input too,
        // unless git or the store already names it.
        let manifests: BTreeSet<PathBuf> = read
            .iter()
            .filter_map(|p| p.ancestors().map(|d| d.join("Cargo.toml")).find(|m| m.is_file()))
            .collect();
        for manifest in manifests {
            let manifest = real_path(&manifest).unwrap_or(manifest);
            if immutable(&manifest) {
                continue;
            }
            let name = match manifest.strip_prefix(&self.git_root) {
                Ok(rel) if tracked.contains(rel.as_os_str().as_bytes()) => continue,
                Ok(rel) => format!("ws:{}", rel.display()),
                Err(_) => manifest.to_string_lossy().into_owned(),
            };
            if inputs.iter().any(|(n, _)| n == &name) {
                continue;
            }
            let value = input_value(&manifest, &self.target_dir).ok_or_else(|| format!("cannot read {}", manifest.display()))?;
            inputs.push((name, value));
        }
        if reads_git {
            let what = if names_branch { "git:branch" } else { "git:" };
            inputs.push((what.to_string(), git_state(&self.git_root, names_branch).ok_or("cannot read git's state")?));
        }
        Ok((inputs, env.into_iter().collect()))
    }
}

/// Where cargo writes what a replay reads besides the artifacts: the profile directory, and with `--target` the
/// host profile directory too. Cargo builds host units (build scripts, proc macros) for the host even when it
/// builds the workspace for another target, and puts them in `target/<profile>` while the target's own units go
/// to `target/<target>/<profile>`: what a host unit read (an `env!` in a build script, a file it includes) can
/// change what the target artifacts contain.
fn dep_dirs(target_dir: &Path, profile_dir: &Path) -> Vec<PathBuf> {
    let mut dirs = vec![profile_dir.to_path_buf()];
    if let Some(profile) = profile_dir.file_name() {
        let host = target_dir.join(profile);
        if host != profile_dir {
            dirs.push(host);
        }
    }
    dirs
}

/// The environment variables rustc or a build script named in every `.d`, `output` and `stdout` file below
/// `dirs`, whether a build script printed `branch`'s name, and the paths build scripts make inputs: the files
/// they watch with `rerun-if-changed` and the directories they tell the linker to search (a relative one is
/// `ws_root`'s).
#[allow(clippy::type_complexity)]
fn unseen_from_dirs(dirs: &[PathBuf], branch: Option<&str>, ws_root: &Path) -> Result<(BTreeMap<String, Option<String>>, bool, BTreeSet<PathBuf>), String> {
    let mut env: BTreeMap<String, Option<String>> = BTreeMap::new();
    let mut keep_var = |name: &str| {
        // what cargo or flint set comes from the manifests and the key
        if !name.is_empty() && !name.starts_with("CARGO_") && !name.starts_with("__FLINT_") {
            env.insert(name.to_string(), std::env::var_os(name).map(|v| v.to_string_lossy().into_owned()));
        }
    };
    let mut names_branch = false;
    let mut watched: BTreeSet<PathBuf> = BTreeSet::new();
    let mut dirs = dirs.to_vec();
    while let Some(dir) = dirs.pop() {
        let entries = fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        for e in entries {
            let e = e.map_err(|e| format!("{}: {e}", dir.display()))?;
            let p = e.path();
            let ft = e.file_type().map_err(|e| format!("{}: {e}", p.display()))?;
            if ft.is_dir() {
                if e.file_name() != "incremental" {
                    dirs.push(p);
                }
                continue;
            }
            let script = (e.file_name() == "output" || e.file_name() == "stdout") && p.components().any(|c| c.as_os_str() == "build");
            if !(script || p.extension().is_some_and(|x| x == "d")) {
                continue;
            }
            // Bytes, not text: a path or a value cargo printed need not be UTF-8, and one that is not
            // must not make the whole file unreadable. A line that is not UTF-8 is ignored unless it is
            // a directive read here, which then declines the record: an input that cannot be compared
            // must not replay. A file that cannot be read is not skipped either.
            let data = fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?;
            let mut text = String::with_capacity(data.len());
            for line in data.split(|&b| b == b'\n') {
                let line = line.strip_suffix(b"\r").unwrap_or(line);
                match std::str::from_utf8(line) {
                    Ok(line) => {
                        text.push_str(line);
                        text.push('\n');
                    }
                    Err(_) if line.starts_with(b"cargo:") || line.starts_with(b"# env-dep:") => {
                        return Err(format!("{}: a directive that is not UTF-8", p.display()));
                    }
                    Err(_) => {}
                }
            }
            if script && branch.is_some_and(|b| memchr::memmem::find(&data, b.as_bytes()).is_some()) {
                // a build script printed the branch's name: the branch is one of its inputs
                names_branch = true;
            }
            if script {
                // a watched file runs the build script again, and what it then prints can change the artifacts
                watched.extend(watched_paths(&p, &text)?);
                // what the linker finds in a search directory is part of the artifact, and no dep-info lists it
                watched.extend(link_search_paths(&text, ws_root));
            }
            for line in text.lines() {
                if let Some(dep) = line.strip_prefix("# env-dep:") {
                    keep_var(dep.split('=').next().unwrap_or_default());
                } else if let Some(name) = line.strip_prefix("cargo::rerun-if-env-changed=").or_else(|| line.strip_prefix("cargo:rerun-if-env-changed=")) {
                    keep_var(name.trim());
                }
            }
        }
    }
    Ok((env, names_branch, watched))
}

/// The artifacts cargo's JSON names in the profile directory (binaries, uplifted libraries; never dep-info), or
/// `None` when it names a runnable artifact outside it (`--examples` keeps them in `examples/`, `--tests` in
/// `deps/`): a record of only some of a build's artifacts would later replay as the whole build, and the rest
/// would be missing from the target directory while the replay reports success.
fn artifact_names(cargo_json: &str, profile_dir: &Path) -> Option<Vec<String>> {
    let dir = profile_dir.canonicalize().unwrap_or_else(|_| profile_dir.to_path_buf());
    let mut names = Vec::new();
    for line in cargo_json.lines().filter(|l| l.contains("\"compiler-artifact\"")) {
        let Ok(v) = serde_json::from_str::<serde_json::Value>(line) else { continue };
        if let Some(exe) = v["executable"].as_str() {
            let parent = Path::new(exe).parent().map(|d| d.canonicalize().unwrap_or_else(|_| d.to_path_buf()));
            if parent.as_deref() != Some(dir.as_path()) {
                return None;
            }
        }
        for f in v["filenames"].as_array().into_iter().flatten().filter_map(|f| f.as_str()) {
            let p = Path::new(f);
            let parent = p.parent().map(|d| d.canonicalize().unwrap_or_else(|_| d.to_path_buf()));
            if parent.as_deref() == Some(dir.as_path())
                && let Some(n) = p.file_name().and_then(|n| n.to_str())
                && !n.ends_with(".d")
                && !n.starts_with('.')
                && !names.iter().any(|x: &String| x == n)
            {
                names.push(n.to_string());
            }
        }
    }
    Some(names)
}

/// What an input is now: its content's SHA-256, `dir:` and a digest of everything under it, or `-` when there is
/// nothing there. `None` when it cannot be read, or is a directory too large to hash on every replay.
fn input_value(path: &Path, target_dir: &Path) -> Option<String> {
    match fs::metadata(path) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => Some("-".to_string()),
        Err(_) => None,
        Ok(md) if md.is_dir() => dir_digest(path, target_dir).map(|d| format!("dir:{d}")),
        Ok(_) => file_sha(path).ok(),
    }
}

/// Every name, link and file content under a directory (but a target directory and `.git`), in one digest.
fn dir_digest(root: &Path, target_dir: &Path) -> Option<String> {
    let mut entries: Vec<(PathBuf, String)> = Vec::new();
    let mut dirs = vec![PathBuf::new()];
    let mut bytes = 0u64;
    while let Some(rel) = dirs.pop() {
        for e in fs::read_dir(root.join(&rel)).ok()? {
            let e = e.ok()?;
            let rel = rel.join(e.file_name());
            let full = root.join(&rel);
            let ft = e.file_type().ok()?;
            if ft.is_dir() {
                if e.file_name() != ".git" && full != target_dir {
                    dirs.push(rel.clone());
                    entries.push((rel, "d".to_string()));
                }
            } else if ft.is_symlink() {
                entries.push((rel, format!("l{}", fs::read_link(&full).ok()?.display())));
            } else {
                bytes += e.metadata().ok()?.len();
                entries.push((rel, file_sha(&full).ok()?));
            }
            if entries.len() > 20_000 || bytes > 1 << 30 {
                return None;
            }
        }
    }
    entries.sort();
    let mut h = Sha256::new();
    for (p, v) in &entries {
        h.field(p.to_string_lossy().as_bytes());
        h.field(v);
    }
    Some(h.hex())
}

/// A temporary name no other process picks.
fn nonce() -> u128 {
    SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos())
}


/// The replay part of a store, for `flint store verify` and `gc`: every record (where, when last used, size, and the
/// blobs it names when it parses) and every blob (where, its name, when written, size). Temporary files left by a
/// crash appear as blobs with an empty name, which no record names.
pub(crate) struct Kept {
    pub records: Vec<(PathBuf, SystemTime, u64, Option<Vec<String>>)>,
    pub blobs: Vec<(PathBuf, String, SystemTime, u64)>,
}

pub(crate) fn kept(store_root: &Path) -> Kept {
    let root = store_root.join("replay");
    let mut kept = Kept { records: Vec::new(), blobs: Vec::new() };
    let entries = |dir: &Path| fs::read_dir(dir).into_iter().flatten().flatten().collect::<Vec<_>>();
    for shard in entries(&root) {
        let is_blobs = shard.file_name() == "blobs";
        for sub in entries(&shard.path()) {
            let files = if is_blobs && sub.file_type().is_ok_and(|t| t.is_dir()) { entries(&sub.path()) } else { vec![sub] };
            for f in files {
                let Ok(md) = f.metadata() else { continue };
                if !md.is_file() {
                    continue;
                }
                let (path, when, len) = (f.path(), md.modified().unwrap_or(SystemTime::UNIX_EPOCH), md.len());
                let name = f.file_name().to_string_lossy().into_owned();
                if is_blobs {
                    kept.blobs.push((path, if crate::store::valid_blob_id(&name) { name } else { String::new() }, when, len));
                } else if crate::store::valid_blob_id(&name) {
                    let shas = fs::read_to_string(&path).ok().and_then(|t| Record::parse(&t)).map(|r| r.artifacts.into_iter().map(|a| a.sha).collect());
                    kept.records.push((path, when, len, shas));
                } else {
                    kept.blobs.push((path, String::new(), when, len));
                }
            }
        }
    }
    kept
}

/// Whether a blob still holds the content its name says.
pub(crate) fn blob_intact(path: &Path, name: &str) -> io::Result<bool> {
    file_sha(path).map(|sha| sha == name)
}

/// The paths of one dep-info line's right-hand side (`\ ` is a space inside a path).
fn split_deps(deps: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut chars = deps.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '\\' if chars.peek() == Some(&' ') => {
                cur.push(' ');
                chars.next();
            }
            ' ' => {
                if !cur.is_empty() {
                    out.push(std::mem::take(&mut cur));
                }
            }
            c => cur.push(c),
        }
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    out
}

/// The link search directories a build script's output names,
/// `cargo:rustc-link-search=[KIND=]PATH` (`cargo::` too). The linker resolves
/// libraries there, so their content is part of the artifact, and no dep-info
/// lists it. A relative path is the workspace root's, where rustc runs.
fn link_search_paths(text: &str, ws_root: &Path) -> Vec<PathBuf> {
    let mut out: Vec<PathBuf> = Vec::new();
    for line in text.lines() {
        let Some(directive) = line.trim_ascii_start().strip_prefix("cargo:") else { continue };
        let Some(arg) = directive.strip_prefix(':').unwrap_or(directive).strip_prefix("rustc-link-search=") else { continue };
        let arg = arg.trim();
        let path = match arg.split_once('=') {
            Some(("all" | "native" | "dependency" | "crate" | "framework", path)) => path,
            _ => arg,
        };
        let path = path.trim();
        if path.is_empty() {
            continue;
        }
        let path = if Path::new(path).is_absolute() { PathBuf::from(path) } else { ws_root.join(path) };
        if !out.contains(&path) {
            out.push(path);
        }
    }
    out
}

/// What a build script's output watches: `cargo:rerun-if-changed=PATH` (or `cargo::`) names a file or a directory
/// whose change runs the script again, and what it prints then can change the artifacts. Cargo runs the script in
/// its package root, which a relative path is relative to.
fn watched_paths(script: &Path, text: &str) -> Result<Vec<PathBuf>, String> {
    let mut out: Vec<PathBuf> = Vec::new();
    let mut root: Option<Option<PathBuf>> = None;
    for line in text.lines() {
        let Some(directive) = line.trim_ascii_start().strip_prefix("cargo:") else { continue };
        let Some(path) = directive.strip_prefix(':').unwrap_or(directive).strip_prefix("rerun-if-changed=") else { continue };
        let path = path.trim();
        if path.is_empty() {
            continue;
        }
        let path = Path::new(path);
        let path = if path.is_absolute() {
            path.to_path_buf()
        } else {
            let root = root.get_or_insert_with(|| script_package_root(script));
            let root = root
                .as_ref()
                .ok_or_else(|| format!("cargo:rerun-if-changed={}: cannot place the build script's package", path.display()))?;
            root.join(path)
        };
        if !out.contains(&path) {
            out.push(path);
        }
    }
    Ok(out)
}

/// The package root a build script ran in: cargo runs it there, and the script's dep-info names its own sources,
/// so the manifest nearest above them is the package's. A generated file under the target directory is no source.
fn script_package_root(script: &Path) -> Option<PathBuf> {
    let build = script.ancestors().find(|a| a.file_name().and_then(|n| n.to_str()) == Some("build"))?;
    let profile = build.parent()?;
    // run/stdout keeps the script's output in its run hash directory, while the script's own dep-info is in the
    // compile hash directory beside it; an older layout has output and dep-info in one hash directory.
    let scan = if script.file_name().and_then(|n| n.to_str()) == Some("stdout") { script.parent()?.parent()?.parent()? } else { script.parent()? };
    let mut roots: BTreeMap<PathBuf, usize> = BTreeMap::new();
    let mut dirs = vec![(scan.to_path_buf(), 0usize)];
    while let Some((dir, depth)) = dirs.pop() {
        if depth > 4 {
            continue;
        }
        for e in fs::read_dir(&dir).into_iter().flatten().flatten() {
            let p = e.path();
            let Ok(ft) = e.file_type() else { continue };
            if ft.is_dir() {
                dirs.push((p, depth + 1));
            } else if p.extension().is_some_and(|x| x == "d") {
                let Ok(text) = fs::read_to_string(&p) else { continue };
                for line in text.lines() {
                    let Some((_, deps)) = line.split_once(": ") else { continue };
                    for dep in split_deps(deps) {
                        let dep = Path::new(&dep);
                        if !dep.is_absolute() || dep.starts_with(profile) {
                            continue;
                        }
                        if let Some(root) = dep.ancestors().find(|a| a.join("Cargo.toml").is_file()) {
                            *roots.entry(root.to_path_buf()).or_default() += 1;
                        }
                    }
                }
            }
        }
    }
    let mut best: Option<(PathBuf, usize)> = None;
    let mut tie = false;
    for (root, n) in roots {
        match &best {
            Some((_, seen)) if *seen > n => {}
            Some((_, seen)) if *seen == n => tie = true,
            _ => {
                best = Some((root, n));
                tie = false;
            }
        }
    }
    if tie { None } else { best.map(|(root, _)| root) }
}

fn is_oid(s: &str) -> bool {
    s.len() == 40 && s.bytes().all(|b| b.is_ascii_hexdigit())
}

/// One build's record: its commit's tree, its artifacts, and what to compare before replaying them.
#[derive(Debug, PartialEq, Eq)]
struct Record {
    tree: Option<String>,
    artifacts: Vec<Output>,
    inputs: Vec<(String, String)>,
    env: Vec<(String, Option<String>)>,
}

impl Record {
    fn to_text(&self) -> String {
        let mut s = format!("{FORMAT}\n");
        if let Some(t) = &self.tree {
            s += &format!("tree\t{t}\n");
        }
        for a in &self.artifacts {
            s += &format!("artifact\t{}\t{}\t{}\t{}\n", esc(&a.rel), a.sha, a.size, if a.exec { "x" } else { "-" });
        }
        for (p, sha) in &self.inputs {
            s += &format!("input\t{}\t{sha}\n", esc(p));
        }
        for (name, value) in &self.env {
            match value {
                Some(v) => s += &format!("env\t{}\t={}\n", esc(name), esc(v)),
                None => s += &format!("env\t{}\t-\n", esc(name)),
            }
        }
        s
    }

    fn parse(text: &str) -> Option<Record> {
        let mut lines = text.lines();
        if lines.next()? != FORMAT {
            return None;
        }
        let mut rec = Record { tree: None, artifacts: vec![], inputs: vec![], env: vec![] };
        for line in lines {
            let f: Vec<&str> = line.split('\t').collect();
            match f.as_slice() {
                ["tree", t] if is_oid(t) => rec.tree = Some(t.to_string()),
                ["artifact", rel, sha, size, exec] => {
                    let rel = unesc(rel);
                    // a name inside the profile directory, and a blob name that cannot lead out of the store
                    if rel.is_empty() || rel.contains('/') || rel.starts_with('.') || !crate::store::valid_blob_id(sha) {
                        return None;
                    }
                    rec.artifacts.push(Output { rel, sha: sha.to_string(), size: size.parse().ok()?, exec: *exec == "x" })
                }
                ["input", path, value]
                    if *value == "-" || crate::store::valid_blob_id(value) || value.strip_prefix("dir:").is_some_and(crate::store::valid_blob_id) =>
                {
                    rec.inputs.push((unesc(path), value.to_string()))
                }
                ["env", name, value] => rec.env.push((unesc(name), value.strip_prefix('=').map(unesc))),
                _ => return None,
            }
        }
        (!rec.artifacts.is_empty()).then_some(rec)
    }
}

fn esc(s: &str) -> String {
    s.replace('\\', "\\\\").replace('\t', "\\t").replace('\n', "\\n").replace('\r', "\\r")
}

fn unesc(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('t') => out.push('\t'),
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some(other) => out.push(other),
                None => out.push('\\'),
            }
        } else {
            out.push(c);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Tests that change the process environment, or read it while another does.
    static ENV: std::sync::Mutex<()> = std::sync::Mutex::new(());

    #[test]
    fn a_record_reads_back_as_written() {
        let rec = Record {
            tree: Some("ef".repeat(20)),
            artifacts: vec![Output { rel: "rg".into(), sha: "ab".repeat(32), size: 42, exec: true }],
            inputs: vec![("ws:gen/out.rs".into(), "cd".repeat(32)), ("/usr/include/zlib.h".into(), "-".into())],
            env: vec![("OPENSSL_DIR".into(), Some("/opt/ssl\tx".into())), ("NOPE".into(), None)],
        };
        assert_eq!(Record::parse(&rec.to_text()), Some(rec));
    }

    /// An env value is the last field of its line, and `str::lines()` drops a
    /// trailing `\r` from every line: a value ending in one must still be
    /// read back as it was recorded. Otherwise a build made with
    /// `FOO="x\r"` is recorded as `FOO="x"`, and a later build with
    /// `FOO="x"` replays its artifacts.
    #[test]
    fn a_record_keeps_a_carriage_return() {
        let rec = Record {
            tree: None,
            artifacts: vec![Output { rel: "bin".into(), sha: "ab".repeat(32), size: 1, exec: false }],
            inputs: vec![("ws:gen/out.rs".into(), "-".into())],
            env: vec![("FOO".into(), Some("x\r".into())), ("ONLY_CR".into(), Some("\r".into())), ("UNSET".into(), None)],
        };
        assert_eq!(Record::parse(&rec.to_text()), Some(rec));
    }

    #[test]
    fn a_record_never_writes_outside_the_profile_directory_or_reads_outside_the_store() {
        let text = format!("{FORMAT}\nartifact\t../escape\t{}\t1\tx\n", "ab".repeat(32));
        assert_eq!(Record::parse(&text), None);
        let text = format!("{FORMAT}\nartifact\tbin\t../../../../etc/{}\t1\tx\n", "ab".repeat(28));
        assert_eq!(Record::parse(&text), None);
        let text = format!("{FORMAT}\nartifact\tbin\t{}\t1\tx\ninput\tws:assets\tdir:{}\n", "ab".repeat(32), "cd".repeat(32));
        assert!(Record::parse(&text).is_some());
        let text = format!("{FORMAT}\nartifact\tbin\t{}\t1\tx\ninput\tws:assets\t../x\n", "ab".repeat(32));
        assert_eq!(Record::parse(&text), None);
    }

    /// A record whose build read a file outside the tree is bound to its checkout: another
    /// checkout at another path may read another file through the same relative name.
    #[test]
    fn a_record_that_read_a_file_outside_the_tree_is_bound_to_its_checkout() {
        let dir = std::env::temp_dir().join(format!("flint-replay-bound-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let repo = dir.join("repo");
        fs::create_dir_all(repo.join("src")).unwrap();
        let git = |args: &[&str]| {
            let out = Command::new("git").arg("-C").arg(&repo).args(args)
                .env("GIT_CONFIG_GLOBAL", "/dev/null").env("GIT_CONFIG_NOSYSTEM", "1")
                .output().unwrap();
            assert!(out.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&out.stderr));
            out.stdout
        };
        git(&["init", "-q", "-b", "main"]);
        fs::write(repo.join("src/main.rs"), "fn main() {}\n").unwrap();
        git(&["add", "-A"]);
        git(&["-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "x"]);
        let head = String::from_utf8(git(&["rev-parse", "HEAD"])).unwrap().trim().to_string();
        let profile = repo.join("target/debug");
        fs::create_dir_all(&profile).unwrap();
        fs::write(profile.join("app"), b"binary").unwrap();
        let outside = dir.join("shared.txt");
        fs::write(&outside, "one").unwrap();
        let dep = format!("app: {}/src/main.rs {}\n", repo.display(), outside.display());
        fs::write(profile.join("app.d"), dep).unwrap();
        let replay = Replay {
            key: "a".repeat(64),
            bound_key: "b".repeat(64),
            store_root: dir.join("store"),
            git_root: repo.clone(),
            ws_root: repo.clone(),
            target_dir: repo.join("target"),
            profile_dir: profile,
            profile: "dev".into(),
            quiet: true,
            plan_ms: 0.0,
            clean_note: String::new(),
            head: Some(head),
            found: None,
        };
        replay.keep(&["app".to_string()]).unwrap();
        assert!(replay.record_path(&replay.bound_key).exists());
        assert!(!replay.record_path(&replay.key).exists());
        let _ = fs::remove_dir_all(&dir);
    }

    /// Two worktrees at one commit stand at the same place for a version script; a new tag, or the branch when a
    /// script printed it, moves them apart.
    #[test]
    fn worktrees_at_one_commit_share_their_git_state() {
        let git = |dir: &Path, args: &[&str]| {
            Command::new("git").arg("-C").arg(dir).args(args).env("GIT_CONFIG_GLOBAL", "/dev/null").output().ok().filter(|o| o.status.success())
        };
        let dir = std::env::temp_dir().join(format!("flint-replay-git-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let main = dir.join("main");
        fs::create_dir_all(&main).unwrap();
        if git(&main, &["init", "-q", "-b", "trunk"]).is_none() {
            return;
        }
        fs::write(main.join("a"), "").unwrap();
        git(&main, &["add", "a"]).unwrap();
        git(&main, &["-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "x"]).unwrap();
        let wt = dir.join("wt");
        git(&main, &["worktree", "add", "-q", "-b", "agent", wt.to_str().unwrap()]).unwrap();
        assert_eq!(git_state(&main, false), git_state(&wt, false));
        assert_ne!(git_state(&main, true), git_state(&wt, true));
        let before = git_state(&wt, false);
        git(&main, &["tag", "v1"]).unwrap();
        assert_ne!(git_state(&wt, false), before);
        assert_eq!(git_state(&main, false), git_state(&wt, false));
        let _ = fs::remove_dir_all(&dir);
    }

    /// A path dependency's manifest chooses the features its sources are compiled with, and
    /// Cargo.lock names versions but not feature sets: changing a default feature is another
    /// build with the same sources. The manifest above a file the build read is an input.
    #[test]
    fn a_path_dependencies_manifest_is_an_input() {
        let dir = std::env::temp_dir().join(format!("flint-replay-manifest-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let dir = dir.canonicalize().unwrap();
        let repo = dir.join("repo");
        let dep = dir.join("dep");
        fs::create_dir_all(repo.join("src")).unwrap();
        fs::create_dir_all(dep.join("src")).unwrap();
        let git = |args: &[&str]| {
            Command::new("git").arg("-C").arg(&repo).args(args).env("GIT_CONFIG_GLOBAL", "/dev/null").output().ok().filter(|o| o.status.success())
        };
        if git(&["init", "-q"]).is_none() {
            return; // no git here
        }
        fs::write(repo.join("Cargo.toml"), "[package]\nname = \"app\"\nversion = \"0.0.0\"\n").unwrap();
        fs::write(repo.join("src/main.rs"), "fn main() {}\n").unwrap();
        let manifest_text = |features: &str| format!("[package]\nname = \"dep\"\nversion = \"0.0.0\"\n\n[features]\n{features}");
        fs::write(dep.join("Cargo.toml"), manifest_text("default = [\"a\"]\na = []\n")).unwrap();
        fs::write(dep.join("src/lib.rs"), "pub fn f() {}\n").unwrap();
        git(&["add", "-A"]).unwrap();
        git(&["-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "x"]).unwrap();
        let profile = repo.join("target/debug");
        fs::create_dir_all(&profile).unwrap();
        fs::write(profile.join("app"), b"binary").unwrap();
        fs::write(profile.join("app.d"), format!("app: {}/src/main.rs {}/src/lib.rs\n", repo.display(), dep.display())).unwrap();
        let key = "ab".repeat(32);
        let replay = Replay {
            key: key.clone(),
            bound_key: key,
            store_root: dir.join("store"),
            git_root: repo.clone(),
            ws_root: repo.clone(),
            target_dir: repo.join("target"),
            profile_dir: profile,
            profile: "dev".into(),
            quiet: true,
            plan_ms: 0.0,
            clean_note: String::new(),
            head: None,
            found: None,
        };
        let manifest = dep.join("Cargo.toml");
        let name = manifest.to_string_lossy().into_owned();
        let recorded = |inputs: &[(String, String)]| inputs.iter().find(|(n, _)| n == &name).map(|(_, value)| value.clone());
        let (inputs, _) = replay.unseen_inputs(&["app".to_string()]).unwrap();
        assert_eq!(recorded(&inputs), Some(crate::sha256::hex_of(manifest_text("default = [\"a\"]\na = []\n").as_bytes())));
        // The same sources under another default feature compare differently.
        fs::write(&manifest, manifest_text("default = []\na = []\n")).unwrap();
        let (after, _) = replay.unseen_inputs(&["app".to_string()]).unwrap();
        assert_ne!(recorded(&inputs), recorded(&after));
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn dep_info_paths_keep_their_escaped_spaces() {
        assert_eq!(split_deps("/a/b.rs /c/with\\ space.rs  /d.rs"), vec!["/a/b.rs", "/c/with space.rs", "/d.rs"]);
    }

    #[test]
    fn only_what_shapes_a_build_is_in_the_key() {
        assert!(shapes_build("RUSTFLAGS") && shapes_build("CARGO_PROFILE_RELEASE_LTO") && shapes_build("CC_x86_64_unknown_linux_gnu"));
        assert!(!shapes_build("PWD") && !shapes_build("TERM") && !shapes_build("CARGO_TERM_COLOR") && !shapes_build("FLINT_TIMINGS_LOG"));
    }

    /// The environment the per-unit key already tracks shapes the whole-build key too: switching Xcode
    /// (`DEVELOPER_DIR`), a deployment target or archive timestamps between two builds must not replay.
    #[test]
    fn the_toolchain_environment_shapes_the_key() {
        let shaped = |name: &str, value: &str| shaped_env([(OsString::from(name), OsString::from(value))].into_iter());
        for name in crate::wrapper::APPLE_TOOL_ENV.iter().copied().chain(["ZERO_AR_DATE"]) {
            assert!(shaped(name, "/one").contains_key(&OsString::from(name)), "{name} changes what a build produces");
            assert_ne!(shaped(name, "/one"), shaped(name, "/two"), "{name} is part of the key");
        }
        assert!(shaped("TERM", "xterm").is_empty());
    }

    /// A build script's output can hold bytes that are not UTF-8 (a path printed as it is). The
    /// directives beside them are still read; a directive that cannot be spelled, or a file that
    /// cannot be read, declines the record instead of dropping what it holds.
    #[test]
    fn a_build_scripts_output_is_read_as_bytes() {
        let dir = std::env::temp_dir().join(format!("flint-replay-bytes-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let dir = dir.canonicalize().unwrap();
        let repo = dir.join("repo");
        let build = repo.join("target/debug/build/app/0123456789abcdef");
        fs::create_dir_all(build.join("run")).unwrap();
        fs::create_dir_all(repo.join("src")).unwrap();
        fs::write(repo.join("Cargo.toml"), "[package]\nname = \"app\"\nversion = \"0.0.0\"\n").unwrap();
        fs::write(repo.join("src/main.rs"), "fn main() {}\n").unwrap();
        let git = |args: &[&str]| {
            Command::new("git").arg("-C").arg(&repo).args(args).env("GIT_CONFIG_GLOBAL", "/dev/null").output().ok().filter(|o| o.status.success())
        };
        if git(&["init", "-q"]).is_none() {
            return; // no git here
        }
        git(&["add", "-A"]).unwrap();
        git(&["-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "x"]).unwrap();
        fs::create_dir_all(repo.join("target/debug")).unwrap();
        fs::write(repo.join("target/debug/app.d"), format!("{}: {}\n", repo.join("target/debug/app").display(), repo.join("src/main.rs").display())).unwrap();
        let debug = repo.join("target/debug");
        let stdout = build.join("run/stdout");
        // A directive next to a line with raw bytes: the variable is still an input.
        fs::write(&stdout, b"cargo:rerun-if-env-changed=FLINT_REPLAY_RAW_TEST\npath: \xff\xfe\n").unwrap();
        let (env, _, watched) = unseen_from_dirs(std::slice::from_ref(&debug), None, &repo).unwrap();
        assert!(env.iter().any(|(name, _)| name == "FLINT_REPLAY_RAW_TEST"), "{env:?}");
        assert!(watched.is_empty(), "{watched:?}");
        // A directive whose bytes are not UTF-8 cannot be compared: no record.
        fs::write(&stdout, b"# env-dep:\xff\n").unwrap();
        assert!(unseen_from_dirs(std::slice::from_ref(&debug), None, &repo).is_err());
        // A file that cannot be read is not skipped either.
        fs::remove_file(&stdout).unwrap();
        std::os::unix::fs::symlink("missing", &stdout).unwrap();
        assert!(unseen_from_dirs(std::slice::from_ref(&debug), None, &repo).is_err());
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn output_formats_a_replay_does_not_print_are_not_replayed() {
        assert!(replayable_args(&["build".into(), "--release".into(), "--bin".into(), "rg".into()]));
        assert!(!replayable_args(&["build".into(), "--message-format=json".into()]));
        assert!(!replayable_args(&["build".into(), "--timings".into()]));
    }

    /// A cargo configuration file can include others, and what an included one says shapes the build as much as
    /// the file naming it: changing it changes the key.
    #[test]
    fn an_included_cargo_config_shapes_the_key() {
        let git = |dir: &Path, args: &[&str]| {
            Command::new("git").arg("-C").arg(dir).args(args).env("GIT_CONFIG_GLOBAL", "/dev/null").output().ok().filter(|o| o.status.success())
        };
        let dir = std::env::temp_dir().join(format!("flint-replay-config-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join(".cargo")).unwrap();
        if git(&dir, &["init", "-q"]).is_none() {
            return; // no git here
        }
        fs::write(dir.join("Cargo.toml"), "[package]\nname = \"c\"\nversion = \"0.0.0\"\n").unwrap();
        fs::write(dir.join("Cargo.lock"), "").unwrap();
        fs::write(dir.join(".gitignore"), "target\n.cargo/extra.toml\n").unwrap();
        fs::write(dir.join(".cargo/config.toml"), "include = [\"extra.toml\"]\n").unwrap();
        fs::write(dir.join(".cargo/extra.toml"), "[build]\nrustflags = [\"--cfg\", \"a\"]\n").unwrap();
        git(&dir, &["add", "-A"]).unwrap();
        git(&dir, &["-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "x"]).unwrap();
        let parsed = crate::front::parse_cargo_args(&["build".to_string()]);
        let store = dir.join("store");
        let key = || {
            Replay::plan(&parsed, &dir, &store, "config", "rustc 1.0.0 (x)").expect("a clean checkout with a lockfile has a replay").key
        };
        let first = key();
        fs::write(dir.join(".cargo/extra.toml"), "[build]\nrustflags = [\"--cfg\", \"b\"]\n").unwrap();
        assert_ne!(first, key());
        let _ = fs::remove_dir_all(&dir);
    }

    /// With `--target`, cargo builds host units (build scripts, proc macros) in `target/<profile>`, beside
    /// `target/<target>/<profile>`: what they read is an input of the build too.
    #[test]
    fn a_target_build_reads_its_host_units_too() {
        let dir = std::env::temp_dir().join(format!("flint-replay-host-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let target = dir.join("target");
        let profile = target.join("x86_64-unknown-linux-gnu").join("debug");
        let host = target.join("debug").join("build").join("dep-1");
        fs::create_dir_all(&profile).unwrap();
        fs::create_dir_all(&host).unwrap();
        fs::write(host.join("output"), "cargo:rerun-if-env-changed=FLINT_REPLAY_HOST_TEST\n").unwrap();
        assert_eq!(dep_dirs(&target, &profile), vec![profile.clone(), target.join("debug")]);
        let (env, _, _) = unseen_from_dirs(&dep_dirs(&target, &profile), None, &dir).unwrap();
        assert!(env.contains_key("FLINT_REPLAY_HOST_TEST"));
        let (target_only, _, _) = unseen_from_dirs(std::slice::from_ref(&profile), None, &dir).unwrap();
        assert!(!target_only.contains_key("FLINT_REPLAY_HOST_TEST"));
        // A native build has one profile directory: the host's is the same.
        let native = target.join("debug");
        assert_eq!(dep_dirs(&target, &native), vec![native.clone()]);
        let _ = fs::remove_dir_all(&dir);
    }

    /// A blob whose content is not what its name says is not replayed, even
    /// when its size still matches: what reaches target/ is verified like a
    /// unit restore.
    #[test]
    fn a_replay_restores_only_blobs_that_match_their_name() {
        let dir = crate::store::test_dir("replay-verify-blob");
        let content = b"the build artifact".to_vec();
        let sha = crate::sha256::hex_of(&content);
        let rec = Record {
            tree: None,
            artifacts: vec![Output { rel: "prog".into(), sha: sha.clone(), size: content.len() as u64, exec: true }],
            inputs: vec![],
            env: vec![],
        };
        let key = "ab".repeat(32);
        let record_path = dir.join("store/replay").join(&key[..2]).join(&key);
        fs::create_dir_all(record_path.parent().unwrap()).unwrap();
        fs::write(&record_path, rec.to_text()).unwrap();
        let target = dir.join("target");
        let replay = Replay {
            key: key.clone(),
            bound_key: key,
            store_root: dir.join("store"),
            git_root: dir.clone(),
            ws_root: dir.clone(),
            target_dir: target.clone(),
            profile_dir: target.join("debug"),
            profile: "dev".into(),
            quiet: true,
            plan_ms: 0.0,
            clean_note: String::new(),
            head: None,
            found: Some((record_path, rec)),
        };
        let blob = replay.blob_path(&sha);
        fs::create_dir_all(blob.parent().unwrap()).unwrap();
        let damaged = b"the DREAM artifact".to_vec();
        assert_eq!(damaged.len(), content.len(), "the damage keeps the size");
        fs::write(&blob, &damaged).unwrap();
        assert_eq!(replay.try_replay(), None);
        assert!(!replay.profile_dir.join("prog").exists());
        // The same record with the blob it names replays, and puts it back.
        fs::write(&blob, &content).unwrap();
        assert_eq!(replay.try_replay(), Some(0));
        assert_eq!(fs::read(replay.profile_dir.join("prog")).unwrap(), content);
        let _ = fs::remove_dir_all(dir);
    }

    /// A build that puts a runnable artifact outside the profile directory (`--examples`: `examples/`,
    /// `--tests`: `deps/`) is not recorded: a replay restores only what a record names, and would then
    /// report the whole build.
    #[test]
    fn a_build_is_recorded_only_when_every_runnable_artifact_is_in_the_profile_directory() {
        let dir = Path::new("/checkout/target/debug");
        let artifact = |kind: &str, name: &str, exe: &str| {
            format!("{{\"reason\":\"compiler-artifact\",\"target\":{{\"kind\":[\"{kind}\"],\"name\":\"{name}\"}},\"executable\":\"{exe}\",\"filenames\":[\"{exe}\"]}}")
        };
        let bin = artifact("bin", "app", "/checkout/target/debug/app");
        assert_eq!(artifact_names(&bin, dir), Some(vec!["app".to_string()]));
        let example = artifact("example", "demo", "/checkout/target/debug/examples/demo");
        assert_eq!(artifact_names(&format!("{bin}\n{example}"), dir), None);
        let harness = artifact("bin", "app", "/checkout/target/debug/deps/app-0123456789abcdef");
        assert_eq!(artifact_names(&format!("{bin}\n{harness}"), dir), None);
        // A dependency's rlib in `deps/` is no runnable artifact: it does not keep the build from being recorded.
        let rlib = "{\"reason\":\"compiler-artifact\",\"target\":{\"kind\":[\"lib\"],\"name\":\"dep\"},\"executable\":null,\"filenames\":[\"/checkout/target/debug/deps/libdep-1.rlib\"]}";
        assert_eq!(artifact_names(&format!("{bin}\n{rlib}"), dir), Some(vec!["app".to_string()]));
    }

    /// A build script's `cargo:rerun-if-changed` paths are inputs of the build: cargo runs the script again when
    /// they change, and what it prints then can change the artifacts. They are relative to the package root,
    /// which the script's dep-info places, and a directory is kept as one.
    #[test]
    fn a_build_scripts_watched_files_are_inputs() {
        let dir = std::env::temp_dir().join(format!("flint-replay-watched-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        // As the front-end hands it over: a canonical root (the temporary directory is /var/... on macOS, under
        // /private/var, and the paths in dep-info are resolved).
        let dir = dir.canonicalize().unwrap();
        let repo = dir.join("repo");
        let build = repo.join("target/debug/build/app/0123456789abcdef");
        fs::create_dir_all(repo.join("src")).unwrap();
        fs::create_dir_all(build.join("run")).unwrap();
        fs::create_dir_all(build.join("out")).unwrap();
        fs::write(repo.join("Cargo.toml"), "[package]\nname = \"app\"\nversion = \"0.0.0\"\n").unwrap();
        fs::write(repo.join(".gitignore"), "target\nlocal.env\n").unwrap();
        fs::write(repo.join("local.env"), "one").unwrap();
        fs::write(repo.join("src/main.rs"), "fn main() {}\n").unwrap();
        fs::write(build.join("run/stdout"), "cargo:rerun-if-changed=local.env\ncargo:rerun-if-env-changed=CC\n").unwrap();
        fs::write(
            build.join("out/build_script_build.d"),
            format!("{}: {}\n", build.join("out/build_script_build").display(), repo.join("build.rs").display()),
        )
        .unwrap();
        fs::write(repo.join("target/debug/app.d"), format!("{}: {}\n", repo.join("target/debug/app").display(), repo.join("src/main.rs").display())).unwrap();
        let git = |args: &[&str]| {
            Command::new("git").arg("-C").arg(&repo).args(args).env("GIT_CONFIG_GLOBAL", "/dev/null").output().ok().filter(|o| o.status.success())
        };
        if git(&["init", "-q"]).is_none() {
            return; // no git here
        }
        git(&["add", "-A"]).unwrap();
        git(&["-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "x"]).unwrap();
        let key = "ab".repeat(32);
        let replay = Replay {
            key: key.clone(),
            bound_key: key,
            store_root: dir.join("store"),
            git_root: repo.clone(),
            ws_root: repo.clone(),
            target_dir: repo.join("target"),
            profile_dir: repo.join("target/debug"),
            profile: "dev".into(),
            quiet: true,
            plan_ms: 0.0,
            clean_note: String::new(),
            head: None,
            found: None,
        };
        let (inputs, env) = replay.unseen_inputs(&["app".to_string()]).unwrap();
        assert!(inputs.contains(&("ws:local.env".to_string(), crate::sha256::hex_of(b"one"))), "{inputs:?}");
        assert!(env.iter().any(|(name, _)| name == "CC"), "{env:?}");
        // The record checks the watched file's content: changing it changes what a replay compares.
        fs::write(repo.join("local.env"), "two").unwrap();
        let (after, _) = replay.unseen_inputs(&["app".to_string()]).unwrap();
        assert_ne!(inputs, after);
        let _ = fs::remove_dir_all(&dir);
    }

    /// A build script's `cargo:rustc-link-search` directories are inputs of the build: the linker resolves
    /// libraries there, and no dep-info lists them. A relative path is the workspace root's, where rustc runs,
    /// and a `dependency=` directory under the target is not read again.
    #[test]
    fn a_build_scripts_link_search_directories_are_inputs() {
        let dir = std::env::temp_dir().join(format!("flint-replay-link-search-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        // As the front-end hands it over: a canonical root (the temporary directory is /var/... on macOS, under
        // /private/var, and the paths in dep-info are resolved).
        let dir = dir.canonicalize().unwrap();
        let repo = dir.join("repo");
        let build = repo.join("target/debug/build/app/0123456789abcdef");
        fs::create_dir_all(repo.join("src")).unwrap();
        fs::create_dir_all(repo.join("native")).unwrap();
        fs::create_dir_all(build.join("run")).unwrap();
        fs::create_dir_all(build.join("out")).unwrap();
        fs::write(repo.join("Cargo.toml"), "[package]\nname = \"app\"\nversion = \"0.0.0\"\n").unwrap();
        fs::write(repo.join(".gitignore"), "target\nnative/libfoo.a\n").unwrap();
        fs::write(repo.join("native/libfoo.a"), "one").unwrap();
        fs::write(repo.join("src/main.rs"), "fn main() {}\n").unwrap();
        let script = format!(
            "cargo:rustc-link-search=native=native\ncargo::rustc-link-search={}\ncargo:rustc-link-search=dependency={}/target/debug/deps\n",
            repo.join("native").display(),
            repo.display()
        );
        fs::write(build.join("run/stdout"), script).unwrap();
        fs::write(
            build.join("out/build_script_build.d"),
            format!("{}: {}\n", build.join("out/build_script_build").display(), repo.join("build.rs").display()),
        )
        .unwrap();
        fs::write(repo.join("target/debug/app.d"), format!("{}: {}\n", repo.join("target/debug/app").display(), repo.join("src/main.rs").display())).unwrap();
        let git = |args: &[&str]| {
            Command::new("git").arg("-C").arg(&repo).args(args).env("GIT_CONFIG_GLOBAL", "/dev/null").output().ok().filter(|o| o.status.success())
        };
        if git(&["init", "-q"]).is_none() {
            return; // no git here
        }
        git(&["add", "-A"]).unwrap();
        git(&["-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "x"]).unwrap();
        let key = "ab".repeat(32);
        let replay = Replay {
            key: key.clone(),
            bound_key: key,
            store_root: dir.join("store"),
            git_root: repo.clone(),
            ws_root: repo.clone(),
            target_dir: repo.join("target"),
            profile_dir: repo.join("target/debug"),
            profile: "dev".into(),
            quiet: true,
            plan_ms: 0.0,
            clean_note: String::new(),
            head: None,
            found: None,
        };
        let (inputs, _) = replay.unseen_inputs(&["app".to_string()]).unwrap();
        // The relative directive and the absolute spelling name the same directory, once.
        let named: Vec<_> = inputs.iter().filter(|(path, _)| path == "ws:native").collect();
        assert_eq!(named.len(), 1, "{inputs:?}");
        assert!(named[0].1.starts_with("dir:"), "{inputs:?}");
        // The target directory is cargo's, not re-read on every replay.
        assert!(inputs.iter().all(|(path, _)| !path.contains("/deps")), "{inputs:?}");
        // The record checks what is below it: changing a library changes what a replay compares.
        fs::write(repo.join("native/libfoo.a"), "two").unwrap();
        let (after, _) = replay.unseen_inputs(&["app".to_string()]).unwrap();
        assert_ne!(inputs, after);
        let _ = fs::remove_dir_all(&dir);
    }

    /// A file a codegen flag in `RUSTFLAGS` names (a linker script, a PGO profile) is an input of the build:
    /// changing it changes the key, so a record of the old build is not replayed.
    #[test]
    fn files_named_by_codegen_flags_shape_the_key() {
        let git = |dir: &Path, args: &[&str]| {
            Command::new("git").arg("-C").arg(dir).args(args).env("GIT_CONFIG_GLOBAL", "/dev/null").output().ok().filter(|o| o.status.success())
        };
        let dir = std::env::temp_dir().join(format!("flint-replay-codegen-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let repo = dir.join("repo");
        fs::create_dir_all(&repo).unwrap();
        if git(&repo, &["init", "-q"]).is_none() {
            return; // no git here
        }
        fs::write(repo.join("Cargo.toml"), "[package]\nname = \"c\"\nversion = \"0.0.0\"\n").unwrap();
        fs::write(repo.join("Cargo.lock"), "").unwrap();
        git(&repo, &["add", "-A"]).unwrap();
        git(&repo, &["-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "x"]).unwrap();
        let script = dir.join("link.ld");
        fs::write(&script, "SECTIONS {}").unwrap();
        let parsed = crate::front::parse_cargo_args(&["build".to_string()]);
        let store = dir.join("store");
        let key = || {
            Replay::plan(&parsed, &repo, &store, "config", "rustc 1.0.0 (x)").expect("a clean checkout with a lockfile has a replay").key
        };
        // The environment is the process's: one test at a time, and put it back.
        let _guard = ENV.lock().unwrap_or_else(|e| e.into_inner());
        let old = std::env::var_os("RUSTFLAGS");
        let flags = format!("-C link-arg=-Wl,-T,{}", script.display());
        unsafe { std::env::set_var("RUSTFLAGS", &flags) };
        let first = key();
        fs::write(&script, "SECTIONS { . = 0x1000; }").unwrap();
        let second = key();
        unsafe {
            match old {
                Some(value) => std::env::set_var("RUSTFLAGS", value),
                None => std::env::remove_var("RUSTFLAGS"),
            }
        }
        let _ = fs::remove_dir_all(&dir);
        assert_ne!(first, second);
    }

    /// Rustflags in a cargo configuration file can name files too (a linker script, a PGO profile): changing one
    /// changes the key.
    #[test]
    fn rustflags_in_a_cargo_config_shape_the_key() {
        let git = |dir: &Path, args: &[&str]| {
            Command::new("git").arg("-C").arg(dir).args(args).env("GIT_CONFIG_GLOBAL", "/dev/null").output().ok().filter(|o| o.status.success())
        };
        let dir = std::env::temp_dir().join(format!("flint-replay-config-codegen-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let repo = dir.join("repo");
        fs::create_dir_all(repo.join(".cargo")).unwrap();
        if git(&repo, &["init", "-q"]).is_none() {
            return; // no git here
        }
        fs::write(repo.join("Cargo.toml"), "[package]\nname = \"c\"\nversion = \"0.0.0\"\n").unwrap();
        fs::write(repo.join("Cargo.lock"), "").unwrap();
        let script = dir.join("link.ld");
        fs::write(&script, "SECTIONS {}").unwrap();
        fs::write(repo.join(".cargo/config.toml"), format!("[build]\nrustflags = [\"-C\", \"link-arg=-Wl,-T,{}\"]\n", script.display())).unwrap();
        git(&repo, &["add", "-A"]).unwrap();
        git(&repo, &["-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "x"]).unwrap();
        let parsed = crate::front::parse_cargo_args(&["build".to_string()]);
        let store = dir.join("store");
        let key = || {
            Replay::plan(&parsed, &repo, &store, "config", "rustc 1.0.0 (x)").expect("a clean checkout with a lockfile has a replay").key
        };
        // Stable while another test sets RUSTFLAGS.
        let _guard = ENV.lock().unwrap_or_else(|e| e.into_inner());
        let first = key();
        fs::write(&script, "SECTIONS { . = 0x1000; }").unwrap();
        let second = key();
        let _ = fs::remove_dir_all(&dir);
        assert_ne!(first, second);
    }

    /// A target named by Cargo's configuration (`[build] target`, or
    /// `CARGO_BUILD_TARGET`) puts the artifacts under
    /// `target/<target>/<profile>`: the replay has to look where Cargo wrote,
    /// not in `target/<profile>`.
    #[test]
    fn a_target_named_by_the_configuration_is_where_cargo_puts_its_artifacts() {
        if std::env::var_os("CARGO_BUILD_TARGET").is_some() {
            return; // another target in the environment: not this test's setup
        }
        let git = |dir: &Path, args: &[&str]| {
            Command::new("git").arg("-C").arg(dir).args(args).env("GIT_CONFIG_GLOBAL", "/dev/null").output().ok().filter(|o| o.status.success())
        };
        let dir = std::env::temp_dir().join(format!("flint-replay-config-target-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join(".cargo")).unwrap();
        // The front-end hands the replay a canonical path; on macOS the
        // temporary directory is under `/var`, a link to `/private/var`.
        let dir = dir.canonicalize().unwrap();
        fs::write(dir.join("Cargo.toml"), "[package]\nname = \"x\"\nversion = \"0.1.0\"\n").unwrap();
        fs::write(dir.join("Cargo.lock"), "").unwrap();
        fs::write(dir.join(".cargo/config.toml"), "[build]\ntarget = \"x86_64-unknown-linux-gnu\"\n").unwrap();
        if git(&dir, &["init", "-q"]).is_none() {
            let _ = fs::remove_dir_all(&dir);
            return;
        }
        git(&dir, &["add", "-A"]).unwrap();
        git(&dir, &["-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "x"]).unwrap();
        let args = || {
            crate::front::parse_cargo_args(&["-C".to_string(), dir.to_string_lossy().into_owned(), "build".to_string()])
        };
        let store = dir.join("store");
        let replay = Replay::plan(&args(), &dir, &store, "config-id", "rustc 1.102.0-nightly").unwrap();
        assert_eq!(replay.profile_dir, dir.join("target/x86_64-unknown-linux-gnu/debug"));
        // Without a configuration, Cargo writes straight into `target/<profile>`.
        git(&dir, &["rm", "-q", ".cargo/config.toml"]).unwrap();
        git(&dir, &["-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "no config"]).unwrap();
        let replay = Replay::plan(&args(), &dir, &store, "config-id", "rustc 1.102.0-nightly").unwrap();
        assert_eq!(replay.profile_dir, dir.join("target/debug"));
        let _ = fs::remove_dir_all(&dir);
    }
}
