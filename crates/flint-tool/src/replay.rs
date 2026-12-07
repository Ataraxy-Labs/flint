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
//! the toolchain, which the lockfile and the compiler already name), the absolute paths build scripts asked to be
//! watched (`rerun-if-changed`), and the environment variables build scripts or `env!` read. A record whose artifacts
//! still contain the checkout's own path is bound to that checkout.
//!
//! `FLINT_REPLAY=0` turns replay off.

use crate::clean::Verdict;
use crate::sha256::Sha256;
use crate::store::Output;
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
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
        "CC", "CXX", "AR", "LD", "CFLAGS", "CXXFLAGS", "CPPFLAGS", "LDFLAGS", "SOURCE_DATE_EPOCH", "SDKROOT", "LIBRARY_PATH",
        "CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH", "MACOSX_DEPLOYMENT_TARGET", "OPENSSL_DIR", "OPENSSL_STATIC",
    ];
    const PREFIX: &[&str] = &["CARGO_", "RUSTC_", "RUST_", "PKG_CONFIG", "CC_", "CXX_", "AR_", "CFLAGS_", "CXXFLAGS_", "TARGET_", "HOST_", "FLINT_"];
    const NOT: &[&str] = &[
        "FLINT_TIMINGS_LOG", "FLINT_VERBOSE", "FLINT_REPLAY", "FLINT_REPLAY_TRACE", "FLINT_KEY_TRACE", "CARGO_TERM_COLOR", "CARGO_TERM_PROGRESS_WHEN", "CARGO_TERM_PROGRESS_WIDTH",
        "CARGO_TERM_VERBOSE", "CARGO_TERM_QUIET", "RUST_LOG", "RUST_BACKTRACE", "RUST_LIB_BACKTRACE",
    ];
    !NOT.contains(&name) && (EXACT.contains(&name) || PREFIX.iter().any(|p| name.starts_with(p)))
}

/// Arguments that change what cargo prints or where it writes in ways a replay does not reproduce.
fn replayable_args(cargo: &[String]) -> bool {
    !cargo.iter().any(|a| {
        let a = a.as_str();
        a.starts_with("--message-format") || a.starts_with("--unit-graph") || a.starts_with("--build-plan") || a.starts_with("--timings")
            || a.starts_with("--artifact-dir") || a.starts_with("--out-dir") || a == "-Z" || a.starts_with("-Z") || a == "--help" || a == "-h"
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
    target_dir: PathBuf,
    profile_dir: PathBuf,
    profile: String,
    start: SystemTime,
    quiet: bool,
    plan_ms: f64,
    /// How the tree was found clean, for `FLINT_REPLAY_TRACE`.
    clean_note: String,
    head: Option<String>,
    /// The record of an earlier build with this key, if there is one.
    found: Option<Record>,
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
    let common = match fs::read_to_string(gitdir.join("commondir")) {
        Ok(c) => {
            let p = PathBuf::from(c.trim());
            if p.is_absolute() { p } else { gitdir.join(p) }
        }
        Err(_) => gitdir.clone(),
    };
    for dir in [&gitdir, &common] {
        if let Ok(sha) = fs::read_to_string(dir.join(name)) {
            return Some(sha.trim().to_string());
        }
    }
    let packed = fs::read_to_string(common.join("packed-refs")).ok()?;
    packed.lines().find_map(|l| l.split_once(' ').filter(|(_, n)| *n == name).map(|(sha, _)| sha.to_string()))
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
        let profile_dir = profile_dir(&target_dir, &parsed.profile, &parsed.targets)?;
        // The edit loop: a target directory cargo has built in, with HEAD where the last build left it, has nothing to
        // replay or record (the tree can only have changed by edits). No git process runs.
        let head = head_commit(cwd);
        let head_file = profile_dir.join(".flint-replay-head");
        let fresh = !profile_dir.join(".fingerprint").exists();
        if !fresh && head.is_some() && fs::read_to_string(&head_file).ok().as_deref() == head.as_deref() {
            return None;
        }
        // The commit names the tree (a second checkout of the same commit replays; two commits with one tree do not).
        let commit = head.clone()?;
        let git_root = cwd.ancestors().find(|d| d.join(".git").exists())?.canonicalize().ok()?;
        let mut h = Sha256::new();
        h.field(FORMAT);
        h.field(&commit);
        h.field(cwd.canonicalize().ok()?.strip_prefix(&git_root).ok()?.to_string_lossy().as_bytes());
        for arg in &parsed.cargo {
            h.field(arg);
        }
        h.field(&parsed.profile);
        for t in &parsed.targets {
            h.field(t);
        }
        h.field(rustc_version);
        h.field(config);
        let exe = std::env::current_exe().ok()?;
        let md = fs::metadata(&exe).ok()?;
        h.field(&format!("{} {} {:?}", exe.display(), md.len(), md.modified().ok()));
        let env: BTreeMap<OsString, OsString> = std::env::vars_os().filter(|(k, _)| k.to_str().is_some_and(shapes_build)).collect();
        for (k, v) in &env {
            h.field(k.to_string_lossy().as_bytes());
            h.field(v.to_string_lossy().as_bytes());
        }
        let cargo_home = var("CARGO_HOME").map(PathBuf::from).or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".cargo")));
        // Config files inside the tree are in its id; the others are named by where they are.
        let configs = cwd.ancestors().filter(|d| !d.starts_with(&git_root)).map(|d| d.join(".cargo")).chain(cargo_home.iter().cloned());
        for dir in configs {
            for name in ["config.toml", "config"] {
                if let Ok(text) = fs::read(dir.join(name)) {
                    h.field(dir.join(name).to_string_lossy().as_bytes());
                    h.update(&text);
                }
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
            target_dir,
            profile_dir,
            profile: parsed.profile.clone(),
            start: SystemTime::now(),
            quiet: parsed.quiet,
            plan_ms: 0.0,
            clean_note: String::new(),
            head,
            found: None,
        };
        replay.found = [&replay.key, &replay.bound_key].into_iter().find_map(|k| fs::read_to_string(replay.record_path(k)).ok()).and_then(|t| Record::parse(&t));
        // Only a clean tree is replayed (and recorded): the commit then names every file the checkout holds, wherever
        // it is. A record names the commit's tree, which lets the index answer without starting git.
        let checked = Instant::now();
        let target_rel = real_path(&replay.target_dir).and_then(|t| t.strip_prefix(&replay.git_root).ok().map(|r| r.as_os_str().as_bytes().to_vec()));
        let (verdict, hashed) = match (replay.found.as_ref().and_then(|r| r.tree.as_deref()), git_dir(cwd)) {
            (Some(tree), Some(gd)) => crate::clean::check(&replay.git_root, &gd, tree, target_rel.as_slice()),
            _ => (Verdict::Unknown, 0),
        };
        let clean = match verdict {
            Verdict::Clean => true,
            Verdict::Never => false,
            Verdict::Unknown => status_clean(&replay.git_root, target_rel.as_deref())?,
        };
        if !clean {
            // the edit loop that follows has nothing to replay or record until HEAD moves
            if !fresh {
                let _ = fs::write(&head_file, &commit);
            }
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

    /// An artifact kept by its content, as the plain file it was (put back by reflink or copy, never unpacked).
    fn blob_path(&self, sha: &str) -> PathBuf {
        self.store_root.join("replay").join("blobs").join(&sha[..2]).join(sha)
    }

    /// Put the artifacts of an earlier build with this key back, and say so as cargo would. `None` when there is no
    /// such build, or something the key cannot see has changed since: then cargo builds.
    pub fn try_replay(&self) -> Option<i32> {
        let t = Instant::now();
        let rec = self.found.as_ref()?;
        for (name, value) in &rec.env {
            if std::env::var_os(name).map(|v| v.to_string_lossy().into_owned()) != *value {
                return None;
            }
        }
        for (path, sha) in &rec.inputs {
            let real = match path.strip_prefix("ws:") {
                Some(rel) => self.git_root.join(rel),
                None => PathBuf::from(path),
            };
            let now = file_sha(&real).unwrap_or_else(|_| "-".to_string());
            if now != *sha {
                return None;
            }
        }
        let checked = t.elapsed();
        fs::create_dir_all(&self.profile_dir).ok()?;
        for a in &rec.artifacts {
            let blob = self.blob_path(&a.sha);
            let dest = self.profile_dir.join(&a.rel);
            let tmp = self.profile_dir.join(format!(".flint-replay-{}-{}", std::process::id(), a.rel));
            let _ = fs::remove_file(&tmp);
            // A hard link to the read-only blob: nothing is copied, and a write through the link fails instead of
            // reaching the store (cargo removes an artifact before it replaces it). Across file systems, a copy.
            use std::os::unix::fs::PermissionsExt;
            if let Ok(md) = fs::metadata(&blob)
                && md.permissions().mode() & 0o222 != 0
            {
                let _ = fs::set_permissions(&blob, fs::Permissions::from_mode(md.permissions().mode() & 0o555));
            }
            if fs::hard_link(&blob, &tmp).is_err() {
                crate::store::clone_or_copy(&blob, &tmp).ok()?;
                if fs::set_permissions(&tmp, fs::Permissions::from_mode(if a.exec { 0o755 } else { 0o644 })).is_err() {
                    let _ = fs::remove_file(&tmp);
                    return None;
                }
            }
            if fs::rename(&tmp, &dest).is_err() {
                let _ = fs::remove_file(&tmp);
                return None;
            }
        }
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

    /// After a successful build: keep its artifacts and what to compare on replay. `Ok(false)` when the build wrote
    /// no artifact (cargo found everything fresh): then [`Replay::record_listed`] takes the ones cargo names.
    pub fn record(&self) -> bool {
        if let Some(h) = &self.head {
            let _ = fs::write(self.profile_dir.join(".flint-replay-head"), h);
        }
        if self.record_path(&self.key).exists() || self.record_path(&self.bound_key).exists() {
            return true;
        }
        let t = Instant::now();
        let written: Vec<String> = fs::read_dir(&self.profile_dir)
            .into_iter()
            .flatten()
            .flatten()
            .filter(|e| e.metadata().is_ok_and(|m| m.is_file() && m.modified().is_ok_and(|t| t >= self.start)))
            .map(|e| e.file_name().to_string_lossy().into_owned())
            .filter(|n| !n.starts_with('.') && !n.ends_with(".d"))
            .collect();
        if written.is_empty() {
            return false;
        }
        self.keep(&written, t);
        true
    }

    /// A build that wrote nothing: record the artifacts cargo lists for it (`--message-format=json` of the same
    /// build, everything fresh), which cargo has just found up to date for this tree.
    pub fn record_listed(&self, cargo_json: &str) {
        let t = Instant::now();
        let mut names = Vec::new();
        for line in cargo_json.lines().filter(|l| l.contains("\"compiler-artifact\"")) {
            let Ok(v) = serde_json::from_str::<serde_json::Value>(line) else { continue };
            for f in v["filenames"].as_array().into_iter().flatten().filter_map(|f| f.as_str()) {
                let p = Path::new(f);
                if p.parent() == Some(self.profile_dir.as_path())
                    && let Some(n) = p.file_name().and_then(|n| n.to_str())
                    && !n.ends_with(".d")
                    && !names.iter().any(|x: &String| x == n)
                {
                    names.push(n.to_string());
                }
            }
        }
        if !names.is_empty() {
            self.keep(&names, t);
        }
    }

    fn keep(&self, names: &[String], t: Instant) {
        if let Err(e) = self.try_keep(names) {
            if std::env::var_os("FLINT_REPLAY_TRACE").is_some() {
                eprintln!("flint: replay not recorded: {e}");
            }
        } else if std::env::var_os("FLINT_REPLAY_TRACE").is_some() {
            eprintln!("flint: replay: recorded {} artifact(s) in {:.1} ms", names.len(), t.elapsed().as_secs_f64() * 1e3);
        }
    }

    fn try_keep(&self, names: &[String]) -> io::Result<()> {
        let root = self.git_root.to_string_lossy().into_owned();
        let mut artifacts = Vec::new();
        let mut bound = false;
        for name in names {
            let (out, has_root) = self.ingest(&self.profile_dir.join(name), name, root.as_bytes())?;
            bound |= has_root;
            artifacts.push(out);
        }
        let (inputs, env) = self.unseen_inputs()?;
        // the commit's tree, which a later checkout's index is compared with
        let tree = self
            .head
            .as_deref()
            .and_then(|c| git(&self.git_root, &["rev-parse", "--verify", "--quiet", &format!("{c}^{{tree}}")]))
            .map(|o| String::from_utf8_lossy(&o).trim().to_string())
            .filter(|t| is_oid(t));
        let rec = Record { tree, artifacts, inputs, env };
        let path = self.record_path(if bound { &self.bound_key } else { &self.key });
        fs::create_dir_all(path.parent().unwrap())?;
        let tmp = path.with_extension(format!("tmp{}", std::process::id()));
        fs::File::create(&tmp)?.write_all(rec.to_text().as_bytes())?;
        fs::rename(&tmp, &path)
    }

    /// Keep one artifact as a read-only blob named by its content, in one pass over it: hash, copy, and look for the
    /// checkout's own path (an artifact that holds it is bound to the checkout).
    fn ingest(&self, path: &Path, name: &str, root: &[u8]) -> io::Result<(Output, bool)> {
        use std::os::unix::fs::PermissionsExt;
        let md = fs::metadata(path)?;
        let exec = md.permissions().mode() & 0o111 != 0;
        let dir = self.store_root.join("replay").join("blobs");
        fs::create_dir_all(&dir)?;
        let tmp = dir.join(format!(".in-{}-{name}", std::process::id()));
        let _ = fs::remove_file(&tmp);
        let mut src = fs::File::open(path)?;
        let mut dst = fs::File::create(&tmp)?;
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
        drop(dst);
        let sha = h.hex();
        let blob = self.blob_path(&sha);
        if blob.exists() {
            let _ = fs::remove_file(&tmp);
        } else {
            fs::create_dir_all(blob.parent().unwrap())?;
            fs::set_permissions(&tmp, fs::Permissions::from_mode(if exec { 0o555 } else { 0o444 }))?;
            fs::rename(&tmp, &blob)?;
        }
        Ok((Output { rel: name.to_string(), sha, size: md.len(), exec }, has_root))
    }

    /// What the key cannot see: files rustc read that git does not hold, paths build scripts watch outside the tree,
    /// and environment variables build scripts or `env!` read.
    fn unseen_inputs(&self) -> io::Result<(Vec<(String, String)>, Vec<(String, Option<String>)>)> {
        let tracked: BTreeSet<String> = git(&self.git_root, &["ls-files", "-z"])
            .map(|out| out.split(|&b| b == 0).filter(|p| !p.is_empty()).map(|p| String::from_utf8_lossy(p).into_owned()).collect())
            .unwrap_or_default();
        let home = std::env::var_os("CARGO_HOME").map(PathBuf::from).or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".cargo")));
        let immutable = |p: &Path| {
            p.starts_with(&self.target_dir)
                || home.as_ref().is_some_and(|h| p.starts_with(h.join("registry")) || p.starts_with(h.join("git")))
                || (p.components().any(|c| c.as_os_str() == "toolchains") && {
                    let s = p.to_string_lossy();
                    s.contains("/rustup/") || s.contains("/.rustup/")
                })
        };
        let mut paths: BTreeSet<PathBuf> = BTreeSet::new();
        let mut env: BTreeMap<String, Option<String>> = BTreeMap::new();
        if let Ok(entries) = fs::read_dir(self.profile_dir.join("deps")) {
            for e in entries.flatten() {
                let p = e.path();
                if p.extension().is_none_or(|x| x != "d") || e.metadata().is_ok_and(|m| m.modified().is_ok_and(|t| t < self.start)) {
                    continue;
                }
                let Ok(text) = fs::read_to_string(&p) else { continue };
                for line in text.lines() {
                    if let Some(dep) = line.strip_prefix("# env-dep:") {
                        let name = dep.split('=').next().unwrap_or_default();
                        // what cargo sets comes from manifests the tree holds
                        if !name.starts_with("CARGO_") && !name.is_empty() {
                            env.insert(name.to_string(), std::env::var_os(name).map(|v| v.to_string_lossy().into_owned()));
                        }
                    } else if let Some((_, deps)) = line.split_once(": ") {
                        for d in split_deps(deps) {
                            paths.insert(PathBuf::from(d));
                        }
                    }
                }
            }
        }
        if let Ok(entries) = fs::read_dir(self.profile_dir.join("build")) {
            for e in entries.flatten() {
                let Ok(text) = fs::read_to_string(e.path().join("output")) else { continue };
                for line in text.lines() {
                    let line = line.strip_prefix("cargo::").or_else(|| line.strip_prefix("cargo:")).unwrap_or_default();
                    if let Some(name) = line.strip_prefix("rerun-if-env-changed=") {
                        env.insert(name.to_string(), std::env::var_os(name).map(|v| v.to_string_lossy().into_owned()));
                    } else if let Some(path) = line.strip_prefix("rerun-if-changed=") {
                        if Path::new(path).is_absolute() {
                            paths.insert(PathBuf::from(path));
                        }
                    }
                }
            }
        }
        let mut inputs = Vec::new();
        for p in paths {
            if !p.is_absolute() || immutable(&p) || p.is_dir() {
                continue;
            }
            let name = match p.strip_prefix(&self.git_root) {
                Ok(rel) if tracked.contains(&rel.to_string_lossy().into_owned()) => continue,
                Ok(rel) => format!("ws:{}", rel.display()),
                Err(_) => p.to_string_lossy().into_owned(),
            };
            let sha = file_sha(&p).unwrap_or_else(|_| "-".to_string());
            inputs.push((name, sha));
        }
        Ok((inputs, env.into_iter().collect()))
    }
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
                    if rel.contains('/') || rel.starts_with('.') {
                        return None;
                    }
                    rec.artifacts.push(Output { rel, sha: sha.to_string(), size: size.parse().ok()?, exec: *exec == "x" })
                }
                ["input", path, sha] => rec.inputs.push((unesc(path), sha.to_string())),
                ["env", name, value] => rec.env.push((unesc(name), value.strip_prefix('=').map(unesc))),
                _ => return None,
            }
        }
        (!rec.artifacts.is_empty()).then_some(rec)
    }
}

fn esc(s: &str) -> String {
    s.replace('\\', "\\\\").replace('\t', "\\t").replace('\n', "\\n")
}

fn unesc(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('t') => out.push('\t'),
                Some('n') => out.push('\n'),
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

    #[test]
    fn a_record_never_writes_outside_the_profile_directory() {
        let text = format!("{FORMAT}\nartifact\t../escape\t{}\t1\tx\n", "ab".repeat(32));
        assert_eq!(Record::parse(&text), None);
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

    #[test]
    fn output_formats_a_replay_does_not_print_are_not_replayed() {
        assert!(replayable_args(&["build".into(), "--release".into(), "--bin".into(), "rg".into()]));
        assert!(!replayable_args(&["build".into(), "--message-format=json".into()]));
        assert!(!replayable_args(&["build".into(), "--timings".into()]));
    }
}
