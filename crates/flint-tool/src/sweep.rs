//! Target-directory stale-artifact sweeper and target registry.
//!
//! Cargo never deletes superseded units from a profile dir (`deps/`,
//! `.fingerprint/`, `build/<crate>-<hash>` and Cargo 1.98+
//! `build/<crate>/<hash>/`), which with `-C split-debuginfo=unpacked`
//! accumulates hundreds of thousands of `.rcgu.o` files, or old `incremental/`
//! crate-hash directories.
//!
//! Both unit hashes and `incremental/` crate-hash directories share a single
//! `partition_newest_per_group` retention path:
//! - A build/deps unit is kept when it is one of the newest `keep_hashes` of
//!   its `(crate, unit kinds)` group, was touched within `keep_age`, or is a
//!   dependency of a kept unit according to Cargo's fingerprints. The last rule
//!   matters because Cargo never touches a fresh unit: a dependency in use by
//!   the current build can be days older than a check-mode or other-feature
//!   variant of the same crate.
//! - An `incremental/<crate>-<hash>[-<suffix>]` directory is kept when it is
//!   one of the newest `keep_hashes` of its `(crate, suffix)` group by session
//!   mtime (regardless of age) or when any rustc session `.lock` file inside it
//!   is currently held.
//!
//! A profile is swept only while this process holds all of its Cargo locks, so
//! a running build never loses a unit it has already judged fresh.

use std::collections::{HashMap, HashSet};
use std::fs;
use std::hash::Hash;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::Relaxed};
use std::time::{Duration, SystemTime};

use crate::store::{self, Store};

const TARGETS_FILE: &str = "targets.txt";
const MAX_RECORDED_TARGETS: usize = 256;
const LAST_SWEEP_MARKER: &str = ".flint-last-sweep";
const AUTO_SWEEP_INTERVAL: Duration = Duration::from_secs(6 * 3600);
/// The locks Cargo takes in a profile dir (`target/<profile>` and `target/<triple>/<profile>`).
const CARGO_LOCKS: [&str; 3] = [".cargo-lock", ".cargo-build-lock", ".cargo-artifact-lock"];

#[derive(Debug, Clone)]
pub struct SweepOpts {
    pub keep_hashes: usize,
    pub keep_age: Duration,
    pub dry_run: bool,
}

impl Default for SweepOpts {
    fn default() -> Self {
        Self {
            keep_hashes: 2,
            keep_age: Duration::from_secs(24 * 3600),
            dry_run: false,
        }
    }
}

#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct SweepReport {
    pub files_removed: u64,
    pub dirs_removed: u64,
    pub bytes_freed: u64,
    /// At least one profile was skipped because a Cargo process holds one of its locks.
    pub skipped_busy: bool,
    pub skipped_not_target: bool,
}

fn is_cargo_target_dir(dir: &Path) -> bool {
    if !dir.is_dir() || fs::symlink_metadata(dir).is_ok_and(|m| m.file_type().is_symlink()) {
        return false;
    }
    dir.join("CACHEDIR.TAG").is_file()
        || dir.join(".rustc_info.json").is_file()
        || dir.parent().is_some_and(|p| p.join("Cargo.toml").is_file())
}

fn is_nested_cargo_target_dir(dir: &Path) -> bool {
    if !dir.is_dir() || fs::symlink_metadata(dir).is_ok_and(|m| m.file_type().is_symlink()) {
        return false;
    }
    dir.join("CACHEDIR.TAG").is_file()
        || dir.join(".rustc_info.json").is_file()
        || (dir.file_name().and_then(|n| n.to_str()) == Some("target")
            && dir.parent().is_some_and(|p| p.join("Cargo.toml").is_file()))
}

struct LockGuard {
    #[allow(dead_code)]
    file: fs::File,
    #[cfg(unix)]
    flocked: bool,
}

#[cfg(unix)]
impl Drop for LockGuard {
    fn drop(&mut self) {
        if self.flocked {
            use std::os::fd::AsRawFd;
            // SAFETY: `self.file` is an open file descriptor owned by this guard.
            unsafe {
                libc::flock(self.file.as_raw_fd(), libc::LOCK_UN);
            }
        }
    }
}

enum FileLock {
    /// Lock file did not exist.
    Missing,
    /// Acquired an exclusive non-blocking lock; released when dropped.
    Acquired(LockGuard),
    /// Held by another process (or unreadable/unopenable: fail closed).
    Busy,
}

/// Non-blocking exclusive lock probe/acquisition for Cargo profile locks and
/// rustc incremental session `.lock` files.
///
/// Modern rustc locks session `.lock` files via `File::try_lock`/`try_lock_shared`
/// (`flock(2)` on Unix, `LockFileEx` on Windows), falling back to POSIX
/// `fcntl(F_SETLK)` where `flock` is unsupported (and older rustc used `fcntl`
/// directly on Unix). Checking both ensures a running rustc's lock is never
/// missed.
#[cfg(unix)]
fn try_lock_exclusive(path: &Path) -> FileLock {
    use std::os::fd::AsRawFd;
    let file = match fs::OpenOptions::new().read(true).write(true).open(path) {
        Ok(file) => file,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return FileLock::Missing,
        Err(_) => return FileLock::Busy,
    };
    let fd = file.as_raw_fd();

    // Probe for another process's POSIX `fcntl` lock first (handles older rustc
    // and filesystems where rustc falls back to `fcntl(F_SETLK)`). `F_GETLK`
    // never modifies locks or conflicts with locks owned by this process.
    // SAFETY: zero-initializing `libc::flock` is valid on all Unix targets.
    let mut fl: libc::flock = unsafe { std::mem::zeroed() };
    fl.l_type = libc::F_WRLCK as _;
    fl.l_whence = libc::SEEK_SET as _;
    fl.l_start = 0;
    fl.l_len = 0;
    // SAFETY: `fd` is a valid open file descriptor and `fl` is initialized.
    if unsafe { libc::fcntl(fd, libc::F_GETLK, &mut fl) } == 0
        && i32::from(fl.l_type) != i32::from(libc::F_UNLCK)
    {
        return FileLock::Busy;
    }

    // Acquire a non-blocking exclusive `flock(2)` lock (the primary mechanism
    // used by Cargo and modern rustc's `File::try_lock`/`try_lock_shared`).
    // SAFETY: `fd` is a valid open file descriptor.
    if unsafe { libc::flock(fd, libc::LOCK_EX | libc::LOCK_NB) } == 0 {
        return FileLock::Acquired(LockGuard { file, flocked: true });
    }
    let err = io::Error::last_os_error();
    let unsupported = matches!(
        err.raw_os_error(),
        Some(libc::EOPNOTSUPP | libc::ENOLCK | libc::ENOSYS)
    );
    if !unsupported {
        return FileLock::Busy;
    }

    // Mirror `rustc_data_structures::flock`: fall back to `fcntl(F_SETLK)` only
    // when `flock(2)` is unsupported on this filesystem.
    fl.l_type = libc::F_WRLCK as _;
    fl.l_whence = libc::SEEK_SET as _;
    fl.l_start = 0;
    fl.l_len = 0;
    // SAFETY: `fd` is a valid open file descriptor and `fl` is initialized.
    if unsafe { libc::fcntl(fd, libc::F_SETLK, &fl) } == 0 {
        FileLock::Acquired(LockGuard { file, flocked: false })
    } else {
        FileLock::Busy
    }
}

#[cfg(not(unix))]
fn try_lock_exclusive(path: &Path) -> FileLock {
    let file = match fs::OpenOptions::new().read(true).write(true).open(path) {
        Ok(file) => file,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return FileLock::Missing,
        Err(_) => return FileLock::Busy,
    };
    match file.try_lock() {
        Ok(()) => FileLock::Acquired(LockGuard { file }),
        Err(_) => FileLock::Busy,
    }
}

/// Takes every Cargo lock of `profile` without blocking (Cargo locks with
/// `flock`). `None` while a Cargo process holds one: it may already have judged
/// the units this sweep would remove fresh. A Cargo that starts meanwhile
/// waits for the guards to drop.
fn try_lock_profile(profile: &Path) -> Option<Vec<LockGuard>> {
    let mut guards = Vec::new();
    for name in CARGO_LOCKS {
        match try_lock_exclusive(&profile.join(name)) {
            FileLock::Missing => continue,
            FileLock::Acquired(guard) => guards.push(guard),
            FileLock::Busy => return None,
        }
    }
    Some(guards)
}

/// Parse `<prefix>-<16-hex-hash><rest>` returning `(normalized_crate, hash16)`.
pub(crate) fn parse_cargo_hashed_name(name: &str) -> Option<(&str, &str)> {
    // Strip everything from the first `.` after the hash: find `-` followed by 16 hex digits
    // followed by end-of-string or `.`.
    let bytes = name.as_bytes();
    let mut i = 0;
    while i + 17 <= bytes.len() {
        if bytes[i] == b'-' {
            let hash_start = i + 1;
            let hash_end = hash_start + 16;
            let after_ok = hash_end == bytes.len() || bytes[hash_end] == b'.';
            if after_ok && bytes[hash_start..hash_end].iter().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) {
                let prefix = &name[..i];
                if !prefix.is_empty() {
                    let crate_name = prefix.strip_prefix("lib").unwrap_or(prefix);
                    if !crate_name.is_empty() {
                        return Some((crate_name, &name[hash_start..hash_end]));
                    }
                }
            }
        }
        i += 1;
    }
    None
}

fn is_hex16(s: &str) -> bool {
    s.len() == 16 && s.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}

/// Cargo stores a fingerprint as the hex of its little-endian bytes; its JSON
/// `deps` list the same value as a number.
pub(crate) fn parse_fingerprint_hash(hex: &str) -> Option<u64> {
    (hex.len() == 16).then(|| u64::from_str_radix(hex, 16).ok().map(u64::swap_bytes)).flatten()
}

/// Parse a rustc incremental directory name of the form
/// `<crate>-<base36-hash>` or `<crate>-<base36-hash>-<suffix>` into
/// `(crate_name, suffix)`.
///
/// Rustc names incremental directories `{crate_name}-{stable_crate_id}-{suffix}`
/// (see `rustc_incremental::persist::fs::crate_path`), where `stable_crate_id`
/// is a base-36 `u64` (13 chars zero-padded in current rustc, 10–16 chars
/// historically) and `suffix` separates compilation phases (`"main"` for normal
/// compilation, `"lto"` for thin-LTO incremental sessions; older rustc omitted
/// the suffix, returned here as `""`).
///
/// Grouping by `(crate_name, suffix)` mirrors `plan_units`'s `(crate, kinds)`
/// grouping: a crate's `-main` and `-lto` caches belong to the same build and
/// must not evict each other from the `keep_hashes` budget, while distinct
/// `stable_crate_id` hashes for the same `(crate_name, suffix)` (e.g. different
/// feature sets or cfg flags) compete for the same `keep_hashes` slots.
pub(crate) fn parse_incremental_group(name: &str) -> Option<(&str, &str)> {
    // A 13-char fixed-length base-36 u64 (`u64::MAX == 3w5e11264sgsf`) always
    // starts with `0`..=`3`, so requiring at least one ASCII digit rejects
    // plain lowercase words like `not-incremental` with zero false negatives
    // on rustc hashes.
    let is_hash = |s: &str| {
        (10..=16).contains(&s.len())
            && s.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
            && s.bytes().any(|b| b.is_ascii_digit())
    };
    let (prefix, last) = name.rsplit_once('-')?;
    if is_hash(last) && !prefix.is_empty() {
        return Some((prefix, ""));
    }
    let (crate_name, hash) = prefix.rsplit_once('-')?;
    if is_hash(hash) && !crate_name.is_empty() && !last.is_empty() {
        return Some((crate_name, last));
    }
    None
}

fn has_profile_subdirs(p: &Path) -> bool {
    p.join("deps").is_dir() || p.join("build").is_dir() || p.join("incremental").is_dir()
}

fn collect_profiles_in_target_root(root: &Path, profiles: &mut Vec<PathBuf>) {
    for (entry, ft) in entries(root) {
        if !ft.is_dir() {
            continue;
        }
        let path = entry.path();
        if has_profile_subdirs(&path) {
            profiles.push(path);
        } else if entry.file_name().to_str().is_some_and(|n| n.contains('-')) {
            // Target triple dir, e.g. `aarch64-apple-ios-sim/debug` or `wasm32-unknown-unknown/debug`.
            profiles.extend(
                entries(&path)
                    .filter(|(_, sft)| sft.is_dir())
                    .map(|(sub, _)| sub.path())
                    .filter(|sp| has_profile_subdirs(sp)),
            );
        }
    }
}

/// Find nested Cargo target roots inside `dir` (such as `target/ra/`,
/// `target/clippy/`, or `target/<subproj>/target/`) without descending into
/// profile artifact directories or arbitrary non-Cargo scratch trees.
fn collect_nested_target_roots(dir: &Path, depth: usize, roots: &mut Vec<PathBuf>) {
    const MAX_NESTED_DEPTH: usize = 3;
    if depth >= MAX_NESTED_DEPTH {
        return;
    }
    for (entry, ft) in entries(dir) {
        if !ft.is_dir() {
            continue;
        }
        let name = entry.file_name();
        if matches!(
            name.to_str(),
            Some("deps" | "build" | ".fingerprint" | "incremental" | "examples" | "doc" | "tmp" | TRASH_DIR)
        ) {
            continue;
        }
        let path = entry.path();
        if has_profile_subdirs(&path) {
            continue;
        }
        if is_nested_cargo_target_dir(&path) {
            roots.push(path.clone());
        }
        collect_nested_target_roots(&path, depth + 1, roots);
    }
}

fn find_profile_dirs(target_dir: &Path) -> Vec<PathBuf> {
    let mut roots = vec![target_dir.to_path_buf()];
    collect_nested_target_roots(target_dir, 0, &mut roots);
    let mut profiles = Vec::new();
    for root in roots {
        collect_profiles_in_target_root(&root, &mut profiles);
    }
    profiles.sort();
    profiles.dedup();
    profiles
}

/// The entries of `dir` that are not symlinks; none when `dir` itself is a symlink.
fn entries(dir: &Path) -> impl Iterator<Item = (fs::DirEntry, fs::FileType)> {
    let real = fs::symlink_metadata(dir).is_ok_and(|m| m.is_dir());
    real.then(|| fs::read_dir(dir).ok())
        .flatten()
        .into_iter()
        .flatten()
        .flatten()
        .filter_map(|e| {
            let ft = e.file_type().ok()?;
            (!ft.is_symlink()).then_some((e, ft))
        })
}

fn mtime(p: &Path) -> Option<SystemTime> {
    fs::symlink_metadata(p).ok()?.modified().ok()
}

#[cfg(unix)]
fn file_blocks_bytes(md: &fs::Metadata) -> u64 {
    use std::os::unix::fs::MetadataExt;
    md.blocks() * 512
}

#[cfg(not(unix))]
fn file_blocks_bytes(md: &fs::Metadata) -> u64 {
    md.len()
}

/// One Cargo unit of a profile, keyed by its 16-hex metadata hash: its files in
/// `deps/`, its fingerprint and build dirs, and its fingerprint edges.
struct Unit {
    group: String,
    latest: SystemTime,
    files: Vec<(PathBuf, u64)>,
    dirs: Vec<PathBuf>,
    /// Fingerprints of this unit's targets.
    own: Vec<u64>,
    /// Fingerprints of the units it depends on.
    deps: Vec<u64>,
}

fn unit<'a>(units: &'a mut HashMap<String, Unit>, hash16: &str, krate: &str) -> &'a mut Unit {
    units.entry(hash16.to_owned()).or_insert_with(|| Unit {
        group: krate.replace('-', "_"),
        latest: SystemTime::UNIX_EPOCH,
        files: Vec::new(),
        dirs: Vec::new(),
        own: Vec::new(),
        deps: Vec::new(),
    })
}

/// Read the `<kind>-<target>` fingerprints in `dir` into `unit`, grouping it by
/// crate and unit kinds.
fn read_fingerprints(dir: &Path, krate: &str, unit: &mut Unit) {
    let mut kinds = Vec::new();
    for (entry, ft) in entries(dir) {
        if !ft.is_file() {
            continue;
        }
        let path = entry.path();
        if let Some(t) = entry.metadata().ok().and_then(|m| m.modified().ok()) {
            unit.latest = unit.latest.max(t);
        }
        let Some(stem) = path.file_name().and_then(|n| n.to_str()).and_then(|n| n.strip_suffix(".json")) else { continue };
        if let Some(own) = fs::read_to_string(dir.join(stem)).ok().and_then(|h| parse_fingerprint_hash(h.trim())) {
            unit.own.push(own);
        }
        if let Ok(text) = fs::read(&path)
            && let Ok(json) = serde_json::from_slice::<serde_json::Value>(&text)
            && let Some(deps) = json.get("deps").and_then(|d| d.as_array())
        {
            unit.deps.extend(deps.iter().filter_map(|d| d.get(3)?.as_u64()));
        }
        kinds.push(stem.to_owned());
    }
    if !kinds.is_empty() {
        kinds.sort();
        unit.group = format!("{}:{}", krate.replace('-', "_"), kinds.join(","));
    }
}

fn collect_units(profile: &Path) -> HashMap<String, Unit> {
    let mut units = HashMap::new();
    for (entry, ft) in entries(&profile.join("deps")) {
        let name = entry.file_name();
        let Some((krate, hash16)) = name.to_str().and_then(parse_cargo_hashed_name) else { continue };
        let Ok(md) = entry.metadata() else { continue };
        if !ft.is_file() {
            continue;
        }
        let u = unit(&mut units, hash16, krate);
        u.latest = u.latest.max(md.modified().unwrap_or(SystemTime::UNIX_EPOCH));
        u.files.push((entry.path(), file_blocks_bytes(&md)));
    }
    for (entry, ft) in entries(&profile.join(".fingerprint")) {
        let name = entry.file_name();
        let Some((krate, hash16)) = name.to_str().and_then(parse_cargo_hashed_name).filter(|(_, h)| name.to_str().is_some_and(|n| n.ends_with(h))) else {
            continue;
        };
        if !ft.is_dir() {
            continue;
        }
        let u = unit(&mut units, hash16, krate);
        u.dirs.push(entry.path());
        read_fingerprints(&entry.path(), krate, u);
    }
    // Legacy `build/<crate>-<hash>` and Cargo 1.98+ `build/<crate>/<hash>/{fingerprint,out}`.
    for (entry, ft) in entries(&profile.join("build")) {
        if !ft.is_dir() {
            continue;
        }
        let ep = entry.path();
        let name = entry.file_name();
        let Some(name) = name.to_str() else { continue };
        if let Some((krate, hash16)) = parse_cargo_hashed_name(name)
            && name.ends_with(hash16)
        {
            let u = unit(&mut units, hash16, krate);
            u.latest = u.latest.max(mtime(&ep).unwrap_or(SystemTime::UNIX_EPOCH));
            u.dirs.push(ep);
            continue;
        }
        for (hentry, hft) in entries(&ep) {
            let hname = hentry.file_name();
            let Some(hash16) = hname.to_str().filter(|h| is_hex16(h)) else { continue };
            if !hft.is_dir() {
                continue;
            }
            let hp = hentry.path();
            let u = unit(&mut units, hash16, name);
            for p in [hp.clone(), hp.join("fingerprint"), hp.join("out")] {
                u.latest = u.latest.max(mtime(&p).unwrap_or(SystemTime::UNIX_EPOCH));
            }
            read_fingerprints(&hp.join("fingerprint"), name, u);
            u.dirs.push(hp);
        }
    }
    units
}

#[derive(Default)]
struct Plan {
    files: Vec<(PathBuf, u64)>,
    dirs: Vec<PathBuf>,
    /// Rustc incremental session lock guards held while evicted dirs/sessions are moved to trash.
    locks: Vec<LockGuard>,
}

/// Group `items` by key, sort each group newest-first (breaking mtime ties
/// deterministically by `tie_of`), and split into `(kept, evicted)` where an
/// item is kept if its 0-based rank in its group is `< keep_newest` or
/// `always_keep(&item)` returns `true`.
///
/// Shared by `plan_units` (build/deps/.fingerprint hashes) and
/// `plan_incremental` (incremental crate-hash dirs and inner `s-*` sessions).
fn partition_newest_per_group<T, K, B>(
    items: impl IntoIterator<Item = T>,
    keep_newest: usize,
    mut group_of: impl FnMut(&T) -> K,
    mut latest_of: impl FnMut(&T) -> SystemTime,
    mut tie_of: impl FnMut(&T) -> B,
    mut always_keep: impl FnMut(&T) -> bool,
) -> (Vec<T>, Vec<T>)
where
    K: Eq + Hash,
    B: Ord,
{
    let mut groups: HashMap<K, Vec<(SystemTime, B, T)>> = HashMap::new();
    for item in items {
        let key = group_of(&item);
        let latest = latest_of(&item);
        let tie = tie_of(&item);
        groups.entry(key).or_default().push((latest, tie, item));
    }
    let mut kept = Vec::new();
    let mut evicted = Vec::new();
    for (_, mut members) in groups {
        members.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        for (idx, (_, _, item)) in members.into_iter().enumerate() {
            if idx < keep_newest || always_keep(&item) {
                kept.push(item);
            } else {
                evicted.push(item);
            }
        }
    }
    (kept, evicted)
}

/// Plan the removal of every unit that is neither recent in its group nor a
/// (transitive) dependency of one that is.
fn plan_units(mut units: HashMap<String, Unit>, opts: &SweepOpts, now: SystemTime, plan: &mut Plan) {
    let (roots, candidates) = partition_newest_per_group(
        units.keys().cloned(),
        opts.keep_hashes,
        |h| units[h].group.clone(),
        |h| units[h].latest,
        |h| h.clone(),
        |h| now.duration_since(units[h].latest).unwrap_or(Duration::ZERO) < opts.keep_age,
    );
    let mut live: HashSet<String> = roots.iter().cloned().collect();
    let mut stack = roots;
    let owner: HashMap<u64, String> = units
        .iter()
        .flat_map(|(h, u)| u.own.iter().map(move |f| (*f, h.clone())))
        .collect();
    while let Some(hash16) = stack.pop() {
        for dep in &units[&hash16].deps {
            if let Some(d) = owner.get(dep)
                && live.insert(d.clone())
            {
                stack.push(d.clone());
            }
        }
    }
    for hash16 in candidates {
        if !live.contains(&hash16)
            && let Some(u) = units.remove(&hash16)
        {
            plan.files.extend(u.files);
            plan.dirs.extend(u.dirs);
        }
    }
}

/// Return the rustc lock file name candidates corresponding to an `s-*` session dir.
/// Rustc names the lock `s-<ts>-<rand>.lock` for `s-<ts>-<rand>-{working,final}`
/// (see `rustc_incremental::persist::fs::lock_file_path`); also accept `<sname>.lock`
/// for simpler/synthetic names.
fn session_lock_names(sname: &str) -> [Option<String>; 2] {
    let stripped = sname
        .strip_suffix("-final")
        .or_else(|| sname.strip_suffix("-working"))
        .map(|base| format!("{base}.lock"));
    [stripped, Some(format!("{sname}.lock"))]
}

struct IncrSession {
    path: PathBuf,
    mtime: SystemTime,
    locked: bool,
    lock_file: Option<PathBuf>,
    lock_guard: Option<LockGuard>,
}

struct IncrCrateDir {
    group: (String, String),
    path: PathBuf,
    latest: SystemTime,
    locked: bool,
    sessions: Vec<IncrSession>,
    /// Extra `.lock` guards acquired for lock files in this crate dir that did
    /// not match a specific `s-*` session dir (e.g. a newly created lock file
    /// before its session dir exists).
    extra_locks: Vec<LockGuard>,
}

/// Plan the removal of excess `incremental/<crate>-<hash>[-<suffix>]` dirs
/// (keeping the newest `keep_hashes` per `(crate, suffix)` group regardless of
/// age, plus any dir with a locked rustc session) and stale inner `s-*` sessions.
fn plan_incremental(profile: &Path, opts: &SweepOpts, now: SystemTime, plan: &mut Plan) {
    let mut incr_dirs = Vec::new();
    for (entry, ft) in entries(&profile.join("incremental")) {
        if !ft.is_dir() {
            continue;
        }
        let fname = entry.file_name();
        let Some((krate, suffix)) = fname.to_str().and_then(parse_incremental_group) else {
            continue;
        };
        let ep = entry.path();
        let mut dir_locked = false;
        let mut busy_locks: HashSet<String> = HashSet::new();
        let mut acquired_locks: HashMap<String, (PathBuf, LockGuard)> = HashMap::new();
        let mut raw_sessions: Vec<(PathBuf, String, SystemTime)> = Vec::new();

        for (se, sft) in entries(&ep) {
            let sname = se.file_name();
            let Some(sname_str) = sname.to_str() else { continue };
            if sft.is_file() && sname_str.ends_with(".lock") {
                let lp = se.path();
                match try_lock_exclusive(&lp) {
                    FileLock::Missing => {}
                    FileLock::Acquired(guard) => {
                        acquired_locks.insert(sname_str.to_owned(), (lp, guard));
                    }
                    FileLock::Busy => {
                        dir_locked = true;
                        busy_locks.insert(sname_str.to_owned());
                    }
                }
            } else if sft.is_dir() && sname_str.starts_with("s-") {
                let smt = se.metadata().and_then(|m| m.modified()).unwrap_or(SystemTime::UNIX_EPOCH);
                raw_sessions.push((se.path(), sname_str.to_owned(), smt));
            }
        }

        let mut sessions = Vec::with_capacity(raw_sessions.len());
        for (sp, sname_str, smt) in raw_sessions {
            let candidates = session_lock_names(&sname_str);
            let locked = candidates.iter().flatten().any(|c| busy_locks.contains(c));
            let matched = candidates.iter().flatten().find_map(|c| acquired_locks.remove(c));
            let (lock_file, lock_guard) = match matched {
                Some((lp, g)) => (Some(lp), Some(g)),
                None => (None, None),
            };
            sessions.push(IncrSession { path: sp, mtime: smt, locked, lock_file, lock_guard });
        }

        let latest = sessions
            .iter()
            .map(|s| s.mtime)
            .max()
            .unwrap_or_else(|| mtime(&ep).unwrap_or(SystemTime::UNIX_EPOCH));

        incr_dirs.push(IncrCrateDir {
            group: (krate.to_owned(), suffix.to_owned()),
            path: ep,
            latest,
            locked: dir_locked,
            sessions,
            extra_locks: acquired_locks.into_values().map(|(_, g)| g).collect(),
        });
    }

    let (kept_dirs, evicted_dirs) = partition_newest_per_group(
        incr_dirs,
        opts.keep_hashes,
        |d| d.group.clone(),
        |d| d.latest,
        |d| d.path.clone(),
        |d| d.locked,
    );

    for d in evicted_dirs {
        plan.dirs.push(d.path);
        plan.locks.extend(d.extra_locks);
        plan.locks.extend(d.sessions.into_iter().filter_map(|s| s.lock_guard));
    }

    for d in kept_dirs {
        // If any `.lock` file in this crate dir is currently held, a rustc is
        // actively using it (and may be between locking its new `-working`
        // session and acquiring a shared lock on the prior `-final` session).
        // Leave its inner sessions completely untouched.
        if d.locked {
            continue;
        }
        // Inside an idle kept crate dir, retain the newest session plus any
        // recent session, and prune older sessions along with their `.lock` files.
        let (_kept_sessions, evicted_sessions) = partition_newest_per_group(
            d.sessions,
            1,
            |_| (),
            |s| s.mtime,
            |s| s.path.clone(),
            |s| s.locked || now.duration_since(s.mtime).unwrap_or(Duration::ZERO) < opts.keep_age,
        );
        for s in evicted_sessions {
            if let Some(lp) = s.lock_file {
                plan.files.push((lp, 0));
            }
            if let Some(g) = s.lock_guard {
                plan.locks.push(g);
            }
            plan.dirs.push(s.path);
        }
    }
}

/// The dir under a profile that swept dirs move into while its locks are held.
const TRASH_DIR: &str = ".flint-trash";

/// Under the profile's locks: unlink the planned files and move the planned
/// dirs into `<profile>/.flint-trash` (one rename each), so the recursive
/// deletion runs after the locks are released and a waiting build resumes
/// sooner. Returns the trash dir to delete then, leftovers of an interrupted
/// sweep included.
fn execute(profile: &Path, plan: Plan, report: &mut SweepReport) -> PathBuf {
    let Plan { files, dirs, locks: _session_locks } = plan;
    #[cfg(not(unix))]
    drop(_session_locks);
    // Limit concurrent unlinks per directory on macOS APFS to avoid parent-dir lock contention.
    let workers = if cfg!(target_os = "macos") { 2 } else { 4 };
    if files.len() >= 256 {
        let next = AtomicUsize::new(0);
        let removed = AtomicU64::new(0);
        let freed = AtomicU64::new(0);
        std::thread::scope(|s| {
            for _ in 0..workers {
                s.spawn(|| loop {
                    let start = next.fetch_add(256, Relaxed);
                    if start >= files.len() {
                        break;
                    }
                    let end = (start + 256).min(files.len());
                    let mut loc_cnt = 0u64;
                    let mut loc_bytes = 0u64;
                    for (fp, sz) in &files[start..end] {
                        if fs::remove_file(fp).is_ok() {
                            loc_cnt += 1;
                            loc_bytes += *sz;
                        }
                    }
                    removed.fetch_add(loc_cnt, Relaxed);
                    freed.fetch_add(loc_bytes, Relaxed);
                });
            }
        });
        report.files_removed += removed.load(Relaxed);
        report.bytes_freed += freed.load(Relaxed);
    } else {
        for (fp, sz) in &files {
            if fs::remove_file(fp).is_ok() {
                report.files_removed += 1;
                report.bytes_freed += *sz;
            }
        }
    }
    let trash = profile.join(TRASH_DIR);
    let _ = fs::create_dir_all(&trash);
    let stamp = format!("{}-{}", std::process::id(), SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).unwrap_or_default().as_nanos());
    for (i, dir) in dirs.iter().enumerate() {
        if fs::rename(dir, trash.join(format!("{stamp}-{i}"))).is_ok() {
            report.dirs_removed += 1;
        } else {
            let dir_bytes = dir_bytes_shallow(dir);
            if fs::remove_dir_all(dir).is_ok() {
                report.dirs_removed += 1;
                report.bytes_freed += dir_bytes;
            }
        }
    }
    trash
}

pub fn sweep_target(target_dir: &Path, opts: &SweepOpts) -> SweepReport {
    sweep_target_at(target_dir, opts, SystemTime::now())
}

pub(crate) fn sweep_target_at(target_dir: &Path, opts: &SweepOpts, now: SystemTime) -> SweepReport {
    let mut report = SweepReport::default();
    if !is_cargo_target_dir(target_dir) {
        report.skipped_not_target = true;
        return report;
    }
    for profile in find_profile_dirs(target_dir) {
        let Some(locks) = try_lock_profile(&profile) else {
            report.skipped_busy = true;
            continue;
        };
        let mut plan = Plan::default();
        plan_units(collect_units(&profile), opts, now, &mut plan);
        plan_incremental(&profile, opts, now, &mut plan);
        if opts.dry_run {
            report.files_removed += plan.files.len() as u64;
            report.dirs_removed += plan.dirs.len() as u64;
            report.bytes_freed += plan.files.iter().map(|x| x.1).sum::<u64>() + plan.dirs.iter().map(|d| dir_bytes_shallow(d)).sum::<u64>();
            continue;
        }
        let trash = execute(&profile, plan, &mut report);
        drop(locks);
        report.bytes_freed += dir_bytes_shallow(&trash);
        let _ = fs::remove_dir_all(&trash);
    }
    report
}

fn dir_bytes_shallow(dir: &Path) -> u64 {
    let mut total = 0u64;
    let Ok(rd) = fs::read_dir(dir) else { return 0 };
    for entry in rd.flatten() {
        let Ok(md) = fs::symlink_metadata(entry.path()) else { continue };
        if md.is_file() {
            total += file_blocks_bytes(&md);
        } else if md.is_dir() {
            total += dir_bytes_shallow(&entry.path());
        }
    }
    total
}

/// Record `target_dir` in `<store_root>/targets.txt` (deduplicated, bounded).
pub fn record_target(store_root: &Path, target_dir: &Path) {
    let Ok(canon) = fs::canonicalize(target_dir) else { return };
    if !is_cargo_target_dir(&canon) {
        return;
    }
    let Some(canon_str) = canon.to_str() else { return };
    let path = store_root.join(TARGETS_FILE);
    let existing = fs::read_to_string(&path).unwrap_or_default();
    if existing.lines().any(|l| l == canon_str) {
        return;
    }
    let mut entries: Vec<String> = existing
        .lines()
        .filter(|l| !l.is_empty() && Path::new(l).is_dir())
        .map(str::to_owned)
        .collect();
    entries.push(canon_str.to_owned());
    if entries.len() > MAX_RECORDED_TARGETS {
        let excess = entries.len() - MAX_RECORDED_TARGETS;
        entries.drain(..excess);
    }
    let _ = fs::create_dir_all(store_root);
    let tmp = store_root.join(format!("{TARGETS_FILE}.tmp.{}", std::process::id()));
    let mut content = entries.join("\n");
    content.push('\n');
    if fs::write(&tmp, content).is_ok() {
        let _ = fs::rename(&tmp, &path);
    }
}

/// Return existing recorded target directories from `<store_root>/targets.txt`.
pub fn recorded_targets(store_root: &Path) -> Vec<PathBuf> {
    let path = store_root.join(TARGETS_FILE);
    let Ok(text) = fs::read_to_string(&path) else { return Vec::new() };
    let mut out = Vec::new();
    let mut seen = HashSet::new();
    for line in text.lines() {
        if line.is_empty() {
            continue;
        }
        let p = PathBuf::from(line);
        if is_cargo_target_dir(&p) && seen.insert(p.clone()) {
            out.push(p);
        }
    }
    out
}

/// Record `target_dir` and, at most once per `AUTO_SWEEP_INTERVAL`, sweep stale
/// duplicate hashes after a successful build. Disabled via `FLINT_AUTO_SWEEP=0`.
pub fn maybe_auto_sweep(store_root: &Path, target_dir: &Path) {
    record_target(store_root, target_dir);
    if std::env::var_os("FLINT_AUTO_SWEEP").as_deref() == Some(std::ffi::OsStr::new("0")) {
        return;
    }
    if !is_cargo_target_dir(target_dir) {
        return;
    }
    let marker = target_dir.join(LAST_SWEEP_MARKER);
    let now = SystemTime::now();
    if let Ok(md) = fs::metadata(&marker)
        && let Ok(mt) = md.modified()
        && now.duration_since(mt).unwrap_or(Duration::ZERO) < AUTO_SWEEP_INTERVAL
    {
        return;
    }
    // Claim the interval first: builds that finish during a long sweep must not
    // start their own. Profiles a running build holds wait for the next interval.
    let _ = fs::write(&marker, b"");
    sweep_target_at(target_dir, &SweepOpts::default(), now);
}

/// Sweep all recorded targets under `store_root`, returning aggregate report.
pub fn sweep_recorded_targets(store_root: &Path, opts: &SweepOpts) -> (usize, SweepReport) {
    let targets = recorded_targets(store_root);
    let mut total = SweepReport::default();
    let mut swept_dirs = 0usize;
    for dir in &targets {
        let r = sweep_target(dir, opts);
        if !r.skipped_not_target {
            swept_dirs += 1;
            total.files_removed += r.files_removed;
            total.dirs_removed += r.dirs_removed;
            total.bytes_freed += r.bytes_freed;
            total.skipped_busy |= r.skipped_busy;
        }
    }
    (swept_dirs, total)
}

pub fn cmd(args: &[String]) -> i32 {
    let cwd = std::env::current_dir().unwrap_or_default();
    run_cmd(args, &cwd, None)
}

pub(crate) fn run_cmd(args: &[String], cwd: &Path, store_root: Option<&Path>) -> i32 {
    let mut opts = SweepOpts::default();
    let mut all_recorded = false;
    let mut dirs: Vec<PathBuf> = Vec::new();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "-h" | "--help" => {
                println!(
                    "usage: flint sweep [--keep-hashes N] [--keep-hours H] [--dry-run] [--all] [DIR ...]"
                );
                return 0;
            }
            "--dry-run" => opts.dry_run = true,
            "--all" => all_recorded = true,
            "--keep-hashes" => {
                let Some(n) = it.next().and_then(|s| s.parse::<usize>().ok()).filter(|&n| n >= 1) else {
                    eprintln!("flint sweep: --keep-hashes expects a positive integer");
                    return 2;
                };
                opts.keep_hashes = n;
            }
            "--keep-hours" => {
                let Some(h) = it.next().and_then(|s| s.parse::<f64>().ok()).filter(|h| h.is_finite() && *h >= 0.0) else {
                    eprintln!("flint sweep: --keep-hours expects a non-negative number");
                    return 2;
                };
                opts.keep_age = Duration::from_secs_f64(h * 3600.0);
            }
            s if s.starts_with('-') => {
                eprintln!("usage: flint sweep [--keep-hashes N] [--keep-hours H] [--dry-run] [--all] [DIR ...]");
                return 2;
            }
            other => dirs.push(PathBuf::from(other)),
        }
    }
    if all_recorded {
        let root = store_root.map(Path::to_path_buf).unwrap_or_else(|| Store::resolve_root(cwd).path);
        dirs.extend(recorded_targets(&root));
    } else if dirs.is_empty() {
        dirs.push(cwd.join("target"));
    }
    let mut seen = HashSet::new();
    let mut grand_files = 0u64;
    let mut grand_dirs = 0u64;
    let mut grand_bytes = 0u64;
    for dir in dirs {
        let key = fs::canonicalize(&dir).unwrap_or_else(|_| dir.clone());
        if !seen.insert(key) {
            continue;
        }
        let r = sweep_target(&dir, &opts);
        if r.skipped_not_target {
            eprintln!("flint sweep: skipping {} (not a Cargo target dir)", dir.display());
            continue;
        }
        if r.skipped_busy {
            eprintln!("flint sweep: {}: skipped the profiles a running Cargo build holds", dir.display());
        }
        grand_files += r.files_removed;
        grand_dirs += r.dirs_removed;
        grand_bytes += r.bytes_freed;
        let verb = if opts.dry_run { "would remove" } else { "removed" };
        println!(
            "{}: {} {} files and {} dirs ({})",
            dir.display(),
            verb,
            r.files_removed,
            r.dirs_removed,
            store::human(r.bytes_freed)
        );
    }
    if seen.len() > 1 {
        let verb = if opts.dry_run { "would remove" } else { "removed" };
        println!(
            "total: {} {} files and {} dirs ({})",
            verb,
            grand_files,
            grand_dirs,
            store::human(grand_bytes)
        );
    }
    0
}

#[cfg(test)]
mod tests;
