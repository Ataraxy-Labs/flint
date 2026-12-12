//! Target-directory stale-artifact sweeper and target registry.
//!
//! Cargo never deletes superseded crate hashes from `target/<profile>/deps/`
//! (which with `-C split-debuginfo=unpacked` accumulates hundreds of thousands
//! of `.rcgu.o` files and duplicate `.rlib`/test binaries) or old `incremental/`
//! session directories. Keeping the newest `keep_hashes` per crate plus every
//! hash touched within `keep_age` preserves unchanged third-party dependencies
//! and hot incremental builds while reclaiming dead hashes.

use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::Relaxed};
use std::time::{Duration, SystemTime};

use crate::store::{self, Store};

const TARGETS_FILE: &str = "targets.txt";
const MAX_RECORDED_TARGETS: usize = 256;
const LAST_SWEEP_MARKER: &str = ".flint-last-sweep";
const AUTO_SWEEP_INTERVAL: Duration = Duration::from_secs(6 * 3600);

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

/// Non-blocking check that Cargo does not hold `.cargo-lock` in `target_dir`.
/// Returns `Some(guard)` when unlocked (holding a shared/exclusive probe lock
/// dropped immediately after check or held for the duration of the sweep).
#[cfg(unix)]
struct TargetLockGuard(fs::File);

#[cfg(unix)]
impl Drop for TargetLockGuard {
    fn drop(&mut self) {
        use std::os::fd::AsRawFd;
        // SAFETY: `self.0` is an open file descriptor owned by this guard.
        unsafe {
            libc::flock(self.0.as_raw_fd(), libc::LOCK_UN);
        }
    }
}

#[cfg(unix)]
fn try_lock_target(target_dir: &Path) -> Option<Option<TargetLockGuard>> {
    use std::os::fd::AsRawFd;
    let lock_path = target_dir.join(".cargo-lock");
    if !lock_path.exists() {
        return Some(None);
    }
    let file = fs::OpenOptions::new().read(true).write(true).open(&lock_path).ok()?;
    // SAFETY: `file` is a valid open file descriptor.
    let rc = unsafe { libc::flock(file.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) };
    if rc == 0 {
        Some(Some(TargetLockGuard(file)))
    } else {
        None
    }
}

#[cfg(not(unix))]
fn try_lock_target(_target_dir: &Path) -> Option<Option<()>> {
    Some(None)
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

fn find_profile_dirs(target_dir: &Path) -> Vec<PathBuf> {
    let mut profiles = Vec::new();
    let Ok(rd) = fs::read_dir(target_dir) else { return profiles };
    for entry in rd.flatten() {
        let path = entry.path();
        let Ok(ft) = entry.file_type() else { continue };
        if !ft.is_dir() || ft.is_symlink() {
            continue;
        }
        if path.join("deps").is_dir() || path.join("incremental").is_dir() {
            profiles.push(path);
        } else if entry.file_name().to_str().is_some_and(|n| n.contains('-')) {
            // Target triple dir, e.g. `aarch64-apple-ios-sim/debug`.
            if let Ok(sub_rd) = fs::read_dir(&path) {
                for sub in sub_rd.flatten() {
                    let sp = sub.path();
                    if sub.file_type().is_ok_and(|sft| sft.is_dir() && !sft.is_symlink())
                        && (sp.join("deps").is_dir() || sp.join("incremental").is_dir())
                    {
                        profiles.push(sp);
                    }
                }
            }
        }
    }
    profiles.sort();
    profiles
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

type DepFile = (PathBuf, SystemTime, u64);
type CrateHashGroups = HashMap<String, HashMap<String, Vec<DepFile>>>;
type RankedHash = (String, SystemTime, Vec<DepFile>);

pub fn sweep_target(target_dir: &Path, opts: &SweepOpts) -> SweepReport {
    sweep_target_at(target_dir, opts, SystemTime::now())
}

pub(crate) fn sweep_target_at(target_dir: &Path, opts: &SweepOpts, now: SystemTime) -> SweepReport {
    let mut report = SweepReport::default();
    if !is_cargo_target_dir(target_dir) {
        report.skipped_not_target = true;
        return report;
    }
    let _lock = match try_lock_target(target_dir) {
        Some(guard) => guard,
        None => {
            report.skipped_busy = true;
            return report;
        }
    };

    let dead_incr_age = (opts.keep_age * 3).max(Duration::from_secs(72 * 3600));
    let mut files_to_unlink: Vec<(PathBuf, u64)> = Vec::new();
    let mut dirs_to_remove: Vec<PathBuf> = Vec::new();

    for profile in find_profile_dirs(target_dir) {
        let mut evicted_hashes: HashSet<String> = HashSet::new();
        let deps_dir = profile.join("deps");
        if deps_dir.is_dir() && fs::symlink_metadata(&deps_dir).is_ok_and(|m| !m.file_type().is_symlink()) {
            // crate -> hash16 -> Vec<(path, mtime, bytes)>
            let mut groups: CrateHashGroups = HashMap::new();
            if let Ok(rd) = fs::read_dir(&deps_dir) {
                for entry in rd.flatten() {
                    let Ok(ft) = entry.file_type() else { continue };
                    if !ft.is_file() || ft.is_symlink() {
                        continue;
                    }
                    let fname = entry.file_name();
                    let Some(name_str) = fname.to_str() else { continue };
                    let Some((crate_name, hash16)) = parse_cargo_hashed_name(name_str) else { continue };
                    let Ok(md) = entry.metadata() else { continue };
                    let mtime = md.modified().unwrap_or(SystemTime::UNIX_EPOCH);
                    let bytes = file_blocks_bytes(&md);
                    groups
                        .entry(crate_name.to_owned())
                        .or_default()
                        .entry(hash16.to_owned())
                        .or_default()
                        .push((entry.path(), mtime, bytes));
                }
            }

            for (_crate, hmap) in groups {
                let mut ranked: Vec<RankedHash> = hmap
                    .into_iter()
                    .map(|(h, flist)| {
                        let latest = flist.iter().map(|x| x.1).max().unwrap_or(SystemTime::UNIX_EPOCH);
                        (h, latest, flist)
                    })
                    .collect();
                ranked.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));

                for (idx, (h16, latest, flist)) in ranked.into_iter().enumerate() {
                    let age = now.duration_since(latest).unwrap_or(Duration::ZERO);
                    if idx < opts.keep_hashes || age < opts.keep_age {
                        continue;
                    }
                    evicted_hashes.insert(h16);
                    for (fp, _, sz) in flist {
                        files_to_unlink.push((fp, sz));
                    }
                }
            }
        }

        // Remove matching .fingerprint/<crate>-<hash> dirs for evicted hashes.
        let fp_dir = profile.join(".fingerprint");
        if !evicted_hashes.is_empty()
            && fp_dir.is_dir()
            && fs::symlink_metadata(&fp_dir).is_ok_and(|m| !m.file_type().is_symlink())
            && let Ok(rd) = fs::read_dir(&fp_dir)
        {
            for entry in rd.flatten() {
                if !entry.file_type().is_ok_and(|ft| ft.is_dir() && !ft.is_symlink()) {
                    continue;
                }
                let fname = entry.file_name();
                if let Some(name_str) = fname.to_str()
                    && let Some((_, h16)) = parse_cargo_hashed_name(name_str)
                    && evicted_hashes.contains(h16)
                {
                    dirs_to_remove.push(entry.path());
                }
            }
        }

        // Sweep stale incremental/<crate>-<hash>/s-* session dirs.
        let incr_dir = profile.join("incremental");
        if incr_dir.is_dir()
            && fs::symlink_metadata(&incr_dir).is_ok_and(|m| !m.file_type().is_symlink())
            && let Ok(rd) = fs::read_dir(&incr_dir)
        {
            for entry in rd.flatten() {
                if !entry.file_type().is_ok_and(|ft| ft.is_dir() && !ft.is_symlink()) {
                    continue;
                }
                let ep = entry.path();
                let mut sessions: Vec<(PathBuf, SystemTime)> = Vec::new();
                if let Ok(srd) = fs::read_dir(&ep) {
                    for se in srd.flatten() {
                        if se.file_type().is_ok_and(|ft| ft.is_dir() && !ft.is_symlink())
                            && se.file_name().to_str().is_some_and(|n| n.starts_with("s-"))
                        {
                            let mt = se.metadata().and_then(|m| m.modified()).unwrap_or(SystemTime::UNIX_EPOCH);
                            sessions.push((se.path(), mt));
                        }
                    }
                }
                if sessions.is_empty() {
                    let mt = entry.metadata().and_then(|m| m.modified()).unwrap_or(SystemTime::UNIX_EPOCH);
                    if now.duration_since(mt).unwrap_or(Duration::ZERO) >= dead_incr_age {
                        dirs_to_remove.push(ep);
                    }
                    continue;
                }
                sessions.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
                if now.duration_since(sessions[0].1).unwrap_or(Duration::ZERO) >= dead_incr_age {
                    dirs_to_remove.push(ep);
                    continue;
                }
                for (sidx, (sp, smt)) in sessions.into_iter().enumerate() {
                    if sidx >= 1 && now.duration_since(smt).unwrap_or(Duration::ZERO) >= opts.keep_age {
                        if let Some(sname) = sp.file_name().and_then(|n| n.to_str()) {
                            let lock_f = ep.join(format!("{sname}.lock"));
                            if lock_f.is_file() {
                                files_to_unlink.push((lock_f, 0));
                            }
                        }
                        dirs_to_remove.push(sp);
                    }
                }
            }
        }
    }

    if opts.dry_run {
        report.files_removed = files_to_unlink.len() as u64;
        report.dirs_removed = dirs_to_remove.len() as u64;
        report.bytes_freed = files_to_unlink.iter().map(|x| x.1).sum::<u64>()
            + dirs_to_remove.iter().map(|d| dir_bytes_shallow(d)).sum::<u64>();
        return report;
    }

    // Limit concurrent unlinks per directory on macOS APFS to avoid parent-dir lock contention.
    let workers = if cfg!(target_os = "macos") { 2 } else { 4 };
    if files_to_unlink.len() >= 256 {
        let next = AtomicUsize::new(0);
        let removed = AtomicU64::new(0);
        let freed = AtomicU64::new(0);
        std::thread::scope(|s| {
            for _ in 0..workers {
                s.spawn(|| loop {
                    let start = next.fetch_add(256, Relaxed);
                    if start >= files_to_unlink.len() {
                        break;
                    }
                    let end = (start + 256).min(files_to_unlink.len());
                    let mut loc_cnt = 0u64;
                    let mut loc_bytes = 0u64;
                    for (fp, sz) in &files_to_unlink[start..end] {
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
        for (fp, sz) in &files_to_unlink {
            if fs::remove_file(fp).is_ok() {
                report.files_removed += 1;
                report.bytes_freed += *sz;
            }
        }
    }

    for dir in &dirs_to_remove {
        let dir_bytes = dir_bytes_shallow(dir);
        if fs::remove_dir_all(dir).is_ok() {
            report.dirs_removed += 1;
            report.bytes_freed += dir_bytes;
        }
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
    let report = sweep_target_at(target_dir, &SweepOpts::default(), now);
    if !report.skipped_busy && !report.skipped_not_target {
        let _ = fs::write(&marker, b"");
    }
}

/// Sweep all recorded targets under `store_root`, returning aggregate report.
pub fn sweep_recorded_targets(store_root: &Path, opts: &SweepOpts) -> (usize, SweepReport) {
    let targets = recorded_targets(store_root);
    let mut total = SweepReport::default();
    let mut swept_dirs = 0usize;
    for dir in &targets {
        let r = sweep_target(dir, opts);
        if !r.skipped_busy && !r.skipped_not_target {
            swept_dirs += 1;
            total.files_removed += r.files_removed;
            total.dirs_removed += r.dirs_removed;
            total.bytes_freed += r.bytes_freed;
        }
    }
    (swept_dirs, total)
}

pub fn cmd(args: &[String]) -> i32 {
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
    let cwd = std::env::current_dir().unwrap_or_default();
    if all_recorded {
        let root = Store::resolve_root(&cwd).path;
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
            eprintln!("flint sweep: skipping {} (active Cargo build holds .cargo-lock)", dir.display());
            continue;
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
mod tests {
    use super::*;

    fn set_mtime(path: &Path, time: SystemTime) {
        if path.is_file() {
            let f = fs::OpenOptions::new().write(true).open(path).unwrap();
            f.set_modified(time).unwrap();
        } else {
            #[cfg(unix)]
            {
                use std::ffi::CString;
                use std::os::unix::ffi::OsStrExt;
                let secs = time.duration_since(SystemTime::UNIX_EPOCH).unwrap().as_secs() as libc::time_t;
                let tv = [
                    libc::timeval { tv_sec: secs, tv_usec: 0 },
                    libc::timeval { tv_sec: secs, tv_usec: 0 },
                ];
                let c = CString::new(path.as_os_str().as_bytes()).unwrap();
                // SAFETY: `c` is NUL-terminated and `tv` has 2 valid timevals.
                unsafe {
                    libc::utimes(c.as_ptr(), tv.as_ptr());
                }
            }
        }
    }

    #[test]
    fn parses_cargo_hashed_filenames() {
        assert_eq!(parse_cargo_hashed_name("libnativeview_ui-bf9b1064dbb3ee34.rlib"), Some(("nativeview_ui", "bf9b1064dbb3ee34")));
        assert_eq!(parse_cargo_hashed_name("nativeview_ui-bf9b1064dbb3ee34.4abc12.rcgu.o"), Some(("nativeview_ui", "bf9b1064dbb3ee34")));
        assert_eq!(parse_cargo_hashed_name("my_test_bin-0123456789abcdef"), Some(("my_test_bin", "0123456789abcdef")));
        assert_eq!(parse_cargo_hashed_name("not-a-hash.o"), None);
        assert_eq!(parse_cargo_hashed_name("UPPER-0123456789ABCDEF.rlib"), None);
    }

    #[test]
    fn sweep_evicts_old_duplicate_hashes_and_keeps_unchanged_deps_and_hot_builds() {
        let root = store::test_dir("sweep-hashes");
        let target = root.join("target");
        let deps = target.join("debug").join("deps");
        let fp = target.join("debug").join(".fingerprint");
        let incr = target.join("debug").join("incremental").join("mycrate-1111111111111111");
        fs::create_dir_all(&deps).unwrap();
        fs::create_dir_all(fp.join("mycrate-aaaaaaaaaaaaaaaa")).unwrap();
        fs::create_dir_all(fp.join("mycrate-bbbbbbbbbbbbbbbb")).unwrap();
        fs::create_dir_all(incr.join("s-old")).unwrap();
        fs::create_dir_all(incr.join("s-new")).unwrap();
        fs::write(target.join("CACHEDIR.TAG"), b"Signature: 8a477f597d28d172789f06886806bc55\n").unwrap();

        let now = SystemTime::now();
        let old = now - Duration::from_secs(5 * 86400);
        let mid = now - Duration::from_secs(3 * 86400);
        let fresh = now - Duration::from_secs(2 * 3600);

        // Unchanged third-party dep compiled 5 days ago (only 1 hash -> MUST be kept).
        let dep_rlib = deps.join("libskia-1234567890abcdef.rlib");
        fs::write(&dep_rlib, vec![b'a'; 8192]).unwrap();
        set_mtime(&dep_rlib, old);

        // Workspace crate with 3 hashes: aaaa (5d -> evict), bbbb (3d -> keep 2nd newest), cccc (2h -> keep).
        let evict_o = deps.join("mycrate-aaaaaaaaaaaaaaaa.cgu0.rcgu.o");
        let evict_rlib = deps.join("libmycrate-aaaaaaaaaaaaaaaa.rlib");
        let keep2_rlib = deps.join("libmycrate-bbbbbbbbbbbbbbbb.rlib");
        let keep1_rlib = deps.join("libmycrate-cccccccccccccccc.rlib");
        for (p, t) in [(&evict_o, old), (&evict_rlib, old), (&keep2_rlib, mid), (&keep1_rlib, fresh)] {
            fs::write(p, vec![b'b'; 8192]).unwrap();
            set_mtime(p, t);
        }
        set_mtime(&incr.join("s-old"), old);
        set_mtime(&incr.join("s-new"), fresh);

        // Dry run removes nothing.
        let dry = sweep_target_at(&target, &SweepOpts { dry_run: true, ..SweepOpts::default() }, now);
        assert_eq!(dry.files_removed, 2);
        assert_eq!(dry.dirs_removed, 2); // fp/mycrate-aaaa + incr/s-old
        assert!(evict_o.exists());

        // Real run removes only superseded hashes + stale incremental session.
        let real = sweep_target_at(&target, &SweepOpts::default(), now);
        assert!(!real.skipped_busy && !real.skipped_not_target);
        assert_eq!(real.files_removed, 2);
        assert_eq!(real.dirs_removed, 2);
        assert!(dep_rlib.exists(), "unchanged single-hash dep must survive");
        assert!(keep1_rlib.exists(), "newest hash must survive");
        assert!(keep2_rlib.exists(), "2nd newest hash must survive");
        assert!(!evict_o.exists(), "3rd older .o must be evicted");
        assert!(!evict_rlib.exists(), "3rd older .rlib must be evicted");
        assert!(!fp.join("mycrate-aaaaaaaaaaaaaaaa").exists(), "evicted fingerprint must be removed");
        assert!(fp.join("mycrate-bbbbbbbbbbbbbbbb").exists(), "kept fingerprint must survive");
        assert!(!incr.join("s-old").exists(), "stale incremental session must be removed");
        assert!(incr.join("s-new").exists(), "newest incremental session must survive");

        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn record_and_list_targets_deduplicates_and_skips_non_targets() {
        let root = store::test_dir("sweep-registry");
        let store_dir = root.join("store");
        let real_target = root.join("proj").join("target");
        let fake_dir = root.join("not-a-target");
        fs::create_dir_all(&real_target).unwrap();
        fs::create_dir_all(&fake_dir).unwrap();
        fs::write(root.join("proj").join("Cargo.toml"), b"[package]\nname='x'\n").unwrap();

        record_target(&store_dir, &fake_dir);
        assert!(recorded_targets(&store_dir).is_empty());

        record_target(&store_dir, &real_target);
        record_target(&store_dir, &real_target);
        let list = recorded_targets(&store_dir);
        assert_eq!(list.len(), 1);
        assert_eq!(list[0], fs::canonicalize(&real_target).unwrap());

        fs::remove_dir_all(root).unwrap();
    }
}
