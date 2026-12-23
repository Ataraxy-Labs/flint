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

const CARGO_CACHEDIR_TAG: &[u8] =
    b"Signature: 8a477f597d28d172789f06886806bc55\n# This file is a cache directory tag created by cargo.\n";

const SWIFTPM_CACHEDIR_TAG: &[u8] =
    b"Signature: 8a477f597d28d172789f06886806bc55\n# This file is a cache directory tag created by (Swift Package Manager).\n";

fn new_target(name: &str) -> (PathBuf, PathBuf) {
    let root = store::test_dir(name);
    let target = root.join("target");
    fs::create_dir_all(&target).unwrap();
    fs::write(target.join("CACHEDIR.TAG"), CARGO_CACHEDIR_TAG).unwrap();
    (root, target)
}

/// A Cargo 1.98+ unit `build/<krate>/<hash>/` whose fingerprint `stem` is `own`
/// and depends on the fingerprints `deps`, everything last modified at `t`.
fn write_unit(target: &Path, krate: &str, hash: &str, stem: &str, own: u64, deps: &[u64], t: SystemTime) -> PathBuf {
    let dir = target.join("debug/build").join(krate).join(hash);
    let fp = dir.join("fingerprint");
    fs::create_dir_all(&fp).unwrap();
    fs::create_dir_all(dir.join("out")).unwrap();
    fs::write(fp.join(stem), format!("{:016x}", own.swap_bytes())).unwrap();
    let deps: Vec<String> = deps.iter().map(|d| format!("[1,\"dep\",false,{d}]")).collect();
    fs::write(fp.join(format!("{stem}.json")), format!("{{\"rustc\":1,\"deps\":[{}],\"local\":[]}}", deps.join(","))).unwrap();
    for p in [fp.join(stem), fp.join(format!("{stem}.json")), fp.clone(), dir.join("out"), dir.clone()] {
        set_mtime(&p, t);
    }
    dir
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
fn parses_fingerprint_hash_as_cargo_writes_it() {
    // A real pair: the `lib-aho_corasick` file and the number a dependent's JSON lists.
    assert_eq!(parse_fingerprint_hash("6a37ab46ff177c88"), Some(9834762071440045930));
    assert_eq!(parse_fingerprint_hash("6a37ab46ff177c8"), None);
    assert_eq!(parse_fingerprint_hash("6a37ab46ff177c8g"), None);
}

#[test]
fn sweep_evicts_old_duplicate_hashes_and_keeps_unchanged_deps_and_hot_builds() {
    let (root, target) = new_target("sweep-hashes");
    let deps = target.join("debug").join("deps");
    let fp = target.join("debug").join(".fingerprint");
    let incr = target.join("debug").join("incremental").join("mycrate-1111111111111111");
    fs::create_dir_all(&deps).unwrap();
    fs::create_dir_all(fp.join("mycrate-aaaaaaaaaaaaaaaa")).unwrap();
    fs::create_dir_all(fp.join("mycrate-bbbbbbbbbbbbbbbb")).unwrap();
    fs::create_dir_all(incr.join("s-old")).unwrap();
    fs::create_dir_all(incr.join("s-new")).unwrap();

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

#[test]
fn sweep_handles_cargo_198_build_dir_layout_and_incremental_groups() {
    let (root, target) = new_target("sweep-build-dir-198");

    let now = SystemTime::now();
    let old = now - Duration::from_secs(2 * 86400);
    let mid = now - Duration::from_secs(36 * 3600);
    let fresh = now - Duration::from_secs(2 * 3600);

    let b_old = target.join("debug/build/nativeview-ui/0075f06bcd928b19");
    let b_mid = target.join("debug/build/nativeview-ui/018969925817cb83");
    let b_new = target.join("debug/build/nativeview-ui/0443a48ee93d341b");
    let b_single = target.join("debug/build/single-dep/1111111111111111");
    for (d, t) in [(&b_old, old), (&b_mid, mid), (&b_new, fresh), (&b_single, old)] {
        fs::create_dir_all(d.join("out")).unwrap();
        fs::create_dir_all(d.join("fingerprint")).unwrap();
        set_mtime(&d.join("out"), t);
        set_mtime(&d.join("fingerprint"), t);
        set_mtime(d, t);
    }

    let i_old = target.join("debug/incremental/mycrate-0rkph1biu2iyr-main");
    let i_mid = target.join("debug/incremental/mycrate-2785ulxetbaam-main");
    let i_new = target.join("debug/incremental/mycrate-33uvlym7v7l8i-main");
    for (d, t) in [(&i_old, old), (&i_mid, mid), (&i_new, fresh)] {
        fs::create_dir_all(d.join("s-sess1")).unwrap();
        set_mtime(&d.join("s-sess1"), t);
        set_mtime(d, t);
    }

    let leftover = target.join("debug/.flint-trash/1-2-0/out");
    fs::create_dir_all(&leftover).unwrap();
    fs::write(leftover.join("libx.rlib"), b"x").unwrap();

    let report = sweep_target_at(&target, &SweepOpts::default(), now);
    assert!(!report.skipped_busy && !report.skipped_not_target);
    assert!(!target.join("debug/.flint-trash").exists(), "swept dirs and an interrupted sweep's leftovers must be deleted");
    assert_eq!(report.dirs_removed, 2);
    assert!(!b_old.exists(), "3rd older build/<crate>/<hash> dir must be evicted");
    assert!(b_mid.exists(), "2nd newest build/<crate>/<hash> dir must survive");
    assert!(b_new.exists(), "newest build/<crate>/<hash> dir must survive");
    assert!(b_single.exists(), "single-hash build/<crate>/<hash> dir must survive");
    assert!(!i_old.exists(), "3rd older incremental crate hash dir must be evicted");
    assert!(i_mid.exists(), "2nd newest incremental crate hash dir must survive");
    assert!(i_new.exists(), "newest incremental crate hash dir must survive");

    fs::remove_dir_all(root).unwrap();
}

/// The failure this guards against: Cargo never touches a fresh unit, so the
/// `aho-corasick` library a current build links can be older than two newer
/// variants (a check-mode build, other features). Age alone evicted it, and the
/// proc-macro that links it failed with E0460 against the sysroot's copy.
#[test]
fn sweep_keeps_dependencies_of_kept_units_and_groups_by_unit_kind() {
    let (root, target) = new_target("sweep-dep-closure");
    let now = SystemTime::now();
    let days = |d: u64| now - Duration::from_secs(d * 86400);
    let lib = "lib-aho_corasick";

    let in_use = write_unit(&target, "aho-corasick", "840c87fa05ff3dc5", lib, 10, &[], days(4));
    let newer1 = write_unit(&target, "aho-corasick", "0a4a21d8354deb22", lib, 11, &[], days(2));
    let newer2 = write_unit(&target, "aho-corasick", "bc415bb978fd8d43", lib, 12, &[], days(3));
    let dead = write_unit(&target, "aho-corasick", "aaaaaaaaaaaaaaaa", lib, 13, &[], days(5));
    // The memchr `in_use` links is older than two other variants and an unused one.
    let deep = write_unit(&target, "memchr", "1111111111111111", "lib-memchr", 1, &[], days(12));
    let memchr_new1 = write_unit(&target, "memchr", "2222222222222222", "lib-memchr", 2, &[], days(10));
    let memchr_new2 = write_unit(&target, "memchr", "3333333333333333", "lib-memchr", 3, &[], days(11));
    let memchr_dead = write_unit(&target, "memchr", "7777777777777777", "lib-memchr", 4, &[], days(13));
    // A fresh dependent of the old `in_use` unit; its dependency on `deep` is transitive.
    let regex = write_unit(&target, "regex-automata", "e6d89a95580268a6", "lib-regex_automata", 20, &[10], now);
    write_unit(&target, "aho-corasick", "840c87fa05ff3dc5", lib, 10, &[1], days(4));

    // A library, its build script and the build-script run are different groups: all survive.
    let ring_lib = write_unit(&target, "ring", "4444444444444444", "lib-ring", 30, &[32], days(6));
    let ring_bs = write_unit(&target, "ring", "5555555555555555", "build-script-build-script-build", 31, &[], days(6));
    let ring_run = write_unit(&target, "ring", "6666666666666666", "run-build-script-build-script-build", 32, &[31], days(6));

    let report = sweep_target_at(&target, &SweepOpts::default(), now);
    assert!(!report.skipped_busy && !report.skipped_not_target);
    assert!(in_use.exists(), "a dependency of a kept unit must survive");
    assert!(deep.exists(), "a transitive dependency of a kept unit must survive");
    assert!(newer1.exists() && newer2.exists(), "the two newest variants must survive");
    assert!(regex.exists());
    assert!(!dead.exists(), "an old variant nothing depends on must be evicted");
    assert!(memchr_new1.exists() && memchr_new2.exists(), "the two newest memchr variants must survive");
    assert!(!memchr_dead.exists(), "an old memchr nothing depends on must be evicted");
    assert!(ring_lib.exists() && ring_bs.exists() && ring_run.exists(), "unit kinds must not compete");
    assert_eq!(report.dirs_removed, 2);

    fs::remove_dir_all(root).unwrap();
}

/// Cargo locks the profile dir (`target/debug/.cargo-lock`), never `target/.cargo-lock`.
#[cfg(unix)]
#[test]
fn sweep_skips_profiles_a_running_cargo_holds() {
    use std::os::fd::AsRawFd;
    let (root, target) = new_target("sweep-busy");
    let now = SystemTime::now();
    let deps = target.join("debug/deps");
    let release_deps = target.join("release/deps");
    fs::create_dir_all(&deps).unwrap();
    fs::create_dir_all(&release_deps).unwrap();
    for name in CARGO_LOCKS {
        fs::write(target.join("debug").join(name), b"").unwrap();
    }
    let mut files = Vec::new();
    for (dir, h, d) in [(&deps, "a", 3), (&deps, "b", 4), (&deps, "c", 5), (&release_deps, "a", 3), (&release_deps, "b", 4), (&release_deps, "c", 5)] {
        let p = dir.join(format!("libx-{}.rlib", h.repeat(16)));
        fs::write(&p, b"x").unwrap();
        set_mtime(&p, now - Duration::from_secs(d * 86400));
        files.push(p);
    }

    for name in CARGO_LOCKS {
        let held = fs::File::open(target.join("debug").join(name)).unwrap();
        // SAFETY: `held` is a valid open file descriptor.
        assert_eq!(unsafe { libc::flock(held.as_raw_fd(), libc::LOCK_SH | libc::LOCK_NB) }, 0);
        let report = sweep_target_at(&target, &SweepOpts::default(), now);
        assert!(report.skipped_busy, "{name} held: the profile is busy");
        assert!(files[2].exists(), "{name} held: debug must be untouched");
        drop(held);
    }
    assert!(!files[5].exists(), "the free release profile is swept meanwhile");

    let report = sweep_target_at(&target, &SweepOpts::default(), now);
    assert!(!report.skipped_busy);
    assert!(!files[2].exists(), "the released debug profile is swept");
    assert!(files[0].exists() && files[1].exists());
    let held = fs::File::open(target.join("debug/.cargo-lock")).unwrap();
    // SAFETY: `held` is a valid open file descriptor; the sweep released its locks.
    assert_eq!(unsafe { libc::flock(held.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) }, 0);

    fs::remove_dir_all(root).unwrap();
}

/// Create an `incremental/<name>` dir with the given `(session_name, mtime, payload_bytes)`
/// entries plus matching rustc `.lock` files, setting `dir_mtime` on the crate dir itself.
fn write_incr_dir(
    profile_dir: &Path,
    name: &str,
    sessions: &[(&str, SystemTime, usize)],
    dir_mtime: SystemTime,
) -> PathBuf {
    let dir = profile_dir.join("incremental").join(name);
    fs::create_dir_all(&dir).unwrap();
    for &(sname, stime, payload_bytes) in sessions {
        let sdir = dir.join(sname);
        fs::create_dir_all(&sdir).unwrap();
        if payload_bytes > 0 {
            let obj = sdir.join("cgu0.o");
            fs::write(&obj, vec![b'z'; payload_bytes]).unwrap();
            set_mtime(&obj, stime);
        }
        let lock_name = if sname.starts_with("s-") && sname.bytes().filter(|&b| b == b'-').count() == 3 {
            let (base, _) = sname.rsplit_once('-').unwrap();
            format!("{base}.lock")
        } else {
            format!("{sname}.lock")
        };
        let lock_path = dir.join(lock_name);
        fs::write(&lock_path, b"").unwrap();
        set_mtime(&lock_path, stime);
        set_mtime(&sdir, stime);
    }
    set_mtime(&dir, dir_mtime);
    dir
}

#[test]
fn sweep_caps_incremental_dirs_past_hot_grace_and_protects_hot_dirs() {
    let (root, target) = new_target("sweep-incr-cap-fresh");
    let debug = target.join("debug");
    let now = SystemTime::now();
    let mins = |m: u64| now - Duration::from_secs(m * 60);
    let hours = |h: u64| now - Duration::from_secs(h * 3600);

    // 5 dirs touched 2h-6h ago (past the 1h hot-grace floor, still well inside 24h --keep-hours).
    let d1 = write_incr_dir(&debug, "nativeview_ui-0000000000001-main", &[("s-hpcv1-1111111-final", hours(6), 8192)], hours(6));
    let d2 = write_incr_dir(&debug, "nativeview_ui-0000000000002-main", &[("s-hpcv2-2222222-final", hours(5), 8192)], hours(5));
    let d3 = write_incr_dir(&debug, "nativeview_ui-0000000000003-main", &[("s-hpcv3-3333333-final", hours(4), 8192)], hours(4));
    let d4 = write_incr_dir(&debug, "nativeview_ui-0000000000004-main", &[("s-hpcv4-4444444-final", hours(3), 8192)], hours(3));
    let d5 = write_incr_dir(&debug, "nativeview_ui-0000000000005-main", &[("s-hpcv5-5555555-final", hours(2), 8192)], hours(2));

    // 5 hot dirs touched 5-25 min ago (inside 1h hot-grace floor): all must survive default 24h sweep!
    let h1 = write_incr_dir(&debug, "hot_loop-0000000000001-main", &[("s-hpcv1-1111111-final", mins(25), 8192)], mins(25));
    let h2 = write_incr_dir(&debug, "hot_loop-0000000000002-main", &[("s-hpcv2-2222222-final", mins(20), 8192)], mins(20));
    let h3 = write_incr_dir(&debug, "hot_loop-0000000000003-main", &[("s-hpcv3-3333333-final", mins(15), 8192)], mins(15));
    let h4 = write_incr_dir(&debug, "hot_loop-0000000000004-main", &[("s-hpcv4-4444444-final", mins(10), 8192)], mins(10));
    let h5 = write_incr_dir(&debug, "hot_loop-0000000000005-main", &[("s-hpcv5-5555555-final", mins(5), 8192)], mins(5));

    let dry = sweep_target_at(&target, &SweepOpts { dry_run: true, ..SweepOpts::default() }, now);
    assert_eq!(dry.dirs_removed, 3, "dry-run must report 3 excess dirs past hot grace and spare hot_loop");
    assert!(dry.bytes_freed >= 3 * 4096, "dry-run must report bytes of evicted sessions");
    assert!(d1.exists() && d2.exists() && d3.exists() && d4.exists() && d5.exists());

    let real = sweep_target_at(&target, &SweepOpts::default(), now);
    assert_eq!(real.dirs_removed, 3);
    assert_eq!(real.bytes_freed, dry.bytes_freed);
    assert!(!d1.exists() && !d2.exists() && !d3.exists(), "3 oldest dirs past hot grace must be evicted");
    assert!(d4.exists() && d5.exists(), "2 newest dirs must survive");
    assert!(h1.exists() && h2.exists() && h3.exists() && h4.exists() && h5.exists(), "dirs within 1h hot grace must survive");

    // With --keep-hours 0.25 (15m hot grace): h1 (25m) and h2 (20m) are past 15m and beyond keep_hashes=2 -> evicted;
    // h3 (15m -> past 15m) is 3rd newest -> evicted; h4 (10m) and h5 (5m) survive.
    let short_grace = sweep_target_at(
        &target,
        &SweepOpts { keep_age: Duration::from_secs(15 * 60), ..SweepOpts::default() },
        now,
    );
    assert_eq!(short_grace.dirs_removed, 3);
    assert!(!h1.exists() && !h2.exists() && !h3.exists());
    assert!(h4.exists() && h5.exists());

    fs::remove_dir_all(root).unwrap();
}

#[test]
fn sweep_incremental_edge_cases_fewer_exact_orphan_and_mtime_ties() {
    let (root, target) = new_target("sweep-incr-edge-cases");
    let debug = target.join("debug");
    let now = SystemTime::now();
    let age_36h = now - Duration::from_secs(36 * 3600);
    let age_5d = now - Duration::from_secs(5 * 86400);
    let tied_t = now - Duration::from_secs(2 * 3600);

    // Fewer than N (1 dir), 36h old (< 72h orphan cutoff): must survive.
    let few = write_incr_dir(&debug, "few_crate-0000000000001-main", &[("s-hpcv1-1111111-final", age_36h, 4096)], age_36h);

    // Exactly N (2 dirs), 36h old (< 72h orphan cutoff): both must survive.
    let exact1 = write_incr_dir(&debug, "exact_crate-0000000000001-main", &[("s-hpcv1-1111111-final", age_36h, 4096)], age_36h);
    let exact2 = write_incr_dir(&debug, "exact_crate-0000000000002-main", &[("s-hpcv2-2222222-final", age_36h, 4096)], age_36h);

    // Orphaned single crate dir (5 days old >= 72h): must be reaped even when <= keep_hashes.
    let orphan = write_incr_dir(&debug, "orphan_crate-0000000000001-main", &[("s-hpcv1-1111111-final", age_5d, 4096)], age_5d);

    // Ties in mtime (2h ago, past hot grace): deterministic tie-breaker keeps 2 and evicts 1.
    let tie_a = write_incr_dir(&debug, "tied_crate-0000000000aaa-main", &[("s-hpcv1-1111111-final", tied_t, 4096)], tied_t);
    let tie_b = write_incr_dir(&debug, "tied_crate-0000000000bbb-main", &[("s-hpcv2-2222222-final", tied_t, 4096)], tied_t);
    let tie_c = write_incr_dir(&debug, "tied_crate-0000000000ccc-main", &[("s-hpcv3-3333333-final", tied_t, 4096)], tied_t);

    let report = sweep_target_at(&target, &SweepOpts::default(), now);
    assert_eq!(report.dirs_removed, 2, "must evict tied_c and reap 5-day-old orphan");
    assert!(few.exists(), "single 36h incremental dir (< N, < orphan cutoff) must survive");
    assert!(exact1.exists() && exact2.exists(), "exactly N 36h dirs must survive");
    assert!(!orphan.exists(), "orphaned crate dir older than 72h must be reaped even when <= N");
    assert!(tie_a.exists() && tie_b.exists(), "deterministic tie-breaker keeps first 2 paths");
    assert!(!tie_c.exists(), "3rd tied dir must be evicted");

    fs::remove_dir_all(root).unwrap();
}

#[cfg(unix)]
#[test]
fn sweep_incremental_respects_rustc_session_locks() {
    use std::os::fd::AsRawFd;

    let (root, target) = new_target("sweep-incr-locks");
    let debug = target.join("debug");
    let now = SystemTime::now();
    let hours = |h: u64| now - Duration::from_secs(h * 3600);
    let old_5d = now - Duration::from_secs(5 * 86400);

    // 1. Locked oldest dir (shared lock, simulating rustc reading a -final session).
    let ol_old = write_incr_dir(&debug, "oldest_locked-0000000000001-main", &[("s-hpcv1-1111111-final", hours(5), 4096)], hours(5));
    let ol_mid = write_incr_dir(&debug, "oldest_locked-0000000000002-main", &[("s-hpcv2-2222222-final", hours(4), 4096)], hours(4));
    let ol_new = write_incr_dir(&debug, "oldest_locked-0000000000003-main", &[("s-hpcv3-3333333-final", hours(3), 4096)], hours(3));

    // 2. Locked newest dir (exclusive lock, simulating rustc writing a -working session).
    let nl_old = write_incr_dir(&debug, "newest_locked-0000000000001-main", &[("s-hpcv1-1111111-final", hours(5), 4096)], hours(5));
    let nl_mid = write_incr_dir(&debug, "newest_locked-0000000000002-main", &[("s-hpcv2-2222222-final", hours(4), 4096)], hours(4));
    let nl_new = write_incr_dir(&debug, "newest_locked-0000000000003-main", &[("s-hpcv3-3333333-working", hours(3), 4096)], hours(3));

    // 3. Kept dir with a locked old inner session: must not delete the locked session or its lock file.
    let li_dir = write_incr_dir(
        &debug,
        "locked_inner-0000000000001-main",
        &[("s-hpcv1-1111111-final", old_5d, 4096), ("s-hpcv2-2222222-final", hours(2), 4096)],
        hours(2),
    );

    // 4. Crate dir with a locked `.lock` file before its `-working` session dir exists yet.
    let pre_old = write_incr_dir(&debug, "pre_session_lock-0000000000001-main", &[], hours(5));
    fs::write(pre_old.join("s-hpcv9-9999999.lock"), b"").unwrap();
    set_mtime(&pre_old, hours(5));
    let pre_mid = write_incr_dir(&debug, "pre_session_lock-0000000000002-main", &[("s-hpcv2-2222222-final", hours(4), 4096)], hours(4));
    let pre_new = write_incr_dir(&debug, "pre_session_lock-0000000000003-main", &[("s-hpcv3-3333333-final", hours(3), 4096)], hours(3));

    // 5. Kept dir with an unlocked old inner session: both session dir and its `.lock` file are removed.
    let ui_dir = write_incr_dir(
        &debug,
        "unlocked_inner-0000000000001-main",
        &[("s-hpcv1-1111111-final", old_5d, 4096), ("s-hpcv2-2222222-final", hours(2), 4096)],
        hours(2),
    );

    // 6. Locked orphaned dir (5 days old >= 72h): must survive while locked.
    let lo_dir = write_incr_dir(&debug, "locked_orphan-0000000000001-main", &[("s-hpcv1-1111111-final", old_5d, 4096)], old_5d);

    let lock_ol = fs::OpenOptions::new().read(true).write(true).open(ol_old.join("s-hpcv1-1111111.lock")).unwrap();
    let lock_nl = fs::OpenOptions::new().read(true).write(true).open(nl_new.join("s-hpcv3-3333333.lock")).unwrap();
    let lock_li = fs::OpenOptions::new().read(true).write(true).open(li_dir.join("s-hpcv1-1111111.lock")).unwrap();
    let lock_pre = fs::OpenOptions::new().read(true).write(true).open(pre_old.join("s-hpcv9-9999999.lock")).unwrap();
    let lock_lo = fs::OpenOptions::new().read(true).write(true).open(lo_dir.join("s-hpcv1-1111111.lock")).unwrap();
    // SAFETY: each file is a valid open descriptor held for the duration of the check.
    unsafe {
        assert_eq!(libc::flock(lock_ol.as_raw_fd(), libc::LOCK_SH | libc::LOCK_NB), 0);
        assert_eq!(libc::flock(lock_nl.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB), 0);
        assert_eq!(libc::flock(lock_li.as_raw_fd(), libc::LOCK_SH | libc::LOCK_NB), 0);
        assert_eq!(libc::flock(lock_pre.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB), 0);
        assert_eq!(libc::flock(lock_lo.as_raw_fd(), libc::LOCK_SH | libc::LOCK_NB), 0);
    }

    // Dry-run must not count locked dirs/sessions.
    let dry = sweep_target_at(&target, &SweepOpts { dry_run: true, ..SweepOpts::default() }, now);
    assert_eq!(dry.dirs_removed, 2, "only nl_old and unlocked_inner/s-hpcv1-1111111-final should be planned");
    assert_eq!(dry.files_removed, 1, "unlocked_inner/s-hpcv1-1111111.lock should be planned");

    let real = sweep_target_at(&target, &SweepOpts::default(), now);
    assert_eq!(real.dirs_removed, 2);
    assert_eq!(real.files_removed, 1);

    assert!(ol_old.exists() && ol_mid.exists() && ol_new.exists(), "locked oldest session dir must survive");
    assert!(pre_old.exists() && pre_mid.exists() && pre_new.exists(), "dir with locked pre-session .lock must survive");
    assert!(lo_dir.exists(), "locked 5d orphan dir must survive");
    assert!(!nl_old.exists(), "oldest unlocked dir of newest_locked must be evicted");
    assert!(nl_mid.exists() && nl_new.exists(), "newest (locked) and 2nd newest must survive");
    assert!(li_dir.join("s-hpcv1-1111111-final").exists(), "locked old inner session must survive");
    assert!(li_dir.join("s-hpcv1-1111111.lock").exists(), "locked old inner lock file must survive");
    assert!(!ui_dir.join("s-hpcv1-1111111-final").exists(), "unlocked old inner session must be removed");
    assert!(!ui_dir.join("s-hpcv1-1111111.lock").exists(), "unlocked old inner rustc .lock file must be removed");
    assert!(ui_dir.join("s-hpcv2-2222222-final").exists());

    // Once released, the previously locked oldest dirs, orphan, and inner session can be swept.
    drop(lock_ol);
    drop(lock_nl);
    drop(lock_li);
    drop(lock_pre);
    drop(lock_lo);

    let after = sweep_target_at(&target, &SweepOpts::default(), now);
    assert_eq!(after.dirs_removed, 4);
    assert_eq!(after.files_removed, 1);
    assert!(!ol_old.exists(), "released oldest dir must now be evicted");
    assert!(!pre_old.exists(), "released pre-session lock dir must now be evicted");
    assert!(!lo_dir.exists(), "released 5d orphan dir must now be reaped");
    assert!(!li_dir.join("s-hpcv1-1111111-final").exists(), "released old inner session must now be evicted");
    assert!(!li_dir.join("s-hpcv1-1111111.lock").exists());

    fs::remove_dir_all(root).unwrap();
}

#[test]
fn sweep_incremental_handles_empty_dirs_stray_files_and_names_with_dashes_or_suffixes() {
    let (root, target) = new_target("sweep-incr-names-strays");
    let debug = target.join("debug");
    let now = SystemTime::now();
    let hours = |h: u64| now - Duration::from_secs(h * 3600);
    let age_36h = now - Duration::from_secs(36 * 3600);

    // Dir with no session (< N, < 72h): must survive.
    let empty_only = write_incr_dir(&debug, "empty_only-0000000000001-main", &[], age_36h);

    // 3 dirs where the oldest has no session (falls back to dir mtime): oldest evicted.
    let empty_old = write_incr_dir(&debug, "empty_extra-0000000000001-main", &[], hours(5));
    let empty_mid = write_incr_dir(&debug, "empty_extra-0000000000002-main", &[("s-hpcv2-2222222-final", hours(4), 4096)], hours(4));
    let empty_new = write_incr_dir(&debug, "empty_extra-0000000000003-main", &[("s-hpcv3-3333333-final", hours(3), 4096)], hours(3));

    // Stray file & non-incremental dirs directly under `incremental/`, plus stray file in kept crate dir.
    let stray_root_file = debug.join("incremental/.DS_Store");
    fs::write(&stray_root_file, b"stray").unwrap();
    let stray_root_dir = debug.join("incremental/not_a_crate_hash");
    fs::create_dir_all(&stray_root_dir).unwrap();
    fs::write(stray_root_dir.join("keep.txt"), b"keep").unwrap();
    // Non-rustc suffix (`-backup`) must NOT be treated as an incremental dir (P3).
    let stray_suffix_old = write_incr_dir(&debug, "mycrate-0000000000001-backup", &[("s-hpcv1-1111111-final", hours(5), 4096)], hours(5));
    let stray_suffix_mid = write_incr_dir(&debug, "mycrate-0000000000002-backup", &[("s-hpcv2-2222222-final", hours(4), 4096)], hours(4));
    let stray_suffix_new = write_incr_dir(&debug, "mycrate-0000000000003-backup", &[("s-hpcv3-3333333-final", hours(3), 4096)], hours(3));
    let stray_inner_file = empty_new.join("README.txt");
    fs::write(&stray_inner_file, b"keep").unwrap();

    // Crate name with dashes.
    let dash_old = write_incr_dir(&debug, "my-dashed-crate-0000000000001-main", &[("s-hpcv1-1111111-final", hours(5), 4096)], hours(5));
    let dash_mid = write_incr_dir(&debug, "my-dashed-crate-0000000000002-main", &[("s-hpcv2-2222222-final", hours(4), 4096)], hours(4));
    let dash_new = write_incr_dir(&debug, "my-dashed-crate-0000000000003-main", &[("s-hpcv3-3333333-final", hours(3), 4096)], hours(3));

    // Crate name with underscores having BOTH `-main` and `-lto` suffixes.
    let u_main_old = write_incr_dir(&debug, "my_under_crate-0000000000001-main", &[("s-hpcv1-1111111-final", hours(7), 4096)], hours(7));
    let u_main_mid = write_incr_dir(&debug, "my_under_crate-0000000000002-main", &[("s-hpcv2-2222222-final", hours(6), 4096)], hours(6));
    let u_main_new = write_incr_dir(&debug, "my_under_crate-0000000000003-main", &[("s-hpcv3-3333333-final", hours(5), 4096)], hours(5));
    let u_lto_old = write_incr_dir(&debug, "my_under_crate-0000000000001-lto", &[("s-hpcv4-4444444-final", hours(4), 4096)], hours(4));
    let u_lto_mid = write_incr_dir(&debug, "my_under_crate-0000000000002-lto", &[("s-hpcv5-5555555-final", hours(3), 4096)], hours(3));
    let u_lto_new = write_incr_dir(&debug, "my_under_crate-0000000000003-lto", &[("s-hpcv6-6666666-final", hours(2), 4096)], hours(2));

    // Legacy no-suffix incremental dirs (`<crate>-<hash>`).
    let leg_old = write_incr_dir(&debug, "legacy_crate-0000000000001", &[("s-hpcv1-1111111-final", hours(5), 4096)], hours(5));
    let leg_mid = write_incr_dir(&debug, "legacy_crate-0000000000002", &[("s-hpcv2-2222222-final", hours(4), 4096)], hours(4));
    let leg_new = write_incr_dir(&debug, "legacy_crate-0000000000003", &[("s-hpcv3-3333333-final", hours(3), 4096)], hours(3));

    let report = sweep_target_at(&target, &SweepOpts::default(), now);
    assert_eq!(report.dirs_removed, 5);
    assert!(empty_only.exists());
    assert!(!empty_old.exists() && empty_mid.exists() && empty_new.exists());
    assert!(stray_root_file.exists(), "stray file under incremental/ must survive");
    assert!(stray_root_dir.join("keep.txt").exists(), "stray non-crate dir under incremental/ must survive");
    assert!(stray_suffix_old.exists() && stray_suffix_mid.exists() && stray_suffix_new.exists(), "non-main/lto suffix dirs must survive");
    assert!(stray_inner_file.exists(), "stray file inside kept crate dir must survive");
    assert!(!dash_old.exists() && dash_mid.exists() && dash_new.exists());
    assert!(!u_main_old.exists() && u_main_mid.exists() && u_main_new.exists(), "-main group keeps newest 2");
    assert!(!u_lto_old.exists() && u_lto_mid.exists() && u_lto_new.exists(), "-lto group keeps newest 2");
    assert!(!leg_old.exists() && leg_mid.exists() && leg_new.exists(), "no-suffix group keeps newest 2");

    fs::remove_dir_all(root).unwrap();
}

#[test]
fn sweep_incremental_across_profiles_triples_nested_targets_and_all() {
    let root = store::test_dir("sweep-incr-multi-nested-all");
    let store_dir = root.join("store");
    let target1 = root.join("proj1/target");
    let target2 = root.join("proj2/target");
    for t in [&target1, &target2] {
        fs::create_dir_all(t).unwrap();
        fs::write(t.join("CACHEDIR.TAG"), CARGO_CACHEDIR_TAG).unwrap();
    }

    // Nested Cargo target roots inside target1:
    let nested_ra = target1.join("ra");
    fs::create_dir_all(&nested_ra).unwrap();
    fs::write(nested_ra.join("CACHEDIR.TAG"), CARGO_CACHEDIR_TAG).unwrap();
    let nested_sub = target1.join("subproj/target");
    fs::create_dir_all(&nested_sub).unwrap();
    fs::write(nested_sub.join("CACHEDIR.TAG"), CARGO_CACHEDIR_TAG).unwrap();
    let nested_toml = target1.join("toolproj/target");
    fs::create_dir_all(&nested_toml).unwrap();
    fs::write(target1.join("toolproj/Cargo.toml"), b"[package]\nname = \"toolproj\"\n").unwrap();

    // Non-target scratch directory with a `build` subdir: must NOT be touched.
    let scratch_file = target1.join("scratch/build/keep.bin");
    fs::create_dir_all(scratch_file.parent().unwrap()).unwrap();
    fs::write(&scratch_file, b"keep").unwrap();

    let now = SystemTime::now();
    let hours = |h: u64| now - Duration::from_secs(h * 3600);

    let profiles = [
        target1.join("debug"),
        target1.join("release"),
        target1.join("wasm32-unknown-unknown/debug"),
        nested_ra.join("debug"),
        nested_sub.join("debug"),
        nested_sub.join("aarch64-apple-darwin/debug"),
        nested_toml.join("debug"),
        target2.join("debug"),
    ];

    let mut evicted_expected = Vec::new();
    let mut kept_expected = Vec::new();
    for p in &profiles {
        evicted_expected.push(write_incr_dir(p, "app-0000000000001-main", &[("s-hpcv1-1111111-final", hours(5), 4096)], hours(5)));
        kept_expected.push(write_incr_dir(p, "app-0000000000002-main", &[("s-hpcv2-2222222-final", hours(4), 4096)], hours(4)));
        kept_expected.push(write_incr_dir(p, "app-0000000000003-main", &[("s-hpcv3-3333333-final", hours(3), 4096)], hours(3)));
    }

    record_target(&store_dir, &target1);
    record_target(&store_dir, &target2);

    // Dry-run across all recorded targets (`--all`).
    let (swept_dry, dry) = sweep_recorded_targets(&store_dir, &SweepOpts { dry_run: true, ..SweepOpts::default() });
    assert_eq!(swept_dry, 2);
    assert_eq!(dry.dirs_removed, profiles.len() as u64);
    assert!(evicted_expected.iter().all(|p| p.exists()));

    // Real run across all recorded targets.
    let (swept_real, real) = sweep_recorded_targets(&store_dir, &SweepOpts::default());
    assert_eq!(swept_real, 2);
    assert_eq!(real.dirs_removed, profiles.len() as u64);
    for p in &evicted_expected {
        assert!(!p.exists(), "expected evicted: {}", p.display());
    }
    for p in &kept_expected {
        assert!(p.exists(), "expected kept: {}", p.display());
    }
    assert!(scratch_file.exists(), "non-target scratch dir must survive");

    fs::remove_dir_all(root).unwrap();
}

#[test]
fn parses_incremental_group_keys() {
    assert_eq!(parse_incremental_group("nativeview_ui-0rkph1biu2iyr-main"), Some(("nativeview_ui", "main")));
    assert_eq!(parse_incremental_group("nativeview_arch_invariants-10pie915kyell-lto"), Some(("nativeview_arch_invariants", "lto")));
    assert_eq!(parse_incremental_group("mycrate-1111111111111111"), Some(("mycrate", "")));
    assert_eq!(parse_incremental_group("my-dashed-crate-0rkph1biu2iyr-main"), Some(("my-dashed-crate", "main")));
    assert_eq!(parse_incremental_group("my-dashed-crate-0rkph1biu2iyr"), Some(("my-dashed-crate", "")));
    assert_eq!(parse_incremental_group("mycrate-0rkph1biu2iyr-backup"), None);
    assert_eq!(parse_incremental_group("mycrate-0rkph1biu2iyr-keep"), None);
    assert_eq!(parse_incremental_group("not-incremental"), None);
    assert_eq!(parse_incremental_group("-0rkph1biu2iyr-main"), None);
    assert_eq!(parse_incremental_group("mycrate-0rkph1biu2iyr-"), None);
    assert_eq!(parse_incremental_group("UPPER-0123456789ABC-main"), None);
}

#[test]
fn sweep_cmd_supports_all_and_dry_run_flags() {
    let root = store::test_dir("sweep-cmd-all");
    let store_dir = root.join("store");
    let target = root.join("proj/target");
    fs::create_dir_all(&target).unwrap();
    fs::write(target.join("CACHEDIR.TAG"), CARGO_CACHEDIR_TAG).unwrap();

    let now = SystemTime::now();
    let hours = |h: u64| now - Duration::from_secs(h * 3600);
    let debug = target.join("debug");
    let d1 = write_incr_dir(&debug, "app-0000000000001-main", &[("s-hpcv1-1111111-final", hours(5), 4096)], hours(5));
    let d2 = write_incr_dir(&debug, "app-0000000000002-main", &[("s-hpcv2-2222222-final", hours(4), 4096)], hours(4));
    let d3 = write_incr_dir(&debug, "app-0000000000003-main", &[("s-hpcv3-3333333-final", hours(3), 4096)], hours(3));
    record_target(&store_dir, &target);

    let dry_args: Vec<String> = ["--all", "--dry-run", "--keep-hashes", "2", "--keep-hours", "24"]
        .into_iter()
        .map(str::to_owned)
        .collect();
    assert_eq!(run_cmd(&dry_args, &root, Some(&store_dir)), 0);
    assert!(d1.exists() && d2.exists() && d3.exists(), "--dry-run --all must not delete anything");

    let run_args: Vec<String> = ["--all", "--keep-hashes", "2", "--keep-hours", "24"]
        .into_iter()
        .map(str::to_owned)
        .collect();
    assert_eq!(run_cmd(&run_args, &root, Some(&store_dir)), 0);
    assert!(!d1.exists() && d2.exists() && d3.exists(), "--all must sweep recorded target");

    fs::remove_dir_all(root).unwrap();
}

/// P1-3: Older rustc finalizes sessions as `s-<ts>-<rand>-<25-char-hash>` with lock `s-<ts>-<rand>.lock`.
#[cfg(unix)]
#[test]
fn sweep_incremental_hashed_session_lock_names() {
    use std::os::fd::AsRawFd;

    assert_eq!(
        session_lock_names("s-hpaabf0tvp-1489k61-bzke56h2jbwpsj8aoh6etx4y7")[0].as_deref(),
        Some("s-hpaabf0tvp-1489k61.lock")
    );
    assert_eq!(
        session_lock_names("s-hpcv4jf3gn-18mb173-final")[0].as_deref(),
        Some("s-hpcv4jf3gn-18mb173.lock")
    );
    assert_eq!(
        session_lock_names("s-hpcv4jf3gn-18mb173-working")[0].as_deref(),
        Some("s-hpcv4jf3gn-18mb173.lock")
    );

    let (root, target) = new_target("sweep-incr-hashed-sess");
    let debug = target.join("debug");
    let now = SystemTime::now();
    let old_5d = now - Duration::from_secs(5 * 86400);
    let age_2h = now - Duration::from_secs(2 * 3600);

    let dir = write_incr_dir(
        &debug,
        "nativeview_blur_tui-0ud5pqro1fxwk",
        &[
            ("s-hpaabf0tvp-1489k61-bzke56h2jbwpsj8aoh6etx4y7", old_5d, 4096),
            ("s-hpaabf9999-9999999-127kf6l4zaqj2epgyf87nsgar", age_2h, 4096),
        ],
        age_2h,
    );

    // While locked, old hashed session and its lock survive.
    let lock = fs::OpenOptions::new().read(true).write(true).open(dir.join("s-hpaabf0tvp-1489k61.lock")).unwrap();
    // SAFETY: `lock` is a valid open file descriptor.
    assert_eq!(unsafe { libc::flock(lock.as_raw_fd(), libc::LOCK_SH | libc::LOCK_NB) }, 0);
    let r_locked = sweep_target_at(&target, &SweepOpts::default(), now);
    assert_eq!(r_locked.dirs_removed, 0);
    assert!(dir.join("s-hpaabf0tvp-1489k61-bzke56h2jbwpsj8aoh6etx4y7").exists());
    assert!(dir.join("s-hpaabf0tvp-1489k61.lock").exists());

    // Once unlocked, both old hashed session and `s-hpaabf0tvp-1489k61.lock` are removed.
    drop(lock);
    let r_free = sweep_target_at(&target, &SweepOpts::default(), now);
    assert_eq!(r_free.dirs_removed, 1);
    assert_eq!(r_free.files_removed, 1);
    assert!(!dir.join("s-hpaabf0tvp-1489k61-bzke56h2jbwpsj8aoh6etx4y7").exists());
    assert!(!dir.join("s-hpaabf0tvp-1489k61.lock").exists());
    assert!(dir.join("s-hpaabf9999-9999999-127kf6l4zaqj2epgyf87nsgar").exists());

    fs::remove_dir_all(root).unwrap();
}

/// P2-4 & P3: Never treat SwiftPM CACHEDIR.TAG dirs or Xcode DerivedData `Build/`
/// (on case-insensitive APFS) as Cargo targets/profiles, and never create `.flint-trash`
/// when nothing is moved. Also verify per-run `.flint-trash/<stamp>-<pid>` reaping.
#[test]
fn sweep_ignores_swiftpm_xcode_skips_empty_trash_and_reaps_dead_pid_trash() {
    let (root, target) = new_target("sweep-p2-4-p3-trash");
    let now = SystemTime::now();
    let hours = |h: u64| now - Duration::from_secs(h * 3600);

    // 1. SwiftPM build dir with SwiftPM CACHEDIR.TAG + `debug/incremental` lookalike.
    let swift_pkg = target.join("nv-check-build/backend-apple");
    fs::create_dir_all(&swift_pkg).unwrap();
    fs::write(swift_pkg.join("CACHEDIR.TAG"), SWIFTPM_CACHEDIR_TAG).unwrap();
    let swift_d1 = write_incr_dir(&swift_pkg.join("debug"), "app-0000000000001-main", &[("s-hpcv1-1111111-final", hours(5), 4096)], hours(5));
    let swift_d2 = write_incr_dir(&swift_pkg.join("debug"), "app-0000000000002-main", &[("s-hpcv2-2222222-final", hours(4), 4096)], hours(4));
    let swift_d3 = write_incr_dir(&swift_pkg.join("debug"), "app-0000000000003-main", &[("s-hpcv3-3333333-final", hours(3), 4096)], hours(3));

    // 2. Xcode DerivedData `target/apple-ios-tests/Build/...` (capital `Build/` matches `build` on APFS!).
    let xcode_root = target.join("apple-ios-tests");
    let xcode_artifact = xcode_root.join("Build/Products/0075f06bcd928b19/out");
    let xcode_artifact2 = xcode_root.join("Build/Products/018969925817cb83/out");
    let xcode_artifact3 = xcode_root.join("Build/Products/0443a48ee93d341b/out");
    for d in [&xcode_artifact, &xcode_artifact2, &xcode_artifact3] {
        fs::create_dir_all(d).unwrap();
        fs::write(d.join("App.o"), b"macho").unwrap();
        set_mtime(d.parent().unwrap(), hours(50));
    }

    // 3. Idle Cargo profile with nothing to remove -> `.flint-trash` must NOT be created.
    let release = target.join("release");
    let rel_keep = write_incr_dir(&release, "app-0000000000001-main", &[("s-hpcv1-1111111-final", hours(2), 4096)], hours(2));

    // 4. Per-run `.flint-trash/<stamp>-<pid>/`: unlocked orphan reaped (even with PID 1 / EPERM),
    //    locked `.flint-trash/<stamp>-<pid>/.lock` preserved (even with a dead PID), and malformed
    //    `-12345` reaped.
    let debug = target.join("debug");
    let _dbg_keep = write_incr_dir(&debug, "app-0000000000001-main", &[("s-hpcv1-1111111-final", hours(2), 4096)], hours(2));
    let orphan_pid1 = debug.join(".flint-trash/1000-1");
    let locked_trash = debug.join(".flint-trash/1000-999999999");
    let malformed_trash = debug.join(format!(".flint-trash/-{}", std::process::id()));
    fs::create_dir_all(&orphan_pid1).unwrap();
    fs::write(orphan_pid1.join(".lock"), b"").unwrap();
    fs::write(orphan_pid1.join("stale"), b"x").unwrap();
    fs::create_dir_all(&locked_trash).unwrap();
    fs::write(locked_trash.join(".lock"), b"").unwrap();
    fs::write(locked_trash.join("active"), b"y").unwrap();
    fs::create_dir_all(&malformed_trash).unwrap();
    fs::write(malformed_trash.join("junk"), b"z").unwrap();

    #[cfg(unix)]
    let trash_lock_guard = {
        use std::os::fd::AsRawFd;
        let f = fs::OpenOptions::new().read(true).write(true).open(locked_trash.join(".lock")).unwrap();
        // SAFETY: `f` is a valid open file descriptor.
        assert_eq!(unsafe { libc::flock(f.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) }, 0);
        f
    };

    let report = sweep_target_at(&target, &SweepOpts::default(), now);
    assert_eq!(report.dirs_removed, 0);
    assert!(swift_d1.exists() && swift_d2.exists() && swift_d3.exists(), "SwiftPM dirs must never be swept");
    assert!(xcode_artifact.exists() && xcode_artifact2.exists() && xcode_artifact3.exists(), "Xcode DerivedData Build/ must never be swept");
    assert!(!xcode_root.join(".flint-trash").exists(), "Xcode dir must not get .flint-trash");
    assert!(rel_keep.exists());
    assert!(!release.join(".flint-trash").exists(), "empty sweep must not create .flint-trash");
    assert!(!orphan_pid1.exists(), "unlocked orphan trash subdir (even PID 1) must be reaped");
    assert!(!malformed_trash.exists(), "malformed `-<pid>` trash entry must be reaped");
    #[cfg(unix)]
    {
        assert!(locked_trash.exists(), "trash subdir with held `.lock` must survive");
        drop(trash_lock_guard);
        let _ = sweep_target_at(&target, &SweepOpts::default(), now);
        assert!(!locked_trash.exists(), "trash subdir must be reaped once `.lock` is released");
        assert!(!debug.join(".flint-trash").exists(), "empty .flint-trash must be removed");
    }

    fs::remove_dir_all(root).unwrap();
}

/// P1-2: A new `.lock` or `*-working` session appearing between planning and execution
/// must abort eviction of that crate dir so a concurrent rustc is never deleted.
#[cfg(unix)]
#[test]
fn sweep_incremental_toctou_new_session_between_plan_and_execute_is_spared() {
    let (root, target) = new_target("sweep-p1-2-toctou");
    let debug = target.join("debug");
    let now = SystemTime::now();
    let hours = |h: u64| now - Duration::from_secs(h * 3600);

    let d1 = write_incr_dir(&debug, "app-0000000000001-main", &[("s-hpcv1-1111111-final", hours(5), 4096)], hours(5));
    let d2 = write_incr_dir(&debug, "app-0000000000002-main", &[("s-hpcv2-2222222-final", hours(4), 4096)], hours(4));
    let _d3 = write_incr_dir(&debug, "app-0000000000003-main", &[("s-hpcv3-3333333-final", hours(3), 4096)], hours(3));
    let _d4 = write_incr_dir(&debug, "app-0000000000004-main", &[("s-hpcv4-4444444-final", hours(2), 4096)], hours(2));

    let mut plan = Plan::default();
    plan_incremental(&debug, &SweepOpts::default(), now, &mut plan);

    // Simulate concurrent rustc starting in d1 (new .lock) and d2 (new -working dir) AFTER planning!
    fs::write(d1.join("s-new999-aaaaaaa.lock"), b"").unwrap();
    fs::create_dir_all(d2.join("s-new888-bbbbbbb-working")).unwrap();

    let mut report = SweepReport::default();
    let exec = execute(&debug, plan, &mut report);
    finalize_trash(&debug, exec, now, &mut report);

    assert!(d1.exists(), "dir where a new .lock appeared after planning must survive");
    assert!(d2.exists(), "dir where a new -working dir appeared after planning must survive");
    assert_eq!(report.dirs_removed, 0);

    // Part B: Post-rename TOCTOU check restores a moved dir back to its original path
    // if a lock becomes held on a `.lock` file inside the moved inode before deletion.
    use std::os::fd::AsRawFd;
    let d5 = write_incr_dir(&debug, "restore_me-0000000000001-main", &[("s-hpcv1-1111111-final", hours(5), 4096)], hours(5));
    let run_trash = debug.join(".flint-trash/3000-restore");
    let moved_trash = run_trash.join("incr-0");
    fs::create_dir_all(&run_trash).unwrap();
    fs::rename(&d5, &moved_trash).unwrap();
    let lock = fs::OpenOptions::new().read(true).write(true).open(moved_trash.join("s-hpcv1-1111111.lock")).unwrap();
    // SAFETY: `lock` is a valid open descriptor.
    assert_eq!(unsafe { libc::flock(lock.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) }, 0);
    let known: HashSet<OsString> = [OsString::from("s-hpcv1-1111111.lock")].into_iter().collect();
    let confirmed_idle = verify_or_restore_trashed_incr(&moved_trash, &d5, &known, &HashSet::new());
    let mut r2 = SweepReport::default();
    let trash_lock = try_lock_create_exclusive(&run_trash.join(TRASH_LOCK_FILE));
    finalize_trash(
        &debug,
        ExecResult {
            run_trash: Some(run_trash),
            run_trash_lock: trash_lock,
            deletable_trash: Vec::new(),
        },
        now,
        &mut r2,
    );
    drop(lock);
    assert!(!confirmed_idle);
    assert!(d5.exists(), "trashed incremental dir that became locked must be moved back before deletion");
    assert!(!moved_trash.exists());
    assert_eq!(r2.dirs_removed, 0);

    // Part C: `FileLock::Missing` for an enumerated `.lock` is treated as busy.
    assert!(is_enumerated_lock_busy(&debug.join("nonexistent-enumerated.lock")));

    fs::remove_dir_all(root).unwrap();
}

/// P1-1: Sweeping many incremental dirs under a low `RLIMIT_NOFILE` (like launchd's 256)
/// must not exhaust FDs or fail open on locked dirs; `read_dir` errors must fail closed.
#[cfg(unix)]
#[test]
fn sweep_incremental_low_rlimit_nofile_and_unreadable_dir_fail_closed() {
    use std::os::fd::AsRawFd;
    use std::os::unix::fs::PermissionsExt;

    if let Ok(target_path) = std::env::var("FLINT_SWEEP_LOW_NOFILE_TARGET") {
        // Child mode: lower RLIMIT_NOFILE to 64 (far below 300 crate dirs) and run sweep.
        let lim = libc::rlimit { rlim_cur: 64, rlim_max: 64 };
        // SAFETY: valid rlimit struct for RLIMIT_NOFILE.
        assert_eq!(unsafe { libc::setrlimit(libc::RLIMIT_NOFILE, &lim) }, 0);
        let report = sweep_target(Path::new(&target_path), &SweepOpts::default());
        assert_eq!(report.dirs_removed, 297, "expected 297 unlocked excess dirs evicted under RLIMIT_NOFILE=64");
        return;
    }

    let (root, target) = new_target("sweep-p1-1-nofile");
    let debug = target.join("debug");
    let now = SystemTime::now();

    // 300 incremental dirs (far exceeding RLIMIT_NOFILE=64), all past 1h hot grace.
    let mut dirs = Vec::with_capacity(300);
    for i in 0..300u64 {
        let t = now - Duration::from_secs(2 * 3600 + (300 - i) * 10);
        let d = write_incr_dir(
            &debug,
            &format!("many-{i:013}-main"),
            &[(&format!("s-hpcv{i:04}-1111111-final"), t, 512)],
            t,
        );
        dirs.push(d);
    }

    // Hold a shared lock on the oldest dir (index 0) from the parent process.
    let held = fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(dirs[0].join("s-hpcv0000-1111111.lock"))
        .unwrap();
    // SAFETY: `held` is a valid open descriptor.
    assert_eq!(unsafe { libc::flock(held.as_raw_fd(), libc::LOCK_SH | libc::LOCK_NB) }, 0);

    let status = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "sweep::tests::sweep_incremental_low_rlimit_nofile_and_unreadable_dir_fail_closed", "--nocapture"])
        .env("FLINT_SWEEP_LOW_NOFILE_TARGET", &target)
        .status()
        .unwrap();
    assert!(status.success(), "low-RLIMIT_NOFILE child sweep failed: {status}");
    assert!(dirs[0].exists(), "locked oldest dir must survive under low RLIMIT_NOFILE");
    assert!(dirs[298].exists() && dirs[299].exists(), "2 newest dirs must survive");
    assert!(!dirs[1].exists(), "excess unlocked dirs must be evicted");
    drop(held);

    // Part B: `read_dir` error (0o000) must fail CLOSED (keep the unreadable dir).
    let hours = |h: u64| now - Duration::from_secs(h * 3600);
    let u_old = write_incr_dir(&debug, "unreadable-0000000000001-main", &[("s-hpcv1-1111111-final", hours(5), 512)], hours(5));
    let _u_mid = write_incr_dir(&debug, "unreadable-0000000000002-main", &[("s-hpcv2-2222222-final", hours(4), 512)], hours(4));
    let _u_new = write_incr_dir(&debug, "unreadable-0000000000003-main", &[("s-hpcv3-3333333-final", hours(3), 512)], hours(3));
    fs::set_permissions(&u_old, fs::Permissions::from_mode(0o000)).unwrap();
    let r = sweep_target_at(&target, &SweepOpts::default(), now);
    fs::set_permissions(&u_old, fs::Permissions::from_mode(0o755)).unwrap();
    assert!(u_old.exists(), "dir whose read_dir fails must fail closed and survive");
    assert_eq!(r.dirs_removed, 1, "only dirs[0] (now unlocked) should be evicted, not u_old");

    fs::remove_dir_all(root).unwrap();
}

/// P1-A: Restoring a busy trashed dir must NEVER overwrite a recreated `orig_path`
/// (even an empty dir) and must NOT delete the busy trashed dir when cleaning up `run_trash`.
#[cfg(unix)]
#[test]
fn sweep_p1_a_restore_never_overwrites_recreated_orig_and_keeps_busy_trash() {
    use std::os::fd::AsRawFd;

    let (root, target) = new_target("sweep-p1-a-restore");
    let debug = target.join("debug");
    let now = SystemTime::now();
    let hours = |h: u64| now - Duration::from_secs(h * 3600);

    // Move a busy incremental dir and a confirmed-idle dir into the same `run_trash`,
    // lock the busy dir, and recreate an empty dir at `orig_path`.
    let orig = write_incr_dir(&debug, "recreated-0000000000001-main", &[("s-hpcv1-1111111-final", hours(5), 4096)], hours(5));
    let run_trash = debug.join(".flint-trash/2000-12345");
    let busy_trashed = run_trash.join("incr-0");
    let idle_trashed = run_trash.join("incr-1");
    fs::create_dir_all(&idle_trashed).unwrap();
    fs::write(idle_trashed.join("dead.o"), b"dead").unwrap();
    fs::rename(&orig, &busy_trashed).unwrap();
    // Recreate empty `orig` (simulating rustc calling create_dir_all after our rename).
    fs::create_dir_all(&orig).unwrap();

    let lock = fs::OpenOptions::new().read(true).write(true).open(busy_trashed.join("s-hpcv1-1111111.lock")).unwrap();
    // SAFETY: `lock` is a valid open descriptor.
    assert_eq!(unsafe { libc::flock(lock.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) }, 0);

    let known: HashSet<OsString> = [OsString::from("s-hpcv1-1111111.lock")].into_iter().collect();
    let confirmed_idle = verify_or_restore_trashed_incr(&busy_trashed, &orig, &known, &HashSet::new());
    assert!(!confirmed_idle);

    let trash_lock = try_lock_create_exclusive(&run_trash.join(TRASH_LOCK_FILE));
    let mut r = SweepReport { dirs_removed: 1, ..SweepReport::default() };
    finalize_trash(
        &debug,
        ExecResult {
            run_trash: Some(run_trash.clone()),
            run_trash_lock: trash_lock,
            deletable_trash: vec![idle_trashed.clone()],
        },
        now,
        &mut r,
    );

    // Recreated `orig` must remain empty (NOT overwritten by `busy_trashed`),
    // `busy_trashed` must survive inside `.flint-trash` while locked,
    // and `idle_trashed` must be deleted!
    assert!(orig.is_dir(), "recreated orig_path must remain");
    assert!(fs::read_dir(&orig).unwrap().next().is_none(), "recreated empty orig_path must NOT be replaced by restore");
    assert!(busy_trashed.join("s-hpcv1-1111111-final").exists(), "busy trashed dir must NOT be deleted when restore cannot overwrite orig");
    assert!(!idle_trashed.exists(), "confirmed-idle sibling in run_trash must be deleted individually");
    assert_eq!(r.dirs_removed, 1);

    // A subsequent sweep must STILL not reap `busy_trashed` while rustc holds its lock.
    let _ = sweep_target_at(&target, &SweepOpts::default(), now);
    assert!(busy_trashed.join("s-hpcv1-1111111-final").exists(), "orphaned trash reaper must also spare busy incremental dir");

    // Once rustc drops its lock, the next sweep reaps `busy_trashed` and removes empty `.flint-trash`.
    drop(lock);
    let _ = sweep_target_at(&target, &SweepOpts::default(), now);
    assert!(!busy_trashed.exists(), "once unlocked, previously unrestored trash entry must be reaped");
    assert!(!debug.join(".flint-trash").exists(), "empty .flint-trash must be removed");

    fs::remove_dir_all(root).unwrap();
}

/// P1-B: Inner session eviction snapshots `known_locks`/`known_working` and unlinks
/// `evict.lock_file` inside `execute()` while Cargo's profile locks are still held.
#[cfg(unix)]
#[test]
fn sweep_p1_b_inner_session_snapshots_and_unlinks_lock_inside_execute() {
    let (root, target) = new_target("sweep-p1-b-session");
    let debug = target.join("debug");
    let now = SystemTime::now();
    let old_5d = now - Duration::from_secs(5 * 86400);
    let age_2h = now - Duration::from_secs(2 * 3600);

    // 1. New `.lock` appearing in kept crate dir between plan and execute must abort inner session eviction.
    let c1 = write_incr_dir(
        &debug,
        "sess_race-0000000000001-main",
        &[("s-hpcv1-1111111-final", old_5d, 4096), ("s-hpcv2-2222222-final", age_2h, 4096)],
        age_2h,
    );
    // 2. Idle kept crate dir: `execute()` itself must unlink `s-hpcv1-1111111.lock` before returning.
    let c2 = write_incr_dir(
        &debug,
        "sess_idle-0000000000001-main",
        &[("s-hpcv1-1111111-final", old_5d, 4096), ("s-hpcv2-2222222-final", age_2h, 4096)],
        age_2h,
    );

    let mut plan = Plan::default();
    plan_incremental(&debug, &SweepOpts::default(), now, &mut plan);

    // Concurrent rustc starts a new session in c1 after planning.
    fs::write(c1.join("s-new999-aaaaaaa.lock"), b"").unwrap();

    let mut report = SweepReport::default();
    let exec = execute(&debug, plan, &mut report);

    // Before finalize_trash runs (while profile locks would still be held):
    assert!(c1.join("s-hpcv1-1111111-final").exists(), "c1 old session must survive when new .lock appeared");
    assert!(c1.join("s-hpcv1-1111111.lock").exists(), "c1 old lock must survive when new .lock appeared");
    assert!(!c2.join("s-hpcv1-1111111-final").exists(), "c2 old session must be moved inside execute()");
    assert!(!c2.join("s-hpcv1-1111111.lock").exists(), "c2 old lock must already be unlinked inside execute()");
    assert_eq!(report.dirs_removed, 1);
    assert_eq!(report.files_removed, 1);

    finalize_trash(&debug, exec, now, &mut report);
    fs::remove_dir_all(root).unwrap();
}

/// P3-D: Non-cargo CACHEDIR.TAG beside Cargo.toml is rejected; non-Cargo `deps`/`incremental`
/// dirs are not treated as profiles; huge `--keep-hours` / `keep_age` do not panic; symlinks fail closed.
#[test]
fn sweep_p3_d_strict_cargo_markers_huge_hours_and_symlink_fail_closed() {
    let root = store::test_dir("sweep-p3-d");

    // 1. SwiftPM `.build` sitting beside a workspace `Cargo.toml` must be rejected by `is_cargo_target_dir`.
    fs::write(root.join("Cargo.toml"), b"[package]\nname = \"ws\"\n").unwrap();
    let swift_build = root.join(".build");
    fs::create_dir_all(&swift_build).unwrap();
    fs::write(swift_build.join("CACHEDIR.TAG"), SWIFTPM_CACHEDIR_TAG).unwrap();
    assert!(!is_cargo_target_dir(&swift_build), "non-cargo CACHEDIR.TAG must be rejected even beside Cargo.toml");
    let r_swift = sweep_target(&swift_build, &SweepOpts::default());
    assert!(r_swift.skipped_not_target);

    // 2. Non-Cargo dirs with `deps/` or `incremental/` lacking Cargo locks or Cargo-shaped entries.
    let target = root.join("target");
    fs::create_dir_all(&target).unwrap();
    fs::write(target.join("CACHEDIR.TAG"), CARGO_CACHEDIR_TAG).unwrap();
    let fake_profile = target.join("custom-tool");
    fs::create_dir_all(fake_profile.join("deps")).unwrap();
    fs::write(fake_profile.join("deps/notes.txt"), b"not cargo").unwrap();
    fs::create_dir_all(fake_profile.join("incremental/random_dir")).unwrap();
    assert!(!has_profile_subdirs(&fake_profile), "non-Cargo deps/incremental without Cargo entries must not match");

    // 3. Huge `--keep-hours` exits with code 2 cleanly (no panic); huge `keep_age` saturates without overflow.
    let huge_args: Vec<String> = ["--keep-hours", "1e308", "--dry-run"].into_iter().map(str::to_owned).collect();
    assert_eq!(run_cmd(&huge_args, &root, None), 2);
    let debug = target.join("debug");
    let now = SystemTime::now();
    let hours = |h: u64| now - Duration::from_secs(h * 3600);
    let _d = write_incr_dir(&debug, "app-0000000000001-main", &[("s-hpcv1-1111111-final", hours(2), 512)], hours(2));
    let _ = sweep_target_at(&target, &SweepOpts { keep_age: Duration::MAX, ..SweepOpts::default() }, now);

    // 4. Symlink replacement between planning and execute must fail closed.
    #[cfg(unix)]
    {
        let victim = root.join("victim_dir");
        fs::create_dir_all(&victim).unwrap();
        fs::write(victim.join("important.txt"), b"keep").unwrap();
        let sym = debug.join("incremental/sym_crate-0000000000001-main");
        std::os::unix::fs::symlink(&victim, &sym).unwrap();
        assert!(
            lock_incr_dir_if_still_idle(&sym, &HashSet::new(), &HashSet::new()).is_none(),
            "symlink must fail closed in lock_incr_dir_if_still_idle"
        );
        assert!(victim.join("important.txt").exists());
    }

    fs::remove_dir_all(root).unwrap();
}
