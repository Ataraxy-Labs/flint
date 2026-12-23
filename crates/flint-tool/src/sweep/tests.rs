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

fn new_target(name: &str) -> (PathBuf, PathBuf) {
    let root = store::test_dir(name);
    let target = root.join("target");
    fs::create_dir_all(&target).unwrap();
    fs::write(target.join("CACHEDIR.TAG"), b"Signature: 8a477f597d28d172789f06886806bc55\n").unwrap();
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
        let lock_name = sname
            .strip_suffix("-final")
            .or_else(|| sname.strip_suffix("-working"))
            .map(|base| format!("{base}.lock"))
            .unwrap_or_else(|| format!("{sname}.lock"));
        let lock_path = dir.join(lock_name);
        fs::write(&lock_path, b"").unwrap();
        set_mtime(&lock_path, stime);
        set_mtime(&sdir, stime);
    }
    set_mtime(&dir, dir_mtime);
    dir
}

#[test]
fn sweep_caps_fresh_incremental_dirs_regardless_of_age() {
    let (root, target) = new_target("sweep-incr-cap-fresh");
    let debug = target.join("debug");
    let now = SystemTime::now();
    let mins = |m: u64| now - Duration::from_secs(m * 60);

    // All 5 dirs were touched within the last 5 minutes (well inside default 24h keep_age).
    let d1 = write_incr_dir(&debug, "nativeview_ui-0000000000001-main", &[("s-hpcv1-1111111-final", mins(5), 8192)], mins(5));
    let d2 = write_incr_dir(&debug, "nativeview_ui-0000000000002-main", &[("s-hpcv2-2222222-final", mins(4), 8192)], mins(4));
    let d3 = write_incr_dir(&debug, "nativeview_ui-0000000000003-main", &[("s-hpcv3-3333333-final", mins(3), 8192)], mins(3));
    let d4 = write_incr_dir(&debug, "nativeview_ui-0000000000004-main", &[("s-hpcv4-4444444-final", mins(2), 8192)], mins(2));
    let d5 = write_incr_dir(&debug, "nativeview_ui-0000000000005-main", &[("s-hpcv5-5555555-final", mins(1), 8192)], mins(1));

    let dry = sweep_target_at(&target, &SweepOpts { dry_run: true, ..SweepOpts::default() }, now);
    assert_eq!(dry.dirs_removed, 3, "dry-run must report 3 excess fresh incremental dirs");
    assert!(dry.bytes_freed >= 3 * 4096, "dry-run must report bytes of evicted sessions");
    assert!(d1.exists() && d2.exists() && d3.exists() && d4.exists() && d5.exists());

    let real = sweep_target_at(&target, &SweepOpts::default(), now);
    assert_eq!(real.dirs_removed, 3);
    assert_eq!(real.bytes_freed, dry.bytes_freed);
    assert!(!d1.exists() && !d2.exists() && !d3.exists(), "3 oldest fresh dirs must be evicted");
    assert!(d4.exists() && d5.exists(), "2 newest fresh dirs must survive");

    fs::remove_dir_all(root).unwrap();
}

#[test]
fn sweep_incremental_edge_cases_fewer_exact_and_mtime_ties() {
    let (root, target) = new_target("sweep-incr-edge-cases");
    let debug = target.join("debug");
    let now = SystemTime::now();
    let old_5d = now - Duration::from_secs(5 * 86400);
    let tied_t = now - Duration::from_secs(600);

    // Fewer than N (1 dir), even though older than keep_age and 72h: must survive.
    let few = write_incr_dir(&debug, "few_crate-0000000000001-main", &[("s-hpcv1-1111111-final", old_5d, 4096)], old_5d);

    // Exactly N (2 dirs), both old: both must survive.
    let exact1 = write_incr_dir(&debug, "exact_crate-0000000000001-main", &[("s-hpcv1-1111111-final", old_5d, 4096)], old_5d);
    let exact2 = write_incr_dir(&debug, "exact_crate-0000000000002-main", &[("s-hpcv2-2222222-final", old_5d, 4096)], old_5d);

    // Ties in mtime: deterministic tie-breaker keeps 2 and evicts 1.
    let tie_a = write_incr_dir(&debug, "tied_crate-0000000000aaa-main", &[("s-hpcv1-1111111-final", tied_t, 4096)], tied_t);
    let tie_b = write_incr_dir(&debug, "tied_crate-0000000000bbb-main", &[("s-hpcv2-2222222-final", tied_t, 4096)], tied_t);
    let tie_c = write_incr_dir(&debug, "tied_crate-0000000000ccc-main", &[("s-hpcv3-3333333-final", tied_t, 4096)], tied_t);

    let report = sweep_target_at(&target, &SweepOpts::default(), now);
    assert_eq!(report.dirs_removed, 1);
    assert!(few.exists(), "single incremental dir (< N) must survive regardless of age");
    assert!(exact1.exists() && exact2.exists(), "exactly N incremental dirs must survive regardless of age");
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
    let mins = |m: u64| now - Duration::from_secs(m * 60);
    let old_5d = now - Duration::from_secs(5 * 86400);

    // 1. Locked oldest dir (shared lock, simulating rustc reading a -final session).
    let ol_old = write_incr_dir(&debug, "oldest_locked-0000000000001-main", &[("s-hpcv1-1111111-final", mins(30), 4096)], mins(30));
    let ol_mid = write_incr_dir(&debug, "oldest_locked-0000000000002-main", &[("s-hpcv2-2222222-final", mins(20), 4096)], mins(20));
    let ol_new = write_incr_dir(&debug, "oldest_locked-0000000000003-main", &[("s-hpcv3-3333333-final", mins(10), 4096)], mins(10));

    // 2. Locked newest dir (exclusive lock, simulating rustc writing a -working session).
    let nl_old = write_incr_dir(&debug, "newest_locked-0000000000001-main", &[("s-hpcv1-1111111-final", mins(30), 4096)], mins(30));
    let nl_mid = write_incr_dir(&debug, "newest_locked-0000000000002-main", &[("s-hpcv2-2222222-final", mins(20), 4096)], mins(20));
    let nl_new = write_incr_dir(&debug, "newest_locked-0000000000003-main", &[("s-hpcv3-3333333-working", mins(10), 4096)], mins(10));

    // 3. Kept dir with a locked old inner session: must not delete the locked session or its lock file.
    let li_dir = write_incr_dir(
        &debug,
        "locked_inner-0000000000001-main",
        &[("s-hpcv1-1111111-final", old_5d, 4096), ("s-hpcv2-2222222-final", mins(5), 4096)],
        mins(5),
    );

    // 4. Crate dir with a locked `.lock` file before its `-working` session dir exists yet
    // (mirrors rustc locking the session lock file prior to creating the session dir).
    let pre_old = write_incr_dir(&debug, "pre_session_lock-0000000000001-main", &[], mins(30));
    fs::write(pre_old.join("s-hpcv9-9999999.lock"), b"").unwrap();
    set_mtime(&pre_old, mins(30));
    let pre_mid = write_incr_dir(&debug, "pre_session_lock-0000000000002-main", &[("s-hpcv2-2222222-final", mins(20), 4096)], mins(20));
    let pre_new = write_incr_dir(&debug, "pre_session_lock-0000000000003-main", &[("s-hpcv3-3333333-final", mins(10), 4096)], mins(10));

    // 5. Kept dir with an unlocked old inner session: both session dir and its `.lock` file are removed.
    let ui_dir = write_incr_dir(
        &debug,
        "unlocked_inner-0000000000001-main",
        &[("s-hpcv1-1111111-final", old_5d, 4096), ("s-hpcv2-2222222-final", mins(5), 4096)],
        mins(5),
    );

    let lock_ol = fs::OpenOptions::new().read(true).write(true).open(ol_old.join("s-hpcv1-1111111.lock")).unwrap();
    let lock_nl = fs::OpenOptions::new().read(true).write(true).open(nl_new.join("s-hpcv3-3333333.lock")).unwrap();
    let lock_li = fs::OpenOptions::new().read(true).write(true).open(li_dir.join("s-hpcv1-1111111.lock")).unwrap();
    let lock_pre = fs::OpenOptions::new().read(true).write(true).open(pre_old.join("s-hpcv9-9999999.lock")).unwrap();
    // SAFETY: each file is a valid open descriptor held for the duration of the check.
    unsafe {
        assert_eq!(libc::flock(lock_ol.as_raw_fd(), libc::LOCK_SH | libc::LOCK_NB), 0);
        assert_eq!(libc::flock(lock_nl.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB), 0);
        assert_eq!(libc::flock(lock_li.as_raw_fd(), libc::LOCK_SH | libc::LOCK_NB), 0);
        assert_eq!(libc::flock(lock_pre.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB), 0);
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
    assert!(!nl_old.exists(), "oldest unlocked dir of newest_locked must be evicted");
    assert!(nl_mid.exists() && nl_new.exists(), "newest (locked) and 2nd newest must survive");
    assert!(li_dir.join("s-hpcv1-1111111-final").exists(), "locked old inner session must survive");
    assert!(li_dir.join("s-hpcv1-1111111.lock").exists(), "locked old inner lock file must survive");
    assert!(!ui_dir.join("s-hpcv1-1111111-final").exists(), "unlocked old inner session must be removed");
    assert!(!ui_dir.join("s-hpcv1-1111111.lock").exists(), "unlocked old inner rustc .lock file must be removed");
    assert!(ui_dir.join("s-hpcv2-2222222-final").exists());

    // Once released, the previously locked oldest dirs and inner session can be swept.
    drop(lock_ol);
    drop(lock_nl);
    drop(lock_li);
    drop(lock_pre);

    let after = sweep_target_at(&target, &SweepOpts::default(), now);
    assert_eq!(after.dirs_removed, 3);
    assert_eq!(after.files_removed, 1);
    assert!(!ol_old.exists(), "released oldest dir must now be evicted");
    assert!(!pre_old.exists(), "released pre-session lock dir must now be evicted");
    assert!(!li_dir.join("s-hpcv1-1111111-final").exists(), "released old inner session must now be evicted");
    assert!(!li_dir.join("s-hpcv1-1111111.lock").exists());

    fs::remove_dir_all(root).unwrap();
}

#[test]
fn sweep_incremental_handles_empty_dirs_stray_files_and_names_with_dashes_or_suffixes() {
    let (root, target) = new_target("sweep-incr-names-strays");
    let debug = target.join("debug");
    let now = SystemTime::now();
    let mins = |m: u64| now - Duration::from_secs(m * 60);
    let old_5d = now - Duration::from_secs(5 * 86400);

    // Dir with no session (< N): must survive.
    let empty_only = write_incr_dir(&debug, "empty_only-0000000000001-main", &[], old_5d);

    // 3 dirs where the oldest has no session (falls back to dir mtime): oldest evicted.
    let empty_old = write_incr_dir(&debug, "empty_extra-0000000000001-main", &[], mins(30));
    let empty_mid = write_incr_dir(&debug, "empty_extra-0000000000002-main", &[("s-hpcv2-2222222-final", mins(20), 4096)], mins(20));
    let empty_new = write_incr_dir(&debug, "empty_extra-0000000000003-main", &[("s-hpcv3-3333333-final", mins(10), 4096)], mins(10));

    // Stray file & non-incremental dir directly under `incremental/`, plus stray file in kept crate dir.
    let stray_root_file = debug.join("incremental/.DS_Store");
    fs::write(&stray_root_file, b"stray").unwrap();
    let stray_root_dir = debug.join("incremental/not_a_crate_hash");
    fs::create_dir_all(&stray_root_dir).unwrap();
    fs::write(stray_root_dir.join("keep.txt"), b"keep").unwrap();
    let stray_inner_file = empty_new.join("README.txt");
    fs::write(&stray_inner_file, b"keep").unwrap();

    // Crate name with dashes.
    let dash_old = write_incr_dir(&debug, "my-dashed-crate-0000000000001-main", &[("s-hpcv1-1111111-final", mins(30), 4096)], mins(30));
    let dash_mid = write_incr_dir(&debug, "my-dashed-crate-0000000000002-main", &[("s-hpcv2-2222222-final", mins(20), 4096)], mins(20));
    let dash_new = write_incr_dir(&debug, "my-dashed-crate-0000000000003-main", &[("s-hpcv3-3333333-final", mins(10), 4096)], mins(10));

    // Crate name with underscores having BOTH `-main` and `-lto` suffixes:
    // `-main` and `-lto` must be grouped separately so LTO sessions never evict main sessions.
    let u_main_old = write_incr_dir(&debug, "my_under_crate-0000000000001-main", &[("s-hpcv1-1111111-final", mins(35), 4096)], mins(35));
    let u_main_mid = write_incr_dir(&debug, "my_under_crate-0000000000002-main", &[("s-hpcv2-2222222-final", mins(25), 4096)], mins(25));
    let u_main_new = write_incr_dir(&debug, "my_under_crate-0000000000003-main", &[("s-hpcv3-3333333-final", mins(15), 4096)], mins(15));
    let u_lto_old = write_incr_dir(&debug, "my_under_crate-0000000000001-lto", &[("s-hpcv4-4444444-final", mins(12), 4096)], mins(12));
    let u_lto_mid = write_incr_dir(&debug, "my_under_crate-0000000000002-lto", &[("s-hpcv5-5555555-final", mins(8), 4096)], mins(8));
    let u_lto_new = write_incr_dir(&debug, "my_under_crate-0000000000003-lto", &[("s-hpcv6-6666666-final", mins(4), 4096)], mins(4));

    // Legacy no-suffix incremental dirs (`<crate>-<hash>`).
    let leg_old = write_incr_dir(&debug, "legacy_crate-0000000000001", &[("s-hpcv1-1111111-final", mins(30), 4096)], mins(30));
    let leg_mid = write_incr_dir(&debug, "legacy_crate-0000000000002", &[("s-hpcv2-2222222-final", mins(20), 4096)], mins(20));
    let leg_new = write_incr_dir(&debug, "legacy_crate-0000000000003", &[("s-hpcv3-3333333-final", mins(10), 4096)], mins(10));

    let report = sweep_target_at(&target, &SweepOpts::default(), now);
    assert_eq!(report.dirs_removed, 5);
    assert!(empty_only.exists());
    assert!(!empty_old.exists() && empty_mid.exists() && empty_new.exists());
    assert!(stray_root_file.exists(), "stray file under incremental/ must survive");
    assert!(stray_root_dir.join("keep.txt").exists(), "stray non-crate dir under incremental/ must survive");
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
        fs::write(t.join("CACHEDIR.TAG"), b"Signature: 8a477f597d28d172789f06886806bc55\n").unwrap();
    }

    // Nested target roots inside target1:
    // 1. Direct nested target root without dash (`target/ra/debug/incremental`)
    let nested_ra = target1.join("ra");
    fs::create_dir_all(&nested_ra).unwrap();
    fs::write(nested_ra.join("CACHEDIR.TAG"), b"Signature: 8a477f597d28d172789f06886806bc55\n").unwrap();
    // 2. Subproject nested target root (`target/subproj/target/debug/incremental` + triple)
    let nested_sub = target1.join("subproj/target");
    fs::create_dir_all(&nested_sub).unwrap();
    fs::write(nested_sub.join("CACHEDIR.TAG"), b"Signature: 8a477f597d28d172789f06886806bc55\n").unwrap();
    // 3. Nested target root recognized via sibling `Cargo.toml` without `CACHEDIR.TAG`.
    let nested_toml = target1.join("toolproj/target");
    fs::create_dir_all(&nested_toml).unwrap();
    fs::write(target1.join("toolproj/Cargo.toml"), b"[package]\nname = \"toolproj\"\n").unwrap();

    // Non-target scratch directory with a `build` subdir: must NOT be touched.
    let scratch_file = target1.join("scratch/build/keep.bin");
    fs::create_dir_all(scratch_file.parent().unwrap()).unwrap();
    fs::write(&scratch_file, b"keep").unwrap();

    let now = SystemTime::now();
    let mins = |m: u64| now - Duration::from_secs(m * 60);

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
        evicted_expected.push(write_incr_dir(p, "app-0000000000001-main", &[("s-hpcv1-1111111-final", mins(30), 4096)], mins(30)));
        kept_expected.push(write_incr_dir(p, "app-0000000000002-main", &[("s-hpcv2-2222222-final", mins(20), 4096)], mins(20)));
        kept_expected.push(write_incr_dir(p, "app-0000000000003-main", &[("s-hpcv3-3333333-final", mins(10), 4096)], mins(10)));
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
    fs::write(target.join("CACHEDIR.TAG"), b"Signature: 8a477f597d28d172789f06886806bc55\n").unwrap();

    let now = SystemTime::now();
    let mins = |m: u64| now - Duration::from_secs(m * 60);
    let debug = target.join("debug");
    let d1 = write_incr_dir(&debug, "app-0000000000001-main", &[("s-hpcv1-1111111-final", mins(30), 4096)], mins(30));
    let d2 = write_incr_dir(&debug, "app-0000000000002-main", &[("s-hpcv2-2222222-final", mins(20), 4096)], mins(20));
    let d3 = write_incr_dir(&debug, "app-0000000000003-main", &[("s-hpcv3-3333333-final", mins(10), 4096)], mins(10));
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
