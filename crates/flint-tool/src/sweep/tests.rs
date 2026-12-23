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
