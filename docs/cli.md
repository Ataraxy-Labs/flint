# CLI reference

`flint` takes Cargo's command line and runs the real Cargo. Workspaces, `-p`, features, profiles, build scripts, proc-macros and lockfiles behave exactly as they do with Cargo. `flint --help` prints the summary below. Most subcommands also accept `--help`.

- [Cargo commands](#cargo-commands) · [flint flags](#flint-flags) · [Power and CPU use](#power-and-cpu-use) · [Toolchain selection](#toolchain-selection)
- Built-in tools: [`timings`](#flint-timings)
- Store and setup: [`store`](#flint-store) · [`du`](#flint-du) · [`install`](#flint-install) · [`setup`](#flint-setup) · [`doctor`](#flint-doctor) · [`self-update`](#flint-self-update)
- [Environment variables](#environment-variables)

## Cargo commands

| Cargo command | What `flint` adds |
|---|---|
| `build`, `run`, `rustc`, `install` | flint backend, shared store, parallel frontend (`-Zthreads`) |
| `test`, `bench`, `nextest run\|bench\|list\|archive` | flint backend (`panic=unwind`, so harnesses catch panics), store, parallel frontend |
| `check`, `clippy` | Store and parallel frontend (no machine code is generated) |
| `doc`, `rustdoc`, `fix`, `package`, `publish` | Store and parallel frontend (rustdoc's own work is not cached) |
| everything else: `clean`, `fmt`, `metadata`, `tree`, `add`, `update`, `new`, `vendor`, aliases, `cargo-*` plugins | Passed to `cargo` unchanged |

Every flag goes to Cargo as given. `flint +toolchain build` works the same way as Cargo's `+toolchain`.

A release profile's executables are built in **whole-program mode** (flint's own LTO) by default. See [Architecture → Whole-program LTO](architecture.md#whole-program-lto).

## flint flags

These flags are taken out of the command line before Cargo sees it.

| Flag | Effect |
|---|---|
| `--llvm` | Compile with LLVM instead of the flint backend (the store and parallel frontend stay on) |
| `--no-store` | Do not read or write the shared store |
| `--unwind` | Compile units without `panic=abort` with flint as well. This is already the default unless the profile sets `panic = "abort"`. |
| `--host-macros` | Also compile proc-macros and host libraries with flint (Apple Arm64 and Linux glibc hosts). Same as `FLINT_HOST_MACROS=1`. A proc-macro that rustc cannot load goes back to LLVM |
| `--power auto\|eco\|max` | How much of the machine a build uses. Same as `FLINT_POWER`, and the flag wins |

### When LLVM is used instead

`flint` prints a one-line reason whenever it uses LLVM. The cases are:

- `--llvm` was passed, the target is not supported, or the plugin is missing or was built for another rustc. An installation problem is reported as `flint: warning:` and points to `flint doctor`.
- Per crate: build scripts and proc-macros (these run inside the compiler), and any crate the backend cannot compile yet. The first attempt fails, `flint` records it in the store and retries that crate with LLVM. Later builds go straight to LLVM. Each such crate gets one `flint: warning:` line per build.

## Power and CPU use

`--power <mode>` or `FLINT_POWER=<mode>`:

| Mode | Cargo `-j` | `-Zthreads` | macOS QoS |
|---|---|---|---|
| `auto` (default), on AC power | cores − min(4, cores / 4) (all cores if ≤ 4) | 2 (1 for units LLVM compiles) | default |
| `auto` on battery, or `eco` | half the performance cores, at least 1 | 1 | utility |
| `max`, or `auto` in CI (`CI=true`, `GITHUB_ACTIONS`, …) | every core | 4 | default |

Without `--power` or `FLINT_POWER`, a CI job (`CI` set) and a Linux machine with no graphical session (neither `DISPLAY` nor `WAYLAND_DISPLAY`) get `max`: nobody is there to keep cores free for.

The jobs count comes from the first of these that is set: `-j` / `--jobs`, `FLINT_JOBS`, `CARGO_BUILD_JOBS`, then `build.jobs`. `FLINT_THREADS=<n>` sets `-Zthreads` for every unit, and `1` turns the parallel frontend off. All `flint` builds on one machine share a single CPU budget: each rustc holds a slot in `$FLINT_HOME/scheduler/slots`. `FLINT_SCHEDULER=0` turns the shared budget off. `FLINT_VERBOSE=1` prints what was chosen.

## Toolchain selection

Each backend plugin links against a specific `rustc` build. Prebuilt releases ship plugins for both **stable `1.100.1`** and **`nightly-2026-11-13`** under `~/.flint/backend/`. `flint setup` records each plugin's toolchain in a `.rustc-version` marker beside it. Commands that compile use the first of:

1. `FLINT_CARGO` / `FLINT_RUSTC`
2. `flint +toolchain ...`
3. `RUSTUP_TOOLCHAIN`, when it names a nightly or matches an installed plugin
4. The project's `rust-toolchain.toml` / `rust-toolchain`, when an installed plugin matches it
5. `rustup`'s default toolchain, when an installed plugin matches it
6. A plugin's recorded toolchain, if it is installed (so `rustup update` does not break the plugin)
7. `nightly`, or an installed toolchain a plugin links against
8. Whatever rustup picks in the current directory

When `rustup`'s default toolchain is `stable` (`1.100.1`) and there is no `rust-toolchain.toml`, `flint` selects `1.100.1` and the stable plugin. Projects that rely on nightly `#![feature(...)]` without a `rust-toolchain.toml` can run `flint +nightly-2026-11-13 ...` or add a `rust-toolchain.toml`.

When the selected toolchain is stable (`1.100.1`), `flint` sets `RUSTC_BOOTSTRAP=1` only on the wrapped `rustc`/`rustdoc` invocations that pass `-Zcodegen-backend=...` (and, when Cargo must resolve `--config`/includes or a complex unit graph, on Cargo's internal read-only `-Zunstable-options` config/`--unit-graph` queries) — never on the main Cargo build, `build.rs`, user proc-macros, LLVM-fallback crates, or `rustc --print`/`-vV` probes. Stable builds are intended for stable Rust code: because `RUSTC_BOOTSTRAP=1` allows `#![feature(...)]` on flint-compiled units while build scripts and LLVM-fallback crates still reject `#![feature(...)]` (`E0554`), use `flint +nightly-2026-11-13` (or `rust-toolchain.toml`) for nightly crates. When the selected toolchain is `nightly-2026-11-13`, `flint` selects the nightly plugin without setting `RUSTC_BOOTSTRAP`. If you explicitly set `RUSTC_BOOTSTRAP=-1`, `flint` disables `-Zcodegen-backend` and `-Zthreads` and falls back cleanly to LLVM.

Install cross-compilation targets into the toolchain you build with, e.g. `rustup target add --toolchain 1.100.1 <triple>` or `rustup target add --toolchain nightly-2026-11-13 <triple>`.

---

## `flint timings`

Runs `flint build` and times every rustc invocation: store hit or compile, the backend's phases (frontend, backend, opt, codegen, link), C/C++ objects from the native cache, CPU use, and an estimated critical path. A timed build shares the store with ordinary builds.

```sh
flint timings --release
flint timings --html timings.html -- -p app --features tls
```

| Option | Meaning |
|---|---|
| `--release` | Build the release profile |
| `--html PATH` | Also write a self-contained timeline (Gantt) report |
| `--json` | Machine-readable output instead of the summary |
| `--top N` | Rows of the slowest crates (default `15`, `0` for all) |
| `--save-log FILE` | Keep the raw event log |
| `--from-log FILE` | Report on a saved log instead of building |
| `-- <args>` | Passed to `cargo build` |

## `flint store`

The store (`~/.flint/store` by default) holds one file per distinct content (`blobs/<sha256>`) and one manifest per compiled unit. The active store root is resolved in order from:

1. `FLINT_STORE` (when non-empty)
2. Longest directory prefix match in `[store.projects]` in `$FLINT_HOME/config.toml` (keys are matched lexically as written after `~/` expansion; `flint store config set --project` canonicalizes keys when writing them)
3. `[store] path` in `$FLINT_HOME/config.toml`
4. Default `$FLINT_HOME/store`

Leading `~/` expands against the user's home directory, and relative paths in `$FLINT_HOME/config.toml` resolve against `$FLINT_HOME`. Repository-local `.flint/config.toml` files are intentionally ignored (see [Security](security.md#store-configuration)).

| Command | Effect |
|---|---|
| `flint store status` | Size, units, source, cross-filesystem check, and space saved (the default subcommand) |
| `flint store gc [--older-than DAYS] [--max-size N[K\|M\|G]] [--all]` | Drop units unused for 30 days (or `DAYS`), or the least recently used ones above `--max-size`, then unreferenced files. Also prunes the C/C++ object cache and empties the quarantine by age |
| `flint store verify [--dry-run]` | Rehash every file and quarantine what is damaged or tampered with. See [Security](security.md#store-integrity) |
| `flint store path` | Print the active store's location |
| `flint store config` | Print the active store root, its source, and `$FLINT_HOME/config.toml` |
| `flint store config set <PATH>` | Set `[store] path` globally in `$FLINT_HOME/config.toml` |
| `flint store config set --project [DIR] <PATH>` | Set a per-project store override in `[store.projects]` (`DIR` defaults to `.`) |
| `flint store config unset [--project [DIR]]` | Remove the global or per-project store override |

On Unix, when a reflink clone fails with `EXDEV` because the store and `target/` are on different filesystems, flint falls back to copying and emits a once-per-build note pointing to `flint store config set --project <path>`. `flint doctor` and `flint store status` also check for a cross-filesystem mismatch.

## Replay

When this machine has already built a commit with `flint build`, building the same commit again in another checkout
(a new worktree, a copy, or after `rm -rf target`) puts the finished artifacts back instead of compiling them. The
record lives in the store under `replay/`, keyed by the commit, the arguments, the toolchain, flint itself, the cargo
configuration outside the tree and the environment variables that shape a build. What the key cannot see is recorded
too and checked again before every replay: the files rustc read that git does not hold, the paths and variables build
scripts watch, and `env!` reads. A record whose build read a file outside the tree is bound to its checkout: another
checkout at another path may read another file through the same relative name.

A build is replayed only when

- the command is `build`, without `--target-dir`, `--message-format`, `--timings`, `--unit-graph`, `--build-plan`,
  `--artifact-dir`, `--out-dir`, `-v` or `-Z`, with at most one `--target`, and no cargo configuration sets a target
  directory
- the git work tree is clean, with no change and no untracked file (ignored files are fine)
- the workspace has a `Cargo.lock` (an ignored one is part of the key by content)
- this machine has a record for that key (records are not shared between machines)
- the target directory has not built this commit already: once it has, every build goes to cargo, which sees edits, variables and ignored files itself

Whether the work tree is clean is read from git's index. The files git cannot trust by their stat data (all of them,
right after a checkout) are hashed on every core, and the tree they make is compared with the commit's. When the index
cannot decide (submodules, a sparse or split index, an untracked or ignored file, end-of-line conversion), `git status`
decides, and files git is told not to look at (`--assume-unchanged`, `--skip-worktree`) mean no replay. Edits never
replay: a target directory that has already built the current commit skips the check without reading anything.
The files and variables a build read come from cargo's own dep-info and build script output, so build scripts must
name the untracked files and variables they read (`rerun-if-changed`, `rerun-if-env-changed`), as cargo needs to
rebuild correctly too. `flint store verify` checks replay blobs and records, and `flint store gc` removes records not
used within `--older-than` (all of them with `--all`) and the blobs no record names.

## `flint du`

```sh
flint du [DIR]
```

Shows the real disk use of a target directory. Plain `du` counts every clone as a full copy. `flint du` asks APFS how many bytes each file owns exclusively.

## `flint install`

`flint install --path DIR` runs `flint build --release` and copies the binaries into `<root>/bin`. It reuses the project's lockfile, target directory and store, so installing a project that is already built compiles nothing. `.crates.toml` and `.crates2.json` are written exactly as Cargo writes them, so `cargo install --list` and `cargo uninstall` keep working. Any other form (`flint install <crate>`, `--git`, ...) is Cargo's own `install`, run with the flint backend and the store. `FLINT_CARGO_INSTALL=1` forces that path.

## `flint setup`

```sh
target/release/flint setup [--backend PATH]...
```

Installs one or more plugins and the `flint` binary under `~/.flint` (or `FLINT_HOME`) and records the rustc toolchain each plugin was built for. Additional plugins for other toolchains are stored under `~/.flint/backend/<toolchain>/`. It refuses to install a plugin that other users could replace, unless `FLINT_ALLOW_UNTRUSTED_BACKEND=1` is set.

## `flint doctor`

Checks the installation and prints one `pass`, `warn` or `FAIL` line per check, with the fix below it. It checks: `flint` on `PATH`, the toolchain a build here would use (and the project's `rust-toolchain.toml`), the plugin and whether it matches that rustc, the C/C++ object cache (`ccache` or the built-in one), the linker on Linux, and the store. Exits 1 when a check fails. Warnings do not count.

## `flint self-update`

```sh
flint self-update                    # the latest stable release
flint self-update --version v0.1.0   # that release (`0.1.0` works too)
flint self-update --nightly          # the rolling `nightly` pre-release, built from `main` every day
flint self-update --check            # installed vs available version; changes nothing
flint self-update --force            # reinstall even if that version is installed
flint --flint-version                # flint's version, commit, release channel and pinned toolchain
```

Downloads `flint-<tag>-<target>.tar.gz` and `SHA256SUMS.txt` from the GitHub release with `curl`, refuses the archive unless its SHA-256 matches, unpacks it with `tar` inside `FLINT_HOME` (default `~/.flint`), runs the new `flint setup` in the staging directory, then installs the binary, bundled plugins and their generated toolchain markers by atomic renames. A setup failure leaves the installed files in place. If a rename fails, flint restores the earlier files and reports where any backups that could not be restored were kept. A build running at that moment sees the old file or the new one, never half of one. Upgrading from `v0.1.2` installs the new `flint` binary and the primary `1.100.1` stable plugin in the first pass (`v0.1.2` only installs the top-level plugin before deleting its staging directory); run `flint self-update --force` (or `install.sh`) once afterward if you also want the bundled `nightly-2026-11-13` plugin. From `v0.1.3` onward, `flint self-update` installs all bundled plugins in a single pass. Prebuilt releases exist for `aarch64-apple-darwin`, `x86_64-unknown-linux-gnu` and `aarch64-unknown-linux-gnu` (glibc). `FLINT_REPO` (default `Ataraxy-Labs/flint`) points at another repository.

The stable channel compares release tags, the nightly channel compares the commit in the release's `manifest.json`. A build from source reports the `dev` channel, so `flint self-update` always replaces it.

## Environment variables

| Variable | Effect |
|---|---|
| `FLINT_HOME` | flint's directory (default `~/.flint`) |
| `FLINT_STORE` | Store location (overrides `$FLINT_HOME/config.toml`; default `$FLINT_HOME/store`) |
| `FLINT_BACKEND` | Path of the plugin (`librustc_codegen_flint.{dylib,so,dll}`) |
| `FLINT_CARGO`, `FLINT_RUSTC` | Use this `cargo` / `rustc` |
| `FLINT_POWER` | `auto`, `eco` or `max` |
| `FLINT_JOBS` | Cargo's `-j` |
| `FLINT_THREADS` | rustc `-Zthreads` for every unit (`1` turns the parallel frontend off) |
| `FLINT_CODEGEN_THREADS` | Most threads one rustc's optimizer and code generator use |
| `FLINT_SCHEDULER=0` | Do not share the CPU budget with other builds on the machine |
| `FLINT_NO_JOBSERVER_THREADS=1` | One backend thread per rustc under a pipe jobserver |
| `FLINT_HOST_MACROS=1` | Same as `--host-macros` |
| `FLINT_BUILD_STD=1` | `build` and `run`: compile std with flint too (`-Zbuild-std`, needs `rust-src`; `std,panic_abort` on `wasm32-*`), stored once per toolchain and flags |
| `FLINT_LTO` | `0` off, `1` on anywhere, `auto` (default for release executables). See [Architecture](architecture.md#whole-program-lto) |
| `FLINT_NATIVE_CACHE` | `0`: do not cache C/C++ objects. `1`: use the built-in cache even when `ccache` is installed |
| `FLINT_REPLAY=0` | Do not replay whole builds (see [Replay](#replay)) |
| `FLINT_REPLAY_TRACE=1` | Print where a replay's time goes, and why a build was not recorded |
| `FLINT_STORE_VERIFY=1` | Quarantine and report store entries that fail verification during builds |
| `FLINT_ALLOW_UNTRUSTED_BACKEND=1` | Load a plugin that other users could have replaced (with a warning) |
| `FLINT_RELOCATE_WORKSPACE=0` | Keep workspace crates tied to their checkout (no sharing across worktrees) |
| `FLINT_NO_PROBE_CACHE=1` | Send Cargo's `rustc -vV` / `--print=cfg` probes to rustc every time instead of `$FLINT_HOME/cache` |
| `FLINT_VERBOSE=1` | One line per rustc invocation: store hit or miss, and why a unit was not stored |
| `FLINT_KEY_TRACE=<dir>` | Write what went into each store key |

Backend tuning and debug knobs are listed in [Architecture → Environment variables](architecture.md#environment-variables).
