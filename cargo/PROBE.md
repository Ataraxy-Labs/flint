# flint on sem: probe results

Measured on the flint-dev VM (Linux x86_64, 32 cores, rustc 1.100.1). sem = `~/sem/crates` (workspace:
sem-core, sem-cli, sem-mcp, ...), `cargo build --release`. Probe scripts: `cargo/probe.py` (one `flint
check` per crate), `cargo/blockers.py` (failing crates ranked by how many crates depend on them).

## The build

- 245 crates are compiled for the `sem` binary's build (plus 69 build scripts and 17 proc-macro crates, which
  never need flint: they run inside cargo/rustc and their effects are in the expanded source).
- 213 of them are in the binary's dependency closure (tree-sitter grammars, tokio, rustls, ring, git2,
  regex, serde, clap, rayon, ...). Expanded source of the closure: 62 MB.

## Time and peak memory (VM)

| step | wall | peak RSS |
|---|---|---|
| cargo build --release, cold | 124.9 s | 1.58 GB |
| expansion: cargo check --release + `-Zunpretty=expanded` per crate (expand-wrapper), cold | 34.7 s | 580 MB |
| flint link (213 crates -> one 62 MB program), streaming one crate at a time | 11.3 s | 117 MB (was 790 MB holding all crates) |
| flint check of the bundle up to its first front-end error (byte 26 M of 62 M) | 6.4 s | 2.3 GB |

The coordinator's runs on flint-repos (16 cores): cargo debug cold 31.6 s / 1.3 GB, debug one-line edit in
sem-core 2.6 s, release cold 123 s, release edit 85 s.

## Crates flint gets through

Standalone (each crate's expanded source alone; failures that need another crate's items count as failures):

| | start of work | now |
|---|---|---|
| parse | 0 / 213 (`extern crate std;` on line 2 of every crate) | 157 / 213 |
| all concrete functions lowered | 0 | 37 (103 more lower partly) |

Bundled (each crate linked with its whole dependency closure by `flint link`, then checked):

| | first VM probe | now |
|---|---|---|
| parse-fail | 89 | 30 |
| globals-fail (types/signatures) | 17 | 40 |
| lowered fully | 26 | 63 |
| lowered partly | 81 | 80 |
| functions lowered | 12,864 | 51,648 |

The whole sem bundle (all 213 crates) parses through byte 26 M of 62 M before its first error.

## Top failure causes (bundled, crates affected), now

1. `header: unknown type T` (63): std types flint does not model (Thread, Arguments, Layout/LayoutErr,
   CharTryFromError, a crate's own `Error`/`Value` shadowed by a std name in flint's type table).
2. `no method X on T` (46+): std methods on slices/str/String/Option (chunks_exact, split_at_checked,
   into_boxed_str, to_ascii_lowercase, as_ref on slices, count on user iterators, ...).
3. `unknown function X` (40+): std functions (Box::from, ...), associated functions of std types.
4. parse: `Self outside impl` in a type position inside an impl (`Self::X` in array lengths), `expected '<'`,
   `expected '{'`, duplicate definitions of trait-object methods (`dyn_Subscriber::is defined twice`).
5. libc: a free fn named `clone` (the syscall) collides with Clone::clone method resolution.

Most-blocking crates (dependents in sem's build): libc 30, memchr 23, smallvec 18, serde_core 18,
once_cell 18, zerovec 17, log 17, serde 15, writeable 14, tinystr 14.

## Fixed during this work (each now general flint behaviour)

Expanded-source forms (format_args!, _print, panic_fmt, assert_failed, vec! expansion, derive(Debug)
builders, discriminant_value, ::core paths, Option::Some paths, attributes on expressions), extern crate,
extern fns as values, C int aliases, `e as _`, ilog10, const evaluation (integer methods, const fn methods,
owner-qualified const fns, size_of at the use, recursion fuel), HashMap<K,V,S>, Self in impl trait args,
core::arch x86 SIMD types and intrinsics with target_feature and runtime feature detection, asm!, atomics
(AtomicPtr, small atomics, compare_exchange), ptr copies, const generic blocks, empty `<>>`, and front-end
speed (the sem bundle check went from 185 s to 6.4 s to the same point).

## Per-crate flint under cargo (requested design): feasibility

Mixing flint-compiled crates with rustc-compiled crates in one binary is not feasible:

- flint's data layouts are its own (Vec/String/Option/enums/closures/trait objects/HashMap/Rc are flint
  runtime representations, not rustc's), and rustc's Rust ABI and layouts are unstable and only described
  in rmeta/MIR, which flint cannot read.
- generics: a crate that calls a dependency's generic function instantiates it itself from the
  dependency's MIR (rustc) or source (flint). A flint crate cannot instantiate a rustc crate's generics, and
  rustc cannot type-check against a flint crate (it needs rmeta).

So the set of flint-compiled crates must be closed both ways (all deps of a flint crate are flint, all
dependents of a flint crate are flint): per binary it is all-or-nothing, except build scripts and proc
macros, which always run as rustc builds. What per-crate does give: incremental work per crate. The closest
design: cargo drives the build with flint as RUSTC_WRAPPER (src/wrap.rs is the wrapper skeleton); for each
lib crate flint stores the expanded source as that crate's "interface" in cargo's out dir under the name
cargo expects (so cargo's freshness tracking decides what is rebuilt); the bin step links the closure with
flint (lowering cache + per-chunk object cache make unchanged crates free). If any crate fails, the bin
falls back to rustc for the whole closure (cargo's own target dir already holds rustc artifacts when
racing).
