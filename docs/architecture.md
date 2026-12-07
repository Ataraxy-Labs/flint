# Architecture

flint has two halves:

- **The backend.** `rustc_codegen_flint` is a rustc codegen backend (`-Zcodegen-backend`). It lowers MIR to flint IR, optimizes it, and writes native objects without LLVM. It compiles only Rust, which keeps every layer small.
- **The front-end.** `flint` (crate `flint-tool`) is Cargo's `RUSTC_WRAPPER`. It picks the backend for each unit, looks the unit up in the shared store, and otherwise runs rustc and stores what rustc wrote.

The design rationale is in [ARCHITECTURE.md](../ARCHITECTURE.md).

## Crate map

| Crate | Role |
|---|---|
| [`flint-ir`](../crates/flint-ir) | SSA IR with block parameters: flat `Vec` storage, `u32` handles, 32-byte instructions. Builder with on-the-fly SSA construction, text printer, verifier, CFG / dominator / loop analyses |
| [`flint-opt`](../crates/flint-opt) | Target-independent optimizer: inlining, scalar, memory and loop passes, vectorizers |
| [`flint-codegen`](../crates/flint-codegen) | Target-independent machine layer: the `TargetIsa` trait, triples, i128 legalization, register allocator, parallel moves, stack protector |
| [`flint-aarch64`](../crates/flint-aarch64) | AArch64: instruction selection, Apple and AAPCS64 ABIs, frames, encoder |
| [`flint-x86_64`](../crates/flint-x86_64) | x86-64: instruction selection, System V ABI, frames, encoder |
| [`flint-object`](../crates/flint-object) | Object writers: Mach-O and ELF, plus DWARF line tables and identical-code folding |
| [`flint`](../crates/flint) | Facade: verify, optimize, parallel code generation, object bytes. `lookup_isa(triple)` picks the backend |
| [`rustc_codegen_flint`](../crates/rustc_codegen_flint) | The rustc plugin: MIR → flint IR, rustc integration, whole-program LTO |
| [`flint-tool`](../crates/flint-tool) | The `flint` binary: Cargo front-end, rustc wrapper, store, built-in tools |

## Compilation pipeline

```text
 rustc        parse, typeck, borrowck, MIR opts, monomorphization, CGU partitioning
   │  MIR per mono item
   ▼
 rustc_codegen_flint    MIR → flint IR (per CGU, on rustc's thread pool)
   │  flint_ir::Module
   ▼
 flint::compile_module  per CGU, on rustc_codegen_ssa worker threads
   ├─ flint-opt         early pipeline (inlining, SROA, CSE, ...), late pipeline
   ├─ flint-codegen     legalization, register allocation
   ├─ flint-aarch64  ┐  instruction selection, ABI, frame layout, direct encoding
   ├─ flint-x86_64   ┘
   └─ flint-object      Mach-O / ELF
   ▼
 .o files → rustc's normal linker invocation
```

Choices that keep it fast:

- **Rust-only IR.** No generic metadata or debug intrinsics. Unwinding is one terminator (`invoke`) after an ordinary call. Each instruction is a fixed-size enum, and variable-length operands share one pool.
- **Reuse rustc's MIR optimizer.** rustc already inlines and does GVN and SROA on MIR. flint's passes handle what MIR cannot: CSE on address arithmetic, inlining after monomorphization, mem2reg after inlining, LICM, bounds-check elimination.
- **Crate-wide optimization.** Optimized builds use rustc's local-ThinLTO hooks: the CGUs come back unoptimized and are linked into one module, so inlining crosses CGU boundaries and duplicated `#[inline]` bodies are optimized once.
- **Parallelism.** Each CGU is lowered on rustc's thread pool and compiled on a worker. Functions inside a module are independent, so the backend also fans out per function. Threads come from a jobserver shared by every `flint` build on the machine.
- **Direct encoding.** Instruction selection emits machine instructions that are encoded straight to bytes, with no assembler and no textual round-trip.

Adding a target means writing a new `flint-<isa>` crate that implements `TargetIsa`, plus an object writer in `flint-object` if the format is new. The IR, optimizer, register allocator and rustc frontend are target-independent.

## Stack slot lifetimes

`lifetime_start ssN` and `lifetime_end ssN` bound the lifetimes of a stack slot. `rustc_codegen_flint` emits them from MIR `StorageLive`/`StorageDead` for locals that own a slot when optimizing. The inliner keeps the callee's markers. For an addressed callee slot without a start of its own, and for byval copies, it adds a start in the call block, plus ends at the continuation and at the start of the call's unwind pad. The `stack_color` pass, late in the pipeline, uses them to let slots share storage, then deletes every marker. Passes that run after it, the backends, and the module passes after the late pipeline see no markers.

**Contract.** A marker has no operands, no results and no memory effect, but it is not pure: it stays where it was put.

- `lifetime_start` begins a new lifetime with undefined contents. After `lifetime_end`, the slot must not be accessed (directly or through a pointer) until its next start.
- A slot with no start marker is open from its first `stack_addr` to the end of the function, and a lifetime with no end stays open to the end of the function.
- Passes must not move a start later, move an end earlier, or move slot accesses or calls across a marker of that slot. They must not delete a start while other starts of the slot remain.
- Deleting ends, or every marker of a slot, is always sound. A pass that cannot keep the rules (speculation, loop rotation, dead-loop removal, store-backs) does that: it drops the ends it would move, or all markers of a slot whose start it would disturb (`util::unmark_*`). `compact` and `dce` drop the markers of slots that no `stack_addr` names any more.
- Markers do not count toward size budgets (`Function::block_size`, `size_of`).

**Liveness** (`crates/flint-opt/src/stackcolor.rs`). Each value's pointer provenance is computed: none, one slot plus a constant offset, or several slots. Provenance flows through `iadd`/`isub`/`band`/`bor`, `nonnull`/`bitcast`, `select` and block parameters. A slot *escapes* when a pointer to it is stored, returned, passed to a call that is not `nocapture`, used by any other op, or has several possible slots. Per instruction, the pass records reads, full or partial writes, starts, ends, `stack_addr` of unmarked slots, non-null address comparisons (`icmp`), and *unknown* accesses (calls and memory operations through pointers of unknown origin). Three dataflow sets are solved over the whole CFG, with no block limit:

- *Open* (forward): set by a start or an unmarked `stack_addr`, cleared by an end.
- *Written* (forward): set by a write, cleared by a start.
- *Read later* (backward): set by a read, cleared by a start or a full write. An end does not clear it, so a read that a pass sank past an end still counts.

A slot is live where it is open and escaped, or where it is both written and read later. Two slots interfere when one is live at a point where the other is accessed: a direct access, or an unknown access while an escaped slot is open. Coloring is greedy, largest slot first. A slot joins a color of at least its size with none of its conflicts: one of the same size and alignment first, then one that is aligned enough, then one whose alignment it raises (only up to 16). Up to 8192 slots per function are colored, the largest first; the others keep their storage.

Loops are handled by the dataflow itself (the sets are solved to a fixed point over back edges). Unwind paths are ordinary CFG edges. MIR has no `StorageDead` on cleanup paths, so caller locals stay open there unless the inliner bracketed them.

## The front-end and the store

`flint` sets itself as Cargo's `RUSTC_WRAPPER`, like sccache does. Cargo keeps doing dependency resolution, scheduling, fingerprints and build scripts. `flint` sees every rustc invocation, so it can choose the backend per crate and fall back to LLVM for a crate it cannot compile.

- **The store** (`~/.flint/store`) holds one blob per distinct content and one manifest per unit. Files are cloned in and out with APFS `clonefile` on macOS, so a hit costs no disk space. Other systems copy.
- **The key** of a unit is a SHA-256 over everything that determines rustc's output (see [Security → What the key covers](security.md#what-the-key-covers)).
- **Workspaces across checkouts.** In keys and debug info, the workspace root is remapped to `/flint-workspace`. A new git worktree therefore takes its unchanged workspace crates from the store. `FLINT_RELOCATE_WORKSPACE=0` turns this off.
- **Native C/C++ cache.** On Unix, the objects that build scripts compile with `cc`, `clang`, `gcc` (and their C++ variants) are cached in `$FLINT_HOME/native-cache`. If `ccache` is on `PATH`, flint uses it instead.

## Whole-program LTO

flint has its own whole-program mode instead of LLVM's LTO. Each library writes its optimized flint IR module next to its rlib (`lib<name>.flint-lto`, with large bodies as LZ4 blocks). The executable links every library module into its own, internalizes every function that only Rust code can reach, and optimizes and compiles that one module in parallel.

| Setting | Effect |
|---|---|
| Release profile with no `lto` key | `FLINT_LTO=auto`: whole-program mode for executables on Darwin and Linux (AArch64 and x86-64, glibc and musl). Not for test harnesses. No warning when a dependency has no IR |
| `lto = true` / `"fat"` / `"thin"` in the profile | `FLINT_LTO=1` (rustc itself is told nothing) |
| `lto = false` / `"off"` | Off |
| `FLINT_LTO=0` / `1` | Off / on anywhere. Overrides the profile |
| `FLINT_LTO_RAW=1` | Libraries write unoptimized modules, and the executable optimizes everything from scratch (more cross-crate inlining, about twice the work) |
| `FLINT_DYLIB_LTO=1` | Same step for a Rust `dylib`. It keeps global what rustc exports and makes the rest local |
| `FLINT_LAZY_LIBS=0` | Libraries keep their native objects. By default under `flint`, a plain rlib on Darwin stops after writing its module, and its object becomes a stub. A link that needs its code compiles the module on demand |

A dependency without a module (the prebuilt std) is a boundary. With `FLINT_BUILD_STD=1`, std becomes part of the program as well. Each whole-program object is also stored (`lto/<key>/<key>.o`), so relinking an unchanged program skips the optimizer and code generator. Implementation: `crates/rustc_codegen_flint/src/lto.rs`.

## Environment variables

User-facing variables (`FLINT_HOME`, `FLINT_STORE`, `FLINT_POWER`, `FLINT_THREADS`, ...) are listed in the [CLI reference](cli.md#environment-variables). The variables below tune or debug the backend. They are part of each unit's store key, so changing one recompiles the affected units.

### Debug knobs

| Variable | Effect |
|---|---|
| `FLINT_DUMP_IR=1` | Print the flint IR of every function to stderr, before optimization |
| `FLINT_DUMP_FILTER=<s>` | Only dump functions whose symbol contains `s` |
| `FLINT_DUMP_MODULE=1` | Print each module to stderr before code generation |
| `FLINT_VERIFY=1` | Run the IR verifier (always on in debug builds of the plugin) |
| `FLINT_VERIFY_EACH_PASS=1` | Run the verifier after every pass and panic naming the pass |
| `FLINT_OPT=0..3` | Override the optimization level |
| `FLINT_OPT_DISABLE=pass1,pass2` | Skip passes (bisecting miscompiles) |
| `FLINT_PRINT_AFTER=<pass>\|inline\|all` | Print each function after a pass. `FLINT_PRINT_FUNC=<substr>` limits it |
| `FLINT_TIME=1` | Per-CGU backend timings |
| `FLINT_OPT_TIME=1` | Per-pass optimizer timings |
| `FLINT_RA_EDIT_STATS=1` | One `raedits` line per function: the register allocator's copies and moves |
| `FLINT_IR_ROUNDTRIP_MID=1` | Replace every body by its own text, read back, between the two optimizer phases |
| `FLINT_TEST_PANIC=<crate>` | Make the plugin panic in a crate (tests the LLVM fallback) |

### Code generation switches

| Variable | Effect |
|---|---|
| `FLINT_VECTORIZE=0` | No loop or SLP vectorizer |
| `FLINT_NO_VECTOR_SIMD=1` | Emulate portable SIMD / NEON intrinsics lane by lane |
| `FLINT_NO_WIDE_SIMD=1` | Emulate vectors wider than 128 bits lane by lane |
| `FLINT_NO_CRATE_OPT=1` | Optimize each CGU alone |
| `FLINT_NO_TAIL_CALLS=1` | No tail calls |
| `FLINT_INLINE_THRESHOLD=<n>` | Inliner threshold |
| `FLINT_UNWIND_CALL_COST=<n>` | Extra inlining cost per call that may unwind |
| `FLINT_NO_UNWIND=1` | Compile without unwinding: no cleanup pads or LSDAs |
| `FLINT_NO_DEBUGINFO=1` | No DWARF even with `-Cdebuginfo` |
| `FLINT_NO_ICF=1` | No identical-code folding in the object writer |
| `FLINT_NO_DEVIRT=1`, `FLINT_NO_ARGFACTS=1`, `FLINT_NO_FASTPATH=1`, `FLINT_NO_PARAM_MERGE=1` | Turn off individual optimizations |
| `FLINT_NO_ALLOC_REDIRECT=1`, `FLINT_NO_ALLOC_FAST_PATH=1` | Executables call the `__rust_alloc` shim, and no direct `malloc` / `free` (64-bit Apple) |
| `FLINT_AARCH64_FP16=0` | Promote `f16` arithmetic to `f32` on AArch64 (see [`f16`](f16.md)) |
| `FLINT_X86_NO_PEEPHOLE=1`, `FLINT_X86_NO_EDGE_HOIST=1`, `FLINT_X86_NO_TAIL_MERGE=1` | Turn off x86-64 emitter optimizations |
| `FLINT_NO_INT_SCHED=1`, `FLINT_NO_CCMP_GUARD=1`, `FLINT_NO_EDGE_CSEL=1`, `FLINT_NO_EDGE_COPY_HOIST=1`, `FLINT_NO_NARROW_PEEPHOLE=1` | Turn off AArch64 emitter optimizations |

## Using the plugin without `flint`

```sh
cargo build --release -p rustc_codegen_flint
RUSTFLAGS="-Zcodegen-backend=$PWD/target/release/librustc_codegen_flint.dylib" \
  cargo +nightly-2026-11-13 build --release --target aarch64-apple-darwin
```

Passing `--target` keeps build scripts and proc-macros on LLVM, because they run inside the compiler. `flint` handles that routing, the LLVM fallback and the store for you.
