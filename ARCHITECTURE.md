# flint architecture

flint is a compiler backend for Rust only. It plugs into `rustc` as a codegen
backend (`-Zcodegen-backend`), replacing LLVM. It is not a general LLVM clone:
the IR, passes and code generator only cover what Rust MIR needs, which keeps
every layer small and fast.

```
 rustc (parse, typeck, borrowck, MIR opts, monomorphization)
   │  MIR per mono item, CGU partitioning
   ▼
 rustc_codegen_flint        MIR → flint IR         (rustc main thread, per CGU)
   │  flint_ir::Module (Send)
   ▼
 flint::compile_module      per CGU, on rustc_codegen_ssa worker threads
   ├─ flint-opt             inlining + scalar/memory/loop passes (OptLevel)
   ├─ flint-codegen         target-independent machine layer: TargetIsa trait,
   │                        i128 legalization, register allocator, parallel moves
   ├─ flint-aarch64         isel, AAPCS64/Darwin ABI, frame layout, encoder
   ├─ flint-x86_64          isel, System V ABI, frames, encoder
   └─ flint-object          object writers (Mach-O, ELF)
   ▼
 .o files → rustc's normal linker invocation
```

## Crates

| crate | role |
|---|---|
| `flint-ir` | SSA IR with block parameters. Flat `Vec` storage and `u32` handles; `InstData` is 32 bytes. Builder with on-the-fly SSA construction (Braun et al.), text printer, verifier, CFG/dominator/loop analyses. |
| `flint-opt` | Optimizer. `optimize_module(&mut Module, OptLevel)`. |
| `flint-codegen` | ISA-independent backend layer: `TargetIsa`, target triple lookup, legalization, register allocation. |
| `flint-aarch64` | AArch64 backend (Apple arm64 ABI). |
| `flint-x86_64` | x86-64 backend for Darwin and Linux. |
| `flint-object` | Object file emission behind a format-agnostic interface. |
| `flint` | Facade: verify → optimize → parallel codegen → object bytes. |
| `flint-tool` | `flint` CLI: the Cargo front-end and shared store ([docs/cli.md](docs/cli.md)). |
| `rustc_codegen_flint` | The rustc plugin. |

## Design choices that make it fast

* **Rust-only IR.** No generic metadata, no debug intrinsics, no vector
  types we don't use; unwinding is one terminator (`invoke`) after an
  ordinary call. Every instruction is a fixed-size enum;
  operands that vary in count live in one shared pool.
* **Rely on rustc's MIR optimizer.** rustc already inlines, does GVN and SROA
  at the MIR level. flint's passes target what MIR can't do: lower-level
  CSE/GVN on address arithmetic, cross-function inlining after
  monomorphization, mem2reg after inlining, LICM, bounds-check elimination.
* **SSA from the start.** The frontend keeps non-address-taken scalar and
  scalar-pair locals in SSA variables, so most code never touches memory.
* **Crate-wide optimization.** Optimized builds take rustc's local-ThinLTO
  hooks: CGUs come back unoptimized, `run_thin_lto` links them
  (`flint_ir::merge_modules`: imports resolve to definitions, copies of the
  same `#[inline]` instance are deduplicated, other private symbols are
  renamed) and one module is optimized and compiled. Inlining then crosses
  CGU boundaries, and duplicated `#[inline]` bodies are optimized once (syn
  build: flint backend time 0.52 s → 0.22 s). Incremental builds keep CGUs
  separate.
* **Parallelism.** Each CGU is lowered on rustc's thread and compiled on a
  worker; functions inside a module are independent (`ModuleDecls` is shared
  read-only) so the backend can also fan out per function.
* **Cheap vectorizers.** `loop_vectorize` finds loops by pattern (header +
  one body block) instead of building analyses, and `slp` only looks at
  store/loop-carried seeds; together they cost <1% of optimizer time.
* **Direct encoding.** Instruction selection emits machine instructions that are
  encoded straight to bytes; no assembler, no textual round-trips.

## Modularity for more targets

Adding a target = a new `flint-<isa>` crate implementing `TargetIsa` (isel,
ABI, encoding) and, if the object format is new, an implementation in
`flint-object` (Mach-O, ELF). The IR, optimizer, register allocator and the rustc
frontend are target-independent; the frontend only asks rustc's `FnAbi` how
values are passed and maps it onto IR signatures.

## Current limitations

* Unwinding (`panic=unwind`) works on AArch64 and x86-64, Darwin and Linux.
* SIMD: 128-bit vectors only. One `v128` type; each vector instruction names
  its lane shape (`f64x2`, `i8x16`, ...), so scalar passes never see vector
  operands by accident. 8-byte SIMD types run in the low half of a `v128`;
  32-byte and larger SIMD types are still emulated lane by lane.
* Debug information is target-dependent (see README). LTO is flint's own whole-program mode (`flint`'s default for the executables of a release profile, `FLINT_LTO=1` elsewhere; the libraries hand over their bodies after inlining and the early pipeline): see `crates/rustc_codegen_flint/src/lto.rs`. Under `flint`, a library whose object no link will load stops after writing that module (a stub object; the crates that link it without the whole-program step compile the module: "libraries without native code" in the same file).
