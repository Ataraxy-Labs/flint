# flint

A compiler for a subset of Rust whose unit of work is the **function**, not the crate.

Every function is type-checked and lowered on its own, fingerprinted, and compiled once into a
content-addressed cache. Editing one function recompiles one small chunk and relinks.

```
flint build file.rs [-o out] [-O0|-O1|-O2] [-j N] [--cache DIR] [--stats] [--emit-c]
```

Supported today: functions, structs, `impl` blocks with `self` / `&self` / `&mut self` methods, associated
functions, references and dereference, `let` with integer-literal inference, `if`/`else` and blocks as
expressions, `while`, `loop`, `break`, `continue`, `return`, integer and float types with Rust's wrapping and
division semantics, `as` casts, and `println!`/`print!` with `{}`. Sources stay valid Rust, so rustc compiles the
same files and the outputs are compared.

Backend: C through the system `cc`, one object per chunk, compiled in parallel.

## Results (Apple M4, 28 Nov 2026)

Generated 5,000-function program (75k lines), same source for both compilers, identical output:

| | cold build | rebuild after editing one function |
|---|---|---|
| rustc -O, incremental | 39.2 s | 35.1 s |
| rustc debug, incremental | 4.9 s | 2.8 s |
| flint -O1 | 4.2 s | **0.30 s** |

Run with `bench/race.sh N`.

## Not yet

Generics, traits, enums and `match`, closures, `Vec`/`String` and the standard library, modules, lifetimes and
the borrow checker, macros other than `println!`. Each is a milestone; the function-level cache is the design
they all build on.
