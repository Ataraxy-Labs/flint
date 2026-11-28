#!/usr/bin/env python3
"""Generate a large Rust program inside flint's subset (valid Rust, so rustc compiles it too).
gen.py N [variant]  -> N functions over a handful of structs; `variant` changes exactly one function body."""
import sys, random
n = int(sys.argv[1]); variant = int(sys.argv[2]) if len(sys.argv) > 2 else 0
r = random.Random(42)
out = ["#![allow(dead_code, unused_variables, unused_mut, unused_parens)]"]
S = 8
for s in range(S):
    out.append(f"struct S{s} {{ a: i64, b: i64, c: u32 }}")
    out.append(f"impl S{s} {{\n    fn mix(&self, k: i64) -> i64 {{ (self.a * 31 + self.b * k + self.c as i64) % 1000003 }}\n"
               f"    fn step(&mut self, d: i64) {{ self.a = (self.a + d) % 1000003; self.b = (self.b * 7 + 1) % 1000003; self.c = (self.c + 1) % 1000; }}\n}}")
for i in range(n):
    s = r.randrange(S)
    callees = [r.randrange(i) for _ in range(min(i, 2))]
    k = r.randrange(3, 97) + (1000 if (variant and i == n // 2) else 0)
    body = [f"fn f{i}(x: i64) -> i64 {{",
            f"    let mut v = S{s} {{ a: x % 1000, b: {k}, c: {i % 1000} }};",
            f"    let mut acc: i64 = 0;",
            f"    let mut j = 0;",
            f"    while j < {r.randrange(3, 12)} {{",
            f"        v.step(j + {k});",
            f"        acc = (acc + v.mix(j)) % 1000003;",
            f"        if acc % {r.randrange(2, 9)} == 0 {{ acc = (acc * 3 + 1) % 1000003; }} else {{ acc = acc / 2 + {k}; }}",
            f"        j += 1;",
            f"    }}"]
    for c in callees:
        body.append(f"    acc = (acc + f{c}(acc % 97)) % 1000003;" if i - c > 50 else f"    acc = (acc + {c}) % 1000003;")
    body.append("    acc\n}")
    out.append("\n".join(body))
out.append("fn main() {\n    let mut total: i64 = 0;\n    let mut i: i64 = 0;")
for i in range(n):
    out.append(f"    total = (total + f{i}({i} % 1000)) % 1000003;")
out.append('    println!("checksum {}", total);\n}')
print("\n".join(out))
