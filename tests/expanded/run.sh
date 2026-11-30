#!/bin/bash
# tests/expanded/run.sh: every program here is compiled by rustc, by flint, and by flint from rustc's
# macro-expanded form (-Zunpretty=expanded, what `flint cargo` compiles); all three must print the same.
cd "$(dirname "$0")"
F=${FLINT:-../../target/release/flint}
T=$(mktemp -d)
bad=0
for f in *.rs; do
    b=${f%.rs}
    rustc --edition 2021 -A warnings "$f" -o "$T/r" && "$T/r" > "$T/r.out" 2>/dev/null
    RUSTC_BOOTSTRAP=1 rustc --edition 2021 -Zunpretty=expanded "$f" > "$T/$b.x.rs" 2>/dev/null
    for src in "$f" "$T/$b.x.rs"; do
        if "$F" build "$src" -o "$T/f" --cache "$T/c" > "$T/err" 2>&1 && "$T/f" > "$T/f.out" 2>/dev/null && cmp -s "$T/r.out" "$T/f.out"; then
            echo "PASS $b ($( [ "$src" = "$f" ] && echo source || echo expanded ))"
        else
            echo "FAIL $b ($( [ "$src" = "$f" ] && echo source || echo expanded )): $(head -c 300 "$T/err")"
            bad=1
        fi
    done
done
rm -rf "$T"
exit $bad
