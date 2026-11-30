#!/bin/bash
# selfbench.sh: cargo build (debug, release) vs flint building flint's own source, cold and after a one-line edit
# in src/emit.rs; then each resulting compiler on a fixed workload (200 conformance tests). Writes /tmp/bench.txt.
set -u
W=$PWD
B=/tmp/selfbench; rm -rf $B; mkdir -p $B
cp -r $W/src $W/Cargo.toml $W/Cargo.lock $B/ 2>/dev/null
cd $B
T() { /usr/bin/time -f "%e %M" -o /tmp/t.txt "$@" > /tmp/out.txt 2>&1; rc=$?; echo "$(cat /tmp/t.txt | tail -1) rc=$rc"; }
edit() { sed -i 's/"use of moved value: `{}` (it was moved earlier; clone it or borrow it instead)"/"use of moved value: `{}` (it was moved earlier; clone it or borrow it)"/' src/emit.rs; }
unedit() { sed -i 's/"use of moved value: `{}` (it was moved earlier; clone it or borrow it)"/"use of moved value: `{}` (it was moved earlier; clone it or borrow it instead)"/' src/emit.rs; }
FLINT=$W/target/release/flint
{
echo "cargo-debug-cold $(rm -rf target; T cargo build)"
edit; echo "cargo-debug-edit $(T cargo build)"; unedit
cp target/debug/flint /tmp/flint-cargo-debug
echo "cargo-release-cold $(rm -rf target; T cargo build --release)"
edit; echo "cargo-release-edit $(T cargo build --release)"; unedit
cp target/release/flint /tmp/flint-cargo-release
cargo build --release -q 2>/dev/null
echo "flint-cold $(rm -rf /tmp/fbc; T $FLINT build . -o /tmp/flint-flint --cache /tmp/fbc)"
edit; echo "flint-edit $(T $FLINT build . -o /tmp/flint-flint --cache /tmp/fbc)"; unedit
$FLINT build . -o /tmp/flint-flint --cache /tmp/fbc > /dev/null 2>&1
ls $W/conformance/ui/*/*.rs | sort | awk 'NR % 10 == 1' | head -200 > /tmp/work.txt
for b in /tmp/flint-cargo-debug /tmp/flint-cargo-release /tmp/flint-flint; do
  cat > /tmp/wl.sh <<EOS
i=0; for f in \$(cat /tmp/work.txt); do i=\$((i+1)); rm -rf /tmp/wlc; $b build \$f -o /tmp/wl.out --cache /tmp/wlc > /dev/null 2>&1; done
EOS
  echo "run $(basename $b) $(T bash /tmp/wl.sh)"
done
} | tee /tmp/bench.txt
