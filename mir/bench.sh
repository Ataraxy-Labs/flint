#!/bin/bash
# mbench.sh N: rustc -O1 vs rustc front end + flint back end (C chunks, clang -O1 in parallel, objects cached by
# chunk content), cold and after editing one function; both binaries' exit codes compared
set -u
export PATH=$HOME/.cargo/bin:$PATH
SR=$(rustup run nightly rustc --print sysroot)
LIB=$SR/lib/rustlib/x86_64-unknown-linux-gnu/lib
STD=$(ls $LIB/libstd-*.so | head -1); STDN=$(basename $STD .so); STDN=${STDN#lib}
N=$1; mkdir -p ~/mb && cd ~/mb && rm -rf c objcache inc && mkdir -p objcache
gen() { python3 ~/gen.py $N $1 | sed 's|    println!("checksum {}", total);|    std::process::exit((total % 251) as i32);|' > p.rs; }
now() { date +%s.%N; }
flint_build() {
  local t0=$(now)
  rm -rf c; LD_LIBRARY_PATH=$SR/lib ~/flint-mir/target/release/flint-mir p.rs --sysroot $SR --chunks 64 --dir c --crate-type bin -C opt-level=0 2>/tmp/fm.log
  local t1=$(now)
  local n=0
  for f in $(ls -S c/big*.c 2>/dev/null) $(ls -S c/c*.c) c/entry.c; do
    h=$(cat c/fl.h $f | md5sum | cut -c1-16)
    O=-O1; case $f in c/big*) O=-O0;; esac
    if [ ! -f objcache/$h.o ]; then n=$((n+1)); (clang $O -w -c $f -o objcache/$h.o.tmp && mv objcache/$h.o.tmp objcache/$h.o) & fi
    echo objcache/$h.o >> c/objs
  done
  wait
  local t2=$(now)
  clang $(cat c/objs) -L$LIB -l$STDN -Wl,-rpath,$LIB -fuse-ld=mold -o p_flint
  local t3=$(now)
  printf "flint  total %5.1fs  (rustc front end + emit %5.1fs, clang %5.1fs for %d chunks, link %4.1fs)\n" $(echo "$t3-$t0"|bc) $(echo "$t1-$t0"|bc) $(echo "$t2-$t1"|bc) $n $(echo "$t3-$t2"|bc)
}
rustc_build() {
  local t0=$(now); rustup run nightly rustc -C opt-level=1 -C link-arg=-fuse-ld=mold p.rs -o p_rustc 2>/dev/null; local t1=$(now)
  printf "rustc  total %5.1fs  (-C opt-level=1)\n" $(echo "$t1-$t0"|bc)
}
echo "== $N functions, cold"; gen 0; rustc_build; flint_build
./p_rustc; a=$?; ./p_flint; b=$?; echo "exit codes: rustc $a, flint $b"
echo "== one function edited"; gen 1; rustc_build; flint_build
./p_rustc; a=$?; ./p_flint; b=$?; echo "exit codes: rustc $a, flint $b"
grep "not yet" /tmp/fm.log | tail -1
