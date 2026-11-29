#!/bin/bash
# run_tests.sh FILE.rs...: compile each with rustc -O and flint, compare stdout and exit code
ROOT=$(cd "$(dirname "$0")" && pwd); F=${FLINT:-$ROOT/target/release/flint}; FC=/tmp/fl-tests-$(echo $ROOT | md5 | cut -c1-8); pass=0; fail=0
for f in "$@"; do
  b=$(basename $f .rs); d=$(dirname $f)
  rustc -O -o $d/r_$b $f 2>$d/rerr_$b.txt || { echo "RUSTC REJECTED $f"; head -5 $d/rerr_$b.txt; fail=$((fail+1)); continue; }
  $F build $f -o $d/f_$b --cache $FC 2>$d/ferr_$b.txt || { echo "FLINT FAILED $f: $(head -3 $d/ferr_$b.txt)"; fail=$((fail+1)); continue; }
  IN=/dev/null; [ -f $d/$b.in ] && IN=$(cd $d && pwd)/$b.in; ARGS=""; [ -f $d/$b.args ] && ARGS=$(cat $d/$b.args)
  (cd $d && ./r_$b $ARGS < $IN > ro_$b.txt 2>/dev/null); rc1=$?; (cd $d && ./f_$b $ARGS < $IN > fo_$b.txt 2>/dev/null); rc2=$?
  if cmp -s $d/ro_$b.txt $d/fo_$b.txt && [ $rc1 = $rc2 ]; then echo "PASS $b (exit $rc1)"; pass=$((pass+1)); else echo "DIFF $b (exit $rc1 vs $rc2)"; diff $d/ro_$b.txt $d/fo_$b.txt | head -10; fail=$((fail+1)); fi
done
echo "== $pass passed, $fail failed"
[ $fail = 0 ]
