#!/bin/sh
# programs rustc rejects must be rejected by flint too (borrow and move checker)
F=${FLINT:-$(dirname "$0")/target/release/flint}; bad=0
for f in tests/m6/reject/*.rs tests/m7/reject/*.rs; do
  if "$F" build "$f" -o /tmp/reject_out >/dev/null 2>&1; then echo "WRONGLY ACCEPTED $f"; bad=1; else echo "rejected $f"; fi
done
exit $bad
