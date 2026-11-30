#!/bin/bash
# selferrs.sh: build flint with itself, every lowering error listed (one per function)
FLINT_DEBUG_STMT=1 FLINT_KEEP_GOING=1 timeout 300 ./target/release/flint build . -o /tmp/flint-self > /tmp/fs_errs.txt 2>&1
echo "$(grep -c '^error' /tmp/fs_errs.txt) errors"
grep "^error" /tmp/fs_errs.txt | sed -E 's/^error: in (fn|static) ([^:]*(::[^:]*)*): /\2 | /' | cut -c1-${1:-160}
grep -v "^error" /tmp/fs_errs.txt | head -5
