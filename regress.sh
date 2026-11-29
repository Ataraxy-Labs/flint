#!/bin/bash
# regress.sh: flint's own test suite (must stay all-pass)
# each run writes its own temp file, so runs in several worktrees at once don't overwrite each other's results
O=$(mktemp)
cd "$(dirname "$0")/tests" && ../run_tests.sh basics.rs m2/*.rs m3/*.rs m4/*.rs m5/*.rs m6/*.rs m7/*.rs m8/patterns.rs m9/*.rs real/*.rs > "$O" 2>&1; rc=$?; grep -av "^PASS" "$O"; rm -f "$O" m5/flint_io_test.txt; exit $rc
