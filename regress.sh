#!/bin/bash
# regress.sh: flint's own test suite (must stay all-pass)
cd "$(dirname "$0")/tests" && ../run_tests.sh basics.rs m2/*.rs m3/*.rs m4/*.rs m5/*.rs m6/*.rs m7/*.rs m8/patterns.rs m9/*.rs real/*.rs > ${TMPDIR:-/tmp}/regress_out.txt 2>&1; rc=$?; grep -v "^PASS" ${TMPDIR:-/tmp}/regress_out.txt; rm -f m5/flint_io_test.txt; exit $rc
