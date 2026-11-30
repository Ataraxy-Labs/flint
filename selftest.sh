#!/bin/bash
# selftest.sh: build flint with flint into /tmp/flint-self, then compile and run scratch/h.rs with it
rm -rf /tmp/fscache
timeout 900 ./target/release/flint build . -o /tmp/flint-self --cache /tmp/fscache 2>&1 | grep -E "error" -m3 | cut -c1-300
ls -la /tmp/flint-self | cut -c1-120
cd scratch && rm -rf /tmp/hc h && timeout 60 /tmp/flint-self build ${1:-h.rs} -o h --cache /tmp/hc; echo rc=$?; [ -x h ] && ./h
