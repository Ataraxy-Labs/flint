#!/bin/bash
# check_all.sh: regressions, reject checks, full conformance diff against /root/base.txt (the origin/main binary's run)
./regress.sh 2>/dev/null | tail -1
./reject.sh | grep WRONGLY
python3 conformance/suite.py $PWD/target/release/flint /root/new.txt > /dev/null
python3 conformance/cmp.py /root/base.txt /root/new.txt
