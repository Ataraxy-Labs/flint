#!/bin/bash
# selfcc.sh: flint's own source through flint to one C file, then every C compiler error in it
rm -f /tmp/flint-self.c
timeout 600 ./target/release/flint build . -o /tmp/flint-self --emit-c > /tmp/fs_build.txt 2>&1
[ -f /tmp/flint-self.c ] || { head -5 /tmp/fs_build.txt; exit 1; }
cc -fsyntax-only -w -ferror-limit=0 -fwrapv -fno-strict-aliasing -I src /tmp/flint-self.c 2> /tmp/fs_cc.txt
echo "$(grep -c 'error:' /tmp/fs_cc.txt) C errors"
grep 'error:' /tmp/fs_cc.txt | sed -E 's/^[^:]*:[0-9]+:[0-9]+: //' | sed -E "s/'[^']*'/'X'/g" | sort | uniq -c | sort -rn | head -${1:-30}
