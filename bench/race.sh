#!/bin/bash
# race.sh N : cold build and one-function-edit rebuild, rustc vs flint, same source, outputs must match
cd ~/flint/bench; N=$1; F=~/flint/target/release/flint
python3 gen.py $N 0 > a$N.rs; python3 gen.py $N 1 > b$N.rs
tm(){ python3 -c 'import time;print(time.time())'; }
el(){ python3 -c "import time;print(f'{time.time()-$1:.2f}s')"; }
rm -rf inc$N cache$N; mkdir -p inc$N
echo "== N=$N functions ($(wc -l < a$N.rs) lines)"
s=$(tm); rustc -O -C incremental=inc$N -o r$N a$N.rs 2>/dev/null; echo "rustc -O incremental  cold : $(el $s)"
cp b$N.rs a$N.rs.edit; cp a$N.rs a$N.orig; cp b$N.rs a$N.rs
s=$(tm); rustc -O -C incremental=inc$N -o r$N a$N.rs 2>/dev/null; echo "rustc -O incremental  edit : $(el $s)"
cp a$N.orig a$N.rs; rm -rf incd$N
s=$(tm); rustc -C incremental=incd$N -o rd$N a$N.rs 2>/dev/null; echo "rustc debug incremental cold: $(el $s)"
cp b$N.rs a$N.rs
s=$(tm); rustc -C incremental=incd$N -o rd$N a$N.rs 2>/dev/null; echo "rustc debug incremental edit: $(el $s)"
cp a$N.orig a$N.rs
s=$(tm); $F build a$N.rs -o f$N --cache cache$N --stats 2>&1 | sed 's/^/   /'; echo "flint -O1              cold : $(el $s)"
cp b$N.rs a$N.rs
s=$(tm); $F build a$N.rs -o f$N --cache cache$N --stats 2>&1 | sed 's/^/   /'; echo "flint -O1              edit : $(el $s)"
echo "outputs: rustc=$(./r$N) flint=$(./f$N)"
s=$(tm); ./r$N >/dev/null; echo "run time rustc -O: $(el $s)"; s=$(tm); ./f$N >/dev/null; echo "run time flint -O1: $(el $s)"
rm -f a$N.orig a$N.rs.edit
