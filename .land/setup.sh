#!/bin/sh
# flint's test environment: clang (flint emits C), python3 (the conformance checker),
# and the Rust toolchain (builds flint; rustc is the reference in run_tests.sh).
set -e
apt-get update -qq
apt-get install -y -qq --no-install-recommends clang python3 ca-certificates curl build-essential >/dev/null
export RUSTUP_HOME=/opt/rustup CARGO_HOME=/opt/cargo
curl -fsSL https://sh.rustup.rs | sh -s -- -y --profile minimal --default-toolchain 1.98.1 --no-modify-path >/dev/null
chmod -R a+rX /opt/rustup /opt/cargo
for t in /opt/cargo/bin/*; do ln -sf "$t" /usr/local/bin/; done
