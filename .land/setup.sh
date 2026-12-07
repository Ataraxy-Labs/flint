#!/bin/sh
# flint's test environment: the C toolchain, and the pinned nightly with rustc's internals (the backend links them)
set -e
apt-get update -qq
apt-get install -y -qq --no-install-recommends build-essential clang python3 ca-certificates curl >/dev/null
export RUSTUP_HOME=/opt/rustup CARGO_HOME=/opt/cargo
TC=$(sed -n 's/^channel *= *"\(.*\)"/\1/p' rust-toolchain.toml)
curl -fsSL https://sh.rustup.rs | sh -s -- -y --profile minimal --default-toolchain "$TC" --no-modify-path >/dev/null
/opt/cargo/bin/rustup component add --toolchain "$TC" rustc-dev llvm-tools rust-src >/dev/null
/opt/cargo/bin/cargo fetch --locked
chmod -R a+rX /opt/rustup /opt/cargo
for t in /opt/cargo/bin/*; do ln -sf "$t" /usr/local/bin/; done
