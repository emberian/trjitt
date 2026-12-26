#!/usr/bin/env bash
# build.sh OUT_DIR: build storm_router.so with the platform tools that made the pinned hash.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
command -v cargo-build-sbf >/dev/null || { echo "cargo-build-sbf is missing: install the Solana platform tools" >&2; exit 1; }
RUSTC_WRAPPER='' cargo-build-sbf --tools-version v1.53 --manifest-path "$here/Cargo.toml" --sbf-out-dir "$out"
rm -f "$out/storm_router-keypair.json"
