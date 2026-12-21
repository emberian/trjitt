#!/usr/bin/env bash
# Build the fast-lane harness against the release-pinned solana-sbpf 0.23.0
# adapter, so LiteSVM 0.18.3 (Agave 4.3.2) executes programs through trjitt.
#
#   SBPF_ADAPTER  patched solana-sbpf crate (default: adapters/agave-4.3-sbpf-0.23)
#   CARGO_TARGET_DIR  as usual (default: ./target)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ADAPTER="${SBPF_ADAPTER:-$HERE/../../adapters/agave-4.3-sbpf-0.23}"
[[ -f "$ADAPTER/src/trjitt_jit.rs" ]] || { echo "no trjitt adapter at $ADAPTER" >&2; exit 1; }
ln -sfn "$(cd "$ADAPTER" && pwd)" "$HERE/.sbpf-0.23.0"
cd "$HERE"
cargo build --release --bin fastlane 2>&1 | tee "${BUILD_LOG:-build.log}" | tail -n 30
