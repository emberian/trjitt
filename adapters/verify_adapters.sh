#!/usr/bin/env bash
# Build and execute locked `[patch.crates-io]` verification harnesses for both
# Agave/Jito `v4.3.2` (`solana-sbpf = 0.23.0`) and Agave/Jito `v4.5.x` (`solana-sbpf = 0.27.0`).
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"

if [[ -z "${TRJITT_LIB:-}" && -z "${TRJITT_RUNTIME_DIR:-}" ]]; then
  if [[ -f "$ROOT/trjitt-runtime/lib/libleansvm_jit.so" || -f "$ROOT/trjitt-runtime/lib/libleansvm_jit.dylib" ]]; then
    export TRJITT_RUNTIME_DIR="$ROOT/trjitt-runtime"
  elif [[ -f "$ROOT/.lake/build/lib/libleansvm_jit.so" ]]; then
    export TRJITT_LIB="$ROOT/.lake/build/lib/libleansvm_jit.so"
  elif [[ -f "$ROOT/.lake/build/lib/libleansvm_jit.dylib" ]]; then
    export TRJITT_LIB="$ROOT/.lake/build/lib/libleansvm_jit.dylib"
  fi
fi

echo "=== [1/2] Verifying locked Agave/Jito 4.3.2 adapter (solana-sbpf = 0.23.0 + LiteSVM 0.18.3) ==="
RUSTFLAGS="${RUSTFLAGS:--D warnings}" cargo run --locked --release \
  --manifest-path "$HERE/verify-agave-4.3/Cargo.toml"

echo "=== [2/2] Verifying locked Agave/Jito 4.5.x adapter (solana-sbpf = 0.27.0) ==="
RUSTFLAGS="${RUSTFLAGS:--D warnings}" cargo run --locked --release \
  --manifest-path "$HERE/verify-agave-4.5/Cargo.toml"

echo "=== ALL RELEASE-PINNED ADAPTER GATES PASSED ==="
