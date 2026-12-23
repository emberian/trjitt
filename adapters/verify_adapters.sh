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

PROFILES="$(mktemp -d)"
trap 'rm -rf "$PROFILES"' EXIT

# As it is, then with the first run of every program recorded, then laid out by those profiles:
# every comparison of the harness has to hold each time.
verify() {
  local dir; dir="$(mktemp -d "$PROFILES/XXXXXX")"
  RUSTFLAGS="${RUSTFLAGS:--D warnings}" cargo run --locked --release --manifest-path "$1"
  echo "--- the same, recording block profiles"
  TRJITT_PROFILE_DIR="$dir" TRJITT_PROFILE_RUNS=1 \
    RUSTFLAGS="${RUSTFLAGS:--D warnings}" cargo run --locked --release --manifest-path "$1"
  [[ -n "$(ls -A "$dir")" ]] || { echo "no block profile was written" >&2; exit 1; }
  echo "--- the same, laid out by them"
  TRJITT_PROFILE_DIR="$dir" \
    RUSTFLAGS="${RUSTFLAGS:--D warnings}" cargo run --locked --release --manifest-path "$1"
}

echo "=== [1/2] Verifying locked Agave/Jito 4.3.2 adapter (solana-sbpf = 0.23.0 + LiteSVM 0.18.3) ==="
verify "$HERE/verify-agave-4.3/Cargo.toml"

echo "=== [2/2] Verifying locked Agave/Jito 4.5.x adapter (solana-sbpf = 0.27.0) ==="
verify "$HERE/verify-agave-4.5/Cargo.toml"

echo "=== ALL RELEASE-PINNED ADAPTER GATES PASSED ==="
