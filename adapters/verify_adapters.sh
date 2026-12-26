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

# The library as a host of another version sees it: everything is there, and the context has another size.
if [[ "$(uname)" == Linux && -n "${TRJITT_LIB:-}" ]]; then
  export TRJITT_OTHER_ABI_LIB="$PROFILES/other_abi.so"
  echo 'unsigned long trjitt_host_ctx_size(void) { return 280; }' | "${CC:-cc}" -shared -fPIC -x c - -o "$TRJITT_OTHER_ABI_LIB" \
    -Wl,--no-as-needed "-L$(dirname "$TRJITT_LIB")" "-l:$(basename "$TRJITT_LIB")" "-Wl,-rpath,$(dirname "$TRJITT_LIB")"
fi

# A machine without memory for more code, from the moment a harness says so (`stopped.rs`).
if [[ "$(uname)" == Linux ]]; then
  export TRJITT_NO_MEMORY_LIB="$PROFILES/no_memory.so"
  "${CC:-cc}" -O2 -shared -fPIC "$HERE/verify-agave-4.5/no_memory.c" -o "$TRJITT_NO_MEMORY_LIB"
fi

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

echo "=== The adapter crates are what stage_adapters.py makes ==="
python3 "$HERE/stage_adapters.py" --check

echo "=== [1/2] Verifying locked Agave/Jito 4.3.2 adapter (solana-sbpf = 0.23.0 + LiteSVM 0.18.3) ==="
verify "$HERE/verify-agave-4.3/Cargo.toml"

echo "=== [2/2] Verifying locked Agave/Jito 4.5.x adapter (solana-sbpf = 0.27.0) ==="
verify "$HERE/verify-agave-4.5/Cargo.toml"

echo "=== ALL RELEASE-PINNED ADAPTER GATES PASSED ==="
