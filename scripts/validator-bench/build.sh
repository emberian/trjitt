#!/usr/bin/env bash
# Prepare patched solana-sbpf trees and compile:
#   1. cpi_router.so (zero-dependency sBPF multi-hop CPI router via cargo-build-sbf)
#   2. litesvm-prod-bench (LiteSVM 0.18.3 + Agave solana-program-runtime 4.3.2 pipeline)
#   3. chain-replay-bench (multi-slot consecutive mainnet chain replay, optional --firedancer <DIR>)
#
# Usage:
#   bash scripts/validator-bench/build.sh [<SBPF_028_REPO>] [--firedancer <FIREDANCER_REPO>]
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="$(git -C "$HERE" rev-parse --show-toplevel)"
SBPF_REPO=""
FD_DIR="${FIREDANCER_DIR:-}"

while [[ $# -gt 0 ]]; do
  case "$1" in
    --firedancer)
      FD_DIR="$(realpath "$2")"
      shift 2
      ;;
    *)
      SBPF_REPO="$(realpath "$1")"
      shift
      ;;
  esac
done

cd "$HERE"
if [[ -n "$SBPF_REPO" ]]; then
  python3 prepare_sbpf.py "$SBPF_REPO"
else
  python3 prepare_sbpf.py
fi

if command -v cargo-build-sbf >/dev/null 2>&1; then
  mkdir -p "$HERE/target/sbf"
  cargo-build-sbf --manifest-path "$HERE/cpi-router/Cargo.toml" --sbf-out-dir "$HERE/target/sbf"
fi

cargo build --release --bin litesvm-prod-bench

if [[ -d "$HERE/.sbpf-0.28" ]]; then
  (
    cd "$HERE/chain-replay"
    export TRJITT_ROOT="${TRJITT_ROOT:-$REPO}"
    if [[ -n "$FD_DIR" ]]; then
      export FIREDANCER_DIR="$FD_DIR"
    fi
    cargo build --release --features lean-jit
  )
fi
