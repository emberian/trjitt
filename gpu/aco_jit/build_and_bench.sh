#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build

# Build the zero-dependency C17 Mesa-ACO transpiler + Vulkan 1.3 benchmark runner
cc -std=c17 -O3 -march=native -Wall -Wextra -Werror -pthread \
   aco_jit.c aco_runner.c -lvulkan -lcrypto -ldl -o build/aco_runner

# Build cpi_router.so if cargo-build-sbf is available and ROUTER_ELF is unset
if [[ -z "${ROUTER_ELF:-}" ]] && command -v cargo-build-sbf >/dev/null 2>&1; then
  if [[ ! -f build/cpi_router.so ]] && [[ -d ../../scripts/validator-bench/cpi-router ]]; then
    mkdir -p build/router
    cp -R ../../scripts/validator-bench/cpi-router/{Cargo.toml,src} build/router/
    cargo-build-sbf --manifest-path build/router/Cargo.toml --sbf-out-dir "$PWD/build"
  fi
  if [[ -f build/cpi_router.so ]]; then
    ROUTER_ELF="$PWD/build/cpi_router.so"
  fi
fi

ARGS=(--include "$PWD" --corpus "${CORPUS_DIR:-../../corpus/mainnet}")
if [[ -n "${RECORDS_DIR:-}" ]]; then
  ARGS+=(--records "$RECORDS_DIR")
fi
if [[ -n "${ROUTER_ELF:-}" ]]; then
  ARGS+=(--router "$ROUTER_ELF")
fi
if [[ -n "${TRJITT_LIB:-}" ]]; then
  ARGS+=(--trjitt "$TRJITT_LIB")
fi

exec ./build/aco_runner "${ARGS[@]}"
