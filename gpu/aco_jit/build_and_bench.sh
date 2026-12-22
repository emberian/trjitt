#!/usr/bin/env bash
# Builds libtrjitt_gpu_quote.{so,a}, its benchmark and the transpiler harness, then runs both.
#   BUILD_ONLY=1       stop after building
#   CORPUS_DIR         mainnet .so files [../../corpus/mainnet]
#   RECORDS_DIR        captured slot (order.txt, elf/, tx*/)          -> dammHkt7jm, raydium_cpmm
#   FIXTURES_DIR       285.bin, fee.bin, *-16384.ref, pumpswap.bin    -> CPI swaps
#   ROUTER_ELF         cpi_router.so                                  -> two-CPI router
#   TRJITT_LIB         libleansvm_jit.so                              -> CPU columns of the harness
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build
CC=${CC:-cc}
WARN=(-std=c17 -O3 -Wall -Wextra -Werror -pthread)

# The library: only trjitt_gpu_quote_* symbols are exported
"$CC" "${WARN[@]}" -fPIC -fvisibility=hidden -c aco_jit.c -o build/aco_jit.pic.o &
"$CC" "${WARN[@]}" -fPIC -fvisibility=hidden -DTRJITT_GPU_QUOTE_BUILD -c trjitt_gpu_quote.c -o build/trjitt_gpu_quote.pic.o &
"$CC" "${WARN[@]}" -march=native aco_jit.c aco_runner.c -lvulkan -lcrypto -ldl -o build/aco_runner &
for job in $(jobs -p); do wait "$job"; done
"$CC" -shared -pthread -Wl,-soname,libtrjitt_gpu_quote.so -Wl,--no-undefined \
   build/aco_jit.pic.o build/trjitt_gpu_quote.pic.o -lvulkan -o build/libtrjitt_gpu_quote.so
rm -f build/libtrjitt_gpu_quote.a
ar rcs build/libtrjitt_gpu_quote.a build/aco_jit.pic.o build/trjitt_gpu_quote.pic.o
"$CC" "${WARN[@]}" quote_bench.c -Lbuild -ltrjitt_gpu_quote -Wl,-rpath,"$PWD/build" -o build/quote_bench
if [[ -n "${BUILD_ONLY:-}" ]]; then exit 0; fi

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

COMMON=(--include "$PWD" --corpus "${CORPUS_DIR:-../../corpus/mainnet}")
if [[ -n "${RECORDS_DIR:-}" ]]; then COMMON+=(--records "$RECORDS_DIR"); fi
QUOTE=("${COMMON[@]}" --pipeline-cache "$PWD/build/pipelines.bin")
if [[ -n "${FIXTURES_DIR:-}" ]]; then QUOTE+=(--fixtures "$FIXTURES_DIR"); fi
if [[ -n "${ROUTER_ELF:-}" ]]; then QUOTE+=(--router "$ROUTER_ELF"); fi
HARNESS=("${COMMON[@]}")
if [[ -n "${TRJITT_LIB:-}" ]]; then HARNESS+=(--trjitt "$TRJITT_LIB"); fi

# One after the other: both time the same GPU
./build/quote_bench "${QUOTE[@]}"
./build/aco_runner "${HARNESS[@]}"
