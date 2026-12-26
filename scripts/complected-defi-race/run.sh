#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# run.sh [SLOTS]: from nothing to a judged run (default 16 slots, the smoke test; the race has 64)
#
#   1. fetches the deployed programs and builds the router; every SHA-256 has to be the pinned one
#   2. builds storm-gen on the published Agave 4.5.1 crates and makes the fixture
#   3. replays it from its files with Agave, and with trjitt if TRJITT_LIB names a library directory
#   4. judges every run, and the judge itself
#
#   TRJITT_LIB=DIR  directory of libleansvm_jit.so, built from this repository
#   DEPS=1          also write which transactions really depend on which (slow), and print the graph
set -euo pipefail
cd "$(dirname "$0")"
slots=${1:-16}
work=$PWD/work; fixture=$PWD/fixtures/storm-$slots
mkdir -p programs bin runs fixtures

[ -f programs/storm_router.so ] || CARGO_TARGET_DIR=$work/router router/build.sh programs
./fetch_programs.py programs
(cd generator && cargo build --release --locked --target-dir "$work/generator")
gen=$work/generator/release/storm-gen
"$gen" make programs "$fixture" --slots "$slots"
./verify_receipts.py fixture "$fixture" programs

"$gen" replay programs "$fixture" "runs/agave-$slots"
./verify_receipts.py run "$fixture" "runs/agave-$slots"
./verify_receipts.py audit "$fixture" "runs/agave-$slots"

if [ -n "${TRJITT_LIB:-}" ]; then
  lib=$(cd "$TRJITT_LIB" && pwd); root=../..
  "${CC:-clang}" -std=gnu17 -O3 -march=native -Wall -Wno-unused-function -pthread -I$root/include -I$root/sim -I$root/ffi \
    trjitt_driver.c $root/ffi/trjitt_simd_batch.c $root/sim/trjitt_sim_engine.c -L"$lib" -lleansvm_jit -Wl,-rpath,"$lib" -ldl -lm -o bin/trjitt_driver
  for mode in interpret quick full; do
    mkdir -p "runs/$mode-$slots"
    bin/trjitt_driver "$fixture" programs "runs/$mode-$slots" $mode
    ./verify_receipts.py run "$fixture" "runs/$mode-$slots"
  done
  if [ -n "${DEPS:-}" ]; then
    mkdir -p "runs/deps-$slots"
    bin/trjitt_driver "$fixture" programs "runs/deps-$slots" quick --deps > /dev/null
  fi
fi
deps=runs/deps-$slots/deps.bin
if [ -f "$deps" ]; then ./verify_receipts.py stats "$fixture" "$deps"; else ./verify_receipts.py stats "$fixture"; fi
