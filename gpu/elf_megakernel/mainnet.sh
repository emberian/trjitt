#!/usr/bin/env bash
# Separate compilation, oracle generation and timed GPU runs so each can be
# scheduled independently. Inputs are always read-only.
set -euo pipefail
cd "$(dirname "$0")"
: "${RECORDS:?directory containing order.txt and elf/}"
export RECORDS
export VK_DRIVER_FILES=${VK_DRIVER_FILES:-/usr/share/vulkan/icd.d/radeon_icd.x86_64.json}
mkdir -p build
launch=()
if [[ -n ${RUN_WRAPPER:-} ]]; then launch=("$RUN_WRAPPER"); fi
case "${1:-}" in
  prepare)
    : "${BLOCKCTX:?path to block-482653434.blockctx}"
    for i in 40 49 285 356; do
      python3 -B capture.py "$RECORDS" "$BLOCKCTX" "tx$i/run-0.bin" "build/tx$i.bin" --transaction
    done
    for i in 296 302; do
      python3 -B capture.py "$RECORDS" "$BLOCKCTX" "tx$i/run-4.bin" "build/route$i.bin"
    done
    python3 -B capture.py "$RECORDS" "$BLOCKCTX" tx285/run-0.bin build/285.bin
    python3 -B capture.py "$RECORDS" "$BLOCKCTX" tx285/run-0.bin build/fee.bin --fee
    ;;
  cpu)
    for f in 285 fee; do
      for n in 1024 4096 16384; do
        "${launch[@]}" "${CPU_RUNNER:-build/cpu/release/swap-cpu}" "build/$f.bin" "$RECORDS" "$n" "build/$f-$n.ref"
      done
    done
    ;;
  gpu)
    unset QUOTES
    "${launch[@]}" build/runner build/replay.spv "$RECORDS" 0 1 1 4
    for i in 40 49 285 356; do
      echo "transaction $i"
      "${launch[@]}" build/runner build/live.spv "build/tx$i.bin" 1 1 1 5
    done
    for i in 296 302; do
      echo "route $i"
      "${launch[@]}" build/runner build/live.spv "build/route$i.bin" 1 1 1 5
    done
    for f in 285 fee; do
      for n in 1024 4096 16384; do
        echo "fixture $f swaps $n"
        QUOTES="build/$f-$n.ref" "${launch[@]}" build/runner build/live.spv "build/$f.bin" 1 "$n" 1 5
      done
    done
    ;;
  *) echo "usage: bash mainnet.sh prepare|cpu|gpu" >&2; exit 2 ;;
esac
