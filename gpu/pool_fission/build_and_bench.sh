#!/usr/bin/env bash
# build_and_bench.sh [build|check|steps|pools|cpu|all]
#
# Builds fission_ref, fission_gpu and the SPIR-V of the three stages, then runs them on the
# recorded reduce problems in $DUMPS (mixed16384.fxd, sells2048.fxd).
#
#   build   compile everything into $OUT
#   check   every reducer on both dumps, one batch each, and the negative test (--corrupt)
#   steps   the optimization steps one at a time, one pool
#   pools   the generated reducer with 1, 8, 32 and 128 pools
#   cpu     fission_ref on one core, several runs
#   all     build, check, cpu, steps, pools
#
# Every line that starts with RESULT comes from a run that compared every pool with the dump and
# found no difference; they are collected in $OUT/results.txt. The GPU is shared: take whatever
# lock the machine's users have agreed on before the timed parts (steps, pools).
#
# Environment: OUT (build and scratch directory), DUMPS, REPS (batches per configuration),
# POOLS (for `pools`), DUMPLIST (for `cpu`, `steps`, `pools`), CC. Nothing is written outside $OUT: the driver's shader cache is pointed
# there as well.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
OUT=${OUT:-/tmp/fable-pool-fission/build}
DUMPS=${DUMPS:-/tmp/fable-pool-fission/dumps}
REPS=${REPS:-7}
POOLS=${POOLS:-"1 8 32 128"}
DUMPLIST=${DUMPLIST:-"sells2048.fxd mixed16384.fxd"}
CC=${CC:-gcc}
mkdir -p "$OUT/shadercache"
export AMD_SHADER_DISK_CACHE_PATH="$OUT/shadercache"
wrap=$(command -v swarm-build || true)      # the machine's build wrapper (memory cap), when there is one
gpu="$OUT/fission_gpu"

build() {
    $wrap "$CC" -O2 -std=c11 -Wall -Wextra "$here/fission_ref.c" -o "$OUT/fission_ref"
    $wrap "$CC" -O2 -std=c11 -Wall -Wextra -DFISSION_SRC_DIR="\"$here\"" "$here/fission_gpu.c" -lvulkan -o "$gpu"
    for stage in pre reduce post; do
        glslangValidator -V --quiet --target-env vulkan1.2 -I"$here" "$here/fission_$stage.comp" -o "$OUT/fission_$stage.spv"
    done
    glslangValidator -V --quiet --target-env vulkan1.2 -DREDUCE_WAVE -I"$here" "$here/fission_reduce.comp" -o "$OUT/fission_reduce_wave.spv"
}

# run DUMP ARGS...: the program's summary lines; a failed comparison stops the script
run() {
    local dump=$1; shift
    "$gpu" "$DUMPS/$dump" --quiet "$@" | tee -a "$OUT/log.txt" | grep -E '^(RESULT|PASS|FAIL|PARTIAL|reducer:)' | tee -a "$OUT/results.txt"
}

check() {
    for dump in sells2048.fxd mixed16384.fxd; do
        for reducer in interp wave gen gen+wave; do
            for div in bits ballot short; do run "$dump" --reps 1 --reducer "$reducer" --div "$div"; done
        done
        run "$dump" --reps 1 --pools 3 --reducer gen+wave --div short
    done
    # the comparison has to be able to fail: one flipped parameter bit in one of three pools
    echo "negative test:"
    if "$gpu" "$DUMPS/mixed16384.fxd" --reps 1 --pools 3 --reducer gen+wave --div short --corrupt > "$OUT/corrupt.txt" 2>&1; then
        cat "$OUT/corrupt.txt"; echo "NEGATIVE TEST FAILED: a corrupted batch passed"; exit 1
    fi
    grep -E '^(CORRUPT|  pool|differences|FAIL)' "$OUT/corrupt.txt"
    grep -q '^CORRUPT: the comparison reported differences' "$OUT/corrupt.txt" || { echo "NEGATIVE TEST FAILED"; exit 1; }
    if "$gpu" "$DUMPS/sells2048.fxd" --reps 1 --reducer interp --div ballot --corrupt > "$OUT/corrupt2.txt" 2>&1; then
        cat "$OUT/corrupt2.txt"; echo "NEGATIVE TEST FAILED: a corrupted batch passed"; exit 1
    fi
    grep -E '^(CORRUPT|differences|FAIL)' "$OUT/corrupt2.txt"
    # and the pre stage has to reject a chain with a cycle
    if "$gpu" "$DUMPS/mixed16384.fxd" --reps 1 --pools 3 --corrupt-chain > "$OUT/corrupt3.txt" 2>&1; then
        cat "$OUT/corrupt3.txt"; echo "NEGATIVE TEST FAILED: a cyclic chain passed"; exit 1
    fi
    grep -E '^(CORRUPT|  pool|FAIL)' "$OUT/corrupt3.txt"
    grep -q 'reduced 8192 of 16384, stop 3, detail 0x603' "$OUT/corrupt3.txt" || { echo "NEGATIVE TEST FAILED"; exit 1; }
}

cpu() {
    for dump in $DUMPLIST; do
        for k in 1 2 3 4 5; do echo "CPU $dump $("$OUT/fission_ref" "$DUMPS/$dump" 20 | sed -n '2p;4p' | tr '\n' ' ')"; done | tee -a "$OUT/results.txt"
    done
}

steps() {
    for dump in $DUMPLIST; do
        run "$dump" --reps "$REPS" --reducer interp --div bits
        run "$dump" --reps "$REPS" --reducer interp --div ballot
        run "$dump" --reps "$REPS" --reducer interp --div short
        run "$dump" --reps "$REPS" --reducer wave --div short
        run "$dump" --reps "$REPS" --reducer gen --div bits --gen-no-short
        run "$dump" --reps "$REPS" --reducer gen --div ballot --gen-no-short
        run "$dump" --reps "$REPS" --reducer gen --div ballot
        run "$dump" --reps "$REPS" --reducer gen --div short
        run "$dump" --reps "$REPS" --reducer gen+wave --div short
        run "$dump" --reps "$REPS" --reducer gen+wave --div short --no-barrier
    done
}

pools() {
    for dump in $DUMPLIST; do
        for p in $POOLS; do run "$dump" --reps "$REPS" --pools "$p" --reducer gen+wave --div short; done
    done
}

case "${1:-all}" in
    build) build ;;
    check) check ;;
    steps) steps ;;
    pools) pools ;;
    cpu) cpu ;;
    all) build; check; cpu; steps; pools ;;
    *) echo "usage: $0 [build|check|steps|pools|cpu|all]"; exit 2 ;;
esac
