#!/bin/bash
set -euo pipefail
# run.sh ag|fd workers mode [warm|chain]
runtime=$1 workers=$2 mode=$3
dir=${RESULTS:-results}
mkdir -p "$dir"
for profile in ${4:-warm chain}; do
    if [[ $profile == warm ]]; then
        slot=482653434 count=1 reps=11
        cap=$SOLCAP_DIR/block-$slot
    else
        slot=482658242 count=16 reps=1
        cap=$SOLCAP_DIR/chain2-$slot
    fi
    output=$dir/$runtime-$workers-$mode-$profile
    backend=agave so=stock
    if [[ $mode != stock ]]; then backend=trjitt so=jit; fi
    cmd=(env SOLCAP_DIR="$cap" TRJITT_THREADS="$workers" TRJITT_OPT_PRESET="$mode" RAYON_NUM_THREADS="$workers" TRJITT_LIB="$PWD/libleansvm_jit.so" SBPF_JIT_BACKEND="$backend" TRJITT_STATS=1 FD_LOG_BACKTRACE=0)
    if [[ $runtime == ag ]]; then
        cmd+=(target/release/solcap-replay "$slot" "$count" "$reps")
    else
        cmd+=(python3 fd.py "./$so.so" "$slot" "$count" "$reps" "$dir/effects")
    fi
    echo "$output"
    if [[ $workers == 1 ]]; then
        stat=(perf stat -e instructions:u,cycles:u)
        if [[ $runtime == fd && $profile == warm ]]; then
            fifo=$(realpath "$dir")/$(basename "$output")-$$.ctl
            mkfifo "$fifo" "$fifo.ack"
            trap 'rm -f "$fifo" "$fifo.ack"' EXIT
            stat+=(-D -1 --control="fifo:$fifo,$fifo.ack")
            cmd=(env PERF_FIFO="$fifo" "${cmd[@]}")
        fi
        "$BENCH_MODE" exec --cpu 1 -- "${stat[@]}" -- "${cmd[@]}" >"$output" 2>&1
    else
        cpus=4-11
        if [[ $workers == 16 ]]; then cpus=4-11,16-23; fi
        exec_wrap=()
        if [[ -n "${EXEC_WRAPPER:-}" ]]; then exec_wrap=("$EXEC_WRAPPER"); fi
        "${exec_wrap[@]}" taskset -c "$cpus" "${cmd[@]}" >"$output" 2>&1
    fi
done
