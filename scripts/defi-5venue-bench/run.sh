#!/usr/bin/env bash
# run.sh PREPARED VENUES OUT [ROUNDS]
#
# PREPARED is a directory prepared and built for the block replay (docs/mainnet-block-bench.md):
# it holds bench/target/release/block-replay and trjitt/.lake/build/lib. VENUES is the output
# of venues.py. One process per venue runs every engine in ENGINES: a first pass, then ROUNDS
# warm passes in rotating order. Each pass replays every invocation of the basket and compares
# exit kind, r0, remaining compute units and all writable memory with the recording, so a
# number is only printed for an engine that reproduced the venue exactly.
#
#   ENGINES      comma list (default: all trjitt modes, Agave JIT, Firedancer)
#   RUN_WRAPPER  command prefix that pins the process to a quiet core, e.g. "taskset -c 2"
#   TRJITT_LIBDIR  library directory to load instead of PREPARED/trjitt/.lake/build/lib
set -euo pipefail
prepared=$(realpath "$1")
venues=$(realpath "$2")
out=$3
rounds=${4:-24}
engines=${ENGINES:-Trjitt,Quick,Lazy,Compact,Tiered,Agave,Firedancer}
lib=${TRJITT_LIBDIR:-$prepared/trjitt/.lake/build/lib}
export LD_LIBRARY_PATH="$lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export TRJITT_LIB="$lib/libleansvm_jit.so" SBPF_JIT_BACKEND=trjitt-sem BLOCK_ENGINES=$engines
# Tiered promotes on a background thread at idle priority. On the single pinned core it would
# never run, so the runner waits for it between passes (outside the timed interval).
export BLOCK_TIER_FLUSH=1
unset BLOCK_STAT
read -ra wrapper <<< "${RUN_WRAPPER:-}"
mkdir -p "$out"
cp "$venues/venues.csv" "$venues/programs.csv" "$out/"
for venue in pump pumpswap propamm meteora clmm; do
  [[ -d $venues/$venue ]] || continue
  echo "venue $venue"
  ${wrapper[@]+"${wrapper[@]}"} timeout "${RUN_TIMEOUT:-45s}" \
    "$prepared/bench/target/release/block-replay" "$venues/$venue" "$rounds" > "$out/$venue.log"
  tail -n 1 "$out/$venue.log"
done
