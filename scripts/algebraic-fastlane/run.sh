#!/usr/bin/env bash
# Run the benchmark matrix and the negative controls; keep every raw log.
#
#   ELF_DIR             directory of <program address>.so files (see README.md)
#   TRJITT_RUNTIME_DIR  packaged runtime (scripts/package_runtime.sh), or set TRJITT_LIB
#   CPUS                CPU list; the serial schedule runs on the first one and
#                       workers take every second entry until they need them all
#   WORKERS, RUNS, TXS  worker counts, timed repetitions, batch sizes
#
# usage: bash run.sh [OUT_DIR]
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
BIN="${CARGO_TARGET_DIR:-$HERE/target}/release/fastlane"
FIXTURE="$HERE/fixtures/whirlpool-usdc-sol-482653434.bin"
OUT="${1:-$HERE/out/$(date -u +%Y%m%dT%H%M%SZ)}"
: "${ELF_DIR:?directory of program ELFs}"
CPUS="${CPUS:-0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}"
WORKERS="${WORKERS:-1,2,4,8,16}"
RUNS="${RUNS:-5}"
export TRJITT_OPT_PRESET="${TRJITT_OPT_PRESET:-full}"
mkdir -p "$OUT"

stamp() { echo "load|$(cut -d' ' -f1-3 /proc/loadavg)|$(date -u +%FT%TZ)"; }
run() {
  local name="$1" backend="$2"
  shift 2
  {
    stamp
    SBPF_JIT_BACKEND="$backend" "$BIN" --elf-dir "$ELF_DIR" --fixture "$FIXTURE" --cpus "$CPUS" "$@"
    echo "exit|$?"
    stamp
  } > "$OUT/$name.log" 2>&1
  echo "== $name"
  grep -E '^(load|control|collector|conflict|serial|fastlane|verdict|exit)' "$OUT/$name.log"
}

{
  echo "host|$(uname -srm)|$(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | xargs)"
  echo "cpus|$CPUS|workers|$WORKERS|runs|$RUNS|preset|$TRJITT_OPT_PRESET"
  echo "rustc|$(rustc --version 2>/dev/null)"
} | tee "$OUT/environment.log"

# Reference for the hardware: n independent serial processes at once, on the
# CPUs the fast lane gives n workers. They share no software state, so what
# they lose against one process alone is the machine's (caches, memory,
# frequency), not the schedule's.
independent() {
  local n="$1" txs="$2" i cpu stride=1 list
  IFS=, read -ra list <<< "$CPUS"
  (( n * 2 <= ${#list[@]} )) && stride=2
  for ((i = 0; i < n; i++)); do
    cpu="${list[$(( i * stride % ${#list[@]} ))]}"
    SBPF_JIT_BACKEND=trjitt "$BIN" --elf-dir "$ELF_DIR" --fixture "$FIXTURE" --cpus "$cpu" \
      --txs "$txs" --pools 64 --runs "$RUNS" --serial-only > "$OUT/independent-$txs-$n-$i.log" 2>&1 &
  done
  wait
  grep -h '^serial|' "$OUT"/independent-"$txs"-"$n"-*.log | sed -E 's/.*\|wall_ms=([0-9.]+).*/\1/' |
    awk -v n="$n" -v txs="$txs" '{ s += txs / ($1 / 1000); w += $1 } END {
      printf "independent|txs=%d|processes=%d|mean_wall_ms=%.3f|sum_tps=%.1f\n", txs, n, w / NR, s }' |
    tee -a "$OUT/independent.log"
}

for n in ${TXS:-1024 4096}; do
  run "trjitt-$n" trjitt --txs "$n" --pools 64 --workers "$WORKERS" --runs "$RUNS"
  run "stock-$n" agave --txs "$n" --pools 64 --workers "$WORKERS" --runs "$RUNS"
done
stamp | tee -a "$OUT/independent.log"
for n in ${WORKERS//,/ }; do
  independent "$n" 4096
done
stamp | tee -a "$OUT/independent.log"
for control in split-pool vault-deposit fee-overflow lamport-overflow; do
  run "control-$control" trjitt --txs 1024 --pools 64 --workers 8 --runs 1 --control "$control"
done
echo "logs in $OUT"
