#!/usr/bin/env bash
# Run inside the pinned environment from the prepared directory.
set -euo pipefail
out=${1:?output directory}
mode=${2:-all}
mkdir "$out"
export BLOCK_ENGINES=${BLOCK_ENGINES:-Trjitt,Quick,Tiered,Baseline,Agave,Rust,Firedancer,LeanJit,LeanLazy}
case $mode in
  all|samples)
    bash bench/run.sh 24 > "$out/run.log"
    python3 bench/summarize.py records "$out/run.log" "$out"
    if [[ $mode == samples ]]; then exit 0; fi ;;
  perf) ;;
  *) echo 'expected all, samples or perf' >&2; exit 1 ;;
esac

IFS=, read -ra engines <<< "$BLOCK_ENGINES"
for e in "${engines[@]}"; do
  echo "$e"
  case "$e" in
    Lean|Rust|Llvm) ;;
    *) echo "compile-$e" ;;
  esac
done > "$out/phases.txt"
while read -r phase; do
  echo "perf $phase"
  n=3
  if [[ $phase == compile-* || $phase == Lean ]]; then n=0; fi
  bash bench/run.sh "$n" "$phase" > "$out/$phase.log" 2>&1
done < "$out/phases.txt"
python3 bench/perf_summary.py "$out" "$out"
