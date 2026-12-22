#!/usr/bin/env bash
# sim.sh FIXTURES RECORDS OUT [REPS]
#
# Simulation throughput on the venue fixtures written by fixtures.py: the zero-clone engine
# (SIM_VENUES, built from sim_venues.c) and stock LiteSVM (LITESVM_VENUES, built from
# litesvm_venues.rs), one thread each. Both first check one simulation of every fixture
# against the capture (compute units and every account's postimage) and time only fixtures
# that match. RECORDS supplies the program ELFs. A fixture load compiles its programs, so the
# fixtures are fed in batches that fit the per-process time limit.
#
#   SIM_VENUES, LITESVM_VENUES   runner binaries; an unset one is skipped
#   RUN_WRAPPER                  command prefix that pins the process to a quiet core
set -euo pipefail
fixtures=$(realpath "$1")
records=$(realpath "$2")
out=$3
reps=${4:-200}
read -ra wrapper <<< "${RUN_WRAPPER:-}"
mkdir -p "$out"
cp "$fixtures/fixtures.csv" "$out/"
for venue in pump pumpswap propamm meteora clmm; do
  [[ -d $fixtures/$venue ]] || continue
  mapfile -t files < <(find "$fixtures/$venue" -name '*.bin' | sort -V)
  : > "$out/sim-$venue.csv"
  : > "$out/litesvm-$venue.csv"
  for ((i = 0; i < ${#files[@]}; i += 16)); do
    batch=("${files[@]:i:16}")
    if [[ -n ${SIM_VENUES:-} ]]; then
      ${wrapper[@]+"${wrapper[@]}"} timeout "${RUN_TIMEOUT:-45s}" "$SIM_VENUES" "$records" "$reps" "${batch[@]}" \
        | grep '^sim,' >> "$out/sim-$venue.csv"
    fi
    if [[ -n ${LITESVM_VENUES:-} ]]; then
      ${wrapper[@]+"${wrapper[@]}"} timeout "${RUN_TIMEOUT:-45s}" "$LITESVM_VENUES" "$records" "$reps" "${batch[@]}" \
        | grep '^litesvm,' >> "$out/litesvm-$venue.csv"
    fi
  done
  echo "venue $venue: ${#files[@]} fixtures, $(grep -c ',ok,' "$out/sim-$venue.csv" || true) engine ok, $(grep -c ',ok,' "$out/litesvm-$venue.csv" || true) LiteSVM ok"
done
