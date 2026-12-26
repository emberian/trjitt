#!/usr/bin/env bash
# Copyright 2026 The rattlesnake Authors
# SPDX-License-Identifier: Apache-2.0
# Adapted from research/one-hour/emberdancer/run.sh. Private workspaces
# and a fresh pack per invocation. replay.py checks the output.
set -euo pipefail
source "$(dirname "$0")/layout.sh"
window=$(realpath "$1")
cpus=${2#--cpus=}
: "${EMBERDANCER_DIR:?point to the matching source tree}"
: "${EMBERDANCER_TEST:?point to the test_replay_multitile executable}"
: "${TRJITT_LIB:?point to libleansvm_jit.so}"
mkdir -p "$WORK"
run=$(mktemp -d "$(realpath "$WORK")/ember.XXXXXX")
trap 'rm -rf "$run"' EXIT
python3 "$HOUR/emberdancer/convert.py" "$window" "$EMBERDANCER_DIR" "$run/pack"
slots=$(($(stat -c %s "$run/pack/index.bin") / 96))
# There are no finality certificates in this synthetic chain. Reserve a
# bank for each slot, its parent and a margin for work queued ahead.
live=$((slots + 16))
if (( live < 128 )); then live=128; fi
shred=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["shred_version"])' "$window/window.json")
mkdir "$run/shm" "$run/work"
ns=(-m -n)
if [[ $EUID != 0 ]]; then ns+=(-U --map-current-user --keep-caps); fi
unshare "${ns[@]}" bash -ec '
    ip link set lo up
    ip link add dummy0 type dummy
    ip addr add 10.9.9.2/24 dev dummy0
    ip link set dummy0 up
    ip route add default via 10.9.9.1
    mount -t tmpfs -o huge=always,size=24g,mode=700 none "$1/shm"
    mkdir "$1/shm"/{.normal,.huge,.gigantic}
    ulimit -n 1048576 2>/dev/null || ulimit -n "$(ulimit -Hn)"
    exec "$2" --threads --sandbox 0 --shmem-path "$1/shm" --work-dir "$1/work" --log-path "" "${@:3}"
' - "$run" "$EMBERDANCER_TEST" --pack "$run/pack" --receipts "$window" --archive "$window" \
    --shred-version "$shred" --jit-lib "$TRJITT_LIB" --slots "$slots" --cached 1 --prefault 1 \
    --live-slots "$live" --execrp 8 --jit-tiles 3 --vm-mode tiered --token-fastpath 1 --paths 0 --early 1 \
    --cpus "$cpus" --cache-gib 4 --progcache-mib 1024 --jit-code-mib 1024
