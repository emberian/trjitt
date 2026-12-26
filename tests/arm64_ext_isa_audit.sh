#!/usr/bin/env bash
# Prerequisite: build Trjitt.Backend.Arm64IsaAuditSound for the current sources.
# The probe is a statically linked little-endian AArch64 Linux executable.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
scratch=$(mktemp -d "${TMPDIR:-$PWD}/arm64-isa.XXXXXXXX")
trap 'rm -f "$scratch/probe" "$scratch/trace"; rmdir "$scratch"' EXIT
export TMPDIR="$scratch"
aarch64-linux-gnu-gcc -std=c11 -O2 -Wall -Wextra -Werror -static \
    tests/arm64_ext_isa_audit.c -o "$scratch/probe"
timeout 90s qemu-aarch64 "$scratch/probe" > "$scratch/trace"
lake env lean --run tests/Arm64ExtIsaAudit.lean "$scratch/trace"
