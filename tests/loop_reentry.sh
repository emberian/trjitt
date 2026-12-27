#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Run at the repository root after building Trjitt.Decompile.KindReentryStitch.
# Optional arguments are the Braid window directory and braid_venues.so.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
flags=(-Wl,--gc-sections)
if [[ $(uname) == Darwin ]]; then flags=(-Wl,-dead_strip); fi
"${CC:-cc}" -O2 -Iinclude -Isim -Iffi -ffunction-sections -fdata-sections "${flags[@]}" \
    tests/loop_reentry_fixture.c -o "$work/fixture"
(cd "$work" && ./fixture)
case $# in
    0) ;;
    2) python3 tests/loop_reentry_inputs.py "$1" "$work"
       cp "$2" "$work/braid_venues.so" ;;
    *) echo "usage: $0 [WINDOW braid_venues.so]" >&2; exit 2 ;;
esac
bash tests/run_lean.sh tests/LoopReentry.lean "$work"
