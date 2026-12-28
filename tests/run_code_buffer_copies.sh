#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Linux, after `lake build libleansvm_jit`: compiling corpus/mainnet must never copy a code buffer to append to it.
set -euo pipefail
lib=${1:-.lake/build/lib/libleansvm_jit.so}
dir=$(mktemp -d "${TMPDIR:-.lake/build}/copies.XXXXXXXX")
trap 'rm -rf -- "$dir"' EXIT
"${CC:-cc}" -O2 -Wall -Werror -shared -fPIC -I"$(lean --print-prefix)/include" -o "$dir/copies.so" tests/code_buffer_copies.c -ldl
for preset in quick full; do
    LD_PRELOAD="$dir/copies.so" TRJITT_COPIES_OUT="$dir/out" TRJITT_THREADS=1 TRJITT_OPT_PRESET=$preset \
        python3 scripts/bench_host_compile.py "$lib" corpus/mainnet >"$dir/log" 2>&1 || { cat "$dir/log" >&2; exit 1; }
    read -r copies seen bytes <"$dir/out"
    # Appends still reach the runtime when an array grows, so none at all means that nothing was watched.
    if ((seen == 0)); then echo "FAIL $preset: no append was seen, the preload does not work" >&2; exit 1; fi
    if ((copies != 0)); then echo "FAIL $preset: $copies appends copied a shared buffer, $bytes bytes" >&2; exit 1; fi
    echo "PASS $preset: no append copied a buffer ($seen went through the runtime)"
done
