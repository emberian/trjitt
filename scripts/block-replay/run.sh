#!/usr/bin/env bash
# Run from the prepared directory on a pinned x86-64 CPU.
set -euo pipefail
lib="$PWD/trjitt/.lake/build/lib"
export LD_LIBRARY_PATH="$lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export TRJITT_LIB="$lib/libleansvm_jit.so" SBPF_JIT_BACKEND=trjitt-sem
if [[ "${1:-}" == --parallel-compile ]]; then
  shift
  exec python3 bench/parallel_compile.py "$@"
fi
cmd=(bench/target/release/block-replay records "${1:-24}")
if [[ $# -ge 2 ]]; then
  export BLOCK_ENGINES=${2#compile-}
  exec python3 bench/stat.py "$2" "${cmd[@]}"
fi
unset BLOCK_STAT
exec "${cmd[@]}"
