#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p tmp
unset RUSTFLAGS
export TMPDIR="$PWD/tmp" CARGO_TARGET_DIR="$PWD/rust-oracle/target"
cargo build --manifest-path rust-oracle/Cargo.toml
for round in 1 2 3 4 5; do
    dir="out/$round"
    mkdir -p "$dir"
    python3 synth_tests.py "$round"
    "$CARGO_TARGET_DIR/debug/rust-oracle" < "$dir/cases.jsonl" > "$dir/rust.jsonl"
    lean/run < "$dir/cases.jsonl" > "$dir/trjitt.jsonl"
    python3 compare.py "$round" "$@"
done
