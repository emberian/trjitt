#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p tmp coverage
export TMPDIR="$PWD/tmp" CARGO_TARGET_DIR="$PWD/rust-oracle/target-cov"
bin="$(rustc --print target-libdir)/../bin"
if [[ ! -x "$bin/llvm-cov" ]]; then
    echo "llvm-cov not found in rustc sysroot; install via: rustup component add llvm-tools" >&2
    exit 1
fi
src="$(python3 -c 'import isa; print(isa.SRC)')"
files=("$src/interpreter.rs" "$src/verifier.rs" "$src/memory_region.rs")
RUSTFLAGS="-C instrument-coverage" LLVM_PROFILE_FILE="$TMPDIR/build-%p-%m.profraw" \
    cargo build --manifest-path rust-oracle/Cargo.toml
exe="$CARGO_TARGET_DIR/debug/rust-oracle"
if [[ $# -eq 0 ]]; then set -- 2 3 4 5; fi
for r in "$@"; do
    case $r in 2|3|4|5) ;; *) echo "Expected round 2, 3, 4 or 5" >&2; exit 2 ;; esac
    d="coverage/$r"
    mkdir -p "$d"
    input="out/$r/cases.jsonl"
    if [[ ! -s "$input" ]]; then echo "Run ./run_oracle.sh first" >&2; exit 1; fi
    echo "Round $r ($(wc -l < "$input" | tr -d ' ') cases)"
    shasum -a 256 "$input" "${files[@]}" > "$d/inputs.sha256"
    LLVM_PROFILE_FILE="$PWD/$d/oracle.profraw" "$exe" < "$input" > "$d/rust.jsonl"
    cmp "out/$r/rust.jsonl" "$d/rust.jsonl"
    "$bin/llvm-profdata" merge -sparse "$d/oracle.profraw" -o "$d/oracle.profdata"
    args=("$exe" -instr-profile="$d/oracle.profdata" "${files[@]}")
    "$bin/llvm-cov" report "${args[@]}" | tee "$d/report.txt"
    "$bin/llvm-cov" show "${args[@]}" > "$d/show.txt"
    "$bin/llvm-cov" export "${args[@]}" > "$d/export.json"
    python3 cov_summary.py "$d"
done
