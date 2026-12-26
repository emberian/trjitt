#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# generate.sh [WINDOW [SLOTS [SEED]]]
set -euo pipefail
source "$(dirname "$0")/layout.sh"
out=${1:-$HERE/windows/complected}
slots=${2:-64}
seed=${3:-0x5eed202612240001}
fixture=$out.fixture
legacy=$out.legacy
for path in "$out" "$fixture" "$legacy"; do
    if [[ -e "$path" || -L "$path" ]]; then
        echo "choose a fresh output path, $path already exists" >&2
        exit 1
    fi
done
mkdir -p "$WORK" "$(dirname "$out")"
run=$(mktemp -d "$WORK/record.XXXXXX")
trap 'rm -rf "$run"' EXIT
gen=$BIN/storm-gen
args=(--slots "$slots" --seed "$seed")
python3 "$SRC/fetch_programs.py" "$PROGRAMS"
"$gen" make "$PROGRAMS" "$fixture" "${args[@]}" --window-v3 "$out"
python3 "$HOUR/data/parenthash.py" "$out/parent"
if ! "$BIN/agave" "$out" --engine=serial --files="$run/files" --record="$run/record" >"$run/log" 2>&1; then
    grep -v '^RESULT ' "$run/log" >&2
    exit 1
fi
"$gen" finalize "$out" "$run/record"
(cd "$out" && sha256sum --check --quiet SHA256SUMS)
"$BIN/reread" check "$out" threads=6 signatures=1
python3 "$SRC/verify_receipts.py" fixture "$fixture" "$PROGRAMS"
"$gen" make "$PROGRAMS" "$legacy" "${args[@]}"
python3 "$SRC/verify_receipts.py" fixture "$legacy" "$PROGRAMS"
python3 "$SRC/compare_window.py" "$fixture" "$out" --legacy "$legacy"
