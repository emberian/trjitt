#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# setup.sh [programs|generator|runners ...]
set -euo pipefail
source "$(dirname "$0")/layout.sh"
export JOBS=${JOBS:-$(nproc)}
export CARGO_BUILD_JOBS=$JOBS
[[ ${OFFLINE:-0} != 1 ]] || export CARGO_NET_OFFLINE=true
mkdir -p "$BIN" "$WORK"
WORK=$(realpath "$WORK")
[[ $# -gt 0 ]] || set -- programs generator runners
for part; do
    case $part in
        programs)
            mkdir -p "$PROGRAMS"
            if [[ ! -f "$PROGRAMS/storm_router.so" ]]; then
                CARGO_TARGET_DIR="$WORK/router" "$SRC/router/build.sh" "$PROGRAMS"
            fi
            python3 "$SRC/fetch_programs.py" "$PROGRAMS"
            ;;
        generator)
            (cd "$SRC/generator" && cargo build --release --locked --target-dir "$WORK/target")
            install -m755 "$WORK/target/release/storm-gen" "$BIN/storm-gen"
            ;;
        runners)
            # Keep the sibling project's output directories separate.
            for part in data agave fang; do
                exe=$part
                [[ $part != data ]] || exe=reread
                if [[ ! -x "$HOUR/bin/$exe" ]]; then
                    env -u WORK -u BIN "$HOUR/setup.sh" "$part"
                fi
                ln -sfn "$(realpath "$HOUR/bin/$exe")" "$BIN/$exe"
            done
            ;;
        *) echo "unknown target $part" >&2; exit 2 ;;
    esac
done
