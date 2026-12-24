#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# run_lean.sh tests/NAME.lean [argument...]: run a Lean test in the interpreter, from the repository root after `lake build`.
# LEAN names another `lean` command than `lake env lean`; LEAN_FLAGS adds options such as -M 8000.
set -euo pipefail
file=$1; shift
read -ra lean <<< "${LEAN:-lake env lean}"
dir=$(mktemp -d); trap 'rm -rf "$dir"' EXIT
flags=(-Wl,-z,undefs); [ "$(uname)" = Darwin ] && flags=(-undefined dynamic_lookup)
"${CC:-cc}" -shared -fPIC -O1 -I"$("${lean[@]}" --print-prefix)/include" -Iinclude -Iffi "${flags[@]}" -o "$dir/ffi.so" tests/lean_ffi.c ffi/trjitt_ffi.c
"${lean[@]}" ${LEAN_FLAGS:-} --load-dynlib="$dir/ffi.so" --run "$file" "$@"
