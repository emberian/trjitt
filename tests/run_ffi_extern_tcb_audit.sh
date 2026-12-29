#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Linux, Lean's 64-bit ABI. Run from the root after
# lake build libleansvm_jit Trjitt.FfiSlabModelSound
set -euo pipefail
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
ulimit -c 0
dir=$(mktemp -d "${TMPDIR:-.lake/build}/slab-audit.XXXXXXXX")
trap 'rm -rf -- "$dir"' EXIT
pre=$(lean --print-prefix)
ir=.lake/build/ir/Trjitt
lake env lean -DwarningAsError=true -c "$dir/ByteFfi.c" tests/ByteFfi.lean

# The second declaration of trjitt_zero_byte_array is private. Check
# the two recursive bodies for all n in a temporary copy of its module.
cat Trjitt/NativeExec.lean > "$dir/NativeZeroCheck.lean"
cat >> "$dir/NativeZeroCheck.lean" <<'LEAN'

namespace Trjitt.NativeExec
private theorem zeroRec_eq (n : Nat) (b : ByteArray) :
    pushZeroSlabBytes n b = ElfReloc.pushZeroBytes n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => exact ih (b.push 0)

private theorem zeroBinding_eq : allocZeroSlab = ElfReloc.zeroByteArray := by
  funext n
  exact zeroRec_eq n _
#trjitt_verify_axioms zeroBinding_eq
end Trjitt.NativeExec
LEAN
lake env lean -DwarningAsError=true "$dir/NativeZeroCheck.lean"

# Have the C compiler check Lean's generated ABI for each named binding.
# NativeExec and ExecSemHost need not be on a minimal JIT build's import path.
sources=()
for name in FastByteSlab ByteBounds Tactics/FrameSpec Backend/X64CodeBuf Backend/X64Packed Backend/X64Word NativeExec SvmSyscalls ElfReloc ExecSemHost; do
    src="$ir/$name.c"
    if [[ ! -f "$src" ]]; then
        src="$dir/${name##*/}.c"
        lake env lean -c "$src" "Trjitt/$name.lean"
    fi
    sources+=("$src")
done
grep -hE '^(uint(8|16|32|64)_t|lean_object\*) trjitt_[a-z0-9_]+\(.*\);$' "${sources[@]}" |
    sed 's/();$/(void);/' | sort -u > "$dir/TrjittABI.h"
sed -nE 's/^.* (trjitt_[a-z0-9_]+)\(.*/\1/p' "$dir/TrjittABI.h" | sort -u > "$dir/compiled"
grep -rhE '^[[:space:]]*@\[[^]]*extern "trjitt_' Trjitt --include='*.lean' |
    sed -E 's/.*extern "([^"]+)".*/\1/' | sort -u > "$dir/bindings"
diff -u "$dir/bindings" "$dir/compiled"
echo "Checking $(wc -l < "$dir/bindings") named extern signatures"

# Garbage collection drops the original test main and all unrelated Lean code.
# Link the reference bodies and both sides of EarlyKernel.word_eq_fast.
build() {
    "${CC:-cc}" -std=c99 -D_GNU_SOURCE -Iinclude -isystem "$dir" -isystem "$pre/include" \
        -O2 -Wall -Wextra -Werror -ffunction-sections -fdata-sections "$@" \
        tests/ffi_extern_tcb_audit.c "$ir"/{ElfReloc,SvmSyscalls,Sbpf,Decompile/EarlyKernel}.c.o.export \
        -Wl,--gc-sections -L"$pre/lib/lean" -Wl,-rpath,"$pre/lib/lean" -lleanshared -pthread \
        -o "$dir/audit"
}
echo "Exported C functions"
build
"$dir/audit"

# 3 GiB allows Lean to initialize but rejects every request from 2^32 on.
# Distinguish Lean OOM from a signal, a startup error, or a spurious return.
for i in {0..7}; do
    for mode in ref zero; do
        rc=0
        (ulimit -v 3145728 && exec "$dir/audit" "$mode" "$i") >"$dir/log" 2>&1 || rc=$?
        if [[ $rc != 1 ]] || ! grep -Fxq 'INTERNAL PANIC: out of memory' "$dir/log"; then
            cat "$dir/log" >&2
            echo "Unexpected allocation outcome for $mode case $i (exit $rc)" >&2
            exit 1
        fi
    done
done
echo "PASS 8 paired allocation failures"
if "${CC:-cc}" -dM -E - </dev/null | grep '^#define __BYTE_ORDER__ __ORDER_LITTLE_ENDIAN__$' >/dev/null; then
    echo "Lake inline header"
    build -DAUDIT_INLINE
    "$dir/audit"
fi
echo "C without compiler byte-order macros"
build -DAUDIT_NO_ENDIAN_MACROS
"$dir/audit"
