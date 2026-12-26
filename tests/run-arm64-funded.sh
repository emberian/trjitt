#!/usr/bin/env bash
# Linux, after building the imported modules. The interpreter needs the same
# boxed entry points as a compiled test. Use Lake's own generated wrappers.
set -eu
work=${TMPDIR:-.lake/build}
mkdir -p "$work"
ir=.lake/build/ir/Trjitt
{
  echo '#include <lean/lean.h>'
  echo '#include <string.h>'
  sed -n '/^static inline int trjitt_slab_big_endian(/,/^}/p; /^LEAN_EXPORT .* trjitt_ba_\(write\|read\)_u[0-9]*_le(/,/^}/p; /^LEAN_EXPORT .* trjitt_zero_byte_array(/,/^}/p' ffi/trjitt_ffi.c
  awk '/^LEAN_EXPORT .*_(FastByteSlab_ba.*|ElfReloc_zeroByteArray)___boxed\(.*\)\{$/ {f=1}
       f {print; d+=gsub(/{/,"{")-gsub(/}/,"}"); if (!d) f=0}' "$ir/FastByteSlab.c" "$ir/ElfReloc.c"
} >"$work/funded-slab.c"
cc -I"$(lake env lean --print-prefix)/include" -shared -fPIC -o "$work/funded-slab.so" "$work/funded-slab.c"
lake env lean --load-dynlib="$work/funded-slab.so" --run tests/Arm64FundedIntrinsics.lean
