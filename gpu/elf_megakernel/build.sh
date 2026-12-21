#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build
# Import the common register switch, versioned arithmetic and field math
# without pulling in the two older benchmarks' main() or fixed fixtures.
vm=../shaders/interpreter.glsl
pda=../megakernel/pda.glsl
sed -n '/^uint64_t r0,/,/^\/\/ Eleven/{ /^\/\/ Eleven/!p; }' "$vm" > build/registers.glsl
sed -n '/^uint64_t sext/,/^void main/{ /^void main/!p; }' "$vm" | sed 's/cfg.version/version/g' > build/alu.glsl
sed -n '1,/^void candidate/{ /^void candidate/!p; }; /^\/\/ Field multiplication/,/^uint findAddress/{ /^uint findAddress/!p; }' "$pda" > build/field.glsl
sed -n '/uint a=z\[0\]/,/z\[7\]+=h/p' "$pda" > build/compress.glsl
shader() {
  local name=$1 src=$2
  shift 2
  glslangValidator -V --target-env vulkan1.2 -Ibuild "$@" "$src.comp" -o "build/$name.spv"
  spirv-val --target-env vulkan1.2 "build/$name.spv"
}
shader replay replay -DMASKED=0
for src in vm_hot vm_service block; do
  shader "direct_$src" "$src" -DMASKED=1 -DDIRECT=1 -DCOMPACT=1
  shader "quote_$src" "$src" -DMASKED=1 -DQUOTING=1
done
shader live vm_hot -DMASKED=1
shader live_service vm_service
shader live_block block
shader block block -DCOMPACT=1
shader service vm_service -DCOMPACT=1
for mode in 0 1; do
  shader "vm$mode" vm_hot -DMASKED="$mode" -DCOMPACT=1
done
shader vmwatch vm_hot -DMASKED=1 -DWATCH_PROGRAM=1 -DWATCH_PC=66264 -DWATCH_SITE=46376 -DCOMPACT=1
shader block_watch block -DCOMPACT=1 -DWATCH_PC=66264
cc -std=c11 -O3 -march=native -fno-strict-aliasing -Wall -Wextra runner.c -lvulkan -lcrypto -o build/runner
if [[ ${SKIP_PROBES:-0} == 1 ]]; then exit; fi
for arch in v0 v1 v2 v3; do
  cargo-build-sbf --arch "$arch" --manifest-path Cargo.toml --sbf-out-dir "$PWD/build/$arch"
done
