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
for mode in 0 1; do
  glslangValidator -V --target-env vulkan1.2 -Ibuild -DMASKED=$mode block.comp -o build/vm$mode.spv
  spirv-val --target-env vulkan1.2 build/vm$mode.spv
done
# An untimed coverage pass uses the entry PC from Decompile/Multi3.lean.
glslangValidator -V --target-env vulkan1.2 -Ibuild -DMASKED=1 -DWATCH_PROGRAM=1 -DWATCH_PC=66264 -DWATCH_SITE=46376 block.comp -o build/vmwatch.spv
spirv-val --target-env vulkan1.2 build/vmwatch.spv
cc -std=c11 -O3 -march=native -fno-strict-aliasing -Wall -Wextra runner.c -lvulkan -lcrypto -o build/runner
for arch in v0 v1 v2 v3; do
  cargo-build-sbf --arch "$arch" --manifest-path Cargo.toml --sbf-out-dir "$PWD/build/$arch"
done
