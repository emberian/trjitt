#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
out=${OUT:-.lake/gpu}
mkdir -p "$out"
if [[ -n ${VULKAN_SDK:-} ]]; then
    export PATH="$VULKAN_SDK/bin:$PATH"
    export CPATH="$VULKAN_SDK/include:${CPATH:-}"
    export LIBRARY_PATH="$VULKAN_SDK/lib:${LIBRARY_PATH:-}"
fi
python3 gpu/emit_aot_shader.py "$out"
${CC:-cc} -std=c11 -Wall -Wextra -Werror -O3 gpu/trjitt_gpu_runner.c -lvulkan -o "$out/run"
for engine in naive masked; do
    glslc -O --target-env=vulkan1.2 "gpu/shaders/sbpf_simt_$engine.comp" -o "$out/$engine.spv"
done
for case in ${CASES:-market helper fee}; do
    glslc -O --target-env=vulkan1.2 -Igpu/shaders "$out/$case.comp" -o "$out/$case.spv"
    entry=0
    if [[ $case == helper ]]; then entry=777; fi
    for n in ${COUNTS:-65536 262144}; do
        "$out/run" "$case" "$n" "${SUBGROUP:-32}" "${REPS:-7}" "$out/$case.bin" "$entry" \
            "$out/$case.cases" "$out/naive.spv" "$out/masked.spv" "$out/$case.spv"
    done
done
if [[ ${VECTORS:-0} == 1 ]]; then
    for version in v0 v1 v2 v3; do
        "$out/run" "$version" 4096 "${SUBGROUP:-32}" 1 "$out/$version.bin" 0 \
            "$out/$version.cases" "$out/naive.spv" "$out/masked.spv"
    done
fi
