#!/bin/bash
# Run in a private directory with the exported .sched files.
set -euo pipefail
: "${VK_DRIVER_FILES:?}" "${GPU_SRC:?}"
wrap=()
if [[ -n "${BUILD_WRAPPER:-}" ]]; then wrap=("$BUILD_WRAPPER"); fi
exec_wrap=()
if [[ -n "${EXEC_WRAPPER:-}" ]]; then exec_wrap=("$EXEC_WRAPPER"); fi
"${wrap[@]}" glslangValidator -V --target-env vulkan1.3 schedule.comp -o schedule.spv
"${wrap[@]}" gcc -I"$GPU_SRC" -O3 schedule.c -lvulkan -o schedule
uptime
"${exec_wrap[@]}" ./schedule schedule.spv 482653434.sched
"${exec_wrap[@]}" ./schedule schedule.spv 482658{242..257}.sched
