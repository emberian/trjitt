#!/bin/bash
# Run in a private directory with the exported .sched files.
set -euo pipefail
: "${VK_DRIVER_FILES:?}" "${SWARM_SLOT:?}" "${SWARM_BUILD:?}" "${GPU_SRC:?}"
export SWARM_MEM_MAX=24G
"$SWARM_SLOT" glslangValidator -V --target-env vulkan1.3 schedule.comp -o schedule.spv
"$SWARM_SLOT" gcc -I"$GPU_SRC" -O3 schedule.c -lvulkan -o schedule
uptime
"$SWARM_BUILD" ./schedule schedule.spv 482653434.sched
"$SWARM_BUILD" ./schedule schedule.spv 482658{242..257}.sched
