#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export VK_DRIVER_FILES=${VK_DRIVER_FILES:-/usr/share/vulkan/icd.d/radeon_icd.x86_64.json}
router=${ROUTER_ELF:-../../scripts/validator-bench/target/sbf/cpi_router.so}
launch=()
if [[ -n ${RUN_WRAPPER:-} ]]; then launch=("$RUN_WRAPPER"); fi
run() {
    echo "shader=$1 bucket=$2 n=$3 blocks=$4 test=$5"
    "${launch[@]}" build/runner "build/vm$1.spv" "$router" "${@:2}"
}
for m in 0 1; do run "$m" "$m" 1 1 3; done
for m in 0 1; do
    run "$m" "$m" 1000 20 0
    run "$m" "$m" 1000 20 1
    for n in 4096 16384; do
        run "$m" "$m" "$n" 5 0
        run "$m" "$m" "$n" 11 2
    done
done
for n in 256 512 1024 2048; do run 1 1 "$n" 11 2; done
run 0 1 1000 20 0
run 0 1 16384 11 2
CHECK_MULTI3=1 run watch 1 1000 20 0
FIRST_TOUCH=1 CPI_1000=1 run 1 1 1000 20 0
