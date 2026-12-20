#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${VULKAN_SDK:?Set VULKAN_SDK to a Vulkan 1.3 SDK root}"
export PATH="$VULKAN_SDK/bin:$PATH" LD_LIBRARY_PATH="$VULKAN_SDK/lib:${LD_LIBRARY_PATH:-}"
export VK_DRIVER_FILES="${VK_DRIVER_FILES:-/usr/share/vulkan/icd.d/radeon_icd.x86_64.json}"
elf=${TOKEN_ELF:-../../corpus/mainnet/spl_token.so}
echo "8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697  $elf" | sha256sum -c -
out=${MEGAKERNEL_BUILD_DIR:-$(mktemp -d)}
if [[ -z ${MEGAKERNEL_BUILD_DIR:-} ]]; then
  trap 'rm -f "$out"/{grid,host,runner}; rmdir "$out"' EXIT
else
  mkdir -p "$out"
fi
compile() {
  glslc --target-env=vulkan1.2 "${@:3}" "$1" -o "$out/$2"
  spirv-val --target-env vulkan1.2 "$out/$2"
}
case "${1:-}" in
  --prod-suite) compile_prod=1 ;;
  "") compile_prod=0 ;;
  *) echo "usage: $0 [--prod-suite]" >&2; exit 2 ;;
esac
if ((compile_prod)); then
  compile block_megakernel.comp grid -DPROD=1
else
  compile block_megakernel.comp grid
  compile host_barriers_baseline.comp host
fi
cc -O3 -std=c11 -Wall -Wextra -I"$VULKAN_SDK/include" megakernel_runner.c \
  -L"$VULKAN_SDK/lib" -lvulkan -lcrypto -o "$out/runner"
if [[ -z ${MEGAKERNEL_BUILD_DIR:-} ]]; then
  "$out/runner" "$elf" "$out/grid" "$out/host" "${REPS:-11}" "$@"
fi
