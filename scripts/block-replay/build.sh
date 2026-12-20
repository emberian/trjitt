#!/usr/bin/env bash
# Run in the prepared bench directory.
set -euo pipefail
if [[ ${1-} == --firedancer ]]; then
  export FIREDANCER_DIR="$(realpath "$2")"
  shift 2
fi
exec cargo build --frozen --release "$@"
