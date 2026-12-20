#!/bin/bash
# Run from a new dedicated directory. The three source trees stay read-only.
set -euo pipefail
: "${FIREDANCER_DIR:?}" "${TRJITT_ROOT:?}" "${SWARM_SLOT:?}"
export SWARM_MEM_MAX=24G
test ! -e fd && test ! -e compiler || exit 1
cp -R "$TRJITT_ROOT/scripts/solcap-block-bench/." .
mkdir validator-bench compiler
cp "$TRJITT_ROOT"/scripts/validator-bench/{prepare_sbpf.py,trjitt_023.rs} validator-bench/
cp -R "$TRJITT_ROOT/include" .
git -C "$TRJITT_ROOT" archive 6ae5f6a | tar xf - -C compiler
if [[ -d "$TRJITT_ROOT/.lake" ]];then
  cp -R "$TRJITT_ROOT/.lake" compiler/
fi
(
  cd compiler
  python3 ../growth.py
  "$SWARM_SLOT" lake build libleansvm_jit >../lean.log 2>&1
  cp .lake/build/lib/libleansvm_jit.so ..
)
cp -R "$FIREDANCER_DIR" fd
"$SWARM_SLOT" make -C fd MACHINE=linux_clang_zen5 CC=clang-21 OBJDIR="$PWD/fd-build-stock" VERBOSE=1 libfd_exec_sol_compat.so >build.log 2>&1
"$SWARM_SLOT" python3 relink.py jit
bash stage.sh
"$SWARM_SLOT" cargo build --locked --release
