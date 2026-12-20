#!/bin/bash
# Run from a new dedicated directory. The three source trees stay read-only.
set -euo pipefail
: "${FIREDANCER_DIR:?}" "${TRJITT_ROOT:?}"
wrap=()
if [[ -n "${BUILD_WRAPPER:-}" ]]; then wrap=("$BUILD_WRAPPER"); fi
test ! -e fd && test ! -e compiler || exit 1
cp -R "$TRJITT_ROOT/scripts/solcap-block-bench/." .
mkdir validator-bench compiler
cp "$TRJITT_ROOT"/scripts/validator-bench/{prepare_sbpf.py,trjitt_023.rs} validator-bench/
cp -R "$TRJITT_ROOT/include" .
git -C "$TRJITT_ROOT" archive HEAD | tar xf - -C compiler
if [[ -d "$TRJITT_ROOT/.lake" ]];then
  cp -R "$TRJITT_ROOT/.lake" compiler/
fi
(
  cd compiler
  "${wrap[@]}" lake build libleansvm_jit >../lean.log 2>&1
  cp .lake/build/lib/libleansvm_jit.so ..
)
cp -R "$FIREDANCER_DIR" fd
"${wrap[@]}" make -C fd MACHINE=linux_clang_zen5 CC=clang-21 OBJDIR="$PWD/fd-build-stock" VERBOSE=1 libfd_exec_sol_compat.so >build.log 2>&1
"${wrap[@]}" python3 relink.py jit
bash stage.sh
"${wrap[@]}" cargo build --locked --release
