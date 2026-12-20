#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
root=${TRJITT_ROOT:-$(realpath ../..)}
src=$(realpath "${FIREDANCER_DIR:?set FIREDANCER_DIR}")
# Firedancer writes generated files in its source tree. Use a private build copy.
mkdir -p target/fd
revision=$(git -C "$src" rev-parse HEAD)
if [[ -f target/fd/revision && $(cat target/fd/revision) != "$revision" ]]; then
  echo "Firedancer revision changed. Move target/fd aside before rebuilding." >&2
  exit 1
fi
if [[ ! -e target/fd/revision ]]; then
  cp -R "$src"/{src,config,Makefile,contrib,book} target/fd/
  echo "$revision" >target/fd/revision
fi
dest=target/fd/src/flamenco/runtime/tests
cp fd-block-producer/producer.c "$dest/"
cp "$root"/include/*.h "$dest/"
if ! grep -q 'make-unit-test,fd_producer,' "$dest/Local.mk"; then
  cat >>"$dest/Local.mk" <<'MK'

$(call make-unit-test,fd_producer,producer,fd_flamenco_test fd_flamenco fd_tango fd_ballet fd_util fd_disco,-Xlinker --wrap=fd_vm_exec_notrace -L$(TRJITT_LIB_DIR) -lleansvm_jit)
MK
fi
export TRJITT_LIB_DIR="${TRJITT_LIB_DIR:-$root/.lake/build/lib}"
make -C target/fd MACHINE=linux_clang_zen5 CC=clang-21 LD=clang-21 fd_producer
cp target/fd/build/linux/clang/zen5/*/unit-test/fd_producer target/fd-producer
