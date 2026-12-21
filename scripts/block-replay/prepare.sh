#!/usr/bin/env bash
# prepare.sh NEW_DIRECTORY SVM_REPOSITORY SBPF_REPOSITORY [PHASE_2_REVISION]
set -euo pipefail
dest=$1
svm=$2
sbpf=$3
here=$(cd "$(dirname "$0")" && pwd)
repo=$(git -C "$here" rev-parse --show-toplevel)
mkdir "$dest"
mkdir "$dest"/{trjitt,svm,sbpf,bench}
git -C "$repo" archive eec111a005aa4af0c0d73c5f8f936b8754ae92cb \
  Trjitt Arm Specs Tactics ZellicX86 waterfall waterfall.lean ffi include \
  lean-toolchain lake-manifest.json lakefile.lean | tar -C "$dest/trjitt" -xf -
git -C "$repo" archive 527662e558dc9c39d155ac2cca1cbf4d8034a706 \
  Trjitt/CAbiExports.lean Trjitt/EndToEnd.lean | tar -C "$dest/trjitt" -xf -
if [[ $# -ge 4 ]]; then
  mv "$dest/trjitt" "$dest/baseline"
  mkdir "$dest/trjitt"
  # Revisions before the waterfall library was dropped still need it to build.
  vendored=()
  if git -C "$repo" cat-file -e "$4:waterfall.lean" 2>/dev/null; then
    vendored=(waterfall waterfall.lean)
  fi
  git -C "$repo" archive "$4" Trjitt Trjitt.lean Arm Specs Tactics ZellicX86 \
    ${vendored[@]+"${vendored[@]}"} ffi include lean-toolchain lake-manifest.json lakefile.lean \
    | tar -C "$dest/trjitt" -xf -
fi
git -C "$svm" archive 1a8ed5433064b1c7fecd127926196cf77ac787d1 \
  Svm lakefile.toml lean-toolchain Main.lean | tar -C "$dest/svm" -xf -
git -C "$svm" archive a658c9d6991d0af796c07c9e81be125fd4681820 \
  Svm/Exec/TraceStats.lean Svm/Exec/Vm.lean Svm/Harness/TraceStatsRun.lean \
  | tar -C "$dest/svm" -xf -
git -C "$sbpf" archive 5aac2e1449db87fd45e1f9c661fd9da2d8548231 src Cargo.toml \
  | tar -C "$dest/sbpf" -xf -
cp "$here"/{Cargo.toml,Cargo.lock,*.rs,*.c,oracle.h,run.sh,build.sh,campaign.sh,*.py} "$dest/bench/"
(cd "$dest/svm" && python3 ../bench/instrument.py)
(cd "$dest/sbpf" && python3 ../bench/observe.py)
