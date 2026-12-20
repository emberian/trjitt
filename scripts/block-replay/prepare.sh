#!/usr/bin/env bash
# prepare.sh NEW_DIRECTORY SVM_REPOSITORY SBPF_REPOSITORY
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
git -C "$svm" archive 1a8ed5433064b1c7fecd127926196cf77ac787d1 \
  Svm lakefile.toml lean-toolchain Main.lean | tar -C "$dest/svm" -xf -
git -C "$svm" archive a658c9d6991d0af796c07c9e81be125fd4681820 \
  Svm/Exec/TraceStats.lean Svm/Exec/Vm.lean Svm/Harness/TraceStatsRun.lean \
  | tar -C "$dest/svm" -xf -
git -C "$sbpf" archive 5aac2e1449db87fd45e1f9c661fd9da2d8548231 src Cargo.toml \
  | tar -C "$dest/sbpf" -xf -
cp "$here"/{Cargo.toml,Cargo.lock,*.rs,host.c,run.sh,*.py} "$dest/bench/"
(cd "$dest/svm" && python3 ../bench/instrument.py)
(cd "$dest/sbpf" && python3 ../bench/observe.py)
