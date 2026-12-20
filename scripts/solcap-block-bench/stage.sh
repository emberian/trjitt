#!/bin/bash
# Run in a dedicated build directory containing a copy of this directory
# and validator-bench/{prepare_sbpf.py,trjitt_023.rs}.
set -eu
test ! -e validator-bench/.sbpf-0.23.0
(cd validator-bench && python3 -c 'import prepare_sbpf as p; p.stage_base(None); p.patch_sbpf()')
test ! -e lite
cp -r "${CARGO_HOME:-$HOME/.cargo}"/registry/src/*/litesvm-0.18.3 lite
chmod -R u+w lite
sed -i 's/^    fn sanitize_transaction(/    pub fn sanitize_transaction(/' lite/src/lib.rs
sed -i '/pub(crate) struct ExecutionResult {/,/^}/s/pub(crate)/pub/g' lite/src/types.rs
echo 'include!("../../batch.rs");' >> lite/src/lib.rs
