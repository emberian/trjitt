#!/usr/bin/env bash
# Build the fast-lane harness against the release-pinned solana-sbpf 0.23.0
# adapter, so LiteSVM 0.18.3 (Agave 4.3.2) executes programs through trjitt.
#
#   SBPF_ADAPTER  patched solana-sbpf crate (default: adapters/agave-4.3-sbpf-0.23)
#   HOST_PATCH=0  leave solana-program-runtime as published: every VM run then
#                 clears 512 KiB of stack and 256 KiB of heap, however little it used
#   CARGO         cargo command, e.g. "cargo zigbuild --target x86_64-unknown-linux-gnu.2.38"
#   CARGO_TARGET_DIR  as usual (default: ./target)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ADAPTER="${SBPF_ADAPTER:-$HERE/../../adapters/agave-4.3-sbpf-0.23}"
PATCH="$HERE/../../adapters/agave-4.3-program-runtime.patch"
[[ -f "$ADAPTER/src/trjitt_jit.rs" ]] || { echo "no trjitt adapter at $ADAPTER" >&2; exit 1; }
ln -sfn "$(cd "$ADAPTER" && pwd)" "$HERE/.sbpf-0.23.0"
cd "$HERE"

# The published crate, by the checksum crates.io lists for it, in a directory per variant.
CRATE=solana-program-runtime-4.3.2
SHA=88c8bc45f8c07f5eb88dd0621e1ec4541accfaa33c0bdf03de40082e88ee5f49
VARIANT=patched; [[ "${HOST_PATCH:-1}" == 0 ]] && VARIANT=published
DIR=".$CRATE-$VARIANT"
if [[ ! -d "$DIR" ]]; then
  WORK="$(mktemp -d "$HERE/.unpack.XXXXXX")"
  curl -sSfL -o "$WORK/crate" "https://static.crates.io/crates/solana-program-runtime/$CRATE.crate"
  [[ "$( (sha256sum "$WORK/crate" 2>/dev/null || shasum -a 256 "$WORK/crate") | cut -d' ' -f1)" == "$SHA" ]] ||
    { echo "$CRATE.crate: wrong checksum" >&2; exit 1; }
  tar -xzf "$WORK/crate" -C "$WORK"
  [[ $VARIANT == published ]] || patch -s -p1 -d "$WORK/$CRATE" < "$PATCH"
  mv "$WORK/$CRATE" "$DIR"
  rm "$WORK/crate" && rmdir "$WORK"
fi
ln -sfn "$DIR" .program-runtime-4.3.2

${CARGO:-cargo build} --release --bin fastlane 2>&1 | tee "${BUILD_LOG:-build.log}" | tail -n 30
