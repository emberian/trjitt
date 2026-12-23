#!/usr/bin/env bash
# contestant.sh RACE NAME [host] : build this checkout's Agave 4.5 adapter as a contestant of rattlesnake's block race
#
#   RACE   research/block-race of a rattlesnake clone, after `BUILD=0 ./setup.sh agave trjitt` there
#   NAME   the program goes to RACE/bin/NAME, its sources to RACE/work/NAME
#   host   also apply agave-4.5-program-runtime.patch: Agave then clears only the stack and heap a program wrote
#
# The adapter is taken as it is. Added are the race's own clock (`prof.rs` of its Agave contestant, its module line
# and its two calls in `execute_program`), as in every other contestant.
set -euo pipefail
[ $# -ge 2 ] || { sed -n '/^# contestant.sh/,/^set /s/^# \{0,1\}//p' "$0" >&2; exit 1; }
RACE=$(cd "$1" && pwd); N=$2; HOST=${3:-}; A=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../adapters" && pwd)
W=$RACE/work; T=$W/$N; case $N in agave|trjitt|rattlesnake|src|target|'') echo "choose another name than $N" >&2; exit 1;; esac
[ -d "$W/trjitt/bank" ] && [ -d "$W/agave/patch/sbpf" ] || { echo "run BUILD=0 ./setup.sh agave trjitt in $RACE first" >&2; exit 1; }
rm -rf "${T:?}"; mkdir -p "$T/patch"; cp -r "$W/trjitt/bank" "$T/bank"; cp -r "$W/trjitt/patch/perf" "$W/trjitt/patch/sigt" "$T/patch/"
cp -r "$A/agave-4.5-sbpf-0.27" "$T/patch/sbpf"; cp "$W/agave/patch/sbpf/src/prof.rs" "$T/patch/sbpf/src/"
python3 -I - "$T/patch/sbpf/src" <<'P'
import pathlib, sys
src = pathlib.Path(sys.argv[1])
def once(name, old, new):
    text = (src / name).read_text()
    assert text.count(old) == 1, (name, old)
    (src / name).write_text(text.replace(old, new))
once('lib.rs', '#![deny(clippy::arithmetic_side_effects)]\n', '\n')
once('lib.rs', 'pub mod program;\n', 'pub mod prof;\npub mod program;\n')
entry = '        debug_assert!(Arc::ptr_eq(&self.loader, executable.get_loader()));\n'
once('vm.rs', entry, entry + '        let vm_timer = crate::prof::vm_begin();\n')
end = '        let due_insn_count = self.due_insn_count;\n        let context = self.context();\n'
once('vm.rs', end, '        crate::prof::vm_end(vm_timer);\n' + end)
P
if [ "$HOST" = host ]; then
  V=4.5.1; S=$(grep -A3 '^name = "solana-program-runtime"$' "$T/bank/Cargo.lock" | sed -n 's/^checksum = "\(.*\)"$/\1/p')
  C=$W/crates/solana-program-runtime-$V.crate; mkdir -p "$W/crates" "$T/patch/program-runtime"
  [ -f "$C" ] || curl -fsSL --retry 3 -o "$C" "https://static.crates.io/crates/solana-program-runtime/$(basename "$C")"
  echo "$S  $C" | sha256sum -c --quiet -
  tar -xzf "$C" -C "$T/patch/program-runtime" --strip-components=1
  patch -s -p1 -F0 -d "$T/patch/program-runtime" < "$A/agave-4.5-program-runtime.patch"
  echo 'solana-program-runtime = { path = "../patch/program-runtime" }' >> "$T/bank/Cargo.toml"
  # a crate from a path has neither source nor checksum in the lock file
  python3 -I - "$T/bank/Cargo.lock" <<'P'
import re, sys
text = open(sys.argv[1]).read()
new, n = re.subn(r'(name = "solana-program-runtime"\nversion = "4\.5\.1"\n)source = .*\nchecksum = .*\n', r'\1', text)
assert n == 1
open(sys.argv[1], 'w').write(new)
P
fi
if rustup run 1.100.1 rustc -V > /dev/null 2>&1; then export RUSTUP_TOOLCHAIN=1.100.1; fi # the race's compiler
(cd "$T/bank" && cargo build --release --locked --target-dir "$W/target" --features fastalloc)
mkdir -p "$RACE/bin"; cp "$W/target/release/ceiling-bank" "$RACE/bin/$N.new"; mv "$RACE/bin/$N.new" "$RACE/bin/$N"; echo "$RACE/bin/$N"
