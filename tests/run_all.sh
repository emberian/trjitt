#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# tests/run_all.sh [NAME...]: build and run every test of this directory, or those named; from anywhere, after `lake build` (README, "Build and check").
#
# Each distinct name runs once. Unknown names reject the whole request before any test runs.
# One line a test: ok, RED or skip (including exit 77). Exit 1 on a RED, an unlisted test source,
# or, with NO_SKIP=1, any skip. Reusing TEST_OUT puts the next run in a fresh subdirectory.
#
# A time limit says something on a quiet machine only: the tests that have one report it, and enforce it with TRJITT_TEST_TIMING=1.
#
#   TEST_JOBS (4)  TEST_LIMIT (600 s a test)  TEST_OUT (a new directory; one log a test)  NO_SKIP (0)  LEAN_LIB_DIR (.lake/build/lib)
#   LEAN ("lake env lean")
#   ARM64_CC and ARM64_RUNNER (optional executables for cross-building and running the arm64_* tests)
# Recordings that are not in this repository; without them the tests that replay them are skipped:
#   TEST_ELF       programs by address, as gpu/elf_megakernel/capture.py writes them
#   TEST_FIXTURES  a directory of captured transactions, VENUE/*.bin (capture.py --transaction)
#   TEST_POOL      "SELL.bin BUY.bin": two of them on one PumpSwap pool
#   TEST_RUNS      a directory of recorded program runs (the format is in tests/keep_run_replay.c), for the replays of kinds
#   TEST_ENVELOPES "PROGRAM.so FILE.env...": recorded calls of one program (scripts/slot-spec-envelopes)
#     kind_facts_replay, slot_spec_conformance_recorded and slotspec_fission_tree_recorded
#   TEST_CLMM      a world of concentrated-liquidity transactions (scripts/block-replay/clmm_world.py)
#   TEST_RACE      the programs of scripts/complected-defi-race (fetch_programs.py), a directory of NAME.so
set -uo pipefail
cd "$(dirname "$0")/.."
LIB=${LEAN_LIB_DIR:-$PWD/.lake/build/lib}
export LEAN=${LEAN:-lake env lean}
read -ra LEANC <<< "$LEAN"
OS=$(uname); case $(uname -m) in x86_64|amd64) ARCH=x86;; *) ARCH=arm;; esac
so=so; [ "$OS" = Darwin ] && so=dylib
ENGINE="ffi/trjitt_simd_batch.c sim/trjitt_sim_engine.c"
FISSION="$(ls sim/pool_fission*.c | grep -v clmm | tr '\n' ' ') sim/trjitt_sim_engine.c"
FLAGS="-std=gnu17 -O2 -Wall -pthread -Iinclude -Isim -Iffi -Itests"

contains() {
  local key=$1 item; shift
  for item; do [[ $item == "$key" ]] && return 0; done
  return 1
}
NAMES=(); declare -a WHAT=() WHY=() SOURCES=()
add() {
  local f
  if contains "$1" "${NAMES[@]}"; then echo "duplicate test: $1"; exit 1; fi
  NAMES+=("$1"); WHY+=("$2"); shift 2; WHAT+=("$(printf '%q ' "$@")")
  # For c/l only the driver is a source. Its other arguments may be recording paths.
  case ${1:-} in
    run_c) SOURCES+=("$2.c");;
    tests/run_lean.sh) SOURCES+=("${2#tests/}");;
    *) for f; do case $f in tests/*) SOURCES+=("${f#tests/}");; esac; done;;
  esac
}
c() { local n=$1; shift; add "$n" "" run_c "$n" "$@"; }              # c NAME "more sources and flags" ARGUMENT...
l() { local n=$1; shift; add "$n" "" tests/run_lean.sh "tests/$n.lean" "$@"; }
# only CONDITION REASON {c|l|add} ...: register the source even when the test will skip.
only() {
  local cond=$1 why=$2 i=${#NAMES[@]}; shift 2
  "$@"
  if ! eval "$cond"; then WHY[i]=$why; fi
}
have_files() {
  local f
  for f; do [ -f "$f" ] && [ -r "$f" ] || return 1; done
}

object() { # a source file that several tests link is compiled once: prints the object, when it is there
  local o=$OUT/obj/${1//\//_}.o
  # shellcheck disable=SC2086
  if mkdir "$o.d" 2> /dev/null; then "${CC:-cc}" $FLAGS -c "$1" -o "$o.new" && mv "$o.new" "$o" || touch "$o.bad"; fi
  until [ -f "$o" ]; do [ -f "$o.bad" ] && { echo "$1 does not compile" >&2; return 1; }; sleep 0.1; done
  echo "$o"
}
run_c() { # NAME "more sources and flags" ARGUMENT...: runs in the repository root
  local n=$1 x link=() o; for x in $2; do case $x in *.c) object "$x" > /dev/null 2>&1 & esac; done; for x in $2; do case $x in *.c) o=$(object "$x") || return 1; link+=("$o");; *) link+=("$x");; esac; done; shift 2
  # shellcheck disable=SC2086
  "${CC:-cc}" $FLAGS "tests/$n.c" "${link[@]}" -L"$LIB" -lleansvm_jit -Wl,-rpath,"$LIB" -ldl -lm -o "$OUT/bin/$n.$BASHPID" && mv -f "$OUT/bin/$n.$BASHPID" "$OUT/bin/$n" && "$OUT/bin/$n" "$@"   # moved: another test may run the same program
}
fixtures() { printf '%s\n' "$TEST_FIXTURES"/*/*.bin; }

# The checker refuses a few of the recordings of these fixtures, which are then not kept. More than so many is a loss.
export PATHS_UNPROVED=${PATHS_UNPROVED:-2} CALLS_UNPROVED=${CALLS_UNPROVED:-2}
# Paths recorded anew and proved, then their certificates changed, then the roles of their accounts.
traces() {
  local certs=$OUT/certs; mkdir -p "$certs"; local f; mapfile -t f < <(fixtures)
  TRJITT_FISSION_CERT_DUMP=$certs run_c path_store_conformance "$FISSION" "$TEST_ELF" 8 "${f[@]}" &&
    PATHS_HOST=1 PATHS_NONCE=1 run_c path_store_conformance "$FISSION" "$TEST_ELF" 8 "$TEST_FIXTURES"/pumpswap/*.bin
}
shared_store() { # the store of a validator's tiles, with the memory they give it: paths of one structure must be joined there too
  PATHS_SHARED=1 PATHS_CODE_MIB=32 PATHS_JOINED=1 run_c path_store_conformance "$FISSION" "$TEST_ELF" 8 "$TEST_FIXTURES"/pumpswap/*.bin
}
stamped_paths() { # a host's versions of its accounts, in a store of its own and in one of several processes; and each answer of a stamp is checked
  local s OUT=$OUT/stamps FLAGS="$FLAGS -DFX_PRE_CHECK"; mkdir -p "$OUT/bin" "$OUT/obj"
  for s in 0 1; do PATHS_MEMO=4 PATHS_SHARED=$s PATHS_CODE_MIB=32 run_c path_store_conformance "$FISSION" "$TEST_ELF" 8 "$TEST_FIXTURES"/pumpswap/*.bin || return 1; done
}
certificates() { find "$OUT/certs" -name '*.cert' ! -name '*refused*' 2>/dev/null | sort; }
mutations() { local k; mapfile -t k < <(certificates); [ ${#k[@]} -gt 0 ] || { echo "no certificate was written"; return 1; }; run_c fission_cert_mutations "" 45 "${k[@]:0:40}"; }
roles() { local k f; mapfile -t k < <(certificates); mapfile -t f < <(fixtures); [ ${#k[@]} -gt 0 ] || { echo "no certificate was written"; return 1; }
  run_c account_roles_conformance "$FISSION" "$TEST_ELF" "${k[@]}" -- "${f[@]}"; }
all_traces() { traces && mutations && roles; }
divisions() { run_c exact_division_conformance "$FISSION" corpus/mainnet/raydium_cpmm.so 83839 && "$OUT/bin/exact_division_conformance" corpus/mainnet/jupiter_v6.so 263082; }  # where IntrinsicScan.lean finds them
clmm_vectors() { run_c pool_fission_clmm "" --emit "$OUT/clmm.txt" 1000 24 5 && $LEAN --run tests/ClmmVectors.lean "$OUT/clmm.txt"; }
avx512_bytes() {
  local t
  t=$("${LEANC[@]}" --print-prefix) || return 1
  tests/run_lean.sh tests/Avx512ByteParity.lean "$OUT/simd8.bin" &&
    "${CC:-cc}" $FLAGS -I"$t/include" -ffunction-sections -fdata-sections -Wl,--gc-sections \
      tests/avx512_byte_parity.c ffi/trjitt_ffi.c -o "$OUT/bin/avx512_byte_parity" &&
    "$OUT/bin/avx512_byte_parity" "$OUT/simd8.bin"
}
arm64_c() { # test arguments...: a standalone C test of ARM64 code, natively or through ARM64_CC and ARM64_RUNNER
  local t=$1; shift
  if [ -n "${ARM64_CC:-}" ] && [ -n "${ARM64_RUNNER:-}" ]; then
    "$ARM64_CC" -O2 -Iinclude "tests/$t.c" -o "$OUT/bin/$t" && "$ARM64_RUNNER" "$OUT/bin/$t" "$@"
  else run_c "$t" "" "$@"; fi
}
arm64_words() {
  $LEAN --run tests/Arm64ImageMem.lean "$OUT/plain.bin" "$OUT/fixed.bin" &&
    arm64_c arm64_image_mem "$OUT/plain.bin" && arm64_c arm64_image_mem "$OUT/fixed.bin" fixed
}
arm64_keys() { tests/run_lean.sh tests/Arm64Pubkey.lean "$OUT/pubkey.bin" && arm64_c arm64_pubkey "$OUT/pubkey.bin"; }
arm64_multiply() { tests/run_lean.sh tests/Arm64Multi3.lean "$OUT/multi3.bin" && arm64_c arm64_multi3 "$OUT/multi3.bin"; }
kind_memory() { local t; t=$("${LEANC[@]}" --print-prefix); run_c kind_memory "-DTRJITT_KIND_CHECK -I$t/include -L$t/lib/lean -lleanshared -lInit_shared -Wl,-rpath,$t/lib/lean"; }
bundle() { env -u LEAN_PATH scripts/package_runtime.sh "$OUT/bundle" "$LIB/libleansvm_jit.$so" &&
  "${CC:-cc}" -O2 -Wall -Wextra -Werror tests/runtime_bundle_churn.c -I"$OUT/bundle/include" -ldl -lpthread -o "$OUT/bin/churn" &&
    env -u LEAN_PATH -u LD_LIBRARY_PATH "$OUT/bin/churn" "$OUT/bundle/lib/libleansvm_jit.$so"; }
kernel_headers() { python3 scripts/kernel_c.py --check; }
block_leaders() { tests/run_lean.sh tests/BlockLeaders.lean "$OUT/leaders.bin" corpus/mainnet/{lean_proof_market,spl_token,raydium_cpmm}.so && run_c block_profile_icache "" "$OUT/leaders.bin"; }
early_rule() { $LEAN --run tests/EarlyKernel.lean "$OUT/early.txt" && run_c early_kernel "" "$OUT/early.txt"; }
skew_images() { # both targets' images of the lazy-read witness and of the meter cases, in Unicorn
  mkdir -p "$OUT/skew" && tests/run_lean.sh tests/SkewImage.lean "$OUT/skew" && tests/run_lean.sh tests/SkewMeter.lean "$OUT/skew" &&
    python3 tests/skew_image.py "$OUT/skew"
}
diff_fuzz() {
  run_c diff_fuzz_gate "-ftrivial-auto-var-init=zero -Werror=uninitialized -Wall -Wextra -Werror" --self-test-mutations &&
    "$OUT/bin/diff_fuzz_gate"
}

corpus='[ -f corpus/mainnet/spl_token.so ]'; nocorpus="no corpus/mainnet (scripts/fetch_mainnet_corpus.py)"
captured='[ -d "${TEST_ELF:-}" ] && [ -d "${TEST_FIXTURES:-}" ]'; nocaptured="needs TEST_ELF and TEST_FIXTURES"
oleans='[ -f "$LIB/lean/Trjitt.olean" ]'; nooleans="no compiled Lean library in $LIB/lean (lake build Trjitt)"
avx512='grep -qs avx512dq /proc/cpuinfo'
x86='[ $ARCH = x86 ]'; arm='[ $ARCH = arm ]'

# The compiler and the runtime of its code.
c cabi_conformance "-Wextra -Werror" --dlopen "$LIB/libleansvm_jit.$so"
only "$x86" "x86-64 only" c resume_leader "-Wextra -Werror"
c agave_edges ""
c block_order ""
c block_profile ffi/block_profile.c
only "$corpus && $oleans" "needs corpus/mainnet and the compiled Lean library" add block_profile_icache "" block_leaders
c cache_clock ""
c callee_saves ""
c cold_replay ""
c compile_callees ""
c compile_deep ""
c div64_stub "-ftrivial-auto-var-init=zero"
c wide_div_stub "-ftrivial-auto-var-init=zero"
only "$x86 && [ $OS = Linux ]" "requires x86-64 Linux stack tracking" c div_live "-ftrivial-auto-var-init=zero"
add diff_fuzz_gate "" diff_fuzz
only "$corpus" "$nocorpus" c exit_while_compiling ""
c ext_load_fast ""
c fast_mem ""
c mem_leaf ""
c fused_identity_latch ""
c image_mem ""
c inline_mem_ctx ""
c lazy_fragment_failure -rdynamic
c lazy_windows ""
c manual_frames ""
c overlap_cow ""
c own_stack ""
c prefix_alignment ""
c pubkey_deopt ""
c region_mem ""
c window_cow_alias ""
only "$x86" "x86-64 only" c x64_xmm_cow ""
only "$x86" "x86-64 only" c multi3_regs "-ftrivial-auto-var-init=zero"
only "$corpus" "$nocorpus" c zero_stall_tiering ""
tokens='have_files corpus/mainnet/{spl_token,spl_token_2022}.so'
only "$tokens" "needs both SPL Token programs in corpus/mainnet" c slot_spec_conformance ""
only "$tokens && have_files corpus/mainnet/{lean_proof_market,jupiter_v6}.so" \
  "needs both SPL Token programs, lean_proof_market and jupiter_v6 in corpus/mainnet" c slotspec_fission_tree ""
only "$corpus" "$nocorpus" c token_fast_path ""
arm_image=$arm
if [ -n "${ARM64_CC:-}" ] && [ -n "${ARM64_RUNNER:-}" ]; then arm_image=true; fi
only "$arm_image && $oleans" "needs ARM64 or ARM64_CC and ARM64_RUNNER, with the compiled Lean library" add arm64_image_mem "" arm64_words
only "$arm_image && $oleans" "needs ARM64 or ARM64_CC and ARM64_RUNNER, with the compiled Lean library" add arm64_pubkey "" arm64_keys
only "$arm_image && $oleans" "needs ARM64 or ARM64_CC and ARM64_RUNNER, with the compiled Lean library" add arm64_multi3 "" arm64_multiply
add runtime_bundle_churn "" bundle
only "$oleans" "$nooleans" add kernel_c "" kernel_headers
only "$oleans" "$nooleans" add early_kernel "" early_rule
add check_no_sins "" python3 scripts/check_no_sins.py
only "[ $OS = Linux ] && [ $ARCH = x86 ]" "needs x86-64 Linux" add code_buffer_copies "" bash tests/run_code_buffer_copies.sh "$LIB/libleansvm_jit.so"
# The simulation engine and the 8-lane code.
only "$corpus" "$nocorpus" c sim_engine_conformance "$ENGINE"
c sim_account_rules "$ENGINE"
only "[ $OS = Linux ]" "needs Linux" c filtered_host "$ENGINE"
c sim_deep_frames "$ENGINE"
c sim_engine_limits "$ENGINE"
c sim_program_store "$ENGINE"
only "$corpus && $x86" "$nocorpus, or not x86-64" c simd_batch_conformance ""
only "$x86 && [ $OS = Linux ] && [ -f \"$LIB/lean/Trjitt/Avx512WholeRunSound.olean\" ]" \
  "needs Linux x86-64 and Trjitt.Avx512WholeRunSound" add avx512_byte_parity "" avx512_bytes
only "$corpus && $avx512" "$nocorpus, or no AVX-512" c simd8_conformance ""
only "command -v llvm-mc-19 llvm-mc > /dev/null && $oleans" "no llvm-mc, or $nooleans" add avx512_encoder_llvm_mc "" python3 tests/avx512_encoder_llvm_mc.py --llvm-mc "$(command -v llvm-mc-19 || command -v llvm-mc)"
# Split execution, traces and kinds.
c pool_fission_clmm ""
only "$oleans" "$nooleans" add ClmmVectors "" clmm_vectors
c pool_fission_synthetic "$FISSION"
c complected_defi_slot "$FISSION -Wextra -Werror"
c path_stamp_words "$FISSION -Wextra -Werror"
only "$corpus" "$nocorpus" add exact_division_conformance "" divisions
add kind_memory "" kind_memory
c kind_behind "-Wextra -Werror" 200
# The router fixture is self-contained. To include Braid, run bash tests/loop_reentry.sh WINDOW braid_venues.so.
only '[ -f "$LIB/lean/Trjitt/Decompile/KindReentryStitch.olean" ] && command -v "${CC:-cc}" > /dev/null' \
  "needs Trjitt.Decompile.KindReentryStitch and a C compiler" add loop_reentry "" bash tests/loop_reentry.sh
only '[ -d "${TEST_ELF:-}" ] && [ -n "${TEST_POOL:-}" ]' "needs TEST_ELF and TEST_POOL" c pool_fission_conformance "$FISSION" "${TEST_ELF:-}" ${TEST_POOL:-}
only "$captured" "$nocaptured" add path_store_conformance "" all_traces      # with fission_cert_mutations and account_roles_conformance
only "$captured" "$nocaptured" add shared_path_store "" shared_store
only "$captured" "$nocaptured" add stamped_path_store "" stamped_paths
c path_take_conformance "$FISSION" --self-test
only "$captured" "$nocaptured" add path_take_captured "" run_c path_take_conformance "$FISSION" "${TEST_ELF:-}" 200 "${TEST_FIXTURES:-/none}"/*/*.bin
only "$captured" "$nocaptured" c call_path_conformance "$FISSION" "${TEST_ELF:-}" 2 "${TEST_FIXTURES:-/none}"/*/*.bin
only '[ -f "${TEST_CLMM:-}" ]' "needs TEST_CLMM" c clmm_batch_conformance "sim/pool_fission_clmm_batch.c sim/pool_fission_clmm.c sim/pool_fission_pda.c sim/trjitt_sim_engine.c" "${TEST_CLMM:-}" 256
for t in keep_run_replay kind_run_replay kind_live_replay kind_behind_replay; do
  only '[ -d "${TEST_ELF:-}" ] && [ -d "${TEST_RUNS:-}" ]' "needs TEST_ELF and TEST_RUNS" c $t "" "${TEST_ELF:-}" "${TEST_RUNS:-/none}"/*
done
# Preserve word splitting and globs. Only kind_facts_replay accepts the optional --must-hit.
# Both --recorded CLIs fall through to their default workloads without at least one envelope.
# shellcheck disable=SC2206
facts=( ${TEST_ENVELOPES:-} )
envelopes=("${facts[@]}")
if [[ ${facts[0]:-} == --must-hit ]]; then envelopes=("${facts[@]:1}"); fi
recorded='[ ${#envelopes[@]} -ge 2 ] && have_files "${envelopes[@]}"'
norecorded="needs TEST_ENVELOPES (readable PROGRAM.so FILE.env...)"
only "$recorded" "$norecorded" c kind_facts_replay "" "${facts[@]}"
for t in slot_spec_conformance slotspec_fission_tree; do
  only "$recorded" "$norecorded" add "${t}_recorded" "" run_c "$t" "" --recorded "${envelopes[@]}"
done
only "python3 -c 'import unicorn' 2> /dev/null && [ -f \"\$LIB/lean/Trjitt/Backend/SkewImageWitness.olean\" ]" \
  "needs the Python module unicorn and Trjitt.Backend.SkewImageWitness" add skew_image "" skew_images
# Lean tests, in Lean's interpreter.
only "$x86 && [ $OS = Linux ] && command -v objdump > /dev/null" "needs x86-64 Linux and objdump" add runtime_init "" lake env python3 tests/runtime_init.py "$LIB/libleansvm_jit.$so"
only "[ -x .lake/build/bin/trjitt-check-env ]" "no trjitt-check-env (lake build trjitt-check-env)" add check_env_audit "" lake env python3 tests/check_env_audit.py
for t in ByteFfi CpiBatchFission FissionWitness FrameEscape GuardEntries HostLayout KindBranch32 KindBytes KindUnequal LazyFrontend LcnfBackendBench PairSelection StructuredImp PathWindow SimdBatch Arm64Meter TapeStampReads X64Xmm; do only "$oleans" "$nooleans" l $t; done
only "$oleans" "$nooleans" l KindTrainingSentinel
only "$oleans" "$nooleans" l SlotSpecFastIntrinsics
only "[ -f \"\${TEST_RACE:-}/meteora_dlmm.so\" ] && $oleans" "needs TEST_RACE, or $nooleans" l X64FundedDivModRemShift "${TEST_RACE:-}"
only "$corpus && $oleans" "$nocorpus, or $nooleans" l IntrinsicScan corpus/mainnet/raydium_cpmm.so
only "$oleans && [ $OS = Linux ]" "needs Linux, with the compiled Lean library" add Arm64FundedIntrinsics "" bash tests/run-arm64-funded.sh
only "$oleans" "$nooleans" add Arm64SearchInterval "" "${LEANC[@]}" tests/Arm64SearchInterval.lean
only "$corpus && $oleans" "$nocorpus, or $nooleans" l ParallelEmit corpus/mainnet/spl_token.so
only "$corpus && $oleans" "$nocorpus, or $nooleans" l FullAgainstPasses corpus/mainnet/spl_token.so
only "$corpus && $oleans" "$nocorpus, or $nooleans" l TokenCertificate
only "$oleans" "$nooleans" add X64AllocatedDescriptor "" "${LEANC[@]}" tests/X64AllocatedDescriptor.lean
only "$corpus && $oleans" "$nocorpus, or $nooleans" l TokenMintBurnBytecode
only "$corpus && $oleans" "$nocorpus, or $nooleans" l TokenLifecycle
only "$corpus && $oleans" "$nocorpus, or $nooleans" l ClmmBytecodeCert
only "$corpus && $oleans" "$nocorpus, or $nooleans" l X64FundedUdiv128   # no argument: the divisions of raydium_cpmm.so and jupiter_v6.so
only "$oleans" "$nooleans" l KindForwardSelection
only "$oleans" "$nooleans" l MultiTargetCompiler
only "$oleans" "$nooleans" add X64WriteRows "" "${LEANC[@]}" tests/X64WriteRows.lean
only "$oleans" "$nooleans" l KindCalledCut
rv64='command -v "${QEMU_RISCV64:-qemu-riscv64-static}" > /dev/null && command -v "${CLANG:-clang-19}" > /dev/null && command -v ld.lld > /dev/null'
only "$rv64 && $oleans" "no qemu-riscv64-static, clang-19 or ld.lld, or $nooleans" add rv64_multitarget "" python3 tests/rv64_multitarget.py

# Custom commands name a shell function instead of a driver. Require the registration too.
for f in block_profile_icache.c diff_fuzz_gate.c arm64_image_mem.c arm64_multi3.c arm64_pubkey.c runtime_bundle_churn.c \
         early_kernel.c avx512_byte_parity.c ClmmVectors.lean exact_division_conformance.c kind_memory.c \
         path_store_conformance.c Arm64FundedIntrinsics.lean skew_image.py; do
  if contains "${f%.*}" "${NAMES[@]}"; then SOURCES+=("$f"); fi
done
# Helpers, standalone audits and benchmarks. Match whole filenames.
BELONGS=(
  SkewImage.lean SkewMeter.lean LoopReentry.lean loop_reentry_fixture.c loop_reentry_inputs.py
  run_all.sh run_lean.sh lean_ffi.c clmm_world.h elf_image.h div_bodies.h kind_host.h sim_test_util.h multi3_regs.h
  Arm64ExtIsaAudit.lean arm64_ext_isa_audit.c arm64_ext_isa_audit.sh run_ffi_extern_tcb_audit.sh ffi_extern_tcb_audit.c
  run_code_buffer_copies.sh code_buffer_copies.c
  Arm64ImageMem.lean Arm64Multi3.lean Arm64Pubkey.lean Avx512ByteParity.lean Avx512EncoderVectors.lean
  BlockLeaders.lean EarlyKernel.lean fission_cert_mutations.c account_roles_conformance.c
  mainnet_run_bench.c simd_batch.c kind_handover_bench.c
)
missing=0
for f in tests/*; do
  n=${f#tests/}
  if [ -d "$f" ]; then
    case $n in fixtures|conformance|__pycache__) continue;; esac
  else
    [ -f "$f" ] || continue
    case $n in
      *.c|*.h|*.cc|*.cpp|*.lean|*.py|*.sh|*.bash|*.bats|*.rs|*.pl|*.rb|*.zsh) ;;
      *) [ -x "$f" ] || { IFS= read -r -n 2 magic < "$f" && [ "$magic" = '#!' ]; } || continue;;
    esac
    contains "$n" "${SOURCES[@]}" "${BELONGS[@]}" && continue
  fi
  echo "RED  $f is in no test of tests/run_all.sh"; missing=1
done

unknown=0
for n; do
  if ! contains "$n" "${NAMES[@]}"; then printf 'no such test: %s\n' "$n"; unknown=1; fi
done
[ "$unknown" = 0 ] || exit 1
picked=()
for i in "${!NAMES[@]}"; do
  if [ $# = 0 ] || contains "${NAMES[$i]}" "$@"; then picked+=("$i"); fi
done
[ ${#picked[@]} -gt 0 ] || { echo "no such test: $*"; exit 1; }

# Claim a fresh status directory. Keep previous results and logs intact on reuse.
OUT=${TEST_OUT:-$(mktemp -d)} || exit 1
mkdir -p "$OUT" || exit 1
if [ -e "$OUT/results" ] || ! mkdir "$OUT/status" 2>/dev/null; then
  OUT=$(mktemp -d "$OUT/run.XXXXXXXX") || exit 1
  mkdir "$OUT/status" || exit 1
fi
mkdir -p "$OUT/bin" "$OUT/obj" || exit 1

one() { # index -> one line
  local i=$1 n=${NAMES[$1]} t0=$SECONDS rc
  [ -n "${WHY[$i]}" ] && { echo "skip $n: ${WHY[$i]}"; return; }
  set -m   # the test and its watchdog are process groups of their own, so a limit takes the children too
  ( set +m; eval "${WHAT[$i]}" ) > "$OUT/$n.log" 2>&1 &
  local pid=$!; ( sleep "${TEST_LIMIT:-600}"; echo "over the limit of ${TEST_LIMIT:-600} s" >> "$OUT/$n.log"; kill -- -"$pid" ) > /dev/null 2>&1 & local dog=$!
  trap 'kill -- -$pid -$dog 2> /dev/null; exit 1' TERM INT HUP
  wait $pid; rc=$?; kill -- -$dog 2> /dev/null
  local last
  last=$(tail -n 1 "$OUT/$n.log" | cut -c1-140)
  case $rc in
    0)  echo "ok   $n $((SECONDS - t0)) s | $last";;
    77) echo "skip $n: rc=77 | $last";;
    *)  echo "RED  $n rc=$rc $((SECONDS - t0)) s | $last | $OUT/$n.log";;
  esac
}
trap 'kill $(jobs -p) 2> /dev/null; wait; echo "stopped; logs in $OUT"; exit 1' TERM INT HUP
for i in "${picked[@]}"; do
  while [ "$(jobs -rp | wc -l)" -ge "${TEST_JOBS:-4}" ]; do sleep 0.2; done
  one "$i" > "$OUT/status/${NAMES[$i]}" &
done
wait
# Check the identity and cardinality of every result, even if a worker printed nothing.
ok=0 red=0 skip=0
for i in "${picked[@]}"; do
  n=${NAMES[$i]}
  lines=()
  while IFS= read -r line; do lines+=("$line"); done < "$OUT/status/$n"
  case "${#lines[@]}:${lines[0]-}" in
    "1:ok   $n "*) ok=$((ok + 1));;
    "1:skip $n: "*) skip=$((skip + 1));;
    "1:RED  $n "*) red=$((red + 1));;
    *) red=$((red + 1)); echo "RED  $n expected one result, see $OUT/status/$n"; continue;;
  esac
  printf '%s\n' "${lines[0]}"
done > "$OUT/results" || exit 1
sort "$OUT/results" || exit 1
echo "$ok ok, $red red, $skip skipped; logs in $OUT"
[ "$red" = 0 ] && [ $missing = 0 ] && { [ "${NO_SKIP:-0}" = 0 ] || [ "$skip" = 0 ]; }
