# External Collaborators & Integration Guide (`trjitt`)

This guide documents the stable C-ABI, Rust host-VM, and CLI integration surfaces of **`trjitt`** (*trustless jit for toly*), its build and mechanical verification gates, what is **already 100% kernel-proved** today, and the **open proof & engineering roadmap** for collaborators. For measured Agave & Firedancer multiplier tables, preset selection recipes, and post-VM bottleneck analysis, see **[docs/drop-in-performance-multiplier.md](docs/drop-in-performance-multiplier.md)**.

---

## 1. Build Targets & Mechanical Verification Gates

Requires Lean **`v4.37.0-rc2`** (`elan` picks this up automatically from `lean-toolchain`):

```bash
# Build the verified Lean library, drop-in shared library, and CLI executable:
lake build Trjitt libleansvm_jit trjitt

# Produced artifacts:
#   .lake/build/lib/libleansvm_jit.so     (Linux ELF64)
#   .lake/build/lib/libleansvm_jit.dylib  (macOS arm64)
#   .lake/build/bin/trjitt                (CLI runner, differential fuzzer & ISA co-simulator)

# Run mechanical proof-purity, representation, and FBIP performance gates:
python3 scripts/check_no_sins.py
python3 scripts/check_lean_perf.py

# Run 10/10 C-ABI conformance tests (links against libleansvm_jit + dlopen check):
cc tests/cabi_conformance.c -Iinclude -L.lake/build/lib -lleansvm_jit -ldl \
   -Wl,-rpath,"$PWD/.lake/build/lib" -O3 -Wall -Wextra -Werror -o /tmp/cabi_conformance
/tmp/cabi_conformance --dlopen "$PWD/.lake/build/lib/libleansvm_jit.so"

# Co-simulate formal LNSym (ARMv8-A) & ZellicX86 (x86-64) ISA semantics against live silicon:
.lake/build/bin/trjitt test-semantics

# Run 5,000+ randomized v0..v3 differential fuzz programs (10 families, 3-way vs native silicon):
.lake/build/bin/trjitt fuzz 5000
```

> **Linux `dlopen` Note:** `lakefile.lean` links `libleansvm_jit.so` with `-Wl,--no-as-needed -lleanshared` and an embedded Lean toolchain `rpath`, so `dlopen(..., RTLD_NOW)` works out of the box from Rust (`libloading`), Python (`ctypes`), or C without preloading `libleanshared.so`.

---

## 2. Integration Surfaces

`trjitt` exposes three complementary integration surfaces backed by the same single-source Lean 4 pipeline (`Trjitt/CAbiExports.lean`).

### Surface A: `solana-sbpf` / Host VM Embedding (`include/trjitt_host.h`)

Designed for production SVM hosts (`solana-sbpf`, Agave, validator replay harnesses) that manage their own memory mappings, copy-on-write (`direct_mapping`) account slices, and host syscall tables:

1. **Compile once (`trjitt_host_compile_with_registries`):**
   - Accepts raw sBPF `v0..v3` `.text` bytes, `entry_pc`, `sbpf_ver` (`0..3`), `TrjittHostConfig` (`text_vaddr`, `max_call_depth`, `stack_frame_size`, `enable_stack_frame_gaps`, `flags`), and flat `v0..v2` loader syscall + internal function registry arrays.
   - Resolves legacy `v0..v2` dual-registry `CALL_IMM` targets inside verified Lean (`Trjitt.LegacyRegistry.resolveLegacyCalls`), runs single-pass sBPF verification (`Trjitt.Sbpf.verifyProgramWithConfig`), optimizes over `PackedIr` (`Trjitt.Ir.FusedPipeline.optimizePackedFusedFull`), emits host-native `x86-64` or `ARMv8-A` machine code, and installs it into an isolated `PROT_READ | PROT_EXEC` (`W^X`) mapping.
2. **Execute many (`trjitt_host_exec` over `TrjittNativeCtx`, `0x118` = 280 bytes):**
   - Zero per-call hashing, locking, or `mmap`/`mprotect` syscalls on warm execution.
   - Supports **5 flat 4 GiB regions** (`rodata` at `0x1_0000_0000` or `0x0` in `v3`, `stack` at `0x2_0000_0000`, `heap` at `0x3_0000_0000`, `input` at `0x4_0000_0000`) with separate read (`*_ptr`/`*_len`) and write (`*_wptr`/`*_wlen`) views, indexed in $O(1)$ via stack-resident `[roTbl, wrTbl]` lookup tables.
   - **Multi-region `direct_mapping` & Copy-on-Write (`ext_regions_ptr` / `ext_regions_count`):**
     - Pass subregions sorted in ascending order of `vm_addr` (`TrjittExtRegion`, 32 bytes/entry).
     - Guards and slow-path translation helpers resolve extended regions via branchless `CMOV` $O(\log R)$ binary search and cache the resolved host pointer across guarded memory slices.
     - Regions marked `TRJITT_EXT_REGION_COW` (`1 << 1`) without `TRJITT_EXT_REGION_WRITABLE` (`1 << 0`) invoke `ctx->syscall_trampoline(ctx)` on the first store with `ctx->fault_kind = TRJITT_FAULT_STORE_AV (2)`, `ctx->fault_vaddr`, `ctx->fault_len`, and exact `ctx->cu`. When the host upgrades the region and returns `ctx->exit_code == 0`, `trjitt` refreshes its cached region tables and retries the store seamlessly.
3. **"Verify Your Code, Test Your Semantics" Dual Mode (`TRJITT_HOST_FLAG_EXEC_SEMANTICS`):**
   - Setting `TRJITT_HOST_FLAG_EXEC_SEMANTICS` in `TrjittHostConfig.flags` (e.g. `SBPF_JIT_BACKEND=trjitt-sem` vs `SBPF_JIT_BACKEND=trjitt` in `solana-sbpf`) runs the **exact same `TrjittNativeCtx` and host `syscall_trampoline` callbacks directly through Lean's formal `Trjitt.Sbpf.runFuel` operational semantics** (`Trjitt/ExecSemHost.lean`), letting the entire upstream `solana-sbpf` test suite (`442/442` tests) validate the formal specification alongside the native JIT.

### Surface B: `LiteSVM` / `lean-svm-jit` Drop-In Shared Library (`include/lean_svm_jit.h`)

Binary-compatible drop-in C ABI exporting all 10 `lean_svm_jit_*` and `litesvm_*` symbols over `LeanSvmJitContext` (`0xCC0` = 3,264 bytes):

- One-shot & block APIs: `lean_svm_jit_abi_version`, `lean_svm_jit_parse_elf`, `lean_svm_jit_verify_sbpf`, `lean_svm_jit_compile_block`, `lean_svm_jit_exec_native`, `lean_svm_jit_run_elf`.
- Pre-compiled handle APIs ($O(1)$ warm execution): `lean_svm_jit_compile_program`, `lean_svm_jit_exec_program`, `lean_svm_jit_free_program`.
- Arena-backed `LiteSVM` instance APIs: `litesvm_new`, `litesvm_context`, `litesvm_execute_elf`, `litesvm_free`.

### Surface C: CLI Differential Replay & Benchmarking (`lake exe trjitt`)

For differential transaction replay harnesses (such as `Lean-Client/lean-proofs` CI):

```bash
.lake/build/bin/trjitt run-elf <program.so> \
  --input-file <pre_accounts.bin> \
  --output-file <post_accounts.bin> \
  --cu 200000 \
  --iters 1
```

- `--input-file <path>` loads the serialized Solana input buffer at `0x4_0000_0000`.
- `--output-file <path>` writes the verified native JIT's post-execution serialized input buffer directly to `<path>` (after asserting bit-exact agreement with `Trjitt.Sbpf.runFuel`), enabling byte-for-byte SHA-256 comparison against `LiteSVM` or Agave with zero source patching.
- stdout preserves stable summary lines (`ref-eval : exitCode=...`, `native   : exitCode=...`, and `bit-exact vs ref PASS`) for existing replay parsers.

---

## 3. Mechanized Proof Map: What Is Proved Today

Every theorem in `Trjitt/` (`95` Lean files, `143,607` LoC, `3,828` kernel-checked theorems, `1,432` `#trjitt_verify_axioms` gates) restricts transitive axioms strictly to Lean's three standard foundational axioms `[propext, Classical.choice, Quot.sound]`. `scripts/check_no_sins.py` mechanically bans `sorry`, custom `axiom`, `bv_decide`, `native_decide`, `Lean.ofReduceBool`, boxed `Array (Option ...)` IR/backend tables, and runtime translation validators (`0` runtime fallback validators).

| Compiler Layer | Status | Mechanized Guarantees in `.olean`s Today |
|---|---|---|
| **1. sBPF `v0..v3` Spec, ELF64 Loader & Legacy Registries** | **100% Proved** | `Trjitt/Sbpf.lean`, `Trjitt/SbpfSem.lean`, `Trjitt/ElfReloc.lean`, `Trjitt/LegacyRegistry.lean`, `Trjitt/ExecSemHost.lean` — Agave-conformant `v0..v3` decoder/verifier, fuel-indexed semantics (`Sbpf.runFuel`), ELF64 relocations, and `v0..v2` registry resolution. Validated directly by `442/442` `solana-sbpf` tests under `SBPF_JIT_BACKEND=trjitt-sem`. |
| **2. 16-Byte Unboxed `PackedIr` & Single-Pass Frontend** | **100% Proved** | `Trjitt/Ir/PackedIr.lean`, `Trjitt/Ir/PackedSem.lean`, `Trjitt/Ir/FastFrontend.lean`, `Trjitt/FastByteSlab.lean` — `@[csimp]` 1-instruction C `ldr`/`str` byte-slab primitives proved equal to pure Lean, `verifyRawToPackedFast = verifyRawToPacked`, and universal `∀ prog sys fuel vm` `runPackedIrFuel_lift_eq_sbpf` equivalence. |
| **3. Fused Middle-End Optimizer & 19 Superinstructions** | **100% Proved** | `Trjitt/Ir/FusedPipeline.lean`, `Trjitt/Ir/Passes.lean`, `Trjitt/Ir/DomWindowHoist.lean`, `Trjitt/Ir/DeadStoreAndCopyDce.lean`, `Trjitt/Ir/FastLiveness.lean`, `Trjitt/Ir/SymbolicMacroRule.lean`, `Trjitt/Ir/MacroRules.lean` — Universal `∀ prog` `OutcomeObsEq` soundness for the entire production optimizer `optimizePackedFusedFull` (4-way Mealy-transducer fusion `copyProp ⊗ affineOrigins ⊗ spillForward ⊗ redFrameStoreElim` with diamond `meet`, `r10` frame & dual-window RCE, dominator window hoisting, sparse-worklist `LVar` liveness DCE, and all 19 certified `MacroKind`s + `.fusedCmpBranch`). |
| **4. Quantitative `SolanaM` LCNF & Surface CIC Frontend** | **100% Proved** | `Trjitt/Lcnf/*` — Universal `∀ prog` QTT `.zero` erasure, `.one` linear `GuestMem` conservation, `ParallelMoves`, and `compileLcnfToSbpf_sound`. |
| **5. Target-Independent `MachPlan`, `CodeSep`, `IndexedWinGuard` & `TargetCfgSim`** | **100% Proved** | `Trjitt/Backend/MachPlan.lean`, `Trjitt/Backend/ColdOp.lean`, `Trjitt/Backend/IndexedWinGuard.lean`, `Trjitt/Backend/CodeSep.lean`, `Trjitt/Backend/TargetCfgSim.lean` — `buildMachPlan_wf`, `ColdOp64` alignment & prefix preservation, 5-region $O(1)$ indexed window guard specs, persistent separation-logic `CodeSliceAt`/`Arm64WordsAt`/`X64BytesAt`, production `applyArm64Fixups` & `finalizeX64CodeBuf` `rel8`/`rel32` relaxation linker theorems, and the `MachPlanTargetSimSpec → PackedSegmentSimSpec` whole-CFG induction combinator. |
| **6. Per-Op & Per-Macro Native Machine Specs (`LNSym` & `ZellicX86`)** | **100% Proved** | `Trjitt/Backend/Arm64{ProofBase,ExtStepper,IsaLemmas,CoreSpecs,MacroProofs}.lean` & `Trjitt/Backend/X64{ProofBase,IsaLemmas,ConstDivProofs,MacroProofs,CondMacroProofs,MemCallProofs}.lean` — Direct single-source encoder + multi-step `LNSym` (`stepi_arm64_ext`) and `ZellicX86` (all `QuietOracle`s) proofs for ALU, `ConstDiv`, fast-frame/fast-window accesses, RSB `CALL`/`RET`, branches, and macros. |
| **7. Top-Level `CAbiExports` → `EndToEnd` Composition** | **Proved Parametric** | `Trjitt/CAbiExports.lean`, `Trjitt/EndToEnd.lean`, `Trjitt/CostedIsa.lean` — Proves `CAbiExports.compileCodeWithRegistriesCAbi` and `compileElfCAbi` end-to-end against `Sbpf.runFuel` parameterized over any `[VerifiedTarget Arch MState packedSemantics]`, plus `W^X` & ARMv8 I-cache safety laws. |
| **8. Domain Proof Automation & Vendored `waterfall`** | **100% Built** | `Trjitt/Tactics/{StepWp,FrameSpec,ProofAuto,AutoCong,Waterfall}.lean` + `waterfall/` (Apache-2.0) — Ready-to-use `trjitt_invert_step`, `trjitt_mono_bfs`, `trjitt_wp_run`, `trjitt_congr`, `@[trjitt_autocong]`, and `trjitt_waterfall` tactics. |

---

## 4. Open Proof & Engineering Roadmap (Great Places to Contribute!)

The following work is intentionally left open as well-scoped collaborator milestones — every underlying leaf proof, linker theorem, and proof-automation engine is already `.olean`-sealed:

1. **Whole-Binary `VerifiedTarget` Instance for ARMv8-A (`Trjitt/Backend/Arm64Proofs.lean`):**
   - Instantiate `VerifiedTarget Arm64Arch ArmState packedSemantics` for `Arm64Emit.compileArm64` by filling the 12 fields of `TargetCfgSim.MachPlanTargetSimSpec` using `CodeSep.Arm64WordsAt`, `Arm64Emit.emitSlice_words_eq_measure`, `IndexedWinGuard`, `Arm64CoreSpecs`, and `Arm64MacroProofs`.
   - Bind `entryRel` concretely to `CodeBuf.LoadedArm64 ms0 base (compileArm64 ir plan).code` and `haltRel` concretely to `(ctx.exit_code, ctx.cu_remaining, ctx.halt_pc, ctx.regs[0], guestMem)`, plus a concrete `∃ ms0` realizability witness.
2. **Whole-Binary `VerifiedTarget` Instance for x86-64 (`Trjitt/Backend/X64Proofs.lean`):**
   - Instantiate `VerifiedTarget X64Arch ZellicX86.State packedSemantics` for `X64Emit.compileX64` across all `QuietOracle`s via `TargetCfgSim.MachPlanTargetSimSpec`, `CodeSep.finalizeX64CodeBuf_*_x64BytesAt`, `IndexedWinGuard`, and `X64{ProofBase,ConstDiv,Macro,CondMacro,MemCall}Proofs`.
   - Close the concrete `CodeBuf.LoadedX64` + `∃ ms0` realizability witness.
3. **Unparameterized Concrete C-ABI Top-Level Corollaries (`Trjitt/EndToEnd.lean`):**
   - Once #1 and #2 land, specialize `cabi_compileCodeWithRegistriesCAbi_verifiedTarget_e2e_sound` and `cabi_compileElfCAbi_verifiedTarget_e2e_sound` onto the concrete `Arm64Arch` and `X64Arch` instances (eliminating the `[VerifiedTarget ...]` typeclass parameter completely).
4. **Performance & Runtime Follow-Ups (Optional):**
   - **1-entry MRU `ext_regions` cache** in `WinExtMissTask` / `winExtLoad` / `winExtStore` (accelerates 24-region `10x1MiB` `direct_mapping` sequential/random scans when a cursor walks across multiple account subregions).
   - **Additional mainnet syscalls in the standalone Lean reference model** (`Trjitt/SvmSyscalls.lean`: `sol_sha256`, `sol_keccak256`, `sol_try_find_program_address`, `sol_set_return_data`/`sol_get_return_data`, `sol_get_stack_height`, `sol_log_data`/`sol_log_pubkey`) — note that when embedded in `solana-sbpf` via `include/trjitt_host.h`, all host syscalls already execute natively through `ctx->syscall_trampoline`.
   - **Further compile-time throughput tuning** (e.g., streaming single-pass block layout or lazy per-function compilation for cold multi-MiB ELFs, where `trjitt` currently compiles at `3.4–11.7 MiB/s` with `O(N)` scaling).
