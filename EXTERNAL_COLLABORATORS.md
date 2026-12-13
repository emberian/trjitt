# External Collaborators & Integration Guide (`trjitt`)

This guide documents the stable C-ABI, Rust host-VM, and CLI integration surfaces of **`trjitt`** (*trustless jit for toly*), its build and mechanical verification gates, and where each layer of the formal proof lives in the repository.

---

## 1. Build Targets & Mechanical Verification Gates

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

# Run C-ABI conformance tests (links against libleansvm_jit + dlopen test):
cc tests/cabi_conformance.c -Iinclude -L.lake/build/lib -lleansvm_jit \
   -Wl,-rpath,"$PWD/.lake/build/lib" -O3 -Wall -Wextra -Werror -o /tmp/cabi_conformance
/tmp/cabi_conformance

# Co-simulate formal LNSym (ARMv8-A) & ZellicX86 (x86-64) ISA semantics against live silicon:
.lake/build/bin/trjitt test-semantics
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
   - Setting `TRJITT_HOST_FLAG_EXEC_SEMANTICS` in `TrjittHostConfig.flags` (e.g. `SBPF_JIT_BACKEND=trjitt-sem` vs `SBPF_JIT_BACKEND=trjitt` in `solana-sbpf`) runs the **exact same `TrjittNativeCtx` and host `syscall_trampoline` callbacks directly through Lean's formal `Trjitt.Sbpf.runFuel` operational semantics** (`Trjitt/ExecSemHost.lean`), allowing the entire upstream VM test suite (`442/442` tests) to validate the formal specification itself alongside the native JIT.

### Surface B: `LiteSVM` / `lean-svm-jit` Drop-In Shared Library (`include/lean_svm_jit.h`)

Binary-compatible drop-in C ABI exporting all `lean_svm_jit_*` and `litesvm_*` symbols over `LeanSvmJitContext` (`0xCC0` = 3,264 bytes):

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

## 3. Architecture & Verification Map

Every theorem in `Trjitt/` is kernel-checked under `#trjitt_verify_axioms` (`Trjitt/AxiomGate.lean`), restricting transitive axioms strictly to Lean's three standard foundational axioms `[propext, Classical.choice, Quot.sound]`. `scripts/check_no_sins.py` mechanically bans `sorry`, custom `axiom`, `bv_decide`, `native_decide`, `Lean.ofReduceBool`, boxed `Array (Option ...)` IR/backend tables, and runtime translation validators (`0` runtime fallback validators: every optimization pass is proved universally sound for `∀ prog`).

| Subsystem | Key Modules | Role & Mechanized Guarantees |
|---|---|---|
| **sBPF Guest Spec & ELF64 Loader** | `Trjitt/Sbpf.lean`, `Trjitt/SbpfSem.lean`, `Trjitt/ElfReloc.lean`, `Trjitt/LegacyRegistry.lean`, `Trjitt/ExecSemHost.lean` | Agave-conformant sBPF `v0..v3` decoder, static verifier (`verifyProgramWithConfig`), fuel-indexed operational semantics (`Sbpf.runFuel`), ELF64 relocation loader, and `v0..v2` registry resolver. |
| **16-Byte Unboxed `PackedIr` & Fast Frontend** | `Trjitt/Ir/PackedIr.lean`, `Trjitt/Ir/PackedSem.lean`, `Trjitt/Ir/FastFrontend.lean`, `Trjitt/FastByteSlab.lean` | Cache-dense 16-byte/slot unboxed `ByteArray` IR (`@[csimp]` 1-instruction C `ldr`/`str` primitives), single-pass `verifyRawToPackedFast = verifyRawToPacked`, and universal `runPackedIrFuel_lift_eq_sbpf` equivalence. |
| **Fused IR Optimizer & Certified Superinstructions** | `Trjitt/Ir/FusedPipeline.lean`, `Trjitt/Ir/Passes.lean`, `Trjitt/Ir/DomWindowHoist.lean`, `Trjitt/Ir/DeadStoreAndCopyDce.lean`, `Trjitt/Ir/FastLiveness.lean`, `Trjitt/Ir/SymbolicMacroRule.lean`, `Trjitt/Ir/MacroRules.lean` | Single-CFG 4-way Mealy-transducer forward fusion (`copyProp ⊗ affineOrigins ⊗ spillForward ⊗ redFrameStoreElim` with diamond `meet`), `r10` frame + dual-window `(win0, win1)` RCE, dominator window hoisting, sparse-worklist `LVar` liveness DCE, and 19 certified `MacroKind` superinstructions + `.fusedCmpBranch`. |
| **Target-Independent `MachPlan`, `ColdOp64`, & `IndexedWinGuard`** | `Trjitt/Backend/MachPlan.lean`, `Trjitt/Backend/ColdOp.lean`, `Trjitt/Backend/IndexedWinGuard.lean`, `Trjitt/Backend/TargetCfgSim.lean`, `Trjitt/Backend/CodeSep.lean` | 1-branch slice partitioning, coalesced block-entry CU accounting, shared 8-byte `ColdOp64` out-of-line OOC/deopt/`callx` stepper, 5-region $O(1)$ indexed window guards, persistent separation-logic `CodeSliceAt` predicates, and 2-pass `rel8`/`rel32` branch-relaxation linker preservation. |
| **Native `x86-64` (`ZellicX86`) & `ARMv8-A` (`LNSym`) Backends** | `Trjitt/Backend/X64Emit*.lean`, `Trjitt/Backend/X64*Proofs.lean`, `Trjitt/Backend/Arm64Emit*.lean`, `Trjitt/Backend/Arm64*Proofs.lean`, `ZellicX86/`, `Arm/` | Hardware RSB `CALL`/`RET` emitters and machine-code simulation proofs directly over unmodified `ZellicX86` (across all `QuietOracle` undefined-flag models) and unmodified `LNSym` (`Arm`). |
| **Domain Proof Automation & Vendored `waterfall`** | `Trjitt/Tactics/StepWp.lean`, `Trjitt/Tactics/ProofAuto.lean`, `Trjitt/Tactics/AutoCong.lean`, `waterfall/` | `Fin 11`/`Fin 10` register reflection (`trjitt_fin_reg`), frame pulling (`trjitt_pull_frame`), operational-step dead-branch reaper (`trjitt_invert_step`), Kripke monotonicity BFS (`trjitt_mono_bfs`), `DiscrTree` WP runner (`trjitt_wp_run`), projection-footprint `@[trjitt_autocong]`, and in-tree `waterfall` proof search. |
| **C-ABI, W^X Runtime & Top-Level E2E Theorems** | `Trjitt/CAbiExports.lean`, `Trjitt/EndToEnd.lean`, `Trjitt/Machine/WxSafety.lean`, `ffi/trjitt_ffi.c`, `ffi/lean_svm_jit_cabi.c` | `@[export]` C-ABI bridge, canonical 47-bit user-pointer (`LA48`) & `W^X` / I-cache safety invariants, and end-to-end compilation theorems. |
