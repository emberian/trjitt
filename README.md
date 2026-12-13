# trjitt — trustless jit for toly *(pronounced "tragedy")*

> *Two tragedies plague "verified" compilers and JITs:*
> 1. **Per-program translation-validation crutches** (`validateProg prog = true → ...`) that pay a runtime checker tax on every compile, break on every new LCNF join-point shape, and force `--certify` builds to **turn off peephole and range-check optimizations**; and
> 2. **Project-authored toy target ISAs** where the same author writes `encode` and `step`, grading their own encoder homework while silently eliding W^X page permissions, non-coherent ARMv8 instruction caches, canonical LA48/LA57 virtual-address limits, and Intel SDM undefined-flag nondeterminism.

**`trjitt`** puts the entire Quantitative `SolanaM` LCNF frontend, multi-pass sBPF (`v0..v3`) optimizer, and register-pinned `ARMv8-A` / `x86-64` native JIT compilers inside **Lean 4.36.0** as pure, total functions and proves **universal all-programs (`∀ prog`) forward simulation** directly against externally authored, byte-level machine semantics (**`leanprover/LNSym`** and **`ZellicX86.Spec`**) — with **all optimizations enabled**, **`0 sorry`**, and **130+ compile-time `#trjitt_verify_axioms` gates** enforcing `Lean.collectAxioms ⊆ {propext, Classical.choice, Quot.sound}`.

---

## End-to-End Verified Architecture (`∀ prog`, Zero Runtime Validators)

```text
  Quantitative SolanaM LCNF (`Trjitt.Lcnf`: .zero Prop erasure, .one linear GuestMem, jpDecl/jmp, jpLoop)
        │
        │  compileLcnfToSbpf_sound  (∀ prog : LcnfFun — 0 MetaM, 0 partial, ParallelMoves.execMoves_spec)
        ▼
  Canonical Solana sBPF v0..v3 (`Trjitt.Sbpf` & `Trjitt.SbpfSem`: SIMD-0166 / 0173 / 0174 / 0178 / 0189 / 0377)
        │
        │  optimizeSbpf_sound       (∀ prog : VerifiedProgram — liftSbpf >>> peephole >>> windowedRce >>> dynamicFrame)
        ▼
  Meter-Exact Optimized sBPF IR (`Trjitt.Pass.Ir` & `Trjitt.Pass.SuperInsn`: BitVec 16 O(1) whole-CFG liveness)
        │
        │  Factored pcMap Whole-CFG & Arbitrary-Loop Simulation (`Trjitt.Cfg.MultiBlock` & `Trjitt.EndToEnd`)
        ├──────────────────────────────────────────────────────────┐
        ▼                                                          ▼
  ARMv8-A Native Machine Words (`Trjitt.Emit.Arm64`)         x86-64 Native Machine Bytes (`Trjitt.Emit.X64*`)
  • Certified against `leanprover/LNSym` (`decode_raw_inst`,  • Certified against `ZellicX86.Decode.decode` & `ZellicX86.step`
    unmodified `Arm.run`, + DDI 0487 `UDIV`/`SDIV`/`MSUB`)      across ALL Intel SDM undefined-flag `Req` oracle choices
  • `lnsymCostedIsa`: W^X + ARMv8 non-coherent I-cache        • `#DE`-free guarded `DIV`/`IDIV` & compact `disp0`/`disp8`/`rel8`
  • Live Apple Silicon `MAP_JIT` execution (`< 0.24 ns/CU`)   • Linux `mmap(RW)` → `mprotect(RX)` + `< 2^47` LA48 guard
```

---

## Authoritative Machine Semantics & TCB Anchors

| Layer | Module / Pin | Semantic Owner & Guarantees |
| :--- | :--- | :--- |
| **ARMv8-A (`AArch64`) ISA** | `Arm/*` (`leanprover/LNSym` @ `9dbef107d4`) | Amazon `awslabs` / Lean FRO hardware-cosimulated ARMv8-A byte/word decoder (`decode_raw_inst`) and stepper (`exec_inst`, `stepi`, `run`), vendored unmodified. (`Trjitt.Emit.Arm64Encoder` proves `stepi_arm64_eq_lnsym` for all non-div/msub instructions and supplies exact ARM DDI 0487 semantics for `UDIV`, `SDIV`, `MSUB`, which upstream `LNSym` leaves `Unimplemented`.) |
| **x86-64 + Linux 6.18 ISA** | `ZellicX86/Spec/*` (`Zellic/x86-formal-verification-research` @ `5f8ed375bc`) | Full 15-byte Intel SDM prefix/REX/VEX/ModRM/SIB streaming decoder at `rip`, instruction semantics with explicit undefined-flag nondeterminism (`Req`), canonical LA48/LA57 + page-permission `.fetch` checks, and Linux `mmap`/`mprotect` virtual memory, vendored unmodified. |
| **W^X & Non-Coherent I-Cache** | `Trjitt/CostedIsa.lean` & `ffi/trjitt_ffi.c` | Structural W^X (`PagePerm.not_write_and_exec`) and ARMv8 non-coherent instruction-cache modeling (`writeThenExecWithoutFlush_traps`, `publishAndFlush?_enables_fetch`), paired with a ~400-line C runner enforcing `< 2^47` canonical LA48 bounds, Apple Silicon `MAP_JIT` + `pthread_jit_write_protect_np` + `sys_icache_invalidate`, and Linux ARM64 `CTR_EL0` `dc cvau`/`ic ivau`/`isb` synchronization. |
| **Solana sBPF `v0..v3` Guest** | `Trjitt/Sbpf.lean` & `Trjitt/SbpfSem.lean` | Agave 4.x / `solana-sbpf` 0.26.0 `v0..v3` ELF64 loader, verifier, and fuel-indexed operational semantics (`11` GPRs, 4-region `GuestMem` at `0x1..0x4 << 32`, `64`-frame call stack, exact Solana consensus CU metering, `8` `ExitCode`s). |
| **3-Axiom Kernel Gate** | `Trjitt/AxiomGate.lean` (`#trjitt_verify_axioms`) | Compile-time `MetaM` check inspecting `Lean.collectAxioms` on every headline theorem and rejecting `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and Lean 4.29+ `_native.bv_decide.*` / `_native.native_decide.*` axioms. |

---

## Verified Modules & Headline Universal (`∀`) Theorems

### 1. Quantitative `SolanaM` LCNF Frontend (`Trjitt/Lcnf/*` — 7,889 LoC)
Eliminates per-shape LCNF translation-validation whack-a-mole with a **100% structurally recursive, kernel-reducible (`0 MetaM`, `0 partial`)** compiler:
- **`Trjitt/Lcnf/Syntax.lean` & `Sem.lean`:** Quantitative Type Theory (QTT) binders (`LcnfQty.zero` erased `Prop`/type/ghost witnesses, `LcnfQty.one` single-threaded linear `GuestMem` state token, `LcnfQty.many` 64-bit scalars), lexical `jpDecl`/`jmp` join points, `jpLoop` tail loops, `ifCond`/`casesTag`, and `assertGuard`/`abortWith`.
- **`Trjitt/Lcnf/LinearCheck.lean`:** Proves universal `.zero` erasure (`lcnf_zero_erasure_fun_sound`), single-threaded `.one` linear `GuestMem` conservation (`checkLinearToken_fun_sound`), and stale-token rejection (`staleToken_rejected`).
- **`Trjitt/Lcnf/LowerToSbpf.lean`:** Lowers multi-parameter join points (after erasing `.zero` and `.one` parameters) via `Trjitt.Pass.ParallelMoves` with lexical-capture register protection (`jpMapProtectedRegs`), proving:
  - `compileLcnfToSbpf_zero_erasure` — `.zero` `Prop`/type binders emit **0 sBPF instructions and occupy 0 registers**;
  - `compileLcnfToSbpf_sound` / `_abort_sound` / `_trap_sound` — universal (`∀ prog : LcnfFun`) simulation against `Sbpf.runFuel`;
  - `compileAndOptimizeLcnf_sound` — universal composition `LCNF → sBPF → Peephole → WindowedRce → DynamicFrame` with all optimizations active.

### 2. Universally Verified (`∀ prog`) Middle-End Optimizing Passes (`Trjitt/Pass/*` — 7,407+ LoC)
Every pass operates over meter-exact `IrProg` (`liftSbpf_exact`), preserving exact sBPF PC slots and Solana consensus CU charges (`OutcomeObsEq`):
- **`Trjitt/Pass/ParallelMoves.lean` (`execMoves_spec`):** Total cycle-breaking parallel register/slot move compiler (`≤ (3 * n) / 2` moves).
- **`Trjitt/Pass/Peephole.lean` (`peephole_sound`):** Dead-register `fusedCmpBranch` fusion and no-op ALU elimination (guarding interior jump leaders `isLeader`).
- **`Trjitt/Pass/WindowedRce.lean` (`windowedRce_sound`, `memRegion_window_subsumes`):** 1-pass intra-block Windowed Range-Check Elimination coalescing consecutive `[r_base + off_i]` accesses into a single 64-bit wraparound-safe window check + unchecked `fastLoad`/`fastStore` offsets, preserving exact fault-PC and CU rollback on partial out-of-bounds windows.
- **`Trjitt/Pass/DynamicFrame.lean` (`dynamicFrame_sound`):** sBPF `v1`/`v2` dynamic `r10` stack-frame tracking (`frameBump` + `fastStackLoad`/`fastStackStore`).
- **`Trjitt/Pass/SuperInsn.lean` (`computeLiveness`, `liveBefore_runIrState_sound`, `regDeadMask_sound`):** Whole-CFG `BitVec 16` `O(1)` live-register dataflow fixpoint across branches and `CallFrame` callee-saved `r6..r9` restores.
- **`Trjitt/Pass/Pipeline.lean` (`optimizeSbpf_sound`, `optimizeSbpf_preserves_halt`):** Top-level universal composition theorem for `liftSbpf >>> peephole >>> windowedRce >>> dynamicFrame`.

### 3. Custom `Elab.Tactic` & `MetaM` `Simproc` Automation (`Trjitt/Tactics/*` — 3,502 LoC)
- **`Trjitt/Tactics/Core.lean`:** 5 kernel proof-term `simproc`s (`trjittExtractShiftSimproc`, `trjittAndMaskSimproc`, `trjittUshrSimproc`, `trjittU32ShlSimproc`, `trjittU32ShrSimproc`), `trjitt_reg_frame`, and `trjitt_bitfield`.
- **`Trjitt/Tactics/LnsymSim.lean`:** `trjitt_lnsym_decode`, `trjitt_lnsym_step`, `trjitt_lnsym_run`, `trjitt_lnsym_state_frame`, `ProgramLoadedAt` composition lemmas, and `AddWithCarry` NZCV flag equivalences.
- **`Trjitt/Tactics/ZellicX86Sim.lean`:** `trjitt_x86_decode`, `trjitt_x86_req`, `trjitt_x86_step` universally discharging Intel SDM undefined-flag `Req` trees and `Gprs` frame non-interference.
- **`Trjitt/Tactics/PassSim.lean`:** Forward-simulation tactic combinators for meter-exact `IrProg` passes.

### 4. Whole-CFG / Loop Simulation & Native ARMv8-A / x86-64 Emitters (`Trjitt/Cfg/*`, `Trjitt/Emit/*`, `Trjitt/EndToEnd.lean`)
- **`Trjitt/Cfg/MultiBlock.lean` (2,068 LoC, 22 `#trjitt_verify_axioms` gates):** Jitterbug-style factored `pcMap` whole-CFG & backward-loop forward-simulation engine (`liftLocalStepToWholeCfg_sound`, `liftIrLocalStepToWholeCfg_sound`, `optimizeSbpf_compose_irWholeCfg_sound`), instantiated over unmodified `LNSym` `Arm.run` (`lnsym_wholeCfg_sound`), `run_arm64`, `lnsymCostedIsa` W^X + weak-ICache (`lnsymCostedIsa_wholeCfg_sound`), and `ZellicX86` (`zellicX86_wholeCfg_sound`), plus a full backward-branching `mulLoop_wholeCfg_lnsym_sound` proof over unmodified `LNSym` `Arm.run`.
- **`Trjitt/Emit/Arm64Encoder.lean` & `Trjitt/Emit/Arm64.lean` (7,551+ LoC, 49 `#trjitt_verify_axioms` gates):** 60+ `LNSym`-certified ARMv8-A 32-bit encoders + register-pinned ARMv8-A JIT compiler (`compileSbpfArm64` / `compileIrArm64`, pinning sBPF `r0..r10` and `cu` in dedicated ARMv8 GPRs across the body) with universal `∀` forward simulation proved directly over unmodified `LNSym` `Arm.run` (`compileNonDivAluBlock_pure_lnsym_sound`) and `run_arm64` (`compileAluBlock_arm64_sound`, covering guarded `0` and `INT_MIN / -1` `UDIV`/`SDIV`/`MSUB` trap epilogues).
- **`Trjitt/Emit/X64Encoder.lean` & `Trjitt/Emit/X64Step.lean` (2,490+ LoC):** Prefix-free `ZellicX86.Decode.decode`-certified `disp0`/`disp8`/`disp32` & `rel8`/`rel32` byte encoders and 45 universal per-instruction `ZellicX86.step` execution templates across arbitrary `Req` flag oracles.
- **`Trjitt/EndToEnd.lean` & `Trjitt/Examples/SolanaVault.lean` (1,216 LoC, 27 `#trjitt_verify_axioms` gates):** Master end-to-end universal composition theorems (`lcnf_to_sbpf_optimize_to_lnsym_sound`, `lcnf_to_sbpf_optimize_to_zellicX86_sound`, `sbpf_optimize_publish_and_exec_lnsymCostedIsa_sound`) and non-vacuous Solana vault, FNV-1a loop, and constant-product AMM `mulDiv64` witnesses.

---

## Live Differential Fuzzing & Native `MAP_JIT` Performance

`Trjitt/DiffFuzz.lean` generates randomized multi-block sBPF `v0..v3` programs (64/32-bit ALU chains, `0` & `INT_MIN / -1` division edges, forward diamonds, counted loops, 4-region `GuestMem` RCE windows, `v2` dynamic `r10` frames, `CallFrame` depth limits, and CU exhaustion) and checks **bit-for-bit equality** across `Sbpf.runFuel`, `optimizeSbpf` (`runIrFuel`), ELF64 `.so` assembly/loading, and live W^X hardware execution:

```text
$ lake exe trjitt fuzz 2000
[DiffFuzz PASS] 2009/2009 programs 100% bit-exact (2047 ms)
  Backend          : arm64-lnsym (native Sbpf checks=2009, native OptIr checks=2009, ELF64 round-trips=209)
  sBPF versions    : v0:500, v1:500, v2:500, v3:500
  Fuzz families    : alu_chain:336, div_edge:336, diamonds_jcc:332, counted_loop:332, mem_rce_frame:332, cu_calls_overrun:332
  ExitCodes hit    : ok:1533, outOfCompute:124, divByZeroOrOverflow:79, accessViolation:149, callDepthExceeded:63, executionOverrun:61
  Optimizer firing : nops=807, fusedBranches=642, checkedWindows=1176, fastMemOps=3903, frameBumps=170, fastStackOps=1336
```

Sample steady-state Apple Silicon `MAP_JIT` throughput (`lake exe trjitt bench 1000000`, in-process `CLOCK_MONOTONIC` over `1,000,000` calls per workload):

| Workload | Ver | `sbpf-jit` `ns/CU` | **`opt-ir-jit` `ns/CU`** | Peak Throughput | Optimizer Speedup |
| :--- | :---: | ---: | ---: | ---: | ---: |
| `cryptoArx64Round` (64-round ARX hash core) | `v0` | `0.192 ns/CU` | **`0.173 ns/CU`** | **`5.77 Gops/s`** | `1.11×` |
| `fnv1aLoop64B` (64-byte iterative FNV-1a loop) | `v0` | **`0.230 ns/CU`** | `0.260 ns/CU` | **`4.35 Gops/s`** | — |
| `defiAccount8Field` (8-field DeFi struct window) | `v1` | `0.718 ns/CU` | **`0.394 ns/CU`** | **`2.54 Gops/s`** | **`1.82×` faster** |
| `ammMulDiv64` (guarded AMM constant-product swap) | `v0` | `0.556 ns/CU` | **`0.431 ns/CU`** | **`2.32 Gops/s`** | **`1.29×` faster** |
| `vaultSolventTransfer` (SPL solvency + transfer) | `v1` | `0.821 ns/CU` | **`0.532 ns/CU`** | **`1.88 Gops/s`** | **`1.54×` faster** |

---

## Build & CLI Usage

Requires Lean `v4.36.0` (`elan` selects `leanprover/lean4:v4.36.0` automatically via `lean-toolchain`):

```bash
lake build

# Run compile-time 3-axiom gate summary, LNSym & ZellicX86 decode smoke, W^X LA48 self-test, & quick fuzz:
lake exe trjitt

# Run 2,000+ randomized v0..v3 differential fuzz programs against native silicon:
lake exe trjitt fuzz 2000

# Run 1,000,000-iteration wall-clock ns/CU benchmark table:
lake exe trjitt bench 1000000

# Verify, optimize, JIT-compile, and execute an sBPF v0..v3 ELF64 shared object (.so):
lake exe trjitt run-elf path/to/program.so --input-hex 0011223344556677 --cu 200000
```

## License

Apache-2.0 (`LICENSE`, `NOTICE`). Vendored `leanprover/LNSym` (`Arm/`, `Specs/`, `Tactics/`) and `Zellic/x86-formal-verification-research` (`ZellicX86/`) retain their upstream Apache-2.0 copyright notices.
