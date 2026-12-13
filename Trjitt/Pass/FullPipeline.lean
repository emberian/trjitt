/-
  Trjitt.Pass.FullPipeline
  Unified All-Pass Universal (`∀ prog`) sBPF v0..v3 Optimization & Lowering Stack:

    `liftSbpf >>> peephole >>> normalizeAffineMemOrigins >>> corpusSuperoptPass >>> windowedRce >>> dynamicFrame >>> spillForward`

  The IR stage is the fold (`VerifiedIrPass.seq`) of the list `fullPasses` of
  `Contract.VerifiedIrPass` instances; its soundness is the fold's `sound` field.

  Composed end-to-end with:
  - Terminal Kops hardware superinstruction formation (`superInsnPass`),
  - Terminal branchless 128-bit carry-chain recovery (`u128CarryPass`),
  - Zero-TCB untrusted learned pass-schedule policies (`runPassSchedule`), and
  - Zero-TCB untrusted speculative trace-envelope oracles (`runWithUntrustedOracle`).

  Zero runtime translation validation and strictly standard Lean axioms —
  `[propext, Classical.choice, Quot.sound]` gated throughout by `#trjitt_verify_axioms`.
-/

import Trjitt.AxiomGate
import Trjitt.Pass.Pipeline
import Trjitt.Pass.SpaceAge1Pass
import Trjitt.Pass.CorpusSuperopt
import Trjitt.Pass.SuperInsn
import Trjitt.Pass.SpillForward
import Trjitt.Pass.SpeculativeTrace
import Trjitt.Pass.Contract
import Trjitt.SvmSyscalls

namespace Trjitt.Pass.FullPipeline

open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Pass.Peephole
open Trjitt.Pass.WindowedRce
open Trjitt.Pass.DynamicFrame
open Trjitt.Pass.Pipeline
open Trjitt.Pass.SpaceAge1Pass (normalizeAffineMemOrigins normalizeAffineMemOrigins_sound
  countAffineRewrites u128CarryPass u128CarryPass_sound runCarryFuel CarryProg countU128CarryOps)
open Trjitt.Pass.CorpusSuperopt (corpusSuperoptPass corpusSuperopt_sound corpusSuperoptMatched)
open Trjitt.Pass.SuperInsn (SuperProg SuperOp superInsnPass superInsn_sound SuperInsnStats
  collectSuperInsnStats runSuperFuel)
open Trjitt.Pass.SpillForward (spillForward spillForward_sound spillForward_entryPc
  SpillForwardStats collectSpillForwardStats)
open Trjitt.Pass.SpeculativeTrace
open Trjitt.Pass.Contract
open Trjitt.SvmSyscalls

/-! ## Section 1: The Pipeline as a Fold of Verified Passes

Every pass is a `Contract.VerifiedIrPass`; the pipeline is the list `fullPasses` folded by
`VerifiedIrPass.seq`. Soundness of the composition is the `sound` field of the fold, so adding a
pass to the list costs no composition proof. -/

/-- The verified IR passes of the full pipeline, in order. -/
def fullPasses : List VerifiedIrPass :=
  [.peephole, .normalizeAffineMemOrigins, .corpusSuperopt, .windowedRce, .dynamicFrame, .spillForward]

/-- The full IR pipeline as one verified pass. -/
def fullPipeline : VerifiedIrPass :=
  VerifiedIrPass.seq fullPasses

/-- **Unified All-Pass IR Optimization Pipeline (`optimizeIrFull`):**
    `peephole >>> normalizeAffineMemOrigins >>> corpusSuperoptPass >>> windowedRce >>> dynamicFrame >>> spillForward`. -/
def optimizeIrFull (prog : IrProg) : IrProg :=
  fullPipeline.run prog

/-- `optimizeIrFull` unfolds to the nested application of its passes. -/
theorem optimizeIrFull_eq (prog : IrProg) :
    optimizeIrFull prog =
      spillForward (dynamicFrame (windowedRce (corpusSuperoptPass (normalizeAffineMemOrigins (peephole prog))))) :=
  rfl

/-- **End-to-End Verified sBPF All-Pass Optimizer (`optimizeSbpfFull`):**
    `liftSbpf >>> peephole >>> normalizeAffineMemOrigins >>> corpusSuperoptPass >>> windowedRce >>> dynamicFrame >>> spillForward`. -/
def optimizeSbpfFull (prog : VerifiedProgram) : IrProg :=
  optimizeIrFull (liftSbpf prog)

/-- **Full IR Pipeline + Kops Hardware Superinstructions (`optimizeSbpfFullSuper`):**
    Lowers the fully optimized IR into fused ARMv8-A / x86-64 hardware superinstructions. -/
def optimizeSbpfFullSuper (prog : VerifiedProgram) : SuperProg :=
  superInsnPass (optimizeSbpfFull prog)

/-- **Full IR Pipeline + Branchless `u128` Carry Chains (`optimizeSbpfFullCarry`):**
    Lowers the fully optimized IR into branchless `ADDS+ADC` / `ADD+ADC` 128-bit carry chains. -/
def optimizeSbpfFullCarry (prog : VerifiedProgram) : CarryProg :=
  u128CarryPass (optimizeSbpfFull prog)

/-- **Full IR Pipeline + Untrusted Learned Pass-Schedule Policy (`optimizeSbpfFullWithPolicy`):**
    Applies ANY untrusted policy's schedule on top of `optimizeSbpfFull`. -/
def optimizeSbpfFullWithPolicy (policy : LearnedPassPolicy) (prog : VerifiedProgram) : IrProg :=
  runPassSchedule (policy prog (optimizeSbpfFull prog)) (optimizeSbpfFull prog)

/-- **Full Zero-TCB AI-Guided Compiler & Speculative Runtime (`executeFullSpeculative`):**
    Composes `optimizeSbpfFull`, ANY untrusted `LearnedPassPolicy`, and ANY untrusted
    `EnvelopeOracle` into a single dispatch function. -/
def executeFullSpeculative (policy : LearnedPassPolicy) (oracle : EnvelopeOracle)
    (prog : VerifiedProgram) (sys : SyscallHandler) (fuel : Nat) (st : VmState) : StepOutcome :=
  runWithUntrustedOracle oracle (optimizeSbpfFullWithPolicy policy prog) sys fuel st

/-! ## Section 2: Full-Stack Pass Telemetry (`FullPipelineStats`) -/

/-- Summary telemetry across EVERY pass in the unified optimization & lowering stack. -/
structure FullPipelineStats where
  totalSlots           : Nat
  nopEliminations      : Nat
  fusedCmpBranches     : Nat
  affineRewrites       : Nat
  corpusShiftCollapses : Nat
  checkedWindows       : Nat
  fastMemOps           : Nat
  frameBumps           : Nat
  fastStackOps         : Nat
  u128AddCount         : Nat
  u128SubCount         : Nat
  spillStats           : SpillForwardStats
  superStats           : SuperInsnStats
  deriving Repr, BEq, DecidableEq

/-- Count corpus shift-pair collapses performed by `corpusSuperoptPass` on `prog`. -/
def countCorpusShiftCollapses (prog : IrProg) : Nat :=
  if CorpusSuperopt.progHasCallReg prog then 0
  else (corpusSuperoptMatched prog).foldl (fun n b => if b then n + 1 else n) 0

/-- Collect exact per-pass transformation counts across the entire unified stack for `prog`. -/
def collectFullPipelineStats (prog : IrProg) : FullPipelineStats :=
  let p0 := prog
  let p1 := peephole p0
  let p2 := normalizeAffineMemOrigins p1
  let p3 := corpusSuperoptPass p2
  let p4 := windowedRce p3
  let p5 := dynamicFrame p4
  let p6 := spillForward p5
  let (nops0, fused0) := countPeepholeOps p0
  let (nops1, fused1) := countPeepholeOps p1
  let (cws0, fms0)    := countWindowedOps p0
  let (cws4, fms4)    := countWindowedOps p4
  let (fbs0, fss0)    := countDynamicFrameOps p0
  let (fbs5, fss5)    := countDynamicFrameOps p5
  let (uadds, usubs)  := countU128CarryOps (u128CarryPass p6)
  { totalSlots           := prog.numSlots
    nopEliminations      := nops1 - nops0
    fusedCmpBranches     := fused1 - fused0
    affineRewrites       := countAffineRewrites p1 p2
    corpusShiftCollapses := countCorpusShiftCollapses p2
    checkedWindows       := cws4 - cws0
    fastMemOps           := fms4 - fms0
    frameBumps           := fbs5 - fbs0
    fastStackOps         := fss5 - fss0
    u128AddCount         := uadds
    u128SubCount         := usubs
    spillStats           := collectSpillForwardStats p5
    superStats           := collectSuperInsnStats (superInsnPass p6) }

/-! ## Section 3: Crown All-Pass Universal Soundness Theorems -/

/-- `optimizeIrFull` preserves the entry PC. -/
theorem optimizeIrFull_entryPc (prog : IrProg) :
    (optimizeIrFull prog).entryPc = prog.entryPc :=
  fullPipeline.entryPc_eq prog

/-- **Universal All-Pass IR Pipeline Soundness (`optimizeIrFull_sound`):**
    For ALL IR programs `prog`, ALL syscall handlers `sys` satisfying `SyscallPcWf`, ALL `fuel`,
    and ALL well-formed initial VM states `st` starting at `prog.entryPc` with an empty call stack,
    the 6-pass `optimizeIrFull` pipeline preserves exact observable Solana consensus semantics
    (`OutcomeObsEq`: `ExitCode`, `pc`, exact remaining `cu`, `frames`, `mem`, and `r0` on `.ok`)! -/
theorem optimizeIrFull_sound (prog : IrProg) {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq (runIrFuel (optimizeIrFull prog) sys fuel st) (runIrFuel prog sys fuel st) :=
  fullPipeline.sound_at prog hsys fuel st hwf hentry hframes

/-- **Crown All-Pass End-to-End sBPF Compiler Theorem (`optimizeSbpfFull_sound`):**
    For ALL sBPF `v0..v3` programs `prog : VerifiedProgram`, ALL syscall handlers `sys`
    satisfying `SyscallPcWf`, ALL `fuel`, and ALL architectural VM states `st` starting at
    `prog.entryPc` with empty call stack `st.frames = #[]`, executing the fully optimized IR
    `optimizeSbpfFull prog` produces the exact same `ExitCode`, exact remaining Solana consensus
    `cu`, `mem`, `frames`, `pc`, and (on `.halt .ok`) return register `r0` as
    `Sbpf.runFuel prog sys fuel st`! -/
theorem optimizeSbpfFull_sound (prog : VerifiedProgram) {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq (runIrFuel (optimizeSbpfFull prog) sys fuel st) (Sbpf.runFuel prog sys fuel st) :=
  fullPipeline.sound_liftSbpf prog hsys fuel st hwf hentry hframes

/-- Specialized universal theorem for `defaultSyscallHandler`. -/
theorem optimizeSbpfFull_sound_default (prog : VerifiedProgram) (fuel : Nat) (st : VmState)
    (hwf : RegsWf st) (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq
      (runIrFuel (optimizeSbpfFull prog) defaultSyscallHandler fuel st)
      (Sbpf.runFuel prog defaultSyscallHandler fuel st) :=
  optimizeSbpfFull_sound prog defaultSyscallHandler_pcWf fuel st hwf hentry hframes

/-- Specialized universal theorem for `solanaBuiltinSyscallHandler` (real Solana SVM syscalls). -/
theorem optimizeSbpfFull_sound_solanaBuiltin (prog : VerifiedProgram) (fuel : Nat) (st : VmState)
    (hwf : RegsWf st) (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq
      (runIrFuel (optimizeSbpfFull prog) solanaBuiltinSyscallHandler fuel st)
      (Sbpf.runFuel prog solanaBuiltinSyscallHandler fuel st) :=
  optimizeSbpfFull_sound prog solanaBuiltinSyscallHandler_pcWf fuel st hwf hentry hframes

/-- Explicit Solana consensus halt-preservation corollary for `optimizeSbpfFull`. -/
theorem optimizeSbpfFull_preserves_halt (prog : VerifiedProgram) {sys : SyscallHandler}
    (hsys : SyscallPcWf sys) (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[])
    {code : ExitCode} {sOrig : VmState}
    (hrun : Sbpf.runFuel prog sys fuel st = .halt code sOrig) :
    ∃ sOpt : VmState,
      runIrFuel (optimizeSbpfFull prog) sys fuel st = .halt code sOpt ∧
      sOpt.pc = sOrig.pc ∧
      sOpt.cu = sOrig.cu ∧
      sOpt.frames = sOrig.frames ∧
      sOpt.mem = sOrig.mem ∧
      (code = .ok → sOpt.getReg 0 = sOrig.getReg 0) := by
  have hobs := optimizeSbpfFull_sound prog hsys fuel st hwf hentry hframes
  rw [hrun] at hobs
  cases hopt : runIrFuel (optimizeSbpfFull prog) sys fuel st with
  | cont _ => simp [hopt, OutcomeObsEq] at hobs
  | halt cOpt sOpt =>
    simp only [hopt, OutcomeObsEq] at hobs
    obtain ⟨hc, hpc, hcu, hfr, hmem, hr0⟩ := hobs
    subst hc
    exact ⟨sOpt, rfl, hpc, hcu, hfr, hmem, hr0⟩

/-- **Crown All-Pass + Superinstruction Universal Soundness (`optimizeSbpfFullSuper_sound`):**
    For ALL sBPF `v0..v3` programs `prog`, ALL `SyscallPcWf` syscall handlers `sys`, ALL `fuel`,
    and ALL well-formed entry states `st`, executing `superInsnPass (optimizeSbpfFull prog)`
    produces the exact same observable Solana consensus outcome as `Sbpf.runFuel prog sys fuel st`! -/
theorem optimizeSbpfFullSuper_sound (prog : VerifiedProgram) {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq (runSuperFuel (optimizeSbpfFullSuper prog) sys fuel st) (Sbpf.runFuel prog sys fuel st) := by
  unfold optimizeSbpfFullSuper
  exact (superInsn_sound (optimizeSbpfFull prog) hsys.toSyscallWf fuel st hwf).trans
    (optimizeSbpfFull_sound prog hsys fuel st hwf hentry hframes)

/-- Explicit Solana consensus halt-preservation corollary for `optimizeSbpfFullSuper`. -/
theorem optimizeSbpfFullSuper_preserves_halt (prog : VerifiedProgram) {sys : SyscallHandler}
    (hsys : SyscallPcWf sys) (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[])
    {code : ExitCode} {sOrig : VmState}
    (hrun : Sbpf.runFuel prog sys fuel st = .halt code sOrig) :
    ∃ sOpt : VmState,
      runSuperFuel (optimizeSbpfFullSuper prog) sys fuel st = .halt code sOpt ∧
      sOpt.pc = sOrig.pc ∧
      sOpt.cu = sOrig.cu ∧
      sOpt.frames = sOrig.frames ∧
      sOpt.mem = sOrig.mem ∧
      (code = .ok → sOpt.getReg 0 = sOrig.getReg 0) := by
  have hobs := optimizeSbpfFullSuper_sound prog hsys fuel st hwf hentry hframes
  rw [hrun] at hobs
  cases hopt : runSuperFuel (optimizeSbpfFullSuper prog) sys fuel st with
  | cont _ => simp [hopt, OutcomeObsEq] at hobs
  | halt cOpt sOpt =>
    simp only [hopt, OutcomeObsEq] at hobs
    obtain ⟨hc, hpc, hcu, hfr, hmem, hr0⟩ := hobs
    subst hc
    exact ⟨sOpt, rfl, hpc, hcu, hfr, hmem, hr0⟩

/-- **Crown All-Pass + `u128` Carry-Chain Universal Soundness (`optimizeSbpfFullCarry_sound`):**
    Executing `u128CarryPass (optimizeSbpfFull prog)` produces the exact same observable Solana
    consensus outcome as `Sbpf.runFuel prog sys fuel st`! -/
theorem optimizeSbpfFullCarry_sound (prog : VerifiedProgram) {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq (runCarryFuel (optimizeSbpfFullCarry prog) sys fuel st) (Sbpf.runFuel prog sys fuel st) := by
  unfold optimizeSbpfFullCarry
  exact (u128CarryPass_sound (optimizeSbpfFull prog) hsys.toSyscallWf fuel st hwf).trans
    (optimizeSbpfFull_sound prog hsys fuel st hwf hentry hframes)

/-- **Hallucination-Proof Learned Policy on Top of the Full Pipeline (`optimizeSbpfFullWithPolicy_sound`):**
    For **EVERY** arbitrary untrusted policy `policy : LearnedPassPolicy` (neural, bandit,
    evolutionary, or adversarial!), scheduling passes after `optimizeSbpfFull` preserves exact
    Solana consensus execution semantics against `Sbpf.runFuel`! -/
theorem optimizeSbpfFullWithPolicy_sound (policy : LearnedPassPolicy) (prog : VerifiedProgram)
    {sys : SyscallHandler} (hsys : SyscallPcWf sys) (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq (runIrFuel (optimizeSbpfFullWithPolicy policy prog) sys fuel st)
      (Sbpf.runFuel prog sys fuel st) := by
  unfold optimizeSbpfFullWithPolicy
  exact (runPassSchedule_sound (policy prog (optimizeSbpfFull prog)) _ hsys.toSyscallWf fuel st hwf).trans
    (optimizeSbpfFull_sound prog hsys fuel st hwf hentry hframes)

/-- **Crown Zero-TCB Full-Stack AI Compiler & Speculative Runtime Soundness (`executeFullSpeculative_sound`):**
    Composing the 5-pass `optimizeSbpfFull` pipeline with ANY untrusted `LearnedPassPolicy` AND
    ANY untrusted `EnvelopeOracle` preserves 100% exact Solana sBPF `v0..v3` consensus semantics
    against `Sbpf.runFuel` for ALL `prog`, `sys`, `fuel`, and entry states `st`! -/
theorem executeFullSpeculative_sound (policy : LearnedPassPolicy) (oracle : EnvelopeOracle)
    (prog : VerifiedProgram) {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq (executeFullSpeculative policy oracle prog sys fuel st)
      (Sbpf.runFuel prog sys fuel st) := by
  unfold executeFullSpeculative
  exact (speculativeFastClone_sound oracle _ sys fuel st).trans
    (optimizeSbpfFullWithPolicy_sound policy prog hsys fuel st hwf hentry hframes)

/-! ## Section 6: Concrete All-Pass Non-Vacuity Witness (sBPF v1 / SIMD-0166)

`solanaShowcaseProg` is a realistic Solana account-processing kernel that simultaneously exercises
every optimization and lowering stage in `optimizeSbpfFullSuper`:
1. `peephole`: `add64 r7, 0` identity elimination (PC 6) + dead-temp `mov r7, r8; jcc64` fusion (PC 19).
2. `normalizeAffineMemOrigins`: `r6 = r1 + 16` and `r7 = r1` derived-pointer loads rewritten to `r1` (4 rewrites).
3. `corpusSuperoptPass`: `lsh64 r2, 32; rsh64 r2, 32` zero-extension collapse (PC 13–14).
4. `windowedRce`: coalesces the 4 `r1` input loads under one `checkedWindow`, plus spill/reload/commit windows.
5. `dynamicFrame`: hoists the v1 `add64 r10, -64` frame bump and 4 stack spills into `frameBump` + `fastStackStoreReg`.
6. `spillForward`: caches the spilled `amount` into dead `r0` at the collapsed PC 13 `.nop 1` slot (`nopSpillCaches = 1`).
7. `superInsnPass`: fuses 4 pair-loads (`checkedLoadPair64` / `fastLoadPair64`), 3 pair-stores (`fastStorePair64`),
   in-place 64-bit rotate (`rot64`), and a branchless `csel64` diamond — 9 Kops superinstructions in one program!
-/

/-- Concrete 39-slot Solana sBPF v1 showcase program (input buffer = 8 × `u64` at `r1`). -/
def solanaShowcaseProg : VerifiedProgram where
  version  := .v1
  entryPc  := 0
  numSlots := 39
  insns    := #[
    some (.alu64Imm .add 10 (-64)),     -- PC 0:  r10 -= 64 (`frameBump`)
    some (.alu64Reg .mov 6 1),          -- PC 1:  r6 = r1
    some (.alu64Imm .add 6 16),         -- PC 2:  r6 = r1 + 16
    some (.ldx .b8 2 6 0),              -- PC 3:  r2 = [r6+0]  → [r1+16] (`checkedLoadPair64` head)
    some (.ldx .b8 3 6 8),              -- PC 4:  r3 = [r6+8]  → [r1+24] (`checkedLoadPair64` tail)
    some (.alu64Reg .mov 7 1),          -- PC 5:  r7 = r1
    some (.alu64Imm .add 7 0),          -- PC 6:  identity → `nop 1` (affine origin survives!)
    some (.ldx .b8 8 7 0),              -- PC 7:  r8 = [r7+0]  → [r1+0] (`fastMemLoad`)
    some (.ldx .b8 9 7 8),              -- PC 8:  r9 = [r7+8]  → [r1+8] (`fastMemLoad`)
    some (.stx .b8 10 9 (-16)),         -- PC 9:  [r10-16] = r9 → `fastStorePair64` stack head
    some (.stx .b8 10 8 (-8)),          -- PC 10: [r10-8]  = r8 → `fastStorePair64` stack tail
    some (.stx .b8 10 3 (-32)),         -- PC 11: [r10-32] = r3 → `fastStorePair64` stack head
    some (.stx .b8 10 2 (-24)),         -- PC 12: [r10-24] = r2 → `fastStorePair64` stack tail
    some (.alu64Imm .lsh 2 32),         -- PC 13: r2 <<= 32  \
    some (.alu64Imm .rsh 2 32),         -- PC 14: r2 >>= 32  / corpus zero-ext collapse
    some (.alu64Reg .mov 6 8),          -- PC 15: r6 = r8    \
    some (.alu64Imm .lsh 6 13),         -- PC 16: r6 <<= 13   | `rot64 r8, r8, 13` (r6 dead on both branch paths)
    some (.alu64Imm .rsh 8 51),         -- PC 17: r8 >>= 51   |
    some (.alu64Reg .or 8 6),           -- PC 18: r8 |= r6   /
    some (.alu64Reg .mov 7 8),          -- PC 19: r7 = r8 (dead-temp fused branch head)
    some (.jcc64Reg .lt 7 2 13),        -- PC 20: if r7 < r2 goto PC 34 (abort)
    some (.ldx .b8 7 1 40),             -- PC 21: r7 = flags = [r1+40] (kills r7)
    some (.stx .b8 1 8 0),              -- PC 22: [r1+0] = rotated r8 (`fastStorePair64` head)
    some (.stx .b8 1 9 8),              -- PC 23: [r1+8] = r9 (`fastStorePair64` tail)
    some (.ldx .b8 4 10 (-16)),         -- PC 24: r4 = saved dst (`checkedLoadPair64` head)
    some (.ldx .b8 5 10 (-8)),          -- PC 25: r5 = saved src (`checkedLoadPair64` tail)
    some (.jcc64Imm .ne 7 2 0),         -- PC 26: if flags != 0 goto PC 29
    some (.alu64Imm .mov 6 0),          -- PC 27: r6 = 0
    some (.ja 1),                       -- PC 28: goto PC 30 (csel64 diamond)
    some (.alu64Imm .mov 6 1),          -- PC 29: r6 = 1
    some (.ldx .b8 4 10 (-16)),         -- PC 30: r4 = saved dst (join! checkedLoadPair64 head)
    some (.ldx .b8 5 10 (-8)),          -- PC 31: r5 = saved src (checkedLoadPair64 tail)
    some (.alu64Reg .add 4 5),          -- PC 32: r4 = dst + saved_src
    some (.stx .b8 1 6 56),             -- PC 33: [r1+56] = commit flag
    some (.alu64Reg .mov 0 4),          -- PC 34: r0 = r4
    some .exit,                         -- PC 35: return
    some (.stImm .b8 1 56 2),           -- PC 36: [r1+56] = 2 (abort code)
    some (.alu64Imm .mov 0 1),          -- PC 37: r0 = 1
    some .exit                          -- PC 38: return
  ]
  isLeader := #[
    true,                                                                   -- PC 0
    false, false, false, false, false, false, false, false, false, false,  -- PC 1..10
    false, false, false, false, false, false, false, false, false, false,  -- PC 11..20
    true,  false, false, false, false, false,                               -- PC 21..26
    true,  false,                                                           -- PC 27..28
    true,  false, false, false, false, false, false,                        -- PC 29..35
    true,  false, false                                                     -- PC 36..38
  ]
  blocks := #[
    { startPc := 0,  endPc := 21, insnCount := 21 },
    { startPc := 21, endPc := 27, insnCount := 6 },
    { startPc := 27, endPc := 29, insnCount := 2 },
    { startPc := 29, endPc := 30, insnCount := 1 },
    { startPc := 30, endPc := 36, insnCount := 6 },
    { startPc := 36, endPc := 39, insnCount := 3 }
  ]
  pcToBlock := #[
    some 0, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, none, none, none, none,
    some 1, none, none, none, none, none,
    some 2, none,
    some 3,
    some 4, none, none, none, none, none,
    some 5, none, none
  ]



/-- Base IR program shape for each verified intermediate stage of `solanaShowcaseProg`. -/
def showcaseStageProg (ops : Array (Option IrOp)) : IrProg :=
  { liftSbpf solanaShowcaseProg with ops := ops }

/-- Stage 1 (`peephole`) output slots: PC 6 identity eliminated; PC 19–20 fused into `fusedCmpBranch`. -/
def showcaseP1Ops : Array (Option IrOp) := #[
    some (.sbpf (.alu64Imm .add 10 (-64))),
    some (.sbpf (.alu64Reg .mov 6 1)),
    some (.sbpf (.alu64Imm .add 6 16)),
    some (.sbpf (.ldx .b8 2 6 0)),
    some (.sbpf (.ldx .b8 3 6 8)),
    some (.sbpf (.alu64Reg .mov 7 1)),
    some (.nop 1),
    some (.sbpf (.ldx .b8 8 7 0)),
    some (.sbpf (.ldx .b8 9 7 8)),
    some (.sbpf (.stx .b8 10 9 (-16))),
    some (.sbpf (.stx .b8 10 8 (-8))),
    some (.sbpf (.stx .b8 10 3 (-32))),
    some (.sbpf (.stx .b8 10 2 (-24))),
    some (.sbpf (.alu64Imm .lsh 2 32)),
    some (.sbpf (.alu64Imm .rsh 2 32)),
    some (.sbpf (.alu64Reg .mov 6 8)),
    some (.sbpf (.alu64Imm .lsh 6 13)),
    some (.sbpf (.alu64Imm .rsh 8 51)),
    some (.sbpf (.alu64Reg .or 8 6)),
    some (.fusedCmpBranch (.movJcc64Reg .lt 8 2 34 21) 2),
    some (.sbpf (.jcc64Reg .lt 7 2 13)),
    some (.sbpf (.ldx .b8 7 1 40)),
    some (.sbpf (.stx .b8 1 8 0)),
    some (.sbpf (.stx .b8 1 9 8)),
    some (.sbpf (.ldx .b8 4 10 (-16))),
    some (.sbpf (.ldx .b8 5 10 (-8))),
    some (.sbpf (.jcc64Imm .ne 7 2 0)),
    some (.sbpf (.alu64Imm .mov 6 0)),
    some (.sbpf (.ja 1)),
    some (.sbpf (.alu64Imm .mov 6 1)),
    some (.sbpf (.ldx .b8 4 10 (-16))),
    some (.sbpf (.ldx .b8 5 10 (-8))),
    some (.sbpf (.alu64Reg .add 4 5)),
    some (.sbpf (.stx .b8 1 6 56)),
    some (.sbpf (.alu64Reg .mov 0 4)),
    some (.sbpf .exit),
    some (.sbpf (.stImm .b8 1 56 2)),
    some (.sbpf (.alu64Imm .mov 0 1)),
    some (.sbpf .exit)
  ]

/-- Stage 2 (`normalizeAffineMemOrigins`) output slots: PC 3, 4, 7, 8 derived bases rewritten to `r1`. -/
def showcaseP2Ops : Array (Option IrOp) := #[
    some (.sbpf (.alu64Imm .add 10 (-64))),
    some (.sbpf (.alu64Reg .mov 6 1)),
    some (.sbpf (.alu64Imm .add 6 16)),
    some (.sbpf (.ldx .b8 2 1 16)),
    some (.sbpf (.ldx .b8 3 1 24)),
    some (.sbpf (.alu64Reg .mov 7 1)),
    some (.nop 1),
    some (.sbpf (.ldx .b8 8 1 0)),
    some (.sbpf (.ldx .b8 9 1 8)),
    some (.sbpf (.stx .b8 10 9 (-16))),
    some (.sbpf (.stx .b8 10 8 (-8))),
    some (.sbpf (.stx .b8 10 3 (-32))),
    some (.sbpf (.stx .b8 10 2 (-24))),
    some (.sbpf (.alu64Imm .lsh 2 32)),
    some (.sbpf (.alu64Imm .rsh 2 32)),
    some (.sbpf (.alu64Reg .mov 6 8)),
    some (.sbpf (.alu64Imm .lsh 6 13)),
    some (.sbpf (.alu64Imm .rsh 8 51)),
    some (.sbpf (.alu64Reg .or 8 6)),
    some (.fusedCmpBranch (.movJcc64Reg .lt 8 2 34 21) 2),
    some (.sbpf (.jcc64Reg .lt 7 2 13)),
    some (.sbpf (.ldx .b8 7 1 40)),
    some (.sbpf (.stx .b8 1 8 0)),
    some (.sbpf (.stx .b8 1 9 8)),
    some (.sbpf (.ldx .b8 4 10 (-16))),
    some (.sbpf (.ldx .b8 5 10 (-8))),
    some (.sbpf (.jcc64Imm .ne 7 2 0)),
    some (.sbpf (.alu64Imm .mov 6 0)),
    some (.sbpf (.ja 1)),
    some (.sbpf (.alu64Imm .mov 6 1)),
    some (.sbpf (.ldx .b8 4 10 (-16))),
    some (.sbpf (.ldx .b8 5 10 (-8))),
    some (.sbpf (.alu64Reg .add 4 5)),
    some (.sbpf (.stx .b8 1 6 56)),
    some (.sbpf (.alu64Reg .mov 0 4)),
    some (.sbpf .exit),
    some (.sbpf (.stImm .b8 1 56 2)),
    some (.sbpf (.alu64Imm .mov 0 1)),
    some (.sbpf .exit)
  ]

/-- Stage 3 (`corpusSuperoptPass`) output slots: PC 13–14 shift pair collapsed to `[.nop 1, mov32 r2, r2]`. -/
def showcaseP3Ops : Array (Option IrOp) := #[
    some (.sbpf (.alu64Imm .add 10 (-64))),
    some (.sbpf (.alu64Reg .mov 6 1)),
    some (.sbpf (.alu64Imm .add 6 16)),
    some (.sbpf (.ldx .b8 2 1 16)),
    some (.sbpf (.ldx .b8 3 1 24)),
    some (.sbpf (.alu64Reg .mov 7 1)),
    some (.nop 1),
    some (.sbpf (.ldx .b8 8 1 0)),
    some (.sbpf (.ldx .b8 9 1 8)),
    some (.sbpf (.stx .b8 10 9 (-16))),
    some (.sbpf (.stx .b8 10 8 (-8))),
    some (.sbpf (.stx .b8 10 3 (-32))),
    some (.sbpf (.stx .b8 10 2 (-24))),
    some (.nop 1),
    some (.sbpf (.alu32Reg .mov 2 2)),
    some (.sbpf (.alu64Reg .mov 6 8)),
    some (.sbpf (.alu64Imm .lsh 6 13)),
    some (.sbpf (.alu64Imm .rsh 8 51)),
    some (.sbpf (.alu64Reg .or 8 6)),
    some (.fusedCmpBranch (.movJcc64Reg .lt 8 2 34 21) 2),
    some (.sbpf (.jcc64Reg .lt 7 2 13)),
    some (.sbpf (.ldx .b8 7 1 40)),
    some (.sbpf (.stx .b8 1 8 0)),
    some (.sbpf (.stx .b8 1 9 8)),
    some (.sbpf (.ldx .b8 4 10 (-16))),
    some (.sbpf (.ldx .b8 5 10 (-8))),
    some (.sbpf (.jcc64Imm .ne 7 2 0)),
    some (.sbpf (.alu64Imm .mov 6 0)),
    some (.sbpf (.ja 1)),
    some (.sbpf (.alu64Imm .mov 6 1)),
    some (.sbpf (.ldx .b8 4 10 (-16))),
    some (.sbpf (.ldx .b8 5 10 (-8))),
    some (.sbpf (.alu64Reg .add 4 5)),
    some (.sbpf (.stx .b8 1 6 56)),
    some (.sbpf (.alu64Reg .mov 0 4)),
    some (.sbpf .exit),
    some (.sbpf (.stImm .b8 1 56 2)),
    some (.sbpf (.alu64Imm .mov 0 1)),
    some (.sbpf .exit)
  ]

/-- Stage 4 (`windowedRce`) output slots: 5 coalesced `checkedWindow` guards + 10 `fastMem*` ops. -/
def showcaseP4Ops : Array (Option IrOp) := #[
    some (.sbpf (.alu64Imm .add 10 (-64))),
    some (.sbpf (.alu64Reg .mov 6 1)),
    some (.sbpf (.alu64Imm .add 6 16)),
    some (.checkedWindow 1 0 32 false (.load .b8 2 1 16)),
    some (.fastMemLoad .b8 3 1 24),
    some (.sbpf (.alu64Reg .mov 7 1)),
    some (.nop 1),
    some (.fastMemLoad .b8 8 1 0),
    some (.fastMemLoad .b8 9 1 8),
    some (.checkedWindow 10 (-32) 32 true (.storeReg .b8 10 9 (-16))),
    some (.fastMemStoreReg .b8 10 8 (-8)),
    some (.fastMemStoreReg .b8 10 3 (-32)),
    some (.fastMemStoreReg .b8 10 2 (-24)),
    some (.nop 1),
    some (.sbpf (.alu32Reg .mov 2 2)),
    some (.sbpf (.alu64Reg .mov 6 8)),
    some (.sbpf (.alu64Imm .lsh 6 13)),
    some (.sbpf (.alu64Imm .rsh 8 51)),
    some (.sbpf (.alu64Reg .or 8 6)),
    some (.fusedCmpBranch (.movJcc64Reg .lt 8 2 34 21) 2),
    some (.sbpf (.jcc64Reg .lt 7 2 13)),
    some (.checkedWindow 1 0 48 true (.load .b8 7 1 40)),
    some (.fastMemStoreReg .b8 1 8 0),
    some (.fastMemStoreReg .b8 1 9 8),
    some (.checkedWindow 10 (-16) 16 false (.load .b8 4 10 (-16))),
    some (.fastMemLoad .b8 5 10 (-8)),
    some (.sbpf (.jcc64Imm .ne 7 2 0)),
    some (.sbpf (.alu64Imm .mov 6 0)),
    some (.sbpf (.ja 1)),
    some (.sbpf (.alu64Imm .mov 6 1)),
    some (.checkedWindow 10 (-16) 16 false (.load .b8 4 10 (-16))),
    some (.fastMemLoad .b8 5 10 (-8)),
    some (.sbpf (.alu64Reg .add 4 5)),
    some (.sbpf (.stx .b8 1 6 56)),
    some (.sbpf (.alu64Reg .mov 0 4)),
    some (.sbpf .exit),
    some (.sbpf (.stImm .b8 1 56 2)),
    some (.sbpf (.alu64Imm .mov 0 1)),
    some (.sbpf .exit)
  ]

/-- Stage 5 (`dynamicFrame`) output slots: PC 0 hoisted to `frameBump` + 4 stack spills on `fastStackStoreReg`. -/
def showcaseP5Ops : Array (Option IrOp) := #[
    some (.frameBump (-64) (-32) 32 true),
    some (.sbpf (.alu64Reg .mov 6 1)),
    some (.sbpf (.alu64Imm .add 6 16)),
    some (.checkedWindow 1 0 32 false (.load .b8 2 1 16)),
    some (.fastMemLoad .b8 3 1 24),
    some (.sbpf (.alu64Reg .mov 7 1)),
    some (.nop 1),
    some (.fastMemLoad .b8 8 1 0),
    some (.fastMemLoad .b8 9 1 8),
    some (.fastStackStoreReg .b8 9 (-16)),
    some (.fastStackStoreReg .b8 8 (-8)),
    some (.fastStackStoreReg .b8 3 (-32)),
    some (.fastStackStoreReg .b8 2 (-24)),
    some (.nop 1),
    some (.sbpf (.alu32Reg .mov 2 2)),
    some (.sbpf (.alu64Reg .mov 6 8)),
    some (.sbpf (.alu64Imm .lsh 6 13)),
    some (.sbpf (.alu64Imm .rsh 8 51)),
    some (.sbpf (.alu64Reg .or 8 6)),
    some (.fusedCmpBranch (.movJcc64Reg .lt 8 2 34 21) 2),
    some (.sbpf (.jcc64Reg .lt 7 2 13)),
    some (.checkedWindow 1 0 48 true (.load .b8 7 1 40)),
    some (.fastMemStoreReg .b8 1 8 0),
    some (.fastMemStoreReg .b8 1 9 8),
    some (.checkedWindow 10 (-16) 16 false (.load .b8 4 10 (-16))),
    some (.fastMemLoad .b8 5 10 (-8)),
    some (.sbpf (.jcc64Imm .ne 7 2 0)),
    some (.sbpf (.alu64Imm .mov 6 0)),
    some (.sbpf (.ja 1)),
    some (.sbpf (.alu64Imm .mov 6 1)),
    some (.checkedWindow 10 (-16) 16 false (.load .b8 4 10 (-16))),
    some (.fastMemLoad .b8 5 10 (-8)),
    some (.sbpf (.alu64Reg .add 4 5)),
    some (.sbpf (.stx .b8 1 6 56)),
    some (.sbpf (.alu64Reg .mov 0 4)),
    some (.sbpf .exit),
    some (.sbpf (.stImm .b8 1 56 2)),
    some (.sbpf (.alu64Imm .mov 0 1)),
    some (.sbpf .exit)
  ]

/-- Stage 6 (`spillForward`) output slots: PC 13 `.nop 1` rewritten to `mov r0, r2` spill cache. -/
def showcaseP6Ops : Array (Option IrOp) := #[
    some (.frameBump (-64) (-32) 32 true),
    some (.sbpf (.alu64Reg .mov 6 1)),
    some (.sbpf (.alu64Imm .add 6 16)),
    some (.checkedWindow 1 0 32 false (.load .b8 2 1 16)),
    some (.fastMemLoad .b8 3 1 24),
    some (.sbpf (.alu64Reg .mov 7 1)),
    some (.nop 1),
    some (.fastMemLoad .b8 8 1 0),
    some (.fastMemLoad .b8 9 1 8),
    some (.fastStackStoreReg .b8 9 (-16)),
    some (.fastStackStoreReg .b8 8 (-8)),
    some (.fastStackStoreReg .b8 3 (-32)),
    some (.fastStackStoreReg .b8 2 (-24)),
    some (.sbpf (.alu64Reg .mov 0 2)),
    some (.sbpf (.alu32Reg .mov 2 2)),
    some (.sbpf (.alu64Reg .mov 6 8)),
    some (.sbpf (.alu64Imm .lsh 6 13)),
    some (.sbpf (.alu64Imm .rsh 8 51)),
    some (.sbpf (.alu64Reg .or 8 6)),
    some (.fusedCmpBranch (.movJcc64Reg .lt 8 2 34 21) 2),
    some (.sbpf (.jcc64Reg .lt 7 2 13)),
    some (.checkedWindow 1 0 48 true (.load .b8 7 1 40)),
    some (.fastMemStoreReg .b8 1 8 0),
    some (.fastMemStoreReg .b8 1 9 8),
    some (.checkedWindow 10 (-16) 16 false (.load .b8 4 10 (-16))),
    some (.fastMemLoad .b8 5 10 (-8)),
    some (.sbpf (.jcc64Imm .ne 7 2 0)),
    some (.sbpf (.alu64Imm .mov 6 0)),
    some (.sbpf (.ja 1)),
    some (.sbpf (.alu64Imm .mov 6 1)),
    some (.checkedWindow 10 (-16) 16 false (.load .b8 4 10 (-16))),
    some (.fastMemLoad .b8 5 10 (-8)),
    some (.sbpf (.alu64Reg .add 4 5)),
    some (.sbpf (.stx .b8 1 6 56)),
    some (.sbpf (.alu64Reg .mov 0 4)),
    some (.sbpf .exit),
    some (.sbpf (.stImm .b8 1 56 2)),
    some (.sbpf (.alu64Imm .mov 0 1)),
    some (.sbpf .exit)
  ]

private theorem irProg_eq_of_fields {p q : IrProg}
    (hver : p.version = q.version) (hent : p.entryPc = q.entryPc)
    (hnum : p.numSlots = q.numSlots) (hops : p.ops = q.ops)
    (hlead : p.isLeader = q.isLeader) : p = q := by
  cases p; cases q; simp_all

/-- Kernel-checked Stage 1 transition (`peephole`). -/
theorem showcase_stage1 : peephole (liftSbpf solanaShowcaseProg) = showcaseStageProg showcaseP1Ops := by
  apply irProg_eq_of_fields <;> first | rfl | (unfold showcaseStageProg; decide +kernel)

/-- Kernel-checked Stage 2 transition (`normalizeAffineMemOrigins`). -/
theorem showcase_stage2 :
    normalizeAffineMemOrigins (showcaseStageProg showcaseP1Ops) = showcaseStageProg showcaseP2Ops := by
  apply irProg_eq_of_fields <;> first | rfl | (unfold showcaseStageProg; decide +kernel)

/-- Kernel-checked Stage 3 transition (`corpusSuperoptPass`). -/
theorem showcase_stage3 :
    corpusSuperoptPass (showcaseStageProg showcaseP2Ops) = showcaseStageProg showcaseP3Ops := by
  apply irProg_eq_of_fields <;> first | rfl | (unfold showcaseStageProg; decide +kernel)

/-- Kernel-checked Stage 4 transition (`windowedRce`). -/
theorem showcase_stage4 :
    windowedRce (showcaseStageProg showcaseP3Ops) = showcaseStageProg showcaseP4Ops := by
  apply irProg_eq_of_fields <;> first | rfl | (unfold showcaseStageProg; decide +kernel)

/-- Kernel-checked Stage 5 transition (`dynamicFrame`). -/
theorem showcase_stage5 :
    dynamicFrame (showcaseStageProg showcaseP4Ops) = showcaseStageProg showcaseP5Ops := by
  apply irProg_eq_of_fields <;> first | rfl | (unfold showcaseStageProg; decide +kernel)

/-- Kernel-checked Stage 6 transition (`spillForward`). -/
theorem showcase_stage6 :
    spillForward (showcaseStageProg showcaseP5Ops) = showcaseStageProg showcaseP6Ops := by
  apply irProg_eq_of_fields <;> first | rfl | (unfold showcaseStageProg; decide +kernel)

/-- Exact 6-pass composed output of `optimizeSbpfFull solanaShowcaseProg`. -/
theorem optimizeSbpfFull_solanaShowcase_eq :
    optimizeSbpfFull solanaShowcaseProg = showcaseStageProg showcaseP6Ops := by
  unfold optimizeSbpfFull
  rw [optimizeIrFull_eq, showcase_stage1, showcase_stage2, showcase_stage3, showcase_stage4, showcase_stage5, showcase_stage6]

/-- Exact intermediate-stage telemetry for `solanaShowcaseProg`: every single pass fires! -/
theorem solanaShowcase_exact_stats :
    collectFullPipelineStats (liftSbpf solanaShowcaseProg) =
      { totalSlots           := 39
        nopEliminations      := 1
        fusedCmpBranches     := 1
        affineRewrites       := 4
        corpusShiftCollapses := 1
        checkedWindows       := 5
        fastMemOps           := 10
        frameBumps           := 1
        fastStackOps         := 4
        u128AddCount         := 0
        u128SubCount         := 0
        spillStats           :=
          { totalSlots                  := 39
            renamedWebs                 := 0
            nopSpillCaches              := 1
            stackLoadsBefore            := 4
            stackLoadsAfter             := 4
            stackLoadsEliminated        := 0
            stackStoresBefore           := 4
            stackStoresAfter            := 4
            redundantStoresEliminated   := 0
            overwrittenStoresEliminated := 0 }
        superStats           :=
          { totalSlots       := 39
            rot64Count       := 1
            rot32Count       := 0
            csel64Count      := 1
            ubfx64Count      := 0
            shiftAdd64Count  := 0
            loadPair64Count  := 4
            storePair64Count := 3
            fusedSlotsSaved  := 13 } } := by
  unfold collectFullPipelineStats
  simp only [showcase_stage1, showcase_stage2, showcase_stage3, showcase_stage4, showcase_stage5,
    showcase_stage6]
  decide +kernel

set_option maxRecDepth 8192 in
/-- Concrete 64-byte Solana account input (`flags = 0` commit path). -/
def showcaseInput : ByteArray :=
  Trjitt.Examples.SolanaVault.packU64Fields [1000, 2000, 50, 100, 0, 0, 7, 0]

/-- Concrete initial Solana VM state (`r1 = 0x4_0000_0000`, `r10 = 0x2_0000_0080`, `cu = 1000`). -/
def showcaseInitVm : VmState :=
  Trjitt.Examples.SolanaVault.mkSolanaState showcaseInput 1000 0 0

/-- **All-Pass Simultaneous Non-Vacuity Crown Theorem (`optimizeSbpfFull_nonVacuous_all_passes_fire`):**
    Certifies on a single concrete Solana sBPF v1 program that:
    1. `peephole` fires (identity elimination AND dead-temp branch fusion),
    2. `normalizeAffineMemOrigins` fires (4 derived-pointer rewrites),
    3. `corpusSuperoptPass` fires (shift-pair zero-extension collapse),
    4. `windowedRce` fires (coalesced `checkedWindow`s + `fastMem*` ops),
    5. `dynamicFrame` fires (`frameBump` + `fastStack*` ops),
    6. `spillForward` fires (dead-register spill cache at PC 13),
    7. `superInsnPass` fires (`rot64`, `csel64`, `checkedLoadPair64`, `fastLoadPair64`, `fastStorePair64`), AND
    8. `optimizeSbpfFullSuper` executes end-to-end against `Sbpf.runFuel` with bit-exact `OutcomeObsEq`,
       halting `.ok` with `r0 = 3000` and remaining `cu = 965` (`1000 - 35`) on both sides! -/
theorem optimizeSbpfFull_nonVacuous_all_passes_fire :
    let stats := collectFullPipelineStats (liftSbpf solanaShowcaseProg)
    stats.nopEliminations > 0 ∧
    stats.fusedCmpBranches > 0 ∧
    stats.affineRewrites > 0 ∧
    stats.corpusShiftCollapses > 0 ∧
    stats.checkedWindows > 0 ∧
    stats.fastMemOps > 0 ∧
    stats.frameBumps > 0 ∧
    stats.fastStackOps > 0 ∧
    stats.spillStats.nopSpillCaches > 0 ∧
    stats.superStats.rot64Count > 0 ∧
    stats.superStats.csel64Count > 0 ∧
    stats.superStats.loadPair64Count > 0 ∧
    stats.superStats.storePair64Count > 0 ∧
    OutcomeObsEq
      (runSuperFuel (optimizeSbpfFullSuper solanaShowcaseProg) defaultSyscallHandler 100 showcaseInitVm)
      (Trjitt.Sbpf.runFuel solanaShowcaseProg defaultSyscallHandler 100 showcaseInitVm) ∧
    (∃ sOrig sOpt : VmState,
      Trjitt.Sbpf.runFuel solanaShowcaseProg defaultSyscallHandler 100 showcaseInitVm = .halt .ok sOrig ∧
      runSuperFuel (optimizeSbpfFullSuper solanaShowcaseProg) defaultSyscallHandler 100 showcaseInitVm = .halt .ok sOpt ∧
      sOrig.getReg 0 = 3000 ∧ sOpt.getReg 0 = 3000 ∧
      sOrig.cu = 965 ∧ sOpt.cu = 965 ∧ sOrig.mem = sOpt.mem ∧ sOrig.frames = sOpt.frames) := by
  dsimp only
  have hstats := solanaShowcase_exact_stats
  refine ⟨by rw [hstats]; decide, by rw [hstats]; decide, by rw [hstats]; decide,
    by rw [hstats]; decide, by rw [hstats]; decide, by rw [hstats]; decide,
    by rw [hstats]; decide, by rw [hstats]; decide, by rw [hstats]; decide,
    by rw [hstats]; decide, by rw [hstats]; decide, by rw [hstats]; decide,
    by rw [hstats]; decide,
    optimizeSbpfFullSuper_sound solanaShowcaseProg defaultSyscallHandler_pcWf 100 showcaseInitVm
      (by unfold RegsWf showcaseInitVm Trjitt.Examples.SolanaVault.mkSolanaState; decide) rfl rfl, ?_⟩
  have horigChk :
      (match Trjitt.Sbpf.runFuel solanaShowcaseProg defaultSyscallHandler 100 showcaseInitVm with
       | .halt .ok s => s.getReg 0 == 3000 && s.cu == 965
       | _ => false) = true := by decide +kernel
  cases horig : Trjitt.Sbpf.runFuel solanaShowcaseProg defaultSyscallHandler 100 showcaseInitVm with
  | cont _ => simp [horig] at horigChk
  | halt code sOrig =>
    cases code with
    | outOfCompute | divByZeroOrOverflow | accessViolation | callDepthExceeded
    | invalidCallTarget | executionOverrun | syscallAbort => simp [horig] at horigChk
    | ok =>
      simp only [horig, Bool.and_eq_true, beq_iff_eq] at horigChk
      obtain ⟨hr0Orig, hcuOrig⟩ := horigChk
      obtain ⟨sOpt, hopt, _hpc, hcu, hfr, hmem, hr0⟩ :=
        optimizeSbpfFullSuper_preserves_halt solanaShowcaseProg defaultSyscallHandler_pcWf 100 showcaseInitVm
          (by unfold RegsWf showcaseInitVm Trjitt.Examples.SolanaVault.mkSolanaState; decide) rfl rfl horig
      have hoptChk :
          (match runSuperFuel (optimizeSbpfFullSuper solanaShowcaseProg) defaultSyscallHandler 100 showcaseInitVm with
           | .halt .ok s => s.getReg 0 == 3000 && s.cu == 965
           | _ => false) = true := by decide +kernel
      rw [hopt] at hoptChk
      simp only [beq_iff_eq, Bool.and_eq_true] at hoptChk
      exact ⟨sOrig, sOpt, rfl, hopt, hr0Orig, hoptChk.1, hcuOrig, hoptChk.2, hmem.symm, hfr.symm⟩

set_option maxRecDepth 4096 in
/-- Concrete Orca/SPL `u128` addition carry-diamond as a verified sBPF v0 program. -/
def orcaU128AddProg : VerifiedProgram where
  version  := .v0
  entryPc  := 0
  numSlots := 5
  insns    := #[
    some (.alu64Reg .add 2 4),
    some (.jcc64Reg .ge 2 4 1),
    some (.alu64Imm .add 3 1),
    some (.alu64Reg .add 3 5),
    some .exit
  ]
  isLeader := #[true, false, true, true, false]
  blocks   := #[
    { startPc := 0, endPc := 2, insnCount := 2 },
    { startPc := 2, endPc := 3, insnCount := 1 },
    { startPc := 3, endPc := 5, insnCount := 2 }
  ]
  pcToBlock := #[some 0, none, some 1, some 2, none]

/-- **Non-Vacuity Witness for the `u128` Carry-Chain Terminal Pass (`optimizeSbpfFullCarry_nonVacuous_u128_fires`):**
    Running the full 6-pass IR pipeline before `u128CarryPass` still recovers the branchless
    128-bit carry chain (`(1, 0)`), executes with exact data-dependent CU metering (`95` remaining
    CUs on carry = 1), and matches `Sbpf.runFuel` via `OutcomeObsEq`! -/
theorem optimizeSbpfFullCarry_nonVacuous_u128_fires :
    countU128CarryOps (optimizeSbpfFullCarry orcaU128AddProg) = (1, 0) ∧
    (let stCarry : VmState :=
       { regs := #[0, 0, 0xFFFFFFFFFFFFFFFF, 5, 1, 7, 0, 0, 0, 0, 0], pc := 0, cu := 100, frames := #[], mem := default }
     OutcomeObsEq
       (runCarryFuel (optimizeSbpfFullCarry orcaU128AddProg) defaultSyscallHandler 10 stCarry)
       (Trjitt.Sbpf.runFuel orcaU128AddProg defaultSyscallHandler 10 stCarry) ∧
     ∃ sOrig sOpt : VmState,
       Trjitt.Sbpf.runFuel orcaU128AddProg defaultSyscallHandler 10 stCarry = .halt .ok sOrig ∧
       runCarryFuel (optimizeSbpfFullCarry orcaU128AddProg) defaultSyscallHandler 10 stCarry = .halt .ok sOpt ∧
       (sOrig.getReg 2, sOrig.getReg 3, sOrig.cu) = (0, 13, 95) ∧
       (sOpt.getReg 2, sOpt.getReg 3, sOpt.cu) = (0, 13, 95)) := by
  refine ⟨by decide +kernel, ?_⟩
  dsimp only
  have hwf : RegsWf ({ regs := #[0, 0, 0xFFFFFFFFFFFFFFFF, 5, 1, 7, 0, 0, 0, 0, 0],
                        pc := 0, cu := 100, frames := #[], mem := default } : VmState) := by
    unfold RegsWf; decide
  refine ⟨optimizeSbpfFullCarry_sound orcaU128AddProg defaultSyscallHandler_pcWf 10 _ hwf rfl rfl, ?_⟩
  have horigChk :
      (match Trjitt.Sbpf.runFuel orcaU128AddProg defaultSyscallHandler 10
          { regs := #[0, 0, 0xFFFFFFFFFFFFFFFF, 5, 1, 7, 0, 0, 0, 0, 0], pc := 0, cu := 100, frames := #[], mem := default } with
       | .halt .ok s => (s.getReg 2 == 0 && s.getReg 3 == 13) && s.cu == 95
       | _ => false) = true := by decide +kernel
  have hoptChk :
      (match runCarryFuel (optimizeSbpfFullCarry orcaU128AddProg) defaultSyscallHandler 10
          { regs := #[0, 0, 0xFFFFFFFFFFFFFFFF, 5, 1, 7, 0, 0, 0, 0, 0], pc := 0, cu := 100, frames := #[], mem := default } with
       | .halt .ok s => (s.getReg 2 == 0 && s.getReg 3 == 13) && s.cu == 95
       | _ => false) = true := by decide +kernel
  cases horig : Trjitt.Sbpf.runFuel orcaU128AddProg defaultSyscallHandler 10
      { regs := #[0, 0, 0xFFFFFFFFFFFFFFFF, 5, 1, 7, 0, 0, 0, 0, 0], pc := 0, cu := 100, frames := #[], mem := default } with
  | cont _ => simp [horig] at horigChk
  | halt code sOrig =>
    cases code with
    | outOfCompute | divByZeroOrOverflow | accessViolation | callDepthExceeded
    | invalidCallTarget | executionOverrun | syscallAbort => simp [horig] at horigChk
    | ok =>
      simp only [horig, Bool.and_eq_true, beq_iff_eq] at horigChk
      cases hopt : runCarryFuel (optimizeSbpfFullCarry orcaU128AddProg) defaultSyscallHandler 10
          { regs := #[0, 0, 0xFFFFFFFFFFFFFFFF, 5, 1, 7, 0, 0, 0, 0, 0], pc := 0, cu := 100, frames := #[], mem := default } with
      | cont _ => simp [hopt] at hoptChk
      | halt cOpt sOpt =>
        cases cOpt with
        | outOfCompute | divByZeroOrOverflow | accessViolation | callDepthExceeded
        | invalidCallTarget | executionOverrun | syscallAbort => simp [hopt] at hoptChk
        | ok =>
          simp only [hopt, Bool.and_eq_true, beq_iff_eq] at hoptChk
          refine ⟨sOrig, sOpt, rfl, rfl, ?_, ?_⟩
          · simp [horigChk.1.1, horigChk.1.2, horigChk.2]
          · simp [hoptChk.1.1, hoptChk.1.2, hoptChk.2]

/-! ## Section 7: Compile-Time 3-Axiom Allowlist Gates (`#trjitt_verify_axioms`) -/

#trjitt_verify_axioms irProg_eq_of_fields
#trjitt_verify_axioms VerifiedIrPass.compose
#trjitt_verify_axioms VerifiedIrPass.seq
#trjitt_verify_axioms VerifiedIrPass.peephole
#trjitt_verify_axioms VerifiedIrPass.normalizeAffineMemOrigins
#trjitt_verify_axioms VerifiedIrPass.corpusSuperopt
#trjitt_verify_axioms VerifiedIrPass.windowedRce
#trjitt_verify_axioms VerifiedIrPass.dynamicFrame
#trjitt_verify_axioms VerifiedIrPass.spillForward
#trjitt_verify_axioms fullPipeline
#trjitt_verify_axioms optimizeIrFull_eq
#trjitt_verify_axioms optimizeIrFull_entryPc
#trjitt_verify_axioms optimizeIrFull_sound
#trjitt_verify_axioms optimizeSbpfFull_sound
#trjitt_verify_axioms optimizeSbpfFull_sound_default
#trjitt_verify_axioms optimizeSbpfFull_sound_solanaBuiltin
#trjitt_verify_axioms optimizeSbpfFull_preserves_halt
#trjitt_verify_axioms optimizeSbpfFullSuper_sound
#trjitt_verify_axioms optimizeSbpfFullSuper_preserves_halt
#trjitt_verify_axioms optimizeSbpfFullCarry_sound
#trjitt_verify_axioms optimizeSbpfFullWithPolicy_sound
#trjitt_verify_axioms executeFullSpeculative_sound
#trjitt_verify_axioms showcase_stage1
#trjitt_verify_axioms showcase_stage2
#trjitt_verify_axioms showcase_stage3
#trjitt_verify_axioms showcase_stage4
#trjitt_verify_axioms showcase_stage5
#trjitt_verify_axioms showcase_stage6
#trjitt_verify_axioms optimizeSbpfFull_solanaShowcase_eq
#trjitt_verify_axioms solanaShowcase_exact_stats
#trjitt_verify_axioms optimizeSbpfFull_nonVacuous_all_passes_fire
#trjitt_verify_axioms optimizeSbpfFullCarry_nonVacuous_u128_fires

end Trjitt.Pass.FullPipeline
