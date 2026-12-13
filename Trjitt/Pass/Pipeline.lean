/-
  Trjitt.Pass.Pipeline
  Composed Universally Verified (`∀ prog`) sBPF v0..v3 Optimization Pipeline:
    `liftSbpf >>> peephole >>> windowedRce >>> dynamicFrame`

  Zero runtime translation validation, zero `sorry`, zero `bv_decide`, zero `native_decide`,
  zero custom axioms — strictly `[propext, Classical.choice, Quot.sound]`.
-/

import Trjitt.Pass.Ir
import Trjitt.Pass.Peephole
import Trjitt.Pass.WindowedRce
import Trjitt.Pass.DynamicFrame

namespace Trjitt.Pass.Pipeline

open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Pass.Peephole
open Trjitt.Pass.WindowedRce
open Trjitt.Pass.DynamicFrame

/-! ### 1. Composed Optimization Pipeline (`optimizeIr` & `optimizeSbpf`) -/

/-- Composed IR optimization pipeline: `peephole >>> windowedRce >>> dynamicFrame`. -/
def optimizeIr (prog : IrProg) : IrProg :=
  dynamicFrame (windowedRce (peephole prog))

/-- End-to-end verified sBPF v0..v3 optimizer:
    `liftSbpf >>> peephole >>> windowedRce >>> dynamicFrame`. -/
def optimizeSbpf (prog : VerifiedProgram) : IrProg :=
  optimizeIr (liftSbpf prog)

/-! ### 2. Pass Telemetry & Statistics -/

/-- Summary counts of optimizations applied across all 3 universal passes. -/
structure PipelineStats where
  totalSlots        : Nat
  nopEliminations   : Nat
  fusedCmpBranches  : Nat
  checkedWindows    : Nat
  fastMemOps        : Nat
  frameBumps        : Nat
  fastStackOps      : Nat
  deriving Repr, BEq, DecidableEq

/-- Collect exact pass transformation counts from an optimized `IrProg`. -/
def collectPipelineStats (prog : IrProg) : PipelineStats :=
  let (nops, fused) := countPeepholeOps prog
  let (cws, fms)    := countWindowedOps prog
  let (fbs, fss)    := countDynamicFrameOps prog
  { totalSlots       := prog.numSlots
    nopEliminations  := nops
    fusedCmpBranches := fused
    checkedWindows   := cws
    fastMemOps       := fms
    frameBumps       := fbs
    fastStackOps     := fss }

/-! ### 3. Top-Level Universal All-Programs Soundness Theorems -/

/-- **Universal IR Pipeline Soundness (`optimizeIr_sound`):**
    Composing `peephole`, `windowedRce`, and `dynamicFrame` preserves exact observable
    execution semantics (`OutcomeObsEq`) for ALL IR programs `prog`, well-formed syscall
    handlers `sys`, fuel `fuel`, and architectural VM states `st`. -/
theorem optimizeIr_sound (prog : IrProg) {sys : SyscallHandler} (hsys : SyscallWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st) :
    OutcomeObsEq (runIrFuel (optimizeIr prog) sys fuel st) (runIrFuel prog sys fuel st) := by
  unfold optimizeIr
  rw [dynamicFrame_sound, windowedRce_sound]
  exact peephole_sound prog hsys fuel st hwf

/-- **Crown Universal All-Programs Compiler Theorem (`optimizeSbpf_sound`):**
    For ALL sBPF `v0..v3` programs `prog : Sbpf.VerifiedProgram`, ALL well-formed syscall
    handlers `sys`, ALL fuel `fuel`, and ALL architectural VM states `st` (`11 ≤ st.regs.size`),
    executing the fully optimized IR `optimizeSbpf prog` (`liftSbpf >>> peephole >>> windowedRce >>> dynamicFrame`)
    produces the exact same `ExitCode`, exact same remaining Solana consensus CU `cu`,
    exact same guest memory `mem`, exact same `frames`, exact same `pc`, and (on `.halt .ok`)
    exact same return register `r0` as `Sbpf.runFuel prog sys fuel st`! -/
theorem optimizeSbpf_sound (prog : VerifiedProgram) {sys : SyscallHandler} (hsys : SyscallWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st) :
    OutcomeObsEq (runIrFuel (optimizeSbpf prog) sys fuel st) (Sbpf.runFuel prog sys fuel st) := by
  unfold optimizeSbpf
  have h := optimizeIr_sound (liftSbpf prog) hsys fuel st hwf
  rw [liftSbpf_exact] at h
  exact h

/-- Specialized universal theorem for `defaultSyscallHandler`. -/
theorem optimizeSbpf_sound_default (prog : VerifiedProgram) (fuel : Nat) (st : VmState)
    (hwf : RegsWf st) :
    OutcomeObsEq
      (runIrFuel (optimizeSbpf prog) defaultSyscallHandler fuel st)
      (Sbpf.runFuel prog defaultSyscallHandler fuel st) :=
  optimizeSbpf_sound prog defaultSyscallHandler_wf fuel st hwf

/-- Explicit Solana consensus corollary: if unoptimized `Sbpf.runFuel` halts with `(code, sOrig)`,
    then `optimizeSbpf` halts with the EXACT same `code`, `pc`, `cu`, `frames`, `mem`, and
    return value `r0` (on `.ok`)! -/
theorem optimizeSbpf_preserves_halt (prog : VerifiedProgram) {sys : SyscallHandler}
    (hsys : SyscallWf sys) (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    {code : ExitCode} {sOrig : VmState}
    (hrun : Sbpf.runFuel prog sys fuel st = .halt code sOrig) :
    ∃ sOpt : VmState,
      runIrFuel (optimizeSbpf prog) sys fuel st = .halt code sOpt ∧
      sOpt.pc = sOrig.pc ∧
      sOpt.cu = sOrig.cu ∧
      sOpt.frames = sOrig.frames ∧
      sOpt.mem = sOrig.mem ∧
      (code = .ok → sOpt.getReg 0 = sOrig.getReg 0) := by
  have hobs := optimizeSbpf_sound prog hsys fuel st hwf
  rw [hrun] at hobs
  cases hopt : runIrFuel (optimizeSbpf prog) sys fuel st with
  | cont _ => simp [hopt, OutcomeObsEq] at hobs
  | halt cOpt sOpt =>
    simp only [hopt, OutcomeObsEq] at hobs
    obtain ⟨hc, hpc, hcu, hfr, hmem, hr0⟩ := hobs
    subst hc
    exact ⟨sOpt, rfl, hpc, hcu, hfr, hmem, hr0⟩

end Trjitt.Pass.Pipeline
