/-
  Trjitt.Pass.FullPipeline
  Unified All-Pass Universal (`∀ prog`) sBPF v0..v3 Optimization & Lowering Stack:

    `liftSbpf >>> peephole >>> normalizeAffineMemOrigins >>> corpusSuperoptPass >>> windowedRce >>> dynamicFrame`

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
open Trjitt.SvmSyscalls

/-! ## Section 1: Unified Syscall Well-Formedness Contract & Pass Bridges -/

set_option maxRecDepth 8192 in
/-- **Unified Syscall Well-Formedness (`FullSyscallWf`):**
    Combines architectural register-file preservation (`SyscallWf`) with program-counter and
    call-stack preservation across every continuing syscall — the exact contract required to
    compose control-flow-preserving passes (`normalizeAffineMemOrigins`, `corpusSuperoptPass`)
    with register-preserving passes (`peephole`, `windowedRce`, `dynamicFrame`, `superInsnPass`,
    `u128CarryPass`, and arbitrary learned pass schedules). -/
structure FullSyscallWf (sys : SyscallHandler) : Prop where
  regsWf : SyscallWf sys
  pc_frames : ∀ (hash : UInt32) (st st' : VmState),
    RegsWf st → sys hash st = .cont st' → st'.pc = st.pc ∧ st'.frames = st.frames

/-- Every `FullSyscallWf` handler satisfies the base `SyscallWf` register-file contract. -/
theorem FullSyscallWf.toSyscallWf {sys : SyscallHandler} (h : FullSyscallWf sys) : SyscallWf sys :=
  h.regsWf

/-- Bridge from `FullSyscallWf` to `SpaceAge1Pass.SyscallPcWf`. -/
theorem FullSyscallWf.toSpaceAgePcWf {sys : SyscallHandler} (h : FullSyscallWf sys) :
    SpaceAge1Pass.SyscallPcWf sys :=
  fun hash st st' hwf hs => ⟨h.regsWf hash st st' hwf hs, (h.pc_frames hash st st' hwf hs).1,
    (h.pc_frames hash st st' hwf hs).2⟩

/-- Bridge from `FullSyscallWf` to `CorpusSuperopt.SyscallPcWf`. -/
theorem FullSyscallWf.toCorpusPcWf {sys : SyscallHandler} (h : FullSyscallWf sys) :
    CorpusSuperopt.SyscallPcWf sys :=
  ⟨h.regsWf, h.pc_frames⟩

/-- Bridge from `FullSyscallWf` to `SpillForward.SyscallPcWf`. -/
theorem FullSyscallWf.toSpillForwardPcWf {sys : SyscallHandler} (h : FullSyscallWf sys) :
    SpillForward.SyscallPcWf sys :=
  fun hash st st' hwf hs => ⟨h.regsWf hash st st' hwf hs, (h.pc_frames hash st st' hwf hs).1,
    (h.pc_frames hash st st' hwf hs).2⟩

/-- Bridge from `SpaceAge1Pass.SyscallPcWf` to `FullSyscallWf`. -/
theorem FullSyscallWf.ofSpaceAgePcWf {sys : SyscallHandler} (h : SpaceAge1Pass.SyscallPcWf sys) :
    FullSyscallWf sys :=
  ⟨h.toSyscallWf, fun hash st st' hwf hs => ⟨(h hash st st' hwf hs).2.1, (h hash st st' hwf hs).2.2⟩⟩

/-- Bridge from `CorpusSuperopt.SyscallPcWf` to `FullSyscallWf`. -/
theorem FullSyscallWf.ofCorpusPcWf {sys : SyscallHandler} (h : CorpusSuperopt.SyscallPcWf sys) :
    FullSyscallWf sys :=
  ⟨h.toSyscallWf, h.pc_frames⟩

/-- `SpaceAge1Pass.SyscallPcWf` and `CorpusSuperopt.SyscallPcWf` are equivalent. -/
theorem spaceAgePcWf_iff_corpusPcWf (sys : SyscallHandler) :
    SpaceAge1Pass.SyscallPcWf sys ↔ CorpusSuperopt.SyscallPcWf sys :=
  ⟨fun h => (FullSyscallWf.ofSpaceAgePcWf h).toCorpusPcWf,
   fun h => (FullSyscallWf.ofCorpusPcWf h).toSpaceAgePcWf⟩

/-- The empty `defaultSyscallHandler` (which never returns `.cont`) satisfies `FullSyscallWf`. -/
theorem defaultSyscallHandler_fullWf : FullSyscallWf defaultSyscallHandler :=
  ⟨defaultSyscallHandler_wf, fun _ _ _ _ h => nomatch h⟩

private theorem consumeCu_pc_frames {st st1 : VmState} {cost : UInt64}
    (h : consumeCu st cost = some st1) : st1.pc = st.pc ∧ st1.frames = st.frames := by
  unfold consumeCu at h
  split at h
  · cases h
  · injection h with h; subst h; exact ⟨rfl, rfl⟩

private theorem handleSysvarSyscall_pc_frames (hash : UInt32) (st st' : VmState)
    (hsys : handleSysvarSyscall hash st = .cont st') :
    st'.pc = st.pc ∧ st'.frames = st.frames := by
  unfold handleSysvarSyscall at hsys
  dsimp only at hsys
  split at hsys
  · cases hc : consumeCu st 124 with
    | none => simp only [hc] at hsys; cases hsys
    | some st1 =>
      simp only [hc] at hsys
      split at hsys
      · cases hsys
      · cases hw : writeGuestSlice st1.mem (st.getReg 1) defaultRentInMem with
        | none => simp only [hw] at hsys; cases hsys
        | some mem' =>
          simp only [hw] at hsys; injection hsys with hsys; subst hsys
          exact consumeCu_pc_frames (st1 := st1) hc
  · split at hsys
    · cases hc : consumeCu st 140 with
      | none => simp only [hc] at hsys; cases hsys
      | some st1 =>
        simp only [hc] at hsys
        split at hsys
        · cases hsys
        · cases hw : writeGuestSlice st1.mem (st.getReg 1) defaultClockBytes with
          | none => simp only [hw] at hsys; cases hsys
          | some mem' =>
            simp only [hw] at hsys; injection hsys with hsys; subst hsys
            exact consumeCu_pc_frames (st1 := st1) hc
    · split at hsys
      · cases hc : consumeCu st (100 + memOpCuCost (st.getReg 4)) with
        | none => simp only [hc] at hsys; cases hsys
        | some st1 =>
          simp only [hc] at hsys
          split at hsys
          · cases hsys
          · cases hr : readGuestSlice st1.mem (st.getReg 1) 32 with
            | none => simp only [hr] at hsys; cases hsys
            | some idBytes =>
              simp only [hr] at hsys
              split at hsys
              · cases hsys
              · split at hsys
                · injection hsys with hsys; subst hsys
                  exact consumeCu_pc_frames (st1 := st1) hc
                · split at hsys
                  · injection hsys with hsys; subst hsys
                    exact consumeCu_pc_frames (st1 := st1) hc
                  · cases hw : writeGuestSlice st1.mem (st.getReg 2)
                      ((lookupSysvarBytes idBytes).extract (st.getReg 3).toNat (st.getReg 3 + st.getReg 4).toNat) with
                    | none => simp only [hw] at hsys; cases hsys
                    | some mem' =>
                      simp only [hw] at hsys; injection hsys with hsys; subst hsys
                      exact consumeCu_pc_frames (st1 := st1) hc
      · cases hsys

/-- **Solana Built-In Syscall Full Well-Formedness (`solanaBuiltinSyscallHandler_fullWf`):**
    Every continuing invocation of `solanaBuiltinSyscallHandler` preserves the 11-register file,
    `pc`, and `frames`, unlocking the entire all-pass pipeline for real Solana syscalls! -/
theorem solanaBuiltinSyscallHandler_fullWf : FullSyscallWf solanaBuiltinSyscallHandler := by
  refine ⟨solanaBuiltinSyscallHandler_wf, fun hash st st' _hwf hsys => ?_⟩
  unfold solanaBuiltinSyscallHandler at hsys
  dsimp only at hsys
  split at hsys
  · cases hsys
  · split at hsys
    · cases hc : consumeCu st (st.getReg 2) <;> simp [hc] at hsys
    · split at hsys
      · cases hc : consumeCu st (if st.getReg 2 ≥ 100 then st.getReg 2 else 100) with
        | none => simp [hc] at hsys
        | some st1 =>
          simp only [hc] at hsys
          cases hr : readGuestSlice st1.mem (st.getReg 1) (st.getReg 2) with
          | none => simp [hr] at hsys
          | some _ =>
            simp only [hr] at hsys; injection hsys with hsys; subst hsys
            exact consumeCu_pc_frames (st1 := st1) hc
      · split at hsys
        · cases hc : consumeCu st 100 with
          | none => simp [hc] at hsys
          | some st1 =>
            simp only [hc] at hsys; injection hsys with hsys; subst hsys
            exact consumeCu_pc_frames (st1 := st1) hc
        · split at hsys
          · cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
            | none => simp [hc] at hsys
            | some st1 =>
              simp only [hc] at hsys
              split at hsys
              · cases hsys
              · cases hr : readGuestSlice st1.mem (st.getReg 2) (st.getReg 3) with
                | none => simp [hr] at hsys
                | some bytes =>
                  simp only [hr] at hsys
                  cases hw : writeGuestSlice st1.mem (st.getReg 1) bytes with
                  | none => simp [hw] at hsys
                  | some mem' =>
                    simp only [hw] at hsys; injection hsys with hsys; subst hsys
                    exact consumeCu_pc_frames (st1 := st1) hc
          · split at hsys
            · cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
              | none => simp [hc] at hsys
              | some st1 =>
                simp only [hc] at hsys
                cases hr : readGuestSlice st1.mem (st.getReg 2) (st.getReg 3) with
                | none => simp [hr] at hsys
                | some bytes =>
                  simp only [hr] at hsys
                  cases hw : writeGuestSlice st1.mem (st.getReg 1) bytes with
                  | none => simp [hw] at hsys
                  | some mem' =>
                    simp only [hw] at hsys; injection hsys with hsys; subst hsys
                    exact consumeCu_pc_frames (st1 := st1) hc
            · split at hsys
              · cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
                | none => simp [hc] at hsys
                | some st1 =>
                  simp only [hc] at hsys
                  cases hf : fillGuestSlice st1.mem (st.getReg 1) (st.getReg 3) (st.getReg 2).toUInt8 with
                  | none => simp [hf] at hsys
                  | some mem' =>
                    simp only [hf] at hsys; injection hsys with hsys; subst hsys
                    exact consumeCu_pc_frames (st1 := st1) hc
              · split at hsys
                · cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
                  | none => simp [hc] at hsys
                  | some st1 =>
                    simp only [hc] at hsys
                    cases hr1 : readGuestSlice st1.mem (st.getReg 1) (st.getReg 3) with
                    | none => simp [hr1] at hsys
                    | some s1 =>
                      simp only [hr1] at hsys
                      cases hr2 : readGuestSlice st1.mem (st.getReg 2) (st.getReg 3) with
                      | none => simp [hr2] at hsys
                      | some s2 =>
                        simp only [hr2] at hsys
                        cases hs : st1.mem.store .b4 (st.getReg 4) (compareBytesDiff s1 s2 (st.getReg 3).toNat).toUInt32.toUInt64 with
                        | none => simp [hs] at hsys
                        | some mem' =>
                          simp only [hs] at hsys; injection hsys with hsys; subst hsys
                          exact consumeCu_pc_frames (st1 := st1) hc
                · exact handleSysvarSyscall_pc_frames hash st st' hsys

/-! ## Section 2: Entry-PC Preservation Across Every Pass & Learned Schedules -/

/-- `liftSbpf` preserves the entry PC definitionally. -/
theorem liftSbpf_entryPc (prog : VerifiedProgram) :
    (liftSbpf prog).entryPc = prog.entryPc := rfl

/-- `elimIdentities` preserves the entry PC definitionally. -/
theorem elimIdentities_entryPc (prog : IrProg) :
    (elimIdentities prog).entryPc = prog.entryPc := rfl

private theorem tryFuseAt_entryPc (prog : IrProg) (idx : Nat) {p' : IrProg}
    (h : tryFuseAt prog idx = some p') : p'.entryPc = prog.entryPc := by
  unfold tryFuseAt at h
  split at h
  · cases h0 : prog.ops[idx]! with
    | none => simp [h0] at h
    | some o0 =>
      cases h1 : prog.ops[idx + 1]! with
      | none => simp [h0, h1] at h
      | some o1 =>
        simp only [h0, h1] at h
        cases hf : tryFusePair prog.ops idx o0 o1 with
        | none => simp [hf] at h
        | some pr =>
          simp only [hf, Option.some.injEq] at h
          subst h; rfl
  · cases h

private theorem fuseCmpBranchAux_entryPc : ∀ (k : Nat) (prog : IrProg),
    (fuseCmpBranchAux k prog).entryPc = prog.entryPc
  | 0, _ => rfl
  | k + 1, prog => by
    simp only [fuseCmpBranchAux]
    rw [fuseCmpBranchAux_entryPc k]
    cases h : tryFuseAt prog k with
    | none => rfl
    | some p' => exact tryFuseAt_entryPc prog k h

/-- `fuseCmpBranch` preserves the entry PC. -/
theorem fuseCmpBranch_entryPc (prog : IrProg) :
    (fuseCmpBranch prog).entryPc = prog.entryPc :=
  fuseCmpBranchAux_entryPc prog.ops.size prog

/-- `peephole` preserves the entry PC. -/
theorem peephole_entryPc (prog : IrProg) :
    (peephole prog).entryPc = prog.entryPc := by
  unfold peephole
  rw [fuseCmpBranch_entryPc, elimIdentities_entryPc]

/-- `normalizeAffineMemOrigins` preserves the entry PC. -/
theorem normalizeAffineMemOrigins_entryPc (prog : IrProg) :
    (normalizeAffineMemOrigins prog).entryPc = prog.entryPc := by
  unfold normalizeAffineMemOrigins
  split <;> rfl

/-- `corpusSuperoptPass` preserves the entry PC. -/
theorem corpusSuperoptPass_entryPc (prog : IrProg) :
    (corpusSuperoptPass prog).entryPc = prog.entryPc := by
  unfold corpusSuperoptPass
  split <;> rfl

/-- `windowedRce` preserves the entry PC definitionally. -/
theorem windowedRce_entryPc (prog : IrProg) :
    (windowedRce prog).entryPc = prog.entryPc := rfl

/-- `dynamicFrame` preserves the entry PC. -/
theorem dynamicFrame_entryPc (prog : IrProg) :
    (dynamicFrame prog).entryPc = prog.entryPc := by
  unfold dynamicFrame
  split <;> rfl

/-- `spillForward` preserves the entry PC (`SpillForward.spillForward_entryPc`). -/
theorem spillForwardPass_entryPc (prog : IrProg) :
    (spillForward prog).entryPc = prog.entryPc :=
  spillForward_entryPc prog

/-- `optimizeIr` (the 3-pass canonical pipeline) preserves the entry PC. -/
theorem optimizeIr_entryPc (prog : IrProg) :
    (optimizeIr prog).entryPc = prog.entryPc := by
  unfold optimizeIr
  rw [dynamicFrame_entryPc, windowedRce_entryPc, peephole_entryPc]

/-- Every action in the untrusted `PassChoice` schedule algebra preserves `entryPc`. -/
theorem interpretPassChoice_entryPc (c : PassChoice) (prog : IrProg) :
    ((interpretPassChoice c).run prog).entryPc = prog.entryPc := by
  induction c generalizing prog with
  | id => rfl
  | elimIdentities => exact elimIdentities_entryPc prog
  | fuseCmpBranch => exact fuseCmpBranch_entryPc prog
  | peephole => exact peephole_entryPc prog
  | windowedRce _ => rfl
  | dynamicFrame _ =>
    change (dynamicFrameWithSpan _ prog).entryPc = prog.entryPc
    unfold dynamicFrameWithSpan; split <;> rfl
  | canonicalPipeline => exact optimizeIr_entryPc prog
  | repeatPass count inner ih =>
    induction count generalizing prog with
    | zero => rfl
    | succ k ihc =>
      simp only [interpretPassChoice, VerifiedIrPass.repeatN, VerifiedIrPass.comp] at ihc ⊢
      rw [ihc, ih]

/-- **Learned-Schedule Entry-PC Preservation (`runPassSchedule_entryPc`):**
    ANY untrusted learned pass schedule (the schedule executor referred to as `applySchedule`)
    preserves `prog.entryPc`, so entry-PC side conditions compose seamlessly across arbitrary
    pre- or post-schedules! -/
theorem runPassSchedule_entryPc (schedule : List PassChoice) (prog : IrProg) :
    (runPassSchedule schedule prog).entryPc = prog.entryPc := by
  induction schedule generalizing prog with
  | nil => rfl
  | cons c cs ih =>
    simp only [runPassSchedule]
    rw [ih, interpretPassChoice_entryPc]

/-! ## Section 3: Full Composed Pipeline Definitions & Entry-Pass Algebra -/

/-- **Unified All-Pass IR Optimization Pipeline (`optimizeIrFull`):**
    `peephole >>> normalizeAffineMemOrigins >>> corpusSuperoptPass >>> windowedRce >>> dynamicFrame >>> spillForward`. -/
def optimizeIrFull (prog : IrProg) : IrProg :=
  spillForward (dynamicFrame (windowedRce (corpusSuperoptPass (normalizeAffineMemOrigins (peephole prog)))))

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

/-- **Verified Entry-Point Pass Morphism (`VerifiedEntryPass`):**
    Packages an `IrProg → IrProg` pass whose exact observational soundness holds at program-entry
    states (`st.pc = prog.entryPc`, `st.frames = #[]`) and which preserves `entryPc`, enabling
    seamless composition of CFG-sensitive passes that require basic-block leader invariants. -/
structure VerifiedEntryPass where
  name       : String
  run        : IrProg → IrProg
  entryPc_eq : ∀ (prog : IrProg), (run prog).entryPc = prog.entryPc
  sound      : ∀ (prog : IrProg) (sys : SyscallHandler), FullSyscallWf sys →
    ∀ (fuel : Nat) (st : VmState), RegsWf st → st.pc = prog.entryPc → st.frames = #[] →
      OutcomeObsEq (runIrFuel (run prog) sys fuel st) (runIrFuel prog sys fuel st)

/-- Identity entry-pass morphism. -/
def VerifiedEntryPass.id : VerifiedEntryPass where
  name       := "id"
  run        := fun p => p
  entryPc_eq := fun _ => rfl
  sound      := fun _ _ _ _ _ _ _ _ => OutcomeObsEq.refl _

/-- Sequential composition (`p2 ∘ p1`) of entry-pass morphisms. -/
def VerifiedEntryPass.comp (p2 p1 : VerifiedEntryPass) : VerifiedEntryPass where
  name       := s!"{p1.name} >>> {p2.name}"
  run        := fun prog => p2.run (p1.run prog)
  entryPc_eq := fun prog => (p2.entryPc_eq (p1.run prog)).trans (p1.entryPc_eq prog)
  sound      := fun prog sys hsys fuel st hwf hentry hframes =>
    have he1 : st.pc = (p1.run prog).entryPc := by rw [p1.entryPc_eq]; exact hentry
    (p2.sound (p1.run prog) sys hsys fuel st hwf he1 hframes).trans
      (p1.sound prog sys hsys fuel st hwf hentry hframes)

/-- `peephole` as a context-free verified IR pass morphism. -/
def peepholeEntryPass : VerifiedEntryPass where
  name       := "peephole"
  run        := peephole
  entryPc_eq := peephole_entryPc
  sound      := fun prog _sys hsys fuel st hwf _ _ => peephole_sound prog hsys.toSyscallWf fuel st hwf

/-- `normalizeAffineMemOrigins` as a verified entry-pass morphism. -/
def normalizeAffineEntryPass : VerifiedEntryPass where
  name       := "normalizeAffineMemOrigins"
  run        := normalizeAffineMemOrigins
  entryPc_eq := normalizeAffineMemOrigins_entryPc
  sound      := fun prog _sys hsys fuel st hwf hentry hframes =>
    OutcomeObsEq.of_eq (normalizeAffineMemOrigins_sound prog hsys.toSpaceAgePcWf fuel st hwf hentry hframes)

/-- `corpusSuperoptPass` as a verified entry-pass morphism. -/
def corpusSuperoptEntryPass : VerifiedEntryPass where
  name       := "corpusSuperoptPass"
  run        := corpusSuperoptPass
  entryPc_eq := corpusSuperoptPass_entryPc
  sound      := fun prog _sys hsys fuel st hwf hentry hframes =>
    corpusSuperopt_sound prog hsys.toCorpusPcWf fuel st hwf hentry hframes

/-- `windowedRce` as a context-free verified IR pass morphism. -/
def windowedRceEntryPass : VerifiedEntryPass where
  name       := "windowedRce"
  run        := windowedRce
  entryPc_eq := windowedRce_entryPc
  sound      := fun prog _sys _ fuel st _ _ _ => OutcomeObsEq.of_eq (windowedRce_sound prog _sys fuel st)

/-- `dynamicFrame` as a context-free verified IR pass morphism. -/
def dynamicFrameEntryPass : VerifiedEntryPass where
  name       := "dynamicFrame"
  run        := dynamicFrame
  entryPc_eq := dynamicFrame_entryPc
  sound      := fun prog _sys _ fuel st _ _ _ => OutcomeObsEq.of_eq (dynamicFrame_sound prog _sys fuel st)

/-- `spillForward` as a verified entry-pass morphism. -/
def spillForwardEntryPass : VerifiedEntryPass where
  name       := "spillForward"
  run        := spillForward
  entryPc_eq := spillForwardPass_entryPc
  sound      := fun prog _sys hsys fuel st hwf hentry hframes =>
    spillForward_sound prog hsys.toSpillForwardPcWf fuel st hwf hentry hframes

/-- The complete 6-pass IR pipeline packaged as a single composable `VerifiedEntryPass`. -/
def fullEntryPipeline : VerifiedEntryPass :=
  spillForwardEntryPass.comp (dynamicFrameEntryPass.comp (windowedRceEntryPass.comp
    (corpusSuperoptEntryPass.comp (normalizeAffineEntryPass.comp peepholeEntryPass))))

/-! ## Section 4: Full-Stack Pass Telemetry (`FullPipelineStats`) -/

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

/-! ## Section 5: Crown All-Pass Universal Soundness Theorems -/

/-- `optimizeIrFull` preserves the entry PC. -/
theorem optimizeIrFull_entryPc (prog : IrProg) :
    (optimizeIrFull prog).entryPc = prog.entryPc := by
  unfold optimizeIrFull
  rw [spillForwardPass_entryPc, dynamicFrame_entryPc, windowedRce_entryPc, corpusSuperoptPass_entryPc,
    normalizeAffineMemOrigins_entryPc, peephole_entryPc]

/-- `fullEntryPipeline` computes exactly `optimizeIrFull`. -/
theorem fullEntryPipeline_run (prog : IrProg) :
    fullEntryPipeline.run prog = optimizeIrFull prog := rfl

/-- `fullEntryPipeline` preserves the entry PC. -/
theorem fullEntryPipeline_entryPc (prog : IrProg) :
    (fullEntryPipeline.run prog).entryPc = prog.entryPc :=
  fullEntryPipeline.entryPc_eq prog

/-- **Universal All-Pass IR Pipeline Soundness (`optimizeIrFull_sound`):**
    For ALL IR programs `prog`, ALL `FullSyscallWf` syscall handlers `sys`, ALL `fuel`, and ALL
    well-formed initial VM states `st` starting at `prog.entryPc` with an empty call stack,
    the 6-pass `optimizeIrFull` pipeline preserves exact observable Solana consensus semantics
    (`OutcomeObsEq`: `ExitCode`, `pc`, exact remaining `cu`, `frames`, `mem`, and `r0` on `.ok`)! -/
theorem optimizeIrFull_sound (prog : IrProg) {sys : SyscallHandler} (hsys : FullSyscallWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq (runIrFuel (optimizeIrFull prog) sys fuel st) (runIrFuel prog sys fuel st) := by
  let p1 := peephole prog
  let p2 := normalizeAffineMemOrigins p1
  let p3 := corpusSuperoptPass p2
  let p4 := windowedRce p3
  let p5 := dynamicFrame p4
  have he1 : st.pc = p1.entryPc := by rw [peephole_entryPc]; exact hentry
  have he2 : st.pc = p2.entryPc := by rw [normalizeAffineMemOrigins_entryPc]; exact he1
  have he3 : st.pc = p3.entryPc := by rw [corpusSuperoptPass_entryPc]; exact he2
  have he4 : st.pc = p4.entryPc := by rw [windowedRce_entryPc]; exact he3
  have he5 : st.pc = p5.entryPc := by rw [dynamicFrame_entryPc]; exact he4
  have h_peep : OutcomeObsEq (runIrFuel p1 sys fuel st) (runIrFuel prog sys fuel st) :=
    peephole_sound prog hsys.toSyscallWf fuel st hwf
  have h_aff : runIrFuel p2 sys fuel st = runIrFuel p1 sys fuel st :=
    normalizeAffineMemOrigins_sound p1 hsys.toSpaceAgePcWf fuel st hwf he1 hframes
  have h_corp : OutcomeObsEq (runIrFuel p3 sys fuel st) (runIrFuel p2 sys fuel st) :=
    corpusSuperopt_sound p2 hsys.toCorpusPcWf fuel st hwf he2 hframes
  have h_rce : runIrFuel p4 sys fuel st = runIrFuel p3 sys fuel st :=
    windowedRce_sound p3 sys fuel st
  have h_dyn : runIrFuel p5 sys fuel st = runIrFuel p4 sys fuel st :=
    dynamicFrame_sound p4 sys fuel st
  have h_spill : OutcomeObsEq (runIrFuel (spillForward p5) sys fuel st) (runIrFuel p5 sys fuel st) :=
    spillForward_sound p5 hsys.toSpillForwardPcWf fuel st hwf he5 hframes
  change OutcomeObsEq (runIrFuel (spillForward p5) sys fuel st) (runIrFuel prog sys fuel st)
  exact h_spill.trans ((OutcomeObsEq.of_eq h_dyn).trans
    ((OutcomeObsEq.of_eq h_rce).trans (h_corp.trans ((OutcomeObsEq.of_eq h_aff).trans h_peep))))

/-- **Universal Entry-Pass Soundness (`VerifiedEntryPass.sound` specialization for `fullEntryPipeline`).** -/
theorem fullEntryPipeline_sound (prog : IrProg) {sys : SyscallHandler} (hsys : FullSyscallWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq (runIrFuel (fullEntryPipeline.run prog) sys fuel st) (runIrFuel prog sys fuel st) :=
  fullEntryPipeline.sound prog sys hsys fuel st hwf hentry hframes

/-- **Crown All-Pass End-to-End sBPF Compiler Theorem (`optimizeSbpfFull_sound`):**
    For ALL sBPF `v0..v3` programs `prog : VerifiedProgram`, ALL `FullSyscallWf` syscall handlers
    `sys`, ALL `fuel`, and ALL architectural VM states `st` starting at `prog.entryPc` with empty
    call stack `st.frames = #[]`, executing the fully optimized IR `optimizeSbpfFull prog`
    (`liftSbpf >>> peephole >>> normalizeAffineMemOrigins >>> corpusSuperoptPass >>> windowedRce >>> dynamicFrame`)
    produces the exact same `ExitCode`, exact remaining Solana consensus `cu`, `mem`, `frames`,
    `pc`, and (on `.halt .ok`) return register `r0` as `Sbpf.runFuel prog sys fuel st`! -/
theorem optimizeSbpfFull_sound (prog : VerifiedProgram) {sys : SyscallHandler} (hsys : FullSyscallWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq (runIrFuel (optimizeSbpfFull prog) sys fuel st) (Sbpf.runFuel prog sys fuel st) := by
  unfold optimizeSbpfFull
  have h := optimizeIrFull_sound (liftSbpf prog) hsys fuel st hwf
    (by rw [liftSbpf_entryPc]; exact hentry) hframes
  rw [liftSbpf_exact] at h
  exact h

/-- Specialized universal theorem for `defaultSyscallHandler`. -/
theorem optimizeSbpfFull_sound_default (prog : VerifiedProgram) (fuel : Nat) (st : VmState)
    (hwf : RegsWf st) (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq
      (runIrFuel (optimizeSbpfFull prog) defaultSyscallHandler fuel st)
      (Sbpf.runFuel prog defaultSyscallHandler fuel st) :=
  optimizeSbpfFull_sound prog defaultSyscallHandler_fullWf fuel st hwf hentry hframes

/-- Specialized universal theorem for `solanaBuiltinSyscallHandler` (real Solana SVM syscalls). -/
theorem optimizeSbpfFull_sound_solanaBuiltin (prog : VerifiedProgram) (fuel : Nat) (st : VmState)
    (hwf : RegsWf st) (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq
      (runIrFuel (optimizeSbpfFull prog) solanaBuiltinSyscallHandler fuel st)
      (Sbpf.runFuel prog solanaBuiltinSyscallHandler fuel st) :=
  optimizeSbpfFull_sound prog solanaBuiltinSyscallHandler_fullWf fuel st hwf hentry hframes

/-- Explicit Solana consensus halt-preservation corollary for `optimizeSbpfFull`. -/
theorem optimizeSbpfFull_preserves_halt (prog : VerifiedProgram) {sys : SyscallHandler}
    (hsys : FullSyscallWf sys) (fuel : Nat) (st : VmState) (hwf : RegsWf st)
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
    For ALL sBPF `v0..v3` programs `prog`, ALL `FullSyscallWf` syscall handlers `sys`, ALL `fuel`,
    and ALL well-formed entry states `st`, executing `superInsnPass (optimizeSbpfFull prog)`
    produces the exact same observable Solana consensus outcome as `Sbpf.runFuel prog sys fuel st`! -/
theorem optimizeSbpfFullSuper_sound (prog : VerifiedProgram) {sys : SyscallHandler} (hsys : FullSyscallWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq (runSuperFuel (optimizeSbpfFullSuper prog) sys fuel st) (Sbpf.runFuel prog sys fuel st) := by
  unfold optimizeSbpfFullSuper
  exact (superInsn_sound (optimizeSbpfFull prog) hsys.toSyscallWf fuel st hwf).trans
    (optimizeSbpfFull_sound prog hsys fuel st hwf hentry hframes)

/-- Explicit Solana consensus halt-preservation corollary for `optimizeSbpfFullSuper`. -/
theorem optimizeSbpfFullSuper_preserves_halt (prog : VerifiedProgram) {sys : SyscallHandler}
    (hsys : FullSyscallWf sys) (fuel : Nat) (st : VmState) (hwf : RegsWf st)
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
theorem optimizeSbpfFullCarry_sound (prog : VerifiedProgram) {sys : SyscallHandler} (hsys : FullSyscallWf sys)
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
    {sys : SyscallHandler} (hsys : FullSyscallWf sys) (fuel : Nat) (st : VmState) (hwf : RegsWf st)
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
    (prog : VerifiedProgram) {sys : SyscallHandler} (hsys : FullSyscallWf sys)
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
  unfold optimizeSbpfFull optimizeIrFull
  rw [showcase_stage1, showcase_stage2, showcase_stage3, showcase_stage4, showcase_stage5, showcase_stage6]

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
    optimizeSbpfFullSuper_sound solanaShowcaseProg defaultSyscallHandler_fullWf 100 showcaseInitVm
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
        optimizeSbpfFullSuper_preserves_halt solanaShowcaseProg defaultSyscallHandler_fullWf 100 showcaseInitVm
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
  refine ⟨optimizeSbpfFullCarry_sound orcaU128AddProg defaultSyscallHandler_fullWf 10 _ hwf rfl rfl, ?_⟩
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

#trjitt_verify_axioms consumeCu_pc_frames
#trjitt_verify_axioms handleSysvarSyscall_pc_frames
#trjitt_verify_axioms tryFuseAt_entryPc
#trjitt_verify_axioms fuseCmpBranchAux_entryPc
#trjitt_verify_axioms irProg_eq_of_fields
#trjitt_verify_axioms FullSyscallWf.toSyscallWf
#trjitt_verify_axioms FullSyscallWf.toSpaceAgePcWf
#trjitt_verify_axioms FullSyscallWf.toCorpusPcWf
#trjitt_verify_axioms FullSyscallWf.toSpillForwardPcWf
#trjitt_verify_axioms FullSyscallWf.ofSpaceAgePcWf
#trjitt_verify_axioms FullSyscallWf.ofCorpusPcWf
#trjitt_verify_axioms spaceAgePcWf_iff_corpusPcWf
#trjitt_verify_axioms defaultSyscallHandler_fullWf
#trjitt_verify_axioms solanaBuiltinSyscallHandler_fullWf
#trjitt_verify_axioms liftSbpf_entryPc
#trjitt_verify_axioms elimIdentities_entryPc
#trjitt_verify_axioms fuseCmpBranch_entryPc
#trjitt_verify_axioms peephole_entryPc
#trjitt_verify_axioms normalizeAffineMemOrigins_entryPc
#trjitt_verify_axioms corpusSuperoptPass_entryPc
#trjitt_verify_axioms windowedRce_entryPc
#trjitt_verify_axioms dynamicFrame_entryPc
#trjitt_verify_axioms spillForwardPass_entryPc
#trjitt_verify_axioms optimizeIr_entryPc
#trjitt_verify_axioms interpretPassChoice_entryPc
#trjitt_verify_axioms runPassSchedule_entryPc
#trjitt_verify_axioms optimizeIrFull_entryPc
#trjitt_verify_axioms fullEntryPipeline_run
#trjitt_verify_axioms fullEntryPipeline_entryPc
#trjitt_verify_axioms optimizeIrFull_sound
#trjitt_verify_axioms fullEntryPipeline_sound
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
