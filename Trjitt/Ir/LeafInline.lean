-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.LeafInlineCore
import Trjitt.SkewSpan
import Trjitt.Ir.SkewElide
import Trjitt.Ir.OperandWfPasses
import Trjitt.Ir.FrameBoundsPasses
import Trjitt.Ir.OpHeadsPasses
import Trjitt.Ir.MacroTails
import Trjitt.Ir.TargetIrWf
import Trjitt.Ir.TargetIrWfPasses
import Trjitt.Backend.VerifiedTarget
import Trjitt.Backend.X64Inst
import Trjitt.Backend.Arm64Inst
import Trjitt.ExportsProved

/-!
# Funded Zero-Call-Overhead Acyclic Leaf Inlining & Impossibility Theorem (`Trjitt.Ir.LeafInline`)

Completes the pipeline preservation contract of `leafInlinePass` (`FlowSub`, `KeepsCalls`,
`HeadsWf`, `TargetIrWf`) and builds the funded zero-call-overhead acyclic leaf inliner over
`Trjitt.SkewSpan` and `VerifiedTarget`:

1. **Impossibility of Unguarded Whole-IR Call Elimination (`no_unguarded_inline_obsEq`):**
   - Proves on a minimal 3-slot program (`pc 0: callImm 2; pc 1: exit; pc 2: exit`) that no
     `PackedIrProg` `p'` with `p'.entryPc = p.entryPc` and `(p'.getSlot p'.entryPc).isCall = false`
     can be `OutcomeObsEq` to `p` across all `fuel` and `EntryState` inputs (refuted at `cu = 1`,
     where `p` pushes a `CallFrame` and halts `.outOfCompute` at `pc = 2` with `frames.size = 1`,
     while every non-call instruction leaves `frames = #[]`).
2. **Funded Zero-Frame Acyclic Leaf Inliner (`leafInlineFastStep`, `leafInlineHandover`, `leafInlineStitchedSkew`):**
   - Certifies bounded acyclic leaf helpers (`≤ 64` slots, strictly forward branches, no nested
     calls/syscalls, no `r10` writes, ending at `.exit`).
   - When `cu ≥ 1 + leafBound + 1` and `frames.size + 1 < cfg.maxCallDepth` (and no mid-leaf trap
     occurs), executes the entire leaf inline in **1 fast step** (`callPc → callPc + 1`) with
     **zero `CallFrame` allocation** (`frames` untouched!) and 100% bit-exact `VmState` parity.
   - When underfunded, at `maxCallDepth`, or on any mid-leaf fault, stops cleanly (`none`) at a
     `Skew.ObservePt` before `callPc` (`0` state mutation) and hands over via `SkewSpan.Handover` /
     `Skew.stitchSkew` to `SkewElide.packedDeoptStep`, halting at the exact callee PC `f + j`
     with the exact pushed `CallFrame`.
3. **End-to-End `Skew.compose` & Native Backend Adequacy (`leafInline_target_sound`, `leafInline_x64_sound`, `leafInline_arm64_sound`):**
   - Composes `leafInlinePass` with any `VerifiedTarget Arch MState packedSemantics`, instantiated
     explicitly on `X64Safe.target`, `Arm64Safe.target`, and `ExportsProved.Text`.
-/

set_option autoImplicit false

namespace Trjitt.Ir.LeafInline

open Trjitt.Sbpf
open Trjitt.SkewSpan
open Trjitt.Ir
open Trjitt.Ir.SkewElide (PackedPhaseState packedDeoptStep packedPhaseComp runDeoptPhase
  runDeoptPhase_eq_runState deoptBaseSkew deoptBase_splitInterprets deoptBase_observesWithin
  posStepProgress hostComp verifiedTargetSkew)
open Trjitt.Backend

/-! ## 1. Full Pipeline & `TargetIrWf` Preservation for `leafInlinePass` -/

theorem LeafSlotRel.flowSub {ver : Version} {op' op : IrOpView}
    (h : LeafSlotRel ver op' op) : FlowSub op' op := by
  refine ⟨h.slotStride_eq, h.beq_empty_eq, fun ht => ?_⟩
  match h with
  | .refl _ => exact ⟨ht, fun _ _ => rfl⟩
  | .ldxToConst dst _ _ val op2 hf =>
    rcases (RodataFold.foldConstLoadOp_eval ver dst val 0 op2 hf).2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
      cases ht
  | .ldxToMovReg .. | .ldxRebase .. | .stxRebase .. | .stImmRebase .. => cases ht

theorem LeafSlotRel.calls {ver : Version} {op' op : IrOpView}
    (h : LeafSlotRel ver op' op) (hc : op'.isCall = true ∨ op.isCall = true) : op' = op := by
  match h with
  | .refl _ => rfl
  | .ldxToConst dst _ _ val op2 hf =>
    rcases (RodataFold.foldConstLoadOp_eval ver dst val 0 op2 hf).2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
      (rcases hc with hc | hc <;> cases hc)
  | .ldxToMovReg .. | .ldxRebase .. | .stxRebase .. | .stImmRebase .. =>
    rcases hc with hc | hc <;> cases hc

theorem LeafSlotRel.fits {ver : Version} {op' op : IrOpView}
    (h : LeafSlotRel ver op' op) (hf : op.fits = true) : op'.fits = true := by
  match h with
  | .refl _ => exact hf
  | .ldxToConst dst _ _ val op2 hfold =>
    rcases (RodataFold.foldConstLoadOp_eval ver dst val 0 op2 hfold).2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl
  | .ldxToMovReg .. | .ldxRebase .. | .stxRebase .. | .stImmRebase .. => rfl

theorem leafInlinePass_flow (p : PackedIrProg) (q : Nat) (_hq : q < p.numSlots) :
    FlowSub ((leafInlinePass.run p).getSlot q) (p.getSlot q) :=
  (leafInlinePass_slotRel p q).flowSub

theorem leafInlinePass_calls (p : PackedIrProg) : KeepsCalls (leafInlinePass.run p) p :=
  .of_slots (leafInlinePass_hdr p) (leafInlinePass_flow p)
    fun q _ => (leafInlinePass_slotRel p q).calls

theorem leafInlinePass_heads (p : PackedIrProg) (hwf : PackedIrWf p)
    (F : Backend.Reach.HeadsWf p) : Backend.Reach.HeadsWf (leafInlinePass.run p) :=
  F.of_hdr hwf (leafInlinePass_hdr p) (leafInlinePass_flow p)

private theorem leafInlinePass_shaped (p : PackedIrProg) (h : TargetIrWf p) :
    ∀ q, q < p.numSlots → Shaped (leafInlinePass.run p) q := by
  intro q hq
  have hsr := leafInlinePass_slotRel p q
  have hfits : ((leafInlinePass.run p).getSlot q).fits = true :=
    hsr.fits (h.fits q hq)
  refine ⟨?_, hfits⟩
  generalize hop' : (leafInlinePass.run p).getSlot q = op' at hsr ⊢
  generalize hop0 : p.getSlot q = op0 at hsr
  match hsr with
  | .refl _ =>
    rw [← hop0]
    exact (h.tails q hq).congr fun k hk1 hk2 =>
      leafInlinePass_keepTails p (q + k) (inMacroTail_true_of_tail hk1 hk2)
  | .ldxToConst dst _ _ val op2 hfold =>
    rcases (RodataFold.foldConstLoadOp_eval p.version dst val 0 op2 hfold).2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
      trivial
  | .ldxToMovReg .. | .ldxRebase .. | .stxRebase .. | .stImmRebase .. => trivial

/-- `leafInlinePass` preserves `TargetIrWf` for every `TargetIrWf` program (even post-fusion). -/
theorem leafInlinePass_targetIrWf_any (p : PackedIrProg) (h : TargetIrWf p) :
    TargetIrWf (leafInlinePass.run p) :=
  let hdr := leafInlinePass_hdr p
  h.of_pass
    (.of_hdr hdr)
    (leafInlinePass.wf p h.toPackedIrWf)
    (leafInlinePass_operandWf p h.operands)
    (leafInlinePass_shaped p h)
    (fun q hq => leafInlinePass_frameOps p q hq (h.frames q hq))
    (leafInlinePass_calls p)
    (by rw [hdr.entryPc_eq]; exact (leafInlinePass_slotRel p p.entryPc).beq_empty_eq)
    (leafInlinePass_heads p h.toPackedIrWf)

/-- `leafInlinePass` preserves `TargetIrWf` on any `Fresh` lifted program. -/
theorem leafInlinePass_targetIrWf (p : PackedIrProg) (h : TargetIrWf p) (_hn : Fresh p) :
    TargetIrWf (leafInlinePass.run p) :=
  leafInlinePass_targetIrWf_any p h

theorem leafInlinePass_canonPlanWf (p : PackedIrProg) (h : TargetIrWf p) :
    CanonicalPlanWf packedSemantics (leafInlinePass.run p)
      (ExportsProved.planFor (leafInlinePass.run p)) :=
  let h' := leafInlinePass_targetIrWf_any p h
  buildMachPlan_canonicalWf (leafInlinePass.run p) h'.toPackedIrWf h'.numSlots_lt

/-! ## 2. Impossibility of Unguarded Whole-IR Call Elimination (`no_unguarded_inline_obsEq`) -/

private def pushProgU64LE (buf : ByteArray) (v : UInt64) : ByteArray :=
  (((((((buf.push (v &&& (0xFF : UInt64)).toUInt8)
    |>.push ((v >>> 8) &&& (0xFF : UInt64)).toUInt8)
    |>.push ((v >>> 16) &&& (0xFF : UInt64)).toUInt8)
    |>.push ((v >>> 24) &&& (0xFF : UInt64)).toUInt8)
    |>.push ((v >>> 32) &&& (0xFF : UInt64)).toUInt8)
    |>.push ((v >>> 40) &&& (0xFF : UInt64)).toUInt8)
    |>.push ((v >>> 48) &&& (0xFF : UInt64)).toUInt8)
    |>.push ((v >>> 56) &&& (0xFF : UInt64)).toUInt8

private def u64LEBytesLeaf (v : UInt64) : List UInt8 :=
  [ (v &&& (0xFF : UInt64)).toUInt8,
    ((v >>> 8) &&& (0xFF : UInt64)).toUInt8,
    ((v >>> 16) &&& (0xFF : UInt64)).toUInt8,
    ((v >>> 24) &&& (0xFF : UInt64)).toUInt8,
    ((v >>> 32) &&& (0xFF : UInt64)).toUInt8,
    ((v >>> 40) &&& (0xFF : UInt64)).toUInt8,
    ((v >>> 48) &&& (0xFF : UInt64)).toUInt8,
    ((v >>> 56) &&& (0xFF : UInt64)).toUInt8 ]

private def packProgSlots (ops : List IrOpView) : ByteArray :=
  ByteArray.mk (Array.mk (ops.flatMap fun op =>
    let (lo, hi) := op.encodeSlot
    u64LEBytesLeaf lo ++ u64LEBytesLeaf hi))

/-- Minimal 3-slot program calling a 1-instruction leaf (`pc 0: callImm 2; pc 1: exit; pc 2: exit`). -/
def unguardedInlineBaseProg : PackedIrProg where
  version  := .v3
  cfg      := .forVersion .v3
  entryPc  := 0
  numSlots := 3
  slots    := packProgSlots [.callImm 2, .exit, .exit]
  leaders  := (((BitSet.empty 3).set 0).set 1).set 2
  rawText  := ⟨Array.replicate 24 0⟩

private def unguardedCu1Vm : VmState where
  regs   := Array.replicate 11 0
  pc     := 0
  cu     := 1
  frames := #[]
  mem    := canonicalEmptyGuestMem .v3

private theorem unguardedCu1Vm_entry : EntryState unguardedInlineBaseProg unguardedCu1Vm :=
  ⟨by unfold RegsWf; decide, rfl, rfl⟩

private theorem decodeMacroCu_pos (r : UInt8) : 1 ≤ decodeMacroCu r := by
  unfold decodeMacroCu
  split
  · decide
  · rename_i hne
    have hnz : r.toNat ≠ 0 := fun hz =>
      hne (beq_iff_eq.mpr (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz)))
    omega

private theorem stepMacroCond_cu1 {cost : Nat} {oocPc : Nat → Nat} {nextSt : PackedIrState}
    (hcu : nextSt.vm.cu = (1 : Int64) - Int64.ofInt (Nat.max 1 cost))
    (hfr : nextSt.vm.frames = #[]) :
    (∃ c v, stepMacroCond { vm := unguardedCu1Vm } cost oocPc nextSt = .halt c v ∧ v.frames = #[]) ∨
    (∃ st', stepMacroCond { vm := unguardedCu1Vm } cost oocPc nextSt = .cont st' ∧
            st'.vm.cu ≤ 0 ∧ st'.vm.frames = #[]) := by
  unfold stepMacroCond
  have hto : unguardedCu1Vm.cu.toInt = 1 := rfl
  have hc1 : 1 ≤ Nat.max 1 cost := Nat.le_max_left 1 cost
  dsimp only
  split
  · rename_i hlt
    have hk : unguardedCu1Vm.cu.toInt.toNat ≤ 1 := by decide
    simp only [hk, ↓reduceIte]
    exact .inl ⟨.outOfCompute, _, rfl, rfl⟩
  · rename_i hge
    rw [hto] at hge
    have hce : Nat.max 1 cost = 1 := by omega
    have hle1 : Nat.max 1 cost ≤ 1 := by omega
    simp only [hle1, ↓reduceIte]
    refine .inr ⟨nextSt, rfl, ?_, hfr⟩
    rw [hcu, hce]
    decide

private theorem stepMacroCond_cu1_pos {cost : Nat} {oocPc : Nat → Nat} {nextSt : PackedIrState}
    (hpos : 1 ≤ cost)
    (hcu : nextSt.vm.cu = (1 : Int64) - Int64.ofInt cost)
    (hfr : nextSt.vm.frames = #[]) :
    (∃ c v, stepMacroCond { vm := unguardedCu1Vm } cost oocPc nextSt = .halt c v ∧ v.frames = #[]) ∨
    (∃ st', stepMacroCond { vm := unguardedCu1Vm } cost oocPc nextSt = .cont st' ∧
            st'.vm.cu ≤ 0 ∧ st'.vm.frames = #[]) := by
  have hmax : Nat.max 1 cost = cost := Nat.max_eq_right hpos
  exact stepMacroCond_cu1 (by rw [hmax]; exact hcu) hfr

private theorem stepMacroFaultAt_cu1 {slotIdx : Nat} {code : ExitCode}
    {faultVm : VmState} {memAt : Nat → GuestMem} (hfr : faultVm.frames = #[]) :
    ∃ c v, stepMacroFaultAt { vm := unguardedCu1Vm } slotIdx code faultVm memAt = .halt c v ∧
           v.frames = #[] := by
  unfold stepMacroFaultAt
  have hto : unguardedCu1Vm.cu.toInt = 1 := rfl
  dsimp only
  split
  · have hk : unguardedCu1Vm.cu.toInt.toNat ≤ 1 := by decide
    simp only [hk, ↓reduceIte]
    exact ⟨.outOfCompute, _, rfl, rfl⟩
  · rename_i hge
    rw [hto] at hge
    have hs0 : (slotIdx == 0) = true := beq_iff_eq.mpr (by omega)
    simp only [hs0, ↓reduceIte]
    exact ⟨code, faultVm, rfl, hfr⟩

private theorem stepOpView_nonCall_cu1 (p' : PackedIrProg) (op : IrOpView)
    (hnc : op.isCall = false) :
    (∃ c v, stepOpView p' defaultSyscallHandler op { vm := unguardedCu1Vm } false = .halt c v ∧
            v.frames = #[]) ∨
    (∃ st', stepOpView p' defaultSyscallHandler op { vm := unguardedCu1Vm } false = .cont st' ∧
            st'.vm.cu ≤ 0 ∧ st'.vm.frames = #[]) := by
  have hcu0 : unguardedCu1Vm.cu - 1 ≤ 0 := by decide
  cases op with
  | callImm _ | callSyscall _ | callReg _ => cases hnc
  | empty => exact .inl ⟨_, _, rfl, rfl⟩
  | exit =>
    simp only [stepOpView]
    have h0 : ¬ (unguardedCu1Vm.frames.size > 0) := by decide
    simp only [show ({ unguardedCu1Vm with cu := unguardedCu1Vm.cu - 1 } : VmState).frames.size = 0 from rfl,
      Nat.lt_irrefl, ↓reduceIte]
    exact .inl ⟨_, _, rfl, rfl⟩
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _
  | ldx _ _ _ _ | fastFrameLoad _ _ _ | fastWinLoad _ _ _ _ _ _ =>
    simp only [stepOpView]; split
    · exact .inl ⟨_, _, rfl, rfl⟩
    · exact .inr ⟨_, rfl, hcu0, rfl⟩
  | stx _ _ _ _ | stImm _ _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    simp only [stepOpView]; split
    · exact .inl ⟨_, _, rfl, rfl⟩
    · exact .inr ⟨_, rfl, hcu0, rfl⟩
  | endian _ _ | lddw _ _ | frameBump _ | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _
  | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    exact .inr ⟨_, rfl, hcu0, rfl⟩
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView]
    refine .inr ⟨_, rfl, ?_, ?_⟩
    · unfold PackedIrState.setWin; split <;> exact hcu0
    · unfold PackedIrState.setWin; split <;> rfl
  | nop _ =>
    simp only [stepOpView, stepMacroFixed]
    exact stepMacroCond_cu1_pos (Nat.le_max_left 1 _) rfl rfl
  | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
    simp only [stepOpView]; split
    · exact .inl ⟨_, _, rfl, rfl⟩
    · simp only [hcu0, ↓reduceIte]; exact .inl ⟨_, _, rfl, rfl⟩
  | macroOp kind _ _ _ _ r1 r2 _ arg0 _ =>
    simp only [stepOpView, stepMacroOp]
    cases kind with
    | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64 =>
      dsimp only [stepMacroFixed]; exact stepMacroCond_cu1_pos (decodeMacroCu_pos _) rfl rfl
    | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 | u128Add | u128Sub =>
      dsimp only
      (repeat' split) <;> exact stepMacroCond_cu1_pos (decodeMacroCu_pos _) rfl rfl
    | constUdiv64 =>
      dsimp only [stepMacroFixed]
      by_cases hz : ((arg0 >>> 1 &&& 1) == 1) = true
      · simp only [hz, ↓reduceIte]; split
        · exact .inl ⟨_, _, rfl, rfl⟩
        · exact stepMacroCond_cu1_pos (decodeMacroCu_pos _) rfl rfl
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]; split
        · exact .inl ⟨_, _, rfl, rfl⟩
        · exact stepMacroCond_cu1_pos (decodeMacroCu_pos _) rfl rfl
    | constUdiv32 =>
      dsimp only [stepMacroFixed]; split
      · exact .inl ⟨_, _, rfl, rfl⟩
      · exact stepMacroCond_cu1_pos (decodeMacroCu_pos _) rfl rfl
    | pubkeyEqBranch =>
      dsimp only; split
      · split
        · (repeat' split) <;> exact stepMacroCond_cu1_pos (decodeMacroCu_pos _) rfl rfl
        · exact .inl ⟨_, _, rfl, rfl⟩
      · split
        · split
          · (repeat' split) <;> exact stepMacroCond_cu1_pos (decodeMacroCu_pos _) rfl rfl
          all_goals exact .inl (stepMacroFaultAt_cu1 rfl)
        · exact .inl ⟨_, _, rfl, rfl⟩
    | winLoadPair64 =>
      dsimp only; split
      · exact .inl ⟨_, _, rfl, rfl⟩
      · have hlt2 : unguardedCu1Vm.cu.toInt < 2 := by decide
        simp only [hlt2, ↓reduceIte]; exact .inl ⟨_, _, rfl, rfl⟩
    | winStorePair64 =>
      have hcold : ∀ npc, ∃ c v,
          stepWinStorePairCold p' { vm := unguardedCu1Vm } r1 r2 npc = .halt c v ∧ v.frames = #[] := by
        intro npc; unfold stepWinStorePairCold
        cases p'.getSlot (({ vm := unguardedCu1Vm } : PackedIrState).vm.pc + 1) with
        | fastWinStoreReg _ w _ _ _ _ =>
          cases w with
          | b8 =>
            dsimp only; split
            · exact ⟨_, _, rfl, rfl⟩
            · have hlt2 : unguardedCu1Vm.cu.toInt < 2 := by decide
              simp only [hlt2, ↓reduceIte]; exact ⟨_, _, rfl, rfl⟩
          | _ => exact ⟨_, _, rfl, rfl⟩
        | _ => exact ⟨_, _, rfl, rfl⟩
      dsimp only; split
      · split
        · have hlt2 : unguardedCu1Vm.cu.toInt < 2 := by decide
          simp only [hlt2, ↓reduceIte]; exact .inl ⟨_, _, rfl, rfl⟩
        · exact .inl (hcold _)
      · exact .inl (hcold _)

private theorem nonCall_runFuel2_cu1_frames_empty (p' : PackedIrProg)
    (hnc : (p'.getSlot 0).isCall = false) :
    ∃ c v, packedSemantics.runFuel p' defaultSyscallHandler 2 unguardedCu1Vm = .halt c v ∧
           v.frames = #[] := by
  unfold PackedSemantics.runFuel
  rw [PackedSemantics.runState]
  dsimp only [packedSemantics]
  have hstep1 : (∃ c v, stepPackedIr p' defaultSyscallHandler { vm := unguardedCu1Vm } = .halt c v ∧
                        v.frames = #[]) ∨
                (∃ st', stepPackedIr p' defaultSyscallHandler { vm := unguardedCu1Vm } = .cont st' ∧
                        st'.vm.cu ≤ 0 ∧ st'.vm.frames = #[]) := by
    unfold stepPackedIr
    have hnotLe : ¬ (unguardedCu1Vm.cu ≤ 0) := by decide
    simp only [hnotLe, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split
    · exact .inl ⟨_, _, rfl, rfl⟩
    · exact stepOpView_nonCall_cu1 p' (p'.getSlot 0) hnc
  rcases hstep1 with ⟨c, v, hs, hfr⟩ | ⟨st', hs, hle, hfr⟩
  · rw [hs]; exact ⟨c, v, rfl, hfr⟩
  · rw [hs]; dsimp only
    change ∃ c v, packedSemantics.runState p' defaultSyscallHandler (0 + 1) st' = .halt c v ∧ v.frames = #[]
    rw [runState_cu_le_zero p' defaultSyscallHandler st' hle 0]
    exact ⟨.outOfCompute, st'.vm, rfl, hfr⟩

/-- **Impossibility Theorem (`no_unguarded_inline_obsEq`):**
    No `PackedIrProg` `p'` with `p'.entryPc = unguardedInlineBaseProg.entryPc` and
    `(p'.getSlot p'.entryPc).isCall = false` can achieve unconditional `OutcomeObsEq` against
    `unguardedInlineBaseProg` across all `fuel` and `EntryState` inputs: at `cu = 1`, `callImm 2`
    pushes a `CallFrame` (`frames.size = 1`) before halting `.outOfCompute` at `pc = 2`, whereas
    every non-call `PackedIr` operation halts with `frames = #[]`. -/
theorem no_unguarded_inline_obsEq (p' : PackedIrProg)
    (hentryEq : p'.entryPc = unguardedInlineBaseProg.entryPc)
    (hnoCall : (p'.getSlot p'.entryPc).isCall = false) :
    ¬ (∀ (fuel : Nat) (vm : VmState), EntryState unguardedInlineBaseProg vm →
        OutcomeObsEq (packedSemantics.runFuel p' defaultSyscallHandler fuel vm)
                     (packedSemantics.runFuel unguardedInlineBaseProg defaultSyscallHandler fuel vm)) := by
  intro hall
  have hnc0 : (p'.getSlot 0).isCall = false := by
    rw [hentryEq] at hnoCall; exact hnoCall
  obtain ⟨c, v, hrun', hfr'⟩ := nonCall_runFuel2_cu1_frames_empty p' hnc0
  have hobs := hall 2 unguardedCu1Vm unguardedCu1Vm_entry
  have hbaseBool :
      (match packedSemantics.runFuel unguardedInlineBaseProg defaultSyscallHandler 2 unguardedCu1Vm with
       | .halt .outOfCompute vmB => vmB.frames.size == 1
       | _ => false) = true := by decide +kernel
  cases hbase : packedSemantics.runFuel unguardedInlineBaseProg defaultSyscallHandler 2 unguardedCu1Vm with
  | cont _ => rw [hbase] at hbaseBool; cases hbaseBool
  | halt cB vmB =>
    rw [hbase] at hbaseBool
    cases cB with
    | outOfCompute =>
      have hszB : vmB.frames.size = 1 := beq_iff_eq.mp hbaseBool
      rw [hrun', hbase] at hobs
      have hfrEq : v.frames = vmB.frames := hobs.2.2.2.1
      have h01 : 0 = 1 := by
        calc 0 = (#[] : Array CallFrame).size := rfl
          _ = v.frames.size := by rw [hfr']
          _ = vmB.frames.size := by rw [hfrEq]
          _ = 1 := hszB
      exact Nat.noConfusion h01
    | _ => cases hbaseBool

/-! ## 3. Funded Zero-Call-Overhead Acyclic Leaf Inliner (`leafInlineFastStep`) -/

/-- Certify a bounded acyclic 1-CU leaf helper at `tgt` (`≤ 64` slots, strictly forward branches,
    no nested calls/syscalls, no `r10` writes, ending at `.exit`), returning its static worst-case
    body instruction bound `leafBound ≤ 64`. -/
def acyclicLeafBound (ir : PackedIrProg) (tgt : Nat) : Option Nat :=
  if ir.version.manualStackFrameBump then none
  else
    let limit := Nat.min ir.numSlots (tgt + 64)
    if tgt >= limit then none
    else
      let (done, ok, endPc, _maxReach) :=
        forRangeFrom tgt limit (false, true, tgt, tgt)
          fun q (done, ok, endPc, maxR) =>
            if done || !ok then (done, ok, endPc, maxR)
            else
              match ir.getSlot q with
              | .exit =>
                if q ≥ maxR then (true, true, q + 1, maxR)
                else (false, true, endPc, maxR)
              | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
              | .endian _ dst | .ldx _ dst _ _ | .fastFrameLoad _ dst _ =>
                if dst.toNat < 10 && q + 1 < limit then
                  (false, true, endPc, Nat.max maxR (q + 1))
                else (false, false, endPc, maxR)
              | .lddw dst _ =>
                if dst.toNat < 10 && q + 2 < limit then
                  (false, true, endPc, Nat.max maxR (q + 2))
                else (false, false, endPc, maxR)
              | .stx _ _ _ _ | .stImm _ _ _ _ | .fastFrameStoreReg _ _ _ | .fastFrameStoreImm _ _ _ =>
                if q + 1 < limit then (false, true, endPc, Nat.max maxR (q + 1))
                else (false, false, endPc, maxR)
              | .ja off =>
                let t := jumpTargetPc q off
                if q < t && t < limit then (false, true, endPc, Nat.max maxR t)
                else (false, false, endPc, maxR)
              | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
                let t := jumpTargetPc q off
                if q < t && t < limit && q + 1 < limit then
                  (false, true, endPc, Nat.max maxR (Nat.max t (q + 1)))
                else (false, false, endPc, maxR)
              | _ => (false, false, endPc, maxR)
      if done && ok && tgt < endPc then
        some (endPc - 1 - tgt)
      else none

/-- Execute one 1-CU non-call instruction without touching `vm.frames` (`none` on trap or non-1-CU op). -/
def evalInlineLeafOneOp (ir : PackedIrProg) (op : IrOpView) (vm : VmState) : Option VmState :=
  let vm1 := { vm with cu := vm.cu - 1 }
  let pc := vm.pc
  match op with
  | .alu64Imm aop dst imm =>
    match evalAlu64 ir.version aop true (vm1.getReg dst) (sext32To64 imm) with
    | none => none
    | some v => some { vm1.setReg dst v with pc := pc + 1 }
  | .alu64Reg aop dst src =>
    match evalAlu64 ir.version aop false (vm1.getReg dst) (vm1.getReg src) with
    | none => none
    | some v => some { vm1.setReg dst v with pc := pc + 1 }
  | .alu32Imm aop dst imm =>
    match evalAlu32 ir.version aop true (vm1.getReg dst) (sext32To64 imm) with
    | none => none
    | some v => some { vm1.setReg dst v with pc := pc + 1 }
  | .alu32Reg aop dst src =>
    match evalAlu32 ir.version aop false (vm1.getReg dst) (vm1.getReg src) with
    | none => none
    | some v => some { vm1.setReg dst v with pc := pc + 1 }
  | .endian k dst =>
    some { vm1.setReg dst (evalEndian k (vm1.getReg dst)) with pc := pc + 1 }
  | .lddw dst imm64 =>
    some { vm1.setReg dst imm64 with pc := pc + 2 }
  | .ldx w dst src off =>
    let addr := vm1.getReg src + sextInt64 off.toInt
    match vm1.mem.loadWithCfg ir.cfg w addr with
    | none => none
    | some v => some { vm1.setReg dst v with pc := pc + 1 }
  | .stx w dst src off =>
    let addr := vm1.getReg dst + sextInt64 off.toInt
    match vm1.mem.storeWithCfg ir.cfg w addr (vm1.getReg src) with
    | none => none
    | some mem' => some { vm1 with mem := mem', pc := pc + 1 }
  | .stImm w dst off imm =>
    let addr := vm1.getReg dst + sextInt64 off.toInt
    match vm1.mem.storeWithCfg ir.cfg w addr (sext32To64 imm) with
    | none => none
    | some mem' => some { vm1 with mem := mem', pc := pc + 1 }
  | .fastFrameLoad w dst off =>
    let addr := vm1.getReg 10 + sextInt64 off.toInt
    match vm1.mem.loadWithCfg ir.cfg w addr with
    | none => none
    | some v => some { vm1.setReg dst v with pc := pc + 1 }
  | .fastFrameStoreReg w src off =>
    let addr := vm1.getReg 10 + sextInt64 off.toInt
    match vm1.mem.storeWithCfg ir.cfg w addr (vm1.getReg src) with
    | none => none
    | some mem' => some { vm1 with mem := mem', pc := pc + 1 }
  | .fastFrameStoreImm w off imm =>
    let addr := vm1.getReg 10 + sextInt64 off.toInt
    match vm1.mem.storeWithCfg ir.cfg w addr (sext32To64 imm) with
    | none => none
    | some mem' => some { vm1 with mem := mem', pc := pc + 1 }
  | .ja off =>
    some { vm1 with pc := jumpTargetPc pc off }
  | .jcc64Imm cond dst off imm =>
    let tgt := if evalJcc64 cond (vm1.getReg dst) (sext32To64 imm) then jumpTargetPc pc off else pc + 1
    some { vm1 with pc := tgt }
  | .jcc64Reg cond dst src off =>
    let tgt := if evalJcc64 cond (vm1.getReg dst) (vm1.getReg src) then jumpTargetPc pc off else pc + 1
    some { vm1 with pc := tgt }
  | .jcc32Imm cond dst off imm =>
    let tgt := if evalJcc32 cond (vm1.getReg dst) (sext32To64 imm) then jumpTargetPc pc off else pc + 1
    some { vm1 with pc := tgt }
  | .jcc32Reg cond dst src off =>
    let tgt := if evalJcc32 cond (vm1.getReg dst) (vm1.getReg src) then jumpTargetPc pc off else pc + 1
    some { vm1 with pc := tgt }
  | _ => none

private theorem evalInlineLeafOneOp_sim (ir : PackedIrProg) (sys : SyscallHandler)
    (op : IrOpView) (vm vm' : VmState) (frs : Array CallFrame)
    (hcu : ¬ vm.cu ≤ 0) (hpc : vm.pc < ir.numSlots)
    (hop : ir.getSlot vm.pc = op)
    (hwf : RegsWf vm)
    (hev : evalInlineLeafOneOp ir op vm = some vm') :
    RegsWf vm' ∧
    vm'.frames = vm.frames ∧
    stepPackedIr ir sys (PackedIrState.clearWins { vm with frames := frs } false) =
      .cont (PackedIrState.clearWins { vm' with frames := frs } false) := by
  have hpcGe : ¬ ({ vm with frames := frs } : VmState).pc ≥ ir.numSlots := by
    dsimp only; omega
  have hstepBase : stepPackedIr ir sys (PackedIrState.clearWins { vm with frames := frs } false) =
      stepOpView ir sys op (PackedIrState.clearWins { vm with frames := frs } false) false := by
    unfold stepPackedIr
    dsimp only [PackedIrState.clearWins]
    simp only [hcu, hpcGe, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hop]
  rw [hstepBase]
  have hvm1Get : ∀ (r : Reg), ({ vm with cu := vm.cu - 1 } : VmState).getReg r = vm.getReg r := fun _ => rfl
  have hvm1Mem : ({ vm with cu := vm.cu - 1 } : VmState).mem = vm.mem := rfl
  have hfrGet : ∀ (r : Reg), ({ vm with cu := vm.cu - 1, frames := frs } : VmState).getReg r = vm.getReg r := fun _ => rfl
  have hfrMem : ({ vm with cu := vm.cu - 1, frames := frs } : VmState).mem = vm.mem := rfl
  cases op with
  | alu64Imm aop dst imm =>
    dsimp only [evalInlineLeafOneOp] at hev
    rw [hvm1Get] at hev
    cases h : evalAlu64 ir.version aop true (vm.getReg dst) (sext32To64 imm) with
    | none => rw [h] at hev; cases hev
    | some v =>
      rw [h] at hev; injection hev with hev; subst hev
      refine ⟨setReg_preserves_regsWf _ _ _ hwf, rfl, ?_⟩
      simp only [stepOpView, IrOpView.slotSpan, hfrGet, h, VmState.setReg, Bool.false_and,
                 PackedIrState.clearWins, PackedIrState.setReg, PackedIrState.invalidateWin]
  | alu64Reg aop dst src =>
    dsimp only [evalInlineLeafOneOp] at hev
    rw [hvm1Get, hvm1Get] at hev
    cases h : evalAlu64 ir.version aop false (vm.getReg dst) (vm.getReg src) with
    | none => rw [h] at hev; cases hev
    | some v =>
      rw [h] at hev; injection hev with hev; subst hev
      refine ⟨setReg_preserves_regsWf _ _ _ hwf, rfl, ?_⟩
      simp only [stepOpView, IrOpView.slotSpan, hfrGet, h, VmState.setReg, Bool.false_and,
                 PackedIrState.clearWins, PackedIrState.setReg, PackedIrState.invalidateWin]
  | alu32Imm aop dst imm =>
    dsimp only [evalInlineLeafOneOp] at hev
    rw [hvm1Get] at hev
    cases h : evalAlu32 ir.version aop true (vm.getReg dst) (sext32To64 imm) with
    | none => rw [h] at hev; cases hev
    | some v =>
      rw [h] at hev; injection hev with hev; subst hev
      refine ⟨setReg_preserves_regsWf _ _ _ hwf, rfl, ?_⟩
      simp only [stepOpView, IrOpView.slotSpan, hfrGet, h, VmState.setReg, Bool.false_and,
                 PackedIrState.clearWins, PackedIrState.setReg, PackedIrState.invalidateWin]
  | alu32Reg aop dst src =>
    dsimp only [evalInlineLeafOneOp] at hev
    rw [hvm1Get, hvm1Get] at hev
    cases h : evalAlu32 ir.version aop false (vm.getReg dst) (vm.getReg src) with
    | none => rw [h] at hev; cases hev
    | some v =>
      rw [h] at hev; injection hev with hev; subst hev
      refine ⟨setReg_preserves_regsWf _ _ _ hwf, rfl, ?_⟩
      simp only [stepOpView, IrOpView.slotSpan, hfrGet, h, VmState.setReg, Bool.false_and,
                 PackedIrState.clearWins, PackedIrState.setReg, PackedIrState.invalidateWin]
  | endian k dst =>
    dsimp only [evalInlineLeafOneOp] at hev
    injection hev with hev; subst hev
    refine ⟨setReg_preserves_regsWf _ _ _ hwf, rfl, ?_⟩
    simp only [stepOpView, IrOpView.slotSpan, hfrGet, hvm1Get, VmState.setReg, Bool.false_and,
               PackedIrState.clearWins, PackedIrState.setReg, PackedIrState.invalidateWin]
  | lddw dst imm64 =>
    dsimp only [evalInlineLeafOneOp] at hev
    injection hev with hev; subst hev
    refine ⟨setReg_preserves_regsWf _ _ _ hwf, rfl, ?_⟩
    simp only [stepOpView, IrOpView.slotSpan, VmState.setReg, Bool.false_and,
               PackedIrState.clearWins, PackedIrState.setReg, PackedIrState.invalidateWin]
  | ldx w dst src off =>
    dsimp only [evalInlineLeafOneOp] at hev
    rw [hvm1Get, hvm1Mem] at hev
    cases h : vm.mem.loadWithCfg ir.cfg w (vm.getReg src + sextInt64 off.toInt) with
    | none => rw [h] at hev; cases hev
    | some v =>
      rw [h] at hev; injection hev with hev; subst hev
      refine ⟨setReg_preserves_regsWf _ _ _ hwf, rfl, ?_⟩
      simp only [stepOpView, IrOpView.slotSpan, hfrGet, hfrMem, h, VmState.setReg, Bool.false_and,
                 PackedIrState.clearWins, PackedIrState.setReg, PackedIrState.invalidateWin]
  | stx w dst src off =>
    dsimp only [evalInlineLeafOneOp] at hev
    rw [hvm1Get, hvm1Get, hvm1Mem] at hev
    cases h : vm.mem.storeWithCfg ir.cfg w (vm.getReg dst + sextInt64 off.toInt) (vm.getReg src) with
    | none => rw [h] at hev; cases hev
    | some mem' =>
      rw [h] at hev; injection hev with hev; subst hev
      refine ⟨hwf, rfl, ?_⟩
      simp only [stepOpView, IrOpView.slotSpan, hfrGet, hfrMem, h, Bool.false_and, PackedIrState.clearWins]
  | stImm w dst off imm =>
    dsimp only [evalInlineLeafOneOp] at hev
    rw [hvm1Get, hvm1Mem] at hev
    cases h : vm.mem.storeWithCfg ir.cfg w (vm.getReg dst + sextInt64 off.toInt) (sext32To64 imm) with
    | none => rw [h] at hev; cases hev
    | some mem' =>
      rw [h] at hev; injection hev with hev; subst hev
      refine ⟨hwf, rfl, ?_⟩
      simp only [stepOpView, IrOpView.slotSpan, hfrGet, hfrMem, h, Bool.false_and, PackedIrState.clearWins]
  | fastFrameLoad w dst off =>
    dsimp only [evalInlineLeafOneOp] at hev
    rw [hvm1Get, hvm1Mem] at hev
    cases h : vm.mem.loadWithCfg ir.cfg w (vm.getReg 10 + sextInt64 off.toInt) with
    | none => rw [h] at hev; cases hev
    | some v =>
      rw [h] at hev; injection hev with hev; subst hev
      refine ⟨setReg_preserves_regsWf _ _ _ hwf, rfl, ?_⟩
      simp only [stepOpView, IrOpView.slotSpan, hfrGet, hfrMem, h, VmState.setReg, Bool.false_and,
                 PackedIrState.clearWins, PackedIrState.setReg, PackedIrState.invalidateWin]
  | fastFrameStoreReg w src off =>
    dsimp only [evalInlineLeafOneOp] at hev
    rw [hvm1Get, hvm1Get, hvm1Mem] at hev
    cases h : vm.mem.storeWithCfg ir.cfg w (vm.getReg 10 + sextInt64 off.toInt) (vm.getReg src) with
    | none => rw [h] at hev; cases hev
    | some mem' =>
      rw [h] at hev; injection hev with hev; subst hev
      refine ⟨hwf, rfl, ?_⟩
      simp only [stepOpView, IrOpView.slotSpan, hfrGet, hfrMem, h, Bool.false_and, PackedIrState.clearWins]
  | fastFrameStoreImm w off imm =>
    dsimp only [evalInlineLeafOneOp] at hev
    rw [hvm1Get, hvm1Mem] at hev
    cases h : vm.mem.storeWithCfg ir.cfg w (vm.getReg 10 + sextInt64 off.toInt) (sext32To64 imm) with
    | none => rw [h] at hev; cases hev
    | some mem' =>
      rw [h] at hev; injection hev with hev; subst hev
      refine ⟨hwf, rfl, ?_⟩
      simp only [stepOpView, IrOpView.slotSpan, hfrGet, hfrMem, h, Bool.false_and, PackedIrState.clearWins]
  | ja off =>
    dsimp only [evalInlineLeafOneOp] at hev
    injection hev with hev; subst hev
    exact ⟨hwf, rfl, by simp only [stepOpView, Bool.false_and, PackedIrState.clearWins]⟩
  | jcc64Imm cond dst off imm =>
    dsimp only [evalInlineLeafOneOp] at hev
    injection hev with hev; subst hev
    exact ⟨hwf, rfl, by simp only [stepOpView, IrOpView.slotSpan, hfrGet, hvm1Get, Bool.false_and, PackedIrState.clearWins]⟩
  | jcc64Reg cond dst src off =>
    dsimp only [evalInlineLeafOneOp] at hev
    injection hev with hev; subst hev
    exact ⟨hwf, rfl, by simp only [stepOpView, IrOpView.slotSpan, hfrGet, hvm1Get, Bool.false_and, PackedIrState.clearWins]⟩
  | jcc32Imm cond dst off imm =>
    dsimp only [evalInlineLeafOneOp] at hev
    injection hev with hev; subst hev
    exact ⟨hwf, rfl, by simp only [stepOpView, IrOpView.slotSpan, hfrGet, hvm1Get, Bool.false_and, PackedIrState.clearWins]⟩
  | jcc32Reg cond dst src off =>
    dsimp only [evalInlineLeafOneOp] at hev
    injection hev with hev; subst hev
    exact ⟨hwf, rfl, by simp only [stepOpView, IrOpView.slotSpan, hfrGet, hvm1Get, Bool.false_and, PackedIrState.clearWins]⟩
  | _ => cases hev

/-- Evaluate up to `rem` steps of an inline leaf body in place (`vm.frames` NEVER touched). -/
def evalInlineLeafLoop (ir : PackedIrProg) : Nat → VmState → Option (Nat × VmState)
  | 0, _ => none
  | rem + 1, vm =>
    if decide (vm.cu ≤ 0) || decide (vm.pc ≥ ir.numSlots) then none
    else
      let op := ir.getSlot vm.pc
      match op with
      | .exit => some (0, { vm with cu := vm.cu - 1 })
      | _ =>
        match evalInlineLeafOneOp ir op vm with
        | none => none
        | some vm' =>
          match evalInlineLeafLoop ir rem vm' with
          | none => none
          | some (k, vmExit1) => some (k + 1, vmExit1)

private theorem evalInlineLeafLoop_sim (ir : PackedIrProg) (sys : SyscallHandler)
    (callerFrs : Array CallFrame) (frame : CallFrame) :
    ∀ (rem : Nat) (vm : VmState) {k : Nat} {vmExit1 : VmState},
      RegsWf vm →
      evalInlineLeafLoop ir rem vm = some (k, vmExit1) →
      RegsWf vmExit1 ∧
      vmExit1.frames = vm.frames ∧
      let vmRet := { ((((vmExit1.setReg 6 frame.savedR6).setReg 7 frame.savedR7).setReg 8 frame.savedR8).setReg 9 frame.savedR9).setReg 10 frame.savedR10
                     with frames := callerFrs, pc := frame.returnPc }
      iter (packedDeoptStep ir sys) (k + 1)
        (.running (PackedIrState.clearWins { vm with frames := callerFrs.push frame } false)) =
        some (.running (PackedIrState.clearWins vmRet false))
  | 0, _, _, _, _, h => by cases h
  | rem + 1, vm, k, vmExit1, hwf, h => by
    unfold evalInlineLeafLoop at h
    by_cases hbad : (decide (vm.cu ≤ 0) || decide (vm.pc ≥ ir.numSlots)) = true
    · simp [hbad] at h
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
      have hcu : ¬ vm.cu ≤ 0 := hbad.1
      have hpc : vm.pc < ir.numSlots := by omega
      by_cases hexit : ir.getSlot vm.pc = .exit
      · rw [hexit] at h
        injection h with hpair
        have hk : 0 = k := congrArg Prod.fst hpair
        have hve : { vm with cu := vm.cu - 1 } = vmExit1 := congrArg Prod.snd hpair
        subst hk; subst hve
        refine ⟨hwf, rfl, ?_⟩
        have hpcGe : ¬ ({ vm with frames := callerFrs.push frame } : VmState).pc ≥ ir.numSlots := by
          dsimp only; omega
        have hpos : (callerFrs.push frame).size > 0 := by rw [Array.size_push]; omega
        have hltPush : callerFrs.size < (callerFrs.push frame).size := by rw [Array.size_push]; omega
        have hback : (callerFrs.push frame).back! = frame := by
          simp only [Array.back!, Array.size_push, Nat.add_sub_cancel]
          rw [getElem!_pos _ callerFrs.size hltPush, Array.getElem_push_eq]
        have hpop : (callerFrs.push frame).pop = callerFrs := by
          apply Array.ext
          · simp
          · intro i hi1 hi2; rw [Array.getElem_pop, Array.getElem_push_lt hi2]
        have hstep : stepPackedIr ir sys
            (PackedIrState.clearWins { vm with frames := callerFrs.push frame } false) =
            .cont (PackedIrState.clearWins
              { ((((({ vm with cu := vm.cu - 1 }).setReg 6 frame.savedR6).setReg 7 frame.savedR7).setReg 8 frame.savedR8).setReg 9 frame.savedR9).setReg 10 frame.savedR10
                with frames := callerFrs, pc := frame.returnPc } false) := by
          unfold stepPackedIr
          simp only [PackedIrState.clearWins, hcu, hpcGe, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hexit,
            stepOpView, hpos, hback, hpop, VmState.setReg]
        simp [iter, packedDeoptStep, hstep]
      · have hnotExit : (match ir.getSlot vm.pc with
            | .exit => some (0, { vm with cu := vm.cu - 1 })
            | _ =>
              match evalInlineLeafOneOp ir (ir.getSlot vm.pc) vm with
              | none => none
              | some vm' =>
                match evalInlineLeafLoop ir rem vm' with
                | none => none
                | some (k, vmExit1) => some (k + 1, vmExit1)) =
            (match evalInlineLeafOneOp ir (ir.getSlot vm.pc) vm with
             | none => none
             | some vm' =>
               match evalInlineLeafLoop ir rem vm' with
               | none => none
               | some (k, vmExit1) => some (k + 1, vmExit1)) := by
          cases hop : ir.getSlot vm.pc with
          | exit => exact absurd hop hexit
          | _ => rfl
        rw [hnotExit] at h
        cases h1 : evalInlineLeafOneOp ir (ir.getSlot vm.pc) vm with
        | none => rw [h1] at h; cases h
        | some vm' =>
          rw [h1] at h; dsimp only at h
          cases h2 : evalInlineLeafLoop ir rem vm' with
          | none => rw [h2] at h; cases h
          | some p2 =>
            rcases p2 with ⟨k0, vmF⟩
            rw [h2] at h; dsimp only at h
            injection h with hpair
            have hk : k0 + 1 = k := congrArg Prod.fst hpair
            have hvf : vmF = vmExit1 := congrArg Prod.snd hpair
            subst hk; subst hvf
            obtain ⟨hwf', hfr', hstep1⟩ :=
              evalInlineLeafOneOp_sim ir sys (ir.getSlot vm.pc) vm vm' (callerFrs.push frame)
                hcu hpc rfl hwf h1
            obtain ⟨hwfFin, hfrFin, hiterRest⟩ :=
              evalInlineLeafLoop_sim ir sys callerFrs frame rem vm' hwf' h2
            refine ⟨hwfFin, hfrFin.trans hfr', ?_⟩
            rw [show k0 + 1 + 1 = 1 + (k0 + 1) by omega, iter_add]
            have hi1 : iter (packedDeoptStep ir sys) 1
                (.running (PackedIrState.clearWins { vm with frames := callerFrs.push frame } false)) =
                some (.running (PackedIrState.clearWins { vm' with frames := callerFrs.push frame } false)) := by
              simp [iter, packedDeoptStep, hstep1]
            rw [hi1]; exact hiterRest

/-- Funded zero-frame inline `.callImm` evaluator: verifies `cu ≥ 1 + leafBound + 1` and
    `frames.size + 1 < cfg.maxCallDepth`, saves `r6..r10` in unboxed locals (`0` `CallFrame`
    allocation!), runs `evalInlineLeafLoop`, and restores `r6..r10` at `callPc + 1`. -/
def execInlineLeafCall (ir : PackedIrProg) (callPc tgt leafBound : Nat) (vm0 : VmState) :
    Option (Nat × VmState) :=
  if decide (tgt < ir.numSlots) && (ir.getSlot tgt != .empty) &&
     decide (vm0.frames.size + 1 < ir.cfg.maxCallDepth) &&
     decide (((1 + leafBound + 1 : Nat) : Int) ≤ vm0.cu.toInt) then
    let savedR6  := vm0.getReg 6
    let savedR7  := vm0.getReg 7
    let savedR8  := vm0.getReg 8
    let savedR9  := vm0.getReg 9
    let savedR10 := vm0.getReg 10
    let bump     := callFrameBump ir.version ir.cfg
    let vmEntry  := { ({ vm0 with cu := vm0.cu - 1 }).setReg 10 (savedR10 + bump) with pc := tgt }
    match evalInlineLeafLoop ir (leafBound + 1) vmEntry with
    | none => none
    | some (k, vmExit1) =>
      let vmRet := { ((((vmExit1.setReg 6 savedR6).setReg 7 savedR7).setReg 8 savedR8).setReg 9 savedR9).setReg 10 savedR10
                     with pc := callPc + 1 }
      some (1 + k + 1, vmRet)
  else none

private theorem execInlineLeafCall_sim (ir : PackedIrProg) (sys : SyscallHandler)
    (callPc : Nat) (tgtU32 : UInt32) (leafBound : Nat) (vm0 : VmState)
    {ticks : Nat} {vmRet : VmState}
    (hcu : ¬ vm0.cu ≤ 0) (hpcEq : vm0.pc = callPc) (hpcLt : callPc < ir.numSlots)
    (hop : ir.getSlot callPc = .callImm tgtU32)
    (hwf : RegsWf vm0)
    (hexec : execInlineLeafCall ir callPc tgtU32.toNat leafBound vm0 = some (ticks, vmRet)) :
    2 ≤ ticks ∧
    RegsWf vmRet ∧
    vmRet.frames = vm0.frames ∧
    iter (packedDeoptStep ir sys) ticks (.running (PackedIrState.clearWins vm0 false)) =
      some (.running (PackedIrState.clearWins vmRet false)) := by
  unfold execInlineLeafCall at hexec
  split at hexec
  · rename_i hguards
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguards
    rcases hguards with ⟨⟨⟨htgtLt, htgtNe⟩, hdepth⟩, _⟩
    have htgtBeqF : (ir.getSlot tgtU32.toNat == .empty) = false := by
      unfold bne at htgtNe; cases h : (ir.getSlot tgtU32.toNat == .empty) <;> simp [h] at htgtNe ⊢
    dsimp only at hexec
    let bump := callFrameBump ir.version ir.cfg
    let vmEntry := { ({ vm0 with cu := vm0.cu - 1 }).setReg 10 (vm0.getReg 10 + bump) with pc := tgtU32.toNat }
    cases hloop : evalInlineLeafLoop ir (leafBound + 1) vmEntry with
    | none => rw [hloop] at hexec; cases hexec
    | some pk =>
      rcases pk with ⟨k, vmExit1⟩
      rw [hloop] at hexec
      injection hexec with hpair
      have hticks : 1 + k + 1 = ticks := congrArg Prod.fst hpair
      have hret : { ((((vmExit1.setReg 6 (vm0.getReg 6)).setReg 7 (vm0.getReg 7)).setReg 8 (vm0.getReg 8)).setReg 9 (vm0.getReg 9)).setReg 10 (vm0.getReg 10)
                    with pc := callPc + 1 } = vmRet := congrArg Prod.snd hpair
      subst hticks; subst hret
      let frame : CallFrame := {
        savedR6 := vm0.getReg 6, savedR7 := vm0.getReg 7,
        savedR8 := vm0.getReg 8, savedR9 := vm0.getReg 9,
        savedR10 := vm0.getReg 10, returnPc := callPc + 1 }
      have hwfEntry : RegsWf vmEntry := setReg_preserves_regsWf _ _ _ hwf
      obtain ⟨hwfEx, hfrEx, hiterBody⟩ :=
        evalInlineLeafLoop_sim ir sys vm0.frames frame (leafBound + 1) vmEntry hwfEntry hloop
      have hfrEntry : vmExit1.frames = vm0.frames := hfrEx
      have hwfRet : RegsWf { ((((vmExit1.setReg 6 (vm0.getReg 6)).setReg 7 (vm0.getReg 7)).setReg 8 (vm0.getReg 8)).setReg 9 (vm0.getReg 9)).setReg 10 (vm0.getReg 10)
                             with pc := callPc + 1 } :=
        setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _
          (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _
            (setReg_preserves_regsWf _ _ _ hwfEx))))
      refine ⟨by omega, hwfRet, hfrEntry, ?_⟩
      have hcallStep : stepPackedIr ir sys (PackedIrState.clearWins vm0 false) =
          .cont (PackedIrState.clearWins { vmEntry with frames := vm0.frames.push frame } false) := by
        unfold stepPackedIr
        have hpcGe : ¬ callPc ≥ ir.numSlots := by omega
        have hbadTgt : (decide (tgtU32.toNat ≥ ir.numSlots) || (ir.getSlot tgtU32.toNat == .empty)) = false := by
          simp [show ¬ (tgtU32.toNat ≥ ir.numSlots) by omega, htgtBeqF]
        have hbadDep : ¬ (vm0.frames.size + 1 ≥ ir.cfg.maxCallDepth) := by omega
        simp only [PackedIrState.clearWins, hcu, hpcEq, hpcGe, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hop,
          stepOpView, IrOpView.slotSpan, hbadTgt, hbadDep, VmState.getReg, VmState.setReg, vmEntry, frame, bump]
      rw [show 1 + k + 1 = 1 + (k + 1) by omega, iter_add]
      have hi1 : iter (packedDeoptStep ir sys) 1 (.running (PackedIrState.clearWins vm0 false)) =
          some (.running (PackedIrState.clearWins { vmEntry with frames := vm0.frames.push frame } false)) := by
        simp [iter, packedDeoptStep, hcallStep]
      rw [hi1]; dsimp only [Option.bind]
      have hretEq : ({ ((((vmExit1.setReg 6 frame.savedR6).setReg 7 frame.savedR7).setReg 8 frame.savedR8).setReg 9 frame.savedR9).setReg 10 frame.savedR10
                       with frames := vm0.frames, pc := frame.returnPc } : VmState) =
          { ((((vmExit1.setReg 6 (vm0.getReg 6)).setReg 7 (vm0.getReg 7)).setReg 8 (vm0.getReg 8)).setReg 9 (vm0.getReg 9)).setReg 10 (vm0.getReg 10)
            with pc := callPc + 1 } := by
        cases vmExit1; dsimp only at hfrEntry; subst hfrEntry; rfl
      simpa only [hretEq] using hiterBody
  · cases hexec

/-- Fast zero-call-overhead execution state (`0` `CallFrame` allocation on funded leaf calls). -/
structure LeafFastState where
  vm          : VmState
  halted      : Option ExitCode := none
  enteredFast : Bool            := true
  deriving Inhabited

namespace LeafFastState

def toPhaseState (st : LeafFastState) : PackedPhaseState :=
  match st.halted with
  | some c => .halted c st.vm
  | none   => .running (PackedIrState.clearWins st.vm false)

def toStepOutcome (st : LeafFastState) : StepOutcome :=
  match st.halted with
  | some c => .halt c st.vm
  | none   => .halt .outOfCompute st.vm

end LeafFastState

@[inline] def leafFastInit (ir : PackedIrProg) (vm : VmState) : LeafFastState where
  vm          := vm
  enteredFast := !ir.version.manualStackFrameBump && decide (11 ≤ vm.regs.size)

/-- Inspect `(nextState, baseDeoptTicks)` for one step of `leafInlineFastStep`. -/
def leafInlineFastStepWithTicks (ir : PackedIrProg) (st : LeafFastState) :
    Option (Nat × LeafFastState) :=
  if st.halted.isSome || !st.enteredFast then none
  else if st.vm.cu ≤ 0 then
    some (1, { st with halted := some .outOfCompute })
  else if st.vm.pc ≥ ir.numSlots then
    some (1, { st with vm := { st.vm with cu := st.vm.cu - 1 }, halted := some .executionOverrun })
  else
    let pc := st.vm.pc
    let op := ir.getSlot pc
    match op with
    | .callImm tgtU32 =>
      match acyclicLeafBound ir tgtU32.toNat with
      | none => none
      | some leafBound =>
        match execInlineLeafCall ir pc tgtU32.toNat leafBound st.vm with
        | none => none
        | some (ticks, vmRet) => some (ticks, { st with vm := vmRet })
    | .exit =>
      if st.vm.frames.size == 0 then
        some (1, { st with vm := { st.vm with cu := st.vm.cu - 1 }, halted := some .ok })
      else none
    | _ =>
      match evalInlineLeafOneOp ir op st.vm with
      | none => none
      | some vm' => some (1, { st with vm := vm' })

/-- **1-Step Funded Zero-Call-Overhead Leaf-Inlining Fast Stepper (`leafInlineFastStep`):** -/
@[inline] def leafInlineFastStep (ir : PackedIrProg) (st : LeafFastState) : Option LeafFastState :=
  (leafInlineFastStepWithTicks ir st).map Prod.snd

/-- Base `packedDeoptStep` ticks corresponding to one fast step from `st`. -/
@[inline] def fastStepBaseTicks (ir : PackedIrProg) (st : LeafFastState) : Nat :=
  match leafInlineFastStepWithTicks ir st with
  | some (t, _) => t
  | none        => 0

/-- Total base `packedDeoptStep` ticks corresponding to `n` fast steps starting from `st`. -/
def fastRunBaseTicks (ir : PackedIrProg) : Nat → LeafFastState → Nat
  | 0, _ => 0
  | n + 1, st =>
    match leafInlineFastStep ir st with
    | none     => 0
    | some st' => fastStepBaseTicks ir st + fastRunBaseTicks ir n st'

private theorem fastRunBaseTicks_add (ir : PackedIrProg) :
    ∀ (n1 n2 : Nat) (s0 s1 : LeafFastState),
      iter (leafInlineFastStep ir) n1 s0 = some s1 →
      fastRunBaseTicks ir (n1 + n2) s0 =
        fastRunBaseTicks ir n1 s0 + fastRunBaseTicks ir n2 s1
  | 0, n2, s0, s1, hit => by
    simp only [iter, Option.some.injEq] at hit
    subst hit
    simp [fastRunBaseTicks]
  | n1 + 1, n2, s0, s1, hit => by
    rw [Nat.succ_add]
    simp only [iter] at hit
    cases h1 : leafInlineFastStep ir s0 with
    | none => rw [h1] at hit; cases hit
    | some sm =>
      rw [h1] at hit; dsimp only [Option.bind] at hit
      simp only [fastRunBaseTicks, h1]
      rw [fastRunBaseTicks_add ir n1 n2 sm s1 hit, Nat.add_assoc]

def LeafFastInv (_ir : PackedIrProg) (st : LeafFastState) : Prop :=
  st.enteredFast = true → RegsWf st.vm

theorem leafFastInit_inv (ir : PackedIrProg) (vm : VmState) :
    LeafFastInv ir (leafFastInit ir vm) := by
  intro he
  dsimp only [leafFastInit] at he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  exact he.2

set_option maxHeartbeats 800000 in
theorem leafInlineFastStep_sim (ir : PackedIrProg) (sys : SyscallHandler)
    {st st' : LeafFastState} (hinv : LeafFastInv ir st)
    (hstep : leafInlineFastStep ir st = some st') :
    let ticks := fastStepBaseTicks ir st
    1 ≤ ticks ∧
    iter (packedDeoptStep ir sys) ticks st.toPhaseState = some st'.toPhaseState ∧
    LeafFastInv ir st' := by
  unfold leafInlineFastStep fastStepBaseTicks at *
  cases hwt : leafInlineFastStepWithTicks ir st with
  | none => rw [hwt] at hstep; cases hstep
  | some p =>
    rcases p with ⟨ticks, s2⟩
    rw [hwt] at hstep
    simp only [Option.map_some, Option.some.injEq] at hstep
    subst hstep
    dsimp only
    unfold leafInlineFastStepWithTicks at hwt
    by_cases hstop : (st.halted.isSome || !st.enteredFast) = true
    · simp [hstop] at hwt
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hwt
      have hhalt : st.halted = none := by
        cases hh : st.halted
        · rfl
        · exfalso; apply hstop; simp [hh]
      have hent : st.enteredFast = true := by
        cases he : st.enteredFast
        · exfalso; apply hstop; simp [he]
        · rfl
      have hwf : RegsWf st.vm := hinv hent
      have hps : st.toPhaseState = .running (PackedIrState.clearWins st.vm false) := by
        simp [LeafFastState.toPhaseState, hhalt]
      rw [hps]
      by_cases hcu : st.vm.cu ≤ 0
      · simp only [hcu, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hwt
        rcases hwt with ⟨rfl, rfl⟩
        refine ⟨Nat.le_refl 1, ?_, fun _ => hwf⟩
        have hst0 := stepPackedIr_cu_le_zero ir sys (PackedIrState.clearWins st.vm false) hcu
        simp only [iter, packedDeoptStep, hst0, Option.bind_some, LeafFastState.toPhaseState]
        rfl
      · simp only [hcu, ↓reduceIte] at hwt
        by_cases hpcGe : st.vm.pc ≥ ir.numSlots
        · simp only [hpcGe, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hwt
          rcases hwt with ⟨rfl, rfl⟩
          refine ⟨Nat.le_refl 1, ?_, fun _ => hwf⟩
          have hst1 : stepPackedIr ir sys (PackedIrState.clearWins st.vm false) =
              .halt .executionOverrun { st.vm with cu := st.vm.cu - 1 } := by
            unfold stepPackedIr
            simp only [PackedIrState.clearWins, hcu, hpcGe, ↓reduceIte]
          simp only [iter, packedDeoptStep, hst1, Option.bind_some, LeafFastState.toPhaseState]
        · simp only [hpcGe, ↓reduceIte] at hwt
          have hpcLt : st.vm.pc < ir.numSlots := by omega
          by_cases hcall : ∃ tgtU32, ir.getSlot st.vm.pc = .callImm tgtU32
          · obtain ⟨tgtU32, hop⟩ := hcall
            rw [hop] at hwt; dsimp only at hwt
            cases hb : acyclicLeafBound ir tgtU32.toNat with
            | none => rw [hb] at hwt; cases hwt
            | some lb =>
              rw [hb] at hwt; dsimp only at hwt
              cases hex : execInlineLeafCall ir st.vm.pc tgtU32.toNat lb st.vm with
              | none => rw [hex] at hwt; cases hwt
              | some pv =>
                rcases pv with ⟨t, vmRet⟩
                rw [hex] at hwt; dsimp only at hwt
                injection hwt with hpair
                have ht : t = ticks := congrArg Prod.fst hpair
                have hs : { st with vm := vmRet } = s2 := congrArg Prod.snd hpair
                subst ht; subst hs
                obtain ⟨ht2, hwfRet, _, hiter⟩ :=
                  execInlineLeafCall_sim ir sys st.vm.pc tgtU32 lb st.vm hcu rfl hpcLt hop hwf hex
                exact ⟨by omega, by simpa [LeafFastState.toPhaseState, hhalt] using hiter,
                       fun _ => hwfRet⟩
          · by_cases hexit : ir.getSlot st.vm.pc = .exit
            · rw [hexit] at hwt
              by_cases hfr0 : (st.vm.frames.size == 0) = true
              · simp only [hfr0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hwt
                rcases hwt with ⟨rfl, rfl⟩
                have hsz0 : st.vm.frames.size = 0 := beq_iff_eq.mp hfr0
                refine ⟨Nat.le_refl 1, ?_, fun _ => hwf⟩
                simp [iter, packedDeoptStep, stepPackedIr, hcu, hpcGe, PackedIrState.clearWins,
                      hexit, stepOpView, hsz0, LeafFastState.toPhaseState]
              · simp [hfr0] at hwt
            · have hnotCE : (match ir.getSlot st.vm.pc with
                  | .callImm tgtU32 =>
                    match acyclicLeafBound ir tgtU32.toNat with
                    | none => none
                    | some lb =>
                      match execInlineLeafCall ir st.vm.pc tgtU32.toNat lb st.vm with
                      | none => none
                      | some (t, vmRet) => some (t, { st with vm := vmRet })
                  | .exit =>
                    if st.vm.frames.size == 0 then
                      some (1, { st with vm := { st.vm with cu := st.vm.cu - 1 }, halted := some .ok })
                    else none
                  | _ =>
                    match evalInlineLeafOneOp ir (ir.getSlot st.vm.pc) st.vm with
                    | none => none
                    | some vm' => some (1, { st with vm := vm' })) =
                  (match evalInlineLeafOneOp ir (ir.getSlot st.vm.pc) st.vm with
                   | none => none
                   | some vm' => some (1, { st with vm := vm' })) := by
                cases h : ir.getSlot st.vm.pc with
                | callImm t => exact absurd ⟨t, h⟩ hcall
                | exit => exact absurd h hexit
                | _ => rfl
              rw [hnotCE] at hwt
              cases hev : evalInlineLeafOneOp ir (ir.getSlot st.vm.pc) st.vm with
              | none => rw [hev] at hwt; cases hwt
              | some vm' =>
                rw [hev] at hwt
                injection hwt with hpair
                have ht : 1 = ticks := congrArg Prod.fst hpair
                have hs : { st with vm := vm' } = s2 := congrArg Prod.snd hpair
                subst ht; subst hs
                obtain ⟨hwf', hfr', hstep1⟩ :=
                  evalInlineLeafOneOp_sim ir sys (ir.getSlot st.vm.pc) st.vm vm' st.vm.frames
                    hcu hpcLt rfl hwf hev
                have hvmEq : { st.vm with frames := st.vm.frames } = st.vm := by cases st.vm; rfl
                have hvmEq' : { vm' with frames := st.vm.frames } = vm' := by
                  cases vm'; dsimp only at hfr'; subst hfr'; rfl
                rw [hvmEq, hvmEq'] at hstep1
                exact ⟨Nat.le_refl 1,
                       by simp [iter, packedDeoptStep, hstep1, LeafFastState.toPhaseState, hhalt],
                       fun _ => hwf'⟩

theorem iter_leafInlineFastStep_sim (ir : PackedIrProg) (sys : SyscallHandler) :
    ∀ (n : Nat) {ps : PackedPhaseState} {st z : LeafFastState},
      ps = st.toPhaseState →
      LeafFastInv ir st →
      iter (leafInlineFastStep ir) n st = some z →
      (1 ≤ n → 1 ≤ fastRunBaseTicks ir n st) ∧
      iter (packedDeoptStep ir sys) (fastRunBaseTicks ir n st) ps = some z.toPhaseState ∧
      LeafFastInv ir z
  | 0, ps, st, z, hps, hinv, hit => by
    simp only [iter, Option.some.injEq] at hit
    subst hit; subst hps
    exact ⟨fun h => absurd h (by decide), rfl, hinv⟩
  | n + 1, ps, st, z, hps, hinv, hit => by
    simp only [iter] at hit
    cases h1 : leafInlineFastStep ir st with
    | none => rw [h1] at hit; cases hit
    | some st1 =>
      rw [h1] at hit; dsimp only [Option.bind] at hit
      obtain ⟨ht1, hiter1, hinv1⟩ := leafInlineFastStep_sim ir sys hinv h1
      obtain ⟨_, hiterRest, hinvZ⟩ := iter_leafInlineFastStep_sim ir sys n rfl hinv1 hit
      simp only [fastRunBaseTicks, h1]
      refine ⟨fun _ => by omega, ?_, hinvZ⟩
      rw [hps, iter_add, hiter1]; exact hiterRest

/-! ## 4. `SkewSpan.Handover` / `Skew.stitchSkew` Laws & Whole-Program Runner -/

def leafFastComp (ir : PackedIrProg) : Comp :=
  runs (leafInlineFastStep ir)

def leafFastBridge (ir : PackedIrProg) (sys : SyscallHandler) : Comp where
  State := { p : PackedPhaseState × LeafFastState //
             p.1 = p.2.toPhaseState ∧ LeafFastInv ir p.2 }
  Run x y := { r : (packedPhaseComp ir sys).Run x.1.1 y.1.1 ×
                   (leafFastComp ir).Run x.1.2 y.1.2 //
               r.1.1 = fastRunBaseTicks ir r.2.1 x.1.2 }
  stay x := ⟨((packedPhaseComp ir sys).stay _, (leafFastComp ir).stay _), rfl⟩
  seq a b := ⟨((packedPhaseComp ir sys).seq a.1.1 b.1.1, (leafFastComp ir).seq a.1.2 b.1.2), by
    show a.1.1.1 + b.1.1.1 = fastRunBaseTicks ir (a.1.2.1 + b.1.2.1) _
    rw [fastRunBaseTicks_add ir a.1.2.1 b.1.2.1 _ _ a.1.2.2, a.2, b.2]⟩
  stay_seq a := Subtype.ext (Prod.ext ((packedPhaseComp ir sys).stay_seq _)
                                      ((leafFastComp ir).stay_seq _))
  seq_stay a := Subtype.ext (Prod.ext ((packedPhaseComp ir sys).seq_stay _)
                                      ((leafFastComp ir).seq_stay _))
  assoc a b c := Subtype.ext (Prod.ext ((packedPhaseComp ir sys).assoc _ _ _)
                                       ((leafFastComp ir).assoc _ _ _))

def leafInlineFastSkew (ir : PackedIrProg) (sys : SyscallHandler) :
    Skew (packedPhaseComp ir sys) (leafFastComp ir) where
  B := leafFastBridge ir sys
  up := ⟨fun x => x.1.1, fun f => f.1.1, fun _ => rfl, fun _ _ => rfl⟩
  down := ⟨fun x => x.1.2, fun f => f.1.2, fun _ => rfl, fun _ _ => rfl⟩
  RealizePt := VmState
  ObservePt := { s : LeafFastState // LeafFastInv ir s }
  realizeAt vm := ⟨(.running (PackedIrState.clearWins vm false), leafFastInit ir vm),
                   rfl, leafFastInit_inv ir vm⟩
  observeAt o := ⟨(o.1.toPhaseState, o.1), rfl, o.2⟩

/-- **Zero-Corruption Monotonic Handover Interface (`leafInlineHandover`):**
    Hands over from any fast `ObservePt` (e.g. an underfunded or deep `.callImm f`, a mid-leaf
    faulting call, or a syscall) directly to `.running (PackedIrState.clearWins s.vm false)` in
    `deoptBaseSkew` with `0` state mutation and `0` abstract slack (`stay`). -/
def leafInlineHandover (ir : PackedIrProg) (sys : SyscallHandler) :
    Handover (leafInlineFastSkew ir sys) (deoptBaseSkew ir sys) where
  Cross := { s : LeafFastState // s.halted = none ∧ LeafFastInv ir s }
  src c := ⟨c.1, c.2.2⟩
  dst c := .running (PackedIrState.clearWins c.1.vm false)
  bridge c := ⟨0, by
    show some c.1.toPhaseState = some (.running (PackedIrState.clearWins c.1.vm false))
    simp [LeafFastState.toPhaseState, c.2.1]⟩

/-- **Stitched Funded Leaf-Inliner + Shared Cold-Deopt `Skew` Implementation (`leafInlineStitchedSkew`):** -/
def leafInlineStitchedSkew (ir : PackedIrProg) (sys : SyscallHandler) :
    Skew (packedPhaseComp ir sys) (leafInlineHandover ir sys).concrete :=
  Skew.stitchSkew (leafInlineFastSkew ir sys) (deoptBaseSkew ir sys) (leafInlineHandover ir sys)

def leafInlineFast_splitInterprets (ir : PackedIrProg) (sys : SyscallHandler) :
    (leafInlineFastSkew ir sys).SplitInterprets where
  lift r o f :=
    let ⟨_, hiterA, _⟩ :=
      iter_leafInlineFastStep_sim ir sys f.1 rfl (leafFastInit_inv ir r) f.2
    ⟨⟨(⟨fastRunBaseTicks ir f.1 (leafFastInit ir r), hiterA⟩, f), rfl⟩, rfl⟩
  agrees g h eq := by
    apply Subtype.ext
    have hdown : g.1.2.1 = h.1.2.1 := congrArg Subtype.val eq
    change g.1.1.1 = h.1.1.1
    rw [g.2, h.2, hdown]

/-- **Split Interpretability of `leafInlineStitchedSkew` (`leafInline_stitch_splitInterprets`).** -/
def leafInline_stitch_splitInterprets (ir : PackedIrProg) (sys : SyscallHandler) :
    (leafInlineStitchedSkew ir sys).SplitInterprets :=
  Skew.stitchSkew_splitInterprets (leafInlineHandover ir sys)
    (leafInlineFast_splitInterprets ir sys)
    (deoptBase_splitInterprets ir sys)

theorem leafInlineFast_observesWithin (ir : PackedIrProg) (sys : SyscallHandler) :
    (leafInlineFastSkew ir sys).ObservesWithin
      (fun _ => True) (fun r => (steps (leafInlineFastStep ir)).of r) := by
  let F := leafInlineFastSkew ir sys
  refine ⟨0, ?_⟩
  intro r z f
  obtain ⟨_, hiterA, hinvZ⟩ :=
    iter_leafInlineFastStep_sim ir sys f.1 rfl (leafFastInit_inv ir r) f.2
  let o : F.ObservePt := ⟨z, hinvZ⟩
  let g : F.B.Run (F.realizeAt r) (F.observeAt o) :=
    ⟨(⟨fastRunBaseTicks ir f.1 (leafFastInit ir r), hiterA⟩, f), rfl⟩
  exact ⟨o, g, (leafFastComp ir).stay z, ⟨trivial, Nat.le_refl 0⟩,
    ((leafFastComp ir).seq_stay f).symm⟩

/-- **Bounded-Slack Observability of `leafInlineStitchedSkew` (`leafInline_stitch_observesWithin`).** -/
theorem leafInline_stitch_observesWithin (ir : PackedIrProg) (sys : SyscallHandler) :
    (leafInlineStitchedSkew ir sys).ObservesWithin
      (stitchTest (fun _ => True) (fun _ => True) (fun _ => True))
      (stitchCost (fun r => (steps (leafInlineFastStep ir)).of r)
                  (fun r => (steps (packedDeoptStep ir sys)).of r)
                  (fun _ => 0)) :=
  Skew.stitchSkew_observesWithin (leafInlineHandover ir sys)
    (leafInlineFast_splitInterprets ir sys).lift
    (leafInlineFast_observesWithin ir sys)
    (deoptBase_observesWithin ir sys)

/-- **Bounded Liveness of `leafInlineStitchedSkew` (`leafInline_stitch_boundedLive`).** -/
theorem leafInline_stitch_boundedLive (ir : PackedIrProg) (sys : SyscallHandler) :
    let H := leafInlineHandover ir sys
    (leafInlineStitchedSkew ir sys).BoundedLive
      (posStepProgress (packedDeoptStep ir sys))
      (stitchProgress (leafFastComp ir) (packedPhaseComp ir sys)
        (fun c => (leafInlineFastSkew ir sys).down.at_ ((leafInlineFastSkew ir sys).observeAt (H.src c)))
        (fun c => (deoptBaseSkew ir sys).down.at_ ((deoptBaseSkew ir sys).realizeAt (H.dst c)))
        (posStepProgress (leafInlineFastStep ir))
        (posStepProgress (packedDeoptStep ir sys))) := by
  intro H
  refine Skew.stitchSkew_boundedLive H (leafInlineFast_splitInterprets ir sys).lift ?_ ?_
  · intro r z f hf
    obtain ⟨hposA, hiterA, hinvZ⟩ :=
      iter_leafInlineFastStep_sim ir sys f.1 rfl (leafFastInit_inv ir r) f.2
    refine ⟨⟨(z.toPhaseState, z), rfl, hinvZ⟩,
            ⟨(⟨fastRunBaseTicks ir f.1 (leafFastInit ir r), hiterA⟩, f), rfl⟩,
            (leafFastComp ir).stay z, rfl, hposA hf⟩
  · intro r z f hf
    exact ⟨z, f, (packedPhaseComp ir sys).stay z, rfl, hf⟩

private theorem runDeoptPhase_of_iter (ir : PackedIrProg) (sys : SyscallHandler) :
    ∀ (ticks fuel : Nat) (ps ps' : PackedPhaseState),
      ticks ≤ fuel →
      iter (packedDeoptStep ir sys) ticks ps = some ps' →
      runDeoptPhase ir sys fuel ps = runDeoptPhase ir sys (fuel - ticks) ps'
  | 0, fuel, ps, ps', _, hit => by
    simp only [iter, Option.some.injEq] at hit
    subst hit; simp
  | t + 1, 0, _, _, hle, _ => by omega
  | t + 1, f + 1, ps, ps', hle, hit => by
    simp only [iter] at hit
    cases h1 : packedDeoptStep ir sys ps with
    | none => rw [h1] at hit; cases hit
    | some ps1 =>
      rw [h1] at hit; dsimp only [Option.bind] at hit
      have hnotHalt : ∀ c vm, ps ≠ .halted c vm := fun c vm he => by
        subst he; cases h1
      have hstep : runDeoptPhase ir sys (f + 1) ps = runDeoptPhase ir sys f ps1 := by
        cases ps with
        | halted c vm => exact absurd rfl (hnotHalt c vm)
        | running _ | pendingCont _ _ _ _ | pendingHalt _ _ _ _ _ =>
          rw [runDeoptPhase]
          · simp only [h1]
          · exact hnotHalt
      rw [hstep, show f + 1 - (t + 1) = f - t by omega]
      exact runDeoptPhase_of_iter ir sys t f ps1 ps' (by omega) hit

/-- Executable stitched runner consuming exact guest step fuel across funded inline leaf calls
    and crossing seamlessly to `runDeoptPhase` on any cold/underfunded/trapping op. -/
def leafInlineRunPhase (ir : PackedIrProg) (sys : SyscallHandler) :
    Nat → LeafFastState → StepOutcome
  | 0, st => st.toStepOutcome
  | fuel + 1, st =>
    match st.halted with
    | some c => .halt c st.vm
    | none =>
      match h : leafInlineFastStep ir st with
      | none => runDeoptPhase ir sys (fuel + 1) st.toPhaseState
      | some st' =>
        let ticks := fastStepBaseTicks ir st
        if hle : 1 ≤ ticks ∧ ticks ≤ fuel + 1 then
          leafInlineRunPhase ir sys (fuel + 1 - ticks) st'
        else
          runDeoptPhase ir sys (fuel + 1) st.toPhaseState
termination_by fuel _ => fuel

/-- Whole-program stitched zero-call-overhead leaf-inlining runner (`leafInlineRunFuel`). -/
@[inline] def leafInlineRunFuel (ir : PackedIrProg) (sys : SyscallHandler)
    (fuel : Nat) (vm : VmState) : StepOutcome :=
  leafInlineRunPhase ir sys fuel (leafFastInit ir vm)

private theorem leafInlineRunPhase_eq_deopt (ir : PackedIrProg) (sys : SyscallHandler) :
    ∀ (fuel : Nat) (st : LeafFastState),
      LeafFastInv ir st →
      leafInlineRunPhase ir sys fuel st = runDeoptPhase ir sys fuel st.toPhaseState := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro st hinv
    cases fuel with
    | zero =>
      rw [leafInlineRunPhase]
      unfold LeafFastState.toStepOutcome LeafFastState.toPhaseState
        runDeoptPhase PackedPhaseState.toStepOutcome
      cases st.halted <;> rfl
    | succ f =>
      rw [leafInlineRunPhase]
      cases hh : st.halted with
      | some c =>
        simp [LeafFastState.toPhaseState, hh, runDeoptPhase]
      | none =>
        dsimp only
        cases hf : leafInlineFastStep ir st with
        | none => rfl
        | some st' =>
          dsimp only
          split
          · rename_i hle
            obtain ⟨_, hiter, hinv'⟩ := leafInlineFastStep_sim ir sys hinv hf
            rw [ih (f + 1 - fastStepBaseTicks ir st) (by omega) st' hinv',
                runDeoptPhase_of_iter ir sys (fastStepBaseTicks ir st) (f + 1)
                  st.toPhaseState st'.toPhaseState hle.2 hiter]
          · rfl

/-- **Exact Whole-Program Equivalence (`leafInlineRunFuel_eq_packedRunFuel`):** -/
theorem leafInlineRunFuel_eq_packedRunFuel (ir : PackedIrProg) (sys : SyscallHandler)
    (fuel : Nat) (vm : VmState) :
    leafInlineRunFuel ir sys fuel vm = packedSemantics.runFuel ir sys fuel vm := by
  unfold leafInlineRunFuel PackedSemantics.runFuel
  rw [leafInlineRunPhase_eq_deopt ir sys fuel (leafFastInit ir vm) (leafFastInit_inv ir vm)]
  exact runDeoptPhase_eq_runState ir sys fuel (PackedIrState.clearWins vm false)

/-- **Universal Observable Equivalence (`leafInline_runFuel_obsEq_sound`):**
    Holds for ALL `ir`, `sys`, `fuel`, `vm`, and ALL `cu` budgets `0..max`! -/
theorem leafInline_runFuel_obsEq_sound (ir : PackedIrProg) (sys : SyscallHandler)
    (fuel : Nat) (vm : VmState) :
    OutcomeObsEq (leafInlineRunFuel ir sys fuel vm)
                 (packedSemantics.runFuel ir sys fuel vm) :=
  OutcomeObsEq.of_eq (leafInlineRunFuel_eq_packedRunFuel ir sys fuel vm)

/-! ## 5. Vertical `Skew.compose` with `VerifiedTarget` (`X64Safe.target` & `Arm64Safe.target`) -/

/-- Upper `Skew` bridge `U : Skew (packedPhaseComp ir sys) (packedPhaseComp (leafInlinePass.run ir) sys)`
    coupling `ir` and `leafInlinePass.run ir` across `OutcomeObsEq` halt observations. -/
def leafInlinePassSkew (ir : PackedIrProg) (sys : SyscallHandler) :
    Skew (packedPhaseComp ir sys) (packedPhaseComp (leafInlinePass.run ir) sys) where
  B :=
    { State := PackedPhaseState × PackedPhaseState
      Run := fun x y =>
        (packedPhaseComp ir sys).Run x.1 y.1 ×
        (packedPhaseComp (leafInlinePass.run ir) sys).Run x.2 y.2
      stay := fun x =>
        ((packedPhaseComp ir sys).stay x.1, (packedPhaseComp (leafInlinePass.run ir) sys).stay x.2)
      seq := fun a b =>
        ((packedPhaseComp ir sys).seq a.1 b.1, (packedPhaseComp (leafInlinePass.run ir) sys).seq a.2 b.2)
      stay_seq := fun _ => Prod.ext ((packedPhaseComp ir sys).stay_seq _)
                             ((packedPhaseComp (leafInlinePass.run ir) sys).stay_seq _)
      seq_stay := fun _ => Prod.ext ((packedPhaseComp ir sys).seq_stay _)
                             ((packedPhaseComp (leafInlinePass.run ir) sys).seq_stay _)
      assoc := fun _ _ _ => Prod.ext ((packedPhaseComp ir sys).assoc _ _ _)
                              ((packedPhaseComp (leafInlinePass.run ir) sys).assoc _ _ _) }
  up := ⟨Prod.fst, Prod.fst, fun _ => rfl, fun _ _ => rfl⟩
  down := ⟨Prod.snd, Prod.snd, fun _ => rfl, fun _ _ => rfl⟩
  RealizePt := VmState
  ObservePt := { p : ExitCode × VmState × VmState //
                 OutcomeObsEq (.halt p.1 p.2.2) (.halt p.1 p.2.1) }
  realizeAt vm := (.running { vm := vm }, .running { vm := vm })
  observeAt o := (.halted o.1.1 o.1.2.1, .halted o.1.1 o.1.2.2)

/-- Vertical `Skew.compose` of `leafInlinePassSkew` with any `VerifiedTarget`. -/
def leafInlineTargetCompose {Arch MState : Type}
    (vt : VerifiedTarget Arch MState packedSemantics)
    (arch : Arch) (ir : PackedIrProg) (hir : TargetIrWf ir)
    (sys : SyscallHandler) (hsys : TargetSyscallWf sys)
    (host : vt.Host arch
      (vt.compile arch (leafInlinePass.run ir) (ExportsProved.planFor (leafInlinePass.run ir)))
      (leafInlinePass.run ir).version (leafInlinePass.run ir).cfg sys)
    (hfit : vt.codeFits arch
      (vt.compile arch (leafInlinePass.run ir) (ExportsProved.planFor (leafInlinePass.run ir)))) :
    Skew (packedPhaseComp ir sys) (hostComp (vt.hostMachine host)) :=
  Skew.compose
    (leafInlinePassSkew ir sys)
    (verifiedTargetSkew vt arch (leafInlinePass.run ir)
      (ExportsProved.planFor (leafInlinePass.run ir)) sys host
      (leafInlinePass_targetIrWf_any ir hir)
      (leafInlinePass_canonPlanWf ir hir) hsys hfit)
    (fun _ => True) (fun _ => True)

private theorem runState_halt_to_iter (p : PackedIrProg) (sys : SyscallHandler) :
    ∀ (fuel : Nat) (st : PackedIrState) {code : ExitCode} {vmF : VmState},
      PackedIrStateValid st →
      packedSemantics.runState p sys fuel st = .halt code vmF →
      (code ≠ .outOfCompute ∨ vmF.cu ≤ 0) →
      ∃ n, 1 ≤ n ∧ iter (packedDeoptStep p sys) n (.running st) = some (.halted code vmF) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro st code vmF hv hrun hnontrunc
    cases fuel with
    | zero =>
      simp only [PackedSemantics.runState] at hrun
      injection hrun with hc hvm; subst hc; subst hvm
      rcases hnontrunc with hne | hle
      · exact absurd rfl hne
      · exact ⟨1, Nat.le_refl 1, by simp [iter, packedDeoptStep, stepPackedIr_cu_le_zero p sys st hle]⟩
    | succ f =>
      rw [PackedSemantics.runState] at hrun
      dsimp only [packedSemantics] at hrun
      have hdrainC : ∀ (st' : PackedIrState) (sv : Nat → VmState) (rem el : Nat),
          iter (packedDeoptStep p sys) (rem + 1) (.pendingCont rem st' sv el) = some (.running st') := by
        intro st' sv rem
        induction rem with
        | zero => intro _; simp [iter, packedDeoptStep]
        | succ r ihr =>
          intro el
          rw [show r + 1 + 1 = 1 + (r + 1) by omega, iter_add]
          have h0 : iter (packedDeoptStep p sys) 1 (.pendingCont (r + 1) st' sv el) =
              some (.pendingCont r st' sv (el + 1)) := by simp [iter, packedDeoptStep]
          rw [h0]; exact ihr (el + 1)
      have hdrainH : ∀ (c : ExitCode) (vm' : VmState) (sv : Nat → VmState) (rem el : Nat),
          iter (packedDeoptStep p sys) (rem + 1) (.pendingHalt rem c vm' sv el) = some (.halted c vm') := by
        intro c vm' sv rem
        induction rem with
        | zero => intro _; simp [iter, packedDeoptStep]
        | succ r ihr =>
          intro el
          rw [show r + 1 + 1 = 1 + (r + 1) by omega, iter_add]
          have h0 : iter (packedDeoptStep p sys) 1 (.pendingHalt (r + 1) c vm' sv el) =
              some (.pendingHalt r c vm' sv (el + 1)) := by simp [iter, packedDeoptStep]
          rw [h0]; exact ihr (el + 1)
      cases hstep : stepPackedIr p sys st with
      | halt c vm' =>
        rw [hstep] at hrun
        injection hrun with hc hvm; subst hc; subst hvm
        exact ⟨1, Nat.le_refl 1, by simp [iter, packedDeoptStep, hstep]⟩
      | cont st' =>
        rw [hstep] at hrun
        have hv' := (stepPackedIr_preserves_valid p sys hv).1 hstep
        obtain ⟨n, _, hiter⟩ := ih f (Nat.lt_succ_self f) st' hv' hrun hnontrunc
        refine ⟨1 + n, by omega, ?_⟩
        rw [iter_add]
        have hi1 : iter (packedDeoptStep p sys) 1 (.running st) = some (.running st') := by
          simp [iter, packedDeoptStep, hstep]
        rw [hi1]; exact hiter
      | contSpan extra st' sv =>
        rw [hstep] at hrun
        have hvSpan := (stepPackedIr_preserves_valid p sys hv).2.1 extra sv hstep
        by_cases hd : extra ≤ f
        · simp only [hd, ↓reduceIte] at hrun
          obtain ⟨n, _, hiter⟩ := ih (f - extra) (by omega) st' hvSpan.1 hrun hnontrunc
          cases extra with
          | zero =>
            refine ⟨1 + n, by omega, ?_⟩
            rw [iter_add]
            have hi1 : iter (packedDeoptStep p sys) 1 (.running st) = some (.running st') := by
              simp [iter, packedDeoptStep, hstep]
            rw [hi1]; exact hiter
          | succ e =>
            refine ⟨1 + (e + 1) + n, by omega, ?_⟩
            rw [iter_add, iter_add]
            have hi1 : iter (packedDeoptStep p sys) 1 (.running st) =
                some (.pendingCont e st' sv 1) := by simp [iter, packedDeoptStep, hstep]
            rw [hi1]; dsimp only [Option.bind]
            rw [hdrainC st' sv e 1]; exact hiter
        · simp only [hd, ↓reduceIte] at hrun
          injection hrun with hc hvm; subst hc; subst hvm
          have hncu := hvSpan.2 (f + 1) (by omega) (by omega)
          rcases hnontrunc with hne | hle
          · exact absurd rfl hne
          · exact absurd hle hncu
      | haltSpan extra c vm' sv =>
        rw [hstep] at hrun
        have hvSpan := (stepPackedIr_preserves_valid p sys (st' := st) hv).2.2 extra c vm' sv hstep
        by_cases hd : extra ≤ f
        · simp only [hd, ↓reduceIte] at hrun
          injection hrun with hc hvm; subst hc; subst hvm
          cases extra with
          | zero =>
            exact ⟨1, Nat.le_refl 1, by simp [iter, packedDeoptStep, hstep]⟩
          | succ e =>
            refine ⟨1 + (e + 1), by omega, ?_⟩
            rw [iter_add]
            have hi1 : iter (packedDeoptStep p sys) 1 (.running st) =
                some (.pendingHalt e c vm' sv 1) := by simp [iter, packedDeoptStep, hstep]
            rw [hi1]; dsimp only [Option.bind]
            exact hdrainH c vm' sv e 1
        · simp only [hd, ↓reduceIte] at hrun
          injection hrun with hc hvm; subst hc; subst hvm
          have hncu := hvSpan (f + 1) (by omega) (by omega)
          rcases hnontrunc with hne | hle
          · exact absurd rfl hne
          · exact absurd hle hncu

/-- **End-to-End `Skew.compose` Soundness on Any `VerifiedTarget` (`leafInline_target_sound`):** -/
theorem leafInline_target_sound {Arch MState : Type}
    [vt : VerifiedTarget Arch MState packedSemantics]
    (arch : Arch) (ir : PackedIrProg) (hir : TargetIrWf ir)
    (sys : SyscallHandler) (hsys : TargetSyscallWf sys)
    (host : vt.Host arch
      (vt.compile arch (leafInlinePass.run ir) (ExportsProved.planFor (leafInlinePass.run ir)))
      (leafInlinePass.run ir).version (leafInlinePass.run ir).cfg sys)
    (hfit : vt.codeFits arch
      (vt.compile arch (leafInlinePass.run ir) (ExportsProved.planFor (leafInlinePass.run ir))))
    {fuel : Nat} {vm vmFinal : VmState} {code : ExitCode} {ms : MState}
    (he : EntryState ir vm)
    (habi : vt.adequacy.abiEntryRel host vm ms)
    (hrun : leafInlineRunFuel ir sys fuel vm = .halt code vmFinal) :
    let CS := leafInlineTargetCompose vt arch ir hir sys hsys host hfit
    let he' : EntryState (leafInlinePass.run ir) vm := he.transport (leafInlinePass.entryPc_eq ir)
    let r : CS.RealizePt := ⟨⟨(vm, ms), he', habi⟩, vm, ⟨(packedPhaseComp _ sys).stay _, trivial⟩⟩
    (∃ (o : CS.ObservePt) (g : CS.B.Run (CS.realizeAt r) (CS.observeAt o)) (ms' : MState),
      1 ≤ (CS.down.run g).1 ∧
      CS.down.at_ (CS.observeAt o) = ms' ∧
      CS.up.at_ (CS.observeAt o) = .halted code vmFinal ∧
      StepN (vt.hostMachine host) (CS.down.run g).1 ms ms' ∧
      vt.adequacy.atCleanReturn arch ms' ∧
      ExportsProved.Reads
        (vt.adequacy.readExitCode arch ms')
        (vt.adequacy.readRemCu arch ms')
        (vt.adequacy.readHaltPc arch ms')
        (vt.adequacy.readRetR0 arch ms') code vmFinal) ∨
    (code = .outOfCompute ∧ ¬ vmFinal.cu ≤ 0) := by
  intro CS he' r
  have hir' := leafInlinePass_targetIrWf_any ir hir
  have hplan := leafInlinePass_canonPlanWf ir hir
  have hrun0 : packedSemantics.runFuel ir sys fuel vm = .halt code vmFinal := by
    rw [← leafInlineRunFuel_eq_packedRunFuel ir sys fuel vm]; exact hrun
  have hpassObs := leafInlinePass.sound ir sys hsys.pcWf fuel vm he
  rw [hrun0] at hpassObs
  cases hrun' : packedSemantics.runFuel (leafInlinePass.run ir) sys fuel vm with
  | cont _ => rw [hrun'] at hpassObs; exact False.elim hpassObs
  | halt c' vmFinal' =>
    rw [hrun'] at hpassObs
    have hcEq : c' = code := hpassObs.1
    subst c'
    have hsimEntry := vt.adequacy.sim_accepts_abi_entry arch (leafInlinePass.run ir)
      (ExportsProved.planFor (leafInlinePass.run ir)) sys host hir' hplan hsys hfit vm ms he' habi
    rcases verifiedTarget_whole_run arch (leafInlinePass.run ir)
        (ExportsProved.planFor (leafInlinePass.run ir)) sys host hir' hplan hsys hfit
        fuel vm ms hsimEntry hrun' with ⟨k, ms', hk, hsteps, hhalt⟩ | ⟨rfl, hncu'⟩
    · by_cases hnontrunc : code ≠ .outOfCompute ∨ vmFinal.cu ≤ 0
      · have hnontrunc' : code ≠ .outOfCompute ∨ vmFinal'.cu ≤ 0 := by
          rcases hnontrunc with hne | hle
          · exact .inl hne
          · exact .inr (hpassObs.2.2.1.symm ▸ hle)
        obtain ⟨n0, _, hiter0⟩ :=
          runState_halt_to_iter ir sys fuel { vm := vm } (packedIrStateValid_init vm) hrun0 hnontrunc
        obtain ⟨n', _, hiter'⟩ :=
          runState_halt_to_iter (leafInlinePass.run ir) sys fuel { vm := vm }
            (packedIrStateValid_init vm) hrun' hnontrunc'
        obtain ⟨r1, r2, r3, r4, r5, r6⟩ :=
          vt.adequacy.sim_observes_halt arch (leafInlinePass.run ir)
            (ExportsProved.planFor (leafInlinePass.run ir)) sys host hir' hplan hsys hfit
            code vmFinal' ms' hhalt
        let U := leafInlinePassSkew ir sys
        let L := verifiedTargetSkew vt arch (leafInlinePass.run ir)
            (ExportsProved.planFor (leafInlinePass.run ir)) sys host hir' hplan hsys hfit
        let ol : L.ObservePt := ⟨(code, vmFinal', ms'), hhalt⟩
        let ou : U.ObservePt := ⟨(code, vmFinal, vmFinal'), hpassObs⟩
        let o : CS.ObservePt := ⟨ol, ou, ⟨(packedPhaseComp _ sys).stay _, trivial⟩⟩
        let run0 : (packedPhaseComp ir sys).Run (.running { vm := vm }) (.halted code vmFinal) :=
          ⟨n0, hiter0⟩
        let run' : (packedPhaseComp (leafInlinePass.run ir) sys).Run
            (.running { vm := vm }) (.halted code vmFinal') := ⟨n', hiter'⟩
        let gu : U.B.Run (U.realizeAt vm) (U.observeAt ou) := (run0, run')
        let gl : L.B.Run (L.realizeAt ⟨(vm, ms), he', habi⟩) (L.observeAt ol) := (run', ⟨k, hsteps⟩)
        obtain ⟨cell⟩ :=
          (Skew.cell_out ((packedPhaseComp (leafInlinePass.run ir) sys).stay _)
            ((packedPhaseComp (leafInlinePass.run ir) sys).stay _) run' run').mpr
            (((packedPhaseComp (leafInlinePass.run ir) sys).stay_seq run').trans
              ((packedPhaseComp (leafInlinePass.run ir) sys).seq_stay run').symm)
        let g : CS.B.Run (CS.realizeAt r) (CS.observeAt o) := ⟨gu, gl, cell⟩
        have hreads : ExportsProved.Reads
            (vt.adequacy.readExitCode arch ms')
            (vt.adequacy.readRemCu arch ms')
            (vt.adequacy.readHaltPc arch ms')
            (vt.adequacy.readRetR0 arch ms') code vmFinal :=
          ⟨r2, r3, r4.trans hpassObs.2.2.1,
           fun hc => by rw [r5 hc, hpassObs.2.1],
           fun hok => (r6 hok).trans (hpassObs.2.2.2.2.2 hok)⟩
        exact .inl ⟨o, g, ms', hk, rfl, rfl, hsteps, r1, hreads⟩
      · have hc : code = .outOfCompute := Classical.byContradiction fun hne => hnontrunc (.inl hne)
        have hcu : ¬ vmFinal.cu ≤ 0 := fun hle => hnontrunc (.inr hle)
        exact .inr ⟨hc, hcu⟩
    · exact .inr ⟨rfl, fun hle => hncu' (hpassObs.2.2.1.symm ▸ hle)⟩

/-- **Explicit x86-64 (`X64Safe.target`) Instantiation over `ExportsProved.Text` (`leafInline_x64_sound`).** -/
theorem leafInline_x64_sound
    (s : X64AdequacyBundle.Site) (T : ExportsProved.Text) (o : OptPreset)
    (sys : SyscallHandler) (hsys : TargetSyscallWf sys)
    (host : X64AdequacyBundle.Host s
      (X64Safe.target.compile s (leafInlinePass.run (T.ir o))
        (ExportsProved.planFor (leafInlinePass.run (T.ir o))))
      (leafInlinePass.run (T.ir o)).version (leafInlinePass.run (T.ir o)).cfg sys)
    (hfit : X64Safe.target.codeFits s
      (X64Safe.target.compile s (leafInlinePass.run (T.ir o))
        (ExportsProved.planFor (leafInlinePass.run (T.ir o)))))
    {fuel : Nat} {vm vmFinal : VmState} {code : ExitCode} {ms : X64AdequacyBundle.HostedState}
    (hstarts : T.Starts vm)
    (habi : X64AdequacyBundle.Entered host vm ms)
    (hrun : leafInlineRunFuel (T.ir o) sys fuel vm = .halt code vmFinal) :
    let ir := T.ir o
    let hir := T.wf o
    let CS := leafInlineTargetCompose X64Safe.target s ir hir sys hsys host hfit
    let he' : EntryState (leafInlinePass.run ir) vm :=
      (T.entry_state o hstarts).transport (leafInlinePass.entryPc_eq ir)
    let r : CS.RealizePt := ⟨⟨(vm, ms), he', habi⟩, vm, ⟨(packedPhaseComp _ sys).stay _, trivial⟩⟩
    (∃ (oPt : CS.ObservePt) (g : CS.B.Run (CS.realizeAt r) (CS.observeAt oPt))
       (ms' : X64AdequacyBundle.HostedState),
      1 ≤ (CS.down.run g).1 ∧
      CS.down.at_ (CS.observeAt oPt) = ms' ∧
      CS.up.at_ (CS.observeAt oPt) = .halted code vmFinal ∧
      StepN host.machine (CS.down.run g).1 ms ms' ∧
      X64Adequacy.atCleanReturn s.abi ms'.1.1 ∧
      ExportsProved.Reads
        (X64Adequacy.readExitCode s.abi ms'.1.1)
        (X64Adequacy.readRemCu s.abi ms'.1.1)
        (X64Adequacy.readHaltPc s.abi ms'.1.1)
        (X64Adequacy.readRetR0 s.abi ms'.1.1) code vmFinal) ∨
    (code = .outOfCompute ∧ ¬ vmFinal.cu ≤ 0) :=
  leafInline_target_sound (vt := X64Safe.target) s (T.ir o) (T.wf o) sys hsys host hfit
    (T.entry_state o hstarts) habi hrun

/-- **Explicit ARM64 (`Arm64Safe.target`) Instantiation over `ExportsProved.Text` (`leafInline_arm64_sound`).** -/
theorem leafInline_arm64_sound
    (s : Arm64AdequacyBundle.Arm64Site) (T : ExportsProved.Text) (o : OptPreset)
    (sys : SyscallHandler) (hsys : TargetSyscallWf sys)
    (host : Arm64AdequacyBundle.Arm64Host s
      (Arm64Safe.target.compile s (leafInlinePass.run (T.ir o))
        (ExportsProved.planFor (leafInlinePass.run (T.ir o))))
      (leafInlinePass.run (T.ir o)).version (leafInlinePass.run (T.ir o)).cfg sys)
    (hfit : Arm64Safe.target.codeFits s
      (Arm64Safe.target.compile s (leafInlinePass.run (T.ir o))
        (ExportsProved.planFor (leafInlinePass.run (T.ir o)))))
    {fuel : Nat} {vm vmFinal : VmState} {code : ExitCode} {ms : Arm64AdequacyBundle.ArmHostedState}
    (hstarts : T.Starts vm)
    (habi : Arm64AdequacyBundle.Entered host vm ms)
    (hrun : leafInlineRunFuel (T.ir o) sys fuel vm = .halt code vmFinal) :
    let ir := T.ir o
    let hir := T.wf o
    let CS := leafInlineTargetCompose Arm64Safe.target s ir hir sys hsys host hfit
    let he' : EntryState (leafInlinePass.run ir) vm :=
      (T.entry_state o hstarts).transport (leafInlinePass.entryPc_eq ir)
    let r : CS.RealizePt := ⟨⟨(vm, ms), he', habi⟩, vm, ⟨(packedPhaseComp _ sys).stay _, trivial⟩⟩
    (∃ (oPt : CS.ObservePt) (g : CS.B.Run (CS.realizeAt r) (CS.observeAt oPt))
       (ms' : Arm64AdequacyBundle.ArmHostedState),
      1 ≤ (CS.down.run g).1 ∧
      CS.down.at_ (CS.observeAt oPt) = ms' ∧
      CS.up.at_ (CS.observeAt oPt) = .halted code vmFinal ∧
      StepN host.machine (CS.down.run g).1 ms ms' ∧
      Arm64AdequacyBundle.atCleanReturn s ms' ∧
      ExportsProved.Reads
        (Arm64AdequacyBundle.readExitCode s ms')
        (Arm64AdequacyBundle.readRemCu s ms')
        (Arm64AdequacyBundle.readHaltPc s ms')
        (Arm64AdequacyBundle.readRetR0 s ms') code vmFinal) ∨
    (code = .outOfCompute ∧ ¬ vmFinal.cu ≤ 0) :=
  leafInline_target_sound (vt := Arm64Safe.target) s (T.ir o) (T.wf o) sys hsys host hfit
    (T.entry_state o hstarts) habi hrun

/-! ## 6. Concrete Non-Vacuity Witness (`witness_leafInline_stitch_sound`) -/

/-- 6-slot stitched leaf-inlining witness (`f = 3`, `leafBound = 2`, funded threshold `= 4` CUs):
    - `pc 0`: `callImm 3` (calls acyclic leaf `f = 3`),
    - `pc 1`: `add64 r0, 1`,
    - `pc 2`: `exit`,
    - `pc 3` (`f`): `mov64 r0, r1`,
    - `pc 4` (`f + 1`): `add64 r0, 10`,
    - `pc 5` (`f + 2`): `exit`. -/
def witnessStitchProg : PackedIrProg where
  version  := .v3
  cfg      := .forVersion .v3
  entryPc  := 0
  numSlots := 6
  slots    := packProgSlots [
    .callImm 3,
    .alu64Imm .add 0 1,
    .exit,
    .alu64Reg .mov 0 1,
    .alu64Imm .add 0 10,
    .exit
  ]
  leaders  := (((BitSet.empty 6).set 0).set 1).set 3
  rawText  := ⟨Array.replicate 48 0⟩

/-- Funded witness `VmState` (`cu = 100`, `r1 = 32`, `frames = #[]`). -/
def witnessStitchVmHot : VmState where
  regs   := #[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0x200001000]
  pc     := 0
  cu     := 100
  frames := #[]
  mem    := canonicalEmptyGuestMem .v3

/-- Mid-leaf out-of-compute witness `VmState` (`cu = 2 < 1 + 2 + 1 = 4`, `r1 = 32`, `frames = #[]`). -/
def witnessStitchVmOoc : VmState where
  regs   := #[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0x200001000]
  pc     := 0
  cu     := 2
  frames := #[]
  mem    := canonicalEmptyGuestMem .v3

private def witnessStitchHotOk : Bool :=
  match leafInlineFastStepWithTicks witnessStitchProg (leafFastInit witnessStitchProg witnessStitchVmHot) with
  | some (t1, s1) =>
    t1 == 4 && s1.halted.isNone && s1.vm.pc == 1 && s1.vm.frames.isEmpty && s1.vm.getReg 0 == 42 &&
    match leafInlineFastStepWithTicks witnessStitchProg s1 with
    | some (t2, s2) =>
      t2 == 1 && s2.halted.isNone && s2.vm.frames.isEmpty &&
      match leafInlineFastStepWithTicks witnessStitchProg s2 with
      | some (t3, s3) =>
        t3 == 1 && s3.halted == some .ok && s3.vm.frames.isEmpty && s3.vm.getReg 0 == 43 && s3.vm.cu == 94
      | none => false
    | none => false
  | none => false

private def witnessStitchOocOk : Bool :=
  match packedSemantics.runFuel witnessStitchProg defaultSyscallHandler 20 witnessStitchVmOoc with
  | .halt .outOfCompute vmFault =>
    vmFault.pc == 4 && vmFault.frames.size == 1 && vmFault.getReg 0 == 32
  | _ => false

set_option maxRecDepth 16384 in
/-- **Concrete Non-Vacuous Stitched Leaf-Inliner Witness (`witness_leafInline_stitch_sound`):**
    (a) At `cu = 100`, `leafInlineFastStep` executes `callImm 3` inline in **1 fast step**
        (`s1.vm.pc = 1`, `s1.vm.frames = #[]` — zero `CallFrame` allocation!) and completes the
        entire program in **3 fast steps** (`frames = #[]` at every intermediate and final state)
        with `r0 = 43` and `cu = 94`, matching `packedSemantics.runFuel`.
    (b) At `cu = 2` (mid-leaf OOC!), `leafInlineFastStep` returns `none` at `pc = 0` (`ObservePt`,
        `0` state mutation), hands over via `leafInlineHandover` / `stitchSkew` into
        `packedDeoptStep`, and halts with `.outOfCompute` at the **exact** callee PC `f + 1 = 4`
        with `frames.size = 1`! -/
theorem witness_leafInline_stitch_sound :
    acyclicLeafBound witnessStitchProg 3 = some 2 ∧
    (∃ s1 s2 s3,
      leafInlineFastStep witnessStitchProg (leafFastInit witnessStitchProg witnessStitchVmHot) = some s1 ∧
      s1.vm.pc = 1 ∧
      s1.vm.frames = #[] ∧
      s1.vm.getReg 0 = 42 ∧
      leafInlineFastStep witnessStitchProg s1 = some s2 ∧
      s2.vm.frames = #[] ∧
      leafInlineFastStep witnessStitchProg s2 = some s3 ∧
      s3.halted = some .ok ∧
      s3.vm.frames = #[] ∧
      s3.vm.getReg 0 = 43 ∧
      s3.vm.cu = 94 ∧
      leafInlineRunFuel witnessStitchProg defaultSyscallHandler 20 witnessStitchVmHot =
        .halt .ok s3.vm ∧
      packedSemantics.runFuel witnessStitchProg defaultSyscallHandler 20 witnessStitchVmHot =
        .halt .ok s3.vm) ∧
    leafInlineFastStep witnessStitchProg (leafFastInit witnessStitchProg witnessStitchVmOoc) = none ∧
    (∃ vmFault,
      leafInlineRunFuel witnessStitchProg defaultSyscallHandler 20 witnessStitchVmOoc =
        .halt .outOfCompute vmFault ∧
      packedSemantics.runFuel witnessStitchProg defaultSyscallHandler 20 witnessStitchVmOoc =
        .halt .outOfCompute vmFault ∧
      vmFault.pc = 3 + 1 ∧
      vmFault.frames.size = 1 ∧
      vmFault.getReg 0 = 32) := by
  have hb : acyclicLeafBound witnessStitchProg 3 = some 2 := by decide +kernel
  have hhot : witnessStitchHotOk = true := by decide +kernel
  have hnoneB : (leafInlineFastStep witnessStitchProg (leafFastInit witnessStitchProg witnessStitchVmOoc)).isNone = true := by
    decide +kernel
  have hnone : leafInlineFastStep witnessStitchProg (leafFastInit witnessStitchProg witnessStitchVmOoc) = none := by
    cases h : leafInlineFastStep witnessStitchProg (leafFastInit witnessStitchProg witnessStitchVmOoc) with
    | none => rfl
    | some _ => rw [h] at hnoneB; cases hnoneB
  have hooc : witnessStitchOocOk = true := by decide +kernel
  have hrunHot : leafInlineRunFuel witnessStitchProg defaultSyscallHandler 20 witnessStitchVmHot =
      packedSemantics.runFuel witnessStitchProg defaultSyscallHandler 20 witnessStitchVmHot :=
    leafInlineRunFuel_eq_packedRunFuel witnessStitchProg defaultSyscallHandler 20 witnessStitchVmHot
  have hrunOoc : leafInlineRunFuel witnessStitchProg defaultSyscallHandler 20 witnessStitchVmOoc =
      packedSemantics.runFuel witnessStitchProg defaultSyscallHandler 20 witnessStitchVmOoc :=
    leafInlineRunFuel_eq_packedRunFuel witnessStitchProg defaultSyscallHandler 20 witnessStitchVmOoc
  refine ⟨hb, ?_, hnone, ?_⟩
  · unfold witnessStitchHotOk at hhot
    cases hwt1 : leafInlineFastStepWithTicks witnessStitchProg (leafFastInit witnessStitchProg witnessStitchVmHot) with
    | none => rw [hwt1] at hhot; cases hhot
    | some p1 =>
      rcases p1 with ⟨t1, s1⟩
      rw [hwt1] at hhot; dsimp only at hhot
      simp only [Bool.and_eq_true, beq_iff_eq] at hhot
      obtain ⟨⟨⟨⟨⟨ht1, hn1⟩, hpc1⟩, hfr1⟩, hr01⟩, hrest1⟩ := hhot
      cases hwt2 : leafInlineFastStepWithTicks witnessStitchProg s1 with
      | none => rw [hwt2] at hrest1; cases hrest1
      | some p2 =>
        rcases p2 with ⟨t2, s2⟩
        rw [hwt2] at hrest1; dsimp only at hrest1
        simp only [Bool.and_eq_true, beq_iff_eq] at hrest1
        obtain ⟨⟨⟨ht2, hn2⟩, hfr2⟩, hrest2⟩ := hrest1
        cases hwt3 : leafInlineFastStepWithTicks witnessStitchProg s2 with
        | none => rw [hwt3] at hrest2; cases hrest2
        | some p3 =>
          rcases p3 with ⟨t3, s3⟩
          rw [hwt3] at hrest2; dsimp only at hrest2
          simp only [Bool.and_eq_true, beq_iff_eq] at hrest2
          obtain ⟨⟨⟨⟨ht3, hhalt3⟩, hfr3⟩, hr03⟩, hcu3⟩ := hrest2
          have hempty : ∀ {a : Array CallFrame}, a.isEmpty = true → a = #[] := fun {a} h => by
            cases a with | mk l => cases l <;> first | rfl | cases h
          have hnoneOpt : ∀ {o : Option ExitCode}, o.isNone = true → o = none := fun {o} h => by
            cases o <;> first | rfl | cases h
          have hs1 : leafInlineFastStep witnessStitchProg (leafFastInit witnessStitchProg witnessStitchVmHot) = some s1 := by
            simp [leafInlineFastStep, hwt1]
          have hs2 : leafInlineFastStep witnessStitchProg s1 = some s2 := by
            simp [leafInlineFastStep, hwt2]
          have hs3 : leafInlineFastStep witnessStitchProg s2 = some s3 := by
            simp [leafInlineFastStep, hwt3]
          have htk1 : fastStepBaseTicks witnessStitchProg (leafFastInit witnessStitchProg witnessStitchVmHot) = 4 := by
            simp [fastStepBaseTicks, hwt1, ht1]
          have htk2 : fastStepBaseTicks witnessStitchProg s1 = 1 := by
            simp [fastStepBaseTicks, hwt2, ht2]
          have htk3 : fastStepBaseTicks witnessStitchProg s2 = 1 := by
            simp [fastStepBaseTicks, hwt3, ht3]
          have hhalted0 : (leafFastInit witnessStitchProg witnessStitchVmHot).halted = none := rfl
          have hhalted1 : s1.halted = none := hnoneOpt hn1
          have hhalted2 : s2.halted = none := hnoneOpt hn2
          have hhalt3' : s3.halted = some .ok := by
            cases h : s3.halted with
            | none => rw [h] at hhalt3; cases hhalt3
            | some c => rw [h] at hhalt3; cases c <;> first | rfl | cases hhalt3
          have hstepRun : ∀ (f : Nat) (s s' : LeafFastState) (t : Nat),
              s.halted = none → leafInlineFastStep witnessStitchProg s = some s' →
              fastStepBaseTicks witnessStitchProg s = t → 1 ≤ t → t ≤ f + 1 →
              leafInlineRunPhase witnessStitchProg defaultSyscallHandler (f + 1) s =
                leafInlineRunPhase witnessStitchProg defaultSyscallHandler (f + 1 - t) s' := by
            intro f s s' t hh hs ht h1 h2
            rw [leafInlineRunPhase]; simp only [hh]
            split
            · rename_i hnone; rw [hs] at hnone; cases hnone
            · rename_i s2 hs2
              rw [hs] at hs2; injection hs2 with hs2; subst hs2
              rw [ht, dite_eq_left ⟨h1, h2⟩]
          have hlrun : leafInlineRunFuel witnessStitchProg defaultSyscallHandler 20 witnessStitchVmHot =
              .halt .ok s3.vm := by
            unfold leafInlineRunFuel
            rw [hstepRun 19 _ s1 4 hhalted0 hs1 htk1 (by decide) (by decide)]
            rw [hstepRun 15 s1 s2 1 hhalted1 hs2 htk2 (by decide) (by decide)]
            rw [hstepRun 14 s2 s3 1 hhalted2 hs3 htk3 (by decide) (by decide)]
            rw [leafInlineRunPhase]; simp only [hhalt3']
          exact ⟨s1, s2, s3, hs1, hpc1, hempty hfr1, hr01, hs2, hempty hfr2, hs3,
                 hhalt3', hempty hfr3, hr03, hcu3, hlrun, hrunHot.symm.trans hlrun⟩
  · unfold witnessStitchOocOk at hooc
    cases hr : packedSemantics.runFuel witnessStitchProg defaultSyscallHandler 20 witnessStitchVmOoc with
    | cont _ => rw [hr] at hooc; cases hooc
    | halt code vmFault =>
      rw [hr] at hooc
      cases code with
      | outOfCompute =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hooc
        exact ⟨vmFault, hrunOoc.trans hr, rfl, hooc.1.1, hooc.1.2, hooc.2⟩
      | _ => cases hooc

/-! ## 7. Axiom-Purity Gates (`[propext, Classical.choice, Quot.sound]` Only) -/

#trjitt_verify_axioms leafInlinePass_flow
#trjitt_verify_axioms leafInlinePass_calls
#trjitt_verify_axioms leafInlinePass_heads
#trjitt_verify_axioms leafInlinePass_targetIrWf_any
#trjitt_verify_axioms leafInlinePass_targetIrWf
#trjitt_verify_axioms leafInlinePass_canonPlanWf
#trjitt_verify_axioms no_unguarded_inline_obsEq
#trjitt_verify_axioms leafInlineFastStep_sim
#trjitt_verify_axioms iter_leafInlineFastStep_sim
#trjitt_verify_axioms leafInline_stitch_splitInterprets
#trjitt_verify_axioms leafInline_stitch_observesWithin
#trjitt_verify_axioms leafInline_stitch_boundedLive
#trjitt_verify_axioms leafInlineRunFuel_eq_packedRunFuel
#trjitt_verify_axioms leafInline_runFuel_obsEq_sound
#trjitt_verify_axioms leafInline_target_sound
#trjitt_verify_axioms leafInline_x64_sound
#trjitt_verify_axioms leafInline_arm64_sound
#trjitt_verify_axioms witness_leafInline_stitch_sound

end Trjitt.Ir.LeafInline
