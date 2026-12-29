-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatLiveSettle
import Trjitt.Tactics.OpenPrivate

/-!
# Dead definitions go, whatever finds them

`dead_sound`: `p2` is `p` with a `nop` for some pure definitions that a table calls dead; where nothing was rewritten the table holds what the slot needs. Then both run alike. This is what
`deadDefElimPass.sound` does for its own table.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Live

open Trjitt.Sbpf
open Trjitt.Ir.IrOpView (regBit)
open Trjitt.Ir.DeadStoreAndCopyDce (deadAt pureDefDst isPureAlu64Op isPureAlu32Op)

open_private Trjitt.Ir.DeadStoreAndCopyDce.stepPackedIr_normal_dce Trjitt.Ir.DeadStoreAndCopyDce.evalAlu64_pure_isSome Trjitt.Ir.DeadStoreAndCopyDce.liveRel_nop_vs_deadDef Trjitt.Ir.DeadStoreAndCopyDce.evalAlu32_pure_isSome from Trjitt.Ir.DeadStoreAndCopyDce

theorem dead_sound {p2 p : PackedIrProg} (hh : ProgHeaderEq p2 p) (hmacF : (scanProgFlags p).hasMacroOp = false) {live : ByteArray} (hemp : ∀ q, (p2.getSlot q == .empty) = (p.getSlot q == .empty))
    (hs : ∀ q < p.numSlots, (p2.getSlot q = p.getSlot q ∧ maskSub (slotLiveReq p (exitMask p) live q) (getSlotLive live p.numSlots q)) ∨
      (deadAt p live q = true ∧ p2.getSlot q = .nop 1 ∧ maskSub (getSlotLive live p.numSlots (q + 1)) (getSlotLive live p.numSlots q)))
    (sys : SyscallHandler) (hsys : SyscallPcWf sys) (fuel : Nat) (vm : VmState) (hentry : EntryState p vm) :
    OutcomeObsEq (packedSemantics.runFuel p2 sys fuel vm) (packedSemantics.runFuel p sys fuel vm) := by
  let fl := scanProgFlags p
  have hhdrM : MacroHeaderEq p2 p fl.hasCallReg :=
    { versionEq := hh.version_eq, cfgEq := hh.cfg_eq, numSlotsEq := hh.numSlots_eq, entryPcEq := hh.entryPc_eq, rawTextEq := hh.rawText_eq, leadersEq := fun _ => hh.leaders_eq }
  have hexit : (fl.hasIntCalls = false → exitMask p = exitUseMask) ∧ (fl.hasIntCalls = true → exitMask p = 0x003F) :=
    ⟨fun h => ite_eq_right (by show ¬ fl.hasIntCalls = true; rw [h]; decide), fun h => ite_eq_left h⟩
  let wsSpec : WinSpecFn := fun _ => (.any, .any)
  have hwinOk : ∀ pc op, WinStepOk wsSpec pc op := fun pc op => by cases op <;> simp [WinStepOk, wsSpec, WinExpect.le]
  apply packedStepSim_runState (LiveRel p fl live wsSpec) (fun _ _ h => liveRel_vmObsEq h) _ fuel { vm := vm } { vm := vm } (liveRel_init p fl live wsSpec vm hentry)
  intro s2 s1 hR0
  by_cases hcase : s1.vm.cu ≤ 0 ∨ s1.vm.pc ≥ p.numSlots ∨ (s1.coldMidBlock && !p.isLeader s1.vm.pc) = true
  · exact liveStep_boundary_or_cold hhdrM hemp hsys hR0 hcase
  · have hcu : ¬ s1.vm.cu ≤ 0 := fun h => hcase (Or.inl h)
    have hpc : s1.vm.pc < p.numSlots := Nat.lt_of_not_ge fun h => hcase (Or.inr (Or.inl h))
    have hcold : ¬ (s1.coldMidBlock && !p.isLeader s1.vm.pc) = true := fun h => hcase (Or.inr (Or.inr h))
    have hlivePc := hs s1.vm.pc hpc
    rcases hlivePc with ⟨hsame, hreq⟩ | ⟨hrew, hnop, hsub⟩
    · exact liveStep_untouched_op hhdrM hemp hsys rfl hmacF hexit hcu hpc hcold hreq hR0 hsame (hwinOk s1.vm.pc (p.getSlot s1.vm.pc))
    · -- `p2` steps the `nop`, `p` the definition
      apply packedStepSim_of_lockstep
      have hcu2 : ¬ s2.vm.cu ≤ 0 := fun h => hcu (hR0.cuEq ▸ h)
      have hpc2 : s2.vm.pc < p2.numSlots := by rw [hR0.pcEq, hhdrM.numSlotsEq]; exact hpc
      have hcold2 : ¬ (s2.coldMidBlock && !p2.isLeader s2.vm.pc) = true := by
        cases hcr : fl.hasCallReg with
        | false => rw [hR0.coldEq, hR0.noCold hcr]; simp
        | true => rw [hR0.coldEq, hR0.pcEq, hhdrM.isLeader_eq hcr]; exact hcold
      rw [stepPackedIr_normal_dce p2 sys s2 hcu2 hpc2 hcold2,
          stepPackedIr_normal_dce p sys s1 hcu hpc hcold]
      have hslot2 : p2.getSlot s2.vm.pc = .nop 1 := by rw [hR0.pcEq]; exact hnop
      rw [hslot2]
      have hR := liveRel_clearCold hR0
      have hnotLt2 : ¬ (s2.vm.cu.toInt < ((1 : Nat) : Int)) := by
        have hgt : ¬ s2.vm.cu.toInt ≤ 0 := fun h => hcu2 (Int64.le_iff_toInt_le.mpr h)
        omega
      have hnop2 : stepOpView p2 sys (.nop 1) { s2 with coldMidBlock := false } false =
          .cont { s2 with vm := { s2.vm with cu := s2.vm.cu - 1, pc := s2.vm.pc + 1 }, coldMidBlock := false } := by
        have h1 : Int64.ofInt (1 : Nat) = (1 : Int64) := rfl
        have hmax1 : Nat.max 1 (1 : UInt8).toNat = 1 := rfl
        have hmax11 : Nat.max 1 1 = 1 := rfl
        unfold stepOpView stepMacroFixed stepMacroCond
        simp only [IrOpView.slotSpan, Bool.false_and, hmax1, hmax11, hnotLt2, ↓reduceIte, Nat.le_refl, h1]
      rw [hnop2]
      unfold deadAt at hrew
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrew
      obtain ⟨hdLt, hdead⟩ := hrew
      cases hop : p.getSlot s1.vm.pc with
      | alu64Imm aop dst imm =>
        rw [hop] at hdLt hdead
        dsimp only [pureDefDst] at hdLt hdead
        by_cases hc : (isPureAlu64Op aop && dst.toNat < 10) = true
        · simp only [hc, ↓reduceIte] at hdLt hdead
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨v, hv⟩ := evalAlu64_pure_isSome p.version aop true
            ({ s1.vm with cu := s1.vm.cu - 1 }.getReg dst) (sext32To64 imm) hc.1
          simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hv]
          exact liveRel_nop_vs_deadDef dst v hR hc.2 hdead hsub
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdLt; exact absurd hdLt (by decide)
      | alu64Reg aop dst src =>
        rw [hop] at hdLt hdead
        dsimp only [pureDefDst] at hdLt hdead
        by_cases hc : (isPureAlu64Op aop && dst.toNat < 10) = true
        · simp only [hc, ↓reduceIte] at hdLt hdead
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨v, hv⟩ := evalAlu64_pure_isSome p.version aop false
            ({ s1.vm with cu := s1.vm.cu - 1 }.getReg dst) ({ s1.vm with cu := s1.vm.cu - 1 }.getReg src) hc.1
          simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hv]
          exact liveRel_nop_vs_deadDef dst v hR hc.2 hdead hsub
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdLt; exact absurd hdLt (by decide)
      | alu32Imm aop dst imm =>
        rw [hop] at hdLt hdead
        dsimp only [pureDefDst] at hdLt hdead
        by_cases hc : (isPureAlu32Op aop && dst.toNat < 10) = true
        · simp only [hc, ↓reduceIte] at hdLt hdead
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨v, hv⟩ := evalAlu32_pure_isSome p.version aop true
            ({ s1.vm with cu := s1.vm.cu - 1 }.getReg dst) (sext32To64 imm) hc.1
          simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hv]
          exact liveRel_nop_vs_deadDef dst v hR hc.2 hdead hsub
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdLt; exact absurd hdLt (by decide)
      | alu32Reg aop dst src =>
        rw [hop] at hdLt hdead
        dsimp only [pureDefDst] at hdLt hdead
        by_cases hc : (isPureAlu32Op aop && dst.toNat < 10) = true
        · simp only [hc, ↓reduceIte] at hdLt hdead
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨v, hv⟩ := evalAlu32_pure_isSome p.version aop false
            ({ s1.vm with cu := s1.vm.cu - 1 }.getReg dst) ({ s1.vm with cu := s1.vm.cu - 1 }.getReg src) hc.1
          simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hv]
          exact liveRel_nop_vs_deadDef dst v hR hc.2 hdead hsub
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdLt; exact absurd hdLt (by decide)
      | endian k dst =>
        rw [hop] at hdLt hdead
        dsimp only [pureDefDst] at hdLt hdead
        by_cases hc : dst.toNat < 10
        · simp only [hc, ↓reduceIte] at hdLt hdead
          simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
          exact liveRel_nop_vs_deadDef dst _ hR hc hdead hsub
        · simp only [hc, ↓reduceIte] at hdLt; exact absurd hdLt (by decide)
      | _ =>
        rw [hop] at hdLt; dsimp only [pureDefDst] at hdLt; exact absurd hdLt (by decide)

end Trjitt.Ir.FlatOptimizer.Live
