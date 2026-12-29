-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatPass
import Trjitt.Tactics.OpenPrivate

/-! # What the frontend lifts gets `run` -/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab

open_private Trjitt.Ir.IrOpView.packLo_getLsbD from Trjitt.Ir.PackedCodec

/-- The words that the lift writes. -/
theorem lift_words (prog : VerifiedProgram) : ∀ rem i slots bs pc, i ≤ pc → pc < i + rem → 16 * pc + 16 ≤ slots.size →
    let out := (liftSlotsLoop prog rem i slots bs).1
    (readU64LE out (16 * pc), readU64LE out (16 * pc + 8)) = (match prog.insns[pc]! with | none => IrOpView.empty | some insn => IrOpView.ofInsn insn).encodeSlot
  | 0, _, _, _, _, hle, hlt, _ => by omega
  | rem + 1, i, slots, bs, pc, hle, hlt, hsz => by
    dsimp only [liftSlotsLoop]
    let op := match prog.insns[i]! with | none => IrOpView.empty | some insn => IrOpView.ofInsn insn
    let slots' := writeU64LE (writeU64LE slots (16 * i) op.encodeSlot.1) (16 * i + 8) op.encodeSlot.2
    let bs' := if prog.isLeader[i]! then bs.set i else bs
    by_cases heq : pc = i
    · subst heq
      have hoth := liftSlotsLoop_raw_other prog rem (pc + 1) slots' bs' pc (by omega)
      change (readU64LE (liftSlotsLoop prog rem (pc + 1) slots' bs').1 (16 * pc), readU64LE (liftSlotsLoop prog rem (pc + 1) slots' bs').1 (16 * pc + 8)) = op.encodeSlot
      rw [hoth.1, hoth.2]
      have h2 : 16 * pc + 8 + 8 ≤ (writeU64LE slots (16 * pc) op.encodeSlot.1).size := by rw [writeU64LE_size]; omega
      dsimp only [slots']
      rw [readU64LE_writeU64LE_disjoint _ (16 * pc + 8) (16 * pc) _ (Or.inr (by omega)), readU64LE_writeU64LE_self _ (16 * pc) _ (by omega), readU64LE_writeU64LE_self _ (16 * pc + 8) _ h2]
    · exact lift_words prog rem (i + 1) slots' bs' pc (by omega) (by omega) (by dsimp only [slots']; rw [writeU64LE_size, writeU64LE_size]; exact hsz)

theorem u8_small {x : UInt8} (h : x.toNat < 16) (j : Nat) (hj : 4 ≤ j) : x.toBitVec.getLsbD j = false := by
  rw [BitVec.getLsbD, Nat.testBit_lt_two_pow]
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (n := 2) (i := 4) (by decide) hj)

/-- Small registers leave the upper halves of bytes 2 and 3 empty. -/
theorem pack_regs (b0 b1 b2 b3 : UInt8) (a b : UInt16) (h2 : b2.toNat < 16) (h3 : b3.toNat < 16) : IrOpView.packLo b0 b1 b2 b3 a b &&& 0xF0F00000 = 0 := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and, packLo_getLsbD b0 b1 b2 b3 a b i hi]
  have m : ∀ j : Fin 64, (0xF0F00000#64).getLsbD j.val = decide ((20 ≤ j.val ∧ j.val < 24) ∨ (28 ≤ j.val ∧ j.val < 32)) := by decide
  have m := m ⟨i, hi⟩
  show (_ && (0xF0F00000#64).getLsbD i) = (0#64).getLsbD i
  rw [m, BitVec.getLsbD_zero]
  by_cases c : (20 ≤ i ∧ i < 24) ∨ (28 ≤ i ∧ i < 32)
  · rcases c with c | c
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), u8_small h2 _ (by omega)]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), u8_small h3 _ (by omega)]; rfl
  · rw [decide_eq_false c, Bool.and_false]

theorem wreg_small {r : Reg} (h : wregOk r = true) : r.toNat < 16 := by
  unfold wregOk at h; simp only [decide_eq_true_eq, Bool.and_eq_true] at h; omega
theorem rreg_small {r : Reg} (h : rregOk r = true) : r.toNat < 16 := by
  unfold rregOk at h; simp only [decide_eq_true_eq] at h; omega

/-- The slot of an instruction that the verifier lets through. -/
theorem insn_plain {ver : Version} {n q : Nat} {i : Insn} (h : (IrOpView.ofInsn i).operandOk ver n q = true) : plainSlot (IrOpView.ofInsn i).encodeSlot = true := by
  unfold plainSlot
  rw [IrOpView.decodeSlot_encodeSlot _ (IrOpView.ofInsn_wf i), tag_code]
  have z : (0 : UInt8).toNat < 16 := by decide
  have r10 : ∀ r : Reg, (r == 10) = true → r.toNat < 16 := fun r e => by rw [beq_iff_eq.mp e]; decide
  simp only [beq_self_eq_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  cases i <;> simp only [IrOpView.ofInsn, IrOpView.operandOk, Bool.and_eq_true, Bool.or_eq_true] at h <;>
    first
    | exact .inl rfl
    | exact .inr ⟨by simp only [IrOpView.ofInsn, tagNo]; decide, pack_regs _ _ _ _ _ _ z z⟩
    | exact .inr ⟨by simp only [IrOpView.ofInsn, tagNo]; decide, pack_regs _ _ _ _ _ _ (wreg_small h) z⟩
    | exact .inr ⟨by simp only [IrOpView.ofInsn, tagNo]; decide, pack_regs _ _ _ _ _ _ (rreg_small h) z⟩
    | exact .inr ⟨by simp only [IrOpView.ofInsn, tagNo]; decide, pack_regs _ _ _ _ _ _ (wreg_small h.1) z⟩
    | exact .inr ⟨by simp only [IrOpView.ofInsn, tagNo]; decide, pack_regs _ _ _ _ _ _ (rreg_small h.1) z⟩
    | exact .inr ⟨by simp only [IrOpView.ofInsn, tagNo]; decide, pack_regs _ _ _ _ _ _ (wreg_small h.1) (rreg_small h.2)⟩
    | exact .inr ⟨by simp only [IrOpView.ofInsn, tagNo]; decide, pack_regs _ _ _ _ _ _ (rreg_small h.1) (rreg_small h.2)⟩
    | exact .inr ⟨by simp only [IrOpView.ofInsn, tagNo]; decide, pack_regs _ _ _ _ _ _ (wreg_small h.1.1) (rreg_small h.1.2)⟩
    | exact .inr ⟨by simp only [IrOpView.ofInsn, tagNo]; decide, pack_regs _ _ _ _ _ _ (rreg_small h.1.1) (rreg_small h.1.2)⟩
    | exact .inr ⟨by simp only [IrOpView.ofInsn, tagNo]; decide, pack_regs _ _ _ _ _ _ (h.elim wreg_small fun h => r10 _ h.1.1) z⟩

section
variable {ver : Version} {cfg : AgaveConfig} {text : ByteArray} {e : Nat} {prog : VerifiedProgram}

/-- The lifted program of a verified text agrees with it, slot by slot and word by word. -/
theorem lift_own (h : verifyProgramWithConfig ver text e cfg = .ok prog) (hs : text.size / 8 + 1 < 2 ^ 32) : own (liftVerifiedProgramWithRaw prog text) = true := by
  let P := liftVerifiedProgramWithRaw prog text
  have F := verifyProgramWithConfig_liftExactRaw ver text e cfg prog h hs
  have slot := liftVerifiedProgramWithRaw_getSlot prog text
  have ag : ∀ q < prog.numSlots, DirectEntries.agrees P q = true := fun q hq => by
    unfold DirectEntries.agrees
    rw [slot q hq]
    cases hi : prog.insns[q]! with
    | none => rfl
    | some insn =>
      dsimp only
      split
      · rfl
      · have : DirectEntries.decoded P q = .ok insn := F.rawMatches q insn hq hi
        rw [this]; exact decide_eq_true rfl
  have scan : ∀ k pc bs, pc + k ≤ prog.numSlots → (DirectEntries.scan P k pc bs).isSome = true := by
    intro k
    induction k with
    | zero => intro _ _ _; rfl
    | succ k ih => intro pc bs hle; rw [DirectEntries.scan, ite_eq_left (ag pc (by omega))]; exact ih _ _ (by omega)
  have ops := verifyProgramWithConfig_liftWithRaw_operandWf ver text e cfg prog h
  have pl : ∀ k, k ≤ prog.numSlots → plainTo P k = true := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      unfold plainTo
      rw [ite_eq_left ?_]; exact ih (by omega)
      have ok := ops k hk
      rw [slot k (by omega)] at ok
      have w := lift_words prog prog.numSlots 0 (zeroByteArray (16 * prog.numSlots)) (BitSet.empty prog.numSlots) k (by omega) (by omega) (by rw [zeroByteArray_size]; omega)
      have r : P.getSlotRaw k = (match prog.insns[k]! with | none => IrOpView.empty | some insn => IrOpView.ofInsn insn).encodeSlot := by
        rw [← w]
        unfold PackedIrProg.getSlotRaw
        dsimp only
        rw [ite_eq_left (show 16 * k + 16 ≤ P.slots.size from by
          show _ ≤ (liftSlotsLoop prog prog.numSlots 0 _ _).1.size
          rw [(liftSlotsLoop_size prog _ _ _ _).1, zeroByteArray_size]; omega)]
        rfl
      rw [r]
      cases hi : prog.insns[k]! with
      | none => decide
      | some insn => rw [hi] at ok; exact insn_plain ok
  unfold own
  rw [Bool.and_eq_true]
  exact ⟨scan _ _ _ (by show 0 + prog.numSlots ≤ _; omega), pl _ (Nat.le_refl _)⟩

/-- **A lifted program gets `run`**, although `run p` and `runAny p` can differ. -/
theorem full_lifted (h : verifyProgramWithConfig ver text e cfg = .ok prog) : full.run (liftVerifiedProgramWithRaw prog text) = run (liftVerifiedProgramWithRaw prog text) := by
  show optimize _ = _
  unfold optimize
  by_cases hs : text.size / 8 + 1 < 2 ^ 32
  · rw [lift_own h hs]; rfl
  · have hn : ¬ (liftVerifiedProgramWithRaw prog text).numSlots < 2 ^ 27 := by
      show ¬ prog.numSlots < _
      rw [(verifyProgramWithConfig_raw_operandOk h).2.2.1]; omega
    unfold run runAny
    rw [dite_eq_right (fun h => hn h.1), dite_eq_right (fun h => hn h.1), ite_self]
end

end Trjitt.Ir.FlatOptimizer

#trjitt_verify_axioms Trjitt.Ir.FlatOptimizer.lift_own
#trjitt_verify_axioms Trjitt.Ir.FlatOptimizer.full_lifted
