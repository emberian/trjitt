-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatMacroPick3

/-! # The matchers that start with a comparison, and those of carries and borrows -/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab Trjitt.Ir.IrOpView

section
variable {p : PackedIrProg} {L : ByteArray} {E : Env} {s : ByteArray} {pc : UInt32} {a b m : UInt64}

theorem addCarry_ok (h : At p L E s pc) (ea : a = slot s pc) (eb : b = slot s (pc + 1)) (ka : keyOf a = 0x0002) (hm : addCarry E s pc a b = m) (h0 : m ≠ 0) :
    Fires p L E pc.toNat m (high E s pc a m) := by
  have S0 := h.slot0
  rw [← ea] at S0
  unfold addCarry at hm
  dsimp only at hm
  split at hm
  · exact absurd hm.symm h0
  rename_i c
  replace c := nnb c
  words at c
  obtain ⟨hn, x10, y11, nxy⟩ := c
  have hn := h.le (k := 4) (by decide) hn
  have hn' : pc.toNat + 4 ≤ p.numSlots := hn
  have S1 := h.slot 1 (by decide) (by show _ + 1 < _; omega)
  rw [← eb] at S1
  have S2 := h.slot 2 (by decide) (by show _ + 2 < _; omega)
  have S3 := h.slot 3 (by decide) (by show _ + 3 < _; omega)
  have s0 : p.getSlot pc.toNat = .alu64Reg .add (byte2 a) (byte3 a) := S0.key ka (by decide)
  split at hm
  · split at hm
    case isFalse => exact absurd hm.symm h0
    rename_i c
    words at c
    obtain ⟨kb, ob, db, sb, kc, ic, kf, df, h10, s11, n1, n2, n3, hf⟩ := c
    subst hm
    have hf : diamondInteriorSafe p (ghost p E) pc.toNat 4 3 = true := fork_ok h.ok (m := 3) (a := 3) (by decide) hn (by decide) hf
    have s1 : p.getSlot (pc.toNat + 1) = .jcc64Reg .ge (byte2 b) (byte3 b) (Int16.ofUInt16 (half2 b)) := S1.key kb (by decide)
    have ob : half2 b = 1 := u16_inj32.mp ob
    rw [db, sb, ob] at s1
    have s2 : p.getSlot (pc.toNat + 2) = .alu64Imm .add (byte2 (slot s (pc + 2))) (Int32.ofUInt32 (immOf s (pc + 2))) := S2.key kc (by decide)
    rw [ic] at s2
    have s3 : p.getSlot (pc.toNat + 3) = .alu64Reg .add (byte2 (slot s (pc + 3))) (byte3 (slot s (pc + 3))) := S3.key kf (by decide)
    rw [df] at s3
    exact .macro h (hit_addA hn hf s0 s1 s2 s3 x10 h10 y11 s11 n1 nxy n2 n3) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) rfl
  · split at hm
    case isFalse => exact absurd hm.symm h0
    rename_i c
    words at c
    obtain ⟨kb, kc, oc, dc, sc, kf, i3, df, h10, s11, n1, n2, n3, hf⟩ := c
    subst hm
    have hf : diamondInteriorSafe p (ghost p E) pc.toNat 4 0 = true := fork_ok h.ok (m := 3) (a := 0) (by decide) hn (by decide) hf
    have s1 : p.getSlot (pc.toNat + 1) = .alu64Reg .add (byte2 b) (byte3 b) := S1.key kb (by decide)
    have s2 : p.getSlot (pc.toNat + 2) = .jcc64Reg .ge (byte2 (slot s (pc + 2))) (byte3 (slot s (pc + 2))) (Int16.ofUInt16 (half2 (slot s (pc + 2)))) := S2.key kc (by decide)
    have oc : half2 (slot s (pc + 2)) = 1 := u16_inj32.mp oc
    rw [dc, sc, oc] at s2
    have s3 : p.getSlot (pc.toNat + 3) = .alu64Imm .add (byte2 (slot s (pc + 3))) (Int32.ofUInt32 (immOf s (pc + 3))) := S3.key kf (by decide)
    rw [df, i3] at s3
    exact .macro h (hit_addB hn hf s0 s1 s2 s3 x10 h10 y11 s11 n1 nxy n2 n3) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) rfl

theorem subBorrow_ok (h : At p L E s pc) (ea : a = slot s pc) (eb : b = slot s (pc + 1)) (ka : keyOf a = 0x0102) (hm : subBorrow E s pc a b = m) (h0 : m ≠ 0) :
    Fires p L E pc.toNat m (high E s pc a m) := by
  have S0 := h.slot0
  rw [← ea] at S0
  unfold subBorrow at hm
  dsimp only at hm
  split at hm
  case isFalse => exact absurd hm.symm h0
  rename_i c
  simp only [dstOf_eq] at c
  words at c
  obtain ⟨kb, ob, hn, hz, kf, df, sf, x10, h10, y11, s11, n1, n2, hf⟩ := c
  subst hm
  have hn := h.le (k := 4) (by decide) hn
  have hn' : pc.toNat + 4 ≤ p.numSlots := hn
  have hf : diamondInteriorSafe p (ghost p E) pc.toNat 4 3 = true := fork_ok h.ok (m := 3) (a := 3) (by decide) hn (by decide) hf
  have S1 := h.slot 1 (by decide) (by show _ + 1 < _; omega)
  rw [← eb] at S1
  have S2 := h.slot 2 (by decide) (by show _ + 2 < _; omega)
  have S3 := h.slot 3 (by decide) (by show _ + 3 < _; omega)
  have s0 : p.getSlot pc.toNat = .alu64Reg .sub (byte2 a) (byte3 a) := S0.key ka (by decide)
  have s1 : p.getSlot (pc.toNat + 1) = .jcc64Reg .ge (byte2 b) (byte3 b) (Int16.ofUInt16 (half2 b)) := S1.key kb (by decide)
  have ob : half2 b = 1 := u16_inj32.mp ob
  rw [ob] at s1
  have s3 : p.getSlot (pc.toNat + 3) = .alu64Reg .sub (byte2 (slot s (pc + 3))) (byte3 (slot s (pc + 3))) := S3.key kf (by decide)
  rw [df, sf] at s3
  exact .macro h (hit_subA hn hf s0 s1 (isDec_spec h.ok S2 hz) s3 x10 h10 y11 s11 n1 n2) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) rfl

theorem branch_ok (h : At p L E s pc) (ea : a = slot s pc) (eb : b = slot s (pc + 1)) (ta : tagOf a = 11 ∨ tagOf a = 12) (hm : branch E s pc a b = m) (h0 : m ≠ 0) :
    Fires p L E pc.toNat m (high E s pc a m) := by
  have S0 := h.slot0
  rw [← ea] at S0
  unfold branch at hm
  dsimp only at hm
  simp only [dstOf_eq, srcOf_eq, rhsOf_eq] at hm
  split at hm
  · rename_i oa
    split at hm
    · exact absurd hm.symm h0
    rename_i c
    replace c := nnb c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    obtain ⟨⟨hn, kc⟩, hf⟩ := c
    have hn := h.le (k := 4) (by decide) hn
    have hn' : pc.toNat + 4 ≤ p.numSlots := hn
    have hf : diamondInteriorSafe p (ghost p E) pc.toNat 4 0 = true := fork_ok h.ok (m := 3) (a := 0) (by decide) hn (by decide) hf
    have S1 := h.slot 1 (by decide) (by show _ + 1 < _; omega)
    rw [← eb] at S1
    have S2 := h.slot 2 (by decide) (by show _ + 2 < _; omega)
    have S3 := h.slot 3 (by decide) (by show _ + 3 < _; omega)
    have s2 := S2.skip kc
    have hj : jumps a 2 = true := by simp only [jumps, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; exact ⟨ta, beq_iff_eq.mp oa⟩
    split at hm
    · rename_i kb
      have kb := beq_iff_eq.mp kb
      split at hm
      · exact absurd hm.symm h0
      rename_i c
      replace c := nnb c
      words at c
      obtain ⟨kf, df, d10, l11, r11, sb11, sf11⟩ := c
      have s1 : p.getSlot (pc.toNat + 1) = .alu64Reg .mov (byte2 b) (byte3 b) := S1.key kb (by decide)
      have s3 : p.getSlot (pc.toNat + 3) = .alu64Reg .mov (byte2 (slot s (pc + 3))) (byte3 (slot s (pc + 3))) := S3.key kf (by decide)
      rw [df] at s3
      split at hm
      · rename_i c
        subst hm
        exact .macro h (hit_uMin644 hn hf (S0.below c) s1 s2 s3 d10 sf11 sb11) (by one_of) rfl rfl
      split at hm
      · rename_i c
        subst hm
        exact .macro h (hit_uMax644 hn hf (S0.below c).symm s1 s2 s3 d10 sf11 sb11) (by one_of) rfl rfl
      subst hm
      obtain ⟨s0, hz, hc⟩ := S0.cmp hj
      refine .macro h (hit_csel4 hn hf s0 hz s1 s2 s3 d10 l11 r11 sf11 sb11) (by one_of) rfl ?_
      rw [imm_word, ← csel_arg hc]
      simp only [highBy, is11 ta, ↓reduceIte, ← ea]
      rfl
    split at hm
    case isFalse => exact absurd hm.symm h0
    rename_i kb
    words at kb
    split at hm
    · rename_i c
      words at c
      obtain ⟨k0, i1, dl, kf, df, sf, l10, r11⟩ := c
      subst hm
      have e : rhs8 a = byte3 a := by unfold rhs8; rw [show tagOf a = 12 from key_tag k0]; rfl
      rw [e] at sf r11 ⊢
      have s0 : p.getSlot pc.toNat = .jcc64Reg .ge (byte2 a) (byte3 a) (Int16.ofUInt16 (half2 a)) := S0.key k0 (by decide)
      have oa : half2 a = 2 := by rw [off16_eq] at oa; exact u16_inj32.mp (beq_iff_eq.mp oa)
      rw [oa] at s0
      have z := isZero_spec (d := byte2 a) S1 (by simp only [isZero, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, dstOf_eq, u8_inj32]; exact ⟨⟨kb, dl⟩, i1⟩)
      have s3 : p.getSlot (pc.toNat + 3) = .alu64Reg .sub (byte2 (slot s (pc + 3))) (byte3 (slot s (pc + 3))) := S3.key kf (by decide)
      rw [df, sf] at s3
      exact .macro h (hit_satA hn hf s0 z s2 s3 l10 r11) (by one_of) rfl rfl
    split at hm
    case isFalse => exact absurd hm.symm h0
    rename_i c
    words at c
    obtain ⟨y1, y3, ne, d10, l11, r11⟩ := c
    subst hm
    rw [eb] at S1 y1
    obtain ⟨s1, b1⟩ := isBool_spec S1 y1
    obtain ⟨s3, b3⟩ := isBool_spec S3 y3
    rw [other_bool b1 b3 ne] at s1
    obtain ⟨s0, hz, hc⟩ := S0.cmp hj
    refine .macro h (hit_cset4 (immOf s (pc + 3) == 1) hn hf s0 hz (eb ▸ s1) s2 (eb ▸ s3) d10 l11 r11) (by one_of) rfl ?_
    rw [imm_word, ← cset_arg hc]
    simp only [highBy, is11 ta, ↓reduceIte, ← ea, beq_self_eq_true]
    rfl
  split at hm
  case isFalse => exact absurd hm.symm h0
  rename_i oa
  have hj : jumps a 1 = true := by simp only [jumps, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; exact ⟨ta, beq_iff_eq.mp oa⟩
  split at hm
  · rename_i kb
    have kb := beq_iff_eq.mp kb
    split at hm
    · exact absurd hm.symm h0
    rename_i c
    replace c := nnb c
    words at c
    obtain ⟨hn, hf, d10, l11, r11, y11⟩ := c
    have hn := h.le (k := 2) (by decide) hn
    have hn' : pc.toNat + 2 ≤ p.numSlots := hn
    have hf : diamondInteriorSafe p (ghost p E) pc.toNat 2 0 = true := fork_ok h.ok (m := 1) (a := 0) (by decide) hn (by decide) hf
    have S1 := h.slot 1 (by decide) (by show _ + 1 < _; omega)
    rw [← eb] at S1
    have s1 : p.getSlot (pc.toNat + 1) = .alu64Reg .mov (byte2 b) (byte3 b) := S1.key kb (by decide)
    split at hm
    · rename_i c
      subst hm
      exact .macro h (hit_uMin642 hn hf (S0.below c) s1 d10 y11) (by one_of) rfl rfl
    split at hm
    · rename_i c
      subst hm
      exact .macro h (hit_uMax642 hn hf (S0.below c).symm s1 d10 y11) (by one_of) rfl rfl
    subst hm
    obtain ⟨s0, hz, hc⟩ := S0.cmp hj
    refine .macro h (hit_csel2 hn hf s0 hz s1 d10 l11 r11 y11) (by one_of) rfl ?_
    rw [imm_word, ← csel_arg hc]
    simp only [highBy, is11 ta, ↓reduceIte, ← ea]
    rfl
  split at hm
  case isFalse => exact absurd hm.symm h0
  rename_i c
  words at c
  obtain ⟨k0, hn, kc, dc, sc⟩ := c
  split at hm
  case isFalse => exact absurd hm.symm h0
  rename_i c
  words at c
  obtain ⟨kf, hz, l10, h10, r11, s11, n1, n2, n3, n4, hf⟩ := c
  subst hm
  have hn := h.le (k := 4) (by decide) hn
  have hn' : pc.toNat + 4 ≤ p.numSlots := hn
  have hf : diamondInteriorSafe p (ghost p E) pc.toNat 4 2 = true := fork_ok h.ok (m := 3) (a := 2) (by decide) hn (by decide) hf
  have S1 := h.slot 1 (by decide) (by show _ + 1 < _; omega)
  rw [← eb] at S1
  have S2 := h.slot 2 (by decide) (by show _ + 2 < _; omega)
  have S3 := h.slot 3 (by decide) (by show _ + 3 < _; omega)
  have e : rhs8 a = byte3 a := by unfold rhs8; rw [show tagOf a = 12 from key_tag k0]; rfl
  rw [e] at sc r11 n3 ⊢
  have s0 : p.getSlot pc.toNat = .jcc64Reg .ge (byte2 a) (byte3 a) (Int16.ofUInt16 (half2 a)) := S0.key k0 (by decide)
  have oa : half2 a = 1 := by rw [off16_eq] at oa; exact u16_inj32.mp (beq_iff_eq.mp oa)
  rw [oa] at s0
  have s2 : p.getSlot (pc.toNat + 2) = .alu64Reg .sub (byte2 (slot s (pc + 2))) (byte3 (slot s (pc + 2))) := S2.key kc (by decide)
  rw [dc, sc] at s2
  have s3 : p.getSlot (pc.toNat + 3) = .alu64Reg .sub (byte2 (slot s (pc + 3))) (byte3 (slot s (pc + 3))) := S3.key kf (by decide)
  exact .macro h (hit_subB hn hf s0 (isDec_spec h.ok S1 hz) s2 s3 l10 h10 r11 s11 n1 n2 n3 n4) (by one_of) rfl rfl
end

end Trjitt.Ir.FlatOptimizer
