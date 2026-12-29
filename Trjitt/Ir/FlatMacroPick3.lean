-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatMacroPick1

/-! # The matchers with a comparison inside: minimum, maximum, select, truth values, saturating subtraction -/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab Trjitt.Ir.IrOpView

/-! ## What the small tests say -/

/-- The register compared with, 0 for a constant. -/
def rhs8 (x : UInt64) : UInt8 := if tagOf x == 12 then byte3 x else 0
theorem rhsOf_eq (x : UInt64) : rhsOf x = (rhs8 x).toUInt32 := by unfold rhsOf rhs8; split <;> first | exact srcOf_eq x | rfl

theorem tag8 {x : UInt64} {k : UInt8} : tagOf x = k.toUInt32 ↔ byte0 x = k := by rw [tagOf_eq, u8_inj32]

section
variable {p : PackedIrProg} {q : Nat} {x : UInt64} {im : UInt32}

/-- A comparison of 64 bits and its branch. -/
theorem Slot.cmp (S : Slot p q x im) {o : UInt32} (h : jumps x o = true) :
    p.getSlot q = jccBy (tagOf x == 11) (jmpCondOfU8 (byte1 x)) (byte2 x) (rhs8 x) (Int16.ofUInt16 o.toUInt16) (if tagOf x == 11 then Int32.ofUInt32 im else 0) ∧
    (if (tagOf x == 11) = true then rhs8 x = 0 else (if tagOf x == 11 then Int32.ofUInt32 im else 0) = 0) ∧ jmpCondToU8 (jmpCondOfU8 (byte1 x)) = byte1 x := by
  simp only [jumps, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨ht, ho⟩ := h
  have ho : half2 x = o.toUInt16 := by rw [← ho, off16_eq]; simp
  rcases ht with ht | ht
  · have hb : byte0 x = 11 := tag8.mp ht
    refine ⟨?_, ?_, S.cond (.inl hb)⟩
    · rw [S.op hb (by decide), ht, ho]; rfl
    · rw [ht]; show rhs8 x = 0; unfold rhs8; rw [ht]; rfl
  · have hb : byte0 x = 12 := tag8.mp ht
    refine ⟨?_, ?_, S.cond (.inr (.inl hb))⟩
    · rw [S.op hb (by decide), ht, ho]; unfold rhs8; rw [ht]; rfl
    · rw [ht]; rfl

theorem Slot.below (S : Slot p q x im) {a b : UInt8} {o : UInt32} (h : below x a.toUInt32 b.toUInt32 o = true) :
    p.getSlot q = .jcc64Reg .lt a b (Int16.ofUInt16 o.toUInt16) ∨ p.getSlot q = .jcc64Reg .gt b a (Int16.ofUInt16 o.toUInt16) := by
  simp only [FlatOptimizer.below, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, dstOf_eq, srcOf_eq, u8_inj32] at h
  obtain ⟨ho, h⟩ := h
  have ho : half2 x = o.toUInt16 := by rw [← ho, off16_eq]; simp
  rcases h with ⟨⟨k, rfl⟩, rfl⟩ | ⟨⟨k, rfl⟩, rfl⟩
  · left; rw [S.key k (by decide), ho]; rfl
  · right; rw [S.key k (by decide), ho]; rfl

theorem Slot.skip (S : Slot p q x im) (h : (x == SKIP1) = true) : p.getSlot q = .ja 1 := by
  have h : x = SKIP1 := beq_iff_eq.mp h
  subst h
  exact S.op (t := 10) rfl (by decide)
end

theorem isBool_spec {p : PackedIrProg} {n : Nat} {s : ByteArray} {x : UInt64} {q : UInt32} {d : UInt8} (S : Slot p n x (immOf s q)) (h : isBool s x q d.toUInt32 = true) :
    (p.getSlot n = .alu64Imm .mov d (if immOf s q == 1 then 1 else 0) ∨ p.getSlot n = .alu32Imm .mov d (if immOf s q == 1 then 1 else 0)) ∧ (immOf s q = 0 ∨ immOf s q = 1) := by
  simp only [isBool, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, dstOf_eq, u8_inj32, decide_eq_true_eq] at h
  obtain ⟨⟨k, rfl⟩, i⟩ := h
  have i := UInt32.lt_iff_toNat_lt.mp i
  have i : immOf s q = 0 ∨ immOf s q = 1 := by
    have : (2 : UInt32).toNat = 2 := rfl
    rcases Nat.lt_or_ge (immOf s q).toNat 1 with e | e
    · exact .inl (UInt32.toNat_inj.mp (by show _ = 0; omega))
    · exact .inr (UInt32.toNat_inj.mp (by show _ = 1; omega))
  refine ⟨?_, i⟩
  rcases k with k | k
  · left; rw [S.key k (by decide)]; rcases i with i | i <;> rw [i] <;> rfl
  · right; rw [S.key k (by decide)]; rcases i with i | i <;> rw [i] <;> rfl

theorem isZero_spec {p : PackedIrProg} {n : Nat} {s : ByteArray} {x : UInt64} {q : UInt32} {d : UInt8} (S : Slot p n x (immOf s q)) (h : isZero s x q d.toUInt32 = true) :
    p.getSlot n = .alu64Imm .mov d 0 ∨ p.getSlot n = .alu32Imm .mov d 0 := by
  simp only [isZero, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, dstOf_eq, u8_inj32] at h
  obtain ⟨⟨k, rfl⟩, i⟩ := h
  rcases k with k | k
  · left; rw [S.key k (by decide), i]; rfl
  · right; rw [S.key k (by decide), i]; rfl

theorem isDec_spec {p : PackedIrProg} {L : ByteArray} {E : Env} (ok : EnvOk p L E) {n : Nat} {s : ByteArray} {x : UInt64} {q : UInt32} {d : UInt8} (S : Slot p n x (immOf s q))
    (h : isDec E s x q d.toUInt32 = true) : p.getSlot n = .alu64Imm .add d (-1) ∨ (p.version.swapSubImm = false ∧ p.getSlot n = .alu64Imm .sub d 1) := by
  simp only [isDec, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, dstOf_eq, u8_inj32, Bool.not_eq_true'] at h
  obtain ⟨rfl, h⟩ := h
  rcases h with ⟨k, i⟩ | ⟨⟨k, i⟩, w⟩
  · left; rw [S.key k (by decide), i]; rfl
  · right; exact ⟨ok.swap ▸ w, by rw [S.key k (by decide), i]; rfl⟩

/-- Two truth values that differ. -/
theorem other_bool {i j : UInt32} (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1) (ne : i ≠ j) : (i == 1) = !(j == 1) := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> first | rfl | exact absurd rfl ne

/-- The code of the comparison, as `high` writes it. -/
theorem csel_arg {x : UInt64} (h : jmpCondToU8 (jmpCondOfU8 (byte1 x)) = byte1 x) :
    ((opOf x ||| (if tagOf x == 11 then 256 else 0)) ||| ShiftLeft.shiftLeft (rhsOf x) (16 : UInt32)) = cselArg (tagOf x == 11) (jmpCondOfU8 (byte1 x)) (rhs8 x) := by
  unfold cselArg; rw [h, opOf_eq, rhsOf_eq]
  cases tagOf x == 11 <;> rfl
theorem cset_arg {x : UInt64} (h : jmpCondToU8 (jmpCondOfU8 (byte1 x)) = byte1 x) (yes : UInt32) :
    ((opOf x ||| (if tagOf x == 11 then 256 else 0)) ||| (if yes == 1 then 0 else 0x10000)) = csetArg (tagOf x == 11) (jmpCondOfU8 (byte1 x)) (yes == 1) := by
  unfold csetArg; rw [h, opOf_eq]
  cases tagOf x == 11 <;> cases yes == 1 <;> rfl
theorem imm_word (t : Bool) (i : UInt32) : (if t then Int32.ofUInt32 i else 0).toUInt32 = if t then i else 0 := by cases t <;> rfl

theorem not11 {x : UInt64} (h : tagOf x = 1 ∨ tagOf x = 2 ∨ tagOf x = 3) : (tagOf x - 11 < 2) = False := by
  rcases h with h | h | h <;> rw [h] <;> decide
theorem is11 {x : UInt64} (h : tagOf x = 11 ∨ tagOf x = 12) : (tagOf x - 11 < 2) = True := by
  rcases h with h | h <;> rw [h] <;> decide
theorem key_tag {x : UInt64} {k : UInt32} (h : keyOf x = k) : tagOf x = k.toUInt8.toUInt32 := by rw [tagOf_eq, (key_split h).1]

section
variable {p : PackedIrProg} {L : ByteArray} {E : Env} {s : ByteArray} {pc : UInt32} {a b m : UInt64}

theorem movBranch_ok (h : At p L E s pc) (ea : a = slot s pc) (eb : b = slot s (pc + 1)) (ka : keyOf a = 0x0B02) (hm : movBranch E s pc a b = m) (h0 : m ≠ 0) :
    Fires p L E pc.toNat m (high E s pc a m) := by
  unfold movBranch at hm
  dsimp only at hm
  split at hm
  · exact absurd hm.symm h0
  rename_i c
  replace c := nnb c
  words at c
  obtain ⟨hn, kc, dc, hj, d10, r11, x11, hf⟩ := c
  have hn := h.le (k := 3) (by decide) hn
  have hn' : pc.toNat + 3 ≤ p.numSlots := hn
  have hf : diamondInteriorSafe p (ghost p E) pc.toNat 3 0 = true := fork_ok h.ok (m := 2) (a := 0) (by decide) hn (by decide) hf
  have S0 := h.slot0
  rw [← ea] at S0
  have S1 := h.slot 1 (by decide) (by show _ + 1 < _; omega)
  rw [← eb] at S1
  have S2 := h.slot 2 (by decide) (by show _ + 2 < _; omega)
  have s0 : p.getSlot pc.toNat = .alu64Reg .mov (byte2 a) (byte3 a) := S0.key ka (by decide)
  have s2 : p.getSlot (pc.toNat + 2) = .alu64Reg .mov (byte2 (slot s (pc + 2))) (byte3 (slot s (pc + 2))) := S2.key kc (by decide)
  rw [dc] at s2
  simp only [dstOf_eq, srcOf_eq, rhsOf_eq] at hm
  split at hm
  · rename_i c
    words at c
    subst hm
    exact .macro h (hit_uMin643 hn hf s0 (S1.below c.2) s2 d10 r11 x11 c.1) (by one_of) rfl rfl
  split at hm
  · rename_i c
    words at c
    subst hm
    exact .macro h (hit_uMax643 hn hf s0 (S1.below c.2).symm s2 d10 r11 x11 c.1) (by one_of) rfl rfl
  split at hm
  case isFalse => exact absurd hm.symm h0
  rename_i c
  words at c
  obtain ⟨l11, r11', ne⟩ := c
  subst hm
  obtain ⟨s1, hz, hc⟩ := S1.cmp hj
  refine .macro h (hit_csel3 hn hf s0 s1 hz s2 d10 l11 r11' r11 x11 (ne.imp id fun ⟨n1, n2, n3⟩ => ⟨n1, n2.imp (by simpa using ·) id, n3⟩)) (by one_of) rfl ?_
  rw [imm_word, ← csel_arg hc]
  simp only [highBy, key_tag ka, eb]
  rfl

theorem satMov_ok (h : At p L E s pc) (ea : a = slot s pc) (eb : b = slot s (pc + 1)) (ka : keyOf a = 0x0B02) (hm : satMov E s pc a b = m) (h0 : m ≠ 0) :
    Fires p L E pc.toNat m (high E s pc a m) := by
  unfold satMov at hm
  dsimp only at hm
  split at hm
  case isFalse => exact absurd hm.symm h0
  rename_i c
  simp only [dstOf_eq] at c
  words at c
  obtain ⟨kb, db, kc, oc, dc, sc, hn, hf, hz, d10, a11, b11, n1, n2⟩ := c
  subst hm
  have hn := h.le (k := 4) (by decide) hn
  have hn' : pc.toNat + 4 ≤ p.numSlots := hn
  have hf : diamondInteriorSafe p (ghost p E) pc.toNat 4 0 = true := fork_ok h.ok (m := 3) (a := 0) (by decide) hn (by decide) hf
  have S0 := h.slot0
  rw [← ea] at S0
  have S1 := h.slot 1 (by decide) (by show _ + 1 < _; omega)
  rw [← eb] at S1
  have S2 := h.slot 2 (by decide) (by show _ + 2 < _; omega)
  have S3 := h.slot 3 (by decide) (by show _ + 3 < _; omega)
  have s0 : p.getSlot pc.toNat = .alu64Reg .mov (byte2 a) (byte3 a) := S0.key ka (by decide)
  have s1 : p.getSlot (pc.toNat + 1) = .alu64Reg .sub (byte2 b) (byte3 b) := S1.key kb (by decide)
  have s2 : p.getSlot (pc.toNat + 2) = .jcc64Reg .ge (byte2 (slot s (pc + 2))) (byte3 (slot s (pc + 2))) (Int16.ofUInt16 (half2 (slot s (pc + 2)))) := S2.key kc (by decide)
  have oc : half2 (slot s (pc + 2)) = 1 := u16_inj32.mp oc
  rw [db] at s1
  rw [dc, sc, oc] at s2
  exact .macro h (hit_satC hn hf s0 s1 s2 (isZero_spec S3 hz) d10 a11 b11 n1 n2) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) rfl

theorem constBranch_ok (h : At p L E s pc) (ea : a = slot s pc) (eb : b = slot s (pc + 1)) (ka : keyOf a = 0x0B01 ∨ keyOf a = 0x0B03) (hm : constBranch E s pc a b = m) (h0 : m ≠ 0) :
    Fires p L E pc.toNat m (high E s pc a m) := by
  have S0 := h.slot0
  rw [← ea] at S0
  unfold constBranch at hm
  dsimp only at hm
  split at hm
  · exact absurd hm.symm h0
  rename_i d10
  words at d10
  rcases first_or hm with hm | hm
  · split at hm
    case isFalse => exact absurd hm.symm h0
    rename_i c
    words at c
    obtain ⟨kb, ob, kc, hn, i0⟩ := c
    split at hm
    case isFalse => exact absurd hm.symm h0
    rename_i c
    words at c
    obtain ⟨dc, sc, kf, df, sf, a11, b11, n1, n2, hf⟩ := c
    subst hm
    have hn := h.le (k := 4) (by decide) hn
    have hn' : pc.toNat + 4 ≤ p.numSlots := hn
    have hf : diamondInteriorSafe p (ghost p E) pc.toNat 4 0 = true := fork_ok h.ok (m := 3) (a := 0) (by decide) hn (by decide) hf
    have S1 := h.slot 1 (by decide) (by show _ + 1 < _; omega)
    rw [← eb] at S1
    have S2 := h.slot 2 (by decide) (by show _ + 2 < _; omega)
    have S3 := h.slot 3 (by decide) (by show _ + 3 < _; omega)
    have z := isZero_spec (d := byte2 a) S0 (by simp only [isZero, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, dstOf_eq]; exact ⟨⟨ka, trivial⟩, i0⟩)
    have s1 : p.getSlot (pc.toNat + 1) = .jcc64Reg .lt (byte2 b) (byte3 b) (Int16.ofUInt16 (half2 b)) := S1.key kb (by decide)
    have ob : half2 b = 2 := u16_inj32.mp ob
    rw [ob] at s1
    have s2 : p.getSlot (pc.toNat + 2) = .alu64Reg .mov (byte2 (slot s (pc + 2))) (byte3 (slot s (pc + 2))) := S2.key kc (by decide)
    have s3 : p.getSlot (pc.toNat + 3) = .alu64Reg .sub (byte2 (slot s (pc + 3))) (byte3 (slot s (pc + 3))) := S3.key kf (by decide)
    rw [dc, sc] at s2
    rw [df, sf] at s3
    exact .macro h (hit_satB hn hf z s1 s2 s3 d10 a11 b11 n1 n2) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) rfl
  · split at hm
    case isFalse => exact absurd hm.symm h0
    rename_i c
    simp only [dstOf_eq, rhsOf_eq] at c
    words at c
    obtain ⟨hj, hn, y1, y2, ne, l11, r11, n1, n2, hf⟩ := c
    subst hm
    have hn := h.le (k := 3) (by decide) hn
    have hn' : pc.toNat + 3 ≤ p.numSlots := hn
    have hf : diamondInteriorSafe p (ghost p E) pc.toNat 3 0 = true := fork_ok h.ok (m := 2) (a := 0) (by decide) hn (by decide) hf
    have S1 := h.slot 1 (by decide) (by show _ + 1 < _; omega)
    rw [← eb] at S1
    have S2 := h.slot 2 (by decide) (by show _ + 2 < _; omega)
    obtain ⟨s0, b0⟩ := isBool_spec S0 y1
    obtain ⟨s2, b2⟩ := isBool_spec S2 y2
    rw [other_bool b2 b0 (fun e => ne e.symm)] at s2
    obtain ⟨s1, hz, hc⟩ := S1.cmp hj
    have hj' := hj
    simp only [jumps, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hj'
    have n2' : (tagOf b == 11) = true ∨ byte2 a ≠ rhs8 b := by
      rcases hj'.1 with t | t
      · left; rw [t]; rfl
      · right
        have e : rhs8 b = byte3 b := by unfold rhs8; rw [t]; rfl
        rw [e]
        exact n2.resolve_left (by rw [t]; decide)
    refine .macro h (hit_cset3 (immOf s pc == 1) hn hf s0 s1 hz s2 d10 l11 r11 n1 n2') (by one_of) (by simp only [dstOf_eq, rhsOf_eq]; rfl) ?_
    rw [imm_word, ← cset_arg hc]
    have q0 : tagOf a = 1 ∨ tagOf a = 2 ∨ tagOf a = 3 := by
      rcases ka with ka | ka
      · exact .inl (key_tag ka)
      · exact .inr (.inr (key_tag ka))
    have ne0 : (pc + 1 == pc) = false := by simp
    simp only [highBy, not11 q0, ↓reduceIte, eb, ne0, Bool.false_eq_true]
    rfl
end

end Trjitt.Ir.FlatOptimizer
