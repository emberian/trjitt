-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatMacroAt

/-! # The matchers of shifts, sums and quotients -/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab Trjitt.Ir.IrOpView

/-- Tests on words, as propositions about the bytes. -/
macro "words" "at" h:ident : tactic => `(tactic| simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, ne_eq,
  decide_eq_true_eq, dstOf_eq, srcOf_eq, off16_eq, lt_lit, u8_inj32, and_assoc, not_or, Decidable.not_not, ge_iff_le, UInt32.not_le] at $h:ident)

theorem nnb {x : Bool} (h : ¬ (!x) = true) : x = true := by cases x <;> simp_all

theorem first_or {x y m : UInt64} (h : (if x != 0 then x else y) = m) : x = m ∨ y = m := by
  split at h
  · exact .inl h
  · exact .inr h

theorem back {x a b c : UInt32} (h : a - b = c) : x + a - b = x + c := by
  rw [UInt32.sub_eq_add_neg, UInt32.add_assoc, ← UInt32.sub_eq_add_neg, h]

theorem sh_spec {i : UInt32} (h : sh i = true) : (Int32.ofUInt32 i = 32 ∨ Int32.ofUInt32 i = 48 ∨ Int32.ofUInt32 i = 56) ∧
    (if Int32.ofUInt32 i == 56 then (8 : UInt32) else if Int32.ofUInt32 i == 48 then 16 else 32) = 64 - i := by
  simp only [sh, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl
  · exact ⟨.inl rfl, rfl⟩
  · exact ⟨.inr (.inl rfl), rfl⟩
  · exact ⟨.inr (.inr rfl), rfl⟩

/-- The rule is one of the twenty. -/
macro "one_of" : tactic => `(tactic| exact fun r e => .of _ rfl r (by simp only [e, true_or, or_true]))
/-- The low word, by its fields. -/
macro "low" : tactic => `(tactic| (simp only [dstOf_eq, srcOf_eq, u8_inj32.mpr (by assumption)]; rfl))

section
variable {p : PackedIrProg} {L : ByteArray} {E : Env} {s : ByteArray} {pc : UInt32} {a b m : UInt64}

theorem quot_ok (h : At p L E s pc) (ea : a = slot s pc) {arm : UInt32} (hk : (arm = 10 ∧ (keyOf a = 0x0301 ∨ keyOf a = 0x0901)) ∨ (arm = 11 ∧ (keyOf a = 0x0303 ∨ keyOf a = 0x0903)))
    (hm : (if dstOf a < 10 && immOf s pc != 0 then macro_ (if arm == 10 then 14 else 15) 1 0x11 (dstOf a) 0 0 0 else 0) = m) (h0 : m ≠ 0) : Fires p L E pc.toNat m (high E s pc a m) := by
  split at hm
  case isFalse => exact absurd hm.symm h0
  rename_i c
  words at c
  have S := h.slot0
  rw [← ea] at S
  subst hm
  rcases hk with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ <;> rcases hk with hk | hk
  · have s0 : p.getSlot pc.toNat = .alu64Imm .div (byte2 a) (Int32.ofUInt32 (immOf s pc)) := S.key hk (by decide)
    refine .macro h (hit_udiv64 h.lt s0 (.inl rfl) c.1 c.2) (fun r e => .of _ rfl r (by simp only [e, true_or, or_true])) (by rw [dstOf_eq]; rfl) ?_
    have : opOf a = 3 := by rw [opOf_eq, (key_split hk).2]; rfl
    simp only [highBy, this, h.ok.pqr]; rfl
  · have s0 : p.getSlot pc.toNat = .alu64Imm .mod (byte2 a) (Int32.ofUInt32 (immOf s pc)) := S.key hk (by decide)
    refine .macro h (hit_udiv64 h.lt s0 (.inr rfl) c.1 c.2) (fun r e => .of _ rfl r (by simp only [e, true_or, or_true])) (by rw [dstOf_eq]; rfl) ?_
    have : opOf a = 9 := by rw [opOf_eq, (key_split hk).2]; rfl
    simp only [highBy, this, h.ok.pqr]; rfl
  · have s0 : p.getSlot pc.toNat = .alu32Imm .div (byte2 a) (Int32.ofUInt32 (immOf s pc)) := S.key hk (by decide)
    refine .macro h (hit_udiv32 h.lt s0 (.inl rfl) c.1 c.2) (fun r e => .of _ rfl r (by simp only [e, true_or, or_true])) (by rw [dstOf_eq]; rfl) ?_
    have : opOf a = 3 := by rw [opOf_eq, (key_split hk).2]; rfl
    simp only [highBy, this]; rfl
  · have s0 : p.getSlot pc.toNat = .alu32Imm .mod (byte2 a) (Int32.ofUInt32 (immOf s pc)) := S.key hk (by decide)
    refine .macro h (hit_udiv32 h.lt s0 (.inr rfl) c.1 c.2) (fun r e => .of _ rfl r (by simp only [e, true_or, or_true])) (by rw [dstOf_eq]; rfl) ?_
    have : opOf a = 9 := by rw [opOf_eq, (key_split hk).2]; rfl
    simp only [highBy, this]; rfl

theorem shr_ok (h : At p L E s pc) (ea : a = slot s pc) (eb : b = slot s (pc + 1)) (ka : keyOf a = 0x0701) (hm : shr E s pc a b = m) (h0 : m ≠ 0) :
    Fires p L E pc.toNat m (high E s pc a m) := by
  unfold shr at hm
  dsimp only at hm
  split at hm
  case isFalse => exact absurd hm.symm h0
  rename_i c
  words at c
  obtain ⟨kb, db, d10, hn, hp, hm1, hi, hf⟩ := c
  subst hm
  have S0 := h.slot0
  rw [← ea] at S0
  have hn := h.le (k := 2) (by decide) hn
  have S1 := h.slot 1 (by decide) hn
  rw [← eb] at S1
  have s0 : p.getSlot pc.toNat = .alu64Imm .rsh (byte2 a) (Int32.ofUInt32 (immOf s pc)) := S0.key ka (by decide)
  have s1 : p.getSlot (pc.toNat + 1) = .alu64Imm .and (byte2 b) (Int32.ofUInt32 (immOf s (pc + 1))) := S1.key kb (by decide)
  rw [db] at s1
  obtain ⟨w, w1, w2, w3⟩ := mask_width hm1 (by have := between_nat hi (by decide) (by decide); exact Nat.lt_succ_of_le this.2) hf
  obtain ⟨i1, i2, i3⟩ := between_int hi (by decide)
  refine .macro h (hit_ubfx2 hn (plain_ok h.ok (m := 1) (by decide) hn hp) s0 s1 d10 w1 i1 (Int.lt_of_le_of_lt i2 (by decide)) (by
    rw [int32_nat (by have := between_nat hi (by decide) (by decide); have : (63 : UInt32).toNat = 63 := rfl; omega)]; simpa using w3))
    (fun r e => .of _ rfl r (by simp only [e, true_or, or_true])) (by rw [dstOf_eq]; rfl) ?_
  rw [i3, ← w2]
  show two (immOf s (pc + 2 - 2)) (ones32 (immOf s (pc + 2 - 1)) 0) = _
  rw [back (a := 2) (b := 2) (c := 0) rfl, back (a := 2) (b := 1) (c := 1) rfl, UInt32.add_zero]

theorem shl_ok (h : At p L E s pc) (ea : a = slot s pc) (eb : b = slot s (pc + 1)) (ka : keyOf a = 0x0601) (hm : shl E s pc a b = m) (h0 : m ≠ 0) :
    Fires p L E pc.toNat m (high E s pc a m) := by
  unfold shl at hm
  dsimp only at hm
  split at hm
  · exact absurd hm.symm h0
  rename_i c
  replace c := nnb c
  words at c
  obtain ⟨hn, hp, d10⟩ := c
  have S0 := h.slot0
  rw [← ea] at S0
  have hn := h.le (k := 2) (by decide) hn
  have hp := plain_ok h.ok (m := 1) (by decide) hn hp
  have S1 := h.slot 1 (by decide) hn
  rw [← eb] at S1
  have s0 : p.getSlot pc.toNat = .alu64Imm .lsh (byte2 a) (Int32.ofUInt32 (immOf s pc)) := S0.key ka (by decide)
  split at hm
  · split at hm
    case isFalse => exact absurd hm.symm h0
    rename_i c
    words at c
    obtain ⟨kb, db, ei, hs⟩ := c
    obtain ⟨w1, w2⟩ := sh_spec hs
    subst hm
    rcases kb with kb | kb
    · have s1 : p.getSlot (pc.toNat + 1) = .alu64Imm .rsh (byte2 b) (Int32.ofUInt32 (immOf s (pc + 1))) := S1.key kb (by decide)
      rw [db, ei] at s1
      refine .macro h (hit_zext2 hn hp s0 s1 d10 w1) (by one_of) (by rw [kb, dstOf_eq]; rfl) ?_
      rw [w2, ← ei]
      show two (64 - immOf s (pc + 2 - 1)) 0 = _
      rw [back (a := 2) (b := 1) (c := 1) rfl]
    · have s1 : p.getSlot (pc.toNat + 1) = .alu64Imm .arsh (byte2 b) (Int32.ofUInt32 (immOf s (pc + 1))) := S1.key kb (by decide)
      rw [db, ei] at s1
      refine .macro h (hit_sext2 hn hp s0 s1 d10 w1) (by one_of) (by rw [kb, dstOf_eq]; rfl) ?_
      rw [w2, ← ei]
      show two (64 - immOf s (pc + 2 - 1)) 0 = _
      rw [back (a := 2) (b := 1) (c := 1) rfl]
  · split at hm
    case isFalse => exact absurd hm.symm h0
    rename_i c
    simp only [dstOf_eq] at c
    words at c
    obtain ⟨kb, sb, ne, e10, hi, hd⟩ := c
    subst hm
    obtain ⟨i1, i2, i3⟩ := between_int hi (by decide)
    have s1 : p.getSlot (pc.toNat + 1) = .alu64Reg .add (byte2 b) (byte3 b) := S1.key kb (by decide)
    rw [sb] at s1
    have e2 := h.add (k := 2) (by decide)
    have hd := dead_nat h.ok (by rw [e2]; have := h.ok.lt; have : (2 : UInt32).toNat = 2 := rfl; omega) (Nat.lt_succ_of_lt d10) hd
    rw [e2] at hd
    refine .macro h (hit_shiftAddC hn hp s0 s1 e10 d10 (fun e => ne e.symm) i1 i2 hd) (by one_of) (by simp only [dstOf_eq]; rfl) ?_
    rw [i3]
    show two (immOf s (pc + 2 - 2)) 0 = _
    rw [back (a := 2) (b := 2) (c := 0) rfl, UInt32.add_zero]

theorem neg_word {i : UInt32} : (-(Int32.ofUInt32 i)).toUInt32 = 0 - i := by
  apply UInt32.eq_of_toBitVec_eq
  show -(i.toBitVec) = _
  simp
theorem not_min {i : UInt32} (h : i ≠ 0x80000000) : (Int32.ofUInt32 i).toInt > -2147483648 := by
  show i.toBitVec.toInt > _
  have hn : i.toNat ≠ 2147483648 := fun e => h (UInt32.toNat_inj.mp e)
  have := i.toNat_lt
  rw [BitVec.toInt_eq_toNat_cond]
  show (if 2 * i.toNat < 2 ^ 32 then (i.toNat : Int) else (i.toNat : Int) - (2 ^ 32 : Nat)) > _
  split <;> omega

theorem lea_ok (h : At p L E s pc) (ea : a = slot s pc) (eb : b = slot s (pc + 1)) (ka : keyOf a = 0x0B02) (hn : pc + 2 ≤ E.n) (hp : plain E pc 1 = true)
    (d10 : (byte2 a).toNat < 10) (r11 : (byte3 a).toNat < 11) (db : byte2 b = byte2 a) (ne : byte2 a ≠ byte3 a)
    (kb : keyOf b = 0x0001 ∨ (keyOf b = 0x0101 ∧ E.swap = false ∧ immOf s (pc + 1) ≠ 0x80000000)) :
    Fires p L E pc.toNat (macro_ 11 2 0x22 (dstOf a) (srcOf a) 0 0) (high E s pc a (macro_ 11 2 0x22 (dstOf a) (srcOf a) 0 0)) := by
  have hn := h.le (k := 2) (by decide) hn
  have hp := plain_ok h.ok (m := 1) (by decide) hn hp
  have S0 := h.slot0
  have S1 := h.slot 1 (by decide) hn
  rw [← ea] at S0
  rw [← eb] at S1
  have s0 : p.getSlot pc.toNat = .alu64Reg .mov (byte2 a) (byte3 a) := S0.key ka (by decide)
  rcases kb with kb | ⟨kb, sw, mn⟩
  · have s1 : p.getSlot (pc.toNat + 1) = .alu64Imm .add (byte2 b) (Int32.ofUInt32 (immOf s (pc + 1))) := S1.key kb (by decide)
    rw [db] at s1
    refine .macro h (hit_lea_add hn hp s0 s1 d10 r11 ne) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) ?_
    simp only [highBy, ← eb, kb]; rfl
  · have s1 : p.getSlot (pc.toNat + 1) = .alu64Imm .sub (byte2 b) (Int32.ofUInt32 (immOf s (pc + 1))) := S1.key kb (by decide)
    rw [db] at s1
    refine .macro h (hit_lea_sub hn hp s0 s1 d10 r11 ne (h.ok.swap ▸ sw) (not_min mn)) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) ?_
    rw [neg_word]
    simp only [highBy, ← eb, kb]; rfl
end

end Trjitt.Ir.FlatOptimizer
