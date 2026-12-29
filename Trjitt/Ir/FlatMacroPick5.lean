-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatMacroPick3

/-! # Flags with their branch, pairs of window accesses, and the comparison of 32 bytes -/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab Trjitt.Ir.IrOpView

theorem flags_word (w32 isImm : Bool) (c : JmpCond) : ((if w32 then (1 : UInt8) else 0) ||| (if isImm then (2 : UInt8) else 0) ||| (jmpCondToU8 c <<< 2)).toUInt32 =
    (if w32 then (1 : UInt32) else 0) ||| (if isImm then 2 else 0) ||| ShiftLeft.shiftLeft (jmpCondToU8 c).toUInt32 (2 : UInt32) := by
  cases w32 <;> cases isImm <;> cases c <;> rfl

theorem flag_op {o : UInt8} (h : o = 0 ∨ o = 1 ∨ o = 4 ∨ o = 5 ∨ o = 10) : isFlagAluOp (aluOpOfU8 o) = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The offset of a branch or an access, as a number. -/
theorem off_nat (o : Int16) : (o.toInt32.toUInt32.toNat : Int) = o.toInt % 2 ^ 32 := by
  have h1 := o.toInt_lt
  have h2 := o.le_toInt
  show (o.toInt32.toBitVec.toNat : Int) = _
  rw [← Int16.toInt_toInt32 o, Int32.toInt, BitVec.toInt_eq_toNat_cond]
  have := o.toInt32.toBitVec.isLt
  split <;> omega
theorem off_step {a b : UInt64} (h : offOf b = offOf a + 8) : (Int16.ofUInt16 (half2 b)).toInt = (Int16.ofUInt16 (half2 a)).toInt + 8 := by
  rw [offOf_eq, offOf_eq] at h
  have h := congrArg UInt32.toNat h
  rw [UInt32.toNat_add, show (8 : UInt32).toNat = 8 from rfl] at h
  have ea := off_nat (Int16.ofUInt16 (half2 a)); have eb := off_nat (Int16.ofUInt16 (half2 b))
  have h1 := (Int16.ofUInt16 (half2 a)).toInt_lt; have h2 := (Int16.ofUInt16 (half2 a)).le_toInt
  have h3 := (Int16.ofUInt16 (half2 b)).toInt_lt; have h4 := (Int16.ofUInt16 (half2 b)).le_toInt
  omega
theorem delta_step {a b : UInt64} (h : ShiftRight.shiftRight b (48 : UInt64) = ShiftRight.shiftRight a (48 : UInt64) + 8) : (half3 b).toNat = (half3 a).toNat + 8 := by
  have h : b >>> 48 = a >>> 48 + 8 := h
  have h := congrArg UInt64.toNat h
  rw [UInt64.toNat_add, shr64_nat _ _ (by decide), shr64_nat _ _ (by decide), show 2 ^ (48 : UInt64).toNat = 281474976710656 from rfl, show (8 : UInt64).toNat = 8 from rfl] at h
  rw [half3_nat, half3_nat]
  have := a.toNat_lt; have := b.toNat_lt
  omega

theorem width8 : ∀ o : UInt8, ShiftRight.shiftRight o.toUInt32 (1 : UInt32) = 3 → memWidthOfU8 (o >>> 1) = .b8 := SlabCursor.u8_all (by decide +kernel)
theorem low_bit : ∀ o : UInt8, (o &&& 1).toNat < 2 ∧ o.toUInt32 &&& 1 = (o &&& 1).toUInt32 := SlabCursor.u8_all (by decide +kernel)

/-- What `nextTo` says. -/
theorem nextTo_spec {a b : UInt64} (h : nextTo a b = true) : byte1 b = byte1 a ∧ memWidthOfU8 (byte1 a >>> 1) = .b8 ∧
    (Int16.ofUInt16 (half2 b)).toInt = (Int16.ofUInt16 (half2 a)).toInt + 8 ∧ (half3 b).toNat = (half3 a).toNat + 8 := by
  simp only [nextTo, Bool.and_eq_true, beq_iff_eq, opOf_eq, u8_inj32] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, width8 _ h2, off_step h3, delta_step h4⟩

section
variable {p : PackedIrProg} {q : Nat} {x : UInt64} {im : UInt32}
theorem Slot.load (S : Slot p q x im) (ht : tagOf x = 25) (hw : memWidthOfU8 (byte1 x >>> 1) = .b8) :
    p.getSlot q = .fastWinLoad (byte1 x &&& 1) .b8 (byte2 x) (byte3 x) (Int16.ofUInt16 (half2 x)) (half3 x) := by
  rw [S.op (t := 25) (tag8.mp ht) (by decide), ← hw]; rfl
theorem Slot.store (S : Slot p q x im) (ht : tagOf x = 26) (hw : memWidthOfU8 (byte1 x >>> 1) = .b8) :
    p.getSlot q = .fastWinStoreReg (byte1 x &&& 1) .b8 (byte2 x) (byte3 x) (Int16.ofUInt16 (half2 x)) (half3 x) := by
  rw [S.op (t := 26) (tag8.mp ht) (by decide), ← hw]; rfl
end

section
variable {p : PackedIrProg} {L : ByteArray} {E : Env} {s : ByteArray} {pc : UInt32} {a b m : UInt64}

theorem pair_ok (h : At p L E s pc) (ea : a = slot s pc) (eb : b = slot s (pc + 1)) {ld : Bool} (ta : tagOf a = if ld then 25 else 26) (tb : tagOf b = if ld then 25 else 26)
    (hm : pair E pc a b ld = m) (h0 : m ≠ 0) : Fires p L E pc.toNat m (high E s pc a m) := by
  have S0 := h.slot0
  rw [← ea] at S0
  unfold pair at hm
  cases ld <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm ta tb <;> split at hm
  case false.isFalse | true.isFalse => exact absurd hm.symm h0
  · rename_i c
    words at c
    obtain ⟨hx, bb, b11, a11, s11, hn, hp⟩ := c
    subst hm
    have hn := h.le (k := 2) (by decide) hn
    have hp := plain_ok h.ok (m := 1) (by decide) hn hp
    have S1 := h.slot 1 (by decide) hn
    rw [← eb] at S1
    obtain ⟨o1, w, e1, e2⟩ := nextTo_spec hx
    have s0 := S0.store ta w
    have s1 := S1.store tb (o1 ▸ w)
    rw [bb, o1] at s1
    refine .macro h (hit_stores hn hp h.win s0 s1 (low_bit _).1 a11 s11 b11 e1 e2) (by one_of) (by simp only [srcOf_eq, opOf_eq, (low_bit _).2]; rfl) ?_
    show two (ShiftRight.shiftRight a (48 : UInt64)).toUInt32 0 = _
    rw [hi48_eq]
  · rename_i c
    words at c
    obtain ⟨hx, bb, n1, n2, a10, b10, b11, hn, hp⟩ := c
    subst hm
    have hn := h.le (k := 2) (by decide) hn
    have hp := plain_ok h.ok (m := 1) (by decide) hn hp
    have S1 := h.slot 1 (by decide) hn
    rw [← eb] at S1
    obtain ⟨o1, w, e1, e2⟩ := nextTo_spec hx
    have s0 := S0.load ta w
    have s1 := S1.load tb (o1 ▸ w)
    rw [bb, o1] at s1
    refine .macro h (hit_loads hn hp h.win s0 s1 (low_bit _).1 a10 b10 b11 n1 n2 e1 e2) (by one_of) (by simp only [dstOf_eq, opOf_eq, (low_bit _).2]; rfl) ?_
    show two (ShiftRight.shiftRight a (48 : UInt64)).toUInt32 0 = _
    rw [hi48_eq]

theorem ite_case {c : Bool} {x m : UInt64} (h : (if c then x else 0) = m) (h0 : m ≠ 0) : c = true ∧ x = m := by
  cases c
  · exact absurd h.symm h0
  · exact ⟨rfl, h⟩

theorem landing_nat {pc : UInt32} (h : pc.toNat < 2 ^ 27) (x : UInt64) : (target pc x).toNat = jumpTargetPc pc.toNat (Int16.ofUInt16 (half2 x)) ∧ (target pc x).toNat < 2 ^ 31 := by
  refine ⟨SlabCursor.jumpU32_eq h _, ?_⟩
  unfold target
  dsimp only
  split
  · decide
  · rename_i c
    have c := UInt32.not_le.mp c
    exact UInt32.lt_iff_toNat_lt.mp c

theorem flagBranch_ok (h : At p L E s pc) (ea : a = slot s pc) (eb : b = slot s (pc + 1)) (ta : byte0 a = 1 ∨ byte0 a = 2 ∨ byte0 a = 3 ∨ byte0 a = 4)
    (oa : byte1 a = 0 ∨ byte1 a = 1 ∨ byte1 a = 4 ∨ byte1 a = 5 ∨ byte1 a = 10) (hm : flagBranch E s pc a b = m) (h0 : m ≠ 0) : Fires p L E pc.toNat m (high E s pc a m) := by
  have S0 := h.slot0
  rw [← ea] at S0
  unfold flagBranch at hm
  dsimp only at hm
  obtain ⟨c, hm⟩ := ite_case hm h0
  have key : ∀ (w32 isImm : Bool), (if tagOf a ≤ 2 then (0 : UInt32) else 1) = (if w32 then 1 else 0) → (tagOf a &&& 1 == 1) = isImm → (if tagOf a ≤ 2 then (11 : UInt32) else 13) = (if w32 then 13 else 11) →
      p.getSlot pc.toNat = flagSrc w32 isImm (aluOpOfU8 (byte1 a)) (byte2 a) (if isImm then 0 else byte3 a) (if isImm then Int32.ofUInt32 (immOf s pc) else 0) → Fires p L E pc.toNat m (high E s pc a m) := by
    intro w32 isImm e1 e2 e3 s0
    rw [e2, e3] at c
    have er : (if isImm = true then (0 : UInt32) else srcOf a) = (if isImm then (0 : UInt8) else byte3 a).toUInt32 := by cases isImm <;> first | exact srcOf_eq a | rfl
    simp only [er, dstOf_eq] at c
    words at c
    obtain ⟨tb, db, i0, nc, d10, r11, hn, hp, k1, k2⟩ := c
    have hn := h.le (k := 2) (by decide) hn
    have hn' : pc.toNat + 2 ≤ p.numSlots := hn
    have hl := h.ok.lt
    have hp := plain_ok h.ok (m := 1) (by decide) hn hp
    have S1 : Slot p (pc.toNat + 1) (slot s (pc + 1)) (immOf s (pc + 1)) := h.slot 1 (by decide) hn
    rw [← eb] at S1
    have e1' : (pc + 1).toNat = pc.toNat + 1 := h.add (k := 1) (by decide)
    have e2' : (pc + 2).toNat = pc.toNat + 2 := h.add (k := 2) (by decide)
    obtain ⟨t1, t2⟩ := landing_nat (pc := pc + 1) (by omega) b
    have k1 := dead_nat h.ok t2 (Nat.lt_succ_of_lt d10) k1
    have k2 := dead_nat h.ok (by omega) (Nat.lt_succ_of_lt d10) k2
    rw [t1, e1'] at k1
    rw [e2'] at k2
    have tb' : byte0 b = 11 ∨ byte0 b = 12 ∨ byte0 b = 13 := by
      cases w32
      · exact .inl (tag8.mp tb)
      · exact .inr (.inr (tag8.mp tb))
    have hc := S1.cond tb'
    have s1 : p.getSlot (pc.toNat + 1) = if w32 then .jcc32Imm (jmpCondOfU8 (byte1 b)) (byte2 a) (Int16.ofUInt16 (half2 b)) 0 else
        .jcc64Imm (jmpCondOfU8 (byte1 b)) (byte2 a) (Int16.ofUInt16 (half2 b)) 0 := by
      cases w32
      · rw [S1.op (t := 11) (tag8.mp tb) (by decide), db, i0]; rfl
      · rw [S1.op (t := 13) (tag8.mp tb) (by decide), db, i0]; rfl
    refine .fused h (hit_flags (w32 := w32) (isImm := isImm) hn hp s0 s1 (by cases isImm <;> rfl) (flag_op oa) d10 r11 (fun e => ?_) k1 k2) (by one_of) ?_ ?_
    · rw [e] at hc
      rw [opOf_eq] at nc
      exact nc (by rw [← hc]; rfl)
    · rw [← hm, fused_code, S0.alu ta, flags_word, hc, e1, e2, er]
      simp only [opOf_eq, dstOf_eq, off16_eq]
      rfl
    · rw [e2]; cases isImm <;> rfl
  have t := tagOf_eq a
  rcases ta with e | e | e | e
  · rw [e] at t
    exact key false true (by rw [t]; rfl) (by rw [t]; rfl) (by rw [t]; rfl) (S0.op e (by decide))
  · rw [e] at t
    exact key false false (by rw [t]; rfl) (by rw [t]; rfl) (by rw [t]; rfl) (S0.op e (by decide))
  · rw [e] at t
    exact key true true (by rw [t]; rfl) (by rw [t]; rfl) (by rw [t]; rfl) (S0.op e (by decide))
  · rw [e] at t
    exact key true false (by rw [t]; rfl) (by rw [t]; rfl) (by rw [t]; rfl) (S0.op e (by decide))
end

end Trjitt.Ir.FlatOptimizer
