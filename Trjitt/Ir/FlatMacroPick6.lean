-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatMacroPick5

/-! # The comparison of 32 bytes -/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab Trjitt.Ir.IrOpView

theorem either_spec {a b x : UInt64} (h : either a b x = true) : BothOrders (byte2 a) (byte2 b) (byte2 x) (byte3 x) := by
  simpa only [either, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, dstOf_eq, srcOf_eq, u8_inj32] using h
theorem joins_spec {a b : UInt8} {x : UInt64} (h : joinsTo a.toUInt32 b.toUInt32 x = true) : BothOrders a b (byte2 x) (byte3 x) := by
  simpa only [joinsTo, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, dstOf_eq, srcOf_eq, u8_inj32] using h

theorem and_or_zero {x a b : UInt32} (h : x &&& (a ||| b) = 0) : x &&& a = 0 ∧ x &&& b = 0 := by
  have h := congrArg UInt32.toNat h
  rw [UInt32.toNat_and, UInt32.toNat_or, Nat.and_or_distrib_left] at h
  have h := Nat.or_eq_zero_iff.mp h
  exact ⟨UInt32.toNat_inj.mp (by rw [UInt32.toNat_and]; exact h.1), UInt32.toNat_inj.mp (by rw [UInt32.toNat_and]; exact h.2)⟩

theorem halves : ∀ x y : UInt8, ShiftRight.shiftRight x.toUInt32 (1 : UInt32) = 3 → ShiftRight.shiftRight y.toUInt32 (1 : UInt32) = 3 → x &&& 1 = y &&& 1 → x = y := by
  have k : ∀ x : UInt8, ShiftRight.shiftRight x.toUInt32 (1 : UInt32) = 3 → x = 6 ∨ x = 7 := SlabCursor.u8_all (by decide +kernel)
  intro x y hx hy
  rcases k x hx with rfl | rfl <;> rcases k y hy with rfl | rfl <;> decide

section
variable {p : PackedIrProg} {L : ByteArray} {E : Env} {s : ByteArray} {pc : UInt32} {a b m : UInt64}

/-- The low word covers sixteen slots and clears nothing. -/
def KeyWord (E : Env) (w : UInt64) : Prop := spanOf w = 16 ∧ clrOf E w = false

/-- Eight registers dead at one slot. -/
theorem dead8 (ok : EnvOk p L E) {q : UInt32} {r0 r1 r2 r3 r4 r5 r6 r7 : UInt8} (hq : q.toNat < 2 ^ 31)
    (h : liveAt E.L q &&& (bitR r0.toUInt32 ||| bitR r1.toUInt32 ||| bitR r2.toUInt32 ||| bitR r3.toUInt32 ||| bitR r4.toUInt32 ||| bitR r5.toUInt32 ||| bitR r6.toUInt32 ||| bitR r7.toUInt32) = 0)
    (h0 : r0.toNat < 10) (h1 : r1.toNat < 10) (h2 : r2.toNat < 10) (h3 : r3.toNat < 10) (h4 : r4.toNat < 10) (h5 : r5.toNat < 10) (h6 : r6.toNat < 10) (h7 : r7.toNat < 10) :
    isRegDeadAt L p.numSlots q.toNat r0 = true ∧ isRegDeadAt L p.numSlots q.toNat r1 = true ∧ isRegDeadAt L p.numSlots q.toNat r2 = true ∧ isRegDeadAt L p.numSlots q.toNat r3 = true ∧
    isRegDeadAt L p.numSlots q.toNat r4 = true ∧ isRegDeadAt L p.numSlots q.toNat r5 = true ∧ isRegDeadAt L p.numSlots q.toNat r6 = true ∧ isRegDeadAt L p.numSlots q.toNat r7 = true := by
  have d : ∀ {r : UInt8}, r.toNat < 10 → liveAt E.L q &&& bitR r.toUInt32 = 0 → isRegDeadAt L p.numSlots q.toNat r = true := fun {r} hr h =>
    dead_nat ok hq (Nat.lt_succ_of_lt hr) (by rw [dead, h]; rfl)
  obtain ⟨h, k7⟩ := and_or_zero h
  obtain ⟨h, k6⟩ := and_or_zero h
  obtain ⟨h, k5⟩ := and_or_zero h
  obtain ⟨h, k4⟩ := and_or_zero h
  obtain ⟨h, k3⟩ := and_or_zero h
  obtain ⟨h, k2⟩ := and_or_zero h
  obtain ⟨k0, k1⟩ := and_or_zero h
  exact ⟨d h0 k0, d h1 k1, d h2 k2, d h3 k3, d h4 k4, d h5 k5, d h6 k6, d h7 k7⟩

theorem key_ok (h : At p L E s pc) (ea : a = slot s pc) (eb : b = slot s (pc + 1)) (ta : tagOf a = 25) (tb : tagOf b = 25) (hm : key E s pc a b = m) (h0 : m ≠ 0) :
    m = 0xFF ∧ KeyWord E (macro_ 16 16 0 (opOf a &&& 1) (opOf b &&& 1) (if opOf (slot s (pc + 15)) == 4 then 1 else 0) 0) ∧ Fires p L E pc.toNat (macro_ 16 16 0 (opOf a &&& 1) (opOf b &&& 1) (if opOf (slot s (pc + 15)) == 4 then 1 else 0) 0)
      (two ((ShiftRight.shiftRight a (48 : UInt64)).toUInt32 ||| (ShiftLeft.shiftLeft (ShiftRight.shiftRight b (48 : UInt64)).toUInt32 (16 : UInt32))) (off16 (slot s (pc + 15)))) := by
  have S0 := h.slot0
  rw [← ea] at S0
  unfold key at hm
  dsimp only at hm
  split at hm
  · exact absurd hm.symm h0
  rename_i c
  replace c := nnb c
  words at c
  obtain ⟨kx0, hn, na1, sa1, ob3, one⟩ := c
  have hn := h.le (k := 16) (by decide) hn
  have hn' : pc.toNat + 16 ≤ p.numSlots := hn
  have hl := h.ok.lt
  obtain ⟨c, hm⟩ := ite_case hm h0
  refine ⟨hm.symm, ?_⟩
  simp only [dstOf_eq] at c
  words at c
  obtain ⟨ta1, na1b, sa1b, ta2, na2, sa2, ta3, na3, sa3, tb1, nb1, sb1, tb2, nb2, sb2, tb3, nb3, sb3, kx1, kx2, kx3, ko1, ko2, ko3, kj, ij, dj, e0, e1, j1, e2, j2, e3, j3, a11, b11, p01, p02, p03, p04, p05, p06, p07, p08, p09, p11, p12, p13, p14, p15, p16, p17, p18, p19, p21, p22, p23, p24, p25, p26, p27, p28, p29, p31, p32, p33, p34, p35, p36, p37, p38, p39, i1, i2, d1, d2⟩ := c
  have S1 : Slot p (pc.toNat + 1) (slot s (pc + 1)) (immOf s (pc + 1)) := h.slot 1 (by decide) (by show _ + 1 < _; omega)
  have S2 : Slot p (pc.toNat + 2) (slot s (pc + 2)) (immOf s (pc + 2)) := h.slot 2 (by decide) (by show _ + 2 < _; omega)
  have S3 : Slot p (pc.toNat + 3) (slot s (pc + 3)) (immOf s (pc + 3)) := h.slot 3 (by decide) (by show _ + 3 < _; omega)
  have S4 : Slot p (pc.toNat + 4) (slot s (pc + 4)) (immOf s (pc + 4)) := h.slot 4 (by decide) (by show _ + 4 < _; omega)
  have S5 : Slot p (pc.toNat + 5) (slot s (pc + 5)) (immOf s (pc + 5)) := h.slot 5 (by decide) (by show _ + 5 < _; omega)
  have S6 : Slot p (pc.toNat + 6) (slot s (pc + 6)) (immOf s (pc + 6)) := h.slot 6 (by decide) (by show _ + 6 < _; omega)
  have S7 : Slot p (pc.toNat + 7) (slot s (pc + 7)) (immOf s (pc + 7)) := h.slot 7 (by decide) (by show _ + 7 < _; omega)
  have S8 : Slot p (pc.toNat + 8) (slot s (pc + 8)) (immOf s (pc + 8)) := h.slot 8 (by decide) (by show _ + 8 < _; omega)
  have S9 : Slot p (pc.toNat + 9) (slot s (pc + 9)) (immOf s (pc + 9)) := h.slot 9 (by decide) (by show _ + 9 < _; omega)
  have S10 : Slot p (pc.toNat + 10) (slot s (pc + 10)) (immOf s (pc + 10)) := h.slot 10 (by decide) (by show _ + 10 < _; omega)
  have S11 : Slot p (pc.toNat + 11) (slot s (pc + 11)) (immOf s (pc + 11)) := h.slot 11 (by decide) (by show _ + 11 < _; omega)
  have S12 : Slot p (pc.toNat + 12) (slot s (pc + 12)) (immOf s (pc + 12)) := h.slot 12 (by decide) (by show _ + 12 < _; omega)
  have S13 : Slot p (pc.toNat + 13) (slot s (pc + 13)) (immOf s (pc + 13)) := h.slot 13 (by decide) (by show _ + 13 < _; omega)
  have S14 : Slot p (pc.toNat + 14) (slot s (pc + 14)) (immOf s (pc + 14)) := h.slot 14 (by decide) (by show _ + 14 < _; omega)
  have S15 : Slot p (pc.toNat + 15) (slot s (pc + 15)) (immOf s (pc + 15)) := h.slot 15 (by decide) (by show _ + 15 < _; omega)
  rw [← eb] at S1
  have hb8 : memWidthOfU8 (byte1 b >>> 1) = .b8 := (nextTo_spec nb1).2.1
  obtain ⟨u1, wa, f1, g1⟩ := nextTo_spec na1b
  obtain ⟨u2, wa2, f2, g2⟩ := nextTo_spec na2
  obtain ⟨u3, wa3, f3, g3⟩ := nextTo_spec na3
  obtain ⟨v1, wb, f4, g4⟩ := nextTo_spec nb1
  obtain ⟨v2, wb2, f5, g5⟩ := nextTo_spec nb2
  obtain ⟨v3, wb3, f6, g6⟩ := nextTo_spec nb3
  have s0 := S0.load ta wa
  have s1 := S1.load tb wb
  have s2 : p.getSlot (pc.toNat + 2) = .alu64Reg .xor (byte2 (slot s (pc + 2))) (byte3 (slot s (pc + 2))) := S2.key kx0 (by decide)
  have s3 := S3.load ta1 (by rw [u1]; exact wa)
  rw [u1, sa1b] at s3
  have s4 := S4.load tb1 (by rw [v1]; exact wb)
  rw [v1, sb1] at s4
  have s5 : p.getSlot (pc.toNat + 5) = .alu64Reg .xor (byte2 (slot s (pc + 5))) (byte3 (slot s (pc + 5))) := S5.key kx1 (by decide)
  have s6 : p.getSlot (pc.toNat + 6) = .alu64Reg .or (byte2 (slot s (pc + 6))) (byte3 (slot s (pc + 6))) := S6.key ko1 (by decide)
  have s7 := S7.load ta2 (by rw [u2, u1]; exact wa)
  rw [u2, u1, sa2, sa1b] at s7
  have s8 := S8.load tb2 (by rw [v2, v1]; exact wb)
  rw [v2, v1, sb2, sb1] at s8
  have s9 : p.getSlot (pc.toNat + 9) = .alu64Reg .xor (byte2 (slot s (pc + 9))) (byte3 (slot s (pc + 9))) := S9.key kx2 (by decide)
  have s10 : p.getSlot (pc.toNat + 10) = .alu64Reg .or (byte2 (slot s (pc + 10))) (byte3 (slot s (pc + 10))) := S10.key ko2 (by decide)
  have s11 := S11.load ta3 (by rw [u3, u2, u1]; exact wa)
  rw [u3, u2, u1, sa3, sa2, sa1b] at s11
  have s12 := S12.load tb3 (by rw [v3, v2, v1]; exact wb)
  rw [v3, v2, v1, sb3, sb2, sb1] at s12
  have s13 : p.getSlot (pc.toNat + 13) = .alu64Reg .xor (byte2 (slot s (pc + 13))) (byte3 (slot s (pc + 13))) := S13.key kx3 (by decide)
  have s14 : p.getSlot (pc.toNat + 14) = .alu64Reg .or (byte2 (slot s (pc + 14))) (byte3 (slot s (pc + 14))) := S14.key ko3 (by decide)
  have hc : jmpCondOfU8 (byte1 (slot s (pc + 15))) = .eq ∨ jmpCondOfU8 (byte1 (slot s (pc + 15))) = .ne := by
    rcases kj with kj | kj <;> rw [(key_split kj).2] <;> first | exact .inl rfl | exact .inr rfl
  have s15 : p.getSlot (pc.toNat + 15) = .jcc64Imm (jmpCondOfU8 (byte1 (slot s (pc + 15)))) (byte2 (slot s (pc + 15))) (Int16.ofUInt16 (half2 (slot s (pc + 15)))) 0 := by
    rw [S15.op (t := 11) (by rcases kj with kj | kj <;> exact (key_split kj).1) (by decide), ij]; rfl
  rw [dj] at s15
  have e15 : (pc + 15).toNat = pc.toNat + 15 := h.add (k := 15) (by decide)
  have e16 : (pc + 16).toNat = pc.toNat + 16 := h.add (k := 16) (by decide)
  obtain ⟨t1, t2⟩ := landing_nat (pc := pc + 15) (by omega) (slot s (pc + 15))
  have et : target (pc + 15) (slot s (pc + 15)) = if pc + 16 + offOf (slot s (pc + 15)) ≥ 0x80000000 then 0 else pc + 16 + offOf (slot s (pc + 15)) := by
    unfold target; dsimp only; rw [show pc + 15 + 1 = pc + 16 by rw [UInt32.add_assoc]; rfl]
  rw [← et] at d1
  have regs := fun (q : UInt32) hq hd => dead8 h.ok (q := q) hq hd p08 p09 p18 p19 p28 p29 p38 p39
  have k1 := regs _ t2 d1
  have k2 := regs _ (by omega) d2
  rw [t1, e15, show jumpTargetPc (pc.toNat + 15) (Int16.ofUInt16 (half2 (slot s (pc + 15)))) = ((pc.toNat : Int) + 16 + (Int16.ofUInt16 (half2 (slot s (pc + 15)))).toInt).toNat by unfold jumpTargetPc; omega] at k1
  rw [e16] at k2
  have or0 := either_spec e0
  have or1 := either_spec e1
  have or2 := either_spec e2
  have or3 := either_spec e3
  have jo1 := joins_spec j1
  have jo2 := joins_spec j2
  have jo3 := joins_spec j3
  have ws : byte1 a &&& 1 ≠ byte1 b &&& 1 := by
    intro e
    apply one
    rw [opOf_eq, opOf_eq]
    have k1 : ShiftRight.shiftRight (byte1 a).toUInt32 (1 : UInt32) = 3 := by
      simp only [nextTo, Bool.and_eq_true, beq_iff_eq, opOf_eq] at na1b; exact na1b.1.1.2
    have k2 : ShiftRight.shiftRight (byte1 b).toUInt32 (1 : UInt32) = 3 := by rw [← opOf_eq]; exact ob3
    exact congrArg _ (halves _ _ k2 k1 e.symm)
  obtain ⟨r, h1, h2, h3, h4⟩ := hit_key (fl := scanProgFlags p) (m := exitMask p) (live := L) hn (plain15 h.ok hn i1 i2) h.win s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15
    (low_bit _).1 (low_bit _).1 ws hc ⟨or0, or1, jo1, or2, jo2, or3, jo3⟩ ⟨f1, by omega, by omega⟩ ⟨f4, by omega, by omega⟩ ⟨g1, by omega, by omega, g4, by omega, by omega⟩ ⟨a11, b11⟩
    ⟨p08, p09, p18, p19, p28, p29, p38, p39⟩
    ⟨⟨p01, p02⟩, ⟨p03, p04, fun e => p05 e.symm⟩, ⟨p11, p12, p16⟩, ⟨p13, p14, p17, fun e => p15 e.symm⟩, ⟨p21, p22, p26⟩, ⟨p23, p24, p27, fun e => p25 e.symm⟩,
      ⟨p31, p32, p36⟩, ⟨p33, p34, p37, fun e => p35 e.symm⟩⟩ k1 k2
  have ew : macro_ 16 16 0 (opOf a &&& 1) (opOf b &&& 1) (if opOf (slot s (pc + 15)) == 4 then 1 else 0) 0 =
      macro_ MacroKind.pubkeyEqBranch.toU8.toUInt32 (16 : UInt8).toUInt32 ((0 &&& (0x0F : UInt8)) ||| ((0 &&& (0x0F : UInt8)) <<< (4 : UInt8))).toUInt32 (byte1 a &&& 1).toUInt32 (byte1 b &&& 1).toUInt32
        (if jmpCondOfU8 (byte1 (slot s (pc + 15))) == .ne then (1 : UInt8) else 0).toUInt32 (0 : UInt8).toUInt32 := by
    have : (if opOf (slot s (pc + 15)) == 4 then (1 : UInt32) else 0) = (if jmpCondOfU8 (byte1 (slot s (pc + 15))) == .ne then (1 : UInt8) else 0).toUInt32 := by
      rw [opOf_eq]; rcases kj with kj | kj <;> rw [(key_split kj).2] <;> rfl
    rw [this, opOf_eq, opOf_eq, (low_bit _).2, (low_bit _).2]; rfl
  have cc := macro_code .pubkeyEqBranch 16 0 0 (byte1 a &&& 1) (byte1 b &&& 1) (if jmpCondOfU8 (byte1 (slot s (pc + 15))) == .ne then 1 else 0) 0
    ((half3 a).toUInt32 ||| ((half3 b).toUInt32 <<< 16)) (half2 (slot s (pc + 15))).toUInt32
  have kw : KeyWord E (macro_ 16 16 0 (opOf a &&& 1) (opOf b &&& 1) (if opOf (slot s (pc + 15)) == 4 then 1 else 0) 0) := by
    rw [ew]
    constructor
    · unfold spanOf
      rw [show tagOf _ = 29 from (congrArg tagOf (congrArg Prod.fst cc).symm).trans (by rw [tagOf_eq, byte0_macro]; rfl),
        show dstOf _ = 16 from (congrArg dstOf (congrArg Prod.fst cc).symm).trans (by rw [dstOf_eq, byte2_macro]; rfl)]; rfl
    · unfold clrOf
      rw [show opOf _ = 16 from (congrArg opOf (congrArg Prod.fst cc).symm).trans (by rw [opOf_eq, byte1_macro]; rfl)]
      simp
  refine ⟨kw, r, .of _ rfl r (by simp only [h1, true_or, or_true]), ?_, ?_, ?_, .inr (by rw [h3]; exact plain15_safe h.ok hn i1 i2)⟩
  · rw [h2, hi48_eq, hi48_eq, off16_eq, ew]; exact cc
  · rw [h3, kw.1]; rfl
  · rw [h4, kw.2]
end

end Trjitt.Ir.FlatOptimizer
