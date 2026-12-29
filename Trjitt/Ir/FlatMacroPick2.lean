-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatMacroPick1

/-! # The matcher of rotations, and what starts with a copy and goes on with a constant -/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab Trjitt.Ir.IrOpView

theorem sum_int {i j b : UInt32} (h1 : between i 1 (b - 1) = true) (h2 : between j 1 (b - 1) = true) (h : i + j = b) (hb : b.toNat = 32 ∨ b.toNat = 64) :
    (1 ≤ (Int32.ofUInt32 i).toInt ∧ (Int32.ofUInt32 i).toInt < b.toNat) ∧ (1 ≤ (Int32.ofUInt32 j).toInt ∧ (Int32.ofUInt32 j).toInt < b.toNat) ∧
    (Int32.ofUInt32 i).toInt + (Int32.ofUInt32 j).toInt = b.toNat ∧ (Int32.ofUInt32 i).toInt.toNat.toUInt32 = i ∧ (Int32.ofUInt32 j).toInt.toNat.toUInt32 = j := by
  have e : (b - 1).toNat = b.toNat - 1 := by
    rw [UInt32.toNat_sub]; have : (1 : UInt32).toNat = 1 := rfl; omega
  have a1 := between_int h1 (by omega)
  have a2 := between_int h2 (by omega)
  have b1 := between_nat h1 (by decide) (by show 1 ≤ _; omega)
  have b2 := between_nat h2 (by decide) (by show 1 ≤ _; omega)
  have h := congrArg UInt32.toNat h
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)] at h
  refine ⟨⟨a1.1, by omega⟩, ⟨a2.1, by omega⟩, ?_, a1.2.2, a2.2.2⟩
  rw [int32_nat (by omega), int32_nat (by omega)]; omega

theorem less {x : UInt32} {k n : UInt32} (h : x - k = n) : x = n + k := by rw [← h]; simp

section
variable {p : PackedIrProg} {L : ByteArray} {E : Env} {s : ByteArray} {pc : UInt32} {a b m : UInt64}

theorem rot64_ok (h : At p L E s pc) (ea : a = slot s pc) (eb : b = slot s (pc + 1)) (hm : rot E s pc a b 0 = m) (h0 : m ≠ 0) :
    Fires p L E pc.toNat m (high E s pc a m) := by
  have mv : ∀ {q : Nat} {x : UInt64} {i : UInt32}, Slot p q x i → (keyOf x == 0x0B02 || ((0 : UInt32) == 2 && keyOf x == 0x0B04)) = true →
      p.getSlot q = .alu64Reg .mov (byte2 x) (byte3 x) := fun {q x i} S h => S.key (k := 0x0B02) (by simpa using h) (by decide)
  unfold rot at hm
  dsimp only at hm
  split at hm
  · exact absurd hm.symm h0
  rename_i c
  replace c := nnb c
  simp only [Bool.and_eq_true] at c
  obtain ⟨⟨⟨ma, kb⟩, db⟩, t10⟩ := c
  words at kb
  words at db
  words at t10
  have S0 := h.slot0
  rw [← ea] at S0
  have s0 := mv S0 ma
  have q1 : ((0x0601 : UInt32) == 0x0601) = true := rfl
  have q2 : ((0x0701 : UInt32) == 0x0601) = false := rfl
  rcases kb with kb | kb <;> rw [kb] at hm <;> simp only [show ((0 : UInt32) == 0) = true from rfl, q1, q2, Bool.false_eq_true, ↓reduceIte] at hm
  · have o1 : opOf (slot s (pc + 1)) = 6 := by rw [← eb, opOf_eq, (key_split (less kb)).2]; rfl
    split at hm
    · rename_i mc
      split at hm
      case isFalse => exact absurd hm.symm h0
      rename_i c
      words at c
      obtain ⟨hn, hp, sc, r11, c10, kd, dd, kf, df, sf, n1, n2, i1, i2, i3, hd⟩ := c
      subst hm
      have hn := h.le (k := 5) (by decide) hn
      have hn' : pc.toNat + 5 ≤ p.numSlots := hn
      have hp := plain_ok h.ok (m := 4) (by decide) hn hp
      have S1 := h.slot 1 (by decide) (by show _ + 1 < _; omega)
      rw [← eb] at S1
      have S2 := h.slot 2 (by decide) (by show _ + 2 < _; omega)
      have S3 := h.slot 3 (by decide) (by show _ + 3 < _; omega)
      have S4 := h.slot 4 (by decide) (by show _ + 4 < _; omega)
      have s2 := mv S2 mc
      rw [sc] at s2
      obtain ⟨j1, j2, j3, j4, j5⟩ := sum_int (b := 64) i1 i2 i3 (by decide)
      have e5 := h.add (k := 5) (by decide)
      have hd := dead_nat h.ok (by rw [e5]; have := h.ok.lt; have : (5 : UInt32).toNat = 5 := rfl; omega) (Nat.lt_succ_of_lt t10) hd
      rw [e5] at hd
      have s1 : p.getSlot (pc.toNat + 1) = .alu64Imm .lsh (byte2 b) (Int32.ofUInt32 (immOf s (pc + 1))) := S1.key (less kb) (by decide)
      have s3 : p.getSlot (pc.toNat + 3) = .alu64Imm .rsh (byte2 (slot s (pc + 3))) (Int32.ofUInt32 (immOf s (pc + 3))) := S3.key (less kd) (by decide)
      rw [db] at s1
      rw [dd] at s3
      have hh : highBy E s pc a 0 5 = two (Int.toNat (Int32.ofUInt32 (immOf s (pc + 1))).toInt).toUInt32 0 := by
        show two (if opOf (slot s (pc + 1)) == 6 then immOf s (pc + 1) else immOf s (pc + 5 - 2)) 0 = _
        rw [j4, o1]; rfl
      rcases kf with kf | kf
      · have s4 : p.getSlot (pc.toNat + 4) = .alu64Reg .or (byte2 (slot s (pc + 4))) (byte3 (slot s (pc + 4))) := S4.key (less kf) (by decide)
        rw [df, sf] at s4
        exact .macro h (hit_rot64out hn hp s0 s1 s2 s3 s4 c10 r11 t10 n1 n2 (.inl ⟨rfl, rfl⟩) (.inl rfl) j1 j2 j3 hd) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) hh
      · have s4 : p.getSlot (pc.toNat + 4) = .alu64Reg .xor (byte2 (slot s (pc + 4))) (byte3 (slot s (pc + 4))) := S4.key (less kf) (by decide)
        rw [df, sf] at s4
        exact .macro h (hit_rot64out hn hp s0 s1 s2 s3 s4 c10 r11 t10 n1 n2 (.inl ⟨rfl, rfl⟩) (.inr rfl) j1 j2 j3 hd) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) hh
    · skip
      split at hm
      case isFalse => exact absurd hm.symm h0
      rename_i c
      words at c
      obtain ⟨hn, hp, kd, dd, r10, kf, df, sf, n1, i1, i2, i3, hd⟩ := c
      subst hm
      have hn := h.le (k := 4) (by decide) hn
      have hn' : pc.toNat + 4 ≤ p.numSlots := hn
      have hp := plain_ok h.ok (m := 3) (by decide) hn hp
      have S1 := h.slot 1 (by decide) (by show _ + 1 < _; omega)
      rw [← eb] at S1
      have S2 := h.slot 2 (by decide) (by show _ + 2 < _; omega)
      have S3 := h.slot 3 (by decide) (by show _ + 3 < _; omega)
      obtain ⟨j1, j2, j3, j4, j5⟩ := sum_int (b := 64) i1 i2 i3 (by decide)
      have e5 := h.add (k := 4) (by decide)
      have hd := dead_nat h.ok (by rw [e5]; have := h.ok.lt; have : (4 : UInt32).toNat = 4 := rfl; omega) (Nat.lt_succ_of_lt t10) hd
      rw [e5] at hd
      have s1 : p.getSlot (pc.toNat + 1) = .alu64Imm .lsh (byte2 b) (Int32.ofUInt32 (immOf s (pc + 1))) := S1.key (less kb) (by decide)
      have s2 : p.getSlot (pc.toNat + 2) = .alu64Imm .rsh (byte2 (slot s (pc + 2))) (Int32.ofUInt32 (immOf s (pc + 2))) := S2.key (less kd) (by decide)
      rw [db] at s1
      rw [dd] at s2
      have hh : highBy E s pc a 0 4 = two (Int.toNat (Int32.ofUInt32 (immOf s (pc + 1))).toInt).toUInt32 0 := by
        show two (if opOf (slot s (pc + 1)) == 6 then immOf s (pc + 1) else immOf s (pc + 4 - 2)) 0 = _
        rw [j4, o1]; rfl
      rcases kf with kf | kf
      · have s3 : p.getSlot (pc.toNat + 3) = .alu64Reg .or (byte2 (slot s (pc + 3))) (byte3 (slot s (pc + 3))) := S3.key (less kf) (by decide)
        rw [df, sf] at s3
        exact .macro h (hit_rot64in hn hp s0 s1 s2 s3 r10 t10 n1 (.inl ⟨rfl, rfl⟩) (.inl rfl) j1 j2 j3 hd) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) hh
      · have s3 : p.getSlot (pc.toNat + 3) = .alu64Reg .xor (byte2 (slot s (pc + 3))) (byte3 (slot s (pc + 3))) := S3.key (less kf) (by decide)
        rw [df, sf] at s3
        exact .macro h (hit_rot64in hn hp s0 s1 s2 s3 r10 t10 n1 (.inl ⟨rfl, rfl⟩) (.inr rfl) j1 j2 j3 hd) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) hh
  · have o1 : opOf (slot s (pc + 1)) = 7 := by rw [← eb, opOf_eq, (key_split (less kb)).2]; rfl
    split at hm
    · rename_i mc
      split at hm
      case isFalse => exact absurd hm.symm h0
      rename_i c
      words at c
      obtain ⟨hn, hp, sc, r11, c10, kd, dd, kf, df, sf, n1, n2, i1, i2, i3, hd⟩ := c
      subst hm
      have hn := h.le (k := 5) (by decide) hn
      have hn' : pc.toNat + 5 ≤ p.numSlots := hn
      have hp := plain_ok h.ok (m := 4) (by decide) hn hp
      have S1 := h.slot 1 (by decide) (by show _ + 1 < _; omega)
      rw [← eb] at S1
      have S2 := h.slot 2 (by decide) (by show _ + 2 < _; omega)
      have S3 := h.slot 3 (by decide) (by show _ + 3 < _; omega)
      have S4 := h.slot 4 (by decide) (by show _ + 4 < _; omega)
      have s2 := mv S2 mc
      rw [sc] at s2
      obtain ⟨j1, j2, j3, j4, j5⟩ := sum_int (b := 64) i1 i2 i3 (by decide)
      have e5 := h.add (k := 5) (by decide)
      have hd := dead_nat h.ok (by rw [e5]; have := h.ok.lt; have : (5 : UInt32).toNat = 5 := rfl; omega) (Nat.lt_succ_of_lt t10) hd
      rw [e5] at hd
      have s1 : p.getSlot (pc.toNat + 1) = .alu64Imm .rsh (byte2 b) (Int32.ofUInt32 (immOf s (pc + 1))) := S1.key (less kb) (by decide)
      have s3 : p.getSlot (pc.toNat + 3) = .alu64Imm .lsh (byte2 (slot s (pc + 3))) (Int32.ofUInt32 (immOf s (pc + 3))) := S3.key (less kd) (by decide)
      rw [db] at s1
      rw [dd] at s3
      have hh : highBy E s pc a 0 5 = two (Int.toNat (Int32.ofUInt32 (immOf s (pc + 3))).toInt).toUInt32 0 := by
        show two (if opOf (slot s (pc + 1)) == 6 then immOf s (pc + 1) else immOf s (pc + 5 - 2)) 0 = _
        rw [j5, o1, back (a := 5) (b := 2) (c := 3) rfl]; rfl
      rcases kf with kf | kf
      · have s4 : p.getSlot (pc.toNat + 4) = .alu64Reg .or (byte2 (slot s (pc + 4))) (byte3 (slot s (pc + 4))) := S4.key (less kf) (by decide)
        rw [df, sf] at s4
        exact .macro h (hit_rot64out hn hp s0 s1 s2 s3 s4 c10 r11 t10 n1 n2 (.inr ⟨rfl, rfl⟩) (.inl rfl) j1 j2 j3 hd) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) hh
      · have s4 : p.getSlot (pc.toNat + 4) = .alu64Reg .xor (byte2 (slot s (pc + 4))) (byte3 (slot s (pc + 4))) := S4.key (less kf) (by decide)
        rw [df, sf] at s4
        exact .macro h (hit_rot64out hn hp s0 s1 s2 s3 s4 c10 r11 t10 n1 n2 (.inr ⟨rfl, rfl⟩) (.inr rfl) j1 j2 j3 hd) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) hh
    · skip
      split at hm
      case isFalse => exact absurd hm.symm h0
      rename_i c
      words at c
      obtain ⟨hn, hp, kd, dd, r10, kf, df, sf, n1, i1, i2, i3, hd⟩ := c
      subst hm
      have hn := h.le (k := 4) (by decide) hn
      have hn' : pc.toNat + 4 ≤ p.numSlots := hn
      have hp := plain_ok h.ok (m := 3) (by decide) hn hp
      have S1 := h.slot 1 (by decide) (by show _ + 1 < _; omega)
      rw [← eb] at S1
      have S2 := h.slot 2 (by decide) (by show _ + 2 < _; omega)
      have S3 := h.slot 3 (by decide) (by show _ + 3 < _; omega)
      obtain ⟨j1, j2, j3, j4, j5⟩ := sum_int (b := 64) i1 i2 i3 (by decide)
      have e5 := h.add (k := 4) (by decide)
      have hd := dead_nat h.ok (by rw [e5]; have := h.ok.lt; have : (4 : UInt32).toNat = 4 := rfl; omega) (Nat.lt_succ_of_lt t10) hd
      rw [e5] at hd
      have s1 : p.getSlot (pc.toNat + 1) = .alu64Imm .rsh (byte2 b) (Int32.ofUInt32 (immOf s (pc + 1))) := S1.key (less kb) (by decide)
      have s2 : p.getSlot (pc.toNat + 2) = .alu64Imm .lsh (byte2 (slot s (pc + 2))) (Int32.ofUInt32 (immOf s (pc + 2))) := S2.key (less kd) (by decide)
      rw [db] at s1
      rw [dd] at s2
      have hh : highBy E s pc a 0 4 = two (Int.toNat (Int32.ofUInt32 (immOf s (pc + 2))).toInt).toUInt32 0 := by
        show two (if opOf (slot s (pc + 1)) == 6 then immOf s (pc + 1) else immOf s (pc + 4 - 2)) 0 = _
        rw [j5, o1, back (a := 4) (b := 2) (c := 2) rfl]; rfl
      rcases kf with kf | kf
      · have s3 : p.getSlot (pc.toNat + 3) = .alu64Reg .or (byte2 (slot s (pc + 3))) (byte3 (slot s (pc + 3))) := S3.key (less kf) (by decide)
        rw [df, sf] at s3
        exact .macro h (hit_rot64in hn hp s0 s1 s2 s3 r10 t10 n1 (.inr ⟨rfl, rfl⟩) (.inl rfl) j1 j2 j3 hd) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) hh
      · have s3 : p.getSlot (pc.toNat + 3) = .alu64Reg .xor (byte2 (slot s (pc + 3))) (byte3 (slot s (pc + 3))) := S3.key (less kf) (by decide)
        rw [df, sf] at s3
        exact .macro h (hit_rot64in hn hp s0 s1 s2 s3 r10 t10 n1 (.inr ⟨rfl, rfl⟩) (.inr rfl) j1 j2 j3 hd) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) hh

theorem rot32_ok (h : At p L E s pc) (ea : a = slot s pc) (eb : b = slot s (pc + 1)) (hm : rot E s pc a b 2 = m) (h0 : m ≠ 0) :
    Fires p L E pc.toNat m (high E s pc a m) := by
  have mv : ∀ {q : Nat} {x : UInt64} {i : UInt32}, Slot p q x i → (keyOf x == 0x0B02 || ((2 : UInt32) == 2 && keyOf x == 0x0B04)) = true →
      p.getSlot q = .alu64Reg .mov (byte2 x) (byte3 x) ∨ p.getSlot q = .alu32Reg .mov (byte2 x) (byte3 x) := fun {q x i} S h => by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        exact h.imp (fun h => S.key (k := 0x0B02) h (by decide)) fun h => S.key (k := 0x0B04) h.2 (by decide)
  unfold rot at hm
  dsimp only at hm
  split at hm
  · exact absurd hm.symm h0
  rename_i c
  replace c := nnb c
  simp only [Bool.and_eq_true] at c
  obtain ⟨⟨⟨ma, kb⟩, db⟩, t10⟩ := c
  words at kb
  words at db
  words at t10
  have S0 := h.slot0
  rw [← ea] at S0
  have s0 := mv S0 ma
  have q1 : ((0x0601 : UInt32) == 0x0601) = true := rfl
  have q2 : ((0x0701 : UInt32) == 0x0601) = false := rfl
  rcases kb with kb | kb <;> rw [kb] at hm <;> simp only [show ((2 : UInt32) == 0) = false from rfl, q1, q2, Bool.false_eq_true, ↓reduceIte] at hm
  · have o1 : opOf (slot s (pc + 1)) = 6 := by rw [← eb, opOf_eq, (key_split (less kb)).2]; rfl
    split at hm
    · rename_i mc
      split at hm
      case isFalse => exact absurd hm.symm h0
      rename_i c
      words at c
      obtain ⟨hn, hp, sc, r11, c10, kd, dd, kf, df, sf, n1, n2, i1, i2, i3, hd⟩ := c
      subst hm
      have hn := h.le (k := 5) (by decide) hn
      have hn' : pc.toNat + 5 ≤ p.numSlots := hn
      have hp := plain_ok h.ok (m := 4) (by decide) hn hp
      have S1 := h.slot 1 (by decide) (by show _ + 1 < _; omega)
      rw [← eb] at S1
      have S2 := h.slot 2 (by decide) (by show _ + 2 < _; omega)
      have S3 := h.slot 3 (by decide) (by show _ + 3 < _; omega)
      have S4 := h.slot 4 (by decide) (by show _ + 4 < _; omega)
      have s2 := mv S2 mc
      rw [sc] at s2
      obtain ⟨j1, j2, j3, j4, j5⟩ := sum_int (b := 32) i1 i2 i3 (by decide)
      have e5 := h.add (k := 5) (by decide)
      have hd := dead_nat h.ok (by rw [e5]; have := h.ok.lt; have : (5 : UInt32).toNat = 5 := rfl; omega) (Nat.lt_succ_of_lt t10) hd
      rw [e5] at hd
      have s1 : p.getSlot (pc.toNat + 1) = .alu32Imm .lsh (byte2 b) (Int32.ofUInt32 (immOf s (pc + 1))) := S1.key (less kb) (by decide)
      have s3 : p.getSlot (pc.toNat + 3) = .alu32Imm .rsh (byte2 (slot s (pc + 3))) (Int32.ofUInt32 (immOf s (pc + 3))) := S3.key (less kd) (by decide)
      rw [db] at s1
      rw [dd] at s3
      have hh : highBy E s pc a 1 5 = two (Int.toNat (Int32.ofUInt32 (immOf s (pc + 1))).toInt).toUInt32 0 := by
        show two (if opOf (slot s (pc + 1)) == 6 then immOf s (pc + 1) else immOf s (pc + 5 - 2)) 0 = _
        rw [j4, o1]; rfl
      rcases kf with kf | kf
      · have s4 : p.getSlot (pc.toNat + 4) = .alu32Reg .or (byte2 (slot s (pc + 4))) (byte3 (slot s (pc + 4))) := S4.key (less kf) (by decide)
        rw [df, sf] at s4
        exact .macro h (hit_rot32out hn hp s0 s1 s2 s3 s4 c10 r11 t10 n1 n2 (.inl ⟨rfl, rfl⟩) (.inl rfl) j1 j2 j3 hd) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) hh
      · have s4 : p.getSlot (pc.toNat + 4) = .alu32Reg .xor (byte2 (slot s (pc + 4))) (byte3 (slot s (pc + 4))) := S4.key (less kf) (by decide)
        rw [df, sf] at s4
        exact .macro h (hit_rot32out hn hp s0 s1 s2 s3 s4 c10 r11 t10 n1 n2 (.inl ⟨rfl, rfl⟩) (.inr rfl) j1 j2 j3 hd) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) hh
    · skip
      split at hm
      case isFalse => exact absurd hm.symm h0
      rename_i c
      words at c
      obtain ⟨hn, hp, kd, dd, r10, kf, df, sf, n1, i1, i2, i3, hd⟩ := c
      subst hm
      have hn := h.le (k := 4) (by decide) hn
      have hn' : pc.toNat + 4 ≤ p.numSlots := hn
      have hp := plain_ok h.ok (m := 3) (by decide) hn hp
      have S1 := h.slot 1 (by decide) (by show _ + 1 < _; omega)
      rw [← eb] at S1
      have S2 := h.slot 2 (by decide) (by show _ + 2 < _; omega)
      have S3 := h.slot 3 (by decide) (by show _ + 3 < _; omega)
      obtain ⟨j1, j2, j3, j4, j5⟩ := sum_int (b := 32) i1 i2 i3 (by decide)
      have e5 := h.add (k := 4) (by decide)
      have hd := dead_nat h.ok (by rw [e5]; have := h.ok.lt; have : (4 : UInt32).toNat = 4 := rfl; omega) (Nat.lt_succ_of_lt t10) hd
      rw [e5] at hd
      have s1 : p.getSlot (pc.toNat + 1) = .alu32Imm .lsh (byte2 b) (Int32.ofUInt32 (immOf s (pc + 1))) := S1.key (less kb) (by decide)
      have s2 : p.getSlot (pc.toNat + 2) = .alu32Imm .rsh (byte2 (slot s (pc + 2))) (Int32.ofUInt32 (immOf s (pc + 2))) := S2.key (less kd) (by decide)
      rw [db] at s1
      rw [dd] at s2
      have hh : highBy E s pc a 1 4 = two (Int.toNat (Int32.ofUInt32 (immOf s (pc + 1))).toInt).toUInt32 0 := by
        show two (if opOf (slot s (pc + 1)) == 6 then immOf s (pc + 1) else immOf s (pc + 4 - 2)) 0 = _
        rw [j4, o1]; rfl
      rcases kf with kf | kf
      · have s3 : p.getSlot (pc.toNat + 3) = .alu32Reg .or (byte2 (slot s (pc + 3))) (byte3 (slot s (pc + 3))) := S3.key (less kf) (by decide)
        rw [df, sf] at s3
        exact .macro h (hit_rot32in hn hp s0 s1 s2 s3 r10 t10 n1 (.inl ⟨rfl, rfl⟩) (.inl rfl) j1 j2 j3 hd) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) hh
      · have s3 : p.getSlot (pc.toNat + 3) = .alu32Reg .xor (byte2 (slot s (pc + 3))) (byte3 (slot s (pc + 3))) := S3.key (less kf) (by decide)
        rw [df, sf] at s3
        exact .macro h (hit_rot32in hn hp s0 s1 s2 s3 r10 t10 n1 (.inl ⟨rfl, rfl⟩) (.inr rfl) j1 j2 j3 hd) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) hh
  · have o1 : opOf (slot s (pc + 1)) = 7 := by rw [← eb, opOf_eq, (key_split (less kb)).2]; rfl
    split at hm
    · rename_i mc
      split at hm
      case isFalse => exact absurd hm.symm h0
      rename_i c
      words at c
      obtain ⟨hn, hp, sc, r11, c10, kd, dd, kf, df, sf, n1, n2, i1, i2, i3, hd⟩ := c
      subst hm
      have hn := h.le (k := 5) (by decide) hn
      have hn' : pc.toNat + 5 ≤ p.numSlots := hn
      have hp := plain_ok h.ok (m := 4) (by decide) hn hp
      have S1 := h.slot 1 (by decide) (by show _ + 1 < _; omega)
      rw [← eb] at S1
      have S2 := h.slot 2 (by decide) (by show _ + 2 < _; omega)
      have S3 := h.slot 3 (by decide) (by show _ + 3 < _; omega)
      have S4 := h.slot 4 (by decide) (by show _ + 4 < _; omega)
      have s2 := mv S2 mc
      rw [sc] at s2
      obtain ⟨j1, j2, j3, j4, j5⟩ := sum_int (b := 32) i1 i2 i3 (by decide)
      have e5 := h.add (k := 5) (by decide)
      have hd := dead_nat h.ok (by rw [e5]; have := h.ok.lt; have : (5 : UInt32).toNat = 5 := rfl; omega) (Nat.lt_succ_of_lt t10) hd
      rw [e5] at hd
      have s1 : p.getSlot (pc.toNat + 1) = .alu32Imm .rsh (byte2 b) (Int32.ofUInt32 (immOf s (pc + 1))) := S1.key (less kb) (by decide)
      have s3 : p.getSlot (pc.toNat + 3) = .alu32Imm .lsh (byte2 (slot s (pc + 3))) (Int32.ofUInt32 (immOf s (pc + 3))) := S3.key (less kd) (by decide)
      rw [db] at s1
      rw [dd] at s3
      have hh : highBy E s pc a 1 5 = two (Int.toNat (Int32.ofUInt32 (immOf s (pc + 3))).toInt).toUInt32 0 := by
        show two (if opOf (slot s (pc + 1)) == 6 then immOf s (pc + 1) else immOf s (pc + 5 - 2)) 0 = _
        rw [j5, o1, back (a := 5) (b := 2) (c := 3) rfl]; rfl
      rcases kf with kf | kf
      · have s4 : p.getSlot (pc.toNat + 4) = .alu32Reg .or (byte2 (slot s (pc + 4))) (byte3 (slot s (pc + 4))) := S4.key (less kf) (by decide)
        rw [df, sf] at s4
        exact .macro h (hit_rot32out hn hp s0 s1 s2 s3 s4 c10 r11 t10 n1 n2 (.inr ⟨rfl, rfl⟩) (.inl rfl) j1 j2 j3 hd) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) hh
      · have s4 : p.getSlot (pc.toNat + 4) = .alu32Reg .xor (byte2 (slot s (pc + 4))) (byte3 (slot s (pc + 4))) := S4.key (less kf) (by decide)
        rw [df, sf] at s4
        exact .macro h (hit_rot32out hn hp s0 s1 s2 s3 s4 c10 r11 t10 n1 n2 (.inr ⟨rfl, rfl⟩) (.inr rfl) j1 j2 j3 hd) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) hh
    · skip
      split at hm
      case isFalse => exact absurd hm.symm h0
      rename_i c
      words at c
      obtain ⟨hn, hp, kd, dd, r10, kf, df, sf, n1, i1, i2, i3, hd⟩ := c
      subst hm
      have hn := h.le (k := 4) (by decide) hn
      have hn' : pc.toNat + 4 ≤ p.numSlots := hn
      have hp := plain_ok h.ok (m := 3) (by decide) hn hp
      have S1 := h.slot 1 (by decide) (by show _ + 1 < _; omega)
      rw [← eb] at S1
      have S2 := h.slot 2 (by decide) (by show _ + 2 < _; omega)
      have S3 := h.slot 3 (by decide) (by show _ + 3 < _; omega)
      obtain ⟨j1, j2, j3, j4, j5⟩ := sum_int (b := 32) i1 i2 i3 (by decide)
      have e5 := h.add (k := 4) (by decide)
      have hd := dead_nat h.ok (by rw [e5]; have := h.ok.lt; have : (4 : UInt32).toNat = 4 := rfl; omega) (Nat.lt_succ_of_lt t10) hd
      rw [e5] at hd
      have s1 : p.getSlot (pc.toNat + 1) = .alu32Imm .rsh (byte2 b) (Int32.ofUInt32 (immOf s (pc + 1))) := S1.key (less kb) (by decide)
      have s2 : p.getSlot (pc.toNat + 2) = .alu32Imm .lsh (byte2 (slot s (pc + 2))) (Int32.ofUInt32 (immOf s (pc + 2))) := S2.key (less kd) (by decide)
      rw [db] at s1
      rw [dd] at s2
      have hh : highBy E s pc a 1 4 = two (Int.toNat (Int32.ofUInt32 (immOf s (pc + 2))).toInt).toUInt32 0 := by
        show two (if opOf (slot s (pc + 1)) == 6 then immOf s (pc + 1) else immOf s (pc + 4 - 2)) 0 = _
        rw [j5, o1, back (a := 4) (b := 2) (c := 2) rfl]; rfl
      rcases kf with kf | kf
      · have s3 : p.getSlot (pc.toNat + 3) = .alu32Reg .or (byte2 (slot s (pc + 3))) (byte3 (slot s (pc + 3))) := S3.key (less kf) (by decide)
        rw [df, sf] at s3
        exact .macro h (hit_rot32in hn hp s0 s1 s2 s3 r10 t10 n1 (.inr ⟨rfl, rfl⟩) (.inl rfl) j1 j2 j3 hd) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) hh
      · have s3 : p.getSlot (pc.toNat + 3) = .alu32Reg .xor (byte2 (slot s (pc + 3))) (byte3 (slot s (pc + 3))) := S3.key (less kf) (by decide)
        rw [df, sf] at s3
        exact .macro h (hit_rot32in hn hp s0 s1 s2 s3 r10 t10 n1 (.inr ⟨rfl, rfl⟩) (.inr rfl) j1 j2 j3 hd) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) hh

theorem movThenImm_ok (h : At p L E s pc) (ea : a = slot s pc) (eb : b = slot s (pc + 1)) (ka : keyOf a = 0x0B02) (hm : movThenImm E s pc a b = m) (h0 : m ≠ 0) :
    Fires p L E pc.toNat m (high E s pc a m) := by
  unfold movThenImm at hm
  dsimp only at hm
  split at hm
  · exact absurd hm.symm h0
  rename_i c
  words at c
  obtain ⟨db, d10, r11⟩ := c
  have S0 := h.slot0
  rw [← ea] at S0
  have s0 : p.getSlot pc.toNat = .alu64Reg .mov (byte2 a) (byte3 a) := S0.key ka (by decide)
  split at hm
  · rename_i kb
    words at kb
    rcases first_or hm with hm | hm
    · exact rot64_ok h ea eb hm h0
    split at hm
    · exact absurd hm.symm h0
    rename_i c
    replace c := nnb c
    words at c
    have hn := h.le (k := 3) (by decide) c.1
    have hn' : pc.toNat + 3 ≤ p.numSlots := hn
    have hp0 := c.2
    have hp := plain_ok h.ok (m := 2) (by decide) hn hp0
    have S1 := h.slot 1 (by decide) (by show _ + 1 < _; omega)
    rw [← eb] at S1
    have S2 := h.slot 2 (by decide) (by show _ + 2 < _; omega)
    split at hm
    · rename_i kb
      words at kb
      have s1 : p.getSlot (pc.toNat + 1) = .alu64Imm .lsh (byte2 b) (Int32.ofUInt32 (immOf s (pc + 1))) := S1.key kb (by decide)
      rw [db] at s1
      split at hm
      · rename_i c
        words at c
        obtain ⟨kc, dc, ei, hs⟩ := c
        obtain ⟨w1, w2⟩ := sh_spec hs
        subst hm
        rcases kc with kc | kc
        · have s2 : p.getSlot (pc.toNat + 2) = .alu64Imm .rsh (byte2 (slot s (pc + 2))) (Int32.ofUInt32 (immOf s (pc + 2))) := S2.key kc (by decide)
          rw [dc, ei] at s2
          refine .macro h (hit_zext3 hn hp s0 s1 s2 d10 r11 w1) (by one_of) (by rw [kc]; simp only [dstOf_eq, srcOf_eq]; rfl) ?_
          rw [w2, ← ei]
          show two (64 - immOf s (pc + 3 - 1)) 0 = _
          rw [back (a := 3) (b := 1) (c := 2) rfl]
        · have s2 : p.getSlot (pc.toNat + 2) = .alu64Imm .arsh (byte2 (slot s (pc + 2))) (Int32.ofUInt32 (immOf s (pc + 2))) := S2.key kc (by decide)
          rw [dc, ei] at s2
          refine .macro h (hit_sext3 hn hp s0 s1 s2 d10 r11 w1) (by one_of) (by rw [kc]; simp only [dstOf_eq, srcOf_eq]; rfl) ?_
          rw [w2, ← ei]
          show two (64 - immOf s (pc + 3 - 1)) 0 = _
          rw [back (a := 3) (b := 1) (c := 2) rfl]
      · split at hm
        case isFalse => exact absurd hm.symm h0
        rename_i c
        words at c
        obtain ⟨kc, hi⟩ := c
        obtain ⟨i1, i2, i3⟩ := between_int hi (by decide)
        have s2 : p.getSlot (pc.toNat + 2) = .alu64Reg .add (byte2 (slot s (pc + 2))) (byte3 (slot s (pc + 2))) := S2.key kc (by decide)
        have hh : highBy E s pc a 10 3 = two (Int32.ofUInt32 (immOf s (pc + 1))).toInt.toNat.toUInt32 0 := by
          rw [i3]; show two (immOf s (pc + 3 - 2)) 0 = _
          rw [back (a := 3) (b := 2) (c := 1) rfl]
        split at hm
        · rename_i c
          words at c
          obtain ⟨sc, ne, c10, hd⟩ := c
          subst hm
          rw [sc] at s2
          have e3 := h.add (k := 3) (by decide)
          have hd := dead_nat h.ok (by rw [e3]; have := h.ok.lt; have : (3 : UInt32).toNat = 3 := rfl; omega) (Nat.lt_succ_of_lt d10) hd
          rw [e3] at hd
          exact .macro h (hit_shiftAddA hn hp s0 s1 s2 c10 r11 d10 (fun e => ne e.symm) i1 i2 hd) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) hh
        · split at hm
          case isFalse => exact absurd hm.symm h0
          rename_i c
          words at c
          obtain ⟨dc, ne, c11⟩ := c
          subst hm
          rw [dc] at s2
          exact .macro h (hit_shiftAddB hn hp s0 s1 s2 d10 r11 c11 (fun e => ne e.symm) i1 i2) (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) hh
    · rename_i nb
      split at hm
      case isFalse => exact absurd hm.symm h0
      rename_i c
      words at c
      obtain ⟨kc, dc, hm1, hi, hf⟩ := c
      subst hm
      have kb := kb.resolve_left (by simpa using nb)
      have s1 : p.getSlot (pc.toNat + 1) = .alu64Imm .rsh (byte2 b) (Int32.ofUInt32 (immOf s (pc + 1))) := S1.key kb (by decide)
      have s2 : p.getSlot (pc.toNat + 2) = .alu64Imm .and (byte2 (slot s (pc + 2))) (Int32.ofUInt32 (immOf s (pc + 2))) := S2.key kc (by decide)
      rw [db] at s1
      rw [dc] at s2
      obtain ⟨w, w1, w2, w3⟩ := mask_width hm1 (by have := between_nat hi (by decide) (by decide); exact Nat.lt_succ_of_le this.2) hf
      obtain ⟨i1, i2, i3⟩ := between_int hi (by decide)
      refine .macro h (hit_ubfx3 hn hp s0 s1 s2 d10 r11 w1 i1 (Int.lt_of_le_of_lt i2 (by decide)) (by
        rw [int32_nat (by have := between_nat hi (by decide) (by decide); have : (63 : UInt32).toNat = 63 := rfl; omega)]; simpa using w3))
        (by one_of) (by simp only [dstOf_eq, srcOf_eq]; rfl) ?_
      rw [i3, ← w2]
      show two (immOf s (pc + 3 - 2)) (ones32 (immOf s (pc + 3 - 1)) 0) = _
      rw [back (a := 3) (b := 2) (c := 1) rfl, back (a := 3) (b := 1) (c := 2) rfl]
  · split at hm
    case isFalse => exact absurd hm.symm h0
    rename_i c
    words at c
    obtain ⟨hn, hp, ne, kb⟩ := c
    subst hm
    exact lea_ok h ea eb ka hn hp d10 r11 db ne kb
end

end Trjitt.Ir.FlatOptimizer
