-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatWords

/-!
# The blocks of a set of starts

`cut` writes start and end of each block and its number at its first slot. The table may be too small for all of them: then the blocks that fit are right.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab

/-- How many of the first `k` bits are set. -/
def cnt (t : ByteArray) : Nat → Nat
  | 0 => 0
  | k + 1 => cnt t k + if tst t k then 1 else 0
theorem cnt_succ (t : ByteArray) (k : Nat) : cnt t (k + 1) = cnt t k + if tst t k then 1 else 0 := rfl
theorem cnt_skip {t : ByteArray} {a b : Nat} (h : a ≤ b) (hz : ∀ q, a ≤ q → q < b → tst t q = false) : cnt t b = cnt t a := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ b ih =>
    by_cases e : a = b + 1
    · rw [e]
    · rw [cnt_succ, hz b (by omega) (by omega), ih (by omega) fun q h1 h2 => hz q h1 (by omega)]; rfl
theorem cnt_mono (t : ByteArray) {a b : Nat} (h : a ≤ b) : cnt t a ≤ cnt t b := by
  induction b with
  | zero => rw [show a = 0 by omega]; exact Nat.le_refl _
  | succ b ih =>
    by_cases e : a = b + 1
    · rw [e]; exact Nat.le_refl _
    · rw [cnt_succ]; have := ih (by omega); omega

/-- The word of slot `q` in the table of names. -/
def numAt (num : ByteArray) (q : Nat) : UInt32 := baReadU32LE num (4 * q)

/-- The table after the slots below `pc`; `S`: its size. -/
structure Cuts (v : ByteArray) (n S pc nb : Nat) (num B : ByteArray) : Prop where
  sizeB : B.size = S
  sizeN : 4 * n + 8 ≤ num.size
  le    : nb ≤ n ∧ nb ≤ pc
  count : nb = cnt v pc
  start : ∀ b < nb, 32 * b + 32 ≤ S → first B b < pc ∧ first B b < n ∧ tst v (first B b) = true
  next  : ∀ b, b + 1 < nb → 32 * b + 64 ≤ S → stop B b = first B (b + 1) ∧ first B b < first B (b + 1)
  last  : 0 < nb → 32 * nb ≤ S → stop B (nb - 1) = n
  name  : ∀ q < pc, q < n → tst v q = true → ∃ b < nb, (numAt num q).toNat = b + 1 ∧ (32 * b + 32 ≤ S → first B b = q)
  none  : ∀ q < n, pc ≤ q ∨ tst v q = false → numAt num q = 0
  rest  : ∀ b k, 8 ≤ k → k < 32 → k % 4 = 0 → wordOf B b k = 0

theorem Cuts.skip {v num B : ByteArray} {n S pc pc' nb : Nat} (c : Cuts v n S pc nb num B) (h : pc ≤ pc') (hz : ∀ q, pc ≤ q → q < pc' → tst v q = false) : Cuts v n S pc' nb num B :=
  { c with
    le := ⟨c.le.1, by have := c.le.2; omega⟩
    count := by rw [cnt_skip h hz]; exact c.count
    start := fun b hb hs => ⟨by have := (c.start b hb hs).1; omega, (c.start b hb hs).2⟩
    name := fun q hq hn ht => by
      by_cases e : q < pc
      · exact c.name q e hn ht
      · rw [hz q (by omega) hq] at ht; cases ht
    none := fun q hn hc => c.none q hn (by
      rcases hc with hc | hc
      · exact .inl (by omega)
      · exact .inr hc) }

theorem or7_nat (x : UInt32) : (x ||| 7).toNat = 8 * (x.toNat / 8) + 7 := by
  rw [UInt32.toNat_or]; show x.toNat ||| 7 = _
  have h : ∀ r : Fin 8, r.val ||| 7 = 7 := by decide
  have e : x.toNat = 2 ^ 3 * (x.toNat / 8) ||| x.toNat % 8 := by rw [← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
  rw [e, Nat.or_assoc, h ⟨x.toNat % 8, by omega⟩, ← Nat.two_pow_add_eq_or_of_lt (by decide)]; omega
theorem and7_byte (x : UInt32) : (x &&& 7).toUInt8.toNat = x.toNat % 8 := by
  rw [UInt32.toNat_toUInt8, SlabCursor.u32_and7]; omega
theorem shr3_nat (x : UInt32) : (ShiftRight.shiftRight x (3 : UInt32)).toNat = x.toNat / 8 := SlabCursor.u32_shr3 x
theorem u8_shr_nat (a k : UInt8) (h : k.toNat < 8) : (ShiftRight.shiftRight a k).toNat = a.toNat / 2 ^ k.toNat := by
  show (a >>> k).toNat = _; rw [UInt8.toNat_shiftRight, Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow]

/-- What is left of a byte is zero: none of its bits from here on is set. -/
theorem byte_zero (v : ByteArray) (pc : UInt32) (h : ShiftRight.shiftRight (r8 v (ShiftRight.shiftRight pc (3 : UInt32))) (pc &&& 7).toUInt8 = 0) (q : Nat) (h1 : pc.toNat ≤ q)
    (h2 : q ≤ 8 * (pc.toNat / 8) + 7) : tst v q = false := by
  have h := congrArg UInt8.toNat h
  rw [u8_shr_nat _ _ (by rw [and7_byte]; omega), and7_byte, r8_get, shr3_nat] at h
  unfold tst BitSet.test; dsimp only; split
  · have e : v.get! (q / 8) >>> (q % 8).toUInt8 = 0 := by
      have e8 : (q % 8).toUInt8.toNat = q % 8 := UInt8.toNat_ofNat_of_lt (by show q % 8 < 256; omega)
      apply UInt8.toNat_inj.mp
      show (ShiftRight.shiftRight (v.get! (q / 8)) (q % 8).toUInt8).toNat = _
      rw [u8_shr_nat _ _ (by rw [e8]; omega), e8, show q / 8 = pc.toNat / 8 by omega]
      have h : (v.get! (pc.toNat / 8)).toNat / 2 ^ (pc.toNat % 8) = 0 := h
      have hp := Nat.pow_le_pow_right (n := 2) (by decide) (show pc.toNat % 8 ≤ q % 8 by omega)
      have := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp h
      exact Nat.div_eq_of_lt (by omega)
    rw [e]; rfl
  · rfl

/-- One more block. -/
theorem Cuts.block {v num B : ByteArray} {S : Nat} {n pc nb : UInt32} (hn : n.toNat < 2 ^ 27) (hp : pc.toNat < n.toNat) (c : Cuts v n.toNat S pc.toNat nb.toNat num B)
    (ht : tst v pc.toNat = true) : Cuts v n.toNat S (pc + 1).toNat (nb + 1).toNat (w32 num (ShiftLeft.shiftLeft pc (2 : UInt32)) (nb + 1))
      (w64 (if nb == 0 then B else put B (nb - 1) 4 pc) (ShiftLeft.shiftLeft nb (5 : UInt32)) (pc.toUInt64 ||| (ShiftLeft.shiftLeft n.toUInt64 (32 : UInt64)))) := by
  have hl := c.le
  have e1 := succ_nat (x := pc) (by omega)
  have e2 := succ_nat (x := nb) (by omega)
  -- the end of the block in front
  generalize hB' : (if nb == 0 then B else put B (nb - 1) 4 pc) = B'
  have hs' : B'.size = S := by
    rw [← hB']; split
    · exact c.sizeB
    · rw [size_put]; exact c.sizeB
  have old : ∀ a k, k < 32 → k % 4 = 0 → a + 1 ≠ nb.toNat ∨ k ≠ 4 → wordOf B' a k = wordOf B a k := fun a k h1 h2 h3 => by
    rw [← hB']; split
    · rfl
    · rename_i h0
      have h0 : nb.toNat ≠ 0 := fun e => h0 (by rw [UInt32.toNat_inj.mp (show nb.toNat = (0 : UInt32).toNat from e)]; rfl)
      have e := pred_nat (x := nb) (by omega)
      exact wordOf_put_ne B pc (by omega) (by decide) rfl a k h1 h2 (by rw [e]; show _ ∨ k ≠ 4; omega)
  have front : ∀ a, a + 1 = nb.toNat → 32 * a + 32 ≤ S → wordOf B' a 4 = pc := fun a h1 h2 => by
    rw [← hB', ite_eq_right (by intro h0; rw [eq_of_beq h0] at h1; exact absurd h1 (Nat.succ_ne_zero a))]
    have e := pred_nat (x := nb) (by omega)
    have := wordOf_put_self (b := nb - 1) (k := 4) B pc (by omega) (by decide) rfl (by rw [c.sizeB]; omega)
    rw [show (nb - 1).toNat = a by omega] at this; exact this
  -- the new one
  have new : 32 * nb.toNat + 32 ≤ S → ∀ a k, k < 32 → k % 4 = 0 → wordOf (w64 B' (ShiftLeft.shiftLeft nb (5 : UInt32)) (pc.toUInt64 ||| (ShiftLeft.shiftLeft n.toUInt64 (32 : UInt64)))) a k =
      if a = nb.toNat ∧ k = 0 then pc else if a = nb.toNat ∧ k = 4 then n else wordOf B' a k := fun hs a k h1 h2 => by
    rw [wordOf_w64_0 B' _ (by omega) (by omega) a k h1 h2]
    rw [show (pc.toUInt64 ||| (ShiftLeft.shiftLeft n.toUInt64 (32 : UInt64))).toUInt32 = pc from pack_lo pc n,
      show ((pc.toUInt64 ||| (ShiftLeft.shiftLeft n.toUInt64 (32 : UInt64))) >>> (32 : UInt64)).toUInt32 = n from pack_hi pc n]
  have far_ : ∀ a k, k < 32 → k % 4 = 0 → a ≠ nb.toNat ∨ 8 ≤ k →
      wordOf (w64 B' (ShiftLeft.shiftLeft nb (5 : UInt32)) (pc.toUInt64 ||| (ShiftLeft.shiftLeft n.toUInt64 (32 : UInt64)))) a k = wordOf B' a k := fun a k h1 h2 h3 => by
    unfold wordOf w64; rw [shl5 (by omega)]; exact read32_w64_ne _ _ _ _ (by omega)
  generalize hB2 : w64 B' (ShiftLeft.shiftLeft nb (5 : UInt32)) (pc.toUInt64 ||| (ShiftLeft.shiftLeft n.toUInt64 (32 : UInt64))) = B2 at new far_
  have f_old : ∀ a < nb.toNat, first B2 a = first B a := fun a ha => by
    unfold first; rw [far_ a 0 (by omega) rfl (.inl (by omega)), old a 0 (by omega) rfl (.inr (by omega))]
  have s_old : ∀ a, a + 1 < nb.toNat → stop B2 a = stop B a := fun a ha => by
    unfold stop; rw [far_ a 4 (by omega) rfl (.inl (by omega)), old a 4 (by omega) rfl (.inl (by omega))]
  have f_new : 32 * nb.toNat + 32 ≤ S → first B2 nb.toNat = pc.toNat := fun hs => by unfold first; rw [new hs _ 0 (by omega) rfl, ite_eq_left ⟨rfl, rfl⟩]
  -- the names
  have hnum : ∀ q < n.toNat, numAt (w32 num (ShiftLeft.shiftLeft pc (2 : UInt32)) (nb + 1)) q = if q = pc.toNat then nb + 1 else numAt num q := fun q hq => by
    have := c.sizeN
    unfold numAt w32; rw [shl2 (by omega)]; split
    · rename_i e; rw [e]; exact baReadU32LE_write_self _ _ _ (by omega)
    · exact baReadU32LE_write_disjoint _ _ _ _ (by omega)
  rw [e1, e2]
  exact {
    sizeB := by rw [← hB2, size_w64]; exact hs'
    sizeN := by rw [size_w32]; exact c.sizeN
    le := by omega
    count := by rw [cnt_succ, ← c.count, ht]; rfl
    start := fun b hb hs => by
      by_cases e : b = nb.toNat
      · rw [e, f_new (e ▸ hs)]; exact ⟨by omega, hp, ht⟩
      · rw [f_old b (by omega)]; obtain ⟨h1, h2⟩ := c.start b (by omega) hs; exact ⟨by omega, h2⟩
    next := fun b hb hs => by
      by_cases e : b + 1 = nb.toNat
      · rw [e, f_new (by omega), f_old b (by omega)]
        refine ⟨?_, (c.start b (by omega) (by omega)).1⟩
        unfold stop; rw [far_ b 4 (by omega) rfl (.inl (by omega)), front b e (by omega)]
      · rw [s_old b (by omega), f_old b (by omega), f_old (b + 1) (by omega)]; exact c.next b (by omega) hs
    last := fun _ hs => by
      rw [Nat.add_sub_cancel]; unfold stop; rw [new (by omega) _ 4 (by omega) rfl, ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩]
    name := fun q hq hqn hqt => by
      rw [hnum q hqn]
      by_cases e : q = pc.toNat
      · rw [ite_eq_left e]; exact ⟨nb.toNat, by omega, e2, fun hs => (f_new hs).trans e.symm⟩
      · rw [ite_eq_right e]; obtain ⟨b, hb, h1, h2⟩ := c.name q (by omega) hqn hqt
        exact ⟨b, by omega, h1, fun hs => (f_old b hb).trans (h2 hs)⟩
    none := fun q hqn hc => by
      have e : q ≠ pc.toNat := fun e => by
        rcases hc with hc | hc
        · omega
        · rw [e, ht] at hc; cases hc
      rw [hnum q hqn, ite_eq_right e]; exact c.none q hqn (hc.imp_left fun h => by omega)
    rest := fun b k h1 h2 h3 => by rw [far_ b k h2 h3 (.inr h1), old b k h2 h3 (.inr (by omega))]; exact c.rest b k h1 h2 h3 }

theorem cut_inv {v : ByteArray} {S : Nat} {n : UInt32} (hn : n.toNat < 2 ^ 27) (f : Nat) : ∀ (pc nb last : UInt32) (long : Bool) (num B : ByteArray), n.toNat - pc.toNat = f →
    pc.toNat ≤ 64 * ((n.toNat + 63) / 64) → Cuts v n.toNat S pc.toNat nb.toNat num B →
    ∃ pc', n.toNat ≤ pc' ∧ pc' ≤ 64 * ((n.toNat + 63) / 64) ∧ Cuts v n.toNat S pc' (cut v n hn pc nb last long num B).nb.toNat (cut v n hn pc nb last long num B).num (cut v n hn pc nb last long num B).B := by
  induction f using Nat.strongRecOn with
  | _ f ih =>
    intro pc nb last long num B hf hw c
    rw [cut]
    split
    · rename_i hlt
      have hp := lt_nat hlt
      have e1 := succ_nat (x := pc) (by omega)
      dsimp only; split
      · rename_i hz
        have e8 := or7_nat pc
        have e9 := succ_nat (x := pc ||| 7) (by omega)
        refine ih _ (hf ▸ up_eight hn hlt) _ _ _ _ _ _ rfl (by omega) (c.skip (by omega) fun q h1 h2 => byte_zero v pc (eq_of_beq hz) q h1 (by omega))
      · split
        · rename_i hb
          exact ih _ (hf ▸ up_one hlt) _ _ _ _ _ _ rfl (by omega) (c.block hn hp ((bit_eq v pc).symm.trans hb))
        · rename_i hb
          have hb : tst v pc.toNat = false := (bit_eq v pc).symm.trans (Bool.eq_false_iff.mpr hb)
          exact ih _ (hf ▸ up_one hlt) _ _ _ _ _ _ rfl (by omega) (c.skip (by omega) fun q h1 h2 => by rw [show q = pc.toNat by omega]; exact hb)
    · rename_i hlt
      rw [UInt32.lt_iff_toNat_lt] at hlt
      exact ⟨pc.toNat, by omega, hw, c⟩

theorem Cuts.start0 {v : ByteArray} {n k r j : UInt32} (hn : n.toNat < 2 ^ 27) (hk : 1 ≤ k.toNat ∧ k.toNat ≤ 12) : Cuts v n.toNat (fresh r j).size 0 0 (fresh (ShiftLeft.shiftLeft n (2 : UInt32)) k) (fresh r j) where
  sizeB := rfl
  sizeN := by rw [size_fresh _ _ (by rw [shl2 (by omega)]; omega), shl2 (by omega)]; omega
  le := ⟨Nat.zero_le _, Nat.le_refl _⟩
  count := rfl
  start := fun b hb => absurd hb (Nat.not_lt_zero _)
  next := fun b hb => absurd hb (Nat.not_lt_zero _)
  last := fun h => absurd h (Nat.lt_irrefl _)
  name := fun q hq => absurd hq (Nat.not_lt_zero _)
  none := fun q _ _ => r32_fresh _ _ _
  rest := fun _ _ _ _ _ => r32_fresh _ _ _

end Trjitt.Ir.FlatOptimizer
