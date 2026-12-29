import Trjitt.Ir.QuickFrontOps

/-! # Bits of the leaders, read by the byte and by the word -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

theorem byteAt_eq (b : ByteArray) (i : UInt32) : byteAt b i = if i.toNat < b.size then b.get! i.toNat else 0 := by
  unfold byteAt
  split
  · rename_i h; rw [uget_eq_get!, u32_toUSize_toNat]
  · rfl

theorem bne0 (x : UInt8) : (x &&& 1 != 0) = ((x &&& 1) == 1) := u8_all (P := fun x => (x &&& 1 != 0) = ((x &&& 1) == 1)) (by decide +kernel) x

theorem bitAt_eq (n : Nat) (b : ByteArray) (i : UInt32) : bitAt b i = (⟨n, b⟩ : BitSet).test i.toNat := by
  rw [← testU32_eq]
  unfold bitAt testU32 byteAt
  show ((dite ((i >>> 3).toNat < b.size) _ _ >>> (i &&& 7).toUInt8) &&& 1 != 0) = _
  split
  · exact bne0 _
  · rw [bne0]
    have : ∀ x : UInt8, (((0 : UInt8) >>> x) &&& 1 == 1) = false := by
      intro x; exact u8_all (P := fun x => (((0 : UInt8) >>> x) &&& 1 == 1) = false) (by decide +kernel) x
    exact this _

/-- Bit `i` of a set, as a bit of a byte. -/
theorem test_bit (n : Nat) (b : ByteArray) (i : Nat) (h : i / 8 < b.size) : (⟨n, b⟩ : BitSet).test i = (b.get! (i / 8)).toNat.testBit (i % 8) := by
  unfold BitSet.test
  dsimp only
  rw [ite_eq_left h]
  have k : ∀ j : Fin 8, ∀ x : UInt8, ((x >>> j.val.toUInt8) &&& 1 == 1) = x.toNat.testBit j.val := by
    intro j x
    exact u8_all (P := fun x => ∀ j : Fin 8, ((x >>> j.val.toUInt8) &&& 1 == 1) = x.toNat.testBit j.val) (by decide +kernel) x j
  exact k ⟨i % 8, by omega⟩ _

theorem u32_bytes (b : ByteArray) (o : Nat) (h : o + 4 ≤ b.size) :
    (baReadU32LE b o).toNat = (b.get! o).toNat + 256 * (b.get! (o + 1)).toNat + 65536 * (b.get! (o + 2)).toNat + 16777216 * (b.get! (o + 3)).toNat := by
  unfold baReadU32LE
  rw [ite_eq_left h]
  have h0 := (b.get! o).toNat_lt; have h1 := (b.get! (o + 1)).toNat_lt; have h2 := (b.get! (o + 2)).toNat_lt; have h3 := (b.get! (o + 3)).toNat_lt
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, show (8 : UInt32).toNat % 32 = 8 from rfl,
    show (16 : UInt32).toNat % 32 = 16 from rfl, show (24 : UInt32).toNat % 32 = 24 from rfl]
  have join : ∀ (x y i : Nat), x < 2 ^ i → y * 2 ^ i < 2 ^ 32 → x ||| (y <<< i % 2 ^ 32) = x + 2 ^ i * y := by
    intro x y i hx hy
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hy, Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq, Nat.mul_comm y, Nat.add_comm]
  rw [join _ _ 8 (by omega) (by omega), join _ _ 16 (by omega) (by omega), join _ _ 24 (by omega) (by omega)]

theorem u64_words (b : ByteArray) (o : Nat) (h : o + 8 ≤ b.size) : (baReadU64LE b o).toNat = (baReadU32LE b o).toNat + 4294967296 * (baReadU32LE b (o + 4)).toNat := by
  unfold baReadU64LE
  rw [ite_eq_left h]
  have h0 := (baReadU32LE b o).toNat_lt; have h1 := (baReadU32LE b (o + 4)).toNat_lt
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, show (32 : UInt64).toNat % 64 = 32 from rfl,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
  omega

/-- A word is its eight bytes. -/
theorem u64_byte (b : ByteArray) (o j : Nat) (h : o + 8 ≤ b.size) (hj : j < 8) : (baReadU64LE b o).toNat / 256 ^ j % 256 = (b.get! (o + j)).toNat := by
  rw [u64_words b o h, u32_bytes b o (by omega), u32_bytes b (o + 4) (by omega)]
  have h0 := (b.get! o).toNat_lt; have h1 := (b.get! (o + 1)).toNat_lt; have h2 := (b.get! (o + 2)).toNat_lt; have h3 := (b.get! (o + 3)).toNat_lt
  have h4 := (b.get! (o + 4)).toNat_lt; have h5 := (b.get! (o + 4 + 1)).toNat_lt; have h6 := (b.get! (o + 4 + 2)).toNat_lt; have h7 := (b.get! (o + 4 + 3)).toNat_lt
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.add_assoc, Nat.reduceAdd, Nat.reducePow, Nat.add_zero] at * <;> omega

theorem bit_test (w : UInt64) (k : Nat) (hk : k < 2 ^ 32) : bit w k.toUInt32.toUInt64 = w.toNat.testBit (k % 64) := by
  unfold bit
  rw [Bool.eq_iff_iff, bne_iff_ne]
  have : (w ▷ k.toUInt32.toUInt64 &&& 1).toNat = (w.toNat / 2 ^ (k % 64)) % 2 := by
    show (w >>> k.toUInt32.toUInt64 &&& 1).toNat = _
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt32.toNat_toUInt64, show k.toUInt32.toNat = k from Nat.mod_eq_of_lt hk]
    exact (Nat.and_one_is_mod _).trans (by rw [Nat.shiftRight_eq_div_pow])
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  constructor
  · intro h0; have : (w ▷ k.toUInt32.toUInt64 &&& 1).toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp h); omega
  · intro h1 h0; have := congrArg UInt64.toNat h0; have z : (0 : UInt64).toNat = 0 := rfl; omega

/-- The bytes that `tail` has joined. -/
theorem tail_byte (lead : ByteArray) (i : UInt32) (hi : i.toNat + 8 < 2 ^ 32) : ∀ (f k : Nat) (acc : UInt64), k + f = 8 → acc.toNat < 256 ^ k →
    ∀ j < 8, (leadWord.tail lead i k.toUInt64 acc f).toNat / 256 ^ j % 256 =
      if j < k then acc.toNat / 256 ^ j % 256 else if i.toNat + j < lead.size then (lead.get! (i.toNat + j)).toNat else 0 := by
  intro f
  induction f with
  | zero =>
    intro k acc hk ha j hj
    rw [leadWord.tail, ite_eq_left (by omega)]
  | succ f ih =>
    intro k acc hk ha j hj
    rw [leadWord.tail]
    have k8 : k < 8 := by omega
    have e1 : (k.toUInt64 + 1) = (k + 1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      show (k.toUInt64 + 1).toNat = (k + 1) % 2 ^ 64
      rw [UInt64.toNat_add, show k.toUInt64.toNat = k from Nat.mod_eq_of_lt (by omega), show (1 : UInt64).toNat = 1 from rfl]
    have e2 : (i + k.toUInt64.toUInt32).toNat = i.toNat + k := by
      rw [UInt32.toNat_add, UInt64.toNat_toUInt32, show k.toUInt64.toNat = k from Nat.mod_eq_of_lt (by omega)]; omega
    rw [e1]
    generalize hx : (if h : (i + k.toUInt64.toUInt32).toNat < lead.size then lead[(i + k.toUInt64.toUInt32).toNat] else 0) = x
    have hxv : x.toNat = if i.toNat + k < lead.size then (lead.get! (i.toNat + k)).toNat else 0 := by
      rw [← hx]
      split
      · rename_i h; rw [e2] at h; rw [ite_eq_left h]
        show (lead[(i + k.toUInt64.toUInt32).toNat]).toNat = _
        have : lead.get! (i.toNat + k) = lead[(i + k.toUInt64.toUInt32).toNat] := by
          show lead.data[i.toNat + k]! = _
          rw [getElem!_pos lead.data _ (by exact h)]
          simp only [e2]; rfl
        rw [this]
      · rename_i h; rw [e2] at h; rw [ite_eq_right h]; rfl
    have hs : (x.toUInt64 ◁ (k.toUInt64 ◁ 3)).toNat = 256 ^ k * x.toNat := by
      show (x.toUInt64 <<< (k.toUInt64 <<< 3)).toNat = _
      have hs : (k.toUInt64 <<< 3).toNat = 8 * k := by
        rw [UInt64.toNat_shiftLeft, show k.toUInt64.toNat = k from Nat.mod_eq_of_lt (by omega), show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq]; omega
      have hp : 2 ^ (8 * k) = 256 ^ k := by rw [Nat.pow_mul]
      have hx := x.toNat_lt
      rw [UInt64.toNat_shiftLeft, hs, Nat.mod_eq_of_lt (show 8 * k < 64 by omega), UInt8.toNat_toUInt64, Nat.shiftLeft_eq, hp, Nat.mul_comm, Nat.mod_eq_of_lt]
      calc 256 ^ k * x.toNat < 256 ^ k * 256 := Nat.mul_lt_mul_of_pos_left hx (Nat.pow_pos (by decide))
        _ = 256 ^ (k + 1) := rfl
        _ ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    have hor : (acc ||| (x.toUInt64 ◁ (k.toUInt64 ◁ 3))).toNat = 256 ^ k * x.toNat + acc.toNat := by
      rw [UInt64.toNat_or, hs, Nat.or_comm]
      have hp : 2 ^ (8 * k) = 256 ^ k := by rw [Nat.pow_mul]
      rw [← hp, Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt (by rw [hp]; exact ha)]
    have hlt : 256 ^ k * x.toNat + acc.toNat < 256 ^ (k + 1) := by
      have hx := x.toNat_lt
      calc 256 ^ k * x.toNat + acc.toNat < 256 ^ k * x.toNat + 256 ^ k := by omega
        _ = 256 ^ k * (x.toNat + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ 256 ^ k * 256 := Nat.mul_le_mul_left _ (by omega)
    rw [ih (k + 1) _ (by omega) (by rw [hor]; exact hlt) j hj, hor]
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    by_cases h1 : j < k
    · rw [ite_eq_left (by omega), ite_eq_left h1]
      obtain ⟨d, rfl⟩ : ∃ d, k = j + (d + 1) := ⟨k - j - 1, by omega⟩
      rw [show 256 ^ (j + (d + 1)) * x.toNat = 256 ^ j * (256 * (256 ^ d * x.toNat)) by rw [Nat.pow_add, Nat.pow_succ]; ac_rfl,
        Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.mul_add_mod]
    · by_cases h2 : j = k
      · subst h2
        rw [ite_eq_left (by omega), ite_eq_right (Nat.lt_irrefl _), Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt ha, Nat.add_zero,
          Nat.mod_eq_of_lt x.toNat_lt, hxv]
      · rw [ite_eq_right (by omega), ite_eq_right h1]

/-- `leadWord` holds the leaders of the 64 slots around `pc`. -/
theorem leadWord_bit (n : Nat) (lead : ByteArray) (hs : lead.size = (n + 7) / 8) (hn : n < 2 ^ 27) (pc : UInt32) (hpc : pc.toNat ≤ n) (q : Nat) (hq : q < n)
    (hw : q / 64 = pc.toNat / 64) : bit (leadWord lead pc) q.toUInt32.toUInt64 = (⟨n, lead⟩ : BitSet).test q := by
  rw [bit_test _ _ (by omega), test_bit n lead q (by omega)]
  have hi : ((pc ▷ 6) ◁ 3).toNat = 8 * (pc.toNat / 64) := by
    show ((pc >>> 6) <<< 3).toNat = _
    rw [UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight, show (3 : UInt32).toNat % 32 = 3 from rfl, show (6 : UInt32).toNat % 32 = 6 from rfl,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  have key : (leadWord lead pc).toNat / 256 ^ (q % 64 / 8) % 256 = (lead.get! (q / 8)).toNat := by
    unfold leadWord
    dsimp only
    have e8 : ((pc ▷ 6) ◁ 3 + 8).toNat = 8 * (pc.toNat / 64) + 8 := by rw [UInt32.toNat_add, hi, show (8 : UInt32).toNat = 8 from rfl]; omega
    split
    · rename_i h
      rw [e8] at h
      unfold r64
      rw [hi, u64_byte _ _ _ h (by omega)]
      congr 2; omega
    · have := tail_byte lead ((pc ▷ 6) ◁ 3) (by rw [hi]; omega) 8 0 0 rfl (by decide) (q % 64 / 8) (by omega)
      refine Eq.trans this ?_
      rw [ite_eq_right (Nat.not_lt_zero _), hi, show 8 * (pc.toNat / 64) + q % 64 / 8 = q / 8 by omega, ite_eq_left (by omega)]
  rw [← key, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  rw [decide_eq_true (by omega), Bool.true_and]
  congr 1; omega

end Trjitt.Ir.QuickFront.Fuse
