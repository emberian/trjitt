-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatFwdWords
import Trjitt.Tactics.OpenPrivate

/-!
# Bytes of tables

Reads and writes of 2, 4 and 8 bytes told by bytes, so that reads of one width meet writes of another, and rows copied from one table to another read the same.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Fwd

open Trjitt.Sbpf Trjitt.FastByteSlab

open_private Trjitt.FastByteSlab.u64_toUInt8_getLsbD from Trjitt.FastByteSlab

theorem read32_bit {t : ByteArray} {a : Nat} (h : a + 4 ≤ t.size) (j i : Nat) (hj : j < 4) (hi : i < 8) :
    (baReadU32LE t a).toBitVec.getLsbD (8 * j + i) = (t.get! (a + j)).toBitVec.getLsbD i := by
  unfold baReadU32LE
  rw [ite_eq_left h]
  simp only [or32]
  rw [shl32 _ _ (by decide) _ (by omega), shl32 _ _ (by decide) _ (by omega), shl32 _ _ (by decide) _ (by omega), b8to32, b8to32, b8to32, b8to32,
    show (8 : UInt32).toNat = 8 from rfl, show (16 : UInt32).toNat = 16 from rfl, show (24 : UInt32).toNat = 24 from rfl]
  match j, hj with
  | 0, _ => simp [hi, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega]
  | 1, _ => simp [hi, show ¬ (8 + i < 8) by omega, show ¬ (16 ≤ 8 + i) by omega, show ¬ (24 ≤ 8 + i) by omega]
  | 2, _ => simp [hi, show ¬ (16 + i < 8) by omega, show 8 ≤ 16 + i by omega, show ¬ (16 + i - 8 < 8) by omega, show ¬ (24 ≤ 16 + i) by omega]
  | 3, _ => simp [hi, show ¬ (24 + i < 8) by omega, show 8 ≤ 24 + i by omega, show ¬ (24 + i - 8 < 8) by omega, show 16 ≤ 24 + i by omega, show ¬ (24 + i - 16 < 8) by omega]
theorem read64_bit {t : ByteArray} {a : Nat} (h : a + 8 ≤ t.size) (j i : Nat) (hj : j < 8) (hi : i < 8) :
    (baReadU64LE t a).toBitVec.getLsbD (8 * j + i) = (t.get! (a + j)).toBitVec.getLsbD i := by
  unfold baReadU64LE
  rw [ite_eq_left h, or64, shl64 _ _ (by decide) _ (by omega), to64, to64, show (32 : UInt64).toNat = 32 from rfl]
  by_cases h4 : j < 4
  · rw [read32_bit (by omega) j i h4 hi]
    simp [show 8 * j + i < 32 by omega, show ¬ (32 ≤ 8 * j + i) by omega]
  · rw [show 8 * j + i - 32 = 8 * (j - 4) + i by omega, read32_bit (by omega) (j - 4) i (by omega) hi, show a + 4 + (j - 4) = a + j by omega]
    simp [show ¬ (8 * j + i < 32) by omega, show 32 ≤ 8 * j + i by omega, show 8 * (j - 4) + i < 32 by omega]

theorem ext8 {a b : UInt8} (h : ∀ i < 8, a.toBitVec.getLsbD i = b.toBitVec.getLsbD i) : a = b := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i hi => h i hi)

/-- The bytes of a table from a place on are those of another from another. -/
def Copied (t' : ByteArray) (a' : Nat) (t : ByteArray) (a n : Nat) : Prop := ∀ j < n, t'.get! (a' + j) = t.get! (a + j)

theorem Copied.part {t' t : ByteArray} {a' a n : Nat} (h : Copied t' a' t a n) (k m : Nat) (hk : k + m ≤ n) : Copied t' (a' + k) t (a + k) m := fun j hj => by
  have := h (k + j) (by omega)
  rw [show a' + k + j = a' + (k + j) by omega, show a + k + j = a + (k + j) by omega]; exact this
theorem Copied.trans {t'' t' t : ByteArray} {a'' a' a n : Nat} (h : Copied t'' a'' t' a' n) (k : Copied t' a' t a n) : Copied t'' a'' t a n := fun j hj => (h j hj).trans (k j hj)
theorem Copied.symm {t' t : ByteArray} {a' a n : Nat} (h : Copied t' a' t a n) : Copied t a t' a' n := fun j hj => (h j hj).symm
theorem Copied.join {t' t : ByteArray} {a' a n m : Nat} (h : Copied t' a' t a n) (k : Copied t' (a' + n) t (a + n) m) : Copied t' a' t a (n + m) := fun j hj => by
  by_cases hn : j < n
  · exact h j hn
  · have := k (j - n) (by omega)
    rw [show a' + n + (j - n) = a' + j by omega, show a + n + (j - n) = a + j by omega] at this; exact this

theorem Copied.r64 {t' t : ByteArray} {a' a : Nat} (h : Copied t' a' t a 8) (h1 : a' + 8 ≤ t'.size) (h2 : a + 8 ≤ t.size) : baReadU64LE t' a' = baReadU64LE t a := ext64 fun i hi => by
  have h1 := read64_bit h1 (i / 8) (i % 8) (by omega) (by omega)
  have h2 := read64_bit h2 (i / 8) (i % 8) (by omega) (by omega)
  rw [show 8 * (i / 8) + i % 8 = i by omega] at h1 h2
  rw [h1, h2, h _ (by omega)]
theorem Copied.r32 {t' t : ByteArray} {a' a : Nat} (h : Copied t' a' t a 4) (h1 : a' + 4 ≤ t'.size) (h2 : a + 4 ≤ t.size) : baReadU32LE t' a' = baReadU32LE t a := by
  unfold baReadU32LE
  rw [ite_eq_left h1, ite_eq_left h2, h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  have := h 0 (by omega)
  rw [Nat.add_zero, Nat.add_zero] at this; rw [this]
theorem Copied.r16 {t' t : ByteArray} {a' a : Nat} (h : Copied t' a' t a 2) (h1 : a' + 2 ≤ t'.size) (h2 : a + 2 ≤ t.size) : baReadU16LE t' a' = baReadU16LE t a := by
  unfold baReadU16LE
  rw [ite_eq_left h1, ite_eq_left h2, h 1 (by omega)]
  have := h 0 (by omega)
  rw [Nat.add_zero, Nat.add_zero] at this; rw [this]
theorem Copied.of64 {t' t : ByteArray} {a' a : Nat} (h : baReadU64LE t' a' = baReadU64LE t a) (h1 : a' + 8 ≤ t'.size) (h2 : a + 8 ≤ t.size) : Copied t' a' t a 8 := fun j hj => ext8 fun i hi => by
  rw [← read64_bit h1 j i hj hi, ← read64_bit h2 j i hj hi, h]

/-- Eight bytes copied; and what lies outside a write stays. -/
theorem copied_w64 {t' t : ByteArray} {a' a : Nat} (h1 : a' + 8 ≤ t'.size) (h2 : a + 8 ≤ t.size) : Copied (baWriteU64LE t' a' (baReadU64LE t a)) a' t a 8 :=
  .of64 (baReadU64LE_write_self _ _ _ h1) (by simpa using h1) h2
theorem kept_w64 (t : ByteArray) (a b n : Nat) (v : UInt64) (h : b + n ≤ a ∨ a + 8 ≤ b) : Copied (baWriteU64LE t a v) b t b n := fun j hj => baWriteU64LE_get!_out _ _ _ _ (by omega)
theorem kept_w32 (t : ByteArray) (a b n : Nat) (v : UInt32) (h : b + n ≤ a ∨ a + 4 ≤ b) : Copied (baWriteU32LE t a v) b t b n := fun j hj => baWriteU32LE_get!_out _ _ _ _ (by omega)
theorem kept_w16 (t : ByteArray) (a b n : Nat) (v : UInt16) (h : b + n ≤ a ∨ a + 2 ≤ b) : Copied (baWriteU16LE t a v) b t b n := fun j hj => baWriteU16LE_get!_out _ _ _ _ (by omega)

theorem r32_kept {t' t : ByteArray} {a : Nat} (h : Copied t' a t a 4) (hs : t'.size = t.size) : baReadU32LE t' a = baReadU32LE t a := by
  by_cases h1 : a + 4 ≤ t.size
  · exact h.r32 (hs ▸ h1) h1
  · unfold baReadU32LE; rw [ite_eq_right h1, ite_eq_right (hs ▸ h1)]
theorem r64_kept {t' t : ByteArray} {a : Nat} (h : Copied t' a t a 8) (hs : t'.size = t.size) : baReadU64LE t' a = baReadU64LE t a := by
  by_cases h1 : a + 8 ≤ t.size
  · exact h.r64 (hs ▸ h1) h1
  · unfold baReadU64LE; rw [ite_eq_right h1, ite_eq_right (hs ▸ h1)]
theorem r16_kept {t' t : ByteArray} {a : Nat} (h : Copied t' a t a 2) (hs : t'.size = t.size) : baReadU16LE t' a = baReadU16LE t a := by
  by_cases h1 : a + 2 ≤ t.size
  · exact h.r16 (hs ▸ h1) h1
  · unfold baReadU16LE; rw [ite_eq_right h1, ite_eq_right (hs ▸ h1)]

/-- The two halves of a word of eight bytes. -/
theorem r64_low {t : ByteArray} {a : Nat} (h : a + 8 ≤ t.size) : (baReadU64LE t a).toUInt32 = baReadU32LE t a := ext32 fun i hi => by
  rw [to32 _ _ hi]; unfold baReadU64LE
  rw [ite_eq_left h, or64, shl64 _ _ (by decide) _ (by omega), to64]; simp [hi, show ¬ (32 ≤ i) by omega]
theorem r64_high {t : ByteArray} {a : Nat} (h : a + 8 ≤ t.size) : (baReadU64LE t a >>> 32).toUInt32 = baReadU32LE t (a + 4) := ext32 fun i hi => by
  rw [to32 _ _ hi, shr64 _ _ (by decide)]; unfold baReadU64LE
  rw [ite_eq_left h, or64, shl64 _ _ (by decide) _ (by show 32 + i < 64; omega), to64, to64]; simp [hi]

/-! ## Appending -/

theorem get_push (t : ByteArray) (x : UInt8) (i : Nat) : (t.push x).get! i = if i = t.size then x else t.get! i := by
  show (t.data.push x)[i]! = if i = t.data.size then x else t.data[i]!
  split
  · rename_i h; subst h; exact (by rw [getElem!_pos _ _ (by rw [Array.size_push]; omega), Array.getElem_push_eq])
  · rename_i h
    by_cases h1 : i < t.data.size
    · rw [getElem!_pos _ i (by rw [Array.size_push]; omega), Array.getElem_push_lt h1, getElem!_pos _ i h1]
    · rw [getElem!_neg _ i (by rw [Array.size_push]; omega), getElem!_neg _ i h1]

theorem add_size (X : ByteArray) (v : UInt64) : (add X v).size = X.size + 8 := by
  unfold add Trjitt.Backend.X64CodeBuf.pushLe64Fast; simp [ByteArray.size_push]
theorem add_kept (X : ByteArray) (v : UInt64) (b n : Nat) (h : b + n ≤ X.size) : Copied (add X v) b X b n := fun j hj => by
  unfold add Trjitt.Backend.X64CodeBuf.pushLe64Fast
  simp only [get_push, ByteArray.size_push]
  repeat rw [ite_eq_right (by omega)]
theorem add_new (X F : ByteArray) (a : Nat) (h : a + 8 ≤ F.size) : Copied (add X (baReadU64LE F a)) X.size F a 8 := fun j hj => by
  have b : ∀ s : UInt64, s.toNat = 8 * j → ((baReadU64LE F a) >>> s).toUInt8 = F.get! (a + j) := fun s hs => ext8 fun i hi => by
    rw [u64_toUInt8_getLsbD _ i hi, shr64 _ _ (by omega), hs]; exact read64_bit h j i hj hi
  have b0 : j = 0 → (baReadU64LE F a).toUInt8 = F.get! (a + j) := fun h0 => ext8 fun i hi => by
    rw [u64_toUInt8_getLsbD _ i hi, ← read64_bit h j i hj hi, h0]; simp
  unfold add Trjitt.Backend.X64CodeBuf.pushLe64Fast
  simp only [get_push, ByteArray.size_push]
  match j, hj with
  | 0, _ =>
    iterate 7 rw [ite_eq_right (by omega)]
    rw [ite_eq_left (by omega)]; exact b0 rfl
  | 1, _ => simp; exact b 8 rfl
  | 2, _ => simp; exact b 16 rfl
  | 3, _ => simp; exact b 24 rfl
  | 4, _ => simp; exact b 32 rfl
  | 5, _ => simp; exact b 40 rfl
  | 6, _ => simp; exact b 48 rfl
  | 7, _ => simp; exact b 56 rfl

theorem add_read (X : ByteArray) (v : UInt64) : baReadU64LE (add X v) X.size = v := by
  have hz : (8 : Nat) ≤ (zeroByteArray 8).size := by simp
  have h := (add_new X (baWriteU64LE (zeroByteArray 8) 0 v) 0 (by simp)).r64 (by rw [add_size]; omega) (by simp)
  rw [baReadU64LE_write_self _ _ _ hz] at h; exact h

end Trjitt.Ir.FlatOptimizer.Fwd
