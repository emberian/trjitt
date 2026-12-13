/-
  Trjitt.Pass.SpillForward
  Universally Verified (`∀ prog`) Single-Pass Stack Store-to-Load Spill Forwarding,
  Extended-Basic-Block (Single-Predecessor) Guard Propagation, Live-Web Dead-Register
  Spill Rescue, Dead-NOP Spill Caching, and Redundant/Overwritten Spill Elimination
  for Solana sBPF v0..v3.

  Zero runtime translation validation, zero `sorry`, zero `bv_decide`, zero `native_decide`,
  strictly `[propext, Classical.choice, Quot.sound]` gated by `#trjitt_verify_axioms`.
-/

import Trjitt.AxiomGate
import Trjitt.Pass.Ir
import Trjitt.Pass.Peephole
import Trjitt.Pass.Pipeline
import Trjitt.Pass.Contract
import Trjitt.Pass.SuperInsn
import Trjitt.Tactics.PassSim

namespace Trjitt.Pass.SpillForward

open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Pass.Peephole
open Trjitt.Pass.Pipeline
open Trjitt.Pass.Contract
open Trjitt.Pass.SuperInsn
open Trjitt.Tactics.PassSim

/-! ## Section 1: Pure-Kernel Byte-Level & `GuestMem` Store-to-Load Theory (`0 bv_decide`) -/

/-- Little-endian byte reader matching `GuestMem.load` / `readRegionBytes` definitionally
    across all four sBPF memory widths (`.b1`, `.b2`, `.b4`, `.b8`). -/
@[inline] def readBytesLE (b : ByteArray) (off : Nat) (w : MemWidth) : UInt64 :=
  match w with
  | .b1 => (b.get! off).toUInt64
  | .b2 => (readU16LE b off).toUInt64
  | .b4 => (readU32LE b off).toUInt64
  | .b8 => readU64LE b off

/-- Width-exact zero-extension mask produced by storing `val` at width `w` and reloading width `w`. -/
@[inline] def maskWidth (w : MemWidth) (val : UInt64) : UInt64 :=
  match w with
  | .b1 => val &&& 0xFF
  | .b2 => val &&& 0xFFFF
  | .b4 => val &&& 0xFFFFFFFF
  | .b8 => val

/-- Static signed-offset interval disjointness for two `Int16`-displaced accesses off the same base. -/
@[inline] def slotDisjoint (off1 : Int16) (w1 : MemWidth) (off2 : Int16) (w2 : MemWidth) : Bool :=
  decide (off1.toInt + (w1.bytes.toNat : Int) ≤ off2.toInt ∨
          off2.toInt + (w2.bytes.toNat : Int) ≤ off1.toInt)

/-! ### 1.1 `ByteArray` `get!` / `set!` Primitives -/

theorem byteArray_get_bang_eq (b : ByteArray) (i : Nat) :
    b.get! i = b.data[i]! := by
  unfold ByteArray.get!
  rfl

theorem byteArray_set_bang_data (b : ByteArray) (i : Nat) (v : UInt8) :
    (b.set! i v).data = b.data.set! i v := by
  unfold ByteArray.set!
  by_cases hi : i < b.size
  · simp [hi, Array.set!, Array.setIfInBounds]
  · simp [hi, Array.set!, Array.setIfInBounds]

theorem byteArray_get_bang_set_bang_self (b : ByteArray) (i : Nat) (v : UInt8) (hi : i < b.size) :
    (b.set! i v).get! i = v := by
  rw [byteArray_get_bang_eq, byteArray_set_bang_data]
  exact getElem_bang_set_bang_self b.data i v hi

theorem byteArray_get_bang_set_bang_ne (b : ByteArray) (i j : Nat) (v : UInt8) (hne : j ≠ i) :
    (b.set! i v).get! j = b.get! j := by
  rw [byteArray_get_bang_eq, byteArray_set_bang_data, byteArray_get_bang_eq]
  exact getElem_bang_set_bang_ne b.data i j v hne

theorem byteArray_set_bang_get_bang_self (b : ByteArray) (i : Nat) :
    b.set! i (b.get! i) = b := by
  cases b with
  | mk data =>
    have hd : (ByteArray.mk data |>.set! i ((ByteArray.mk data).get! i)).data = data := by
      rw [byteArray_set_bang_data, byteArray_get_bang_eq]
      exact array_set_bang_get_bang_self data i
    cases h : ByteArray.mk data |>.set! i ((ByteArray.mk data).get! i) with
    | mk d' =>
      simp only [h] at hd
      subst hd; rfl

theorem byteArray_set_bang_set_bang_self (b : ByteArray) (i : Nat) (v1 v2 : UInt8) :
    (b.set! i v1).set! i v2 = b.set! i v2 := by
  cases h1 : (b.set! i v1).set! i v2 with
  | mk d1 =>
  cases h2 : b.set! i v2 with
  | mk d2 =>
    have hd1 : d1 = (b.data.set! i v1).set! i v2 := by
      have := congrArg ByteArray.data h1
      rw [byteArray_set_bang_data, byteArray_set_bang_data] at this
      exact this.symm
    have hd2 : d2 = b.data.set! i v2 := by
      have := congrArg ByteArray.data h2
      rw [byteArray_set_bang_data] at this
      exact this.symm
    congr 1
    rw [hd1, hd2]
    apply Array.ext
    · simp
    · intro k hk1 hk2
      have hk1' : k < b.data.size := by simpa [array_set_bang_size] using hk1
      rw [← getElem!_pos _ k hk1, ← getElem!_pos _ k hk2]
      by_cases hki : k = i
      · subst hki
        rw [getElem_bang_set_bang_self _ k v2 (by simpa [array_set_bang_size] using hk1'),
            getElem_bang_set_bang_self _ k v2 hk1']
      · rw [getElem_bang_set_bang_ne _ i k v2 hki,
            getElem_bang_set_bang_ne _ i k v1 hki,
            getElem_bang_set_bang_ne _ i k v2 hki]

/-! ### 1.2 Pure-Kernel Bit-Exact Little-Endian Reassembly Lemmas (Zero `bv_decide`) -/

private theorem u16_toBitVec_shiftLeft_lt (a b : UInt16) (hb : b.toNat < 16) :
    (a <<< b).toBitVec = a.toBitVec <<< b.toNat := by
  rw [UInt16.toBitVec_shiftLeft]
  have hmod : b.toNat % 16 = b.toNat := Nat.mod_eq_of_lt hb
  simp [hmod]

private theorem u64_toBitVec_shiftLeft_lt (a b : UInt64) (hb : b.toNat < 64) :
    (a <<< b).toBitVec = a.toBitVec <<< b.toNat := by
  rw [UInt64.toBitVec_shiftLeft]
  have hmod : b.toNat % 64 = b.toNat := Nat.mod_eq_of_lt hb
  simp [hmod]

private theorem u64_toBitVec_shiftRight_lt (a b : UInt64) (hb : b.toNat < 64) :
    (a >>> b).toBitVec = a.toBitVec >>> b.toNat := by
  rw [UInt64.toBitVec_shiftRight]
  have hmod : b.toNat % 64 = b.toNat := Nat.mod_eq_of_lt hb
  simp [hmod]

private theorem u64_toUInt8_getLsbD (x : UInt64) (k : Nat) (hk : k < 8) :
    x.toUInt8.toBitVec.getLsbD k = x.toBitVec.getLsbD k := by
  change (x.toBitVec.setWidth 8).getLsbD k = x.toBitVec.getLsbD k
  simp [hk]

private theorem u64_extract_byte_getLsbD (val : UInt64) (s : UInt64) (hs : s.toNat < 64)
    (k : Nat) (hk : k < 8) :
    (((val >>> s) &&& 0xFF).toUInt8).toBitVec.getLsbD k =
      val.toBitVec.getLsbD (s.toNat + k) := by
  have hff : (0xFF : UInt64).toBitVec.getLsbD k = true := by
    have : ∀ j : Fin 8, (0xFF : UInt64).toBitVec.getLsbD j.val = true := by decide
    exact this ⟨k, hk⟩
  rw [u64_toUInt8_getLsbD _ k hk, UInt64.toBitVec_and, u64_toBitVec_shiftRight_lt val s hs,
      BitVec.getLsbD_and, hff, Bool.and_true, BitVec.getLsbD_ushiftRight, Nat.add_comm]

private theorem u64_low_byte_getLsbD (val : UInt64) (k : Nat) (hk : k < 8) :
    ((val &&& 0xFF).toUInt8).toBitVec.getLsbD k = val.toBitVec.getLsbD k := by
  have hff : (0xFF : UInt64).toBitVec.getLsbD k = true := by
    have : ∀ j : Fin 8, (0xFF : UInt64).toBitVec.getLsbD j.val = true := by decide
    exact this ⟨k, hk⟩
  rw [u64_toUInt8_getLsbD _ k hk, UInt64.toBitVec_and, BitVec.getLsbD_and, hff, Bool.and_true]

private theorem u32_toBitVec_shiftLeft_lt (a b : UInt32) (hb : b.toNat < 32) :
    (a <<< b).toBitVec = a.toBitVec <<< b.toNat := by
  rw [UInt32.toBitVec_shiftLeft]
  have hmod : b.toNat % 32 = b.toNat := Nat.mod_eq_of_lt hb
  simp [hmod]

private theorem bv_getLsbD_ge {w : Nat} (x : BitVec w) {i : Nat} (hi : w ≤ i) :
    x.getLsbD i = false := by
  simp only [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hi))

private theorem u8_toUInt64_getLsbD (x : UInt8) (i : Nat) :
    x.toUInt64.toBitVec.getLsbD i = (decide (i < 8) && x.toBitVec.getLsbD i) := by
  change (x.toBitVec.setWidth 64).getLsbD i = _
  rw [BitVec.getLsbD_setWidth]
  by_cases hi : i < 8
  · simp [hi, show i < 64 by omega]
  · simp [hi, bv_getLsbD_ge x.toBitVec (i := i) (by omega)]

private theorem u8_toUInt16_getLsbD (x : UInt8) (i : Nat) :
    x.toUInt16.toBitVec.getLsbD i = (decide (i < 8) && x.toBitVec.getLsbD i) := by
  change (x.toBitVec.setWidth 16).getLsbD i = _
  rw [BitVec.getLsbD_setWidth]
  by_cases hi : i < 8
  · simp [hi, show i < 16 by omega]
  · simp [hi, bv_getLsbD_ge x.toBitVec (i := i) (by omega)]

private theorem u8_toUInt32_getLsbD (x : UInt8) (i : Nat) :
    x.toUInt32.toBitVec.getLsbD i = (decide (i < 8) && x.toBitVec.getLsbD i) := by
  change (x.toBitVec.setWidth 32).getLsbD i = _
  rw [BitVec.getLsbD_setWidth]
  by_cases hi : i < 8
  · simp [hi, show i < 32 by omega]
  · simp [hi, bv_getLsbD_ge x.toBitVec (i := i) (by omega)]

private theorem u16_toUInt64_getLsbD (x : UInt16) (i : Nat) :
    x.toUInt64.toBitVec.getLsbD i = (decide (i < 16) && x.toBitVec.getLsbD i) := by
  change (x.toBitVec.setWidth 64).getLsbD i = _
  rw [BitVec.getLsbD_setWidth]
  by_cases hi : i < 16
  · simp [hi, show i < 64 by omega]
  · simp [hi, bv_getLsbD_ge x.toBitVec (i := i) (by omega)]

private theorem u32_toUInt64_getLsbD (x : UInt32) (i : Nat) :
    x.toUInt64.toBitVec.getLsbD i = (decide (i < 32) && x.toBitVec.getLsbD i) := by
  change (x.toBitVec.setWidth 64).getLsbD i = _
  rw [BitVec.getLsbD_setWidth]
  by_cases hi : i < 32
  · simp [hi, show i < 64 by omega]
  · simp [hi, bv_getLsbD_ge x.toBitVec (i := i) (by omega)]

private theorem mask_ff_getLsbD (i : Nat) (hi : i < 64) :
    (0xFF : UInt64).toBitVec.getLsbD i = decide (i < 8) := by
  have : ∀ j : Fin 64, (0xFF : UInt64).toBitVec.getLsbD j.val = decide (j.val < 8) := by decide
  exact this ⟨i, hi⟩

private theorem mask_ffff_getLsbD (i : Nat) (hi : i < 64) :
    (0xFFFF : UInt64).toBitVec.getLsbD i = decide (i < 16) := by
  have : ∀ j : Fin 64, (0xFFFF : UInt64).toBitVec.getLsbD j.val = decide (j.val < 16) := by decide
  exact this ⟨i, hi⟩

private theorem mask_ffffffff_getLsbD (i : Nat) (hi : i < 64) :
    (0xFFFFFFFF : UInt64).toBitVec.getLsbD i = decide (i < 32) := by
  have : ∀ j : Fin 64, (0xFFFFFFFF : UInt64).toBitVec.getLsbD j.val = decide (j.val < 32) := by decide
  exact this ⟨i, hi⟩

private theorem readU16LE_getLsbD (b : ByteArray) (off i : Nat) :
    (readU16LE b off).toUInt64.toBitVec.getLsbD i =
      if i < 8 then (b.get! off).toBitVec.getLsbD i
      else if i < 16 then (b.get! (off + 1)).toBitVec.getLsbD (i - 8)
      else false := by
  unfold readU16LE
  rw [u16_toUInt64_getLsbD, UInt16.toBitVec_or,
      u16_toBitVec_shiftLeft_lt _ 8 (by decide),
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      u8_toUInt16_getLsbD, u8_toUInt16_getLsbD]
  have h8 : (8 : UInt16).toNat = 8 := rfl
  rw [h8]
  by_cases hlt8 : i < 8
  · simp [hlt8, show i < 16 by omega]
  · by_cases hlt16 : i < 16
    · simp [hlt8, hlt16, show i - 8 < 8 by omega]
    · simp [hlt8, hlt16]

private theorem readU32LE_getLsbD (b : ByteArray) (off i : Nat) :
    (readU32LE b off).toUInt64.toBitVec.getLsbD i =
      if i < 8 then (b.get! off).toBitVec.getLsbD i
      else if i < 16 then (b.get! (off + 1)).toBitVec.getLsbD (i - 8)
      else if i < 24 then (b.get! (off + 2)).toBitVec.getLsbD (i - 16)
      else if i < 32 then (b.get! (off + 3)).toBitVec.getLsbD (i - 24)
      else false := by
  unfold readU32LE
  rw [u32_toUInt64_getLsbD, UInt32.toBitVec_or, UInt32.toBitVec_or, UInt32.toBitVec_or,
      u32_toBitVec_shiftLeft_lt _ 8 (by decide),
      u32_toBitVec_shiftLeft_lt _ 16 (by decide),
      u32_toBitVec_shiftLeft_lt _ 24 (by decide),
      BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft,
      u8_toUInt32_getLsbD, u8_toUInt32_getLsbD, u8_toUInt32_getLsbD, u8_toUInt32_getLsbD]
  have h8 : (8 : UInt32).toNat = 8 := rfl
  have h16 : (16 : UInt32).toNat = 16 := rfl
  have h24 : (24 : UInt32).toNat = 24 := rfl
  rw [h8, h16, h24]
  by_cases hlt8 : i < 8
  · simp [hlt8, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega]
  · by_cases hlt16 : i < 16
    · simp [hlt8, hlt16, show i < 24 by omega, show i < 32 by omega, show i - 8 < 8 by omega]
    · by_cases hlt24 : i < 24
      · simp [hlt8, hlt16, hlt24, show i < 32 by omega,
              show ¬ (i - 8 < 8) by omega, show i - 16 < 8 by omega]
      · by_cases hlt32 : i < 32
        · simp [hlt8, hlt16, hlt24, hlt32,
                show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega, show i - 24 < 8 by omega]
        · simp [hlt8, hlt16, hlt24, hlt32]

private theorem readU64LE_getLsbD (b : ByteArray) (off i : Nat) (hi : i < 64) :
    (readU64LE b off).toBitVec.getLsbD i =
      if i < 8 then (b.get! off).toBitVec.getLsbD i
      else if i < 16 then (b.get! (off + 1)).toBitVec.getLsbD (i - 8)
      else if i < 24 then (b.get! (off + 2)).toBitVec.getLsbD (i - 16)
      else if i < 32 then (b.get! (off + 3)).toBitVec.getLsbD (i - 24)
      else if i < 40 then (b.get! (off + 4)).toBitVec.getLsbD (i - 32)
      else if i < 48 then (b.get! (off + 5)).toBitVec.getLsbD (i - 40)
      else if i < 56 then (b.get! (off + 6)).toBitVec.getLsbD (i - 48)
      else (b.get! (off + 7)).toBitVec.getLsbD (i - 56) := by
  unfold readU64LE
  rw [UInt64.toBitVec_or, u64_toBitVec_shiftLeft_lt _ 32 (by decide),
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      readU32LE_getLsbD, readU32LE_getLsbD]
  have h32 : (32 : UInt64).toNat = 32 := rfl
  rw [h32]
  have ha5 : off + 4 + 1 = off + 5 := by omega
  have ha6 : off + 4 + 2 = off + 6 := by omega
  have ha7 : off + 4 + 3 = off + 7 := by omega
  rw [ha5, ha6, ha7]
  by_cases h8 : i < 8
  · simp [h8, show i < 32 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i < 32 by omega]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, show i < 32 by omega]
      · by_cases h32' : i < 32
        · simp [h8, h16, h24, h32']
        · by_cases h40 : i < 40
          · simp [h8, h16, h24, h32', h40, hi, show i - 32 < 8 by omega]
          · by_cases h48 : i < 48
            · simp [h8, h16, h24, h32', h40, h48, hi,
                    show ¬ (i - 32 < 8) by omega, show i - 32 < 16 by omega,
                    show i - 32 - 8 = i - 40 by omega]
            · by_cases h56 : i < 56
              · simp [h8, h16, h24, h32', h40, h48, h56, hi,
                      show ¬ (i - 32 < 8) by omega, show ¬ (i - 32 < 16) by omega,
                      show i - 32 < 24 by omega, show i - 32 - 16 = i - 48 by omega]
              · simp [h8, h16, h24, h32', h40, h48, h56, hi,
                      show ¬ (i - 32 < 8) by omega, show ¬ (i - 32 < 16) by omega,
                      show ¬ (i - 32 < 24) by omega, show i - 32 < 32 by omega,
                      show i - 32 - 24 = i - 56 by omega]

/-! ### 1.3 Core `ByteArray` Store-to-Load, Disjointness, Overwrite & Idempotence Theorems -/

/-- **Store-to-Load Same-Slot Exactness (`readBytesLE_writeBytesLE_same`):**
    Across all 4 sBPF memory widths (`.b1`, `.b2`, `.b4`, `.b8`), reading back `w` bytes
    immediately after writing `val` at in-bounds offset `off` yields exact `maskWidth w val`. -/
theorem readBytesLE_writeBytesLE_same (b : ByteArray) (off : Nat) (w : MemWidth) (val : UInt64)
    (hbounds : off + w.bytes.toNat ≤ b.size) :
    readBytesLE (writeBytesLE b off w val) off w = maskWidth w val := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases w with
  | b1 =>
    have h0 : off < b.size := by simp [MemWidth.bytes] at hbounds; omega
    simp only [readBytesLE, writeBytesLE, maskWidth, byteArray_get_bang_set_bang_self b off _ h0,
      u8_toUInt64_getLsbD, UInt64.toBitVec_and, BitVec.getLsbD_and, mask_ff_getLsbD i hi]
    by_cases h8 : i < 8
    · simp only [h8, decide_true, Bool.true_and, Bool.and_true]
      exact u64_low_byte_getLsbD val i h8
    · simp [h8]
  | b2 =>
    have hsz : off + 2 ≤ b.size := by simpa [MemWidth.bytes] using hbounds
    simp only [readBytesLE, maskWidth, readU16LE_getLsbD,
      UInt64.toBitVec_and, BitVec.getLsbD_and, mask_ffff_getLsbD i hi]
    simp only [writeBytesLE]
    rw [byteArray_get_bang_set_bang_ne _ (off + 1) off _ (by omega),
        byteArray_get_bang_set_bang_self b off _ (by omega),
        byteArray_get_bang_set_bang_self _ (off + 1) _ (by simp [ByteArray.size_set!]; omega)]
    by_cases h8 : i < 8
    · simp only [h8, show i < 16 by omega, ↓reduceIte, decide_true, Bool.and_true]
      exact u64_low_byte_getLsbD val i h8
    · by_cases h16 : i < 16
      · simp only [h8, h16, ↓reduceIte, decide_true, Bool.and_true]
        have h := u64_extract_byte_getLsbD val 8 (by decide) (i - 8) (by omega)
        have hadd : (8 : UInt64).toNat + (i - 8) = i := by change 8 + (i - 8) = i; omega
        rw [hadd] at h; exact h
      · simp [h8, h16]
  | b4 =>
    have hsz : off + 4 ≤ b.size := by simpa [MemWidth.bytes] using hbounds
    simp only [readBytesLE, maskWidth, readU32LE_getLsbD,
      UInt64.toBitVec_and, BitVec.getLsbD_and, mask_ffffffff_getLsbD i hi]
    simp only [writeBytesLE]
    rw [byteArray_get_bang_set_bang_ne _ (off + 3) off _ (by omega),
        byteArray_get_bang_set_bang_ne _ (off + 2) off _ (by omega),
        byteArray_get_bang_set_bang_ne _ (off + 1) off _ (by omega),
        byteArray_get_bang_set_bang_self b off _ (by omega),
        byteArray_get_bang_set_bang_ne _ (off + 3) (off + 1) _ (by omega),
        byteArray_get_bang_set_bang_ne _ (off + 2) (off + 1) _ (by omega),
        byteArray_get_bang_set_bang_self _ (off + 1) _ (by simp [ByteArray.size_set!]; omega),
        byteArray_get_bang_set_bang_ne _ (off + 3) (off + 2) _ (by omega),
        byteArray_get_bang_set_bang_self _ (off + 2) _ (by simp [ByteArray.size_set!]; omega),
        byteArray_get_bang_set_bang_self _ (off + 3) _ (by simp [ByteArray.size_set!]; omega)]
    by_cases h8 : i < 8
    · simp only [h8, show i < 32 by omega, ↓reduceIte, decide_true, Bool.and_true]
      exact u64_low_byte_getLsbD val i h8
    · by_cases h16 : i < 16
      · simp only [h8, h16, show i < 32 by omega, ↓reduceIte, decide_true, Bool.and_true]
        have h := u64_extract_byte_getLsbD val 8 (by decide) (i - 8) (by omega)
        have hadd : (8 : UInt64).toNat + (i - 8) = i := by change 8 + (i - 8) = i; omega
        rw [hadd] at h; exact h
      · by_cases h24 : i < 24
        · simp only [h8, h16, h24, show i < 32 by omega, ↓reduceIte, decide_true, Bool.and_true]
          have h := u64_extract_byte_getLsbD val 16 (by decide) (i - 16) (by omega)
          have hadd : (16 : UInt64).toNat + (i - 16) = i := by change 16 + (i - 16) = i; omega
          rw [hadd] at h; exact h
        · by_cases h32 : i < 32
          · simp only [h8, h16, h24, h32, ↓reduceIte, decide_true, Bool.and_true]
            have h := u64_extract_byte_getLsbD val 24 (by decide) (i - 24) (by omega)
            have hadd : (24 : UInt64).toNat + (i - 24) = i := by change 24 + (i - 24) = i; omega
            rw [hadd] at h; exact h
          · simp [h8, h16, h24, h32]
  | b8 =>
    have hsz : off + 8 ≤ b.size := by simpa [MemWidth.bytes] using hbounds
    simp only [readBytesLE, maskWidth, readU64LE_getLsbD _ off i hi]
    simp only [writeBytesLE]
    by_cases h8 : i < 8
    · simp only [h8, ↓reduceIte]
      rw [byteArray_get_bang_set_bang_ne _ (off + 7) off _ (by omega),
          byteArray_get_bang_set_bang_ne _ (off + 6) off _ (by omega),
          byteArray_get_bang_set_bang_ne _ (off + 5) off _ (by omega),
          byteArray_get_bang_set_bang_ne _ (off + 4) off _ (by omega),
          byteArray_get_bang_set_bang_ne _ (off + 3) off _ (by omega),
          byteArray_get_bang_set_bang_ne _ (off + 2) off _ (by omega),
          byteArray_get_bang_set_bang_ne _ (off + 1) off _ (by omega),
          byteArray_get_bang_set_bang_self b off _ (by omega)]
      exact u64_low_byte_getLsbD val i h8
    · by_cases h16 : i < 16
      · simp only [h8, h16, ↓reduceIte]
        rw [byteArray_get_bang_set_bang_ne _ (off + 7) (off + 1) _ (by omega),
            byteArray_get_bang_set_bang_ne _ (off + 6) (off + 1) _ (by omega),
            byteArray_get_bang_set_bang_ne _ (off + 5) (off + 1) _ (by omega),
            byteArray_get_bang_set_bang_ne _ (off + 4) (off + 1) _ (by omega),
            byteArray_get_bang_set_bang_ne _ (off + 3) (off + 1) _ (by omega),
            byteArray_get_bang_set_bang_ne _ (off + 2) (off + 1) _ (by omega),
            byteArray_get_bang_set_bang_self _ (off + 1) _ (by simp [ByteArray.size_set!]; omega)]
        have h := u64_extract_byte_getLsbD val 8 (by decide) (i - 8) (by omega)
        have hadd : (8 : UInt64).toNat + (i - 8) = i := by change 8 + (i - 8) = i; omega
        rw [hadd] at h; exact h
      · by_cases h24 : i < 24
        · simp only [h8, h16, h24, ↓reduceIte]
          rw [byteArray_get_bang_set_bang_ne _ (off + 7) (off + 2) _ (by omega),
              byteArray_get_bang_set_bang_ne _ (off + 6) (off + 2) _ (by omega),
              byteArray_get_bang_set_bang_ne _ (off + 5) (off + 2) _ (by omega),
              byteArray_get_bang_set_bang_ne _ (off + 4) (off + 2) _ (by omega),
              byteArray_get_bang_set_bang_ne _ (off + 3) (off + 2) _ (by omega),
              byteArray_get_bang_set_bang_self _ (off + 2) _ (by simp [ByteArray.size_set!]; omega)]
          have h := u64_extract_byte_getLsbD val 16 (by decide) (i - 16) (by omega)
          have hadd : (16 : UInt64).toNat + (i - 16) = i := by change 16 + (i - 16) = i; omega
          rw [hadd] at h; exact h
        · by_cases h32 : i < 32
          · simp only [h8, h16, h24, h32, ↓reduceIte]
            rw [byteArray_get_bang_set_bang_ne _ (off + 7) (off + 3) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 6) (off + 3) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 5) (off + 3) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 4) (off + 3) _ (by omega),
                byteArray_get_bang_set_bang_self _ (off + 3) _ (by simp [ByteArray.size_set!]; omega)]
            have h := u64_extract_byte_getLsbD val 24 (by decide) (i - 24) (by omega)
            have hadd : (24 : UInt64).toNat + (i - 24) = i := by change 24 + (i - 24) = i; omega
            rw [hadd] at h; exact h
          · by_cases h40 : i < 40
            · simp only [h8, h16, h24, h32, h40, ↓reduceIte]
              rw [byteArray_get_bang_set_bang_ne _ (off + 7) (off + 4) _ (by omega),
                  byteArray_get_bang_set_bang_ne _ (off + 6) (off + 4) _ (by omega),
                  byteArray_get_bang_set_bang_ne _ (off + 5) (off + 4) _ (by omega),
                  byteArray_get_bang_set_bang_self _ (off + 4) _ (by simp [ByteArray.size_set!]; omega)]
              have h := u64_extract_byte_getLsbD val 32 (by decide) (i - 32) (by omega)
              have hadd : (32 : UInt64).toNat + (i - 32) = i := by change 32 + (i - 32) = i; omega
              rw [hadd] at h; exact h
            · by_cases h48 : i < 48
              · simp only [h8, h16, h24, h32, h40, h48, ↓reduceIte]
                rw [byteArray_get_bang_set_bang_ne _ (off + 7) (off + 5) _ (by omega),
                    byteArray_get_bang_set_bang_ne _ (off + 6) (off + 5) _ (by omega),
                    byteArray_get_bang_set_bang_self _ (off + 5) _ (by simp [ByteArray.size_set!]; omega)]
                have h := u64_extract_byte_getLsbD val 40 (by decide) (i - 40) (by omega)
                have hadd : (40 : UInt64).toNat + (i - 40) = i := by change 40 + (i - 40) = i; omega
                rw [hadd] at h; exact h
              · by_cases h56 : i < 56
                · simp only [h8, h16, h24, h32, h40, h48, h56, ↓reduceIte]
                  rw [byteArray_get_bang_set_bang_ne _ (off + 7) (off + 6) _ (by omega),
                      byteArray_get_bang_set_bang_self _ (off + 6) _ (by simp [ByteArray.size_set!]; omega)]
                  have h := u64_extract_byte_getLsbD val 48 (by decide) (i - 48) (by omega)
                  have hadd : (48 : UInt64).toNat + (i - 48) = i := by change 48 + (i - 48) = i; omega
                  rw [hadd] at h; exact h
                · simp only [h8, h16, h24, h32, h40, h48, h56, ↓reduceIte]
                  rw [byteArray_get_bang_set_bang_self _ (off + 7) _ (by simp [ByteArray.size_set!]; omega)]
                  have h := u64_extract_byte_getLsbD val 56 (by decide) (i - 56) (by omega)
                  have hadd : (56 : UInt64).toNat + (i - 56) = i := by change 56 + (i - 56) = i; omega
                  rw [hadd] at h; exact h

private theorem writeBytesLE_get_bang_outside (b : ByteArray) (off2 k : Nat) (w2 : MemWidth) (val : UInt64)
    (hout : k < off2 ∨ off2 + w2.bytes.toNat ≤ k) :
    (writeBytesLE b off2 w2 val).get! k = b.get! k := by
  cases w2 with
  | b1 =>
    have hne : k ≠ off2 := by simp [MemWidth.bytes] at hout; omega
    exact byteArray_get_bang_set_bang_ne b off2 k _ hne
  | b2 =>
    have h : k < off2 ∨ off2 + 2 ≤ k := by simpa [MemWidth.bytes] using hout
    simp only [writeBytesLE]
    rw [byteArray_get_bang_set_bang_ne _ (off2 + 1) k _ (by omega),
        byteArray_get_bang_set_bang_ne _ off2 k _ (by omega)]
  | b4 =>
    have h : k < off2 ∨ off2 + 4 ≤ k := by simpa [MemWidth.bytes] using hout
    simp only [writeBytesLE]
    rw [byteArray_get_bang_set_bang_ne _ (off2 + 3) k _ (by omega),
        byteArray_get_bang_set_bang_ne _ (off2 + 2) k _ (by omega),
        byteArray_get_bang_set_bang_ne _ (off2 + 1) k _ (by omega),
        byteArray_get_bang_set_bang_ne _ off2 k _ (by omega)]
  | b8 =>
    have h : k < off2 ∨ off2 + 8 ≤ k := by simpa [MemWidth.bytes] using hout
    simp only [writeBytesLE]
    rw [byteArray_get_bang_set_bang_ne _ (off2 + 7) k _ (by omega),
        byteArray_get_bang_set_bang_ne _ (off2 + 6) k _ (by omega),
        byteArray_get_bang_set_bang_ne _ (off2 + 5) k _ (by omega),
        byteArray_get_bang_set_bang_ne _ (off2 + 4) k _ (by omega),
        byteArray_get_bang_set_bang_ne _ (off2 + 3) k _ (by omega),
        byteArray_get_bang_set_bang_ne _ (off2 + 2) k _ (by omega),
        byteArray_get_bang_set_bang_ne _ (off2 + 1) k _ (by omega),
        byteArray_get_bang_set_bang_ne _ off2 k _ (by omega)]

/-- **Store-to-Load Disjoint-Range Frame Lemma (`readBytesLE_writeBytesLE_disjoint`):**
    Writing width `w2` at `off2` never alters reading width `w1` at any disjoint `off1`
    across all 16 combinations of `w1, w2 ∈ {.b1, .b2, .b4, .b8}`! -/
theorem readBytesLE_writeBytesLE_disjoint (b : ByteArray) (off1 off2 : Nat)
    (w1 w2 : MemWidth) (val : UInt64)
    (hdisj : off1 + w1.bytes.toNat ≤ off2 ∨ off2 + w2.bytes.toNat ≤ off1) :
    readBytesLE (writeBytesLE b off2 w2 val) off1 w1 = readBytesLE b off1 w1 := by
  have hbyte : ∀ k, off1 ≤ k → k < off1 + w1.bytes.toNat →
      (writeBytesLE b off2 w2 val).get! k = b.get! k := by
    intro k hk1 hk2
    apply writeBytesLE_get_bang_outside
    rcases hdisj with h | h <;> omega
  cases w1 with
  | b1 =>
    simp only [readBytesLE]
    rw [hbyte off1 (Nat.le_refl _) (by simp [MemWidth.bytes])]
  | b2 =>
    simp only [readBytesLE, readU16LE]
    rw [hbyte off1 (by omega) (by simp [MemWidth.bytes]),
        hbyte (off1 + 1) (by omega) (by simp [MemWidth.bytes])]
  | b4 =>
    simp only [readBytesLE, readU32LE]
    rw [hbyte off1 (by omega) (by simp [MemWidth.bytes]),
        hbyte (off1 + 1) (by omega) (by simp [MemWidth.bytes]),
        hbyte (off1 + 2) (by omega) (by simp [MemWidth.bytes]),
        hbyte (off1 + 3) (by omega) (by simp [MemWidth.bytes])]
  | b8 =>
    simp only [readBytesLE, readU64LE, readU32LE]
    rw [hbyte off1 (by omega) (by simp [MemWidth.bytes]),
        hbyte (off1 + 1) (by omega) (by simp [MemWidth.bytes]),
        hbyte (off1 + 2) (by omega) (by simp [MemWidth.bytes]),
        hbyte (off1 + 3) (by omega) (by simp [MemWidth.bytes]),
        hbyte (off1 + 4) (by omega) (by simp [MemWidth.bytes]),
        hbyte (off1 + 4 + 1) (by omega) (by simp [MemWidth.bytes]),
        hbyte (off1 + 4 + 2) (by omega) (by simp [MemWidth.bytes]),
        hbyte (off1 + 4 + 3) (by omega) (by simp [MemWidth.bytes])]

/-- **Dead-Store Overwrite Law (`writeBytesLE_overwrite_same`):**
    Writing `v2` at `(off, w)` completely overwrites any earlier write `v1` at `(off, w)`. -/
theorem writeBytesLE_overwrite_same (b : ByteArray) (off : Nat) (w : MemWidth) (v1 v2 : UInt64) :
    writeBytesLE (writeBytesLE b off w v1) off w v2 = writeBytesLE b off w v2 := by
  have hdata : (writeBytesLE (writeBytesLE b off w v1) off w v2).data =
      (writeBytesLE b off w v2).data := by
    apply Array.ext
    · have h1 : (writeBytesLE (writeBytesLE b off w v1) off w v2).size = b.size := by
        rw [writeBytesLE_size, writeBytesLE_size]
      have h2 : (writeBytesLE b off w v2).size = b.size := writeBytesLE_size b off w v2
      exact h1.trans h2.symm
    · intro k hk1 hk2
      have hk2' : k < (writeBytesLE b off w v2).size := hk2
      rw [← getElem!_pos _ k hk1, ← getElem!_pos _ k hk2,
          ← byteArray_get_bang_eq, ← byteArray_get_bang_eq]
      by_cases hin : off ≤ k ∧ k < off + w.bytes.toNat
      · have hb : k < b.size := by rwa [writeBytesLE_size] at hk2'
        cases w with
        | b1 =>
          have heq : k = off := by simp [MemWidth.bytes] at hin; omega
          subst heq
          simp only [writeBytesLE]
          rw [byteArray_get_bang_set_bang_self _ k _ (by simp [ByteArray.size_set!]; exact hb),
              byteArray_get_bang_set_bang_self _ k _ hb]
        | b2 =>
          have hkr : k = off ∨ k = off + 1 := by simp [MemWidth.bytes] at hin; omega
          simp only [writeBytesLE]
          rcases hkr with rfl | rfl
          · rw [byteArray_get_bang_set_bang_ne _ (k + 1) k _ (by omega),
                byteArray_get_bang_set_bang_self _ k _ (by simp [ByteArray.size_set!]; exact hb),
                byteArray_get_bang_set_bang_ne _ (k + 1) k _ (by omega),
                byteArray_get_bang_set_bang_self _ k _ hb]
          · rw [byteArray_get_bang_set_bang_self _ (off + 1) _ (by simp [ByteArray.size_set!]; exact hb),
                byteArray_get_bang_set_bang_self _ (off + 1) _ (by simp [ByteArray.size_set!]; exact hb)]
        | b4 =>
          have hkr : k = off ∨ k = off + 1 ∨ k = off + 2 ∨ k = off + 3 := by
            simp [MemWidth.bytes] at hin; omega
          simp only [writeBytesLE]
          rcases hkr with rfl | rfl | rfl | rfl
          · rw [byteArray_get_bang_set_bang_ne _ (k + 3) k _ (by omega),
                byteArray_get_bang_set_bang_ne _ (k + 2) k _ (by omega),
                byteArray_get_bang_set_bang_ne _ (k + 1) k _ (by omega),
                byteArray_get_bang_set_bang_self _ k _ (by simp [ByteArray.size_set!]; exact hb),
                byteArray_get_bang_set_bang_ne _ (k + 3) k _ (by omega),
                byteArray_get_bang_set_bang_ne _ (k + 2) k _ (by omega),
                byteArray_get_bang_set_bang_ne _ (k + 1) k _ (by omega),
                byteArray_get_bang_set_bang_self _ k _ hb]
          · rw [byteArray_get_bang_set_bang_ne _ (off + 3) (off + 1) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 2) (off + 1) _ (by omega),
                byteArray_get_bang_set_bang_self _ (off + 1) _ (by simp [ByteArray.size_set!]; exact hb),
                byteArray_get_bang_set_bang_ne _ (off + 3) (off + 1) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 2) (off + 1) _ (by omega),
                byteArray_get_bang_set_bang_self _ (off + 1) _ (by simp [ByteArray.size_set!]; exact hb)]
          · rw [byteArray_get_bang_set_bang_ne _ (off + 3) (off + 2) _ (by omega),
                byteArray_get_bang_set_bang_self _ (off + 2) _ (by simp [ByteArray.size_set!]; exact hb),
                byteArray_get_bang_set_bang_ne _ (off + 3) (off + 2) _ (by omega),
                byteArray_get_bang_set_bang_self _ (off + 2) _ (by simp [ByteArray.size_set!]; exact hb)]
          · rw [byteArray_get_bang_set_bang_self _ (off + 3) _ (by simp [ByteArray.size_set!]; exact hb),
                byteArray_get_bang_set_bang_self _ (off + 3) _ (by simp [ByteArray.size_set!]; exact hb)]
        | b8 =>
          have hkr : k = off ∨ k = off + 1 ∨ k = off + 2 ∨ k = off + 3 ∨
                     k = off + 4 ∨ k = off + 5 ∨ k = off + 6 ∨ k = off + 7 := by
            simp [MemWidth.bytes] at hin; omega
          simp only [writeBytesLE]
          rcases hkr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [byteArray_get_bang_set_bang_ne _ (k + 7) k _ (by omega),
                byteArray_get_bang_set_bang_ne _ (k + 6) k _ (by omega),
                byteArray_get_bang_set_bang_ne _ (k + 5) k _ (by omega),
                byteArray_get_bang_set_bang_ne _ (k + 4) k _ (by omega),
                byteArray_get_bang_set_bang_ne _ (k + 3) k _ (by omega),
                byteArray_get_bang_set_bang_ne _ (k + 2) k _ (by omega),
                byteArray_get_bang_set_bang_ne _ (k + 1) k _ (by omega),
                byteArray_get_bang_set_bang_self _ k _ (by simp [ByteArray.size_set!]; exact hb),
                byteArray_get_bang_set_bang_ne _ (k + 7) k _ (by omega),
                byteArray_get_bang_set_bang_ne _ (k + 6) k _ (by omega),
                byteArray_get_bang_set_bang_ne _ (k + 5) k _ (by omega),
                byteArray_get_bang_set_bang_ne _ (k + 4) k _ (by omega),
                byteArray_get_bang_set_bang_ne _ (k + 3) k _ (by omega),
                byteArray_get_bang_set_bang_ne _ (k + 2) k _ (by omega),
                byteArray_get_bang_set_bang_ne _ (k + 1) k _ (by omega),
                byteArray_get_bang_set_bang_self _ k _ hb]
          · rw [byteArray_get_bang_set_bang_ne _ (off + 7) (off + 1) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 6) (off + 1) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 5) (off + 1) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 4) (off + 1) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 3) (off + 1) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 2) (off + 1) _ (by omega),
                byteArray_get_bang_set_bang_self _ (off + 1) _ (by simp [ByteArray.size_set!]; exact hb),
                byteArray_get_bang_set_bang_ne _ (off + 7) (off + 1) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 6) (off + 1) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 5) (off + 1) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 4) (off + 1) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 3) (off + 1) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 2) (off + 1) _ (by omega),
                byteArray_get_bang_set_bang_self _ (off + 1) _ (by simp [ByteArray.size_set!]; exact hb)]
          · rw [byteArray_get_bang_set_bang_ne _ (off + 7) (off + 2) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 6) (off + 2) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 5) (off + 2) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 4) (off + 2) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 3) (off + 2) _ (by omega),
                byteArray_get_bang_set_bang_self _ (off + 2) _ (by simp [ByteArray.size_set!]; exact hb),
                byteArray_get_bang_set_bang_ne _ (off + 7) (off + 2) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 6) (off + 2) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 5) (off + 2) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 4) (off + 2) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 3) (off + 2) _ (by omega),
                byteArray_get_bang_set_bang_self _ (off + 2) _ (by simp [ByteArray.size_set!]; exact hb)]
          · rw [byteArray_get_bang_set_bang_ne _ (off + 7) (off + 3) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 6) (off + 3) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 5) (off + 3) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 4) (off + 3) _ (by omega),
                byteArray_get_bang_set_bang_self _ (off + 3) _ (by simp [ByteArray.size_set!]; exact hb),
                byteArray_get_bang_set_bang_ne _ (off + 7) (off + 3) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 6) (off + 3) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 5) (off + 3) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 4) (off + 3) _ (by omega),
                byteArray_get_bang_set_bang_self _ (off + 3) _ (by simp [ByteArray.size_set!]; exact hb)]
          · rw [byteArray_get_bang_set_bang_ne _ (off + 7) (off + 4) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 6) (off + 4) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 5) (off + 4) _ (by omega),
                byteArray_get_bang_set_bang_self _ (off + 4) _ (by simp [ByteArray.size_set!]; exact hb),
                byteArray_get_bang_set_bang_ne _ (off + 7) (off + 4) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 6) (off + 4) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 5) (off + 4) _ (by omega),
                byteArray_get_bang_set_bang_self _ (off + 4) _ (by simp [ByteArray.size_set!]; exact hb)]
          · rw [byteArray_get_bang_set_bang_ne _ (off + 7) (off + 5) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 6) (off + 5) _ (by omega),
                byteArray_get_bang_set_bang_self _ (off + 5) _ (by simp [ByteArray.size_set!]; exact hb),
                byteArray_get_bang_set_bang_ne _ (off + 7) (off + 5) _ (by omega),
                byteArray_get_bang_set_bang_ne _ (off + 6) (off + 5) _ (by omega),
                byteArray_get_bang_set_bang_self _ (off + 5) _ (by simp [ByteArray.size_set!]; exact hb)]
          · rw [byteArray_get_bang_set_bang_ne _ (off + 7) (off + 6) _ (by omega),
                byteArray_get_bang_set_bang_self _ (off + 6) _ (by simp [ByteArray.size_set!]; exact hb),
                byteArray_get_bang_set_bang_ne _ (off + 7) (off + 6) _ (by omega),
                byteArray_get_bang_set_bang_self _ (off + 6) _ (by simp [ByteArray.size_set!]; exact hb)]
          · rw [byteArray_get_bang_set_bang_self _ (off + 7) _ (by simp [ByteArray.size_set!]; exact hb),
                byteArray_get_bang_set_bang_self _ (off + 7) _ (by simp [ByteArray.size_set!]; exact hb)]
      · have hout : k < off ∨ off + w.bytes.toNat ≤ k := by omega
        rw [writeBytesLE_get_bang_outside _ off k w v2 hout,
            writeBytesLE_get_bang_outside _ off k w v1 hout,
            writeBytesLE_get_bang_outside _ off k w v2 hout]
  cases h1 : writeBytesLE (writeBytesLE b off w v1) off w v2 with
  | mk d1 =>
  cases h2 : writeBytesLE b off w v2 with
  | mk d2 =>
    rw [h1, h2] at hdata
    simp only at hdata
    subst hdata; rfl

/-- Helper: extract a matching byte from `readBytesLE b off w = maskWidth w val`. -/
private theorem byte_eq_of_readBytesLE_eq (b : ByteArray) (off : Nat) (w : MemWidth) (val : UInt64)
    (hread : readBytesLE b off w = maskWidth w val) (j : Nat) (s : UInt64)
    (hj : j < w.bytes.toNat) (hs : s.toNat = 8 * j) :
    ((val >>> s) &&& 0xFF).toUInt8 = b.get! (off + j) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hs_lt : s.toNat < 64 := by cases w <;> simp [MemWidth.bytes] at hj <;> omega
  rw [u64_extract_byte_getLsbD val s hs_lt k hk, hs]
  have hbit := congrArg (fun x => x.toBitVec.getLsbD (8 * j + k)) hread
  cases w with
  | b1 =>
    have hj0 : j = 0 := by simp [MemWidth.bytes] at hj; omega
    subst hj0
    simp only [readBytesLE, maskWidth, Nat.mul_zero, Nat.zero_add, Nat.add_zero,
      u8_toUInt64_getLsbD, hk, decide_true, Bool.true_and, UInt64.toBitVec_and,
      BitVec.getLsbD_and, mask_ff_getLsbD k (by omega), Bool.and_true] at hbit ⊢
    exact hbit.symm
  | b2 =>
    have hj2 : j = 0 ∨ j = 1 := by simp [MemWidth.bytes] at hj; omega
    simp only [readBytesLE, maskWidth, readU16LE_getLsbD, UInt64.toBitVec_and,
      BitVec.getLsbD_and] at hbit
    rcases hj2 with rfl | rfl
    · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, hk, ↓reduceIte,
        mask_ffff_getLsbD k (by omega), show k < 16 by omega, decide_true, Bool.and_true] at hbit ⊢
      exact hbit.symm
    · simp only [Nat.mul_one, show ¬ (8 + k < 8) by omega, show 8 + k < 16 by omega,
        show 8 + k - 8 = k by omega, ↓reduceIte, mask_ffff_getLsbD (8 + k) (by omega),
        decide_true, Bool.and_true] at hbit ⊢
      exact hbit.symm
  | b4 =>
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by simp [MemWidth.bytes] at hj; omega
    simp only [readBytesLE, maskWidth, readU32LE_getLsbD, UInt64.toBitVec_and,
      BitVec.getLsbD_and] at hbit
    rcases hj4 with rfl | rfl | rfl | rfl
    · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, hk, ↓reduceIte,
        mask_ffffffff_getLsbD k (by omega), show k < 32 by omega, decide_true, Bool.and_true] at hbit ⊢
      exact hbit.symm
    · simp only [Nat.mul_one, show ¬ (8 + k < 8) by omega, show 8 + k < 16 by omega,
        show 8 + k < 32 by omega, show 8 + k - 8 = k by omega, ↓reduceIte,
        mask_ffffffff_getLsbD (8 + k) (by omega), decide_true, Bool.and_true] at hbit ⊢
      exact hbit.symm
    · simp only [show 8 * 2 = 16 by decide, show ¬ (16 + k < 8) by omega,
        show ¬ (16 + k < 16) by omega, show 16 + k < 24 by omega, show 16 + k < 32 by omega,
        show 16 + k - 16 = k by omega, ↓reduceIte,
        mask_ffffffff_getLsbD (16 + k) (by omega), decide_true, Bool.and_true] at hbit ⊢
      exact hbit.symm
    · simp only [show 8 * 3 = 24 by decide, show ¬ (24 + k < 8) by omega,
        show ¬ (24 + k < 16) by omega, show ¬ (24 + k < 24) by omega, show 24 + k < 32 by omega,
        show 24 + k - 24 = k by omega, ↓reduceIte,
        mask_ffffffff_getLsbD (24 + k) (by omega), decide_true, Bool.and_true] at hbit ⊢
      exact hbit.symm
  | b8 =>
    have hj8 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
      simp [MemWidth.bytes] at hj; omega
    simp only [readBytesLE, maskWidth, readU64LE_getLsbD _ off (8 * j + k) (by omega)] at hbit
    rcases hj8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, hk, ↓reduceIte] at hbit ⊢
      exact hbit.symm
    · simp only [Nat.mul_one, show ¬ (8 + k < 8) by omega, show 8 + k < 16 by omega,
        show 8 + k - 8 = k by omega, ↓reduceIte] at hbit ⊢
      exact hbit.symm
    · simp only [show 8 * 2 = 16 by decide, show ¬ (16 + k < 8) by omega,
        show ¬ (16 + k < 16) by omega, show 16 + k < 24 by omega,
        show 16 + k - 16 = k by omega, ↓reduceIte] at hbit ⊢
      exact hbit.symm
    · simp only [show 8 * 3 = 24 by decide, show ¬ (24 + k < 8) by omega,
        show ¬ (24 + k < 16) by omega, show ¬ (24 + k < 24) by omega, show 24 + k < 32 by omega,
        show 24 + k - 24 = k by omega, ↓reduceIte] at hbit ⊢
      exact hbit.symm
    · simp only [show 8 * 4 = 32 by decide, show ¬ (32 + k < 8) by omega,
        show ¬ (32 + k < 16) by omega, show ¬ (32 + k < 24) by omega, show ¬ (32 + k < 32) by omega,
        show 32 + k < 40 by omega, show 32 + k - 32 = k by omega, ↓reduceIte] at hbit ⊢
      exact hbit.symm
    · simp only [show 8 * 5 = 40 by decide, show ¬ (40 + k < 8) by omega,
        show ¬ (40 + k < 16) by omega, show ¬ (40 + k < 24) by omega, show ¬ (40 + k < 32) by omega,
        show ¬ (40 + k < 40) by omega, show 40 + k < 48 by omega,
        show 40 + k - 40 = k by omega, ↓reduceIte] at hbit ⊢
      exact hbit.symm
    · simp only [show 8 * 6 = 48 by decide, show ¬ (48 + k < 8) by omega,
        show ¬ (48 + k < 16) by omega, show ¬ (48 + k < 24) by omega, show ¬ (48 + k < 32) by omega,
        show ¬ (48 + k < 40) by omega, show ¬ (48 + k < 48) by omega, show 48 + k < 56 by omega,
        show 48 + k - 48 = k by omega, ↓reduceIte] at hbit ⊢
      exact hbit.symm
    · simp only [show 8 * 7 = 56 by decide, show ¬ (56 + k < 8) by omega,
        show ¬ (56 + k < 16) by omega, show ¬ (56 + k < 24) by omega, show ¬ (56 + k < 32) by omega,
        show ¬ (56 + k < 40) by omega, show ¬ (56 + k < 48) by omega, show ¬ (56 + k < 56) by omega,
        show 56 + k - 56 = k by omega, ↓reduceIte] at hbit ⊢
      exact hbit.symm

/-- **Idempotent Same-Value Store Law (`writeBytesLE_idempotent_of_read`):**
    If `[off .. off + w)` already holds `maskWidth w val`, writing `val` at `(off, w)`
    is the bit-exact identity on `ByteArray`! -/
theorem writeBytesLE_idempotent_of_read (b : ByteArray) (off : Nat) (w : MemWidth) (val : UInt64)
    (hread : readBytesLE b off w = maskWidth w val) :
    writeBytesLE b off w val = b := by
  have hb := fun j s hj hs => byte_eq_of_readBytesLE_eq b off w val hread j s hj hs
  have h0' : (val >>> (0 : UInt64)) &&& 0xFF = val &&& 0xFF := by
    apply UInt64.eq_of_toBitVec_eq; simp
  cases w with
  | b1 =>
    have h0 := hb 0 0 (by simp [MemWidth.bytes]) rfl
    simp only [Nat.add_zero, h0'] at h0
    simp only [writeBytesLE, h0, byteArray_set_bang_get_bang_self]
  | b2 =>
    have h0 := hb 0 0 (by simp [MemWidth.bytes]) rfl; simp only [Nat.add_zero, h0'] at h0
    have h1 := hb 1 8 (by simp [MemWidth.bytes]) rfl
    simp only [writeBytesLE, h0, byteArray_set_bang_get_bang_self, h1]
  | b4 =>
    have h0 := hb 0 0 (by simp [MemWidth.bytes]) rfl; simp only [Nat.add_zero, h0'] at h0
    have h1 := hb 1 8 (by simp [MemWidth.bytes]) rfl
    have h2 := hb 2 16 (by simp [MemWidth.bytes]) rfl
    have h3 := hb 3 24 (by simp [MemWidth.bytes]) rfl
    simp only [writeBytesLE, h0, byteArray_set_bang_get_bang_self, h1, h2, h3]
  | b8 =>
    have h0 := hb 0 0 (by simp [MemWidth.bytes]) rfl; simp only [Nat.add_zero, h0'] at h0
    have h1 := hb 1 8 (by simp [MemWidth.bytes]) rfl
    have h2 := hb 2 16 (by simp [MemWidth.bytes]) rfl
    have h3 := hb 3 24 (by simp [MemWidth.bytes]) rfl
    have h4 := hb 4 32 (by simp [MemWidth.bytes]) rfl
    have h5 := hb 5 40 (by simp [MemWidth.bytes]) rfl
    have h6 := hb 6 48 (by simp [MemWidth.bytes]) rfl
    have h7 := hb 7 56 (by simp [MemWidth.bytes]) rfl
    simp only [writeBytesLE, h0, byteArray_set_bang_get_bang_self, h1, h2, h3, h4, h5, h6, h7]

/-- `readBytesLE` is already zero-extended to `w` bytes. -/
theorem maskWidth_readBytesLE (b : ByteArray) (off : Nat) (w : MemWidth) :
    maskWidth w (readBytesLE b off w) = readBytesLE b off w := by
  cases w with
  | b1 =>
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [maskWidth, readBytesLE, UInt64.toBitVec_and, BitVec.getLsbD_and,
      mask_ff_getLsbD i hi, u8_toUInt64_getLsbD]
    by_cases h8 : i < 8 <;> simp [h8]
  | b2 =>
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [maskWidth, readBytesLE, UInt64.toBitVec_and, BitVec.getLsbD_and,
      mask_ffff_getLsbD i hi, u16_toUInt64_getLsbD]
    by_cases h16 : i < 16 <;> simp [h16]
  | b4 =>
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [maskWidth, readBytesLE, UInt64.toBitVec_and, BitVec.getLsbD_and,
      mask_ffffffff_getLsbD i hi, u32_toUInt64_getLsbD]
    by_cases h32 : i < 32 <;> simp [h32]
  | b8 => rfl

theorem maskWidth_idem (w : MemWidth) (v : UInt64) :
    maskWidth w (maskWidth w v) = maskWidth w v := by
  cases w with
  | b1 => apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [maskWidth]
  | b2 => apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [maskWidth]
  | b4 => apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [maskWidth]
  | b8 => rfl

/-! ### 1.4 Unconditional 64-Bit Modular Offset Disjointness & `GuestMem` Theorems -/

private theorem int16_toInt_bounds (x : Int16) : -32768 ≤ x.toInt ∧ x.toInt ≤ 32767 := by
  have h1 := x.toBitVec.le_toInt
  have h2 := x.toBitVec.toInt_lt
  change -32768 ≤ x.toBitVec.toInt ∧ x.toBitVec.toInt ≤ 32767
  omega

/-- **Unconditional 64-Bit Modular Host-Offset Disjointness (`memRegion_offsets_disjoint_of_slotDisjoint`):**
    Because `Int16` displacements differ by at most `65535` while `2^64` is vast (`65535 + 8 < 2^64 - 65535`),
    ANY two accesses `[base + off1, w1)` and `[base + off2, w2)` with `slotDisjoint off1 w1 off2 w2 = true`
    map to DISJOINT host-byte intervals in any `MemRegion` — even if `base + off` wraps around `2^64`!
    ZERO no-wrap assumptions required! -/
theorem memRegion_offsets_disjoint_of_slotDisjoint (r : MemRegion) (base : UInt64)
    (off1 off2 : Int16) (w1 w2 : MemWidth) (h1 h2 : Nat)
    (hdisj : slotDisjoint off1 w1 off2 w2 = true)
    (ho1 : r.offsetOf (base + sextInt64 off1.toInt) w1.bytes = some h1)
    (ho2 : r.offsetOf (base + sextInt64 off2.toInt) w2.bytes = some h2) :
    h1 + w1.bytes.toNat ≤ h2 ∨ h2 + w2.bytes.toNat ≤ h1 := by
  have hb1 := int16_toInt_bounds off1
  have hb2 := int16_toInt_bounds off2
  have hw1 := memWidth_bytes_pos w1
  have hw2 := memWidth_bytes_pos w2
  have hu1 : h1 = ((base + sextInt64 off1.toInt) - r.vaddr).toNat := by
    unfold MemRegion.offsetOf at ho1
    dsimp only at ho1
    split at ho1
    · split at ho1
      · injection ho1 with h; exact h.symm
      · cases ho1
    · cases ho1
  have hu2 : h2 = ((base + sextInt64 off2.toInt) - r.vaddr).toNat := by
    unfold MemRegion.offsetOf at ho2
    dsimp only at ho2
    split at ho2
    · split at ho2
      · injection ho2 with h; exact h.symm
      · cases ho2
    · cases ho2
  have hsz64 : UInt64.size = 18446744073709551616 := rfl
  unfold slotDisjoint at hdisj
  simp only [decide_eq_true_eq] at hdisj
  have hstep : ∀ (a b : Int16) (wa wb : MemWidth) (ha hb : Nat),
      -32768 ≤ a.toInt → a.toInt ≤ 32767 → -32768 ≤ b.toInt → b.toInt ≤ 32767 →
      1 ≤ wa.bytes.toNat → wa.bytes.toNat ≤ 8 → 1 ≤ wb.bytes.toNat → wb.bytes.toNat ≤ 8 →
      a.toInt + (wa.bytes.toNat : Int) ≤ b.toInt →
      ha = ((base + sextInt64 a.toInt) - r.vaddr).toNat →
      hb = ((base + sextInt64 b.toInt) - r.vaddr).toNat →
      ha + wa.bytes.toNat ≤ hb ∨ hb + wb.bytes.toNat ≤ ha := by
    intro a b wa wb ha hb haL haH hbL hbH hwaL hwaH hwbL hwbH hle hea heb
    let d : Nat := (b.toInt - a.toInt).toNat
    have hd_lo : wa.bytes.toNat ≤ d := by omega
    have hd_hi : d ≤ 65535 := by omega
    have haddr : base + sextInt64 b.toInt = (base + sextInt64 a.toInt) + UInt64.ofNat d :=
      add_sextInt64_eq_winStart_add base a.toInt b.toInt (by omega)
    have hring : (base + sextInt64 b.toInt) - r.vaddr =
        ((base + sextInt64 a.toInt) - r.vaddr) + UInt64.ofNat d := by
      rw [haddr]
      apply UInt64.eq_of_toBitVec_eq
      change (base.toBitVec + (sextInt64 a.toInt).toBitVec + (UInt64.ofNat d).toBitVec) - r.vaddr.toBitVec =
             (base.toBitVec + (sextInt64 a.toInt).toBitVec - r.vaddr.toBitVec) + (UInt64.ofNat d).toBitVec
      bv_omega
    have hd_mod : (UInt64.ofNat d).toNat = d := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hmod : hb = (ha + d) % UInt64.size := by
      rw [heb, hring, UInt64.toNat_add, ← hea, hd_mod]
    have hha_lt : ha < UInt64.size := by rw [hea]; exact ((base + sextInt64 a.toInt) - r.vaddr).toBitVec.isLt
    by_cases hnw : ha + d < UInt64.size
    · rw [Nat.mod_eq_of_lt hnw] at hmod
      left; omega
    · have hsub : (ha + d) % UInt64.size = ha + d - UInt64.size := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hmod
      right; omega
  rcases hdisj with hle12 | hle21
  · exact hstep off1 off2 w1 w2 h1 h2 hb1.1 hb1.2 hb2.1 hb2.2 hw1.1 hw1.2 hw2.1 hw2.2 hle12 hu1 hu2
  · exact (hstep off2 off1 w2 w1 h2 h1 hb2.1 hb2.2 hb1.1 hb1.2 hw2.1 hw2.2 hw1.1 hw1.2 hle21 hu2 hu1).symm

private theorem guestMem_load_readBytesLE (m : GuestMem) (w : MemWidth) (vaddr : UInt64) :
    m.load w vaddr =
      match m.stack.offsetOf vaddr w.bytes with
      | some off => some (readBytesLE m.stack.data off w)
      | none =>
        match m.input.offsetOf vaddr w.bytes with
        | some off => some (readBytesLE m.input.data off w)
        | none =>
          match m.heap.offsetOf vaddr w.bytes with
          | some off => some (readBytesLE m.heap.data off w)
          | none =>
            match m.rodata.offsetOf vaddr w.bytes with
            | some off => some (readBytesLE m.rodata.data off w)
            | none => none := by
  unfold GuestMem.load
  dsimp only
  cases m.stack.offsetOf vaddr w.bytes with
  | some _ => cases w <;> rfl
  | none =>
    cases m.input.offsetOf vaddr w.bytes with
    | some _ => cases w <;> rfl
    | none =>
      cases m.heap.offsetOf vaddr w.bytes with
      | some _ => cases w <;> rfl
      | none =>
        cases m.rodata.offsetOf vaddr w.bytes with
        | some _ => cases w <;> rfl
        | none => rfl

private theorem offsetOf_some_bounds {r : MemRegion} {vaddr : UInt64} {w : MemWidth} {off : Nat}
    (h : r.offsetOf vaddr w.bytes = some off) :
    off + w.bytes.toNat ≤ r.data.size := by
  unfold MemRegion.offsetOf at h
  dsimp only at h
  split at h
  · split at h
    · rename_i hle; injection h with heq; subst heq; exact hle
    · cases h
  · cases h

private theorem offsetOf_writeBytesLE (r : MemRegion) (hoff : Nat) (ws : MemWidth) (val : UInt64)
    (vaddr len : UInt64) :
    ({ r with data := writeBytesLE r.data hoff ws val } : MemRegion).offsetOf vaddr len =
      r.offsetOf vaddr len :=
  memRegion_offsetOf_of_layout rfl (writeBytesLE_size r.data hoff ws val)

/-- **Universal `GuestMem` Store-to-Load Same-Address Theorem (`GuestMem.load_of_store_same`):**
    If `m.store w vaddr val = some m'`, then `m'.load w vaddr` is GUARANTEED to succeed
    and return exact `some (maskWidth w val)` (zero region-disjointness assumptions!). -/
theorem GuestMem.load_of_store_same {m m' : GuestMem} {w : MemWidth} {vaddr val : UInt64}
    (hst : m.store w vaddr val = some m') :
    m'.load w vaddr = some (maskWidth w val) := by
  unfold GuestMem.store at hst
  cases h1 : m.stack.offsetOf vaddr w.bytes with
  | some off =>
    simp only [h1] at hst
    split at hst
    · injection hst with hm; subst hm
      rw [guestMem_load_readBytesLE]
      simp only [offsetOf_writeBytesLE, h1]
      rw [readBytesLE_writeBytesLE_same m.stack.data off w val (offsetOf_some_bounds h1)]
    · cases hst
  | none =>
    simp only [h1] at hst
    cases h2 : m.input.offsetOf vaddr w.bytes with
    | some off =>
      simp only [h2] at hst
      split at hst
      · injection hst with hm; subst hm
        rw [guestMem_load_readBytesLE]
        simp only [h1, offsetOf_writeBytesLE, h2]
        rw [readBytesLE_writeBytesLE_same m.input.data off w val (offsetOf_some_bounds h2)]
      · cases hst
    | none =>
      simp only [h2] at hst
      cases h3 : m.heap.offsetOf vaddr w.bytes with
      | some off =>
        simp only [h3] at hst
        split at hst
        · injection hst with hm; subst hm
          rw [guestMem_load_readBytesLE]
          simp only [h1, h2, offsetOf_writeBytesLE, h3]
          rw [readBytesLE_writeBytesLE_same m.heap.data off w val (offsetOf_some_bounds h3)]
        · cases hst
      | none => simp [h3] at hst

/-- **Universal `GuestMem` Disjoint-Offset Store Preservation (`GuestMem.load_of_store_disjoint_offset`):**
    Storing width `w2` at `base + sextInt64 off2.toInt` leaves loading width `w1` at
    `base + sextInt64 off1.toInt` 100% unchanged whenever `slotDisjoint off1 w1 off2 w2 = true`! -/
theorem GuestMem.load_of_store_disjoint_offset {m m' : GuestMem} {base val2 : UInt64}
    {off1 off2 : Int16} {w1 w2 : MemWidth}
    (hdisj : slotDisjoint off1 w1 off2 w2 = true)
    (hst : m.store w2 (base + sextInt64 off2.toInt) val2 = some m') :
    m'.load w1 (base + sextInt64 off1.toInt) = m.load w1 (base + sextInt64 off1.toInt) := by
  unfold GuestMem.store at hst
  dsimp only at hst
  cases hs2 : m.stack.offsetOf (base + sextInt64 off2.toInt) w2.bytes with
  | some h2 =>
    simp only [hs2] at hst
    split at hst
    · injection hst with hm; subst hm
      rw [guestMem_load_readBytesLE, guestMem_load_readBytesLE]
      simp only [offsetOf_writeBytesLE]
      cases hs1 : m.stack.offsetOf (base + sextInt64 off1.toInt) w1.bytes with
      | some h1 =>
        have hd := memRegion_offsets_disjoint_of_slotDisjoint m.stack base off1 off2 w1 w2 h1 h2 hdisj hs1 hs2
        simp only [readBytesLE_writeBytesLE_disjoint m.stack.data h1 h2 w1 w2 val2 hd]
      | none => rfl
    · cases hst
  | none =>
    simp only [hs2] at hst
    cases hi2 : m.input.offsetOf (base + sextInt64 off2.toInt) w2.bytes with
    | some h2 =>
      simp only [hi2] at hst
      split at hst
      · injection hst with hm; subst hm
        rw [guestMem_load_readBytesLE, guestMem_load_readBytesLE]
        simp only [offsetOf_writeBytesLE]
        cases m.stack.offsetOf (base + sextInt64 off1.toInt) w1.bytes with
        | some _ => rfl
        | none =>
          cases hi1 : m.input.offsetOf (base + sextInt64 off1.toInt) w1.bytes with
          | some h1 =>
            have hd := memRegion_offsets_disjoint_of_slotDisjoint m.input base off1 off2 w1 w2 h1 h2 hdisj hi1 hi2
            simp only [readBytesLE_writeBytesLE_disjoint m.input.data h1 h2 w1 w2 val2 hd]
          | none => rfl
      · cases hst
    | none =>
      simp only [hi2] at hst
      cases hh2 : m.heap.offsetOf (base + sextInt64 off2.toInt) w2.bytes with
      | some h2 =>
        simp only [hh2] at hst
        split at hst
        · injection hst with hm; subst hm
          rw [guestMem_load_readBytesLE, guestMem_load_readBytesLE]
          simp only [offsetOf_writeBytesLE]
          cases m.stack.offsetOf (base + sextInt64 off1.toInt) w1.bytes with
          | some _ => rfl
          | none =>
            cases m.input.offsetOf (base + sextInt64 off1.toInt) w1.bytes with
            | some _ => rfl
            | none =>
              cases hh1 : m.heap.offsetOf (base + sextInt64 off1.toInt) w1.bytes with
              | some h1 =>
                have hd := memRegion_offsets_disjoint_of_slotDisjoint m.heap base off1 off2 w1 w2 h1 h2 hdisj hh1 hh2
                simp only [readBytesLE_writeBytesLE_disjoint m.heap.data h1 h2 w1 w2 val2 hd]
              | none => rfl
        · cases hst
      | none => simp [hh2] at hst

/-- Writability witness of `(w, vaddr)` is preserved across any `MemLayoutEq`-preserving store. -/
theorem GuestMem.writable_of_memLayoutEq {m1 m2 : GuestMem} {w : MemWidth} {vaddr : UInt64}
    (hlay : MemLayoutEq m1 m2) (hw : ∃ m', m1.store w vaddr 0 = some m') :
    ∃ m', m2.store w vaddr 0 = some m' := by
  obtain ⟨hs1, hs2, hs3, hi1, hi2, hi3, hh1, hh2, hh3, _⟩ := hlay
  obtain ⟨m', hm'⟩ := hw
  unfold GuestMem.store at hm' ⊢
  dsimp only at hm' ⊢
  rw [← memRegion_offsetOf_of_layout hs1 hs2, ← hs3,
      ← memRegion_offsetOf_of_layout hi1 hi2, ← hi3,
      ← memRegion_offsetOf_of_layout hh1 hh2, ← hh3]
  cases hst : m1.stack.offsetOf vaddr w.bytes with
  | some off =>
    simp only [hst] at hm' ⊢
    split at hm'
    · rename_i hwr; simp only [hwr, ↓reduceIte]; exact ⟨_, rfl⟩
    · cases hm'
  | none =>
    simp only [hst] at hm' ⊢
    cases hin : m1.input.offsetOf vaddr w.bytes with
    | some off =>
      simp only [hin] at hm' ⊢
      split at hm'
      · rename_i hwr; simp only [hwr, ↓reduceIte]; exact ⟨_, rfl⟩
      · cases hm'
    | none =>
      simp only [hin] at hm' ⊢
      cases hhp : m1.heap.offsetOf vaddr w.bytes with
      | some off =>
        simp only [hhp] at hm' ⊢
        split at hm'
        · rename_i hwr; simp only [hwr, ↓reduceIte]; exact ⟨_, rfl⟩
        · cases hm'
      | none => simp [hhp] at hm'

theorem GuestMem.writable_of_store {m m' : GuestMem} {w : MemWidth} {vaddr val : UInt64}
    (hst : m.store w vaddr val = some m') :
    ∃ m0, m'.store w vaddr 0 = some m0 := by
  apply GuestMem.writable_of_memLayoutEq (memLayoutEq_guestMem_store hst)
  unfold GuestMem.store at hst ⊢
  dsimp only at hst ⊢
  cases h1 : m.stack.offsetOf vaddr w.bytes with
  | some off =>
    simp only [h1] at hst ⊢
    split at hst
    · rename_i hwr; simp only [hwr, ↓reduceIte]; exact ⟨_, rfl⟩
    · cases hst
  | none =>
    simp only [h1] at hst ⊢
    cases h2 : m.input.offsetOf vaddr w.bytes with
    | some off =>
      simp only [h2] at hst ⊢
      split at hst
      · rename_i hwr; simp only [hwr, ↓reduceIte]; exact ⟨_, rfl⟩
      · cases hst
    | none =>
      simp only [h2] at hst ⊢
      cases h3 : m.heap.offsetOf vaddr w.bytes with
      | some off =>
        simp only [h3] at hst ⊢
        split at hst
        · rename_i hwr; simp only [hwr, ↓reduceIte]; exact ⟨_, rfl⟩
        · cases hst
      | none => simp [h3] at hst

/-- **Redundant Same-Value Store Idempotence (`GuestMem.store_idempotent_of_load_writable`):**
    If `(w, vaddr)` is writable and already holds `maskWidth w val`, storing `val` returns
    `some m` unchanged — enabling exact bit-for-bit elimination of redundant spills to `.nop 1`! -/
theorem GuestMem.store_idempotent_of_load_writable {m : GuestMem} {w : MemWidth} {vaddr val : UInt64}
    (hload : m.load w vaddr = some (maskWidth w val))
    (hwr : ∃ m0, m.store w vaddr 0 = some m0) :
    m.store w vaddr val = some m := by
  obtain ⟨m0, hm0⟩ := hwr
  rw [guestMem_load_readBytesLE] at hload
  unfold GuestMem.store at hm0 ⊢
  dsimp only at hm0 ⊢
  cases h1 : m.stack.offsetOf vaddr w.bytes with
  | some off =>
    simp only [h1] at hload hm0 ⊢
    injection hload with hread
    split at hm0
    · rename_i hw
      rw [writeBytesLE_idempotent_of_read m.stack.data off w val hread]
      split
      · rfl
      · contradiction
    · cases hm0
  | none =>
    simp only [h1] at hload hm0 ⊢
    cases h2 : m.input.offsetOf vaddr w.bytes with
    | some off =>
      simp only [h2] at hload hm0 ⊢
      injection hload with hread
      split at hm0
      · rename_i hw
        rw [writeBytesLE_idempotent_of_read m.input.data off w val hread]
        split
        · rfl
        · contradiction
      · cases hm0
    | none =>
      simp only [h2] at hload hm0 ⊢
      cases h3 : m.heap.offsetOf vaddr w.bytes with
      | some off =>
        simp only [h3] at hload hm0 ⊢
        injection hload with hread
        split at hm0
        · rename_i hw
          rw [writeBytesLE_idempotent_of_read m.heap.data off w val hread]
          split
          · rfl
          · contradiction
        · cases hm0
      | none => simp [h3] at hm0

/-- **Overwritten Store Absorption (`GuestMem.store_overwrite_same`):**
    Two consecutive stores of the same width `w` to the same `vaddr` collapse to the second store. -/
theorem GuestMem.store_overwrite_same {m m1 m2 : GuestMem} {w : MemWidth} {vaddr v1 v2 : UInt64}
    (h1 : m.store w vaddr v1 = some m1) (h2 : m1.store w vaddr v2 = some m2) :
    m.store w vaddr v2 = some m2 := by
  unfold GuestMem.store at h1 h2 ⊢
  dsimp only at h1 h2 ⊢
  cases hs : m.stack.offsetOf vaddr w.bytes with
  | some off =>
    simp only [hs] at h1
    split at h1
    · rename_i hw; injection h1 with hm1; subst hm1
      dsimp only at h2
      rw [offsetOf_writeBytesLE, hs] at h2
      dsimp only at h2 ⊢
      rw [writeBytesLE_overwrite_same] at h2
      exact h2
    · cases h1
  | none =>
    simp only [hs] at h1
    cases hi : m.input.offsetOf vaddr w.bytes with
    | some off =>
      simp only [hi] at h1
      split at h1
      · rename_i hw; injection h1 with hm1; subst hm1
        dsimp only at h2
        rw [hs, offsetOf_writeBytesLE, hi] at h2
        dsimp only at h2 ⊢
        rw [writeBytesLE_overwrite_same] at h2
        exact h2
      · cases h1
    | none =>
      simp only [hi] at h1
      cases hh : m.heap.offsetOf vaddr w.bytes with
      | some off =>
        simp only [hh] at h1
        split at h1
        · rename_i hw; injection h1 with hm1; subst hm1
          dsimp only at h2
          rw [hs, hi, offsetOf_writeBytesLE, hh] at h2
          dsimp only at h2 ⊢
          rw [writeBytesLE_overwrite_same] at h2
          exact h2
        · cases h1
      | none => simp [hh] at h1

theorem GuestMem.maskWidth_of_load {m : GuestMem} {w : MemWidth} {vaddr v : UInt64}
    (h : m.load w vaddr = some v) : maskWidth w v = v := by
  rw [guestMem_load_readBytesLE] at h
  cases h1 : m.stack.offsetOf vaddr w.bytes with
  | some off => simp only [h1, Option.some.injEq] at h; subst h; exact maskWidth_readBytesLE _ _ _
  | none =>
    simp only [h1] at h
    cases h2 : m.input.offsetOf vaddr w.bytes with
    | some off => simp only [h2, Option.some.injEq] at h; subst h; exact maskWidth_readBytesLE _ _ _
    | none =>
      simp only [h2] at h
      cases h3 : m.heap.offsetOf vaddr w.bytes with
      | some off => simp only [h3, Option.some.injEq] at h; subst h; exact maskWidth_readBytesLE _ _ _
      | none =>
        simp only [h3] at h
        cases h4 : m.rodata.offsetOf vaddr w.bytes with
        | some off => simp only [h4, Option.some.injEq] at h; subst h; exact maskWidth_readBytesLE _ _ _
        | none => simp only [h4] at h; cases h

/-! ## Section 2: `O(N)` Certified CFG Reachability & Single-Predecessor EBB Analysis -/

/-- Check whether `prog` contains any internal `callImm` instruction (`O(N)` scan). -/
def progHasCallImm (prog : IrProg) : Bool :=
  prog.ops.any fun slot =>
    match slot with
    | some (.sbpf (.callImm _)) => true
    | _                         => false

/-- Check whether `prog` contains any dynamic indirect `callReg` instruction (`O(N)` scan). -/
def progHasCallReg (prog : IrProg) : Bool :=
  prog.ops.any fun slot =>
    match slot with
    | some (.sbpf (.callReg _)) => true
    | _                         => false

/-- Check whether `prog` contains any `callSyscall` instruction (`O(N)` scan). -/
def progHasCallSyscall (prog : IrProg) : Bool :=
  prog.ops.any fun slot =>
    match slot with
    | some (.sbpf (.callSyscall _)) => true
    | _                             => false

theorem progHasCallImm_false_slot {prog : IrProg} (hno : progHasCallImm prog = false)
    (pc : Nat) (tgt : Nat) : prog.ops[pc]! ≠ some (.sbpf (.callImm tgt)) := by
  intro heq
  by_cases hlt : pc < prog.ops.size
  · unfold progHasCallImm at hno
    rw [Array.any_eq_false] at hno
    have hpc := hno pc hlt
    rw [getElem!_pos prog.ops pc hlt] at heq
    rw [heq] at hpc
    simp at hpc
  · rw [getElem!_neg prog.ops pc hlt] at heq
    cases heq

theorem progHasCallReg_false_slot {prog : IrProg} (hno : progHasCallReg prog = false)
    (pc : Nat) (r : Reg) : prog.ops[pc]! ≠ some (.sbpf (.callReg r)) := by
  intro heq
  by_cases hlt : pc < prog.ops.size
  · unfold progHasCallReg at hno
    rw [Array.any_eq_false] at hno
    have hpc := hno pc hlt
    rw [getElem!_pos prog.ops pc hlt] at heq
    rw [heq] at hpc
    simp at hpc
  · rw [getElem!_neg prog.ops pc hlt] at heq
    cases heq

theorem progHasCallSyscall_false_slot {prog : IrProg} (hno : progHasCallSyscall prog = false)
    (pc : Nat) (h : UInt32) : prog.ops[pc]! ≠ some (.sbpf (.callSyscall h)) := by
  intro heq
  by_cases hlt : pc < prog.ops.size
  · unfold progHasCallSyscall at hno
    rw [Array.any_eq_false] at hno
    have hpc := hno pc hlt
    rw [getElem!_pos prog.ops pc hlt] at heq
    rw [heq] at hpc
    simp at hpc
  · rw [getElem!_neg prog.ops pc hlt] at heq
    cases heq

/-- Static CFG targets of `slot` at `pc` (all possible next PCs including call target and return PC). -/
def opCfgTargets (pc : Nat) (slot : Option IrOp) : List Nat :=
  match slot with
  | none => []
  | some op =>
    match op with
    | .sbpf (.lddw _ _) => [pc + 2]
    | .sbpf (.ja off) => [jumpTargetPc pc off]
    | .sbpf (.jcc64Imm _ _ off _) | .sbpf (.jcc64Reg _ _ _ off)
    | .sbpf (.jcc32Imm _ _ off _) | .sbpf (.jcc32Reg _ _ _ off) =>
      [jumpTargetPc pc off, pc + 1]
    | .sbpf (.callImm tgt) => [tgt, pc + 1]
    | .sbpf (.callSyscall _) => [pc + 1]
    | .sbpf (.callReg _) => [pc + 1]
    | .sbpf .exit => []
    | .fusedCmpBranch fb _ => fusedBranchSuccs fb
    | _ => [pc + 1]

/-- Strictly `O(N)` worklist DFS computing reachable slots from `prog.entryPc`
    (uses `Array.push`/`Array.pop`, zero quadratic list appends). -/
def reachDfsLoop (ops : Array (Option IrOp)) :
    Nat → Array Nat → Array Bool → Array Bool
  | 0, _, vis => vis
  | fuel + 1, stack, vis =>
    if stack.size > 0 then
      let u := stack.back!
      let stack1 := stack.pop
      let targets := opCfgTargets u ops[u]!
      let (stack2, vis2) := targets.foldl (fun (st, v) t =>
        if t < ops.size && !v[t]! then
          (st.push t, v.set! t true)
        else (st, v)) (stack1, vis)
      reachDfsLoop ops fuel stack2 vis2
    else
      vis

/-- Linear `O(N)` certificate check that `vis` is closed under `entryPc` and every `opCfgTargets` edge. -/
def isReachClosedAux (ops : Array (Option IrOp)) (vis : Array Bool) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, u =>
    if vis[u]! then
      let ok := (opCfgTargets u ops[u]!).all fun t => !(decide (t < ops.size)) || vis[t]!
      if ok then isReachClosedAux ops vis rem (u + 1) else false
    else
      isReachClosedAux ops vis rem (u + 1)

def isReachClosed (prog : IrProg) (vis : Array Bool) : Bool :=
  vis.size == prog.ops.size &&
  (!(decide (prog.entryPc < prog.ops.size)) || vis[prog.entryPc]!) &&
  isReachClosedAux prog.ops vis prog.ops.size 0

/-- Compute certified `O(N)` reachability array (falls back conservatively to all-`true` if check fails). -/
def computeReachable (prog : IrProg) : Array Bool :=
  let n := prog.ops.size
  let vis0 := Array.replicate n false
  let (st0, vis1) :=
    if prog.entryPc < n then
      (#[prog.entryPc], vis0.set! prog.entryPc true)
    else
      (#[], vis0)
  let vis := reachDfsLoop prog.ops (3 * n + 2) st0 vis1
  if isReachClosed prog vis then vis else Array.replicate n true

/-- Semantic reachability-closure invariant for `reach : Array Bool`. -/
def ReachClosed (prog : IrProg) (reach : Array Bool) : Prop :=
  reach.size = prog.ops.size ∧
  (prog.entryPc < prog.ops.size → reach[prog.entryPc]! = true) ∧
  (∀ u : Nat, u < prog.ops.size → reach[u]! = true →
    ∀ t : Nat, t ∈ opCfgTargets u prog.ops[u]! → t < prog.ops.size → reach[t]! = true)

private theorem isReachClosedAux_spec (ops : Array (Option IrOp)) (vis : Array Bool) :
    ∀ (rem u : Nat), u + rem = ops.size →
      isReachClosedAux ops vis rem u = true →
      ∀ k : Nat, u ≤ k → k < ops.size → vis[k]! = true →
        ∀ t : Nat, t ∈ opCfgTargets k ops[k]! → t < ops.size → vis[t]! = true
  | 0, u, hsum, _, k, hk1, hk2 => absurd hk2 (by omega)
  | rem + 1, u, hsum, hok, k, hk1, hk2 => by
    unfold isReachClosedAux at hok
    by_cases hku : k = u
    · subst hku
      intro hvk t ht htl
      simp only [hvk, ↓reduceIte] at hok
      split at hok
      · rename_i hall
        simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hall
        rcases hall t ht with hnot | hv
        · exact absurd htl hnot
        · exact hv
      · cases hok
    · intro hvk t ht htl
      have hrec : isReachClosedAux ops vis rem (u + 1) = true := by
        cases hvu : vis[u]! with
        | false => simp only [hvu, Bool.false_eq_true, ↓reduceIte] at hok; exact hok
        | true =>
          simp only [hvu, ↓reduceIte] at hok
          split at hok
          · exact hok
          · cases hok
      exact isReachClosedAux_spec ops vis rem (u + 1) (by omega) hrec k (by omega) hk2 hvk t ht htl

theorem computeReachable_closed (prog : IrProg) :
    ReachClosed prog (computeReachable prog) := by
  unfold computeReachable
  dsimp only
  let n := prog.ops.size
  let vis0 := Array.replicate n false
  let pair := if prog.entryPc < n then (#[prog.entryPc], vis0.set! prog.entryPc true) else (#[], vis0)
  let vis := reachDfsLoop prog.ops (3 * n + 2) pair.1 pair.2
  change ReachClosed prog (if isReachClosed prog vis then vis else Array.replicate n true)
  by_cases hc : isReachClosed prog vis = true
  · simp only [hc, ↓reduceIte]
    unfold isReachClosed at hc
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hc
    obtain ⟨⟨hsz, hent⟩, haux⟩ := hc
    refine ⟨hsz, fun hlt => ?_, fun u hu hvu t ht htl => ?_⟩
    · rcases hent with hnot | hv
      · exact absurd hlt hnot
      · exact hv
    · exact isReachClosedAux_spec prog.ops vis prog.ops.size 0 (by omega) haux u (Nat.zero_le _) hu hvu t ht htl
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    refine ⟨Array.size_replicate .., fun hlt => ?_, fun _ _ _ t _ htl => ?_⟩
    · have hlt' : prog.entryPc < (Array.replicate n true).size := by simp [n, hlt]
      rw [getElem!_pos _ prog.entryPc hlt', Array.getElem_replicate]
    · have htl' : t < (Array.replicate n true).size := by simp [n, htl]
      rw [getElem!_pos _ t htl', Array.getElem_replicate]

/-! ### 2.1 Single-Predecessor EBB Lattice (`PredKind`, `computeEbbPreds`) -/

/-- Predecessor classification for Extended-Basic-Block forward propagation. -/
inductive PredKind where
  | none               -- no reachable incoming edge recorded yet
  | single (src : Nat) -- unique reachable forward non-call edge `src → pc` with `src < pc`
  | multi              -- entry, ≥2 predecessors, back-edge, or call/syscall/return target
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Lattice ordering on `PredKind`: `.none ≤ .single u ≤ .multi`. -/
def PredLe : PredKind → PredKind → Prop
  | .none,     _         => True
  | .single u, .single v => u = v
  | .single _, .multi    => True
  | .multi,    .multi    => True
  | _,         _         => False

theorem PredLe.refl : ∀ a : PredKind, PredLe a a
  | .none     => trivial
  | .single _ => rfl
  | .multi    => trivial

theorem PredLe.trans {a b c : PredKind} (h1 : PredLe a b) (h2 : PredLe b c) : PredLe a c := by
  cases a <;> cases b <;> cases c <;> simp_all [PredLe]

/-- Propagatable (cache-preserving) CFG successors of `slot` at `pc` (excludes calls, syscalls, exits). -/
def opPropagateTargets (pc : Nat) (slot : Option IrOp) : List Nat :=
  match slot with
  | none => []
  | some op =>
    match op with
    | .sbpf (.lddw _ _) => [pc + 2]
    | .sbpf (.ja off) => [jumpTargetPc pc off]
    | .sbpf (.jcc64Imm _ _ off _) | .sbpf (.jcc64Reg _ _ _ off)
    | .sbpf (.jcc32Imm _ _ off _) | .sbpf (.jcc32Reg _ _ _ off) =>
      [jumpTargetPc pc off, pc + 1]
    | .sbpf (.callImm _) | .sbpf (.callSyscall _) | .sbpf (.callReg _) | .sbpf .exit => []
    | .fusedCmpBranch fb _ => fusedBranchSuccs fb
    | _ => [pc + 1]

/-- Reset (cache-clearing) CFG targets of `slot` at `pc`: call targets and call/syscall return PCs. -/
def opResetTargets (pc : Nat) (slot : Option IrOp) : List Nat :=
  match slot with
  | some (.sbpf (.callImm tgt))   => [tgt, pc + 1]
  | some (.sbpf (.callSyscall _)) => [pc + 1]
  | some (.sbpf (.callReg _))     => [pc + 1]
  | _                             => []

@[inline] def markPredMulti (preds : Array PredKind) (idx : Nat) : Array PredKind :=
  if idx < preds.size then preds.set! idx .multi else preds

@[inline] def addPredEdge (preds : Array PredKind) (src dst : Nat) : Array PredKind :=
  if dst < preds.size then
    if src < dst then
      match preds[dst]! with
      | .none => preds.set! dst (.single src)
      | .single u0 => if u0 == src then preds else preds.set! dst .multi
      | .multi => preds
    else
      preds.set! dst .multi
  else preds

def markPredMultiList (preds : Array PredKind) : List Nat → Array PredKind
  | []      => preds
  | t :: ts => markPredMultiList (markPredMulti preds t) ts

def addPredEdgeList (preds : Array PredKind) (src : Nat) : List Nat → Array PredKind
  | []      => preds
  | t :: ts => addPredEdgeList (addPredEdge preds src t) src ts

def computeEbbPredsAux (ops : Array (Option IrOp)) (reach : Array Bool) :
    Nat → Nat → Array PredKind → Array PredKind
  | 0, _, preds => preds
  | rem + 1, u, preds =>
    if reach[u]! then
      let p1 := addPredEdgeList preds u (opPropagateTargets u ops[u]!)
      let p2 := markPredMultiList p1 (opResetTargets u ops[u]!)
      computeEbbPredsAux ops reach rem (u + 1) p2
    else
      computeEbbPredsAux ops reach rem (u + 1) preds

/-- Compute single-predecessor EBB table in one strictly `O(N)` forward scan over reachable slots. -/
def computeEbbPreds (prog : IrProg) (reach : Array Bool) : Array PredKind :=
  let init0 := Array.replicate prog.ops.size PredKind.none
  let init1 := markPredMulti init0 prog.entryPc
  computeEbbPredsAux prog.ops reach prog.ops.size 0 init1

private theorem markPredMulti_size (preds : Array PredKind) (idx : Nat) :
    (markPredMulti preds idx).size = preds.size := by
  unfold markPredMulti; split <;> simp

private theorem markPredMulti_le (preds : Array PredKind) (idx j : Nat) :
    PredLe preds[j]! (markPredMulti preds idx)[j]! := by
  unfold markPredMulti
  split
  · by_cases heq : j = idx
    · subst heq
      rw [getElem_bang_set_bang_self preds j .multi ‹_›]
      cases preds[j]! <;> trivial
    · rw [getElem_bang_set_bang_ne preds idx j .multi heq]
      exact PredLe.refl _
  · exact PredLe.refl _

private theorem markPredMulti_self (preds : Array PredKind) (idx : Nat) (h : idx < preds.size) :
    (markPredMulti preds idx)[idx]! = .multi := by
  unfold markPredMulti
  simp only [h, ↓reduceIte, getElem_bang_set_bang_self preds idx .multi h]

private theorem addPredEdge_size (preds : Array PredKind) (src dst : Nat) :
    (addPredEdge preds src dst).size = preds.size := by
  unfold addPredEdge
  by_cases hdst : dst < preds.size
  · simp only [hdst, ↓reduceIte]
    by_cases hlt : src < dst
    · simp only [hlt, ↓reduceIte]
      cases preds[dst]! with
      | none => simp
      | single u0 =>
        by_cases hu : (u0 == src) = true
        · simp [hu]
        · simp [hu]
      | multi => rfl
    · simp [hlt]
  · simp [hdst]

private theorem addPredEdge_le (preds : Array PredKind) (src dst j : Nat) :
    PredLe preds[j]! (addPredEdge preds src dst)[j]! := by
  unfold addPredEdge
  by_cases hdst : dst < preds.size
  · simp only [hdst, ↓reduceIte]
    by_cases hlt : src < dst
    · simp only [hlt, ↓reduceIte]
      cases hcur : preds[dst]! with
      | none =>
        by_cases heq : j = dst
        · subst heq; rw [hcur, getElem_bang_set_bang_self preds j _ hdst]; trivial
        · rw [getElem_bang_set_bang_ne preds dst j _ heq]; exact PredLe.refl _
      | single u0 =>
        by_cases hu : (u0 == src) = true
        · simp only [hu, ↓reduceIte]; exact PredLe.refl _
        · have huf : (u0 == src) = false := Bool.eq_false_iff.mpr hu
          simp only [huf, Bool.false_eq_true, ↓reduceIte]
          by_cases heq : j = dst
          · subst heq; rw [hcur, getElem_bang_set_bang_self preds j .multi hdst]; trivial
          · rw [getElem_bang_set_bang_ne preds dst j .multi heq]; exact PredLe.refl _
      | multi => exact PredLe.refl _
    · simp only [hlt, ↓reduceIte]
      by_cases heq : j = dst
      · subst heq; rw [getElem_bang_set_bang_self preds j .multi hdst]; cases preds[j]! <;> trivial
      · rw [getElem_bang_set_bang_ne preds dst j .multi heq]; exact PredLe.refl _
  · simp only [hdst, ↓reduceIte]; exact PredLe.refl _

private theorem addPredEdge_self_ge (preds : Array PredKind) (src dst : Nat) (hdst : dst < preds.size) :
    if src < dst then PredLe (.single src) (addPredEdge preds src dst)[dst]!
    else (addPredEdge preds src dst)[dst]! = .multi := by
  unfold addPredEdge
  simp only [hdst, ↓reduceIte]
  by_cases hlt : src < dst
  · simp only [hlt, ↓reduceIte]
    cases hcur : preds[dst]! with
    | none => rw [getElem_bang_set_bang_self preds dst _ hdst]; rfl
    | single u0 =>
      by_cases hu : (u0 == src) = true
      · simp only [hu, ↓reduceIte, hcur]; exact (beq_iff_eq.mp hu).symm
      · have huf : (u0 == src) = false := Bool.eq_false_iff.mpr hu
        simp only [huf, Bool.false_eq_true, ↓reduceIte, getElem_bang_set_bang_self preds dst .multi hdst]; trivial
    | multi => simp only [hcur]; trivial
  · simp only [hlt, ↓reduceIte, getElem_bang_set_bang_self preds dst .multi hdst]

private theorem addPredEdge_single_witness (preds : Array PredKind) (src dst j u : Nat)
    (h1 : (addPredEdge preds src dst)[j]! = .single u) :
    preds[j]! = .single u ∨ (j = dst ∧ u = src ∧ src < dst) := by
  unfold addPredEdge at h1
  by_cases hdst : dst < preds.size
  · simp only [hdst, ↓reduceIte] at h1
    by_cases hlt : src < dst
    · simp only [hlt, ↓reduceIte] at h1
      cases hcur : preds[dst]! with
      | none =>
        simp only [hcur] at h1
        by_cases heq : j = dst
        · subst heq
          rw [getElem_bang_set_bang_self preds j _ hdst] at h1
          injection h1 with hu; exact Or.inr ⟨rfl, hu.symm, hlt⟩
        · rw [getElem_bang_set_bang_ne preds dst j _ heq] at h1; exact Or.inl h1
      | single u0 =>
        simp only [hcur] at h1
        by_cases hu : (u0 == src) = true
        · simp only [hu, ↓reduceIte] at h1; exact Or.inl h1
        · have huf : (u0 == src) = false := Bool.eq_false_iff.mpr hu
          simp only [huf, Bool.false_eq_true, ↓reduceIte] at h1
          by_cases heq : j = dst
          · subst heq; rw [getElem_bang_set_bang_self preds j .multi hdst] at h1; cases h1
          · rw [getElem_bang_set_bang_ne preds dst j .multi heq] at h1; exact Or.inl h1
      | multi => simp only [hcur] at h1; exact Or.inl h1
    · simp only [hlt, ↓reduceIte] at h1
      by_cases heq : j = dst
      · subst heq; rw [getElem_bang_set_bang_self preds j .multi hdst] at h1; cases h1
      · rw [getElem_bang_set_bang_ne preds dst j .multi heq] at h1; exact Or.inl h1
  · simp only [hdst, ↓reduceIte] at h1; exact Or.inl h1

private theorem markPredMulti_single_witness (preds : Array PredKind) (idx j u : Nat)
    (h1 : (markPredMulti preds idx)[j]! = .single u) :
    preds[j]! = .single u := by
  unfold markPredMulti at h1
  split at h1
  · by_cases heq : j = idx
    · subst heq; rw [getElem_bang_set_bang_self preds j .multi ‹_›] at h1; cases h1
    · rw [getElem_bang_set_bang_ne preds idx j .multi heq] at h1; exact h1
  · exact h1

private theorem markPredMultiList_spec (preds : Array PredKind) :
    ∀ ts : List Nat,
      (markPredMultiList preds ts).size = preds.size ∧
      (∀ j : Nat, PredLe preds[j]! (markPredMultiList preds ts)[j]!) ∧
      (∀ t ∈ ts, t < preds.size → (markPredMultiList preds ts)[t]! = .multi) ∧
      (∀ (j u : Nat), (markPredMultiList preds ts)[j]! = PredKind.single u → preds[j]! = PredKind.single u)
  | [] => ⟨rfl, fun _ => PredLe.refl _, (fun _ h _ => nomatch h), fun _ _ h => h⟩
  | t :: ts => by
    obtain ⟨hsz, hle, hmem, hwit⟩ := markPredMultiList_spec (markPredMulti preds t) ts
    refine ⟨hsz.trans (markPredMulti_size preds t),
      fun j => (markPredMulti_le preds t j).trans (hle j), ?_, fun j u h =>
        markPredMulti_single_witness preds t j u (hwit j u h)⟩
    intro x hx hxl
    rcases List.mem_cons.mp hx with rfl | htail
    · have h1 := hle x
      rw [markPredMulti_self preds x hxl] at h1
      simp only [markPredMultiList]
      cases h2 : (markPredMultiList (markPredMulti preds x) ts)[x]! with
      | multi => rfl
      | none | single _ => rw [h2] at h1; exact False.elim h1
    · exact hmem x htail (by rw [markPredMulti_size]; exact hxl)

private theorem addPredEdgeList_spec (preds : Array PredKind) (src : Nat) :
    ∀ ts : List Nat,
      (addPredEdgeList preds src ts).size = preds.size ∧
      (∀ j : Nat, PredLe preds[j]! (addPredEdgeList preds src ts)[j]!) ∧
      (∀ t ∈ ts, t < preds.size →
        if src < t then PredLe (PredKind.single src) (addPredEdgeList preds src ts)[t]!
        else (addPredEdgeList preds src ts)[t]! = PredKind.multi) ∧
      (∀ (j u : Nat), (addPredEdgeList preds src ts)[j]! = PredKind.single u →
        preds[j]! = PredKind.single u ∨ (j ∈ ts ∧ u = src ∧ src < j))
  | [] => ⟨rfl, fun _ => PredLe.refl _, (fun _ h _ => nomatch h), fun _ _ h => Or.inl h⟩
  | t :: ts => by
    obtain ⟨hsz, hle, hmem, hwit⟩ := addPredEdgeList_spec (addPredEdge preds src t) src ts
    refine ⟨hsz.trans (addPredEdge_size preds src t),
      fun j => (addPredEdge_le preds src t j).trans (hle j), ?_, ?_⟩
    · intro x hx hxl
      rcases List.mem_cons.mp hx with rfl | htail
      · have hself := addPredEdge_self_ge preds src x hxl
        have hmon := hle x
        simp only [addPredEdgeList]
        by_cases hlt : src < x
        · simp only [hlt, ↓reduceIte] at hself ⊢
          exact hself.trans hmon
        · simp only [hlt, ↓reduceIte] at hself ⊢
          rw [hself] at hmon
          cases h2 : (addPredEdgeList (addPredEdge preds src x) src ts)[x]! with
          | multi => rfl
          | none | single _ => rw [h2] at hmon; exact False.elim hmon
      · exact hmem x htail (by rw [addPredEdge_size]; exact hxl)
    · intro j u h
      rcases hwit j u h with hprev | ⟨hjt, rfl, hlt⟩
      · rcases addPredEdge_single_witness preds src t j u hprev with h0 | ⟨rfl, rfl, hlt⟩
        · exact Or.inl h0
        · exact Or.inr ⟨List.mem_cons_self .., rfl, hlt⟩
      · exact Or.inr ⟨List.mem_cons_of_mem _ hjt, rfl, hlt⟩

private theorem computeEbbPredsAux_spec (ops : Array (Option IrOp)) (reach : Array Bool) :
    ∀ (rem u : Nat) (preds : Array PredKind),
      u + rem = ops.size →
      preds.size = ops.size →
      let res := computeEbbPredsAux ops reach rem u preds
      res.size = ops.size ∧
      (∀ j : Nat, PredLe preds[j]! res[j]!) ∧
      (∀ w : Nat, u ≤ w → w < ops.size → reach[w]! = true →
        (∀ t ∈ opPropagateTargets w ops[w]!, t < ops.size →
          if w < t then PredLe (PredKind.single w) res[t]! else res[t]! = PredKind.multi) ∧
        (∀ t ∈ opResetTargets w ops[w]!, t < ops.size → res[t]! = PredKind.multi)) ∧
      (∀ (j src : Nat), res[j]! = PredKind.single src →
        preds[j]! = PredKind.single src ∨
        (u ≤ src ∧ src < ops.size ∧ src < j ∧ reach[src]! = true ∧ j ∈ opPropagateTargets src ops[src]!))
  | 0, u, preds, hsum, hsz =>
    ⟨hsz, fun _ => PredLe.refl _, fun w hw1 hw2 => absurd hw2 (by omega), fun _ _ h => Or.inl h⟩
  | rem + 1, u, preds, hsum, hsz => by
    unfold computeEbbPredsAux
    by_cases hru : reach[u]! = true
    · simp only [hru, ↓reduceIte]
      let p1 := addPredEdgeList preds u (opPropagateTargets u ops[u]!)
      let p2 := markPredMultiList p1 (opResetTargets u ops[u]!)
      obtain ⟨hp1_sz, hp1_le, hp1_mem, hp1_wit⟩ := addPredEdgeList_spec preds u (opPropagateTargets u ops[u]!)
      obtain ⟨hp2_sz, hp2_le, hp2_mem, hp2_wit⟩ := markPredMultiList_spec p1 (opResetTargets u ops[u]!)
      have hp1_ops : p1.size = ops.size := hp1_sz.trans hsz
      have hp2_ops : p2.size = ops.size := hp2_sz.trans hp1_ops
      obtain ⟨hr_sz, hr_le, hr_edges, hr_wit⟩ :=
        computeEbbPredsAux_spec ops reach rem (u + 1) p2 (by omega) hp2_ops
      refine ⟨hr_sz, fun j => ((hp1_le j).trans (hp2_le j)).trans (hr_le j), ?_, ?_⟩
      · intro w hw1 hw2 hrw
        by_cases hwu : w = u
        · subst hwu
          constructor
          · intro t ht htl
            have h1 := hp1_mem t ht (by omega)
            have hmon := (hp2_le t).trans (hr_le t)
            by_cases hlt : w < t
            · simp only [hlt, ↓reduceIte] at h1 ⊢
              exact h1.trans hmon
            · simp only [hlt, ↓reduceIte] at h1 ⊢
              rw [h1] at hmon
              cases hres : (computeEbbPredsAux ops reach rem (w + 1) p2)[t]! with
              | multi => rfl
              | none | single _ => rw [hres] at hmon; exact False.elim hmon
          · intro t ht htl
            have h1 := hp2_mem t ht (by rw [hp1_ops]; exact htl)
            have hmon := hr_le t
            rw [h1] at hmon
            cases hres : (computeEbbPredsAux ops reach rem (w + 1) p2)[t]! with
            | multi => rfl
            | none | single _ => rw [hres] at hmon; exact False.elim hmon
        · exact hr_edges w (by omega) hw2 hrw
      · intro j src hres
        rcases hr_wit j src hres with hp2s | ⟨h1, h2, h3, h4, h5⟩
        · have hp1s := hp2_wit j src hp2s
          rcases hp1_wit j src hp1s with h0 | ⟨hjmem, rfl, hlt⟩
          · exact Or.inl h0
          · exact Or.inr ⟨Nat.le_refl _, by omega, hlt, hru, hjmem⟩
        · exact Or.inr ⟨by omega, h2, h3, h4, h5⟩
    · have hruf : reach[u]! = false := Bool.eq_false_iff.mpr hru
      simp only [hruf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hr_sz, hr_le, hr_edges, hr_wit⟩ :=
        computeEbbPredsAux_spec ops reach rem (u + 1) preds (by omega) hsz
      refine ⟨hr_sz, hr_le, ?_, ?_⟩
      · intro w hw1 hw2 hrw
        have hne : w ≠ u := by intro heq; subst heq; rw [hruf] at hrw; cases hrw
        exact hr_edges w (by omega) hw2 hrw
      · intro j src hres
        rcases hr_wit j src hres with h0 | ⟨h1, h2, h3, h4, h5⟩
        · exact Or.inl h0
        · exact Or.inr ⟨by omega, h2, h3, h4, h5⟩

/-- Complete soundness specification of `computeEbbPreds`. -/
theorem computeEbbPreds_spec (prog : IrProg) (reach : Array Bool) :
    let preds := computeEbbPreds prog reach
    preds.size = prog.ops.size ∧
    (prog.entryPc < prog.ops.size → preds[prog.entryPc]! = .multi) ∧
    (∀ w : Nat, w < prog.ops.size → reach[w]! = true →
      (∀ t ∈ opPropagateTargets w prog.ops[w]!, t < prog.ops.size →
        if w < t then PredLe (.single w) preds[t]! else preds[t]! = .multi) ∧
      (∀ t ∈ opResetTargets w prog.ops[w]!, t < prog.ops.size → preds[t]! = .multi)) ∧
    (∀ v src : Nat, preds[v]! = .single src →
      src < prog.ops.size ∧ src < v ∧ reach[src]! = true ∧
      v ∈ opPropagateTargets src prog.ops[src]!) := by
  unfold computeEbbPreds
  dsimp only
  let init0 := Array.replicate prog.ops.size PredKind.none
  let init1 := markPredMulti init0 prog.entryPc
  have hinit_sz : init1.size = prog.ops.size := by
    rw [markPredMulti_size, Array.size_replicate]
  obtain ⟨hsz, hle, hedges, hwit⟩ :=
    computeEbbPredsAux_spec prog.ops reach prog.ops.size 0 init1 (by omega) hinit_sz
  refine ⟨hsz, ?_, fun w hw hrw => hedges w (Nat.zero_le _) hw hrw, ?_⟩
  · intro hent
    have hm := hle prog.entryPc
    rw [markPredMulti_self init0 prog.entryPc (by simp [init0, hent])] at hm
    cases hres : (computeEbbPredsAux prog.ops reach prog.ops.size 0 init1)[prog.entryPc]! with
    | multi => rfl
    | none | single _ => rw [hres] at hm; exact False.elim hm
  · intro v src hres
    rcases hwit v src hres with h0 | ⟨_, h1, h2, h3, h4⟩
    · have h0' := markPredMulti_single_witness init0 prog.entryPc v src h0
      by_cases hv : v < prog.ops.size
      · rw [getElem!_pos init0 v (by simp [init0, hv])] at h0'
        simp [init0] at h0'
      · rw [getElem!_neg init0 v (by simp [init0, hv])] at h0'
        cases h0'
    · exact ⟨h1, h2, h3, h4⟩

/-- Key EBB corollary: if `preds[v]! = .single src`, then ANY reachable propagating transition
    `w → v` MUST come from `w = src`! -/
theorem computeEbbPreds_unique_pred (prog : IrProg) (reach : Array Bool)
    {w v src : Nat}
    (hw : w < prog.ops.size) (hrw : reach[w]! = true)
    (hv : v < prog.ops.size)
    (hmem : v ∈ opPropagateTargets w prog.ops[w]!)
    (hsing : (computeEbbPreds prog reach)[v]! = .single src) :
    w = src := by
  have hspec := (computeEbbPreds_spec prog reach).2.2.1 w hw hrw
  have h1 := hspec.1 v hmem hv
  rw [hsing] at h1
  split at h1
  · exact h1
  · cases h1

/-- Key EBB corollary: any reset target (`callImm` target/returnPc or `callSyscall` returnPc)
    has `preds[v]! = .multi` (never `.single`). -/
theorem computeEbbPreds_reset_multi (prog : IrProg) (reach : Array Bool)
    {w v : Nat} (hw : w < prog.ops.size) (hrw : reach[w]! = true)
    (hv : v < prog.ops.size) (hmem : v ∈ opResetTargets w prog.ops[w]!) :
    (computeEbbPreds prog reach)[v]! = .multi :=
  ((computeEbbPreds_spec prog reach).2.2.1 w hw hrw).2 v hmem hv

/-! ### 2.2 General Single-Slot `stepIr` Congruence & Safe Leader Table -/

/-- Whenever two `IrProg`s share `version`, `numSlots`, `isNone` mask, and the instruction at `st.vm.pc`,
    `stepIr` returns the exact same `IrStepOutcome` (letting every pass reuse `SuperInsn.stepIr_liveEq_preserve`
    directly on untouched slots!). -/
theorem stepIr_eq_of_same_slot {prog1 prog2 : IrProg} (sys : SyscallHandler) (st : IrState)
    (hver : prog1.version = prog2.version)
    (hslots : prog1.numSlots = prog2.numSlots)
    (hnone : ∀ p : Nat, prog1.ops[p]!.isNone = prog2.ops[p]!.isNone)
    (hop : prog1.ops[st.vm.pc]! = prog2.ops[st.vm.pc]!) :
    stepIr prog1 sys st = stepIr prog2 sys st := by
  unfold stepIr
  rw [hslots, hop]
  split
  · rfl
  · split
    · rfl
    · cases prog2.ops[st.vm.pc]! with
      | none => rfl
      | some op =>
        cases op with
        | sbpf insn =>
          unfold stepSbpfIr
          rw [hver, hslots]
          cases insn with
          | callReg r => simp only [hnone]
          | _ => rfl
        | fusedCmpBranch _ _ => rw [hver]
        | _ => rfl

/-- All safe basic-block leader targets produced by `slot` at `pc`. -/
def opSafeLeaderTargets (pc : Nat) (slot : Option IrOp) : List Nat :=
  match slot with
  | none => [pc + 1]
  | some op =>
    match op with
    | .sbpf (.ja off) => [jumpTargetPc pc off, pc + 1]
    | .sbpf (.jcc64Imm _ _ off _) | .sbpf (.jcc64Reg _ _ _ off)
    | .sbpf (.jcc32Imm _ _ off _) | .sbpf (.jcc32Reg _ _ _ off) =>
      [jumpTargetPc pc off, pc + 1]
    | .sbpf (.callImm tgt) => [tgt, pc + 1]
    | .sbpf (.callSyscall _) | .sbpf (.callReg _) | .sbpf .exit => [pc + 1]
    | .sbpf (.lddw _ _) => [pc + 1, pc + 2]
    | .fusedCmpBranch fb _ => (pc + 1) :: fusedBranchSuccs fb
    | _ => []

@[inline] def markSafeLeader (leaders : Array Bool) (idx : Nat) : Array Bool :=
  if idx < leaders.size then leaders.set! idx true else leaders

def markSafeLeadersList (leaders : Array Bool) : List Nat → Array Bool
  | []      => leaders
  | x :: xs => markSafeLeadersList (markSafeLeader leaders x) xs

def computeSafeLeadersAux (ops : Array (Option IrOp)) : Nat → Nat → Array Bool → Array Bool
  | 0, _, leaders => leaders
  | rem + 1, pc, leaders =>
    computeSafeLeadersAux ops rem (pc + 1) (markSafeLeadersList leaders (opSafeLeaderTargets pc ops[pc]!))

/-- Compute sound basic-block leader flags in one strictly `O(N)` pass. -/
def computeSafeLeaders (prog : IrProg) : Array Bool :=
  let init0 := Array.replicate prog.ops.size false
  let init1 := markSafeLeader (markSafeLeader init0 0) prog.entryPc
  computeSafeLeadersAux prog.ops prog.ops.size 0 init1

private theorem markSafeLeader_size (l : Array Bool) (idx : Nat) :
    (markSafeLeader l idx).size = l.size := by
  unfold markSafeLeader; split <;> simp

private theorem markSafeLeader_self (l : Array Bool) (idx : Nat) (h : idx < l.size) :
    (markSafeLeader l idx)[idx]! = true := by
  unfold markSafeLeader; simp only [h, ↓reduceIte, getElem_bang_set_bang_self l idx true h]

private theorem markSafeLeader_mono (l : Array Bool) (idx j : Nat) (hj : l[j]! = true) :
    (markSafeLeader l idx)[j]! = true := by
  unfold markSafeLeader
  split
  · by_cases heq : j = idx
    · subst heq; exact getElem_bang_set_bang_self l j true ‹_›
    · rw [getElem_bang_set_bang_ne l idx j true heq]; exact hj
  · exact hj

private theorem markSafeLeadersList_spec (l : Array Bool) :
    ∀ xs : List Nat,
      (markSafeLeadersList l xs).size = l.size ∧
      (∀ j : Nat, l[j]! = true → (markSafeLeadersList l xs)[j]! = true) ∧
      (∀ x ∈ xs, x < l.size → (markSafeLeadersList l xs)[x]! = true)
  | [] => ⟨rfl, fun _ h => h, (fun _ h _ => nomatch h)⟩
  | y :: ys => by
    obtain ⟨hsz, hmono, hmem⟩ := markSafeLeadersList_spec (markSafeLeader l y) ys
    refine ⟨hsz.trans (markSafeLeader_size l y),
      fun j hj => hmono j (markSafeLeader_mono l y j hj), ?_⟩
    intro x hx hxl
    rcases List.mem_cons.mp hx with rfl | htail
    · exact hmono x (markSafeLeader_self l x hxl)
    · exact hmem x htail (by rw [markSafeLeader_size]; exact hxl)

private theorem computeSafeLeadersAux_spec (ops : Array (Option IrOp)) :
    ∀ (rem pc : Nat) (l : Array Bool),
      pc + rem = ops.size → l.size = ops.size →
      let res := computeSafeLeadersAux ops rem pc l
      res.size = ops.size ∧
      (∀ j : Nat, l[j]! = true → res[j]! = true) ∧
      (∀ k : Nat, pc ≤ k → k < ops.size →
        ∀ t ∈ opSafeLeaderTargets k ops[k]!, t < ops.size → res[t]! = true)
  | 0, pc, l, hsum, hsz =>
    ⟨hsz, fun _ h => h, fun k hk1 hk2 => absurd hk2 (by omega)⟩
  | rem + 1, pc, l, hsum, hsz => by
    unfold computeSafeLeadersAux
    let l1 := markSafeLeadersList l (opSafeLeaderTargets pc ops[pc]!)
    obtain ⟨h1_sz, h1_mono, h1_mem⟩ := markSafeLeadersList_spec l (opSafeLeaderTargets pc ops[pc]!)
    obtain ⟨hr_sz, hr_mono, hr_tgt⟩ :=
      computeSafeLeadersAux_spec ops rem (pc + 1) l1 (by omega) (h1_sz.trans hsz)
    refine ⟨hr_sz, fun j hj => hr_mono j (h1_mono j hj), ?_⟩
    intro k hk1 hk2 t ht htl
    by_cases hke : k = pc
    · subst hke; exact hr_mono t (h1_mem t ht (by omega))
    · exact hr_tgt k (by omega) hk2 t ht htl

theorem computeSafeLeaders_spec (prog : IrProg) :
    let l := computeSafeLeaders prog
    l.size = prog.ops.size ∧
    (prog.entryPc < prog.ops.size → l[prog.entryPc]! = true) ∧
    (∀ k : Nat, k < prog.ops.size →
      ∀ t ∈ opSafeLeaderTargets k prog.ops[k]!, t < prog.ops.size → l[t]! = true) := by
  unfold computeSafeLeaders
  dsimp only
  let init0 := Array.replicate prog.ops.size false
  let init1 := markSafeLeader (markSafeLeader init0 0) prog.entryPc
  have hsz : init1.size = prog.ops.size := by
    rw [markSafeLeader_size, markSafeLeader_size, Array.size_replicate]
  obtain ⟨hr_sz, hr_mono, hr_tgt⟩ :=
    computeSafeLeadersAux_spec prog.ops prog.ops.size 0 init1 (by omega) hsz
  refine ⟨hr_sz, fun hent => hr_mono prog.entryPc ?_, fun k hk => hr_tgt k (Nat.zero_le _) hk⟩
  exact markSafeLeader_self _ prog.entryPc (by rw [markSafeLeader_size, Array.size_replicate]; exact hent)

/-! ### 2.3 Call-Frame Stack Membership Helpers -/

private theorem array_push_mem_frames (frames : Array CallFrame) (f0 f : CallFrame)
    (h : f ∈ frames.push f0) : f ∈ frames ∨ f = f0 := by
  have hl : f ∈ (frames.push f0).toList := Array.mem_def.mp h
  rw [Array.toList_push, List.mem_append, List.mem_singleton] at hl
  rcases hl with h1 | h2
  · exact Or.inl (Array.mem_def.mpr h1)
  · exact Or.inr h2

private theorem array_pop_mem_frames (frames : Array CallFrame) (f : CallFrame)
    (h : f ∈ frames.pop) : f ∈ frames := by
  rw [Array.mem_iff_getElem] at h ⊢
  obtain ⟨i, hi, heq⟩ := h
  refine ⟨i, by simp at hi; omega, ?_⟩
  simpa [Array.getElem_pop] using heq

private theorem array_back_bang_mem_frames (frames : Array CallFrame) (hpos : frames.size > 0) :
    frames.back! ∈ frames := by
  have h1 : frames.back! = frames[frames.size - 1]'(by omega) := by
    simp [Array.back!, getElem!_pos, show frames.size - 1 < frames.size by omega]
  rw [h1]
  exact Array.getElem_mem (by omega)

/-! ## Section 3: Pass 1 — `O(N)` Live-Web Dead-Register Spill Rescue (`renameDeadSpillWebs`) -/

/-- Rename register `rOld` to `rFree`, leaving all other registers unchanged. -/
@[inline] def renameReg (rOld rFree r : Reg) : Reg :=
  if r == rOld then rFree else r

/-- Whether a `FastMemOp` mentions register `r` in any operand position. -/
def fastMemMentionsReg (body : FastMemOp) (r : Reg) : Bool :=
  match body with
  | .load _ dst base _     => dst == r || base == r
  | .storeReg _ base src _ => base == r || src == r
  | .storeImm _ base _ _   => base == r

/-- Whether an `IrOp` mentions register `r` in any operand position (conservative `true` on calls/exit). -/
def opMentionsReg (op : IrOp) (r : Reg) : Bool :=
  match op with
  | .sbpf (.alu64Imm _ dst _) | .sbpf (.alu32Imm _ dst _) | .sbpf (.endian _ dst)
  | .sbpf (.lddw dst _) | .sbpf (.stImm _ dst _ _)
  | .sbpf (.jcc64Imm _ dst _ _) | .sbpf (.jcc32Imm _ dst _ _) => dst == r
  | .sbpf (.alu64Reg _ dst src) | .sbpf (.alu32Reg _ dst src)
  | .sbpf (.ldx _ dst src _) | .sbpf (.stx _ dst src _)
  | .sbpf (.jcc64Reg _ dst src _) | .sbpf (.jcc32Reg _ dst src _) => dst == r || src == r
  | .sbpf (.ja _) | .nop _ => false
  | .sbpf (.callImm _) | .sbpf (.callSyscall _) | .sbpf (.callReg _) | .sbpf .exit => true
  | .fusedCmpBranch _ _ => true
  | .checkedWindow base _ _ _ body => base == r || fastMemMentionsReg body r
  | .fastMemLoad _ dst base _ => dst == r || base == r
  | .fastMemStoreReg _ base src _ => base == r || src == r
  | .fastMemStoreImm _ base _ _ => base == r
  | .frameBump _ _ _ _ => r == 10
  | .fastStackLoad _ dst _ => dst == r || r == 10
  | .fastStackStoreReg _ src _ => src == r || r == 10
  | .fastStackStoreImm _ _ _ => r == 10

/-- Whether `op` is a renamable straight-line 1-slot interior web op (`opSuccPcs op pc = some [pc + 1]`). -/
def opWebInteriorOk : IrOp → Bool
  | .sbpf (.alu64Imm _ _ _) | .sbpf (.alu64Reg _ _ _)
  | .sbpf (.alu32Imm _ _ _) | .sbpf (.alu32Reg _ _ _)
  | .sbpf (.endian _ _) | .sbpf (.ldx _ _ _ _)
  | .sbpf (.stx _ _ _ _) | .sbpf (.stImm _ _ _ _)
  | .nop _ | .fastMemLoad _ _ _ _ | .fastMemStoreReg _ _ _ _
  | .fastMemStoreImm _ _ _ _ | .checkedWindow _ _ _ _ _
  | .fastStackLoad _ _ _ | .fastStackStoreReg _ _ _ | .fastStackStoreImm _ _ _ => true
  | _ => false

/-- Whether `op` is a renamable web-closing op (any interior op OR a conditional branch `jcc*`). -/
def opWebEndOk : IrOp → Bool
  | .sbpf (.jcc64Imm _ _ _ _) | .sbpf (.jcc64Reg _ _ _ _)
  | .sbpf (.jcc32Imm _ _ _ _) | .sbpf (.jcc32Reg _ _ _ _) => true
  | op => opWebInteriorOk op

/-- Rename `rOld → rFree` across a `FastMemOp`. -/
def renameFastMemOp (rOld rFree : Reg) : FastMemOp → FastMemOp
  | .load w dst base off     => .load w (renameReg rOld rFree dst) (renameReg rOld rFree base) off
  | .storeReg w base src off => .storeReg w (renameReg rOld rFree base) (renameReg rOld rFree src) off
  | .storeImm w base off imm => .storeImm w (renameReg rOld rFree base) off imm

/-- Rename `rOld → rFree` across any `opWebEndOk` IR instruction. -/
def renameRegOp (rOld rFree : Reg) : IrOp → IrOp
  | .sbpf (.alu64Imm aop dst imm) => .sbpf (.alu64Imm aop (renameReg rOld rFree dst) imm)
  | .sbpf (.alu64Reg aop dst src) => .sbpf (.alu64Reg aop (renameReg rOld rFree dst) (renameReg rOld rFree src))
  | .sbpf (.alu32Imm aop dst imm) => .sbpf (.alu32Imm aop (renameReg rOld rFree dst) imm)
  | .sbpf (.alu32Reg aop dst src) => .sbpf (.alu32Reg aop (renameReg rOld rFree dst) (renameReg rOld rFree src))
  | .sbpf (.endian k dst) => .sbpf (.endian k (renameReg rOld rFree dst))
  | .sbpf (.ldx w dst src off) => .sbpf (.ldx w (renameReg rOld rFree dst) (renameReg rOld rFree src) off)
  | .sbpf (.stx w dst src off) => .sbpf (.stx w (renameReg rOld rFree dst) (renameReg rOld rFree src) off)
  | .sbpf (.stImm w dst off imm) => .sbpf (.stImm w (renameReg rOld rFree dst) off imm)
  | .sbpf (.jcc64Imm c dst off imm) => .sbpf (.jcc64Imm c (renameReg rOld rFree dst) off imm)
  | .sbpf (.jcc64Reg c dst src off) => .sbpf (.jcc64Reg c (renameReg rOld rFree dst) (renameReg rOld rFree src) off)
  | .sbpf (.jcc32Imm c dst off imm) => .sbpf (.jcc32Imm c (renameReg rOld rFree dst) off imm)
  | .sbpf (.jcc32Reg c dst src off) => .sbpf (.jcc32Reg c (renameReg rOld rFree dst) (renameReg rOld rFree src) off)
  | .checkedWindow base m s wr body => .checkedWindow (renameReg rOld rFree base) m s wr (renameFastMemOp rOld rFree body)
  | .fastMemLoad w dst base off => .fastMemLoad w (renameReg rOld rFree dst) (renameReg rOld rFree base) off
  | .fastMemStoreReg w base src off => .fastMemStoreReg w (renameReg rOld rFree base) (renameReg rOld rFree src) off
  | .fastMemStoreImm w base off imm => .fastMemStoreImm w (renameReg rOld rFree base) off imm
  | .fastStackLoad w dst off => .fastStackLoad w (renameReg rOld rFree dst) off
  | .fastStackStoreReg w src off => .fastStackStoreReg w (renameReg rOld rFree src) off
  | op => op

/-- Per-slot descriptor of a verified live-web rename. -/
structure WebSlot where
  rOld    : Reg
  rFree   : Reg
  isStart : Bool
  isEnd   : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Maximum web length scanned per clobbering spill-register write (`O(1)` bound). -/
abbrev maxWebLen : Nat := 16

/-- Check whether `rFree` is dead and unmentioned across `[pcStart .. pcEnd]`. -/
def checkFreeAcross (ops : Array (Option IrOp)) (lb la : Array RegMask)
    (rFree : Reg) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, k =>
    match ops[k]! with
    | none => false
    | some op =>
      if maskDead lb[k]! rFree && maskDead la[k]! rFree && !opMentionsReg op rFree then
        checkFreeAcross ops lb la rFree rem (k + 1)
      else false

/-- Exact top-level exit live mask for call-free Solana programs (`st.frames = #[]`):
    only return register `r0` is observed at top-level `.exit` (`0b0000_0000_0000_0001`),
    exposing dead caller-saved scratch registers `r1..r5` for spill rescue! -/
abbrev leafExitLiveMask : RegMask := 0x0001#16

/-- Flat 1-level live-before computation parameterized by `exitM` (`exitLiveMask` or `leafExitLiveMask`). -/
def insnBeforeMaskWithExit (exitM : RegMask) (insn : Insn) (afterMask : RegMask) : RegMask :=
  match insn with
  | .exit => exitM
  | .callImm _ | .callSyscall _ | .callReg _ => allSbpfRegsMask
  | .alu64Imm _ _ _ | .alu64Reg _ _ _ | .alu32Imm _ _ _ | .alu32Reg _ _ _
  | .endian _ _ | .lddw _ _ | .ldx _ _ _ _ | .stx _ _ _ _ | .stImm _ _ _ _
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _ =>
    (insnUseMask insn ||| (afterMask &&& ~~~(insnDefMask insn))) &&& allSbpfRegsMask

def computeBeforeMaskWithExit (exitM : RegMask) (op : IrOp) (afterMask : RegMask) : RegMask :=
  match op with
  | .sbpf insn => insnBeforeMaskWithExit exitM insn afterMask
  | .nop _ | .fusedCmpBranch _ _ | .checkedWindow _ _ _ _ _ | .fastMemLoad _ _ _ _
  | .fastMemStoreReg _ _ _ _ | .fastMemStoreImm _ _ _ _ | .frameBump _ _ _ _
  | .fastStackLoad _ _ _ | .fastStackStoreReg _ _ _ | .fastStackStoreImm _ _ _ =>
    (opUseMask op ||| (afterMask &&& ~~~(opDefMask op))) &&& allSbpfRegsMask

def computeLivenessAuxWithExit (exitM : RegMask) (ops : Array (Option IrOp)) :
    Nat → Array RegMask → Array RegMask → (Array RegMask × Array RegMask)
  | 0, lb, la => (lb, la)
  | pc + 1, lb, la =>
    match ops[pc]! with
    | none =>
      computeLivenessAuxWithExit exitM ops pc (lb.set! pc allSbpfRegsMask) (la.set! pc allSbpfRegsMask)
    | some op =>
      let afterM  := computeAfterMask ops lb pc op
      let beforeM := computeBeforeMaskWithExit exitM op afterM
      computeLivenessAuxWithExit exitM ops pc (lb.set! pc beforeM) (la.set! pc afterM)

def computeLivenessWithExit (prog : IrProg) (exitM : RegMask) : Array RegMask × Array RegMask :=
  let init := Array.replicate prog.ops.size allSbpfRegsMask
  computeLivenessAuxWithExit exitM prog.ops prog.ops.size init init

/-- Spill-pass liveness: uses exact `leafExitLiveMask` (`r0` only) for call-free programs,
    and full `SuperInsn.exitLiveMask` (`r0..r5, r10`) when internal calls are present. -/
def computeSpillLiveness (prog : IrProg) : Array RegMask × Array RegMask :=
  computeLivenessWithExit prog (if progHasCallImm prog then exitLiveMask else leafExitLiveMask)

/-- Pick the first dead scratch register `rFree ∈ {0..9}` (`rFree ≠ rOld`, not currently in `spilledMask`)
    free across `[pcStart .. pcEnd]`. -/
def pickFreeRegForWeb (ops : Array (Option IrOp)) (lb la : Array RegMask)
    (rOld : Reg) (spilledMask : RegMask) (pcStart pcEnd : Nat) : Option Reg :=
  let len := pcEnd - pcStart + 1
  let rec go : Nat → Option Reg
    | 0 => none
    | k + 1 =>
      let idx := 10 - (k + 1)
      let r : Reg := UInt8.ofNat idx
      if r != rOld && ((spilledMask &&& regMaskBit r) == 0#16) &&
         checkFreeAcross ops lb la r len pcStart then
        some r
      else
        go k
  go 10

/-- Extract the definite overwritten destination register `r < 10` of a non-stack-reload clobbering op
    (excludes `[r10 + off]` stack reloads so Pass 1 never disrupts Pass 3 reload forwarding!). -/
def opClobberDst : IrOp → Option Reg
  | .sbpf (.alu64Imm .mov dst _) | .sbpf (.alu32Imm .mov dst _) =>
    if dst.toNat < 10 then some dst else none
  | .sbpf (.alu64Reg .mov dst src) | .sbpf (.alu32Reg .mov dst src) =>
    if dst.toNat < 10 && src != dst then some dst else none
  | .sbpf (.ldx _ dst src _) | .fastMemLoad _ dst src _ =>
    if dst.toNat < 10 && src != dst && src != 10 then some dst else none
  | .checkedWindow base _ _ _ (.load _ dst b _) =>
    if dst.toNat < 10 && base != dst && b != dst && b != 10 then some dst else none
  | _ => none

/-- Extract the spilled source register `r < 10` from a `[r10 + off]` stack store. -/
def opStackStoreRegSrc : IrOp → Option Reg
  | .sbpf (.stx _ base src _) | .fastMemStoreReg _ base src _
  | .checkedWindow _ _ _ _ (.storeReg _ base src _) =>
    if base == 10 && src.toNat < 10 then some src else none
  | .fastStackStoreReg _ src _ =>
    if src.toNat < 10 then some src else none
  | _ => none

/-- Scan forward up to `maxWebLen` instructions from `pcStart` to find a closable web for `rOld`. -/
def findWebEnd (ops : Array (Option IrOp)) (lb la : Array RegMask) (leaders : Array Bool)
    (rOld : Reg) (spilledMask : RegMask) (pcStart : Nat) : Nat → Nat → Option (Nat × Reg)
  | 0, _ => none
  | rem + 1, k =>
    if k ≥ ops.size then none
    else if k > pcStart && leaders[k]! then none
    else
      match ops[k]! with
      | none => none
      | some op =>
        if !opWebEndOk op then none
        else if maskDead la[k]! rOld then
          match pickFreeRegForWeb ops lb la rOld spilledMask pcStart k with
          | some rFree => some (k, rFree)
          | none => none
        else if opWebInteriorOk op then
          findWebEnd ops lb la leaders rOld spilledMask pcStart rem (k + 1)
        else none

/-- Fill `webMap` entries for a discovered web `[pcStart .. pcEnd]`. -/
def fillWebMap (pcStart pcEnd : Nat) (rOld rFree : Reg) :
    Nat → Nat → Array (Option WebSlot) → Array (Option WebSlot)
  | 0, _, wm => wm
  | rem + 1, k, wm =>
    let ws : WebSlot := {
      rOld, rFree
      isStart := decide (k == pcStart)
      isEnd   := decide (k == pcEnd)
    }
    fillWebMap pcStart pcEnd rOld rFree rem (k + 1) (wm.set! k (some ws))

/-- Strictly `O(N)` single-pass heuristic builder of non-overlapping dead-spill rename webs. -/
def buildWebMapLoop (ops : Array (Option IrOp)) (lb la : Array RegMask) (leaders : Array Bool) :
    Nat → Nat → RegMask → Array (Option WebSlot) → Array (Option WebSlot)
  | 0, _, _, wm => wm
  | fuel + 1, pc, spilledMask, wm =>
    if pc ≥ ops.size then wm
    else
      let spilled := if leaders[pc]! then 0#16 else spilledMask
      match ops[pc]! with
      | none => buildWebMapLoop ops lb la leaders fuel (pc + 1) 0#16 wm
      | some op =>
        -- Check if `op` clobbers an active spilled register `rOld < 10` whose old value is dead in `lb[pc]`
        let tryWeb : Option (Nat × Reg × Reg) :=
          match opClobberDst op with
          | some rOld =>
            if ((spilled &&& regMaskBit rOld) != 0#16) && maskDead lb[pc]! rOld then
              match findWebEnd ops lb la leaders rOld spilled pc maxWebLen pc with
              | some (pcEnd, rFree) => some (pcEnd, rOld, rFree)
              | none => none
            else none
          | none => none
        match tryWeb with
        | some (pcEnd, rOld, rFree) =>
          let len := pcEnd - pc + 1
          let wm' := fillWebMap pc pcEnd rOld rFree len pc wm
          -- Keep `rOld` in `spilled` (rescued!) and skip past `pcEnd`
          buildWebMapLoop ops lb la leaders fuel (pcEnd + 1) spilled wm'
        | none =>
          let spilled' :=
            match opStackStoreRegSrc op with
            | some src => spilled ||| regMaskBit src
            | none =>
              match op with
              | .sbpf (.alu64Imm _ dst _) | .sbpf (.alu64Reg _ dst _)
              | .sbpf (.alu32Imm _ dst _) | .sbpf (.alu32Reg _ dst _)
              | .sbpf (.endian _ dst) | .sbpf (.lddw dst _)
              | .sbpf (.ldx _ dst _ _) | .fastMemLoad _ dst _ _
              | .fastStackLoad _ dst _ | .checkedWindow _ _ _ _ (.load _ dst _ _) =>
                if dst == 10 then 0#16 else spilled &&& ~~~(regMaskBit dst)
              | .frameBump _ _ _ _ | .sbpf (.callImm _) | .sbpf (.callSyscall _)
              | .sbpf (.callReg _) | .sbpf .exit => 0#16
              | .sbpf (.stx _ base _ _) | .sbpf (.stImm _ base _ _)
              | .fastMemStoreReg _ base _ _ | .fastMemStoreImm _ base _ _
              | .checkedWindow _ _ _ _ (.storeReg _ base _ _)
              | .checkedWindow _ _ _ _ (.storeImm _ base _ _) =>
                if base == 10 then spilled else 0#16
              | _ => spilled
          buildWebMapLoop ops lb la leaders fuel (pc + 1) spilled' wm

/-- Strictly `O(N)` linear verifier certifying that every slot in `webMap` satisfies all
    local liveness, non-interference, leader, and contiguity invariants! -/
def webSlotValidBool (ops : Array (Option IrOp)) (lb la : Array RegMask)
    (leaders : Array Bool) (wm : Array (Option WebSlot)) (k : Nat) : Bool :=
  let nextOk :=
    if k + 1 < ops.size then
      match wm[k + 1]! with
      | some wNext =>
        if !wNext.isStart then
          match wm[k]! with
          | some w => !w.isEnd && wNext.rOld == w.rOld && wNext.rFree == w.rFree
          | none => false
        else true
      | none => true
    else true
  let selfOk :=
    match wm[k]! with
    | none => true
    | some w =>
      decide (w.rOld.toNat < 10) &&
      decide (w.rFree.toNat < 10) &&
      (w.rOld != w.rFree) &&
      maskDead lb[k]! w.rFree &&
      maskDead la[k]! w.rFree &&
      (if w.isStart then maskDead lb[k]! w.rOld else !leaders[k]!) &&
      match ops[k]! with
      | none => false
      | some op =>
        !opMentionsReg op w.rFree &&
        if w.isEnd then
          opWebEndOk op && maskDead la[k]! w.rOld
        else
          opWebInteriorOk op && decide (k + 1 < ops.size) &&
          match wm[k + 1]! with
          | some wNext => !wNext.isStart && wNext.rOld == w.rOld && wNext.rFree == w.rFree
          | none => false
  nextOk && selfOk

def webMapValidLoop (ops : Array (Option IrOp)) (lb la : Array RegMask)
    (leaders : Array Bool) (wm : Array (Option WebSlot)) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, k =>
    if webSlotValidBool ops lb la leaders wm k then
      webMapValidLoop ops lb la leaders wm rem (k + 1)
    else false

def webMapValidBool (prog : IrProg) (lb la : Array RegMask)
    (leaders : Array Bool) (wm : Array (Option WebSlot)) : Bool :=
  wm.size == prog.ops.size &&
  webMapValidLoop prog.ops lb la leaders wm prog.ops.size 0

/-- Apply a certified `webMap` in one `O(N)` `Array.push` loop. -/
def applyWebMapLoop (ops : Array (Option IrOp)) (wm : Array (Option WebSlot)) :
    Nat → Nat → Array (Option IrOp) → Array (Option IrOp)
  | 0, _, acc => acc
  | rem + 1, k, acc =>
    let slot' :=
      match wm[k]! with
      | some w => ops[k]!.map (renameRegOp w.rOld w.rFree)
      | none   => ops[k]!
    applyWebMapLoop ops wm rem (k + 1) (acc.push slot')

/-- **Pass 1 (`renameDeadSpillWebs`):**
    Strictly `O(N)` Live-Web Dead-Register Spill Rescue pass using `SuperInsn.computeLiveness`.
    Redirects short clobbering def-use webs of spilled registers onto dead scratch registers
    with zero added instructions and zero added CUs! -/
def renameDeadSpillWebs (prog : IrProg) : IrProg :=
  if progHasCallReg prog then prog
  else
    let (lb, la) := computeSpillLiveness prog
    let leaders := computeSafeLeaders prog
    let wm0 := Array.replicate prog.ops.size (none : Option WebSlot)
    let wm := buildWebMapLoop prog.ops lb la leaders prog.ops.size 0 0#16 wm0
    if webMapValidBool prog lb la leaders wm then
      let ops' := applyWebMapLoop prog.ops wm prog.ops.size 0 (Array.emptyWithCapacity prog.ops.size)
      { prog with ops := ops' }
    else
      prog

/-- Count how many disjoint live webs were renamed by `renameDeadSpillWebs`. -/
def countRenamedWebs (prog : IrProg) : Nat :=
  if progHasCallReg prog then 0
  else
    let (lb, la) := computeSpillLiveness prog
    let leaders := computeSafeLeaders prog
    let wm0 := Array.replicate prog.ops.size (none : Option WebSlot)
    let wm := buildWebMapLoop prog.ops lb la leaders prog.ops.size 0 0#16 wm0
    if webMapValidBool prog lb la leaders wm then
      wm.foldl (fun acc ws? =>
        match ws? with
        | some ws => if ws.isStart then acc + 1 else acc
        | none    => acc) 0
    else 0

/-! ### 3.1 Pure-Kernel `WebEq` Algebra & Universal Soundness of `renameDeadSpillWebs` -/

private theorem applyWebMapLoop_spec (ops : Array (Option IrOp)) (wm : Array (Option WebSlot)) :
    ∀ (rem k : Nat) (acc : Array (Option IrOp)),
      k + rem = ops.size → acc.size = k →
      (∀ i, i < k → acc[i]! = match wm[i]! with | some w => ops[i]!.map (renameRegOp w.rOld w.rFree) | none => ops[i]!) →
      let res := applyWebMapLoop ops wm rem k acc
      res.size = ops.size ∧
      (∀ i, i < ops.size → res[i]! = match wm[i]! with | some w => ops[i]!.map (renameRegOp w.rOld w.rFree) | none => ops[i]!)
  | 0, k, acc, hsum, hsz, hprev => by
    have hk : k = ops.size := by omega
    subst hk; exact ⟨hsz, hprev⟩
  | rem + 1, k, acc, hsum, hsz, hprev => by
    unfold applyWebMapLoop
    let slot' := match wm[k]! with | some w => ops[k]!.map (renameRegOp w.rOld w.rFree) | none => ops[k]!
    apply applyWebMapLoop_spec ops wm rem (k + 1) (acc.push slot') (by omega) (by rw [Array.size_push, hsz])
    intro i hi
    by_cases hlt : i < k
    · have hi1 : i < acc.size := by omega
      have hi2 : i < (acc.push slot').size := by rw [Array.size_push]; omega
      rw [getElem!_pos _ i hi2, Array.getElem_push_lt hi1, ← getElem!_pos acc i hi1]
      exact hprev i hlt
    · have heq : i = k := by omega
      subst heq
      have hi2 : i < (acc.push slot').size := by rw [Array.size_push, hsz]; omega
      rw [getElem!_pos _ i hi2]
      subst hsz
      rw [Array.getElem_push_eq]

private theorem webMapValidLoop_spec (ops : Array (Option IrOp)) (lb la : Array RegMask)
    (leaders : Array Bool) (wm : Array (Option WebSlot)) :
    ∀ (rem k : Nat), k + rem = ops.size →
      webMapValidLoop ops lb la leaders wm rem k = true →
      ∀ j : Nat, k ≤ j → j < ops.size → webSlotValidBool ops lb la leaders wm j = true
  | 0, k, hsum, _, j, hj1, hj2 => absurd hj2 (by omega)
  | rem + 1, k, hsum, hok, j, hj1, hj2 => by
    unfold webMapValidLoop at hok
    split at hok
    · rename_i hself
      by_cases hjk : j = k
      · subst hjk; exact hself
      · exact webMapValidLoop_spec ops lb la leaders wm rem (k + 1) (by omega) hok j (by omega) hj2
    · cases hok

/-- Core 6-line magic lemma #1: entering a web at `isStart` where `rOld` is dead in `m`. -/
theorem webEq_of_eqExcept_dead {m : RegMask} {rOld rFree : Reg} {s1 s2 : VmState}
    (heq : EqExcept (maskDead m) s1 s2) (hdeadOld : maskDead m rOld = true) :
    EqExcept (maskDead m) (s1.setReg rOld (s1.getReg rFree)) s2 := by
  obtain ⟨hpc, hcu, hfr, hmem, hsz, hreg⟩ := heq
  refine ⟨hpc, hcu, hfr, hmem, by simp [VmState.setReg, hsz], fun i hi hd => ?_⟩
  simp only [VmState.setReg, array_set_bang_size] at hi ⊢
  have hne : i ≠ rOld.toNat := by
    intro heqi; subst heqi
    have hlt256 : rOld.toNat < 256 := rOld.toBitVec.isLt
    have hof : UInt8.ofNat rOld.toNat = rOld := by apply UInt8.eq_of_toBitVec_eq; simp
    have hf := hd hlt256
    rw [hof, hdeadOld] at hf; cases hf
  rw [getElem_bang_set_bang_ne s1.regs rOld.toNat i _ hne]
  exact hreg i hi hd

/-- Core 6-line magic lemma #2: exiting a web at `isEnd` where `rOld` is dead in `m`. -/
theorem eqExcept_of_webEq_dead {m : RegMask} {rOld rFree : Reg} {s1 s2 : VmState}
    (hweb : EqExcept (maskDead m) (s1.setReg rOld (s1.getReg rFree)) s2)
    (hdeadOld : maskDead m rOld = true) :
    EqExcept (maskDead m) s1 s2 := by
  obtain ⟨hpc, hcu, hfr, hmem, hsz, hreg⟩ := hweb
  simp only [VmState.setReg, array_set_bang_size] at hsz hreg
  refine ⟨hpc, hcu, hfr, hmem, hsz, fun i hi hd => ?_⟩
  have hne : i ≠ rOld.toNat := by
    intro heqi; subst heqi
    have hlt256 : rOld.toNat < 256 := rOld.toBitVec.isLt
    have hof : UInt8.ofNat rOld.toNat = rOld := by apply UInt8.eq_of_toBitVec_eq; simp
    have hf := hd hlt256
    rw [hof, hdeadOld] at hf; cases hf
  have h1 := hreg i hi hd
  rwa [getElem_bang_set_bang_ne s1.regs rOld.toNat i _ hne] at h1

/-- Reading `renameReg rOld rFree r` on `s1` equals reading `r` on `s2` under `WebEq`! -/
theorem webEq_getReg_rename {m : RegMask} {rOld rFree : Reg} {s1 s2 : VmState}
    (hwf1 : RegsWf s1) (hrOld : rOld.toNat < 10)
    (hweb : EqExcept (maskDead m) (s1.setReg rOld (s1.getReg rFree)) s2)
    (r : Reg) (hsub : MaskSub (regMaskBit r) m) :
    s1.getReg (renameReg rOld rFree r) = s2.getReg r := by
  have h1 : (s1.setReg rOld (s1.getReg rFree)).getReg r = s2.getReg r :=
    eqExcept_getReg_of_regMaskBit hweb r hsub
  rw [← h1]
  unfold renameReg
  by_cases hrr : r = rOld
  · subst hrr
    simp only [beq_self_eq_true, ↓reduceIte]
    have hlt : r.toNat < s1.regs.size := by unfold RegsWf at hwf1; omega
    exact (vmState_getReg_setReg_self s1 r (s1.getReg rFree) hlt).symm
  · have hbf : (r == rOld) = false := beq_eq_false_iff_ne.mpr hrr
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    exact (vmState_getReg_setReg_ne s1 rOld r (s1.getReg rFree) hrr).symm

/-- Unified register-write preservation lemma for `WebEq` (handles both `dst = rOld` and `dst ≠ rOld`)! -/
theorem webEq_setReg_rename {mBefore mNext : RegMask} {rOld rFree dst : Reg} {s1 s2 : VmState}
    (hwf1 : RegsWf s1) (hrOld : rOld.toNat < 10) (hrFree : rFree.toNat < 10) (hneOF : rOld ≠ rFree)
    (hdstNotFree : dst ≠ rFree)
    (hdeadFreeNext : maskDead mNext rFree = true)
    (hweb : EqExcept (maskDead mBefore) (s1.setReg rOld (s1.getReg rFree)) s2)
    (hsub : MaskSub (mNext &&& ~~~(regMaskBit dst)) mBefore) (v : UInt64) :
    EqExcept (maskDead mNext)
      ((s1.setReg (renameReg rOld rFree dst) v).setReg rOld
        ((s1.setReg (renameReg rOld rFree dst) v).getReg rFree))
      (s2.setReg dst v) := by
  have hbase := eqExcept_setReg_of_defMask dst v hsub hweb
  obtain ⟨hpc, hcu, hfr, hmem, hsz, hreg⟩ := hbase
  simp only [VmState.setReg, array_set_bang_size] at hsz hreg
  refine ⟨hpc, hcu, hfr, hmem, by simp [VmState.setReg, hsz], fun i hi hdNext => ?_⟩
  have hi1 : i < s1.regs.size := by simpa [VmState.setReg] using hi
  have hneFree : i ≠ rFree.toNat := by
    intro heqi; subst heqi
    have hlt256 : rFree.toNat < 256 := rFree.toBitVec.isLt
    have hof : UInt8.ofNat rFree.toNat = rFree := by apply UInt8.eq_of_toBitVec_eq; simp
    have hf := hdNext hlt256
    rw [hof, hdeadFreeNext] at hf; cases hf
  have h1 := hreg i hi1 hdNext
  by_cases hdo : dst = rOld
  · subst hdo
    simp only [renameReg, beq_self_eq_true, ↓reduceIte]
    have hrf_lt : rFree.toNat < s1.regs.size := by unfold RegsWf at hwf1; omega
    have hget : (s1.setReg rFree v).getReg rFree = v := vmState_getReg_setReg_self s1 rFree v hrf_lt
    rw [hget]
    simp only [VmState.setReg]
    by_cases hio : i = dst.toNat
    · subst hio
      rw [getElem_bang_set_bang_self _ dst.toNat v (by simp [hi1])]
      rw [getElem_bang_set_bang_self _ dst.toNat v (by simp [hi1])] at h1
      exact h1
    · rw [getElem_bang_set_bang_ne _ dst.toNat i v hio,
          getElem_bang_set_bang_ne _ rFree.toNat i v hneFree]
      rw [getElem_bang_set_bang_ne _ dst.toNat i v hio,
          getElem_bang_set_bang_ne _ dst.toNat i _ hio] at h1
      exact h1
  · have hbf : (dst == rOld) = false := beq_eq_false_iff_ne.mpr hdo
    simp only [renameReg, hbf, Bool.false_eq_true, ↓reduceIte]
    have hget : (s1.setReg dst v).getReg rFree = s1.getReg rFree :=
      vmState_getReg_setReg_ne s1 dst rFree v hdstNotFree.symm
    rw [hget]
    simp only [VmState.setReg]
    by_cases hio : i = rOld.toNat
    · subst hio
      have hne_od : rOld.toNat ≠ dst.toNat := fun heq => hdo (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq.symm))
      rw [getElem_bang_set_bang_self _ rOld.toNat _ (by simp [hi1])]
      rw [getElem_bang_set_bang_ne _ dst.toNat rOld.toNat v hne_od,
          getElem_bang_set_bang_self _ rOld.toNat _ hi1] at h1
      exact h1
    · rw [getElem_bang_set_bang_ne _ rOld.toNat i _ hio]
      by_cases hid : i = dst.toNat
      · subst hid
        rw [getElem_bang_set_bang_self _ dst.toNat v hi1]
        rw [getElem_bang_set_bang_self _ dst.toNat v (by simp [hi1])] at h1
        exact h1
      · rw [getElem_bang_set_bang_ne _ dst.toNat i v hid]
        rw [getElem_bang_set_bang_ne _ dst.toNat i v hid,
            getElem_bang_set_bang_ne _ rOld.toNat i _ hio] at h1
        exact h1

private theorem maskSub_keep_of_maskSub {mNext mBefore : RegMask} (dst : Reg)
    (h : MaskSub mNext mBefore) : MaskSub (mNext &&& ~~~(regMaskBit dst)) mBefore := by
  intro i hi h0
  have h1 := h i hi h0
  rw [bv16_and_one_shift_eq_zero_iff _ (by omega)] at h1 ⊢
  simp [BitVec.getLsbD_and, h1]

private theorem maskDead_of_maskSub {m1 m2 : RegMask} {r : Reg}
    (hsub : MaskSub m1 m2) (hd : maskDead m2 r = true) : maskDead m1 r = true := by
  have ⟨hlt, hf⟩ := (maskDead_iff m2 r).mp hd
  have h0 := (bv16_and_one_shift_eq_zero_iff m2 (by omega)).mpr hf
  have h1 := (bv16_and_one_shift_eq_zero_iff m1 (by omega)).mp (hsub r.toNat hlt h0)
  exact (maskDead_iff m1 r).mpr ⟨hlt, h1⟩

private theorem renameReg_ne_ten {rOld rFree : Reg} (h1 : rOld.toNat < 10) (_h2 : rFree.toNat < 10) :
    renameReg rOld rFree 10 = 10 := by
  unfold renameReg
  have hne : (10 : Reg) ≠ rOld := by
    intro heq; have := congrArg UInt8.toNat heq; change 10 = rOld.toNat at this; omega
  simp [beq_eq_false_iff_ne.mpr hne]

/-- Core single-step simulation for ANY renamed instruction `op` (`opWebEndOk op = true`) under `WebEq`! -/
private theorem stepIr_webEq_preserve (prog1 prog2 : IrProg) (lb : Array RegMask) (sys : SyscallHandler)
    (hver : prog1.version = prog2.version) (hslots : prog1.numSlots = prog2.numSlots)
    (hsz_lb : lb.size = prog2.ops.size)
    (rOld rFree : Reg) (hrOld : rOld.toNat < 10) (hrFree : rFree.toNat < 10) (hneOF : rOld ≠ rFree)
    (op : IrOp) (hok : opWebEndOk op = true)
    (hnoFree : opMentionsReg op rFree = false)
    {st1 st2 : IrState} (hv1 : IrStateValid st1) (hv2 : IrStateValid st2)
    (hwf1 : RegsWf st1.vm)
    (hpc_lt : st2.vm.pc < prog2.ops.size)
    (hop1 : prog1.ops[st1.vm.pc]! = some (renameRegOp rOld rFree op))
    (hop2 : prog2.ops[st2.vm.pc]! = some op)
    (hloc : lb[st2.vm.pc]! = computeBeforeMask op (computeAfterMask prog2.ops lb st2.vm.pc op))
    (hdeadFreeAfter : maskDead (computeAfterMask prog2.ops lb st2.vm.pc op) rFree = true)
    (hweb : EqExcept (maskDead (liveBeforeAt lb st2.vm.pc)) (st1.vm.setReg rOld (st1.vm.getReg rFree)) st2.vm) :
    match stepIr prog1 sys st1, stepIr prog2 sys st2 with
    | .halt c1 vm1, .halt c2 vm2 => OutcomeObsEq (.halt c1 vm1) (.halt c2 vm2)
    | .cont st1',   .cont st2'   =>
        EqExcept (maskDead (liveBeforeAt lb st2'.vm.pc)) (st1'.vm.setReg rOld (st1'.vm.getReg rFree)) st2'.vm ∧
        (∃ succs, opSuccPcs op st2.vm.pc = some succs ∧ st2'.vm.pc ∈ succs)
    | _,            _            => False := by
  have hpc_eq : st1.vm.pc = st2.vm.pc := hweb.1
  have hcu_eq : st1.vm.cu = st2.vm.cu := hweb.2.1
  have hfr_eq : st1.vm.frames = st2.vm.frames := hweb.2.2.1
  have hmem_eq : st1.vm.mem = st2.vm.mem := hweb.2.2.2.1
  have hlb_pc : liveBeforeAt lb st2.vm.pc = lb[st2.vm.pc]! := by simp [liveBeforeAt, hsz_lb, hpc_lt]
  rw [hlb_pc] at hweb
  have hweb1 : EqExcept (maskDead lb[st2.vm.pc]!)
      ({ st1.vm with cu := st1.vm.cu - 1 }.setReg rOld ({ st1.vm with cu := st1.vm.cu - 1 }.getReg rFree))
      { st2.vm with cu := st2.vm.cu - 1 } := by
    rw [hcu_eq]; exact EqExcept.with_cu hweb (st2.vm.cu - 1)
  have hwf1' : RegsWf { st1.vm with cu := st1.vm.cu - 1 } := hwf1
  have hv1' : IrStateValid { st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } } :=
    irStateValid_with_cu_pc hv1 (st1.vm.cu - 1) st1.vm.pc
  have hv2' : IrStateValid { st2 with vm := { st2.vm with cu := st2.vm.cu - 1 } } :=
    irStateValid_with_cu_pc hv2 (st2.vm.cu - 1) st2.vm.pc
  have hhalt_obs : ∀ (c : ExitCode), c ≠ .ok →
      OutcomeObsEq (.halt c { st1.vm with cu := st1.vm.cu - 1 }) (.halt c { st2.vm with cu := st2.vm.cu - 1 }) := by
    intro c hc
    have ⟨a1, a2, a3, a4, _, _⟩ := hweb1
    exact ⟨rfl, a1, a2, a3, a4, fun h => absurd h hc⟩
  by_cases hcu : st2.vm.cu ≤ 0
  · have hcu1 : st1.vm.cu ≤ 0 := by rw [hcu_eq]; exact hcu
    simp only [stepIr, hcu, hcu1, ↓reduceIte]
    exact ⟨rfl, hpc_eq, hcu_eq, hfr_eq, hmem_eq, fun h => absurd h (by decide)⟩
  · have hcu1 : ¬ (st1.vm.cu ≤ 0) := by rw [hcu_eq]; exact hcu
    by_cases hpc_ge : st2.vm.pc ≥ prog2.numSlots
    · have hpc1 : st1.vm.pc ≥ prog1.numSlots := by rw [hpc_eq, hslots]; exact hpc_ge
      simp only [stepIr, hcu, hcu1, hpc_ge, hpc1, ↓reduceIte]
      exact ⟨rfl, hpc_eq, by simp [hcu_eq], hfr_eq, hmem_eq, fun h => absurd h (by decide)⟩
    · have hpc1 : ¬ (st1.vm.pc ≥ prog1.numSlots) := by rw [hpc_eq, hslots]; exact hpc_ge
      have hmaskUse : ∀ u d a, lb[st2.vm.pc]! = (u ||| (a &&& ~~~d)) &&& allSbpfRegsMask → MaskSub u lb[st2.vm.pc]! :=
        fun _ _ _ h => by rw [h]; exact (MaskSub.or_left _ _).trans (MaskSub.and_allSbpf _)
      have hmaskKeep : ∀ u d a, lb[st2.vm.pc]! = (u ||| (a &&& ~~~d)) &&& allSbpfRegsMask → MaskSub (a &&& ~~~d) lb[st2.vm.pc]! :=
        fun _ _ _ h => by rw [h]; exact (MaskSub.or_right _ _).trans (MaskSub.and_allSbpf _)
      have hmaskAfter : ∀ u d a, lb[st2.vm.pc]! = (u ||| (a &&& ~~~d)) &&& allSbpfRegsMask → d = 0#16 → MaskSub a lb[st2.vm.pc]! := by
        intro u d a h hd
        have hk := hmaskKeep u d a h
        rw [hd] at hk
        have hnot0 : ~~~(0#16 : BitVec 16) = BitVec.allOnes 16 := by decide
        rwa [hnot0, BitVec.and_allOnes] at hk
      cases op with
      | sbpf insn =>
        cases insn with
        | alu64Imm aop dst imm =>
          simp only [opMentionsReg, beq_eq_false_iff_ne] at hnoFree
          simp only [computeBeforeMask, insnBeforeMask] at hloc
          have huse := hmaskUse _ _ _ hloc
          have hkeep := hmaskKeep _ _ _ hloc
          have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
            (.sbpf (.alu64Imm aop dst imm)) [st2.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
          have hdFreeNext := maskDead_of_maskSub hsucc hdeadFreeAfter
          have hval : evalAlu64 prog2.version aop true ({ st1.vm with cu := st1.vm.cu - 1 }.getReg (renameReg rOld rFree dst)) (sext32To64 imm) =
              evalAlu64 prog2.version aop true ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) := by
            cases hmov : aop == .mov with
            | true =>
              have : aop = .mov := by cases aop <;> first | rfl | exact absurd hmov (by decide)
              subst this; rfl
            | false =>
              simp only [insnUseMask, hmov, Bool.false_eq_true, ↓reduceIte] at huse
              rw [webEq_getReg_rename hwf1' hrOld hweb1 dst huse]
          simp only [stepIr, hcu, hcu1, hpc_ge, hpc1, hop1, hop2, ↓reduceIte, renameRegOp,
            stepSbpfIr, hver, hval, IrState.setReg, Insn.slots]
          cases evalAlu64 prog2.version aop true ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) with
          | none => exact hhalt_obs .divByZeroOrOverflow (by decide)
          | some v =>
            rw [hpc_eq]
            refine ⟨?_, [st2.vm.pc + 1], rfl, List.mem_singleton.mpr rfl⟩
            have hsub_def : MaskSub (liveBeforeAt lb (st2.vm.pc + 1) &&& ~~~(regMaskBit dst)) lb[st2.vm.pc]! := by
              cases hmov : aop == .mov with
              | true =>
                simp only [insnDefMask, hmov, ↓reduceIte] at hkeep
                exact maskSub_keep_succ dst hsucc hkeep
              | false =>
                have ha := hmaskAfter _ _ _ hloc (by simp [insnDefMask, hmov])
                exact maskSub_keep_of_maskSub dst (hsucc.trans ha)
            exact EqExcept.with_pc
              (webEq_setReg_rename hwf1' hrOld hrFree hneOF hnoFree hdFreeNext hweb1 hsub_def v)
              (st2.vm.pc + 1)
        | alu64Reg aop dst src =>
          simp only [opMentionsReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnoFree
          obtain ⟨hdne, hsne⟩ := hnoFree
          simp only [computeBeforeMask, insnBeforeMask] at hloc
          have huse := hmaskUse _ _ _ hloc
          have hkeep := hmaskKeep _ _ _ hloc
          have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
            (.sbpf (.alu64Reg aop dst src)) [st2.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
          have hdFreeNext := maskDead_of_maskSub hsucc hdeadFreeAfter
          simp only [insnUseMask] at huse
          have hsrc := webEq_getReg_rename hwf1' hrOld hweb1 src ((MaskSub.or_right _ _).trans huse)
          have hval : evalAlu64 prog2.version aop false
              ({ st1.vm with cu := st1.vm.cu - 1 }.getReg (renameReg rOld rFree dst))
              ({ st1.vm with cu := st1.vm.cu - 1 }.getReg (renameReg rOld rFree src)) =
              evalAlu64 prog2.version aop false
              ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst)
              ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) := by
            cases hmov : aop == .mov with
            | true =>
              have : aop = .mov := by cases aop <;> first | rfl | exact absurd hmov (by decide)
              subst this; simp [evalAlu64, hsrc]
            | false =>
              simp only [hmov, Bool.false_eq_true, ↓reduceIte] at huse
              rw [webEq_getReg_rename hwf1' hrOld hweb1 dst ((MaskSub.or_left _ _).trans huse), hsrc]
          simp only [stepIr, hcu, hcu1, hpc_ge, hpc1, hop1, hop2, ↓reduceIte, renameRegOp,
            stepSbpfIr, hver, hval, IrState.setReg, Insn.slots]
          cases evalAlu64 prog2.version aop false ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) with
          | none => exact hhalt_obs .divByZeroOrOverflow (by decide)
          | some v =>
            rw [hpc_eq]
            refine ⟨?_, [st2.vm.pc + 1], rfl, List.mem_singleton.mpr rfl⟩
            have hsub_def : MaskSub (liveBeforeAt lb (st2.vm.pc + 1) &&& ~~~(regMaskBit dst)) lb[st2.vm.pc]! := by
              cases hmov : aop == .mov with
              | true =>
                simp only [insnDefMask, hmov, ↓reduceIte] at hkeep
                exact maskSub_keep_succ dst hsucc hkeep
              | false =>
                have ha := hmaskAfter _ _ _ hloc (by simp [insnDefMask, hmov])
                exact maskSub_keep_of_maskSub dst (hsucc.trans ha)
            exact EqExcept.with_pc
              (webEq_setReg_rename hwf1' hrOld hrFree hneOF hdne hdFreeNext hweb1 hsub_def v)
              (st2.vm.pc + 1)
        | alu32Imm aop dst imm =>
          simp only [opMentionsReg, beq_eq_false_iff_ne] at hnoFree
          simp only [computeBeforeMask, insnBeforeMask] at hloc
          have huse := hmaskUse _ _ _ hloc
          have hkeep := hmaskKeep _ _ _ hloc
          have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
            (.sbpf (.alu32Imm aop dst imm)) [st2.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
          have hdFreeNext := maskDead_of_maskSub hsucc hdeadFreeAfter
          have hval : evalAlu32 prog2.version aop true ({ st1.vm with cu := st1.vm.cu - 1 }.getReg (renameReg rOld rFree dst)) (sext32To64 imm) =
              evalAlu32 prog2.version aop true ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) := by
            cases hmov : aop == .mov with
            | true =>
              have : aop = .mov := by cases aop <;> first | rfl | exact absurd hmov (by decide)
              subst this; rfl
            | false =>
              simp only [insnUseMask, hmov, Bool.false_eq_true, ↓reduceIte] at huse
              rw [webEq_getReg_rename hwf1' hrOld hweb1 dst huse]
          simp only [stepIr, hcu, hcu1, hpc_ge, hpc1, hop1, hop2, ↓reduceIte, renameRegOp,
            stepSbpfIr, hver, hval, IrState.setReg, Insn.slots]
          cases evalAlu32 prog2.version aop true ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) with
          | none => exact hhalt_obs .divByZeroOrOverflow (by decide)
          | some v =>
            rw [hpc_eq]
            refine ⟨?_, [st2.vm.pc + 1], rfl, List.mem_singleton.mpr rfl⟩
            have hsub_def : MaskSub (liveBeforeAt lb (st2.vm.pc + 1) &&& ~~~(regMaskBit dst)) lb[st2.vm.pc]! := by
              cases hmov : aop == .mov with
              | true =>
                simp only [insnDefMask, hmov, ↓reduceIte] at hkeep
                exact maskSub_keep_succ dst hsucc hkeep
              | false =>
                have ha := hmaskAfter _ _ _ hloc (by simp [insnDefMask, hmov])
                exact maskSub_keep_of_maskSub dst (hsucc.trans ha)
            exact EqExcept.with_pc
              (webEq_setReg_rename hwf1' hrOld hrFree hneOF hnoFree hdFreeNext hweb1 hsub_def v)
              (st2.vm.pc + 1)
        | alu32Reg aop dst src =>
          simp only [opMentionsReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnoFree
          obtain ⟨hdne, hsne⟩ := hnoFree
          simp only [computeBeforeMask, insnBeforeMask] at hloc
          have huse := hmaskUse _ _ _ hloc
          have hkeep := hmaskKeep _ _ _ hloc
          have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
            (.sbpf (.alu32Reg aop dst src)) [st2.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
          have hdFreeNext := maskDead_of_maskSub hsucc hdeadFreeAfter
          simp only [insnUseMask] at huse
          have hsrc := webEq_getReg_rename hwf1' hrOld hweb1 src ((MaskSub.or_right _ _).trans huse)
          have hval : evalAlu32 prog2.version aop false
              ({ st1.vm with cu := st1.vm.cu - 1 }.getReg (renameReg rOld rFree dst))
              ({ st1.vm with cu := st1.vm.cu - 1 }.getReg (renameReg rOld rFree src)) =
              evalAlu32 prog2.version aop false
              ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst)
              ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) := by
            cases hmov : aop == .mov with
            | true =>
              have : aop = .mov := by cases aop <;> first | rfl | exact absurd hmov (by decide)
              subst this; simp [evalAlu32, hsrc]
            | false =>
              simp only [hmov, Bool.false_eq_true, ↓reduceIte] at huse
              rw [webEq_getReg_rename hwf1' hrOld hweb1 dst ((MaskSub.or_left _ _).trans huse), hsrc]
          simp only [stepIr, hcu, hcu1, hpc_ge, hpc1, hop1, hop2, ↓reduceIte, renameRegOp,
            stepSbpfIr, hver, hval, IrState.setReg, Insn.slots]
          cases evalAlu32 prog2.version aop false ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) with
          | none => exact hhalt_obs .divByZeroOrOverflow (by decide)
          | some v =>
            rw [hpc_eq]
            refine ⟨?_, [st2.vm.pc + 1], rfl, List.mem_singleton.mpr rfl⟩
            have hsub_def : MaskSub (liveBeforeAt lb (st2.vm.pc + 1) &&& ~~~(regMaskBit dst)) lb[st2.vm.pc]! := by
              cases hmov : aop == .mov with
              | true =>
                simp only [insnDefMask, hmov, ↓reduceIte] at hkeep
                exact maskSub_keep_succ dst hsucc hkeep
              | false =>
                have ha := hmaskAfter _ _ _ hloc (by simp [insnDefMask, hmov])
                exact maskSub_keep_of_maskSub dst (hsucc.trans ha)
            exact EqExcept.with_pc
              (webEq_setReg_rename hwf1' hrOld hrFree hneOF hdne hdFreeNext hweb1 hsub_def v)
              (st2.vm.pc + 1)
        | endian k dst =>
          simp only [opMentionsReg, beq_eq_false_iff_ne] at hnoFree
          simp only [computeBeforeMask, insnBeforeMask] at hloc
          have huse := hmaskUse _ _ _ hloc
          have ha := hmaskAfter _ _ _ hloc rfl
          have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
            (.sbpf (.endian k dst)) [st2.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
          have hdFreeNext := maskDead_of_maskSub hsucc hdeadFreeAfter
          simp only [insnUseMask] at huse
          have hdst := webEq_getReg_rename hwf1' hrOld hweb1 dst huse
          simp only [stepIr, hcu, hcu1, hpc_ge, hpc1, hop1, hop2, ↓reduceIte, renameRegOp,
            stepSbpfIr, hdst, IrState.setReg, Insn.slots]
          rw [hpc_eq]
          refine ⟨?_, [st2.vm.pc + 1], rfl, List.mem_singleton.mpr rfl⟩
          exact EqExcept.with_pc
            (webEq_setReg_rename hwf1' hrOld hrFree hneOF hnoFree hdFreeNext hweb1
              (maskSub_keep_of_maskSub dst (hsucc.trans ha)) _)
            (st2.vm.pc + 1)
        | ldx w dst src off =>
          simp only [opMentionsReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnoFree
          obtain ⟨hdne, _⟩ := hnoFree
          simp only [computeBeforeMask, insnBeforeMask] at hloc
          have huse := hmaskUse _ _ _ hloc
          have hkeep := hmaskKeep _ _ _ hloc
          simp only [insnUseMask] at huse; simp only [insnDefMask] at hkeep
          have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
            (.sbpf (.ldx w dst src off)) [st2.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
          have hdFreeNext := maskDead_of_maskSub hsucc hdeadFreeAfter
          have hsrc := webEq_getReg_rename hwf1' hrOld hweb1 src huse
          have hld : st1.vm.mem.load w ({ st1.vm with cu := st1.vm.cu - 1 }.getReg (renameReg rOld rFree src) + sextInt64 off.toInt) =
              st2.vm.mem.load w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src + sextInt64 off.toInt) := by
            rw [hmem_eq, hsrc]
          simp only [stepIr, hcu, hcu1, hpc_ge, hpc1, hop1, hop2, ↓reduceIte, renameRegOp,
            stepSbpfIr, hld, IrState.setReg, Insn.slots]
          cases st2.vm.mem.load w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src + sextInt64 off.toInt) with
          | none => exact hhalt_obs .accessViolation (by decide)
          | some v =>
            rw [hpc_eq]
            refine ⟨?_, [st2.vm.pc + 1], rfl, List.mem_singleton.mpr rfl⟩
            exact EqExcept.with_pc
              (webEq_setReg_rename hwf1' hrOld hrFree hneOF hdne hdFreeNext hweb1
                (maskSub_keep_succ dst hsucc hkeep) v)
              (st2.vm.pc + 1)
        | stx w dst src off =>
          simp only [computeBeforeMask, insnBeforeMask] at hloc
          have huse := hmaskUse _ _ _ hloc
          have ha := hmaskAfter _ _ _ hloc rfl
          simp only [insnUseMask] at huse
          have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
            (.sbpf (.stx w dst src off)) [st2.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
          have hdst := webEq_getReg_rename hwf1' hrOld hweb1 dst ((MaskSub.or_left _ _).trans huse)
          have hsrc := webEq_getReg_rename hwf1' hrOld hweb1 src ((MaskSub.or_right _ _).trans huse)
          have hst : st1.vm.mem.store w ({ st1.vm with cu := st1.vm.cu - 1 }.getReg (renameReg rOld rFree dst) + sextInt64 off.toInt)
                ({ st1.vm with cu := st1.vm.cu - 1 }.getReg (renameReg rOld rFree src)) =
              st2.vm.mem.store w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst + sextInt64 off.toInt)
                ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) := by
            rw [hmem_eq, hdst, hsrc]
          simp only [stepIr, hcu, hcu1, hpc_ge, hpc1, hop1, hop2, ↓reduceIte, renameRegOp,
            stepSbpfIr, hst, Insn.slots]
          cases st2.vm.mem.store w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst + sextInt64 off.toInt)
              ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) with
          | none => exact hhalt_obs .accessViolation (by decide)
          | some m' =>
            rw [hpc_eq]
            refine ⟨MaskSub.mono_eqExcept (hsucc.trans ha) (EqExcept.with_mem_pc hweb1 m' (st2.vm.pc + 1)),
                    [st2.vm.pc + 1], rfl, List.mem_singleton.mpr rfl⟩
        | stImm w dst off imm =>
          simp only [computeBeforeMask, insnBeforeMask] at hloc
          have huse := hmaskUse _ _ _ hloc
          have ha := hmaskAfter _ _ _ hloc rfl
          simp only [insnUseMask] at huse
          have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
            (.sbpf (.stImm w dst off imm)) [st2.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
          have hdst := webEq_getReg_rename hwf1' hrOld hweb1 dst huse
          have hst : st1.vm.mem.store w ({ st1.vm with cu := st1.vm.cu - 1 }.getReg (renameReg rOld rFree dst) + sextInt64 off.toInt) (sext32To64 imm) =
              st2.vm.mem.store w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst + sextInt64 off.toInt) (sext32To64 imm) := by
            rw [hmem_eq, hdst]
          simp only [stepIr, hcu, hcu1, hpc_ge, hpc1, hop1, hop2, ↓reduceIte, renameRegOp,
            stepSbpfIr, hst, Insn.slots]
          cases st2.vm.mem.store w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst + sextInt64 off.toInt) (sext32To64 imm) with
          | none => exact hhalt_obs .accessViolation (by decide)
          | some m' =>
            rw [hpc_eq]
            refine ⟨MaskSub.mono_eqExcept (hsucc.trans ha) (EqExcept.with_mem_pc hweb1 m' (st2.vm.pc + 1)),
                    [st2.vm.pc + 1], rfl, List.mem_singleton.mpr rfl⟩
        | jcc64Imm cond dst off imm =>
          simp only [computeBeforeMask, insnBeforeMask] at hloc
          have huse := hmaskUse _ _ _ hloc
          have ha := hmaskAfter _ _ _ hloc rfl
          simp only [insnUseMask] at huse
          have hdst := webEq_getReg_rename hwf1' hrOld hweb1 dst huse
          simp only [stepIr, hcu, hcu1, hpc_ge, hpc1, hop1, hop2, ↓reduceIte, renameRegOp,
            stepSbpfIr, hdst, IrState.clearWins, Insn.slots]
          rw [hpc_eq]
          by_cases htk : evalJcc64 cond ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) = true
          · simp only [htk, ↓reduceIte]
            have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
              (.sbpf (.jcc64Imm cond dst off imm)) [jumpTargetPc st2.vm.pc off, st2.vm.pc + 1] rfl
              (s := jumpTargetPc st2.vm.pc off) (by simp)
            exact ⟨MaskSub.mono_eqExcept (hsucc.trans ha) (EqExcept.with_pc hweb1 _),
                   [jumpTargetPc st2.vm.pc off, st2.vm.pc + 1], rfl, by simp⟩
          · simp only [htk, Bool.false_eq_true, ↓reduceIte]
            have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
              (.sbpf (.jcc64Imm cond dst off imm)) [jumpTargetPc st2.vm.pc off, st2.vm.pc + 1] rfl
              (s := st2.vm.pc + 1) (by simp)
            exact ⟨MaskSub.mono_eqExcept (hsucc.trans ha) (EqExcept.with_pc hweb1 _),
                   [jumpTargetPc st2.vm.pc off, st2.vm.pc + 1], rfl, by simp⟩
        | jcc64Reg cond dst src off =>
          simp only [computeBeforeMask, insnBeforeMask] at hloc
          have huse := hmaskUse _ _ _ hloc
          have ha := hmaskAfter _ _ _ hloc rfl
          simp only [insnUseMask] at huse
          have hdst := webEq_getReg_rename hwf1' hrOld hweb1 dst ((MaskSub.or_left _ _).trans huse)
          have hsrc := webEq_getReg_rename hwf1' hrOld hweb1 src ((MaskSub.or_right _ _).trans huse)
          simp only [stepIr, hcu, hcu1, hpc_ge, hpc1, hop1, hop2, ↓reduceIte, renameRegOp,
            stepSbpfIr, hdst, hsrc, IrState.clearWins, Insn.slots]
          rw [hpc_eq]
          by_cases htk : evalJcc64 cond ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) = true
          · simp only [htk, ↓reduceIte]
            have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
              (.sbpf (.jcc64Reg cond dst src off)) [jumpTargetPc st2.vm.pc off, st2.vm.pc + 1] rfl
              (s := jumpTargetPc st2.vm.pc off) (by simp)
            exact ⟨MaskSub.mono_eqExcept (hsucc.trans ha) (EqExcept.with_pc hweb1 _),
                   [jumpTargetPc st2.vm.pc off, st2.vm.pc + 1], rfl, by simp⟩
          · simp only [htk, Bool.false_eq_true, ↓reduceIte]
            have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
              (.sbpf (.jcc64Reg cond dst src off)) [jumpTargetPc st2.vm.pc off, st2.vm.pc + 1] rfl
              (s := st2.vm.pc + 1) (by simp)
            exact ⟨MaskSub.mono_eqExcept (hsucc.trans ha) (EqExcept.with_pc hweb1 _),
                   [jumpTargetPc st2.vm.pc off, st2.vm.pc + 1], rfl, by simp⟩
        | jcc32Imm cond dst off imm =>
          simp only [computeBeforeMask, insnBeforeMask] at hloc
          have huse := hmaskUse _ _ _ hloc
          have ha := hmaskAfter _ _ _ hloc rfl
          simp only [insnUseMask] at huse
          have hdst := webEq_getReg_rename hwf1' hrOld hweb1 dst huse
          simp only [stepIr, hcu, hcu1, hpc_ge, hpc1, hop1, hop2, ↓reduceIte, renameRegOp,
            stepSbpfIr, hdst, IrState.clearWins, Insn.slots]
          rw [hpc_eq]
          by_cases htk : evalJcc32 cond ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) = true
          · simp only [htk, ↓reduceIte]
            have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
              (.sbpf (.jcc32Imm cond dst off imm)) [jumpTargetPc st2.vm.pc off, st2.vm.pc + 1] rfl
              (s := jumpTargetPc st2.vm.pc off) (by simp)
            exact ⟨MaskSub.mono_eqExcept (hsucc.trans ha) (EqExcept.with_pc hweb1 _),
                   [jumpTargetPc st2.vm.pc off, st2.vm.pc + 1], rfl, by simp⟩
          · simp only [htk, Bool.false_eq_true, ↓reduceIte]
            have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
              (.sbpf (.jcc32Imm cond dst off imm)) [jumpTargetPc st2.vm.pc off, st2.vm.pc + 1] rfl
              (s := st2.vm.pc + 1) (by simp)
            exact ⟨MaskSub.mono_eqExcept (hsucc.trans ha) (EqExcept.with_pc hweb1 _),
                   [jumpTargetPc st2.vm.pc off, st2.vm.pc + 1], rfl, by simp⟩
        | jcc32Reg cond dst src off =>
          simp only [computeBeforeMask, insnBeforeMask] at hloc
          have huse := hmaskUse _ _ _ hloc
          have ha := hmaskAfter _ _ _ hloc rfl
          simp only [insnUseMask] at huse
          have hdst := webEq_getReg_rename hwf1' hrOld hweb1 dst ((MaskSub.or_left _ _).trans huse)
          have hsrc := webEq_getReg_rename hwf1' hrOld hweb1 src ((MaskSub.or_right _ _).trans huse)
          simp only [stepIr, hcu, hcu1, hpc_ge, hpc1, hop1, hop2, ↓reduceIte, renameRegOp,
            stepSbpfIr, hdst, hsrc, IrState.clearWins, Insn.slots]
          rw [hpc_eq]
          by_cases htk : evalJcc32 cond ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) = true
          · simp only [htk, ↓reduceIte]
            have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
              (.sbpf (.jcc32Reg cond dst src off)) [jumpTargetPc st2.vm.pc off, st2.vm.pc + 1] rfl
              (s := jumpTargetPc st2.vm.pc off) (by simp)
            exact ⟨MaskSub.mono_eqExcept (hsucc.trans ha) (EqExcept.with_pc hweb1 _),
                   [jumpTargetPc st2.vm.pc off, st2.vm.pc + 1], rfl, by simp⟩
          · simp only [htk, Bool.false_eq_true, ↓reduceIte]
            have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
              (.sbpf (.jcc32Reg cond dst src off)) [jumpTargetPc st2.vm.pc off, st2.vm.pc + 1] rfl
              (s := st2.vm.pc + 1) (by simp)
            exact ⟨MaskSub.mono_eqExcept (hsucc.trans ha) (EqExcept.with_pc hweb1 _),
                   [jumpTargetPc st2.vm.pc off, st2.vm.pc + 1], rfl, by simp⟩
        | lddw _ _ | ja _ | callImm _ | callSyscall _ | callReg _ | exit =>
          simp [opWebEndOk, opWebInteriorOk] at hok
      | nop cost =>
        simp only [computeBeforeMask] at hloc
        have ha := hmaskAfter _ _ _ hloc rfl
        have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
          (.nop cost) [st2.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
        simp only [stepIr, hcu, hcu1, hpc_ge, hpc1, hop1, hop2, ↓reduceIte, renameRegOp]
        rw [hpc_eq, hcu_eq]
        exact ⟨MaskSub.mono_eqExcept (hsucc.trans ha)
                (eqExcept_with_cu_pc hweb (st2.vm.cu - Int64.ofInt cost) (st2.vm.pc + 1)),
               [st2.vm.pc + 1], rfl, List.mem_singleton.mpr rfl⟩
      | checkedWindow base minOff span wr body =>
        simp only [computeBeforeMask] at hloc
        have huse := hmaskUse _ _ _ hloc
        have hkeep := hmaskKeep _ _ _ hloc
        simp only [opUseMask] at huse
        have hbodyUse := (MaskSub.or_right _ _).trans huse
        have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
          (.checkedWindow base minOff span wr body) [st2.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
        have hdFreeNext := maskDead_of_maskSub hsucc hdeadFreeAfter
        have hvw1 : ∀ lw, checkWindow st1.vm.mem (renameReg rOld rFree base)
            (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg (renameReg rOld rFree base)) minOff span wr = some lw →
            WinValid { st1.vm with cu := st1.vm.cu - 1 } lw :=
          fun lw hlw => checkWindow_valid { st1.vm with cu := st1.vm.cu - 1 } (renameReg rOld rFree base) minOff span wr hlw
        have hvw2 : ∀ lw, checkWindow st2.vm.mem base (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base) minOff span wr = some lw →
            WinValid { st2.vm with cu := st2.vm.cu - 1 } lw :=
          fun lw hlw => checkWindow_valid { st2.vm with cu := st2.vm.cu - 1 } base minOff span wr hlw
        cases body with
        | load w dst b off =>
          simp only [opMentionsReg, fastMemMentionsReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnoFree
          obtain ⟨_, hdne, _⟩ := hnoFree
          simp only [fastMemUseMask] at hbodyUse
          simp only [opDefMask, fastMemDefMask] at hkeep
          have hb := webEq_getReg_rename hwf1' hrOld hweb1 b hbodyUse
          simp only [stepIr, hcu, hcu1, hpc_ge, hpc1, hop1, hop2, ↓reduceIte, renameRegOp,
            renameFastMemOp, stepFastMemOp]
          rw [fastMemLoad_eq_slow _ _ hvw1, fastMemLoad_eq_slow _ _ hvw2]
          have hld : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.load w
              (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg (renameReg rOld rFree b) + sextInt64 off.toInt) =
              ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
              (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt) := by
            rw [hb]; dsimp only; rw [hmem_eq]
          simp only [hld, IrState.setReg]
          cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
              (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt) with
          | none => exact hhalt_obs .accessViolation (by decide)
          | some v =>
            rw [hpc_eq]
            refine ⟨?_, [st2.vm.pc + 1], rfl, List.mem_singleton.mpr rfl⟩
            exact EqExcept.with_pc
              (webEq_setReg_rename hwf1' hrOld hrFree hneOF hdne hdFreeNext hweb1
                (maskSub_keep_succ dst hsucc hkeep) v)
              (st2.vm.pc + 1)
        | storeReg w b src off =>
          simp only [fastMemUseMask] at hbodyUse
          have ha := hmaskAfter _ _ _ hloc rfl
          have hb := webEq_getReg_rename hwf1' hrOld hweb1 b ((MaskSub.or_left _ _).trans hbodyUse)
          have hs := webEq_getReg_rename hwf1' hrOld hweb1 src ((MaskSub.or_right _ _).trans hbodyUse)
          simp only [stepIr, hcu, hcu1, hpc_ge, hpc1, hop1, hop2, ↓reduceIte, renameRegOp,
            renameFastMemOp, stepFastMemOp]
          rw [fastMemStore_eq_slow _ _ hvw1, fastMemStore_eq_slow _ _ hvw2]
          have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
              (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg (renameReg rOld rFree b) + sextInt64 off.toInt)
              (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg (renameReg rOld rFree src)) =
              ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
              (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt)
              (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) := by
            rw [hb, hs]; dsimp only; rw [hmem_eq]
          simp only [hst]
          cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
              (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt)
              (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) with
          | none => exact hhalt_obs .accessViolation (by decide)
          | some m' =>
            rw [hpc_eq]
            exact ⟨MaskSub.mono_eqExcept (hsucc.trans ha) (EqExcept.with_mem_pc hweb1 m' (st2.vm.pc + 1)),
                   [st2.vm.pc + 1], rfl, List.mem_singleton.mpr rfl⟩
        | storeImm w b off imm =>
          simp only [fastMemUseMask] at hbodyUse
          have ha := hmaskAfter _ _ _ hloc rfl
          have hb := webEq_getReg_rename hwf1' hrOld hweb1 b hbodyUse
          simp only [stepIr, hcu, hcu1, hpc_ge, hpc1, hop1, hop2, ↓reduceIte, renameRegOp,
            renameFastMemOp, stepFastMemOp]
          rw [fastMemStore_eq_slow _ _ hvw1, fastMemStore_eq_slow _ _ hvw2]
          have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
              (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg (renameReg rOld rFree b) + sextInt64 off.toInt) (sext32To64 imm) =
              ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
              (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt) (sext32To64 imm) := by
            rw [hb]; dsimp only; rw [hmem_eq]
          simp only [hst]
          cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
              (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt) (sext32To64 imm) with
          | none => exact hhalt_obs .accessViolation (by decide)
          | some m' =>
            rw [hpc_eq]
            exact ⟨MaskSub.mono_eqExcept (hsucc.trans ha) (EqExcept.with_mem_pc hweb1 m' (st2.vm.pc + 1)),
                   [st2.vm.pc + 1], rfl, List.mem_singleton.mpr rfl⟩
      | fastMemLoad w dst base off =>
        simp only [opMentionsReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnoFree
        obtain ⟨hdne, _⟩ := hnoFree
        simp only [computeBeforeMask] at hloc
        have huse := hmaskUse _ _ _ hloc
        have hkeep := hmaskKeep _ _ _ hloc
        simp only [opUseMask] at huse; simp only [opDefMask] at hkeep
        have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
          (.fastMemLoad w dst base off) [st2.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
        have hdFreeNext := maskDead_of_maskSub hsucc hdeadFreeAfter
        have hb := webEq_getReg_rename hwf1' hrOld hweb1 base huse
        simp only [stepIr, hcu, hcu1, hpc_ge, hpc1, hop1, hop2, ↓reduceIte, renameRegOp, stepFastMemOp]
        rw [fastMemLoad_eq_slow _ st1.win hv1'.1, fastMemLoad_eq_slow _ st2.win hv2'.1]
        have hld : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.load w
            (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg (renameReg rOld rFree base) + sextInt64 off.toInt) =
            ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) := by
          rw [hb]; dsimp only; rw [hmem_eq]
        simp only [hld, IrState.setReg]
        cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) with
        | none => exact hhalt_obs .accessViolation (by decide)
        | some v =>
          rw [hpc_eq]
          refine ⟨?_, [st2.vm.pc + 1], rfl, List.mem_singleton.mpr rfl⟩
          exact EqExcept.with_pc
            (webEq_setReg_rename hwf1' hrOld hrFree hneOF hdne hdFreeNext hweb1
              (maskSub_keep_succ dst hsucc hkeep) v)
            (st2.vm.pc + 1)
      | fastMemStoreReg w base src off =>
        simp only [computeBeforeMask] at hloc
        have huse := hmaskUse _ _ _ hloc
        have ha := hmaskAfter _ _ _ hloc rfl
        simp only [opUseMask] at huse
        have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
          (.fastMemStoreReg w base src off) [st2.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
        have hb := webEq_getReg_rename hwf1' hrOld hweb1 base ((MaskSub.or_left _ _).trans huse)
        have hs := webEq_getReg_rename hwf1' hrOld hweb1 src ((MaskSub.or_right _ _).trans huse)
        simp only [stepIr, hcu, hcu1, hpc_ge, hpc1, hop1, hop2, ↓reduceIte, renameRegOp, stepFastMemOp]
        rw [fastMemStore_eq_slow _ st1.win hv1'.1, fastMemStore_eq_slow _ st2.win hv2'.1]
        have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
            (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg (renameReg rOld rFree base) + sextInt64 off.toInt)
            (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg (renameReg rOld rFree src)) =
            ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt)
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) := by
          rw [hb, hs]; dsimp only; rw [hmem_eq]
        simp only [hst]
        cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt)
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) with
        | none => exact hhalt_obs .accessViolation (by decide)
        | some m' =>
          rw [hpc_eq]
          exact ⟨MaskSub.mono_eqExcept (hsucc.trans ha) (EqExcept.with_mem_pc hweb1 m' (st2.vm.pc + 1)),
                 [st2.vm.pc + 1], rfl, List.mem_singleton.mpr rfl⟩
      | fastMemStoreImm w base off imm =>
        simp only [computeBeforeMask] at hloc
        have huse := hmaskUse _ _ _ hloc
        have ha := hmaskAfter _ _ _ hloc rfl
        simp only [opUseMask] at huse
        have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
          (.fastMemStoreImm w base off imm) [st2.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
        have hb := webEq_getReg_rename hwf1' hrOld hweb1 base huse
        simp only [stepIr, hcu, hcu1, hpc_ge, hpc1, hop1, hop2, ↓reduceIte, renameRegOp, stepFastMemOp]
        rw [fastMemStore_eq_slow _ st1.win hv1'.1, fastMemStore_eq_slow _ st2.win hv2'.1]
        have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
            (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg (renameReg rOld rFree base) + sextInt64 off.toInt) (sext32To64 imm) =
            ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) (sext32To64 imm) := by
          rw [hb]; dsimp only; rw [hmem_eq]
        simp only [hst]
        cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) (sext32To64 imm) with
        | none => exact hhalt_obs .accessViolation (by decide)
        | some m' =>
          rw [hpc_eq]
          exact ⟨MaskSub.mono_eqExcept (hsucc.trans ha) (EqExcept.with_mem_pc hweb1 m' (st2.vm.pc + 1)),
                 [st2.vm.pc + 1], rfl, List.mem_singleton.mpr rfl⟩
      | fastStackLoad w dst off =>
        simp only [opMentionsReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnoFree
        obtain ⟨hdne, _⟩ := hnoFree
        simp only [computeBeforeMask] at hloc
        have huse := hmaskUse _ _ _ hloc
        have hkeep := hmaskKeep _ _ _ hloc
        simp only [opUseMask] at huse; simp only [opDefMask] at hkeep
        have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
          (.fastStackLoad w dst off) [st2.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
        have hdFreeNext := maskDead_of_maskSub hsucc hdeadFreeAfter
        have hr10 := webEq_getReg_rename hwf1' hrOld hweb1 10 huse
        rw [renameReg_ne_ten hrOld hrFree] at hr10
        simp only [stepIr, hcu, hcu1, hpc_ge, hpc1, hop1, hop2, ↓reduceIte, renameRegOp]
        rw [fastStackLoad_eq_slow _ st1.stackWin hv1'.2, fastStackLoad_eq_slow _ st2.stackWin hv2'.2]
        have hld : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.load w
            (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) =
            ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) := by
          rw [hr10]; dsimp only; rw [hmem_eq]
        simp only [hld, IrState.setReg]
        cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) with
        | none => exact hhalt_obs .accessViolation (by decide)
        | some v =>
          rw [hpc_eq]
          refine ⟨?_, [st2.vm.pc + 1], rfl, List.mem_singleton.mpr rfl⟩
          exact EqExcept.with_pc
            (webEq_setReg_rename hwf1' hrOld hrFree hneOF hdne hdFreeNext hweb1
              (maskSub_keep_succ dst hsucc hkeep) v)
            (st2.vm.pc + 1)
      | fastStackStoreReg w src off =>
        simp only [computeBeforeMask] at hloc
        have huse := hmaskUse _ _ _ hloc
        have ha := hmaskAfter _ _ _ hloc rfl
        simp only [opUseMask] at huse
        have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
          (.fastStackStoreReg w src off) [st2.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
        have hr10 := webEq_getReg_rename hwf1' hrOld hweb1 10 ((MaskSub.or_left _ _).trans huse)
        rw [renameReg_ne_ten hrOld hrFree] at hr10
        have hs := webEq_getReg_rename hwf1' hrOld hweb1 src ((MaskSub.or_right _ _).trans huse)
        simp only [stepIr, hcu, hcu1, hpc_ge, hpc1, hop1, hop2, ↓reduceIte, renameRegOp]
        rw [fastStackStore_eq_slow _ st1.stackWin hv1'.2, fastStackStore_eq_slow _ st2.stackWin hv2'.2]
        have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
            (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt)
            (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg (renameReg rOld rFree src)) =
            ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt)
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) := by
          rw [hr10, hs]; dsimp only; rw [hmem_eq]
        simp only [hst]
        cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt)
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) with
        | none => exact hhalt_obs .accessViolation (by decide)
        | some m' =>
          rw [hpc_eq]
          exact ⟨MaskSub.mono_eqExcept (hsucc.trans ha) (EqExcept.with_mem_pc hweb1 m' (st2.vm.pc + 1)),
                 [st2.vm.pc + 1], rfl, List.mem_singleton.mpr rfl⟩
      | fastStackStoreImm w off imm =>
        simp only [computeBeforeMask] at hloc
        have huse := hmaskUse _ _ _ hloc
        have ha := hmaskAfter _ _ _ hloc rfl
        simp only [opUseMask] at huse
        have hsucc := liveBeforeAt_sub_afterMask prog2.ops lb hsz_lb st2.vm.pc
          (.fastStackStoreImm w off imm) [st2.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
        have hr10 := webEq_getReg_rename hwf1' hrOld hweb1 10 huse
        rw [renameReg_ne_ten hrOld hrFree] at hr10
        simp only [stepIr, hcu, hcu1, hpc_ge, hpc1, hop1, hop2, ↓reduceIte, renameRegOp]
        rw [fastStackStore_eq_slow _ st1.stackWin hv1'.2, fastStackStore_eq_slow _ st2.stackWin hv2'.2]
        have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
            (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) (sext32To64 imm) =
            ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) (sext32To64 imm) := by
          rw [hr10]; dsimp only; rw [hmem_eq]
        simp only [hst]
        cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) (sext32To64 imm) with
        | none => exact hhalt_obs .accessViolation (by decide)
        | some m' =>
          rw [hpc_eq]
          exact ⟨MaskSub.mono_eqExcept (hsucc.trans ha) (EqExcept.with_mem_pc hweb1 m' (st2.vm.pc + 1)),
                 [st2.vm.pc + 1], rfl, List.mem_singleton.mpr rfl⟩
      | fusedCmpBranch _ _ | frameBump _ _ _ _ =>
        simp [opWebEndOk, opWebInteriorOk] at hok

/-- Helper: stepping any `prog` from a state whose call frames all return to `computeSafeLeaders prog`
    preserves frame-leader well-formedness AND only transitions to either `pc + 1` (for non-branching 1-slot ops)
    or a safe leader! -/
private theorem stepIr_safeLeader_next (prog : IrProg) {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    (hno : progHasCallReg prog = false)
    {st st' : IrState} (hwf : RegsWf st.vm)
    (hfr : ∀ f ∈ st.vm.frames, f.returnPc < prog.ops.size → (computeSafeLeaders prog)[f.returnPc]! = true)
    (hstep : stepIr prog sys st = .cont st' ∨ stepIr prog sys st = .contFused2 st') :
    (∀ f ∈ st'.vm.frames, f.returnPc < prog.ops.size → (computeSafeLeaders prog)[f.returnPc]! = true) ∧
    (st'.vm.pc < prog.ops.size →
      (computeSafeLeaders prog)[st'.vm.pc]! = true ∨ (st.vm.pc < prog.ops.size ∧ st'.vm.pc = st.vm.pc + 1)) := by
  have hL := computeSafeLeaders_spec prog
  have hpc_lt : st.vm.pc < prog.ops.size := by
    by_cases hlt : st.vm.pc < prog.ops.size
    · exact hlt
    · exfalso
      have hnone : prog.ops[st.vm.pc]! = none := getElem!_neg prog.ops st.vm.pc hlt
      rcases hstep with hs | hs
      · unfold stepIr at hs
        split at hs
        · cases hs
        · split at hs
          · cases hs
          · simp [hnone] at hs
      · unfold stepIr at hs
        split at hs
        · cases hs
        · split at hs
          · cases hs
          · simp [hnone] at hs
  rcases hstep with hs | hs
  · unfold stepIr at hs
    split at hs; · cases hs
    split at hs; · cases hs
    cases hop : prog.ops[st.vm.pc]! with
    | none => simp [hop] at hs
    | some op =>
      simp only [hop] at hs
      cases op with
      | sbpf insn =>
        unfold stepSbpfIr at hs
        cases insn with
        | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _ =>
          simp only [Insn.slots] at hs; split at hs; · cases hs
          simp only [IrStepOutcome.cont.injEq] at hs; subst hs
          exact ⟨hfr, fun _ => Or.inr ⟨hpc_lt, rfl⟩⟩
        | endian _ _ =>
          simp only [Insn.slots, IrStepOutcome.cont.injEq] at hs; subst hs
          exact ⟨hfr, fun _ => Or.inr ⟨hpc_lt, rfl⟩⟩
        | lddw _ _ =>
          simp only [Insn.slots, IrStepOutcome.cont.injEq] at hs; subst hs
          have hmem : st.vm.pc + 2 ∈ opSafeLeaderTargets st.vm.pc prog.ops[st.vm.pc]! := by
            rw [hop]; exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
          exact ⟨hfr, fun hlt => Or.inl (hL.2.2 st.vm.pc hpc_lt _ hmem hlt)⟩
        | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _ =>
          simp only [Insn.slots] at hs; split at hs; · cases hs
          simp only [IrStepOutcome.cont.injEq] at hs; subst hs
          exact ⟨hfr, fun _ => Or.inr ⟨hpc_lt, rfl⟩⟩
        | ja off =>
          simp only [IrStepOutcome.cont.injEq] at hs; subst hs
          have hmem : jumpTargetPc st.vm.pc off ∈ opSafeLeaderTargets st.vm.pc prog.ops[st.vm.pc]! := by
            rw [hop]; exact List.mem_cons_self ..
          exact ⟨hfr, fun hlt => Or.inl (hL.2.2 st.vm.pc hpc_lt _ hmem hlt)⟩
        | jcc64Imm _ _ off _ | jcc64Reg _ _ _ off | jcc32Imm _ _ off _ | jcc32Reg _ _ _ off =>
          simp only [Insn.slots, IrStepOutcome.cont.injEq] at hs; subst hs
          refine ⟨hfr, fun hlt => Or.inl ?_⟩
          revert hlt
          split <;> intro hlt
          · have hmem : jumpTargetPc st.vm.pc off ∈ opSafeLeaderTargets st.vm.pc prog.ops[st.vm.pc]! := by
              rw [hop]; exact List.mem_cons_self ..
            exact hL.2.2 st.vm.pc hpc_lt _ hmem hlt
          · have hmem : st.vm.pc + 1 ∈ opSafeLeaderTargets st.vm.pc prog.ops[st.vm.pc]! := by
              rw [hop]; exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
            exact hL.2.2 st.vm.pc hpc_lt _ hmem hlt
        | callImm tgt =>
          simp only [Insn.slots] at hs; split at hs; · cases hs
          simp only [IrStepOutcome.cont.injEq] at hs; subst hs
          have hmemT : tgt ∈ opSafeLeaderTargets st.vm.pc prog.ops[st.vm.pc]! := by
            rw [hop]; exact List.mem_cons_self ..
          have hmemR : st.vm.pc + 1 ∈ opSafeLeaderTargets st.vm.pc prog.ops[st.vm.pc]! := by
            rw [hop]; exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
          refine ⟨fun f hf hflt => ?_, fun hlt => Or.inl (hL.2.2 st.vm.pc hpc_lt _ hmemT hlt)⟩
          rcases array_push_mem_frames _ _ f hf with hold | rfl
          · exact hfr f hold hflt
          · exact hL.2.2 st.vm.pc hpc_lt _ hmemR hflt
        | callSyscall hash =>
          simp only [Insn.slots] at hs
          cases hsc : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
          | halt _ _ => simp [hsc] at hs
          | cont vm' =>
            simp only [hsc, IrStepOutcome.cont.injEq] at hs; subst hs
            have hwf1 : RegsWf { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } := hwf
            obtain ⟨_, hpc_sc, hfr_sc⟩ := hsys hash _ vm' hwf1 hsc
            have hmemR : st.vm.pc + 1 ∈ opSafeLeaderTargets st.vm.pc prog.ops[st.vm.pc]! := by
              rw [hop]; exact List.mem_singleton.mpr rfl
            refine ⟨fun f hf hflt => hfr f (hfr_sc ▸ hf) hflt, fun hlt => Or.inl ?_⟩
            dsimp only [IrState.clearWins] at hlt ⊢
            rw [hpc_sc] at hlt ⊢
            exact hL.2.2 st.vm.pc hpc_lt _ hmemR hlt
        | callReg r => exact absurd hop (progHasCallReg_false_slot hno st.vm.pc r)
        | exit =>
          simp only at hs; split at hs
          · rename_i hpos
            simp only [IrStepOutcome.cont.injEq] at hs; subst hs
            exact ⟨fun f hf hflt => hfr f (array_pop_mem_frames _ f hf) hflt,
                   fun hlt => Or.inl (hfr _ (array_back_bang_mem_frames _ hpos) hlt)⟩
          · cases hs
      | nop _ | frameBump _ _ _ _ =>
        simp only [IrStepOutcome.cont.injEq] at hs; subst hs
        exact ⟨hfr, fun _ => Or.inr ⟨hpc_lt, rfl⟩⟩
      | fusedCmpBranch _ _ =>
        simp only at hs; split at hs; · cases hs
        split at hs <;> cases hs
      | checkedWindow _ _ _ _ body =>
        cases body with
        | load _ _ _ _ | storeReg _ _ _ _ | storeImm _ _ _ _ =>
          simp only [stepFastMemOp] at hs
          split at hs
          · cases hs
          · simp only [IrStepOutcome.cont.injEq] at hs; subst hs
            exact ⟨hfr, fun _ => Or.inr ⟨hpc_lt, rfl⟩⟩
      | fastMemLoad _ _ _ _ | fastMemStoreReg _ _ _ _ | fastMemStoreImm _ _ _ _ =>
        simp only [stepFastMemOp] at hs; split at hs; · cases hs
        simp only [IrStepOutcome.cont.injEq] at hs; subst hs
        exact ⟨hfr, fun _ => Or.inr ⟨hpc_lt, rfl⟩⟩
      | fastStackLoad _ _ _ | fastStackStoreReg _ _ _ | fastStackStoreImm _ _ _ =>
        simp only at hs; split at hs; · cases hs
        simp only [IrStepOutcome.cont.injEq] at hs; subst hs
        exact ⟨hfr, fun _ => Or.inr ⟨hpc_lt, rfl⟩⟩
  · unfold stepIr at hs
    split at hs; · cases hs
    split at hs; · cases hs
    cases hop : prog.ops[st.vm.pc]! with
    | none => simp [hop] at hs
    | some op =>
      simp only [hop] at hs
      cases op with
      | fusedCmpBranch fb _ =>
        simp only at hs
        cases hfb : evalFusedBranch prog.version fb { st.vm with cu := st.vm.cu - 1 } with
        | none => simp [hfb] at hs
        | some tgtPc =>
          simp only [hfb] at hs
          split at hs; · cases hs
          simp only [IrStepOutcome.contFused2.injEq] at hs; subst hs
          have hmem : tgtPc ∈ fusedBranchSuccs fb := by
            cases fb with
            | movJcc64Imm _ _ _ _ _ | movJcc64Reg _ _ _ _ _ | movJcc32Imm _ _ _ _ _ | movJcc32Reg _ _ _ _ _ =>
              simp only [evalFusedBranch, Option.some.injEq] at hfb; subst hfb
              simp only [fusedBranchSuccs]; split <;> simp
            | aluImmJcc64Imm _ _ _ _ _ _ _ | aluRegJcc64Imm _ _ _ _ _ _ _
            | aluImmJcc64Reg _ _ _ _ _ _ _ | aluRegJcc64Reg _ _ _ _ _ _ _ =>
              simp only [evalFusedBranch] at hfb
              split at hfb
              · cases hfb
              · simp only [Option.some.injEq] at hfb; subst hfb
                simp only [fusedBranchSuccs]; split <;> simp
          have hmemL : tgtPc ∈ opSafeLeaderTargets st.vm.pc prog.ops[st.vm.pc]! := by
            rw [hop]; exact List.mem_cons_of_mem _ hmem
          exact ⟨hfr, fun hlt => Or.inl (hL.2.2 st.vm.pc hpc_lt _ hmemL hlt)⟩
      | sbpf insn =>
        unfold stepSbpfIr at hs
        cases insn <;> simp only at hs
        all_goals try cases hs
        all_goals try (split at hs <;> cases hs)
        · exact absurd hop (progHasCallReg_false_slot hno st.vm.pc _)
      | checkedWindow _ _ _ _ body =>
        cases body <;> simp only [stepFastMemOp] at hs <;> (split at hs <;> cases hs)
      | fastMemLoad _ _ _ _ | fastMemStoreReg _ _ _ _ | fastMemStoreImm _ _ _ _ =>
        simp only [stepFastMemOp] at hs; split at hs <;> cases hs
      | fastStackLoad _ _ _ | fastStackStoreReg _ _ _ | fastStackStoreImm _ _ _ =>
        simp only at hs; split at hs <;> cases hs
      | nop _ | frameBump _ _ _ _ => cases hs

private theorem computeAfterMask_congr_gt (ops : Array (Option IrOp)) (lb1 lb2 : Array RegMask)
    (pc : Nat) (op : IrOp) (hag : ∀ s, pc < s → s < ops.size → lb1[s]! = lb2[s]!) :
    computeAfterMask ops lb1 pc op = computeAfterMask ops lb2 pc op := by
  unfold computeAfterMask
  cases opSuccPcs op pc with
  | none => rfl
  | some succs =>
    dsimp only
    split
    · rename_i hall
      have hfold : ∀ (l : List Nat) (acc : RegMask),
          (∀ s ∈ l, pc < s ∧ s < ops.size) →
          l.foldl (fun a s => a ||| lb1[s]!) acc = l.foldl (fun a s => a ||| lb2[s]!) acc := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons x xs ih =>
          intro acc hx
          simp only [List.foldl_cons]
          have h1 := hx x (List.mem_cons_self ..)
          rw [hag x h1.1 h1.2]
          exact ih _ (fun s hs => hx s (List.mem_cons_of_mem _ hs))
      apply hfold succs 0#16
      intro s hs
      have h := List.all_eq_true.mp hall s hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h
    · rfl

private theorem computeLivenessAuxWithExit_spec (exitM : RegMask) (ops : Array (Option IrOp)) :
    ∀ (k : Nat) (lb la : Array RegMask),
      k ≤ ops.size → lb.size = ops.size → la.size = ops.size →
      (∀ pc, k ≤ pc → pc < ops.size →
        match ops[pc]! with
        | none => lb[pc]! = allSbpfRegsMask ∧ la[pc]! = allSbpfRegsMask
        | some op =>
          la[pc]! = computeAfterMask ops lb pc op ∧
          lb[pc]! = computeBeforeMaskWithExit exitM op la[pc]!) →
      let res := computeLivenessAuxWithExit exitM ops k lb la
      res.1.size = ops.size ∧ res.2.size = ops.size ∧
      (∀ pc, pc < ops.size →
        match ops[pc]! with
        | none => res.1[pc]! = allSbpfRegsMask ∧ res.2[pc]! = allSbpfRegsMask
        | some op =>
          res.2[pc]! = computeAfterMask ops res.1 pc op ∧
          res.1[pc]! = computeBeforeMaskWithExit exitM op res.2[pc]!)
  | 0, lb, la, _, hlbSz, hlaSz, hinv => ⟨hlbSz, hlaSz, fun pc hpc => hinv pc (Nat.zero_le _) hpc⟩
  | k + 1, lb, la, hk, hlbSz, hlaSz, hinv => by
    unfold computeLivenessAuxWithExit
    have hkl : k < ops.size := by omega
    have hklb : k < lb.size := by omega
    have hkla : k < la.size := by omega
    cases hop : ops[k]! with
    | none =>
      let lb1 := lb.set! k allSbpfRegsMask
      let la1 := la.set! k allSbpfRegsMask
      apply computeLivenessAuxWithExit_spec exitM ops k lb1 la1 (by omega)
        (by simp [lb1, hlbSz]) (by simp [la1, hlaSz])
      intro pc hge hlt
      by_cases heq : pc = k
      · subst heq
        simp only [hop, lb1, la1, getElem_bang_set_bang_self lb pc _ hklb,
          getElem_bang_set_bang_self la pc _ hkla, and_self]
      · have hgt : k + 1 ≤ pc := by omega
        have hne : pc ≠ k := heq
        have hp := hinv pc hgt hlt
        simp only [lb1, la1, getElem_bang_set_bang_ne lb k pc _ hne,
          getElem_bang_set_bang_ne la k pc _ hne]
        cases hopP : ops[pc]! with
        | none => simpa [hopP] using hp
        | some opP =>
          simp only [hopP] at hp ⊢
          have hc : computeAfterMask ops lb1 pc opP = computeAfterMask ops lb pc opP :=
            computeAfterMask_congr_gt ops lb1 lb pc opP
              (fun s hs _ => getElem_bang_set_bang_ne lb k s _ (by omega))
          rw [hc]; exact hp
    | some op =>
      let afterM := computeAfterMask ops lb k op
      let beforeM := computeBeforeMaskWithExit exitM op afterM
      let lb1 := lb.set! k beforeM
      let la1 := la.set! k afterM
      apply computeLivenessAuxWithExit_spec exitM ops k lb1 la1 (by omega)
        (by simp [lb1, hlbSz]) (by simp [la1, hlaSz])
      intro pc hge hlt
      by_cases heq : pc = k
      · subst heq
        simp only [hop, lb1, la1, getElem_bang_set_bang_self lb pc _ hklb,
          getElem_bang_set_bang_self la pc _ hkla]
        have hc : computeAfterMask ops lb1 pc op = afterM :=
          computeAfterMask_congr_gt ops lb1 lb pc op
            (fun s hs _ => getElem_bang_set_bang_ne lb pc s _ (by omega))
        exact ⟨hc.symm, rfl⟩
      · have hgt : k + 1 ≤ pc := by omega
        have hne : pc ≠ k := heq
        have hp := hinv pc hgt hlt
        simp only [lb1, la1, getElem_bang_set_bang_ne lb k pc _ hne,
          getElem_bang_set_bang_ne la k pc _ hne]
        cases hopP : ops[pc]! with
        | none => simpa [hopP] using hp
        | some opP =>
          simp only [hopP] at hp ⊢
          have hc : computeAfterMask ops lb1 pc opP = computeAfterMask ops lb pc opP :=
            computeAfterMask_congr_gt ops lb1 lb pc opP
              (fun s hs _ => getElem_bang_set_bang_ne lb k s _ (by omega))
          rw [hc]; exact hp

private theorem computeLivenessWithExit_spec (prog : IrProg) (exitM : RegMask) :
    let res := computeLivenessWithExit prog exitM
    res.1.size = prog.ops.size ∧ res.2.size = prog.ops.size ∧
    ∀ pc, pc < prog.ops.size →
      match prog.ops[pc]! with
      | none => res.1[pc]! = allSbpfRegsMask ∧ res.2[pc]! = allSbpfRegsMask
      | some op =>
        res.2[pc]! = computeAfterMask prog.ops res.1 pc op ∧
        res.1[pc]! = computeBeforeMaskWithExit exitM op res.2[pc]! := by
  unfold computeLivenessWithExit
  exact computeLivenessAuxWithExit_spec exitM prog.ops prog.ops.size
    (Array.replicate prog.ops.size allSbpfRegsMask) (Array.replicate prog.ops.size allSbpfRegsMask)
    (Nat.le_refl _) (Array.size_replicate ..) (Array.size_replicate ..)
    (fun _ h1 h2 => absurd h1 (Nat.not_le_of_gt h2))

private theorem computeBeforeMaskWithExit_eq_of_webEndOk (exitM : RegMask) (op : IrOp)
    (hok : opWebEndOk op = true) (a : RegMask) :
    computeBeforeMaskWithExit exitM op a = computeBeforeMask op a := by
  cases op with
  | sbpf insn => cases insn <;> first | rfl | simp [opWebEndOk, opWebInteriorOk] at hok
  | _ => rfl

private theorem stepIr_frames_empty_preserve (prog : IrProg) {sys : SyscallHandler}
    (hsys : SyscallPcWf sys) (hnoImm : progHasCallImm prog = false) (hnoReg : progHasCallReg prog = false)
    {st st' : IrState} (hwf : RegsWf st.vm) (hfr : st.vm.frames = #[])
    (hstep : stepIr prog sys st = .cont st' ∨ stepIr prog sys st = .contFused2 st') :
    st'.vm.frames = #[] := by
  rcases hstep with hs | hs
  · unfold stepIr at hs
    split at hs; · cases hs
    split at hs; · cases hs
    cases hop : prog.ops[st.vm.pc]! with
    | none => simp [hop] at hs
    | some op =>
      simp only [hop] at hs
      cases op with
      | sbpf insn =>
        unfold stepSbpfIr at hs
        cases insn with
        | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _
        | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _ =>
          simp only at hs; split at hs; · cases hs
          simp only [IrStepOutcome.cont.injEq] at hs; subst hs; exact hfr
        | endian _ _ | lddw _ _ | ja _
        | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
          simp only [IrStepOutcome.cont.injEq] at hs; subst hs; exact hfr
        | callImm tgt => exact absurd hop (progHasCallImm_false_slot hnoImm st.vm.pc tgt)
        | callReg r => exact absurd hop (progHasCallReg_false_slot hnoReg st.vm.pc r)
        | callSyscall hash =>
          simp only [Insn.slots] at hs
          cases hsc : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
          | halt _ _ => simp [hsc] at hs
          | cont vm' =>
            simp only [hsc, IrStepOutcome.cont.injEq] at hs; subst hs
            have ⟨_, _, hfe⟩ := hsys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } vm' hwf hsc
            exact hfe.trans hfr
        | exit =>
          simp only [hfr, Array.size_empty, gt_iff_lt, Nat.not_lt_zero, ↓reduceIte] at hs; cases hs
      | nop _ | frameBump _ _ _ _ =>
        simp only [IrStepOutcome.cont.injEq] at hs; subst hs; exact hfr
      | fusedCmpBranch _ _ =>
        simp only at hs; split at hs; · cases hs
        split at hs <;> cases hs
      | checkedWindow _ _ _ _ body =>
        cases body with
        | load _ _ _ _ | storeReg _ _ _ _ | storeImm _ _ _ _ =>
          simp only [stepFastMemOp] at hs
          split at hs
          · cases hs
          · simp only [IrStepOutcome.cont.injEq] at hs; subst hs; exact hfr
      | fastMemLoad _ _ _ _ | fastMemStoreReg _ _ _ _ | fastMemStoreImm _ _ _ _ =>
        simp only [stepFastMemOp] at hs; split at hs; · cases hs
        simp only [IrStepOutcome.cont.injEq] at hs; subst hs; exact hfr
      | fastStackLoad _ _ _ | fastStackStoreReg _ _ _ | fastStackStoreImm _ _ _ =>
        simp only at hs; split at hs; · cases hs
        simp only [IrStepOutcome.cont.injEq] at hs; subst hs; exact hfr
  · unfold stepIr at hs
    split at hs; · cases hs
    split at hs; · cases hs
    cases hop : prog.ops[st.vm.pc]! with
    | none => simp [hop] at hs
    | some op =>
      simp only [hop] at hs
      cases op with
      | fusedCmpBranch _ _ =>
        simp only at hs; split at hs; · cases hs
        split at hs; · cases hs
        simp only [IrStepOutcome.contFused2.injEq] at hs; subst hs; exact hfr
      | sbpf insn =>
        unfold stepSbpfIr at hs
        cases insn <;> simp only at hs
        all_goals try cases hs
        all_goals try (split at hs <;> cases hs)
        · split at hs
          · cases hs
          · split at hs
            · cases hs
            · split at hs
              · cases hs
              · split at hs <;> cases hs
      | checkedWindow _ _ _ _ body =>
        cases body <;> simp only [stepFastMemOp] at hs <;> (split at hs <;> cases hs)
      | fastMemLoad _ _ _ _ | fastMemStoreReg _ _ _ _ | fastMemStoreImm _ _ _ _ =>
        simp only [stepFastMemOp] at hs; split at hs <;> cases hs
      | fastStackLoad _ _ _ | fastStackStoreReg _ _ _ | fastStackStoreImm _ _ _ =>
        simp only at hs; split at hs <;> cases hs
      | nop _ | frameBump _ _ _ _ => cases hs

/-- Single-step liveness preservation for leaf programs (`exitM = leafExitLiveMask = 0x0001#16`,
    `progHasCallImm = false`, `progHasCallReg = false`, `st2.vm.frames = #[]`). -/
private theorem stepIr_liveEq_preserve_leaf (prog : IrProg) (lb : Array RegMask) (sys : SyscallHandler)
    (hnoImm : progHasCallImm prog = false) (hnoReg : progHasCallReg prog = false)
    (hsz_lb : lb.size = prog.ops.size)
    (hlocAll : ∀ pc, pc < prog.ops.size →
      match prog.ops[pc]! with
      | none => lb[pc]! = allSbpfRegsMask
      | some op => lb[pc]! = computeBeforeMaskWithExit leafExitLiveMask op (computeAfterMask prog.ops lb pc op))
    {st1 st2 : IrState} (hv1 : IrStateValid st1) (hv2 : IrStateValid st2)
    (hfr2 : st2.vm.frames = #[])
    (heq : EqExcept (maskDead (liveBeforeAt lb st1.vm.pc)) st1.vm st2.vm) :
    match stepIr prog sys st1, stepIr prog sys st2 with
    | .halt c1 vm1,     .halt c2 vm2     => OutcomeObsEq (.halt c1 vm1) (.halt c2 vm2)
    | .cont st1',       .cont st2'       =>
        EqExcept (maskDead (liveBeforeAt lb st1'.vm.pc)) st1'.vm st2'.vm
    | .contFused2 st1', .contFused2 st2' =>
        EqExcept (maskDead (liveBeforeAt lb st1'.vm.pc)) st1'.vm st2'.vm
    | _,                _                => False := by
  have hpc_eq : st1.vm.pc = st2.vm.pc := heq.1
  have hcu_eq : st1.vm.cu = st2.vm.cu := heq.2.1
  have hfr_eq : st1.vm.frames = st2.vm.frames := heq.2.2.1
  have hmem_eq : st1.vm.mem = st2.vm.mem := heq.2.2.2.1
  by_cases hcu : st1.vm.cu ≤ 0
  · have hcu2 : st2.vm.cu ≤ 0 := by rw [← hcu_eq]; exact hcu
    simp only [stepIr, hcu, hcu2, ↓reduceIte]
    exact OutcomeObsEq.of_halt_ne_ok (by decide) heq
  · have hcu2 : ¬ (st2.vm.cu ≤ 0) := by rw [← hcu_eq]; exact hcu
    by_cases hpc_ge : st1.vm.pc ≥ prog.numSlots
    · have hpc2 : st2.vm.pc ≥ prog.numSlots := by rw [← hpc_eq]; exact hpc_ge
      simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, ↓reduceIte]
      exact OutcomeObsEq.of_halt_ne_ok (by decide)
        ⟨heq.1, by simp [heq.2.1], heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2.1, heq.2.2.2.2.2⟩
    · have hpc2 : ¬ (st2.vm.pc ≥ prog.numSlots) := by rw [← hpc_eq]; exact hpc_ge
      by_cases hpc_ops : st1.vm.pc < prog.ops.size
      · have hlb_pc : liveBeforeAt lb st1.vm.pc = lb[st1.vm.pc]! := by simp [liveBeforeAt, hsz_lb, hpc_ops]
        rw [hlb_pc] at heq
        have hloc := hlocAll st1.vm.pc hpc_ops
        cases hop : prog.ops[st1.vm.pc]! with
        | none =>
          have hop2 : prog.ops[st2.vm.pc]! = none := by rw [← hpc_eq]; exact hop
          simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte]
          exact OutcomeObsEq.of_halt_ne_ok (by decide) heq
        | some op =>
          simp only [hop] at hloc
          have hop2 : prog.ops[st2.vm.pc]! = some op := by rw [← hpc_eq]; exact hop
          have heq1 : EqExcept (maskDead lb[st1.vm.pc]!)
              { st1.vm with cu := st1.vm.cu - 1 } { st2.vm with cu := st2.vm.cu - 1 } := by
            rw [hcu_eq]; exact EqExcept.with_cu heq (st2.vm.cu - 1)
          have hv1' : IrStateValid { st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } } :=
            irStateValid_with_cu_pc hv1 (st1.vm.cu - 1) st1.vm.pc
          have hv2' : IrStateValid { st2 with vm := { st2.vm with cu := st2.vm.cu - 1 } } :=
            irStateValid_with_cu_pc hv2 (st2.vm.cu - 1) st2.vm.pc
          have hmaskUse : ∀ u d a, lb[st1.vm.pc]! = (u ||| (a &&& ~~~d)) &&& allSbpfRegsMask → MaskSub u lb[st1.vm.pc]! :=
            fun _ _ _ h => by rw [h]; exact (MaskSub.or_left _ _).trans (MaskSub.and_allSbpf _)
          have hmaskKeep : ∀ u d a, lb[st1.vm.pc]! = (u ||| (a &&& ~~~d)) &&& allSbpfRegsMask → MaskSub (a &&& ~~~d) lb[st1.vm.pc]! :=
            fun _ _ _ h => by rw [h]; exact (MaskSub.or_right _ _).trans (MaskSub.and_allSbpf _)
          have hmaskAfter : ∀ u a, lb[st1.vm.pc]! = (u ||| (a &&& ~~~0#16)) &&& allSbpfRegsMask → MaskSub a lb[st1.vm.pc]! := by
            intro u a h
            have hk := hmaskKeep u 0#16 a h
            have hnot0 : ~~~(0#16 : BitVec 16) = BitVec.allOnes 16 := by decide
            rwa [hnot0, BitVec.and_allOnes] at hk
          have hget : ∀ r, MaskSub (regMaskBit r) lb[st1.vm.pc]! →
              ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg r =
              ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg r :=
            fun r hr => eqExcept_getReg_of_regMaskBit heq1 r hr
          cases op with
          | sbpf insn =>
            cases insn with
            | callImm tgt => exact absurd hop (progHasCallImm_false_slot hnoImm st1.vm.pc tgt)
            | callReg r => exact absurd hop (progHasCallReg_false_slot hnoReg st1.vm.pc r)
            | callSyscall hash =>
              simp only [computeBeforeMaskWithExit, insnBeforeMaskWithExit] at hloc
              rw [hloc] at heq
              have hvm : st1.vm = st2.vm := eqExcept_allSbpfRegsMask_eq heq
              simp only [stepIr, hvm, hcu2, hpc2, hop2, ↓reduceIte, stepSbpfIr]
              cases sys hash { st2.vm with cu := st2.vm.cu - 1, pc := st2.vm.pc + (Insn.callSyscall hash).slots } <;>
                simp [IrState.clearWins, EqExcept.refl, OutcomeObsEq.refl]
            | exit =>
              simp only [computeBeforeMaskWithExit, insnBeforeMaskWithExit] at hloc
              rw [hloc] at heq1
              have hfr1 : st1.vm.frames = #[] := hfr_eq.trans hfr2
              have hfs1 : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).frames.size = 0 := by simp [hfr1]
              have hfs2 : ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).frames.size = 0 := by simp [hfr2]
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr,
                hfs1, hfs2, gt_iff_lt, Nat.not_lt_zero]
              have hr0 : maskDead leafExitLiveMask 0 = false := by decide
              exact OutcomeObsEq.of_halt_ok heq1 hr0
            | alu64Imm aop dst imm =>
              simp only [computeBeforeMaskWithExit, insnBeforeMaskWithExit] at hloc
              have huse := hmaskUse _ _ _ hloc
              have hkeep := hmaskKeep _ _ _ hloc
              have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.alu64Imm aop dst imm)) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
              have hval : evalAlu64 prog.version aop true ({ st1.vm with cu := st1.vm.cu - 1 }.getReg dst) (sext32To64 imm) =
                          evalAlu64 prog.version aop true ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) := by
                cases hm : aop == .mov with
                | true =>
                  have : aop = .mov := by cases aop <;> first | rfl | exact absurd hm (by decide)
                  subst this; rfl
                | false =>
                  simp only [insnUseMask, hm, Bool.false_eq_true, ↓reduceIte] at huse
                  rw [hget dst huse]
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, hval, IrState.setReg, Insn.slots]
              cases evalAlu64 prog.version aop true ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) with
              | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
              | some v =>
                cases hm : aop == .mov with
                | true =>
                  simp only [insnDefMask, hm, ↓reduceIte] at hkeep
                  exact EqExcept.with_pc (eqExcept_setReg_of_defMask dst v (maskSub_keep_succ dst hsucc hkeep) heq1) (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
                | false =>
                  simp only [insnDefMask, hm, Bool.false_eq_true, ↓reduceIte] at hloc
                  have ha := hmaskAfter _ _ hloc
                  exact EqExcept.with_pc (EqExcept.setReg_same (MaskSub.mono_eqExcept (hsucc.trans ha) heq1) dst v) (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
            | alu64Reg aop dst src =>
              simp only [computeBeforeMaskWithExit, insnBeforeMaskWithExit] at hloc
              have huse := hmaskUse _ _ _ hloc
              have hkeep := hmaskKeep _ _ _ hloc
              have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.alu64Reg aop dst src)) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
              have hval : evalAlu64 prog.version aop false ({ st1.vm with cu := st1.vm.cu - 1 }.getReg dst) ({ st1.vm with cu := st1.vm.cu - 1 }.getReg src) =
                          evalAlu64 prog.version aop false ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) := by
                cases hm : aop == .mov with
                | true =>
                  have : aop = .mov := by cases aop <;> first | rfl | exact absurd hm (by decide)
                  subst this
                  simp only [insnUseMask, hm, ↓reduceIte] at huse
                  rw [hget src ((MaskSub.or_right _ _).trans huse)]
                  rfl
                | false =>
                  simp only [insnUseMask, hm, Bool.false_eq_true, ↓reduceIte] at huse
                  rw [hget dst ((MaskSub.or_left _ _).trans huse), hget src ((MaskSub.or_right _ _).trans huse)]
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, hval, IrState.setReg, Insn.slots]
              cases evalAlu64 prog.version aop false ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) with
              | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
              | some v =>
                cases hm : aop == .mov with
                | true =>
                  simp only [insnDefMask, hm, ↓reduceIte] at hkeep
                  exact EqExcept.with_pc (eqExcept_setReg_of_defMask dst v (maskSub_keep_succ dst hsucc hkeep) heq1) (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
                | false =>
                  simp only [insnDefMask, hm, Bool.false_eq_true, ↓reduceIte] at hloc
                  have ha := hmaskAfter _ _ hloc
                  exact EqExcept.with_pc (EqExcept.setReg_same (MaskSub.mono_eqExcept (hsucc.trans ha) heq1) dst v) (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
            | alu32Imm aop dst imm =>
              simp only [computeBeforeMaskWithExit, insnBeforeMaskWithExit] at hloc
              have huse := hmaskUse _ _ _ hloc
              have hkeep := hmaskKeep _ _ _ hloc
              have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.alu32Imm aop dst imm)) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
              have hval : evalAlu32 prog.version aop true ({ st1.vm with cu := st1.vm.cu - 1 }.getReg dst) (sext32To64 imm) =
                          evalAlu32 prog.version aop true ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) := by
                cases hm : aop == .mov with
                | true =>
                  have : aop = .mov := by cases aop <;> first | rfl | exact absurd hm (by decide)
                  subst this; rfl
                | false =>
                  simp only [insnUseMask, hm, Bool.false_eq_true, ↓reduceIte] at huse
                  rw [hget dst huse]
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, hval, IrState.setReg, Insn.slots]
              cases evalAlu32 prog.version aop true ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) with
              | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
              | some v =>
                cases hm : aop == .mov with
                | true =>
                  simp only [insnDefMask, hm, ↓reduceIte] at hkeep
                  exact EqExcept.with_pc (eqExcept_setReg_of_defMask dst v (maskSub_keep_succ dst hsucc hkeep) heq1) (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
                | false =>
                  simp only [insnDefMask, hm, Bool.false_eq_true, ↓reduceIte] at hloc
                  have ha := hmaskAfter _ _ hloc
                  exact EqExcept.with_pc (EqExcept.setReg_same (MaskSub.mono_eqExcept (hsucc.trans ha) heq1) dst v) (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
            | alu32Reg aop dst src =>
              simp only [computeBeforeMaskWithExit, insnBeforeMaskWithExit] at hloc
              have huse := hmaskUse _ _ _ hloc
              have hkeep := hmaskKeep _ _ _ hloc
              have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.alu32Reg aop dst src)) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
              have hval : evalAlu32 prog.version aop false ({ st1.vm with cu := st1.vm.cu - 1 }.getReg dst) ({ st1.vm with cu := st1.vm.cu - 1 }.getReg src) =
                          evalAlu32 prog.version aop false ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) := by
                cases hm : aop == .mov with
                | true =>
                  have : aop = .mov := by cases aop <;> first | rfl | exact absurd hm (by decide)
                  subst this
                  simp only [insnUseMask, hm, ↓reduceIte] at huse
                  rw [hget src ((MaskSub.or_right _ _).trans huse)]
                  rfl
                | false =>
                  simp only [insnUseMask, hm, Bool.false_eq_true, ↓reduceIte] at huse
                  rw [hget dst ((MaskSub.or_left _ _).trans huse), hget src ((MaskSub.or_right _ _).trans huse)]
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, hval, IrState.setReg, Insn.slots]
              cases evalAlu32 prog.version aop false ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) with
              | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
              | some v =>
                cases hm : aop == .mov with
                | true =>
                  simp only [insnDefMask, hm, ↓reduceIte] at hkeep
                  exact EqExcept.with_pc (eqExcept_setReg_of_defMask dst v (maskSub_keep_succ dst hsucc hkeep) heq1) (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
                | false =>
                  simp only [insnDefMask, hm, Bool.false_eq_true, ↓reduceIte] at hloc
                  have ha := hmaskAfter _ _ hloc
                  exact EqExcept.with_pc (EqExcept.setReg_same (MaskSub.mono_eqExcept (hsucc.trans ha) heq1) dst v) (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
            | endian k dst =>
              simp only [computeBeforeMaskWithExit, insnBeforeMaskWithExit, insnUseMask, insnDefMask] at hloc
              have huse := hmaskUse _ _ _ hloc
              have ha := hmaskAfter _ _ hloc
              have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.endian k dst)) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, IrState.setReg, Insn.slots, hget dst huse]
              exact EqExcept.with_pc (EqExcept.setReg_same (MaskSub.mono_eqExcept (hsucc.trans ha) heq1) dst _) (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
            | lddw dst imm =>
              simp only [computeBeforeMaskWithExit, insnBeforeMaskWithExit, insnUseMask, insnDefMask] at hloc
              have hkeep := hmaskKeep _ _ _ hloc
              have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.lddw dst imm)) [st1.vm.pc + 2] rfl (List.mem_singleton.mpr rfl)
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, IrState.setReg, Insn.slots]
              exact EqExcept.with_pc (eqExcept_setReg_of_defMask dst imm (maskSub_keep_succ dst hsucc hkeep) heq1) (st1.vm.pc + 2) |> fun h => by rw [hpc_eq] at h ⊢; exact h
            | ldx w dst base off =>
              simp only [computeBeforeMaskWithExit, insnBeforeMaskWithExit, insnUseMask, insnDefMask] at hloc
              have huse := hmaskUse _ _ _ hloc
              have hkeep := hmaskKeep _ _ _ hloc
              have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.ldx w dst base off)) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
              have hb := hget base huse
              have hld : st1.vm.mem.load w ({ st1.vm with cu := st1.vm.cu - 1 }.getReg base + sextInt64 off.toInt) =
                  st2.vm.mem.load w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg base + sextInt64 off.toInt) := by
                rw [hmem_eq, hb]
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, hld, IrState.setReg, Insn.slots]
              cases st2.vm.mem.load w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg base + sextInt64 off.toInt) with
              | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
              | some v =>
                exact EqExcept.with_pc (eqExcept_setReg_of_defMask dst v (maskSub_keep_succ dst hsucc hkeep) heq1) (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
            | stx w base src off =>
              simp only [computeBeforeMaskWithExit, insnBeforeMaskWithExit, insnUseMask, insnDefMask] at hloc
              have huse := hmaskUse _ _ _ hloc
              have ha := hmaskAfter _ _ hloc
              have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.stx w base src off)) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
              have hb := hget base ((MaskSub.or_left _ _).trans huse)
              have hs := hget src ((MaskSub.or_right _ _).trans huse)
              have hst : st1.vm.mem.store w ({ st1.vm with cu := st1.vm.cu - 1 }.getReg base + sextInt64 off.toInt) ({ st1.vm with cu := st1.vm.cu - 1 }.getReg src) =
                  st2.vm.mem.store w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg base + sextInt64 off.toInt) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) := by
                rw [hmem_eq, hb, hs]
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, hst, Insn.slots]
              cases st2.vm.mem.store w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg base + sextInt64 off.toInt) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) with
              | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
              | some mem' =>
                exact EqExcept.with_mem_pc (MaskSub.mono_eqExcept (hsucc.trans ha) heq1) mem' (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
            | stImm w base off imm =>
              simp only [computeBeforeMaskWithExit, insnBeforeMaskWithExit, insnUseMask, insnDefMask] at hloc
              have huse := hmaskUse _ _ _ hloc
              have ha := hmaskAfter _ _ hloc
              have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.stImm w base off imm)) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
              have hb := hget base huse
              have hst : st1.vm.mem.store w ({ st1.vm with cu := st1.vm.cu - 1 }.getReg base + sextInt64 off.toInt) (sext32To64 imm) =
                  st2.vm.mem.store w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg base + sextInt64 off.toInt) (sext32To64 imm) := by
                rw [hmem_eq, hb]
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, hst, Insn.slots]
              cases st2.vm.mem.store w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg base + sextInt64 off.toInt) (sext32To64 imm) with
              | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
              | some mem' =>
                exact EqExcept.with_mem_pc (MaskSub.mono_eqExcept (hsucc.trans ha) heq1) mem' (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
            | ja off =>
              simp only [computeBeforeMaskWithExit, insnBeforeMaskWithExit, insnUseMask, insnDefMask] at hloc
              have ha := hmaskAfter _ _ hloc
              have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.ja off)) [jumpTargetPc st1.vm.pc off] rfl (List.mem_singleton.mpr rfl)
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, IrState.clearWins]
              exact EqExcept.with_pc (MaskSub.mono_eqExcept (hsucc.trans ha) heq1) (jumpTargetPc st1.vm.pc off) |> fun h => by rw [hpc_eq] at h ⊢; exact h
            | jcc64Imm cond dst off imm =>
              simp only [computeBeforeMaskWithExit, insnBeforeMaskWithExit, insnUseMask, insnDefMask] at hloc
              have huse := hmaskUse _ _ _ hloc
              have ha := hmaskAfter _ _ hloc
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, IrState.clearWins, Insn.slots, hget dst huse]
              by_cases htk : evalJcc64 cond ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) = true
              · simp only [htk, ↓reduceIte]
                have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.jcc64Imm cond dst off imm)) [jumpTargetPc st1.vm.pc off, st1.vm.pc + 1] rfl (List.mem_cons_self ..)
                exact EqExcept.with_pc (MaskSub.mono_eqExcept (hsucc.trans ha) heq1) (jumpTargetPc st1.vm.pc off) |> fun h => by rw [hpc_eq] at h ⊢; exact h
              · simp only [htk, Bool.false_eq_true, ↓reduceIte]
                have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.jcc64Imm cond dst off imm)) [jumpTargetPc st1.vm.pc off, st1.vm.pc + 1] rfl (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
                exact EqExcept.with_pc (MaskSub.mono_eqExcept (hsucc.trans ha) heq1) (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
            | jcc64Reg cond dst src off =>
              simp only [computeBeforeMaskWithExit, insnBeforeMaskWithExit, insnUseMask, insnDefMask] at hloc
              have huse := hmaskUse _ _ _ hloc
              have ha := hmaskAfter _ _ hloc
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, IrState.clearWins, Insn.slots,
                hget dst ((MaskSub.or_left _ _).trans huse), hget src ((MaskSub.or_right _ _).trans huse)]
              by_cases htk : evalJcc64 cond ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) = true
              · simp only [htk, ↓reduceIte]
                have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.jcc64Reg cond dst src off)) [jumpTargetPc st1.vm.pc off, st1.vm.pc + 1] rfl (List.mem_cons_self ..)
                exact EqExcept.with_pc (MaskSub.mono_eqExcept (hsucc.trans ha) heq1) (jumpTargetPc st1.vm.pc off) |> fun h => by rw [hpc_eq] at h ⊢; exact h
              · simp only [htk, Bool.false_eq_true, ↓reduceIte]
                have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.jcc64Reg cond dst src off)) [jumpTargetPc st1.vm.pc off, st1.vm.pc + 1] rfl (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
                exact EqExcept.with_pc (MaskSub.mono_eqExcept (hsucc.trans ha) heq1) (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
            | jcc32Imm cond dst off imm =>
              simp only [computeBeforeMaskWithExit, insnBeforeMaskWithExit, insnUseMask, insnDefMask] at hloc
              have huse := hmaskUse _ _ _ hloc
              have ha := hmaskAfter _ _ hloc
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, IrState.clearWins, Insn.slots, hget dst huse]
              by_cases htk : evalJcc32 cond ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) = true
              · simp only [htk, ↓reduceIte]
                have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.jcc32Imm cond dst off imm)) [jumpTargetPc st1.vm.pc off, st1.vm.pc + 1] rfl (List.mem_cons_self ..)
                exact EqExcept.with_pc (MaskSub.mono_eqExcept (hsucc.trans ha) heq1) (jumpTargetPc st1.vm.pc off) |> fun h => by rw [hpc_eq] at h ⊢; exact h
              · simp only [htk, Bool.false_eq_true, ↓reduceIte]
                have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.jcc32Imm cond dst off imm)) [jumpTargetPc st1.vm.pc off, st1.vm.pc + 1] rfl (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
                exact EqExcept.with_pc (MaskSub.mono_eqExcept (hsucc.trans ha) heq1) (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
            | jcc32Reg cond dst src off =>
              simp only [computeBeforeMaskWithExit, insnBeforeMaskWithExit, insnUseMask, insnDefMask] at hloc
              have huse := hmaskUse _ _ _ hloc
              have ha := hmaskAfter _ _ hloc
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, IrState.clearWins, Insn.slots,
                hget dst ((MaskSub.or_left _ _).trans huse), hget src ((MaskSub.or_right _ _).trans huse)]
              by_cases htk : evalJcc32 cond ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) = true
              · simp only [htk, ↓reduceIte]
                have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.jcc32Reg cond dst src off)) [jumpTargetPc st1.vm.pc off, st1.vm.pc + 1] rfl (List.mem_cons_self ..)
                exact EqExcept.with_pc (MaskSub.mono_eqExcept (hsucc.trans ha) heq1) (jumpTargetPc st1.vm.pc off) |> fun h => by rw [hpc_eq] at h ⊢; exact h
              · simp only [htk, Bool.false_eq_true, ↓reduceIte]
                have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.jcc32Reg cond dst src off)) [jumpTargetPc st1.vm.pc off, st1.vm.pc + 1] rfl (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
                exact EqExcept.with_pc (MaskSub.mono_eqExcept (hsucc.trans ha) heq1) (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
          | nop cost =>
            simp only [computeBeforeMaskWithExit, opUseMask, opDefMask] at hloc
            have ha := hmaskAfter _ _ hloc
            have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.nop cost) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
            simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte]
            exact EqExcept.with_pc (EqExcept.with_cu (MaskSub.mono_eqExcept (hsucc.trans ha) heq) (st1.vm.cu - Int64.ofInt cost)) (st1.vm.pc + 1) |> fun h => by rw [hpc_eq, hcu_eq] at h ⊢; exact h
          | fusedCmpBranch fb cost =>
            simp only [computeBeforeMaskWithExit, opUseMask, opDefMask] at hloc
            have huse := hmaskUse _ _ _ hloc
            have ha := hmaskAfter _ _ hloc
            have hevalEq : evalFusedBranch prog.version fb { st1.vm with cu := st1.vm.cu - 1 } =
                           evalFusedBranch prog.version fb { st2.vm with cu := st2.vm.cu - 1 } := by
              cases fb with
              | movJcc64Imm _ src _ _ _ | movJcc32Imm _ src _ _ _ =>
                simp only [fusedBranchUseMask] at huse; simp [evalFusedBranch, hget src huse]
              | movJcc64Reg _ lhs rhs _ _ | movJcc32Reg _ lhs rhs _ _ =>
                simp only [fusedBranchUseMask] at huse
                simp [evalFusedBranch, hget lhs ((MaskSub.or_left _ _).trans huse), hget rhs ((MaskSub.or_right _ _).trans huse)]
              | aluImmJcc64Imm aop lhs _ _ _ _ _ =>
                simp only [fusedBranchUseMask] at huse
                cases hm : aop == .mov with
                | true =>
                  have : aop = .mov := by cases aop <;> first | rfl | exact absurd hm (by decide)
                  subst this; simp [evalFusedBranch, evalAlu64]
                | false =>
                  simp only [hm, Bool.false_eq_true, ↓reduceIte] at huse
                  simp [evalFusedBranch, hget lhs huse]
              | aluRegJcc64Imm aop lhs rhs _ _ _ _ =>
                simp only [fusedBranchUseMask] at huse
                cases hm : aop == .mov with
                | true =>
                  have : aop = .mov := by cases aop <;> first | rfl | exact absurd hm (by decide)
                  subst this
                  simp only [hm, ↓reduceIte] at huse
                  simp [evalFusedBranch, evalAlu64, hget rhs ((MaskSub.or_right _ _).trans huse)]
                | false =>
                  simp only [hm, Bool.false_eq_true, ↓reduceIte] at huse
                  simp [evalFusedBranch, hget lhs ((MaskSub.or_left _ _).trans huse), hget rhs ((MaskSub.or_right _ _).trans huse)]
              | aluImmJcc64Reg aop lhs _ _ rhs _ _ =>
                simp only [fusedBranchUseMask] at huse
                cases hm : aop == .mov with
                | true =>
                  have : aop = .mov := by cases aop <;> first | rfl | exact absurd hm (by decide)
                  subst this
                  simp only [hm, ↓reduceIte] at huse
                  simp [evalFusedBranch, evalAlu64, hget rhs ((MaskSub.or_right _ _).trans huse)]
                | false =>
                  simp only [hm, Bool.false_eq_true, ↓reduceIte] at huse
                  simp [evalFusedBranch, hget lhs ((MaskSub.or_left _ _).trans huse), hget rhs ((MaskSub.or_right _ _).trans huse)]
              | aluRegJcc64Reg aop lhs rhs1 _ rhs2 _ _ =>
                simp only [fusedBranchUseMask] at huse
                cases hm : aop == .mov with
                | true =>
                  have : aop = .mov := by cases aop <;> first | rfl | exact absurd hm (by decide)
                  subst this
                  simp only [hm, ↓reduceIte] at huse
                  have h12 := (MaskSub.or_left _ _).trans huse
                  simp [evalFusedBranch, evalAlu64, hget rhs1 ((MaskSub.or_right _ _).trans h12), hget rhs2 ((MaskSub.or_right _ _).trans huse)]
                | false =>
                  simp only [hm, Bool.false_eq_true, ↓reduceIte] at huse
                  have h12 := (MaskSub.or_left _ _).trans huse
                  simp [evalFusedBranch, hget lhs ((MaskSub.or_left _ _).trans h12), hget rhs1 ((MaskSub.or_right _ _).trans h12), hget rhs2 ((MaskSub.or_right _ _).trans huse)]
            simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, hevalEq]
            cases hev : evalFusedBranch prog.version fb { st2.vm with cu := st2.vm.cu - 1 } with
            | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
            | some tgt =>
              by_cases hc1 : st1.vm.cu - 1 ≤ 0
              · have hc2 : st2.vm.cu - 1 ≤ 0 := by rw [← hcu_eq]; exact hc1
                simp only [hc1, hc2, ↓reduceIte]
                exact OutcomeObsEq.of_halt_ne_ok (by decide) (by rw [← hpc_eq]; exact EqExcept.with_pc heq1 (st1.vm.pc + 1))
              · have hc2 : ¬ (st2.vm.cu - 1 ≤ 0) := by rw [← hcu_eq]; exact hc1
                simp only [hc1, hc2, ↓reduceIte, IrState.clearWins]
                have hmem : tgt ∈ fusedBranchSuccs fb := by
                  cases fb <;> simp only [evalFusedBranch] at hev
                  · injection hev with h; subst h; simp only [fusedBranchSuccs]; split <;> simp
                  · injection hev with h; subst h; simp only [fusedBranchSuccs]; split <;> simp
                  · injection hev with h; subst h; simp only [fusedBranchSuccs]; split <;> simp
                  · injection hev with h; subst h; simp only [fusedBranchSuccs]; split <;> simp
                  · split at hev
                    · cases hev
                    · injection hev with h; subst h; simp only [fusedBranchSuccs]; split <;> simp
                  · split at hev
                    · cases hev
                    · injection hev with h; subst h; simp only [fusedBranchSuccs]; split <;> simp
                  · split at hev
                    · cases hev
                    · injection hev with h; subst h; simp only [fusedBranchSuccs]; split <;> simp
                  · split at hev
                    · cases hev
                    · injection hev with h; subst h; simp only [fusedBranchSuccs]; split <;> simp
                have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.fusedCmpBranch fb cost) (fusedBranchSuccs fb) rfl hmem
                have hsub := hsucc.trans ha
                have := EqExcept.with_pc (EqExcept.with_cu (MaskSub.mono_eqExcept hsub heq1) (st2.vm.cu - 1 - 1)) tgt
                rw [hcu_eq]; exact this
          | checkedWindow wbase minOff span writable body =>
            have hvw1 : ∀ lw, checkWindow st1.vm.mem wbase (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg wbase) minOff span writable = some lw →
                WinValid { st1.vm with cu := st1.vm.cu - 1 } lw :=
              fun lw hlw => checkWindow_valid { st1.vm with cu := st1.vm.cu - 1 } wbase minOff span writable hlw
            have hvw2 : ∀ lw, checkWindow st2.vm.mem wbase (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg wbase) minOff span writable = some lw →
                WinValid { st2.vm with cu := st2.vm.cu - 1 } lw :=
              fun lw hlw => checkWindow_valid { st2.vm with cu := st2.vm.cu - 1 } wbase minOff span writable hlw
            cases body with
            | load w dst base off =>
              simp only [computeBeforeMaskWithExit, opUseMask, fastMemUseMask, opDefMask, fastMemDefMask] at hloc
              have huse := hmaskUse _ _ _ hloc
              have hkeep := hmaskKeep _ _ _ hloc
              have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.checkedWindow wbase minOff span writable (.load w dst base off)) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
              have hb := hget base ((MaskSub.or_right _ _).trans huse)
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepFastMemOp]
              rw [fastMemLoad_eq_slow _ _ hvw1, fastMemLoad_eq_slow _ _ hvw2]
              have hld : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.load w
                  (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) =
                  ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
                  (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) := by
                rw [hb]; dsimp only; rw [hmem_eq]
              simp only [hld, IrState.setReg]
              cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
                  (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) with
              | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
              | some v =>
                exact EqExcept.with_pc (eqExcept_setReg_of_defMask dst v (maskSub_keep_succ dst hsucc hkeep) heq1) (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
            | storeReg w base src off =>
              simp only [computeBeforeMaskWithExit, opUseMask, fastMemUseMask, opDefMask, fastMemDefMask] at hloc
              have huse := hmaskUse _ _ _ hloc
              have ha := hmaskAfter _ _ hloc
              have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.checkedWindow wbase minOff span writable (.storeReg w base src off)) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
              have hbodyU := (MaskSub.or_right _ _).trans huse
              have hb := hget base ((MaskSub.or_left _ _).trans hbodyU)
              have hs := hget src ((MaskSub.or_right _ _).trans hbodyU)
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepFastMemOp]
              rw [fastMemStore_eq_slow _ _ hvw1, fastMemStore_eq_slow _ _ hvw2]
              have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
                  (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt)
                  (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg src) =
                  ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                  (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt)
                  (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) := by
                rw [hb, hs]; dsimp only; rw [hmem_eq]
              simp only [hst]
              cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                  (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt)
                  (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) with
              | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
              | some mem' =>
                exact EqExcept.with_mem_pc (MaskSub.mono_eqExcept (hsucc.trans ha) heq1) mem' (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
            | storeImm w base off imm =>
              simp only [computeBeforeMaskWithExit, opUseMask, fastMemUseMask, opDefMask, fastMemDefMask] at hloc
              have huse := hmaskUse _ _ _ hloc
              have ha := hmaskAfter _ _ hloc
              have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.checkedWindow wbase minOff span writable (.storeImm w base off imm)) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
              have hb := hget base ((MaskSub.or_right _ _).trans huse)
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepFastMemOp]
              rw [fastMemStore_eq_slow _ _ hvw1, fastMemStore_eq_slow _ _ hvw2]
              have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
                  (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) (sext32To64 imm) =
                  ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                  (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) (sext32To64 imm) := by
                rw [hb]; dsimp only; rw [hmem_eq]
              simp only [hst]
              cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                  (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) (sext32To64 imm) with
              | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
              | some mem' =>
                exact EqExcept.with_mem_pc (MaskSub.mono_eqExcept (hsucc.trans ha) heq1) mem' (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
          | fastMemLoad w dst base off =>
            simp only [computeBeforeMaskWithExit, opUseMask, opDefMask] at hloc
            have huse := hmaskUse _ _ _ hloc
            have hkeep := hmaskKeep _ _ _ hloc
            have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.fastMemLoad w dst base off) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
            have hb := hget base huse
            simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepFastMemOp]
            rw [fastMemLoad_eq_slow _ st1.win hv1'.1, fastMemLoad_eq_slow _ st2.win hv2'.1]
            have hld : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.load w
                (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) =
                ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) := by
              rw [hb]; dsimp only; rw [hmem_eq]
            simp only [hld, IrState.setReg]
            cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) with
            | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
            | some v =>
              exact EqExcept.with_pc (eqExcept_setReg_of_defMask dst v (maskSub_keep_succ dst hsucc hkeep) heq1) (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
          | fastMemStoreReg w base src off =>
            simp only [computeBeforeMaskWithExit, opUseMask, opDefMask] at hloc
            have huse := hmaskUse _ _ _ hloc
            have ha := hmaskAfter _ _ hloc
            have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.fastMemStoreReg w base src off) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
            have hb := hget base ((MaskSub.or_left _ _).trans huse)
            have hs := hget src ((MaskSub.or_right _ _).trans huse)
            simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepFastMemOp]
            rw [fastMemStore_eq_slow _ st1.win hv1'.1, fastMemStore_eq_slow _ st2.win hv2'.1]
            have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
                (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt)
                (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg src) =
                ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt)
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) := by
              rw [hb, hs]; dsimp only; rw [hmem_eq]
            simp only [hst]
            cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt)
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) with
            | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
            | some mem' =>
              exact EqExcept.with_mem_pc (MaskSub.mono_eqExcept (hsucc.trans ha) heq1) mem' (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
          | fastMemStoreImm w base off imm =>
            simp only [computeBeforeMaskWithExit, opUseMask, opDefMask] at hloc
            have huse := hmaskUse _ _ _ hloc
            have ha := hmaskAfter _ _ hloc
            have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.fastMemStoreImm w base off imm) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
            have hb := hget base huse
            simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepFastMemOp]
            rw [fastMemStore_eq_slow _ st1.win hv1'.1, fastMemStore_eq_slow _ st2.win hv2'.1]
            have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
                (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) (sext32To64 imm) =
                ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) (sext32To64 imm) := by
              rw [hb]; dsimp only; rw [hmem_eq]
            simp only [hst]
            cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) (sext32To64 imm) with
            | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
            | some mem' =>
              exact EqExcept.with_mem_pc (MaskSub.mono_eqExcept (hsucc.trans ha) heq1) mem' (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
          | frameBump delta minOff span writable =>
            simp only [computeBeforeMaskWithExit, opUseMask, opDefMask] at hloc
            have huse := hmaskUse _ _ _ hloc
            have ha := hmaskAfter _ _ hloc
            have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.frameBump delta minOff span writable) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
            simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, IrState.setReg, hget 10 huse]
            exact EqExcept.with_pc (EqExcept.setReg_same (MaskSub.mono_eqExcept (hsucc.trans ha) heq1) 10 _) (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
          | fastStackLoad w dst off =>
            simp only [computeBeforeMaskWithExit, opUseMask, opDefMask] at hloc
            have huse := hmaskUse _ _ _ hloc
            have hkeep := hmaskKeep _ _ _ hloc
            have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.fastStackLoad w dst off) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
            have hr10 := hget 10 huse
            simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte]
            rw [fastStackLoad_eq_slow _ st1.stackWin hv1'.2, fastStackLoad_eq_slow _ st2.stackWin hv2'.2]
            have hld : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.load w
                (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) =
                ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) := by
              rw [hr10]; dsimp only; rw [hmem_eq]
            simp only [hld, IrState.setReg]
            cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) with
            | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
            | some v =>
              exact EqExcept.with_pc (eqExcept_setReg_of_defMask dst v (maskSub_keep_succ dst hsucc hkeep) heq1) (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
          | fastStackStoreReg w src off =>
            simp only [computeBeforeMaskWithExit, opUseMask, opDefMask] at hloc
            have huse := hmaskUse _ _ _ hloc
            have ha := hmaskAfter _ _ hloc
            have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.fastStackStoreReg w src off) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
            have hr10 := hget 10 ((MaskSub.or_left _ _).trans huse)
            have hs := hget src ((MaskSub.or_right _ _).trans huse)
            simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte]
            rw [fastStackStore_eq_slow _ st1.stackWin hv1'.2, fastStackStore_eq_slow _ st2.stackWin hv2'.2]
            have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
                (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt)
                (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg src) =
                ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt)
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) := by
              rw [hr10, hs]; dsimp only; rw [hmem_eq]
            simp only [hst]
            cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt)
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) with
            | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
            | some mem' =>
              exact EqExcept.with_mem_pc (MaskSub.mono_eqExcept (hsucc.trans ha) heq1) mem' (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
          | fastStackStoreImm w off imm =>
            simp only [computeBeforeMaskWithExit, opUseMask, opDefMask] at hloc
            have huse := hmaskUse _ _ _ hloc
            have ha := hmaskAfter _ _ hloc
            have hsucc := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.fastStackStoreImm w off imm) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
            have hr10 := hget 10 huse
            simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte]
            rw [fastStackStore_eq_slow _ st1.stackWin hv1'.2, fastStackStore_eq_slow _ st2.stackWin hv2'.2]
            have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
                (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) (sext32To64 imm) =
                ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) (sext32To64 imm) := by
              rw [hr10]; dsimp only; rw [hmem_eq]
            simp only [hst]
            cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) (sext32To64 imm) with
            | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
            | some mem' =>
              exact EqExcept.with_mem_pc (MaskSub.mono_eqExcept (hsucc.trans ha) heq1) mem' (st1.vm.pc + 1) |> fun h => by rw [hpc_eq] at h ⊢; exact h
      · have hop1 : prog.ops[st1.vm.pc]! = none := getElem!_neg prog.ops st1.vm.pc hpc_ops
        have hop2 : prog.ops[st2.vm.pc]! = none := by rw [← hpc_eq]; exact hop1
        simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop1, hop2, ↓reduceIte]
        exact OutcomeObsEq.of_halt_ne_ok (by decide) heq

/-- Simulation invariant for `renameDeadSpillWebs`. -/
private def WebSimInv (prog : IrProg) (lb : Array RegMask) (leaders : Array Bool)
    (wm : Array (Option WebSlot)) (st1 st2 : IrState) : Prop :=
  IrStateValid st1 ∧ IrStateValid st2 ∧
  RegsWf st1.vm ∧ RegsWf st2.vm ∧
  (progHasCallImm prog = false → st2.vm.frames = #[]) ∧
  (∀ f ∈ st2.vm.frames, f.returnPc < prog.ops.size → leaders[f.returnPc]! = true) ∧
  (if st2.vm.pc < prog.ops.size then
    match wm[st2.vm.pc]! with
    | some w =>
      if w.isStart then
        EqExcept (maskDead (liveBeforeAt lb st2.vm.pc)) st1.vm st2.vm
      else
        EqExcept (maskDead (liveBeforeAt lb st2.vm.pc)) (st1.vm.setReg w.rOld (st1.vm.getReg w.rFree)) st2.vm
    | none =>
      EqExcept (maskDead (liveBeforeAt lb st2.vm.pc)) st1.vm st2.vm
  else
    EqExcept (maskDead (liveBeforeAt lb st2.vm.pc)) st1.vm st2.vm)

/-- Extract `EqExcept`-level metadata (`pc, cu, frames, mem`) from `WebSimInv` regardless of branch. -/
private theorem webSimInv_meta {prog : IrProg} {lb : Array RegMask} {leaders : Array Bool}
    {wm : Array (Option WebSlot)} {st1 st2 : IrState}
    (hinv : WebSimInv prog lb leaders wm st1 st2) :
    st1.vm.pc = st2.vm.pc ∧ st1.vm.cu = st2.vm.cu ∧
    st1.vm.frames = st2.vm.frames ∧ st1.vm.mem = st2.vm.mem := by
  have hr := hinv.2.2.2.2.2.2
  split at hr
  · cases hwm : wm[st2.vm.pc]! with
    | none => simp only [hwm] at hr; exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1⟩
    | some w =>
      simp only [hwm] at hr
      split at hr
      · exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1⟩
      · exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1⟩
  · exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1⟩

/-- Helper: whenever `st2` transitions from `pc` (with `wm[pc]` either `none` or `isEnd = true`) to `st2'`,
    `st2'.vm.pc` can NEVER be a non-start interior web slot (`wm[pc'] = some w` with `w.isStart = false`)! -/
private theorem webNext_not_interior {prog : IrProg} {lb la : Array RegMask}
    {wm : Array (Option WebSlot)} (hval : webMapValidBool prog lb la (computeSafeLeaders prog) wm = true)
    (hno : progHasCallReg prog = false) {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    {st2 st2' : IrState} (hwf2 : RegsWf st2.vm)
    (hfr : ∀ f ∈ st2.vm.frames, f.returnPc < prog.ops.size → (computeSafeLeaders prog)[f.returnPc]! = true)
    (hnotOpen : st2.vm.pc < prog.ops.size → ∀ w, wm[st2.vm.pc]! = some w → w.isEnd = true)
    (hstep : stepIr prog sys st2 = .cont st2' ∨ stepIr prog sys st2 = .contFused2 st2')
    (hlt' : st2'.vm.pc < prog.ops.size) (w' : WebSlot) (hw' : wm[st2'.vm.pc]! = some w') :
    w'.isStart = true := by
  unfold webMapValidBool at hval
  simp only [Bool.and_eq_true, beq_iff_eq] at hval
  have hslot := webMapValidLoop_spec prog.ops lb la (computeSafeLeaders prog) wm prog.ops.size 0 (by omega) hval.2
  obtain ⟨_, hnext⟩ := stepIr_safeLeader_next prog hsys hno hwf2 hfr hstep
  cases hws : w'.isStart with
  | true => rfl
  | false =>
    rcases hnext hlt' with hlead | ⟨hpc_lt, hpc_succ⟩
    · have hs' := hslot st2'.vm.pc (Nat.zero_le _) hlt'
      unfold webSlotValidBool at hs'
      simp only [Bool.and_eq_true, hw', hws, Bool.false_eq_true, ↓reduceIte, hlead, Bool.not_true,
        Bool.and_false] at hs'
      exact False.elim hs'.2.1
    · have hs := hslot st2.vm.pc (Nat.zero_le _) hpc_lt
      unfold webSlotValidBool at hs
      have hlt1 : st2.vm.pc + 1 < prog.ops.size := by omega
      rw [← hpc_succ] at hlt1
      simp only [Bool.and_eq_true] at hs
      have hnx := hs.1
      rw [hpc_succ] at hw'
      simp only [show st2.vm.pc + 1 < prog.ops.size by omega, ↓reduceIte, hw', hws, Bool.not_false] at hnx
      cases hwm0 : wm[st2.vm.pc]! with
      | none => simp [hwm0] at hnx
      | some w0 =>
        have hend := hnotOpen hpc_lt w0 hwm0
        simp [hwm0, hend] at hnx

/-- **Universal Soundness of Pass 1 (`renameDeadSpillWebs_sound`):**
    For ALL IR programs `prog`, ALL PC-preserving syscall handlers `sys`, ALL fuel `fuel`,
    and ALL well-formed states `st` starting at `prog.entryPc` with `st.frames = #[]`,
    `renameDeadSpillWebs prog` produces `OutcomeObsEq` results to `prog`! -/
theorem renameDeadSpillWebs_sound (prog : IrProg) {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq (runIrFuel (renameDeadSpillWebs prog) sys fuel st) (runIrFuel prog sys fuel st) := by
  unfold renameDeadSpillWebs
  by_cases hcall : progHasCallReg prog = true
  · simp only [hcall, ↓reduceIte]; exact OutcomeObsEq.refl _
  · have hno : progHasCallReg prog = false := Bool.eq_false_iff.mpr hcall
    simp only [hno, Bool.false_eq_true, ↓reduceIte]
    let exitM := if progHasCallImm prog then exitLiveMask else leafExitLiveMask
    let livePair := computeLivenessWithExit prog exitM
    let lb := livePair.1
    let la := livePair.2
    let leaders := computeSafeLeaders prog
    let wm := buildWebMapLoop prog.ops lb la leaders prog.ops.size 0 0#16 (Array.replicate prog.ops.size none)
    have hlive_spec := computeLivenessWithExit_spec prog exitM
    have hlive_step : ∀ (st1 st2 : IrState), IrStateValid st1 → IrStateValid st2 →
        (progHasCallImm prog = false → st2.vm.frames = #[]) →
        EqExcept (maskDead (liveBeforeAt lb st1.vm.pc)) st1.vm st2.vm →
        match stepIr prog sys st1, stepIr prog sys st2 with
        | .halt c1 vm1,     .halt c2 vm2     => OutcomeObsEq (.halt c1 vm1) (.halt c2 vm2)
        | .cont st1',       .cont st2'       => EqExcept (maskDead (liveBeforeAt lb st1'.vm.pc)) st1'.vm st2'.vm
        | .contFused2 st1', .contFused2 st2' => EqExcept (maskDead (liveBeforeAt lb st1'.vm.pc)) st1'.vm st2'.vm
        | _,                _                => False := by
      intro st1 st2 hv1 hv2 hfrEmp heq
      by_cases himm : progHasCallImm prog = true
      · have hex : exitM = exitLiveMask := by simp [exitM, himm]
        have hlb_valid : LivenessValid prog lb := by
          refine ⟨hlive_spec.1, fun pc hpc => ?_⟩
          have hsp := hlive_spec.2.2 pc hpc
          cases hop : prog.ops[pc]! with
          | none => simp only [hop] at hsp; exact hsp.1
          | some op =>
            simp only [hop] at hsp
            have h1 : lb[pc]! = computeBeforeMaskWithExit exitM op (computeAfterMask prog.ops lb pc op) := by
              rw [hsp.2, hsp.1]
            have h2 : computeBeforeMaskWithExit exitM op (computeAfterMask prog.ops lb pc op) =
                computeBeforeMaskWithExit exitLiveMask op (computeAfterMask prog.ops lb pc op) :=
              congrArg (fun m => computeBeforeMaskWithExit m op (computeAfterMask prog.ops lb pc op)) hex
            have h3 : computeBeforeMaskWithExit exitLiveMask op (computeAfterMask prog.ops lb pc op) =
                computeBeforeMask op (computeAfterMask prog.ops lb pc op) := by
              cases op with
              | sbpf insn => cases insn <;> rfl
              | _ => rfl
            exact (h1.trans h2).trans h3
        exact stepIr_liveEq_preserve prog lb sys hlb_valid hv1 hv2 heq
      · have hnoImm : progHasCallImm prog = false := Bool.eq_false_iff.mpr himm
        have hex : exitM = leafExitLiveMask := by simp [exitM, hnoImm]
        have hlocAll : ∀ pc, pc < prog.ops.size →
            match prog.ops[pc]! with
            | none => lb[pc]! = allSbpfRegsMask
            | some op => lb[pc]! = computeBeforeMaskWithExit leafExitLiveMask op (computeAfterMask prog.ops lb pc op) := by
          intro pc hpc
          have hsp := hlive_spec.2.2 pc hpc
          cases hop : prog.ops[pc]! with
          | none => simp only [hop] at hsp; exact hsp.1
          | some op =>
            simp only [hop] at hsp
            have h1 : lb[pc]! = computeBeforeMaskWithExit exitM op (computeAfterMask prog.ops lb pc op) := by
              rw [hsp.2, hsp.1]
            exact h1.trans (congrArg (fun m => computeBeforeMaskWithExit m op (computeAfterMask prog.ops lb pc op)) hex)
        exact stepIr_liveEq_preserve_leaf prog lb sys hnoImm hno hlive_spec.1 hlocAll hv1 hv2 (hfrEmp hnoImm) heq
    change OutcomeObsEq
      (runIrFuel (if webMapValidBool prog lb la leaders wm then
          { prog with ops := applyWebMapLoop prog.ops wm prog.ops.size 0 (Array.emptyWithCapacity prog.ops.size) }
        else prog) sys fuel st)
      (runIrFuel prog sys fuel st)
    by_cases hval : webMapValidBool prog lb la leaders wm = true
    · simp only [hval, ↓reduceIte]
      let prog' : IrProg := { prog with ops := applyWebMapLoop prog.ops wm prog.ops.size 0 (Array.emptyWithCapacity prog.ops.size) }
      have hloop := applyWebMapLoop_spec prog.ops wm prog.ops.size 0 (Array.emptyWithCapacity prog.ops.size)
        (by omega) (by simp) (fun _ h => absurd h (Nat.not_lt_zero _))
      have hnone : ∀ p : Nat, prog'.ops[p]!.isNone = prog.ops[p]!.isNone := by
        intro p
        by_cases hp : p < prog.ops.size
        · rw [show prog'.ops[p]! = _ from hloop.2 p hp]
          cases wm[p]! <;> cases prog.ops[p]! <;> rfl
        · have hp' : ¬ p < prog'.ops.size := by show ¬ p < (applyWebMapLoop ..).size; omega
          rw [getElem!_neg prog'.ops p hp', getElem!_neg prog.ops p hp]
      have hval' := hval
      unfold webMapValidBool at hval'
      simp only [Bool.and_eq_true, beq_iff_eq] at hval'
      have hslot := webMapValidLoop_spec prog.ops lb la leaders wm prog.ops.size 0 (by omega) hval'.2
      have hstrong : ∀ (bound f : Nat) (st1 st2 : IrState),
          f ≤ bound → WebSimInv prog lb leaders wm st1 st2 →
          OutcomeObsEq (runIrState prog' sys f st1) (runIrState prog sys f st2) := by
        intro bound
        induction bound with
        | zero =>
          intro f st1 st2 hle hinv
          have hf0 : f = 0 := by omega
          subst hf0
          obtain ⟨hpc, hcu, hfr, hmem⟩ := webSimInv_meta hinv
          exact ⟨rfl, hpc, hcu, hfr, hmem, fun h => absurd h (by decide)⟩
        | succ b ih =>
          intro f st1 st2 hle hinv
          cases f with
          | zero =>
            obtain ⟨hpc, hcu, hfr, hmem⟩ := webSimInv_meta hinv
            exact ⟨rfl, hpc, hcu, hfr, hmem, fun h => absurd h (by decide)⟩
          | succ n =>
            obtain ⟨hv1, hv2, hwf1, hwf2, hfrEmp, hfr, hrel⟩ := hinv
            have ⟨hpc_eq, hcu_eq, hfr_eq, hmem_eq⟩ := webSimInv_meta ⟨hv1, hv2, hwf1, hwf2, hfrEmp, hfr, hrel⟩
            by_cases hpc_lt : st2.vm.pc < prog.ops.size
            · simp only [hpc_lt, ↓reduceIte] at hrel
              cases hwm : wm[st2.vm.pc]! with
              | none =>
                -- Untouched slot: `prog'.ops[pc] = prog.ops[pc]`!
                simp only [hwm] at hrel
                have hop_eq : prog'.ops[st1.vm.pc]! = prog.ops[st1.vm.pc]! := by
                  rw [hpc_eq, show prog'.ops[st2.vm.pc]! = _ from hloop.2 st2.vm.pc hpc_lt, hwm]
                have hstep1_eq : stepIr prog' sys st1 = stepIr prog sys st1 :=
                  stepIr_eq_of_same_slot sys st1 rfl rfl hnone hop_eq
                have hpres := hlive_step st1 st2 hv1 hv2 hfrEmp (by rw [hpc_eq]; exact hrel)
                simp only [runIrState, hstep1_eq]
                cases h1 : stepIr prog sys st1 with
                | halt c1 vm1 =>
                  cases h2 : stepIr prog sys st2 with
                  | halt c2 vm2 => simp only [h1, h2] at hpres; exact hpres
                  | cont _ | contFused2 _ => simp only [h1, h2] at hpres
                | cont st1' =>
                  cases h2 : stepIr prog sys st2 with
                  | cont st2' =>
                    simp only [h1, h2] at hpres
                    have h1' : stepIr prog' sys st1 = .cont st1' := by rw [hstep1_eq, h1]
                    have hv1' := (stepIr_preserves_valid prog' sys hv1).1 h1'
                    have hv2' := (stepIr_preserves_valid prog sys hv2).1 h2
                    have hwf1' := (stepIr_preserves_regsWf prog' hsys.toSyscallWf hwf1).1 h1'
                    have hwf2' := (stepIr_preserves_regsWf prog hsys.toSyscallWf hwf2).1 h2
                    have hfrEmp' : progHasCallImm prog = false → st2'.vm.frames = #[] :=
                      fun hnoImm => stepIr_frames_empty_preserve prog hsys hnoImm hno hwf2 (hfrEmp hnoImm) (Or.inl h2)
                    obtain ⟨hfr', _⟩ := stepIr_safeLeader_next prog hsys hno hwf2 hfr (Or.inl h2)
                    have heq' : EqExcept (maskDead (liveBeforeAt lb st2'.vm.pc)) st1'.vm st2'.vm := by
                      rw [← hpres.1]; exact hpres
                    apply ih n st1' st2' (by omega)
                    refine ⟨hv1', hv2', hwf1', hwf2', hfrEmp', hfr', ?_⟩
                    by_cases hlt' : st2'.vm.pc < prog.ops.size
                    · simp only [hlt', ↓reduceIte]
                      cases hwm' : wm[st2'.vm.pc]! with
                      | none => exact heq'
                      | some w' =>
                        have hst' := webNext_not_interior hval hno hsys hwf2 hfr
                          (fun _ _ hw => by rw [hwm] at hw; cases hw) (Or.inl h2) hlt' w' hwm'
                        simp only [hst', ↓reduceIte]; exact heq'
                    · simp only [hlt', ↓reduceIte]; exact heq'
                  | halt _ _ | contFused2 _ => simp only [h1, h2] at hpres
                | contFused2 st1' =>
                  cases h2 : stepIr prog sys st2 with
                  | contFused2 st2' =>
                    simp only [h1, h2] at hpres
                    cases n with
                    | zero =>
                      exact ⟨rfl, by simp [hpc_eq], by simp [hcu_eq], hfr_eq, hmem_eq, fun h => absurd h (by decide)⟩
                    | succ m =>
                      have h1' : stepIr prog' sys st1 = .contFused2 st1' := by rw [hstep1_eq, h1]
                      have hv1' := (stepIr_preserves_valid prog' sys hv1).2 h1'
                      have hv2' := (stepIr_preserves_valid prog sys hv2).2 h2
                      have hwf1' := (stepIr_preserves_regsWf prog' hsys.toSyscallWf hwf1).2 h1'
                      have hwf2' := (stepIr_preserves_regsWf prog hsys.toSyscallWf hwf2).2 h2
                      have hfrEmp' : progHasCallImm prog = false → st2'.vm.frames = #[] :=
                        fun hnoImm => stepIr_frames_empty_preserve prog hsys hnoImm hno hwf2 (hfrEmp hnoImm) (Or.inr h2)
                      obtain ⟨hfr', _⟩ := stepIr_safeLeader_next prog hsys hno hwf2 hfr (Or.inr h2)
                      have heq' : EqExcept (maskDead (liveBeforeAt lb st2'.vm.pc)) st1'.vm st2'.vm := by
                        rw [← hpres.1]; exact hpres
                      apply ih m st1' st2' (by omega)
                      refine ⟨hv1', hv2', hwf1', hwf2', hfrEmp', hfr', ?_⟩
                      by_cases hlt' : st2'.vm.pc < prog.ops.size
                      · simp only [hlt', ↓reduceIte]
                        cases hwm' : wm[st2'.vm.pc]! with
                        | none => exact heq'
                        | some w' =>
                          have hst' := webNext_not_interior hval hno hsys hwf2 hfr
                            (fun _ _ hw => by rw [hwm] at hw; cases hw) (Or.inr h2) hlt' w' hwm'
                          simp only [hst', ↓reduceIte]; exact heq'
                      · simp only [hlt', ↓reduceIte]; exact heq'
                  | halt _ _ | cont _ => simp only [h1, h2] at hpres
              | some w =>
                -- Inside a verified live-web slot (`wm[pc] = some w`)!
                simp only [hwm] at hrel
                have hsValid := hslot st2.vm.pc (Nat.zero_le _) hpc_lt
                unfold webSlotValidBool at hsValid
                simp only [Bool.and_eq_true, hwm] at hsValid
                have hself := hsValid.2
                simp only [decide_eq_true_eq, bne_iff_ne] at hself
                obtain ⟨⟨⟨⟨⟨⟨hrOld, hrFree⟩, hneOF⟩, hdFreeB⟩, hdFreeA⟩, hstartCond⟩, hopCond⟩ := hself
                cases hop2 : prog.ops[st2.vm.pc]! with
                | none => simp [hop2] at hopCond
                | some op =>
                  simp only [hop2, Bool.and_eq_true, Bool.not_eq_true'] at hopCond
                  obtain ⟨hnoFree, hendCond⟩ := hopCond
                  have hweb_cur : EqExcept (maskDead (liveBeforeAt lb st2.vm.pc))
                      (st1.vm.setReg w.rOld (st1.vm.getReg w.rFree)) st2.vm := by
                    cases hwst : w.isStart with
                    | false => simp only [hwst, Bool.false_eq_true, ↓reduceIte] at hrel; exact hrel
                    | true =>
                      simp only [hwst, ↓reduceIte] at hrel hstartCond
                      have hlb_lt : st2.vm.pc < lb.size := by rw [hlive_spec.1]; exact hpc_lt
                      have hlb_eq : liveBeforeAt lb st2.vm.pc = lb[st2.vm.pc]! := by
                        simp [liveBeforeAt, hlb_lt]
                      rw [hlb_eq] at hrel ⊢
                      exact webEq_of_eqExcept_dead hrel hstartCond
                  have hok_end : opWebEndOk op = true := by
                    cases hwe : w.isEnd with
                    | true =>
                      simp only [hwe, ↓reduceIte, Bool.and_eq_true] at hendCond; exact hendCond.1
                    | false =>
                      simp only [hwe, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hendCond
                      cases op <;> simp [opWebEndOk, opWebInteriorOk] at hendCond ⊢
                      · rename_i insn; cases insn <;> simp at hendCond ⊢
                  have hsp := hlive_spec.2.2 st2.vm.pc hpc_lt
                  simp only [hop2] at hsp
                  have hla_eq : la[st2.vm.pc]! = computeAfterMask prog.ops lb st2.vm.pc op := hsp.1
                  have hloc_op : lb[st2.vm.pc]! = computeBeforeMask op (computeAfterMask prog.ops lb st2.vm.pc op) := by
                    rw [hsp.2, hsp.1, computeBeforeMaskWithExit_eq_of_webEndOk exitM op hok_end]
                  rw [hla_eq] at hdFreeA
                  have hop1 : prog'.ops[st1.vm.pc]! = some (renameRegOp w.rOld w.rFree op) := by
                    rw [hpc_eq, show prog'.ops[st2.vm.pc]! = _ from hloop.2 st2.vm.pc hpc_lt, hwm, hop2]; rfl
                  have hstep := stepIr_webEq_preserve prog' prog lb sys rfl rfl hlive_spec.1
                    w.rOld w.rFree hrOld hrFree hneOF op hok_end hnoFree hv1 hv2 hwf1 hpc_lt hop1 hop2 hloc_op hdFreeA hweb_cur
                  simp only [runIrState]
                  cases h1 : stepIr prog' sys st1 with
                  | halt c1 vm1 =>
                    cases h2 : stepIr prog sys st2 with
                    | halt c2 vm2 => simp only [h1, h2] at hstep; exact hstep
                    | cont _ | contFused2 _ => simp only [h1, h2] at hstep
                  | cont st1' =>
                    cases h2 : stepIr prog sys st2 with
                    | cont st2' =>
                      simp only [h1, h2] at hstep
                      obtain ⟨hweb', succs, hsucc, hmem_s⟩ := hstep
                      have hv1' := (stepIr_preserves_valid prog' sys hv1).1 h1
                      have hv2' := (stepIr_preserves_valid prog sys hv2).1 h2
                      have hwf1' := (stepIr_preserves_regsWf prog' hsys.toSyscallWf hwf1).1 h1
                      have hwf2' := (stepIr_preserves_regsWf prog hsys.toSyscallWf hwf2).1 h2
                      have hfrEmp' : progHasCallImm prog = false → st2'.vm.frames = #[] :=
                        fun hnoImm => stepIr_frames_empty_preserve prog hsys hnoImm hno hwf2 (hfrEmp hnoImm) (Or.inl h2)
                      obtain ⟨hfr', _⟩ := stepIr_safeLeader_next prog hsys hno hwf2 hfr (Or.inl h2)
                      apply ih n st1' st2' (by omega)
                      refine ⟨hv1', hv2', hwf1', hwf2', hfrEmp', hfr', ?_⟩
                      cases hwe : w.isEnd with
                      | true =>
                        simp only [hwe, ↓reduceIte, Bool.and_eq_true] at hendCond
                        have hdOldAfter := hendCond.2
                        rw [hla_eq] at hdOldAfter
                        have hsub_s := liveBeforeAt_sub_afterMask prog.ops lb hlive_spec.1 st2.vm.pc op succs hsucc hmem_s
                        have hdOldNext := maskDead_of_maskSub hsub_s hdOldAfter
                        have heq' := eqExcept_of_webEq_dead hweb' hdOldNext
                        by_cases hlt' : st2'.vm.pc < prog.ops.size
                        · simp only [hlt', ↓reduceIte]
                          cases hwm' : wm[st2'.vm.pc]! with
                          | none => exact heq'
                          | some w' =>
                            have hst' := webNext_not_interior hval hno hsys hwf2 hfr
                              (fun _ _ hw => by rw [hwm] at hw; injection hw with hw; subst hw; exact hwe)
                              (Or.inl h2) hlt' w' hwm'
                            simp only [hst', ↓reduceIte]; exact heq'
                        · simp only [hlt', ↓reduceIte]; exact heq'
                      | false =>
                        simp only [hwe, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hendCond
                        obtain ⟨⟨hint, hlt1⟩, hnextW⟩ := hendCond
                        have hsucc1 : succs = [st2.vm.pc + 1] := by
                          cases op with
                          | sbpf insn =>
                            cases insn <;> simp [opWebInteriorOk] at hint <;>
                              (simp [opSuccPcs, insnSuccPcs] at hsucc; exact hsucc.symm)
                          | nop _ | checkedWindow _ _ _ _ _ | fastMemLoad _ _ _ _
                          | fastMemStoreReg _ _ _ _ | fastMemStoreImm _ _ _ _
                          | fastStackLoad _ _ _ | fastStackStoreReg _ _ _ | fastStackStoreImm _ _ _ =>
                            simp [opSuccPcs] at hsucc; exact hsucc.symm
                          | fusedCmpBranch _ _ | frameBump _ _ _ _ =>
                            simp [opWebInteriorOk] at hint
                        subst hsucc1
                        have hpc_next : st2'.vm.pc = st2.vm.pc + 1 := List.mem_singleton.mp hmem_s
                        rw [hpc_next] at hweb' ⊢
                        simp only [hlt1, ↓reduceIte]
                        cases hwm1 : wm[st2.vm.pc + 1]! with
                        | none => simp [hwm1] at hnextW
                        | some wNext =>
                          simp only [hwm1, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hnextW
                          obtain ⟨⟨hnst, hrO⟩, hrF⟩ := hnextW
                          simp only [hnst, Bool.false_eq_true, ↓reduceIte, hrO, hrF]
                          exact hweb'
                    | halt _ _ | contFused2 _ => simp only [h1, h2] at hstep
                  | contFused2 _ =>
                    cases h2 : stepIr prog sys st2 <;> simp only [h1, h2] at hstep
            · -- `st2.vm.pc ≥ prog.ops.size`: both `ops[pc]! = none`, halts identically
              have hprog'_sz : prog'.ops.size = prog.ops.size := hloop.1
              have hop1 : prog'.ops[st1.vm.pc]! = none := by
                rw [hpc_eq, getElem!_neg prog'.ops st2.vm.pc (by omega)]; rfl
              have hop2 : prog.ops[st2.vm.pc]! = none := getElem!_neg prog.ops st2.vm.pc hpc_lt
              have hstep1_eq : stepIr prog' sys st1 = stepIr prog sys st1 :=
                stepIr_eq_of_same_slot sys st1 rfl rfl hnone (by rw [hop1, hpc_eq, hop2])
              simp only [hpc_lt, ↓reduceIte] at hrel
              have hpres := hlive_step st1 st2 hv1 hv2 hfrEmp (by rw [hpc_eq]; exact hrel)
              simp only [runIrState, hstep1_eq]
              cases h1 : stepIr prog sys st1 with
              | halt c1 vm1 =>
                cases h2 : stepIr prog sys st2 with
                | halt c2 vm2 => simp only [h1, h2] at hpres; exact hpres
                | cont _ | contFused2 _ => simp only [h1, h2] at hpres
              | cont _ =>
                cases h2 : stepIr prog sys st2 with
                | cont _ =>
                  exfalso
                  unfold stepIr at h2
                  split at h2
                  · cases h2
                  · split at h2
                    · cases h2
                    · simp [hop2] at h2
                | halt _ _ | contFused2 _ => simp only [h1, h2] at hpres
              | contFused2 _ =>
                cases h2 : stepIr prog sys st2 with
                | contFused2 _ =>
                  exfalso
                  unfold stepIr at h2
                  split at h2
                  · cases h2
                  · split at h2
                    · cases h2
                    · simp [hop2] at h2
                | halt _ _ | cont _ => simp only [h1, h2] at hpres
      apply hstrong fuel fuel { vm := st } { vm := st } (Nat.le_refl _)
      refine ⟨irStateValid_init st, irStateValid_init st, hwf, hwf, fun _ => hframes,
        fun f hf => by rw [hframes] at hf; simp at hf, ?_⟩
      by_cases hlt : st.pc < prog.ops.size
      · simp only [hlt, ↓reduceIte]
        cases hwm0 : wm[st.pc]! with
        | none => exact EqExcept.refl _ _
        | some w =>
          have hlead : leaders[st.pc]! = true := by
            rw [hentry]; exact (computeSafeLeaders_spec prog).2.1 (by rw [← hentry]; exact hlt)
          have hs0 := hslot st.pc (Nat.zero_le _) hlt
          unfold webSlotValidBool at hs0
          cases hwst : w.isStart with
          | true => simp only [hwst, ↓reduceIte]; exact EqExcept.refl _ _
          | false =>
            simp only [hwm0, hwst, Bool.false_eq_true, ↓reduceIte, hlead, Bool.not_true,
              Bool.and_false, Bool.false_and] at hs0
      · simp only [hlt, ↓reduceIte]; exact EqExcept.refl _ _
    · simp only [hval, Bool.false_eq_true, ↓reduceIte]; exact OutcomeObsEq.refl _

/-! ## Section 4: Pass 2 — `O(N)` Dead-NOP Spill Caching (`cacheSpillsInNops`) -/

/-- Scan ahead up to `16` slots from `pc + 1` to check whether a spilled register `rSrc` is
    clobbered before a stack reload, and return a dead register `rFree` (`maskDead la[pc]! rFree`)
    that stays unmentioned until the reload. -/
def findNopCacheTarget (ops : Array (Option IrOp)) (la : Array RegMask)
    (pc : Nat) (spilledMask : RegMask) : Option (Reg × Reg) :=
  let rec pickClob (clobbered : RegMask) : Nat → Option Reg
    | 0 => none
    | j + 1 =>
      let r : Reg := UInt8.ofNat (10 - (j + 1))
      if (clobbered &&& regMaskBit r) != 0#16 then some r else pickClob clobbered j
  let rec scanClobber (rem k : Nat) (clobbered : RegMask) (writtenRegs : RegMask) : Option (Reg × RegMask) :=
    match rem with
    | 0 => none
    | rem' + 1 =>
      if k ≥ ops.size then none
      else
        match ops[k]! with
        | none => none
        | some op =>
          match op with
          | .sbpf (.ldx .b8 _ base _) | .fastMemLoad .b8 _ base _ | .checkedWindow _ _ _ _ (.load .b8 _ base _) =>
            if base == 10 then
              match pickClob clobbered 10 with
              | some rSrc => some (rSrc, writtenRegs)
              | none => scanClobber rem' (k + 1) clobbered writtenRegs
            else scanClobber rem' (k + 1) clobbered (writtenRegs ||| opDefMask op)
          | .fastStackLoad .b8 _ _ =>
            match pickClob clobbered 10 with
            | some rSrc => some (rSrc, writtenRegs)
            | none => scanClobber rem' (k + 1) clobbered writtenRegs
          | .sbpf (.alu64Imm _ dst _) | .sbpf (.alu64Reg _ dst _)
          | .sbpf (.alu32Imm _ dst _) | .sbpf (.alu32Reg _ dst _)
          | .sbpf (.endian _ dst) | .sbpf (.lddw dst _) =>
            if dst == 10 then none
            else
              let bit := regMaskBit dst
              let clob' := if (spilledMask &&& bit) != 0#16 then clobbered ||| bit else clobbered
              scanClobber rem' (k + 1) clob' (writtenRegs ||| bit)
          | .sbpf (.callImm _) | .sbpf (.callSyscall _) | .sbpf (.callReg _) | .sbpf .exit
          | .frameBump _ _ _ _ => none
          | _ => scanClobber rem' (k + 1) clobbered writtenRegs
  match scanClobber 16 (pc + 1) 0#16 0#16 with
  | none => none
  | some (rSrc, writtenRegs) =>
    -- Find a register `rFree ∈ {0..9}` that is dead in `la[pc]!` and not written before reload
    let rec pickFree : Nat → Option Reg
      | 0 => none
      | j + 1 =>
        let r : Reg := UInt8.ofNat (10 - (j + 1))
        if r != rSrc && maskDead la[pc]! r &&
           ((spilledMask &&& regMaskBit r) == 0#16) && ((writtenRegs &&& regMaskBit r) == 0#16) then
          some r
        else pickFree j
    match pickFree 10 with
    | some rFree => some (rFree, rSrc)
    | none => none

/-- Single-slot step of `cacheSpillsInNopsLoop`, cleanly factored for fast kernel elaboration. -/
def cacheSpillNopStep (ops : Array (Option IrOp)) (la : Array RegMask) (leaders : Array Bool)
    (pc : Nat) (spilledMask : RegMask) : Option IrOp × RegMask :=
  let spilled := if leaders[pc]! then 0#16 else spilledMask
  let slot := ops[pc]!
  match slot with
  | some (.nop 1) =>
    if spilled != 0#16 then
      match findNopCacheTarget ops la pc spilled with
      | some (rFree, rSrc) =>
        if maskDead la[pc]! rFree then
          (some (.sbpf (.alu64Reg .mov rFree rSrc)), spilled &&& ~~~(regMaskBit rFree))
        else (slot, spilled)
      | none => (slot, spilled)
    else (slot, spilled)
  | some op =>
    let sp' :=
      match opStackStoreRegSrc op with
      | some src => spilled ||| regMaskBit src
      | none =>
        match op with
        | .sbpf (.alu64Imm _ dst _) | .sbpf (.alu64Reg _ dst _)
        | .sbpf (.alu32Imm _ dst _) | .sbpf (.alu32Reg _ dst _)
        | .sbpf (.endian _ dst) | .sbpf (.lddw dst _)
        | .sbpf (.ldx _ dst _ _) | .fastMemLoad _ dst _ _
        | .fastStackLoad _ dst _ | .checkedWindow _ _ _ _ (.load _ dst _ _) =>
          if dst == 10 then 0#16 else spilled &&& ~~~(regMaskBit dst)
        | .frameBump _ _ _ _ | .sbpf (.callImm _) | .sbpf (.callSyscall _)
        | .sbpf (.callReg _) | .sbpf .exit => 0#16
        | _ => spilled
    (slot, sp')
  | none => (none, 0#16)

/-- Strictly `O(N)` single-pass loop repurposing dead `.nop 1` slots into `mov rFree, rSrc`
    (exact 1 CU = 1 CU) to cache spilled registers across in-place clobbers. -/
def cacheSpillsInNopsLoop (ops : Array (Option IrOp)) (la : Array RegMask) (leaders : Array Bool) :
    Nat → Nat → RegMask → Array (Option IrOp) → Array (Option IrOp)
  | 0, _, _, acc => acc
  | rem + 1, pc, spilledMask, acc =>
    let (slot', spilled') := cacheSpillNopStep ops la leaders pc spilledMask
    cacheSpillsInNopsLoop ops la leaders rem (pc + 1) spilled' (acc.push slot')

/-- **Pass 2 (`cacheSpillsInNops`):**
    Repurposes dead `.nop 1` slots to cache spilled registers into dead scratch registers
    before in-place read-modify-write clobbers (exact 1 CU, zero added instructions). -/
def cacheSpillsInNops (prog : IrProg) : IrProg :=
  let la := liveRegsAfter prog
  let leaders := computeSafeLeaders prog
  let ops' := cacheSpillsInNopsLoop prog.ops la leaders prog.ops.size 0 0#16
                (Array.emptyWithCapacity prog.ops.size)
  { prog with ops := ops' }

/-- Count how many dead `.nop 1` slots were repurposed for spill caching. -/
def countNopSpillCaches (orig opt : IrProg) : Nat :=
  let n := min orig.ops.size opt.ops.size
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | rem + 1, i, acc =>
      let inc := match orig.ops[i]!, opt.ops[i]! with
        | some (.nop 1), some (.sbpf (.alu64Reg .mov _ _)) => 1
        | _, _ => 0
      go rem (i + 1) (acc + inc)
  go n 0 0

/-- Per-slot invariant connecting `cacheSpillsInNops prog` to `prog`. -/
private def NopCacheSlotRel (la : Array RegMask) (pc : Nat) (o1 o2 : Option IrOp) : Prop :=
  o1 = o2 ∨ (o2 = some (.nop 1) ∧ ∃ rFree rSrc : Reg,
    o1 = some (.sbpf (.alu64Reg .mov rFree rSrc)) ∧ maskDead la[pc]! rFree = true)

private theorem cacheSpillNopStep_rel (ops : Array (Option IrOp)) (la : Array RegMask)
    (leaders : Array Bool) (pc : Nat) (sp : RegMask) :
    NopCacheSlotRel la pc (cacheSpillNopStep ops la leaders pc sp).1 ops[pc]! := by
  unfold cacheSpillNopStep
  generalize (if leaders[pc]! then 0#16 else sp) = spilled
  cases hop : ops[pc]! with
  | none => exact Or.inl rfl
  | some op =>
    cases op with
    | nop cost =>
      cases cost with
      | zero => exact Or.inl rfl
      | succ c =>
        cases c with
        | zero =>
          dsimp only
          by_cases hne : (spilled != 0#16) = true
          · simp only [hne, ↓reduceIte]
            cases findNopCacheTarget ops la pc spilled with
            | none => exact Or.inl rfl
            | some p =>
              rcases p with ⟨rFree, rSrc⟩
              dsimp only
              by_cases hd : maskDead la[pc]! rFree = true
              · simp only [hd]; exact Or.inr ⟨rfl, rFree, rSrc, rfl, hd⟩
              · simp only [hd]; exact Or.inl rfl
          · simp only [hne]; exact Or.inl rfl
        | succ _ => exact Or.inl rfl
    | _ => exact Or.inl rfl

private theorem cacheSpillsInNopsLoop_spec (ops : Array (Option IrOp))
    (la : Array RegMask) (leaders : Array Bool) :
    ∀ (rem pc : Nat) (sp : RegMask) (acc : Array (Option IrOp)),
      pc + rem = ops.size → acc.size = pc →
      (∀ i, i < pc → NopCacheSlotRel la i acc[i]! ops[i]!) →
      let res := cacheSpillsInNopsLoop ops la leaders rem pc sp acc
      res.size = ops.size ∧ (∀ i, i < ops.size → NopCacheSlotRel la i res[i]! ops[i]!)
  | 0, pc, _, acc, hsum, hsz, hprev => by
    have hpc : pc = ops.size := by omega
    subst hpc; exact ⟨hsz, hprev⟩
  | rem + 1, pc, sp, acc, hsum, hsz, hprev => by
    unfold cacheSpillsInNopsLoop
    let step := cacheSpillNopStep ops la leaders pc sp
    apply cacheSpillsInNopsLoop_spec ops la leaders rem (pc + 1) step.2 (acc.push step.1)
      (by omega) (by rw [Array.size_push, hsz])
    intro i hi
    by_cases hlt : i < pc
    · have hi1 : i < acc.size := by omega
      have hi2 : i < (acc.push step.1).size := by rw [Array.size_push]; omega
      rw [getElem!_pos _ i hi2, Array.getElem_push_lt hi1, ← getElem!_pos acc i hi1]
      exact hprev i hlt
    · have heq : i = pc := by omega
      subst heq
      have hi2 : i < (acc.push step.1).size := by rw [Array.size_push, hsz]; omega
      rw [getElem!_pos _ i hi2]
      subst hsz
      rw [Array.getElem_push_eq]
      exact cacheSpillNopStep_rel ops la leaders acc.size sp

/-- **Universal Unconditional Soundness of Pass 2 (`cacheSpillsInNops_sound`):**
    Holds for ALL `prog`, ALL `sys`, ALL `fuel`, and ALL `st : VmState` (zero preconditions!). -/
theorem cacheSpillsInNops_sound (prog : IrProg) (sys : SyscallHandler)
    (fuel : Nat) (st : VmState) :
    OutcomeObsEq (runIrFuel (cacheSpillsInNops prog) sys fuel st) (runIrFuel prog sys fuel st) := by
  let lb := liveRegsBefore prog
  let la := liveRegsAfter prog
  let prog' := cacheSpillsInNops prog
  have hlive_spec := computeLiveness_spec prog
  have hlb_valid : LivenessValid prog lb := computeLiveness_valid prog
  have hloop := cacheSpillsInNopsLoop_spec prog.ops la (computeSafeLeaders prog)
    prog.ops.size 0 0#16 (Array.emptyWithCapacity prog.ops.size)
    (by omega) (by simp) (fun _ h => absurd h (Nat.not_lt_zero _))
  have hsz' : prog'.ops.size = prog.ops.size := hloop.1
  have hslots' : prog'.numSlots = prog.numSlots := rfl
  have hnone : ∀ p : Nat, prog'.ops[p]!.isNone = prog.ops[p]!.isNone := by
    intro p
    by_cases hp : p < prog.ops.size
    · rcases hloop.2 p hp with heq | ⟨h2, _, _, h1, _⟩
      · show prog'.ops[p]!.isNone = prog.ops[p]!.isNone
        change (cacheSpillsInNopsLoop prog.ops la (computeSafeLeaders prog) prog.ops.size 0 0#16
          (Array.emptyWithCapacity prog.ops.size))[p]!.isNone = prog.ops[p]!.isNone
        rw [heq]
      · change (cacheSpillsInNopsLoop prog.ops la (computeSafeLeaders prog) prog.ops.size 0 0#16
          (Array.emptyWithCapacity prog.ops.size))[p]!.isNone = prog.ops[p]!.isNone
        rw [h1, h2]; rfl
    · have hp' : ¬ p < prog'.ops.size := by omega
      rw [getElem!_neg prog'.ops p hp', getElem!_neg prog.ops p hp]
  have hstep : ∀ (st1 st2 : IrState), IrStateValid st1 → IrStateValid st2 →
      EqExcept (maskDead (liveBeforeAt lb st1.vm.pc)) st1.vm st2.vm →
      match stepIr prog' sys st1, stepIr prog sys st2 with
      | .halt c1 vm1, .halt c2 vm2 => OutcomeObsEq (.halt c1 vm1) (.halt c2 vm2)
      | .cont st1', .cont st2' => EqExcept (maskDead (liveBeforeAt lb st1'.vm.pc)) st1'.vm st2'.vm
      | .contFused2 st1', .contFused2 st2' => EqExcept (maskDead (liveBeforeAt lb st1'.vm.pc)) st1'.vm st2'.vm
      | _, _ => False := by
    intro st1 st2 hv1 hv2 heq
    by_cases hlt : st1.vm.pc < prog.ops.size
    · rcases hloop.2 st1.vm.pc hlt with hsame | ⟨hop2, rFree, rSrc, hop1, hdeadF⟩
      · have heqOp : prog'.ops[st1.vm.pc]! = prog.ops[st1.vm.pc]! := hsame
        rw [stepIr_eq_of_same_slot (prog1 := prog') (prog2 := prog) sys st1 rfl rfl hnone heqOp]
        exact stepIr_liveEq_preserve prog lb sys hlb_valid hv1 hv2 heq
      · have hpc_eq : st1.vm.pc = st2.vm.pc := heq.1
        have hcu_eq : st1.vm.cu = st2.vm.cu := heq.2.1
        by_cases hcu : st1.vm.cu ≤ 0
        · have hcu2 : st2.vm.cu ≤ 0 := by rw [← hcu_eq]; exact hcu
          simp only [stepIr, hcu, hcu2, ↓reduceIte]
          exact OutcomeObsEq.of_halt_ne_ok (by decide) heq
        · have hcu2 : ¬ (st2.vm.cu ≤ 0) := by rw [← hcu_eq]; exact hcu
          by_cases hpc_ge : st1.vm.pc ≥ prog.numSlots
          · have hpc1 : st1.vm.pc ≥ prog'.numSlots := by rw [hslots']; exact hpc_ge
            have hpc2 : st2.vm.pc ≥ prog.numSlots := by rw [← hpc_eq]; exact hpc_ge
            simp only [stepIr, hcu, hcu2, hpc1, hpc2, ↓reduceIte]
            exact OutcomeObsEq.of_halt_ne_ok (by decide)
              ⟨heq.1, by simp [heq.2.1], heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2.1, heq.2.2.2.2.2⟩
          · have hpc1 : ¬ (st1.vm.pc ≥ prog'.numSlots) := by rw [hslots']; exact hpc_ge
            have hpc2 : ¬ (st2.vm.pc ≥ prog.numSlots) := by rw [← hpc_eq]; exact hpc_ge
            have hop1' : prog'.ops[st1.vm.pc]! = some (.sbpf (.alu64Reg .mov rFree rSrc)) := hop1
            have hop2' : prog.ops[st2.vm.pc]! = some (.nop 1) := by rw [← hpc_eq]; exact hop2
            have h1_i64 : Int64.ofInt (1 : Nat) = (1 : Int64) := by decide
            simp only [stepIr, hcu, hcu2, hpc1, hpc2, hop1', hop2', ↓reduceIte,
              stepSbpfIr, evalAlu64, IrState.setReg, Insn.slots, h1_i64]
            have hsp := hlive_spec.2.2 st1.vm.pc hlt
            simp only [hop2, computeBeforeMask, opUseMask, opDefMask] at hsp
            have hnot0 : ~~~(0#16 : BitVec 16) = BitVec.allOnes 16 := by decide
            have hlb_eq : lb[st1.vm.pc]! = la[st1.vm.pc]! &&& allSbpfRegsMask := by
              rw [hsp.2, hnot0, BitVec.and_allOnes, BitVec.zero_or]
            have hsucc_sub : MaskSub (liveBeforeAt lb (st1.vm.pc + 1)) la[st1.vm.pc]! := by
              rw [hsp.1]
              exact liveBeforeAt_sub_afterMask prog.ops lb hlive_spec.1 st1.vm.pc
                (.nop 1) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
            have hsub_tot : MaskSub (liveBeforeAt lb (st1.vm.pc + 1)) (liveBeforeAt lb st1.vm.pc) := by
              have hlb_lt : st1.vm.pc < lb.size := by rw [hlive_spec.1]; exact hlt
              have hlb_at : liveBeforeAt lb st1.vm.pc = lb[st1.vm.pc]! := by
                simp [liveBeforeAt, hlb_lt]
              rw [hlb_at, hlb_eq]
              exact hsucc_sub.trans (MaskSub.and_allSbpf _)
            have hdNext : maskDead (liveBeforeAt lb (st1.vm.pc + 1)) rFree = true :=
              maskDead_of_maskSub hsucc_sub hdeadF
            have heq' := MaskSub.mono_eqExcept hsub_tot heq
            rw [← hpc_eq, ← hcu_eq]
            obtain ⟨_, _, hfr, hmem, hsz, hreg⟩ := heq'
            refine ⟨rfl, rfl, hfr, hmem, by simp [VmState.setReg, hsz], fun i hi hd => ?_⟩
            have hi1 : i < st1.vm.regs.size := by simpa [VmState.setReg] using hi
            have hne : i ≠ rFree.toNat := by
              intro heqi; subst heqi
              have hlt256 : rFree.toNat < 256 := rFree.toBitVec.isLt
              have hof : UInt8.ofNat rFree.toNat = rFree := by apply UInt8.eq_of_toBitVec_eq; simp
              have hf := hd hlt256
              rw [hof, hdNext] at hf; cases hf
            simp only [VmState.setReg]
            rw [getElem_bang_set_bang_ne st1.vm.regs rFree.toNat i _ hne]
            exact hreg i hi1 hd
    · have hop1 : prog'.ops[st1.vm.pc]! = none := getElem!_neg prog'.ops st1.vm.pc (by omega)
      have hop2 : prog.ops[st1.vm.pc]! = none := getElem!_neg prog.ops st1.vm.pc hlt
      rw [stepIr_eq_of_same_slot (prog1 := prog') (prog2 := prog) sys st1 rfl rfl hnone (by rw [hop1, hop2])]
      exact stepIr_liveEq_preserve prog lb sys hlb_valid hv1 hv2 heq
  have hstrong : ∀ (bound f : Nat) (st1 st2 : IrState),
      f ≤ bound → IrStateValid st1 → IrStateValid st2 →
      EqExcept (maskDead (liveBeforeAt lb st1.vm.pc)) st1.vm st2.vm →
      OutcomeObsEq (runIrState prog' sys f st1) (runIrState prog sys f st2) := by
    intro bound
    induction bound with
    | zero =>
      intro f st1 st2 hle _ _ heq
      have hf0 : f = 0 := by omega
      subst hf0; exact OutcomeObsEq.of_halt_ne_ok (by decide) heq
    | succ b ih =>
      intro f st1 st2 hle hv1 hv2 heq
      cases f with
      | zero => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq
      | succ n =>
        simp only [runIrState]
        have hs := hstep st1 st2 hv1 hv2 heq
        cases h1 : stepIr prog' sys st1 with
        | halt c1 vm1 =>
          cases h2 : stepIr prog sys st2 with
          | halt c2 vm2 => simp only [h1, h2] at hs; exact hs
          | cont _ | contFused2 _ => simp only [h1, h2] at hs
        | cont st1' =>
          cases h2 : stepIr prog sys st2 with
          | cont st2' =>
            simp only [h1, h2] at hs
            exact ih n st1' st2' (by omega)
              ((stepIr_preserves_valid prog' sys hv1).1 h1)
              ((stepIr_preserves_valid prog sys hv2).1 h2) hs
          | halt _ _ | contFused2 _ => simp only [h1, h2] at hs
        | contFused2 st1' =>
          cases h2 : stepIr prog sys st2 with
          | contFused2 st2' =>
            simp only [h1, h2] at hs
            cases n with
            | zero =>
              have h0 : EqExcept (maskDead (liveBeforeAt lb st1.vm.pc))
                  { st1.vm with cu := st1.vm.cu - 1, pc := st1.vm.pc + 1 }
                  { st2.vm with cu := st2.vm.cu - 1, pc := st2.vm.pc + 1 } := by
                obtain ⟨a1, a2, a3, a4, a5, a6⟩ := heq
                exact ⟨by dsimp only; rw [a1], by dsimp only; rw [a2], a3, a4, a5, a6⟩
              exact OutcomeObsEq.of_halt_ne_ok (by decide) h0
            | succ m =>
              exact ih m st1' st2' (by omega)
                ((stepIr_preserves_valid prog' sys hv1).2 h1)
                ((stepIr_preserves_valid prog sys hv2).2 h2) hs
          | halt _ _ | cont _ => simp only [h1, h2] at hs
  exact hstrong fuel fuel { vm := st } { vm := st } (Nat.le_refl _)
    (irStateValid_init st) (irStateValid_init st) (EqExcept.refl _ _)

/-! ## Section 5: Pass 3 — `O(N)` Verified EBB Stack Store-to-Load Spill Forwarding & Redundant-Spill Elimination (`forwardStackSpills`) -/

/-! ### 5.1 Pure-Kernel `RegMask` & Sub-Word Width-Mask Arithmetic Helpers -/

/-- Single-bit mask restricted to general-purpose sBPF registers `r0..r9` (excludes `r10`). -/
@[inline] def regBit10 (r : Reg) : RegMask :=
  if r.toNat < 10 then regMaskBit r else 0#16

/-- `O(1)` membership test: whether register `r` is set in `m`. -/
@[inline] def maskHasReg (m : RegMask) (r : Reg) : Bool :=
  (m &&& regMaskBit r) != 0#16

/-- Deterministic `O(1)` scan picking the lowest set register `r ∈ {0..9}` in `m`. -/
def findFirstSetRegAux (m : RegMask) : Nat → Option Reg
  | 0 => none
  | j + 1 =>
    let r : Reg := UInt8.ofNat (10 - (j + 1))
    if maskHasReg m r then some r else findFirstSetRegAux m j

@[inline] def findFirstSetReg (m : RegMask) : Option Reg :=
  findFirstSetRegAux m 10

private theorem findFirstSetRegAux_spec (m : RegMask) :
    ∀ (j : Nat) (r : Reg), findFirstSetRegAux m j = some r → maskHasReg m r = true
  | 0, _, h => by simp [findFirstSetRegAux] at h
  | j + 1, r, h => by
    unfold findFirstSetRegAux at h
    dsimp only at h
    split at h
    · rename_i hm; injection h with h; subst h; exact hm
    · exact findFirstSetRegAux_spec m j r h

theorem findFirstSetReg_spec (m : RegMask) {r : Reg} (h : findFirstSetReg m = some r) :
    maskHasReg m r = true :=
  findFirstSetRegAux_spec m 10 r h

private theorem maskHasReg_iff (m : RegMask) (r : Reg) :
    maskHasReg m r = true ↔ r.toNat < 11 ∧ m.getLsbD r.toNat = true := by
  unfold maskHasReg regMaskBit
  by_cases hr : r.toNat < 11
  · simp only [hr, ↓reduceIte, bne_iff_ne, ne_eq, true_and]
    rw [bv16_and_one_shift_eq_zero_iff m (by omega)]
    cases m.getLsbD r.toNat <;> simp
  · simp [hr]

private theorem maskHasReg_zero (r : Reg) : maskHasReg 0#16 r = false := by
  unfold maskHasReg; simp

private theorem maskHasReg_or (m1 m2 : RegMask) (r : Reg) :
    maskHasReg (m1 ||| m2) r = (maskHasReg m1 r || maskHasReg m2 r) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, maskHasReg_iff, BitVec.getLsbD_or]
  constructor
  · rintro ⟨hr, h1 | h2⟩
    · exact Or.inl ⟨hr, h1⟩
    · exact Or.inr ⟨hr, h2⟩
  · rintro (⟨hr, h1⟩ | ⟨hr, h2⟩)
    · exact ⟨hr, Or.inl h1⟩
    · exact ⟨hr, Or.inr h2⟩

private theorem maskHasReg_clear_iff (m : RegMask) (dst r : Reg) :
    maskHasReg (m &&& ~~~(regMaskBit dst)) r = true ↔ maskHasReg m r = true ∧ r ≠ dst := by
  rw [maskHasReg_iff, maskHasReg_iff]
  constructor
  · rintro ⟨hr, hbit⟩
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, Bool.and_eq_true, Bool.not_eq_true'] at hbit
    refine ⟨⟨hr, hbit.1⟩, ?_⟩
    intro heq; subst heq
    have h1 : (regMaskBit r).getLsbD r.toNat = true := by
      unfold regMaskBit
      simp only [hr, ↓reduceIte, BitVec.getLsbD_shiftLeft, show r.toNat < 16 by omega,
        decide_true, Bool.true_and, Nat.lt_irrefl, decide_false, Bool.not_false,
        Nat.sub_self, BitVec.getLsbD_ofNat, show Nat.testBit 1 0 = true by decide]
      decide
    have h2 := hbit.2.2
    rw [h1] at h2; cases h2
  · rintro ⟨⟨hr, hm⟩, hne⟩
    refine ⟨hr, ?_⟩
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hm, show r.toNat < 16 by omega,
      decide_true, Bool.true_and, Bool.not_eq_true']
    unfold regMaskBit
    by_cases hd : dst.toNat < 11
    · simp only [hd, ↓reduceIte, BitVec.getLsbD_shiftLeft, show r.toNat < 16 by omega,
        decide_true, Bool.true_and]
      have hneNat : r.toNat ≠ dst.toNat :=
        fun h => hne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
      by_cases hlt : r.toNat < dst.toNat
      · simp [hlt]
      · simp only [hlt, decide_false, Bool.not_false, Bool.true_and, BitVec.getLsbD_ofNat]
        have hpos : r.toNat - dst.toNat ≠ 0 := by omega
        cases hsub : r.toNat - dst.toNat with
        | zero => exact absurd hsub hpos
        | succ k =>
          simp only [Nat.testBit, Nat.shiftRight_succ]
          have h2 : (1 >>> k) / 2 = 0 := by
            rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
            exact Nat.div_eq_of_lt (by have := Nat.one_le_two_pow (n := k); omega)
          simp [h2]
    · simp [hd]

private theorem maskHasReg_regBit10_iff (src r : Reg) :
    maskHasReg (regBit10 src) r = true ↔ src.toNat < 10 ∧ r = src := by
  rw [maskHasReg_iff]
  unfold regBit10
  by_cases hs : src.toNat < 10
  · simp only [hs, ↓reduceIte, true_and]
    unfold regMaskBit
    simp only [show src.toNat < 11 by omega, ↓reduceIte]
    constructor
    · rintro ⟨hr, hbit⟩
      simp only [BitVec.getLsbD_shiftLeft, show r.toNat < 16 by omega,
        decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, BitVec.getLsbD_ofNat] at hbit
      have hge : src.toNat ≤ r.toNat := by omega
      have hsub0 : r.toNat - src.toNat = 0 := by
        cases hsub : r.toNat - src.toNat with
        | zero => rfl
        | succ k =>
          have htb := hbit.2
          rw [hsub] at htb
          simp only [Nat.testBit, Nat.shiftRight_succ] at htb
          have h2 : (1 >>> k) / 2 = 0 := by
            rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
            exact Nat.div_eq_of_lt (by have := Nat.one_le_two_pow (n := k); omega)
          simp [h2] at htb
      have hnat : r.toNat = src.toNat := by omega
      exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat)
    · intro heq; subst heq
      refine ⟨by omega, ?_⟩
      simp [show r.toNat < 16 by omega]
  · simp [hs]

private theorem sext32To64_ofNat_small (n : Nat) (hn : n < 2147483648) :
    sext32To64 (Int32.ofInt n) = UInt64.ofNat n := by
  unfold sext32To64
  have hi32 : (Int32.ofInt (n : Int)).toInt = (n : Int) := by
    rw [Int32.toInt_ofInt]
    unfold Int.bmod
    have hsz : (Int32.size : Nat) = 4294967296 := rfl
    rw [hsz]
    have hmod : (n : Int) % ((4294967296 : Nat) : Int) = (n : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    simp only [hmod]
    split <;> omega
  rw [hi32]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (Int64.ofInt (Int.ofNat n)).toBitVec.toNat = (UInt64.ofNat n).toBitVec.toNat
  simp [Int64.toBitVec_ofInt, BitVec.toNat_ofNat]

private theorem sext32To64_mask16 (x : UInt64) :
    sext32To64 (Int32.ofInt (x &&& 0xFFFF).toNat) = x &&& 0xFFFF := by
  have hlt : (x &&& 0xFFFF).toNat < 2147483648 := by
    have h1 : (x &&& 0xFFFF).toNat ≤ (0xFFFF : UInt64).toNat := by
      change (x.toBitVec &&& (0xFFFF : UInt64).toBitVec).toNat ≤ (0xFFFF : UInt64).toNat
      exact Nat.and_le_right
    have h2 : (0xFFFF : UInt64).toNat = 65535 := by decide
    omega
  rw [sext32To64_ofNat_small _ hlt]
  exact UInt64.ofNat_toNat

private theorem sext32To64_mask8 (x : UInt64) :
    sext32To64 (Int32.ofInt (x &&& 0xFF).toNat) = x &&& 0xFF := by
  have hlt : (x &&& 0xFF).toNat < 2147483648 := by
    have h1 : (x &&& 0xFF).toNat ≤ (0xFF : UInt64).toNat := by
      change (x.toBitVec &&& (0xFF : UInt64).toBitVec).toNat ≤ (0xFF : UInt64).toNat
      exact Nat.and_le_right
    have h2 : (0xFF : UInt64).toNat = 255 := by decide
    omega
  rw [sext32To64_ofNat_small _ hlt]
  exact UInt64.ofNat_toNat

private theorem u64_toUInt32_toUInt64_eq_mask (x : UInt64) :
    x.toUInt32.toUInt64 = x &&& 0xFFFFFFFF := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [u32_toUInt64_getLsbD, UInt64.toBitVec_and, BitVec.getLsbD_and, mask_ffffffff_getLsbD i hi]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.true_and, Bool.and_true]
    change (BitVec.setWidth 32 x.toBitVec).getLsbD i = x.toBitVec.getLsbD i
    simp [h32]
  · simp [h32]

private theorem u32_or_zero (x : UInt32) : x ||| 0 = x := by
  apply UInt32.eq_of_toBitVec_eq
  exact BitVec.or_zero

private theorem getReg_with_cu (vm : VmState) (c : Int64) (r : Reg) :
    ({ vm with cu := c } : VmState).getReg r = vm.getReg r := rfl

private theorem sext32To64_zero : sext32To64 0 = 0 := by decide
private theorem sext32To64_0xFF : sext32To64 0xFF = 0xFF := by decide
private theorem sext32To64_0xFFFF : sext32To64 0xFFFF = 0xFFFF := by decide

/-! ### 5.2 Stack-Slot Abstract State (`SlotEntry`, `SlotCache`) & `O(1)` Transfer Operations -/

/-- Cached contents of one stack slot `[r10 + off .. r10 + off + width.bytes)`. -/
structure SlotEntry where
  off       : Int16
  width     : MemWidth
  /-- Registers `r ∈ {0..9}` holding the exact 64-bit load result `v` of `[r10 + off, width)`. -/
  exactRegs : RegMask
  /-- Registers `r ∈ {0..9}` whose masked value `maskWidth width (vm.getReg r)` equals `v`. -/
  rawRegs   : RegMask
  /-- Known immediate `imm` such that `maskWidth width (sext32To64 imm) = v`. -/
  immVal    : Option Int32
  /-- True iff `(width, r10 + sextInt64 off.toInt)` is known writable (from a prior store). -/
  writable  : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Bounded list of tracked stack slots (length ≤ `maxTrackedSlots = 16`, guaranteeing `O(1)` ops). -/
abbrev SlotCache := List SlotEntry
abbrev maxTrackedSlots : Nat := 16

def findSlot (off : Int16) (w : MemWidth) : SlotCache → Option SlotEntry
  | [] => none
  | e :: rest => if e.off == off && e.width == w then some e else findSlot off w rest

private theorem findSlot_spec (off : Int16) (w : MemWidth) :
    ∀ (c : SlotCache) (e : SlotEntry), findSlot off w c = some e →
      e ∈ c ∧ e.off = off ∧ e.width = w
  | [], _, h => by simp [findSlot] at h
  | x :: rest, e, h => by
    unfold findSlot at h
    split at h
    · rename_i hcond
      injection h with h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hweq : x.width = w := by
        generalize x.width = w1 at hcond ⊢
        cases w1 <;> cases w <;> first | rfl | exact absurd hcond.2 (by decide)
      exact ⟨List.mem_cons_self .., hcond.1, hweq⟩
    · obtain ⟨hm, ho, hw⟩ := findSlot_spec off w rest e h
      exact ⟨List.mem_cons_of_mem _ hm, ho, hw⟩

@[inline] def insertSlot (e : SlotEntry) (cache : SlotCache) : SlotCache :=
  (e :: cache).take maxTrackedSlots

private theorem mem_insertSlot {e x : SlotEntry} {cache : SlotCache}
    (h : x ∈ insertSlot e cache) : x = e ∨ x ∈ cache := by
  have h1 := List.mem_of_mem_take h
  exact List.mem_cons.mp h1

/-- Invalidate any register alias referencing `r` (or clear the whole cache when `r == 10`). -/
def killRegCache (r : Reg) (cache : SlotCache) : SlotCache :=
  if r == 10 then []
  else
    let mask := ~~~(regMaskBit r)
    cache.map fun e => { e with exactRegs := e.exactRegs &&& mask, rawRegs := e.rawRegs &&& mask }

/-- Propagate register aliases across `alu64Reg .mov dst src`. -/
def copyRegCache (dst src : Reg) (cache : SlotCache) : SlotCache :=
  if dst == 10 then []
  else if dst == src then cache
  else
    let clearDst := ~~~(regMaskBit dst)
    let addDst := regBit10 dst
    cache.map fun e =>
      let ex0 := e.exactRegs &&& clearDst
      let rw0 := e.rawRegs &&& clearDst
      let ex' := if maskHasReg e.exactRegs src then ex0 ||| addDst else ex0
      let rw' := if maskHasReg e.rawRegs src then rw0 ||| addDst else rw0
      { e with exactRegs := ex', rawRegs := rw' }

/-- Record a successful stack load `dst := [r10 + off, w)`. -/
def recordLoadCache (w : MemWidth) (dst : Reg) (off : Int16) (cache : SlotCache) : SlotCache :=
  if dst == 10 then []
  else
    let c1 := killRegCache dst cache
    let bit := regBit10 dst
    match findSlot off w c1 with
    | some old =>
      let updated : SlotEntry := {
        off := off
        width := w
        exactRegs := old.exactRegs ||| bit
        rawRegs := old.rawRegs ||| bit
        immVal := old.immVal
        writable := old.writable
      }
      insertSlot updated (c1.filter fun e => !(e.off == off && e.width == w))
    | none =>
      insertSlot { off := off, width := w, exactRegs := bit, rawRegs := bit, immVal := none, writable := false } c1

/-- Record a successful register stack store `[r10 + off, w) := src`. -/
def recordStoreRegCache (w : MemWidth) (src : Reg) (off : Int16) (cache : SlotCache) : SlotCache :=
  let kept := cache.filter fun e => slotDisjoint e.off e.width off w
  let bit := regBit10 src
  let entry : SlotEntry := {
    off := off
    width := w
    exactRegs := if w == .b8 then bit else 0#16
    rawRegs := bit
    immVal := none
    writable := true
  }
  insertSlot entry kept

/-- Record a successful immediate stack store `[r10 + off, w) := imm`. -/
def recordStoreImmCache (w : MemWidth) (off : Int16) (imm : Int32) (cache : SlotCache) : SlotCache :=
  let kept := cache.filter fun e => slotDisjoint e.off e.width off w
  let entry : SlotEntry := {
    off := off
    width := w
    exactRegs := 0#16
    rawRegs := 0#16
    immVal := some imm
    writable := true
  }
  insertSlot entry kept

/-- Abstract transfer function of `IrOp` on the bounded stack-slot cache (`O(1)` per op). -/
def transferSlotCache (op : IrOp) (cache : SlotCache) : SlotCache :=
  match op with
  | .sbpf insn =>
    match insn with
    | .alu64Reg .mov dst src => copyRegCache dst src cache
    | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
    | .endian _ dst | .lddw dst _ => killRegCache dst cache
    | .ldx w dst base off =>
      if base == 10 then recordLoadCache w dst off cache else killRegCache dst cache
    | .stx w base src off =>
      if base == 10 then recordStoreRegCache w src off cache else []
    | .stImm w base off imm =>
      if base == 10 then recordStoreImmCache w off imm cache else []
    | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _
    | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _ => cache
    | .callImm _ | .callSyscall _ | .callReg _ | .exit => []
  | .nop _ | .fusedCmpBranch _ _ => cache
  | .checkedWindow _ _ _ _ body =>
    match body with
    | .load w dst base off =>
      if base == 10 then recordLoadCache w dst off cache else killRegCache dst cache
    | .storeReg w base src off =>
      if base == 10 then recordStoreRegCache w src off cache else []
    | .storeImm w base off imm =>
      if base == 10 then recordStoreImmCache w off imm cache else []
  | .fastMemLoad w dst base off =>
    if base == 10 then recordLoadCache w dst off cache else killRegCache dst cache
  | .fastMemStoreReg w base src off =>
    if base == 10 then recordStoreRegCache w src off cache else []
  | .fastMemStoreImm w base off imm =>
    if base == 10 then recordStoreImmCache w off imm cache else []
  | .frameBump _ _ _ _ => []
  | .fastStackLoad w dst off => recordLoadCache w dst off cache
  | .fastStackStoreReg w src off => recordStoreRegCache w src off cache
  | .fastStackStoreImm w off imm => recordStoreImmCache w off imm cache

/-! ### 5.3 Per-Instruction Spill-Forwarding & Redundant-Spill Rewrite Rules -/

/-- Forward a stack load `dst := [r10 + off, w)` using cached slot entry when available. -/
def forwardStackLoadOp (ver : Version) (cache : SlotCache) (w : MemWidth) (dst : Reg) (off : Int16)
    (orig : IrOp) : IrOp :=
  match findSlot off w cache with
  | none => orig
  | some e =>
    if maskHasReg e.exactRegs dst then
      .nop 1
    else
      match findFirstSetReg e.exactRegs with
      | some src => .sbpf (.alu64Reg .mov dst src)
      | none =>
        match e.immVal with
        | some imm =>
          match w with
          | .b8 => .sbpf (.alu64Imm .mov dst imm)
          | .b4 => .sbpf (.alu32Imm .mov dst imm)
          | .b2 => .sbpf (.alu64Imm .mov dst (Int32.ofInt (sext32To64 imm &&& 0xFFFF).toNat))
          | .b1 => .sbpf (.alu64Imm .mov dst (Int32.ofInt (sext32To64 imm &&& 0xFF).toNat))
        | none =>
          match w with
          | .b4 =>
            if !ver.explicitSignExt then
              match findFirstSetReg e.rawRegs with
              | some src => .sbpf (.alu32Reg .mov dst src)
              | none => orig
            else if maskHasReg e.rawRegs dst then
              .sbpf (.alu32Imm .or dst 0)
            else orig
          | .b2 =>
            if maskHasReg e.rawRegs dst then .sbpf (.alu64Imm .and dst 0xFFFF) else orig
          | .b1 =>
            if maskHasReg e.rawRegs dst then .sbpf (.alu64Imm .and dst 0xFF) else orig
          | .b8 => orig

/-- Eliminate a redundant same-value register stack store `[r10 + off, w) := src` to `.nop 1`. -/
def elimRedundantStoreRegOp (cache : SlotCache) (w : MemWidth) (src : Reg) (off : Int16)
    (orig : IrOp) : IrOp :=
  match findSlot off w cache with
  | some e => if e.writable && maskHasReg e.rawRegs src then .nop 1 else orig
  | none => orig

/-- Eliminate a redundant same-value immediate stack store `[r10 + off, w) := imm` to `.nop 1`. -/
def elimRedundantStoreImmOp (cache : SlotCache) (w : MemWidth) (off : Int16) (imm : Int32)
    (orig : IrOp) : IrOp :=
  match findSlot off w cache with
  | some e =>
    match e.immVal with
    | some imm0 =>
      if e.writable && (maskWidth w (sext32To64 imm0) == maskWidth w (sext32To64 imm)) then .nop 1
      else orig
    | none => orig
  | none => orig

/-- Single-instruction spill-forwarding and idempotent-store elimination rewrite. -/
def rewriteSpillOp (ver : Version) (cache : SlotCache) (op : IrOp) : IrOp :=
  match op with
  | .sbpf (.ldx w dst base off) =>
    if base == 10 then forwardStackLoadOp ver cache w dst off op else op
  | .fastStackLoad w dst off => forwardStackLoadOp ver cache w dst off op
  | .fastMemLoad w dst base off =>
    if base == 10 then forwardStackLoadOp ver cache w dst off op else op
  | .checkedWindow _ _ _ _ (.load w dst base off) =>
    if base == 10 then forwardStackLoadOp ver cache w dst off op else op
  | .sbpf (.stx w base src off) =>
    if base == 10 then elimRedundantStoreRegOp cache w src off op else op
  | .fastStackStoreReg w src off => elimRedundantStoreRegOp cache w src off op
  | .fastMemStoreReg w base src off =>
    if base == 10 then elimRedundantStoreRegOp cache w src off op else op
  | .checkedWindow _ _ _ _ (.storeReg w base src off) =>
    if base == 10 then elimRedundantStoreRegOp cache w src off op else op
  | .sbpf (.stImm w base off imm) =>
    if base == 10 then elimRedundantStoreImmOp cache w off imm op else op
  | .fastStackStoreImm w off imm => elimRedundantStoreImmOp cache w off imm op
  | .fastMemStoreImm w base off imm =>
    if base == 10 then elimRedundantStoreImmOp cache w off imm op else op
  | .checkedWindow _ _ _ _ (.storeImm w base off imm) =>
    if base == 10 then elimRedundantStoreImmOp cache w off imm op else op
  | _ => op

/-! ### 5.4 Strictly `O(N)` Single-Pass EBB Spill-Forwarding Driver (`forwardStackSpills`) -/

def forwardStackSpillsLoop (ver : Version) (ops : Array (Option IrOp)) (preds : Array PredKind) :
    Nat → Nat → Array SlotCache → Array (Option IrOp) → Array (Option IrOp)
  | 0, _, _, acc => acc
  | rem + 1, pc, outCaches, acc =>
    let inCache : SlotCache :=
      match preds[pc]! with
      | .single src => if src < pc then outCaches[src]! else []
      | .none | .multi => []
    let (slot', outCache) :=
      match ops[pc]! with
      | none => (none, [])
      | some op => (some (rewriteSpillOp ver inCache op), transferSlotCache op inCache)
    forwardStackSpillsLoop ver ops preds rem (pc + 1) (outCaches.push outCache) (acc.push slot')

/-- **Pass 3 (`forwardStackSpills`):**
    Strictly `O(N)` single-pass Extended-Basic-Block stack store-to-load spill forwarding
    and redundant same-value stack store elimination across all 4 `MemWidth`s (`.b1/.b2/.b4/.b8`)
    and across single-predecessor forward guard branches. -/
def forwardStackSpills (prog : IrProg) : IrProg :=
  if progHasCallReg prog then prog
  else
    let reach := computeReachable prog
    let preds := computeEbbPreds prog reach
    let n := prog.ops.size
    let ops' := forwardStackSpillsLoop prog.version prog.ops preds n 0
                  (Array.emptyWithCapacity n) (Array.emptyWithCapacity n)
    { prog with ops := ops' }

/-! ### 5.5 Semantic Invariant & Universal Exact Soundness (`forwardStackSpills_sound`) -/

/-- Exact concrete meaning of one cached stack slot entry against `vm : VmState`. -/
def SlotEntryHolds (vm : VmState) (e : SlotEntry) : Prop :=
  ∃ v : UInt64,
    vm.mem.load e.width (vm.getReg 10 + sextInt64 e.off.toInt) = some v ∧
    (∀ r : Reg, maskHasReg e.exactRegs r = true → vm.getReg r = v) ∧
    (∀ r : Reg, maskHasReg e.rawRegs r = true → maskWidth e.width (vm.getReg r) = v) ∧
    (∀ imm : Int32, e.immVal = some imm → maskWidth e.width (sext32To64 imm) = v) ∧
    (e.writable = true → ∃ m0, vm.mem.store e.width (vm.getReg 10 + sextInt64 e.off.toInt) 0 = some m0)

/-- Concrete meaning of the bounded `SlotCache`. -/
def SlotCacheHolds (vm : VmState) (cache : SlotCache) : Prop :=
  ∀ e ∈ cache, SlotEntryHolds vm e

private theorem slotEntryHolds_with_cu_pc {vm : VmState} {e : SlotEntry}
    (h : SlotEntryHolds vm e) (cu' : Int64) (pc' : Nat) :
    SlotEntryHolds { vm with cu := cu', pc := pc' } e := h

private theorem slotCacheHolds_with_cu_pc {vm : VmState} {c : SlotCache}
    (h : SlotCacheHolds vm c) (cu' : Int64) (pc' : Nat) :
    SlotCacheHolds { vm with cu := cu', pc := pc' } c := h

private theorem vmState_getReg_setReg_self_of_wf {vm : VmState} (hwf : RegsWf vm)
    {r : Reg} (hr : r.toNat < 10) (v : UInt64) :
    (vm.setReg r v).getReg r = v := by
  unfold VmState.getReg VmState.setReg
  have hlt : r.toNat < vm.regs.size := by unfold RegsWf at hwf; omega
  exact getElem_bang_set_bang_self vm.regs r.toNat v hlt

private theorem slotCacheHolds_killRegCache {vm : VmState} {c : SlotCache}
    (h : SlotCacheHolds vm c) (dst : Reg) (val : UInt64) (cu' : Int64) (pc' : Nat) :
    SlotCacheHolds { vm.setReg dst val with cu := cu', pc := pc' } (killRegCache dst c) := by
  unfold killRegCache
  by_cases h10 : (dst == 10) = true
  · simp only [h10, ↓reduceIte]; intro e he; cases he
  · simp only [h10, Bool.false_eq_true, ↓reduceIte]
    have hne10 : (10 : Reg) ≠ dst := fun heq => h10 (beq_iff_eq.mpr heq.symm)
    intro e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    obtain ⟨v, hload, hex, hraw, himm, hwr⟩ := h e he
    refine ⟨v, ?_, ?_, ?_, himm, ?_⟩
    · change vm.mem.load e.width ((vm.setReg dst val).getReg 10 + sextInt64 e.off.toInt) = some v
      rw [vmState_getReg_setReg_ne vm dst 10 val hne10]; exact hload
    · intro r hr
      obtain ⟨hr0, hne⟩ := (maskHasReg_clear_iff e.exactRegs dst r).mp hr
      change (vm.setReg dst val).getReg r = v
      rw [vmState_getReg_setReg_ne vm dst r val hne]; exact hex r hr0
    · intro r hr
      obtain ⟨hr0, hne⟩ := (maskHasReg_clear_iff e.rawRegs dst r).mp hr
      change maskWidth e.width ((vm.setReg dst val).getReg r) = v
      rw [vmState_getReg_setReg_ne vm dst r val hne]; exact hraw r hr0
    · intro hw
      change ∃ m0, vm.mem.store e.width ((vm.setReg dst val).getReg 10 + sextInt64 e.off.toInt) 0 = some m0
      rw [vmState_getReg_setReg_ne vm dst 10 val hne10]; exact hwr hw

private theorem slotCacheHolds_copyRegCache {vm : VmState} {c : SlotCache}
    (hwf : RegsWf vm) (h : SlotCacheHolds vm c) (dst src : Reg) (cu' : Int64) (pc' : Nat) :
    SlotCacheHolds { vm.setReg dst (vm.getReg src) with cu := cu', pc := pc' } (copyRegCache dst src c) := by
  unfold copyRegCache
  by_cases h10 : (dst == 10) = true
  · simp only [h10, ↓reduceIte]; intro e he; cases he
  · simp only [h10, Bool.false_eq_true, ↓reduceIte]
    have hne10 : (10 : Reg) ≠ dst := fun heq => h10 (beq_iff_eq.mpr heq.symm)
    by_cases hself : (dst == src) = true
    · simp only [hself, ↓reduceIte]
      have heq : dst = src := beq_iff_eq.mp hself
      subst heq
      rw [vmState_setReg_getReg_self]
      exact h
    · simp only [hself, Bool.false_eq_true, ↓reduceIte]
      intro e' he'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
      obtain ⟨v, hload, hex, hraw, himm, hwr⟩ := h e he
      refine ⟨v, ?_, ?_, ?_, himm, ?_⟩
      · change vm.mem.load e.width ((vm.setReg dst (vm.getReg src)).getReg 10 + sextInt64 e.off.toInt) = some v
        rw [vmState_getReg_setReg_ne vm dst 10 _ hne10]; exact hload
      · intro r hr
        dsimp only at hr
        by_cases hsrc : maskHasReg e.exactRegs src = true
        · simp only [hsrc, ↓reduceIte, maskHasReg_or, Bool.or_eq_true] at hr
          rcases hr with hcl | hbit
          · obtain ⟨hr0, hne⟩ := (maskHasReg_clear_iff e.exactRegs dst r).mp hcl
            change (vm.setReg dst (vm.getReg src)).getReg r = v
            rw [vmState_getReg_setReg_ne vm dst r _ hne]; exact hex r hr0
          · obtain ⟨hd10, heq⟩ := (maskHasReg_regBit10_iff dst r).mp hbit
            rw [heq]
            change (vm.setReg dst (vm.getReg src)).getReg dst = v
            rw [vmState_getReg_setReg_self_of_wf hwf hd10]; exact hex src hsrc
        · simp only [hsrc, Bool.false_eq_true, ↓reduceIte] at hr
          obtain ⟨hr0, hne⟩ := (maskHasReg_clear_iff e.exactRegs dst r).mp hr
          change (vm.setReg dst (vm.getReg src)).getReg r = v
          rw [vmState_getReg_setReg_ne vm dst r _ hne]; exact hex r hr0
      · intro r hr
        dsimp only at hr
        by_cases hsrc : maskHasReg e.rawRegs src = true
        · simp only [hsrc, ↓reduceIte, maskHasReg_or, Bool.or_eq_true] at hr
          rcases hr with hcl | hbit
          · obtain ⟨hr0, hne⟩ := (maskHasReg_clear_iff e.rawRegs dst r).mp hcl
            change maskWidth e.width ((vm.setReg dst (vm.getReg src)).getReg r) = v
            rw [vmState_getReg_setReg_ne vm dst r _ hne]; exact hraw r hr0
          · obtain ⟨hd10, heq⟩ := (maskHasReg_regBit10_iff dst r).mp hbit
            rw [heq]
            change maskWidth e.width ((vm.setReg dst (vm.getReg src)).getReg dst) = v
            rw [vmState_getReg_setReg_self_of_wf hwf hd10]; exact hraw src hsrc
        · simp only [hsrc, Bool.false_eq_true, ↓reduceIte] at hr
          obtain ⟨hr0, hne⟩ := (maskHasReg_clear_iff e.rawRegs dst r).mp hr
          change maskWidth e.width ((vm.setReg dst (vm.getReg src)).getReg r) = v
          rw [vmState_getReg_setReg_ne vm dst r _ hne]; exact hraw r hr0
      · intro hw
        change ∃ m0, vm.mem.store e.width ((vm.setReg dst (vm.getReg src)).getReg 10 + sextInt64 e.off.toInt) 0 = some m0
        rw [vmState_getReg_setReg_ne vm dst 10 _ hne10]; exact hwr hw

private theorem slotCacheHolds_recordLoadCache {vm : VmState} {c : SlotCache}
    {w : MemWidth} {dst : Reg} {off : Int16} {v : UInt64}
    (hwf : RegsWf vm) (h : SlotCacheHolds vm c)
    (hload : vm.mem.load w (vm.getReg 10 + sextInt64 off.toInt) = some v)
    (cu' : Int64) (pc' : Nat) :
    SlotCacheHolds { vm.setReg dst v with cu := cu', pc := pc' } (recordLoadCache w dst off c) := by
  unfold recordLoadCache
  by_cases h10 : (dst == 10) = true
  · simp only [h10, ↓reduceIte]; intro e he; cases he
  · simp only [h10, Bool.false_eq_true, ↓reduceIte]
    have hne10 : (10 : Reg) ≠ dst := fun heq => h10 (beq_iff_eq.mpr heq.symm)
    let vm' : VmState := { vm.setReg dst v with cu := cu', pc := pc' }
    have hc1 : SlotCacheHolds vm' (killRegCache dst c) := slotCacheHolds_killRegCache h dst v cu' pc'
    have hload' : vm'.mem.load w (vm'.getReg 10 + sextInt64 off.toInt) = some v := by
      change vm.mem.load w ((vm.setReg dst v).getReg 10 + sextInt64 off.toInt) = some v
      rw [vmState_getReg_setReg_ne vm dst 10 v hne10]; exact hload
    have hmask : maskWidth w v = v := GuestMem.maskWidth_of_load hload
    cases hfind : findSlot off w (killRegCache dst c) with
    | none =>
      intro e he
      rcases mem_insertSlot he with rfl | hmem
      · refine ⟨v, hload', ?_, ?_, (fun _ hc => by cases hc), (fun hw => by cases hw)⟩
        · intro r hr
          obtain ⟨hd10, heq⟩ := (maskHasReg_regBit10_iff dst r).mp hr
          rw [heq]
          exact vmState_getReg_setReg_self_of_wf hwf hd10 v
        · intro r hr
          obtain ⟨hd10, heq⟩ := (maskHasReg_regBit10_iff dst r).mp hr
          rw [heq]
          change maskWidth w ((vm.setReg dst v).getReg dst) = v
          rw [vmState_getReg_setReg_self_of_wf hwf hd10 v, hmask]
      · exact hc1 e hmem
    | some old =>
      obtain ⟨holdMem, holdOff, holdW⟩ := findSlot_spec off w (killRegCache dst c) old hfind
      obtain ⟨v0, hload0, hex0, hraw0, himm0, hwr0⟩ := hc1 old holdMem
      rw [holdOff, holdW] at hload0 hwr0
      rw [holdW] at hraw0 himm0
      have hv0 : v0 = v := by rw [hload'] at hload0; injection hload0 with h0; exact h0.symm
      rw [hv0] at hex0 hraw0 himm0
      intro e he
      rcases mem_insertSlot he with rfl | hmem
      · refine ⟨v, hload', ?_, ?_, himm0, hwr0⟩
        · intro r hr
          rw [maskHasReg_or, Bool.or_eq_true] at hr
          rcases hr with hr1 | hr2
          · exact hex0 r hr1
          · obtain ⟨hd10, heq⟩ := (maskHasReg_regBit10_iff dst r).mp hr2
            rw [heq]
            exact vmState_getReg_setReg_self_of_wf hwf hd10 v
        · intro r hr
          rw [maskHasReg_or, Bool.or_eq_true] at hr
          rcases hr with hr1 | hr2
          · exact hraw0 r hr1
          · obtain ⟨hd10, heq⟩ := (maskHasReg_regBit10_iff dst r).mp hr2
            rw [heq]
            change maskWidth w ((vm.setReg dst v).getReg dst) = v
            rw [vmState_getReg_setReg_self_of_wf hwf hd10 v, hmask]
      · exact hc1 e (List.mem_filter.mp hmem).1

private theorem slotCacheHolds_recordStoreRegCache {vm : VmState} {mem' : GuestMem} {c : SlotCache}
    {w : MemWidth} {src : Reg} {off : Int16}
    (h : SlotCacheHolds vm c)
    (hst : vm.mem.store w (vm.getReg 10 + sextInt64 off.toInt) (vm.getReg src) = some mem')
    (cu' : Int64) (pc' : Nat) :
    SlotCacheHolds { vm with mem := mem', cu := cu', pc := pc' } (recordStoreRegCache w src off c) := by
  intro e he
  rcases mem_insertSlot he with rfl | hmem
  · refine ⟨maskWidth w (vm.getReg src), GuestMem.load_of_store_same hst, ?_, ?_,
            (fun _ hc => by cases hc), (fun _ => GuestMem.writable_of_store hst)⟩
    · intro r hr
      dsimp only at hr
      cases w with
      | b8 =>
        have hr' : maskHasReg (regBit10 src) r = true := by
          simpa [show (MemWidth.b8 == MemWidth.b8) = true from rfl] using hr
        obtain ⟨_, heq⟩ := (maskHasReg_regBit10_iff src r).mp hr'
        rw [heq]; rfl
      | b1 =>
        have hr' : maskHasReg 0#16 r = true := by
          simpa [show (MemWidth.b1 == MemWidth.b8) = false from rfl] using hr
        rw [maskHasReg_zero] at hr'; cases hr'
      | b2 =>
        have hr' : maskHasReg 0#16 r = true := by
          simpa [show (MemWidth.b2 == MemWidth.b8) = false from rfl] using hr
        rw [maskHasReg_zero] at hr'; cases hr'
      | b4 =>
        have hr' : maskHasReg 0#16 r = true := by
          simpa [show (MemWidth.b4 == MemWidth.b8) = false from rfl] using hr
        rw [maskHasReg_zero] at hr'; cases hr'
    · intro r hr
      obtain ⟨_, heq⟩ := (maskHasReg_regBit10_iff src r).mp hr
      rw [heq]; rfl
  · obtain ⟨heC, hdisj⟩ := List.mem_filter.mp hmem
    obtain ⟨v, hload, hex, hraw, himm, hwr⟩ := h e heC
    refine ⟨v, ?_, hex, hraw, himm, ?_⟩
    · change mem'.load e.width (vm.getReg 10 + sextInt64 e.off.toInt) = some v
      rw [GuestMem.load_of_store_disjoint_offset hdisj hst]; exact hload
    · intro hw
      exact GuestMem.writable_of_memLayoutEq (memLayoutEq_guestMem_store hst) (hwr hw)

private theorem slotCacheHolds_recordStoreImmCache {vm : VmState} {mem' : GuestMem} {c : SlotCache}
    {w : MemWidth} {off : Int16} {imm : Int32}
    (h : SlotCacheHolds vm c)
    (hst : vm.mem.store w (vm.getReg 10 + sextInt64 off.toInt) (sext32To64 imm) = some mem')
    (cu' : Int64) (pc' : Nat) :
    SlotCacheHolds { vm with mem := mem', cu := cu', pc := pc' } (recordStoreImmCache w off imm c) := by
  intro e he
  rcases mem_insertSlot he with rfl | hmem
  · refine ⟨maskWidth w (sext32To64 imm), GuestMem.load_of_store_same hst,
            (fun _ hr => by simp [maskHasReg_zero] at hr),
            (fun _ hr => by simp [maskHasReg_zero] at hr),
            (fun _ hi => by injection hi with hi; subst hi; rfl),
            (fun _ => GuestMem.writable_of_store hst)⟩
  · obtain ⟨heC, hdisj⟩ := List.mem_filter.mp hmem
    obtain ⟨v, hload, hex, hraw, himm, hwr⟩ := h e heC
    refine ⟨v, ?_, hex, hraw, himm, ?_⟩
    · change mem'.load e.width (vm.getReg 10 + sextInt64 e.off.toInt) = some v
      rw [GuestMem.load_of_store_disjoint_offset hdisj hst]; exact hload
    · intro hw
      exact GuestMem.writable_of_memLayoutEq (memLayoutEq_guestMem_store hst) (hwr hw)

/-! ### 5.6 Exact Window-Irrelevance & Single-Step Rewrite Simulation -/

/-- Exact window-cache irrelevance: any two valid `IrState`s with identical `vm` produce
    identical architectural `vm'` / `(code, vm')` on every `stepIr`! -/
private theorem stepIr_vm_eq_preserve (prog : IrProg) (sys : SyscallHandler)
    {st1 st2 : IrState} (hv1 : IrStateValid st1) (hv2 : IrStateValid st2)
    (hvm : st1.vm = st2.vm) :
    match stepIr prog sys st1, stepIr prog sys st2 with
    | .halt c1 vm1, .halt c2 vm2 => c1 = c2 ∧ vm1 = vm2
    | .cont s1',    .cont s2'    => s1'.vm = s2'.vm
    | .contFused2 s1', .contFused2 s2' => s1'.vm = s2'.vm
    | _, _ => False := by
  cases st1 with | mk vm1 w1 sw1 =>
  cases st2 with | mk vm2 w2 sw2 =>
  dsimp only at hvm; subst hvm
  unfold stepIr
  by_cases hcu : vm1.cu ≤ 0
  · simp [hcu]
  · simp only [hcu, ↓reduceIte]
    by_cases hpc : vm1.pc ≥ prog.numSlots
    · simp [hpc]
    · simp only [hpc, ↓reduceIte]
      cases hop : prog.ops[vm1.pc]! with
      | none => simp
      | some op =>
        have hv1' : IrStateValid { vm := { vm1 with cu := vm1.cu - 1 }, win := w1, stackWin := sw1 } :=
          irStateValid_with_cu_pc hv1 (vm1.cu - 1) vm1.pc
        have hv2' : IrStateValid { vm := { vm1 with cu := vm1.cu - 1 }, win := w2, stackWin := sw2 } :=
          irStateValid_with_cu_pc hv2 (vm1.cu - 1) vm1.pc
        cases op with
        | sbpf insn =>
          unfold stepSbpfIr
          simp only [getReg_with_cu]
          cases insn with
          | alu64Imm op dst imm =>
            cases h : evalAlu64 prog.version op true (vm1.getReg dst) (sext32To64 imm) <;> simp [h, IrState.setReg]
          | alu64Reg op dst src =>
            cases h : evalAlu64 prog.version op false (vm1.getReg dst) (vm1.getReg src) <;> simp [h, IrState.setReg]
          | alu32Imm op dst imm =>
            cases h : evalAlu32 prog.version op true (vm1.getReg dst) (sext32To64 imm) <;> simp [h, IrState.setReg]
          | alu32Reg op dst src =>
            cases h : evalAlu32 prog.version op false (vm1.getReg dst) (vm1.getReg src) <;> simp [h, IrState.setReg]
          | endian _ _ | lddw _ _ => simp [IrState.setReg]
          | ldx w dst base off =>
            cases h : vm1.mem.load w (vm1.getReg base + sextInt64 off.toInt) <;> simp [h, IrState.setReg]
          | stx w base src off =>
            cases h : vm1.mem.store w (vm1.getReg base + sextInt64 off.toInt) (vm1.getReg src) <;> simp [h]
          | stImm w base off imm =>
            cases h : vm1.mem.store w (vm1.getReg base + sextInt64 off.toInt) (sext32To64 imm) <;> simp [h]
          | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
            simp [IrState.clearWins]
          | callImm _ => by_cases hfr : vm1.frames.size + 1 ≥ 64 <;> simp [hfr, IrState.clearWins]
          | callSyscall hash =>
            simp only [Insn.slots]
            cases h : sys hash { vm1 with cu := vm1.cu - 1, pc := vm1.pc + 1 } <;> simp [IrState.clearWins]
          | callReg r =>
            by_cases h1 : vm1.getReg r < 0x100000000
            · simp [h1]
            · by_cases h2 : ((vm1.getReg r - 0x100000000).toNat % 8 != 0) = true
              · simp [h1, h2]
              · by_cases h3 : ((vm1.getReg r - 0x100000000).toNat / 8 ≥ prog.numSlots ||
                    prog.ops[(vm1.getReg r - 0x100000000).toNat / 8]!.isNone) = true
                · simp [h1, h2, h3]
                · by_cases h4 : vm1.frames.size + 1 ≥ 64
                  · simp [h1, h2, h3, h4]
                  · simp [h1, h2, h3, h4, IrState.clearWins]
          | exit => by_cases hf : vm1.frames.size > 0 <;> simp [hf, IrState.clearWins]
        | nop _ => simp
        | fusedCmpBranch fb _ =>
          cases h : evalFusedBranch prog.version fb { vm1 with cu := vm1.cu - 1 } with
          | none => simp [h]
          | some tgt => by_cases hcu1 : vm1.cu - 1 ≤ 0 <;> simp [h, hcu1, IrState.clearWins]
        | checkedWindow base minOff span writable body =>
          have hvw : ∀ lw, checkWindow vm1.mem base (vm1.getReg base) minOff span writable = some lw →
              WinValid { vm1 with cu := vm1.cu - 1 } lw :=
            fun lw hlw => checkWindow_valid { vm1 with cu := vm1.cu - 1 } base minOff span writable hlw
          cases body with
          | load w dst b off =>
            simp only [stepFastMemOp, fastMemLoad_eq_slow _ _ hvw, getReg_with_cu]
            cases vm1.mem.load w (vm1.getReg b + sextInt64 off.toInt) <;> simp [IrState.setReg]
          | storeReg w b src off =>
            simp only [stepFastMemOp, fastMemStore_eq_slow _ _ hvw, getReg_with_cu]
            cases vm1.mem.store w (vm1.getReg b + sextInt64 off.toInt) (vm1.getReg src) <;> simp
          | storeImm w b off imm =>
            simp only [stepFastMemOp, fastMemStore_eq_slow _ _ hvw, getReg_with_cu]
            cases vm1.mem.store w (vm1.getReg b + sextInt64 off.toInt) (sext32To64 imm) <;> simp
        | fastMemLoad w dst b off =>
          simp only [stepFastMemOp, fastMemLoad_eq_slow _ _ hv1'.1, fastMemLoad_eq_slow _ _ hv2'.1, getReg_with_cu]
          cases vm1.mem.load w (vm1.getReg b + sextInt64 off.toInt) <;> simp [IrState.setReg]
        | fastMemStoreReg w b src off =>
          simp only [stepFastMemOp, fastMemStore_eq_slow _ _ hv1'.1, fastMemStore_eq_slow _ _ hv2'.1, getReg_with_cu]
          cases vm1.mem.store w (vm1.getReg b + sextInt64 off.toInt) (vm1.getReg src) <;> simp
        | fastMemStoreImm w b off imm =>
          simp only [stepFastMemOp, fastMemStore_eq_slow _ _ hv1'.1, fastMemStore_eq_slow _ _ hv2'.1, getReg_with_cu]
          cases vm1.mem.store w (vm1.getReg b + sextInt64 off.toInt) (sext32To64 imm) <;> simp
        | frameBump _ _ _ _ => simp [IrState.setReg]
        | fastStackLoad w dst off =>
          simp only [fastStackLoad_eq_slow _ _ hv1'.2, fastStackLoad_eq_slow _ _ hv2'.2, getReg_with_cu]
          cases vm1.mem.load w (vm1.getReg 10 + sextInt64 off.toInt) <;> simp [IrState.setReg]
        | fastStackStoreReg w src off =>
          simp only [fastStackStore_eq_slow _ _ hv1'.2, fastStackStore_eq_slow _ _ hv2'.2, getReg_with_cu]
          cases vm1.mem.store w (vm1.getReg 10 + sextInt64 off.toInt) (vm1.getReg src) <;> simp
        | fastStackStoreImm w off imm =>
          simp only [fastStackStore_eq_slow _ _ hv1'.2, fastStackStore_eq_slow _ _ hv2'.2, getReg_with_cu]
          cases vm1.mem.store w (vm1.getReg 10 + sextInt64 off.toInt) (sext32To64 imm) <;> simp

private theorem forwardStackLoadOp_step_eq (prog1 prog2 : IrProg) (sys : SyscallHandler)
    (cache : SlotCache) (w : MemWidth) (dst : Reg) (off : Int16) (orig : IrOp)
    {st1 st2 : IrState} (hv1 : IrStateValid st1) (hv2 : IrStateValid st2)
    (hvm : st1.vm = st2.vm) (hver : prog1.version = prog2.version)
    (hslots : prog1.numSlots = prog2.numSlots)
    (hnone : ∀ p : Nat, prog1.ops[p]!.isNone = prog2.ops[p]!.isNone)
    (hcache : SlotCacheHolds st2.vm cache)
    (hop1 : prog1.ops[st1.vm.pc]! = some (forwardStackLoadOp prog2.version cache w dst off orig))
    (hop2 : prog2.ops[st2.vm.pc]! = some orig)
    (horig : ∀ (st : IrState), IrStateValid st → st.vm = st2.vm →
      ¬ (st2.vm.cu ≤ 0) → ¬ (st2.vm.pc ≥ prog2.numSlots) →
      match stepIr prog2 sys st with
      | .cont s' => s'.vm =
          match st2.vm.mem.load w (st2.vm.getReg 10 + sextInt64 off.toInt) with
          | some v => { ({ st2.vm with cu := st2.vm.cu - 1 }).setReg dst v with pc := st2.vm.pc + 1 }
          | none => st2.vm
      | .halt c vm' =>
          st2.vm.mem.load w (st2.vm.getReg 10 + sextInt64 off.toInt) = none ∧
          c = .accessViolation ∧ vm' = { st2.vm with cu := st2.vm.cu - 1 }
      | .contFused2 _ => False) :
    match stepIr prog1 sys st1, stepIr prog2 sys st2 with
    | .halt c1 vm1, .halt c2 vm2 => c1 = c2 ∧ vm1 = vm2
    | .cont s1',    .cont s2'    => s1'.vm = s2'.vm
    | .contFused2 s1', .contFused2 s2' => s1'.vm = s2'.vm
    | _, _ => False := by
  have hsame : forwardStackLoadOp prog2.version cache w dst off orig = orig →
      match stepIr prog1 sys st1, stepIr prog2 sys st2 with
      | .halt c1 vm1, .halt c2 vm2 => c1 = c2 ∧ vm1 = vm2
      | .cont s1',    .cont s2'    => s1'.vm = s2'.vm
      | .contFused2 s1', .contFused2 s2' => s1'.vm = s2'.vm
      | _, _ => False := by
    intro heq
    rw [heq] at hop1
    rw [stepIr_eq_of_same_slot sys st1 hver hslots hnone (by rw [hop1, hvm, hop2])]
    exact stepIr_vm_eq_preserve prog2 sys hv1 hv2 hvm
  by_cases hcu : st2.vm.cu ≤ 0
  · have hcu1 : st1.vm.cu ≤ 0 := by rw [hvm]; exact hcu
    simp only [stepIr, hcu, hcu1, ↓reduceIte]; exact ⟨trivial, hvm⟩
  · by_cases hpc : st2.vm.pc ≥ prog2.numSlots
    · have hpc1 : st1.vm.pc ≥ prog1.numSlots := by rw [hvm, hslots]; exact hpc
      have hcu1 : ¬ (st1.vm.cu ≤ 0) := by rw [hvm]; exact hcu
      simp only [stepIr, hcu, hcu1, hpc, hpc1, ↓reduceIte]; exact ⟨trivial, by rw [hvm]⟩
    · have hcu1 : ¬ (st1.vm.cu ≤ 0) := by rw [hvm]; exact hcu
      have hpc1 : ¬ (st1.vm.pc ≥ prog1.numSlots) := by rw [hvm, hslots]; exact hpc
      have horig2 := horig st2 hv2 rfl hcu hpc
      unfold forwardStackLoadOp at hop1
      cases hfind : findSlot off w cache with
      | none =>
        apply hsame; unfold forwardStackLoadOp; rw [hfind]
      | some e =>
        obtain ⟨heMem, heOff, heW⟩ := findSlot_spec off w cache e hfind
        obtain ⟨v, hload, hex, hraw, himm, _⟩ := hcache e heMem
        rw [heOff, heW] at hload
        rw [heW] at hraw himm
        rw [hfind] at hop1
        have hstep2_cont : ∃ s2', stepIr prog2 sys st2 = .cont s2' ∧
            s2'.vm = { ({ st2.vm with cu := st2.vm.cu - 1 }).setReg dst v with pc := st2.vm.pc + 1 } := by
          cases h2 : stepIr prog2 sys st2 with
          | cont s2' =>
            simp only [h2, hload] at horig2; exact ⟨s2', rfl, horig2⟩
          | halt c vm' =>
            simp only [h2] at horig2; rw [hload] at horig2; cases horig2.1
          | contFused2 _ => simp only [h2] at horig2
        obtain ⟨s2', hs2, hs2vm⟩ := hstep2_cont
        have h1_i64 : Int64.ofInt (1 : Nat) = (1 : Int64) := by decide
        have hstep_to_val : ∀ (op1 : IrOp),
            prog1.ops[st1.vm.pc]! = some op1 →
            (match stepIr prog1 sys st1 with
             | .cont s1' => s1'.vm = { ({ st2.vm with cu := st2.vm.cu - 1 }).setReg dst v with pc := st2.vm.pc + 1 }
             | _ => False) →
            match stepIr prog1 sys st1, stepIr prog2 sys st2 with
            | .halt c1 vm1, .halt c2 vm2 => c1 = c2 ∧ vm1 = vm2
            | .cont s1',    .cont s2'    => s1'.vm = s2'.vm
            | .contFused2 s1', .contFused2 s2' => s1'.vm = s2'.vm
            | _, _ => False := by
          intro _ _ h1
          rw [hs2]
          cases hs1 : stepIr prog1 sys st1 with
          | cont s1' => simp only [hs1] at h1; dsimp only; rw [h1, hs2vm]
          | halt _ _ | contFused2 _ => simp only [hs1] at h1
        dsimp only at hop1
        by_cases hself : maskHasReg e.exactRegs dst = true
        · simp only [hself, ↓reduceIte] at hop1
          apply hstep_to_val _ hop1
          simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, h1_i64]
          rw [hvm]
          have hdst : st2.vm.getReg dst = v := hex dst hself
          have hdst' : ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg dst = v := hdst
          rw [← hdst', vmState_setReg_getReg_self]
        · simp only [hself, Bool.false_eq_true, ↓reduceIte] at hop1
          cases hsrc : findFirstSetReg e.exactRegs with
          | some src =>
            simp only [hsrc] at hop1
            apply hstep_to_val _ hop1
            have hsrcV : st2.vm.getReg src = v := hex src (findFirstSetReg_spec e.exactRegs hsrc)
            simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, stepSbpfIr, evalAlu64,
              IrState.setReg, Insn.slots]
            rw [hvm]
            change { ({ st2.vm with cu := st2.vm.cu - 1 }).setReg dst (st2.vm.getReg src) with pc := st2.vm.pc + 1 } = _
            rw [hsrcV]
          | none =>
            simp only [hsrc] at hop1
            cases him : e.immVal with
            | some imm =>
              simp only [him] at hop1
              have himV : maskWidth w (sext32To64 imm) = v := himm imm him
              cases w with
              | b8 =>
                simp only at hop1
                apply hstep_to_val _ hop1
                simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, stepSbpfIr, evalAlu64,
                  IrState.setReg, Insn.slots]
                rw [hvm]
                have : sext32To64 imm = v := by simpa [maskWidth] using himV
                rw [this]
              | b4 =>
                simp only at hop1
                apply hstep_to_val _ hop1
                simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, stepSbpfIr, evalAlu32,
                  Bool.not_true, Bool.false_and, Bool.false_eq_true, IrState.setReg, Insn.slots]
                rw [hvm, u64_toUInt32_toUInt64_eq_mask]
                have : sext32To64 imm &&& 0xFFFFFFFF = v := by simpa [maskWidth] using himV
                rw [this]
              | b2 =>
                simp only at hop1
                apply hstep_to_val _ hop1
                simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, stepSbpfIr, evalAlu64,
                  IrState.setReg, Insn.slots, sext32To64_mask16]
                rw [hvm]
                have : sext32To64 imm &&& 0xFFFF = v := by simpa [maskWidth] using himV
                rw [this]
              | b1 =>
                simp only at hop1
                apply hstep_to_val _ hop1
                simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, stepSbpfIr, evalAlu64,
                  IrState.setReg, Insn.slots, sext32To64_mask8]
                rw [hvm]
                have : sext32To64 imm &&& 0xFF = v := by simpa [maskWidth] using himV
                rw [this]
            | none =>
              simp only [him] at hop1
              cases w with
              | b4 =>
                by_cases hse : (!prog2.version.explicitSignExt) = true
                · simp only [hse, ↓reduceIte] at hop1
                  cases hrawS : findFirstSetReg e.rawRegs with
                  | some src =>
                    simp only [hrawS] at hop1
                    apply hstep_to_val _ hop1
                    have hseF : prog1.version.explicitSignExt = false := by
                      rw [hver]; cases h : prog2.version.explicitSignExt <;> simp [h] at hse ⊢
                    have hrawV : st2.vm.getReg src &&& 0xFFFFFFFF = v := by
                      simpa [maskWidth] using hraw src (findFirstSetReg_spec e.rawRegs hrawS)
                    simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, stepSbpfIr, evalAlu32,
                      hseF, Bool.and_false, Bool.false_eq_true, IrState.setReg, Insn.slots]
                    rw [hvm]
                    change { ({ st2.vm with cu := st2.vm.cu - 1 }).setReg dst (st2.vm.getReg src).toUInt32.toUInt64 with pc := st2.vm.pc + 1 } = _
                    rw [u64_toUInt32_toUInt64_eq_mask, hrawV]
                  | none =>
                    apply hsame
                    unfold forwardStackLoadOp
                    simp [hfind, hself, hsrc, him, hse, hrawS]
                · simp only [hse, Bool.false_eq_true, ↓reduceIte] at hop1
                  by_cases hrawD : maskHasReg e.rawRegs dst = true
                  · simp only [hrawD, ↓reduceIte] at hop1
                    apply hstep_to_val _ hop1
                    have hrawV : st2.vm.getReg dst &&& 0xFFFFFFFF = v := by
                      simpa [maskWidth] using hraw dst hrawD
                    simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, stepSbpfIr, evalAlu32,
                      sext32To64_zero, IrState.setReg, Insn.slots]
                    rw [hvm]
                    change { ({ st2.vm with cu := st2.vm.cu - 1 }).setReg dst ((st2.vm.getReg dst).toUInt32 ||| (0 : UInt64).toUInt32).toUInt64 with pc := st2.vm.pc + 1 } = _
                    have h0 : (0 : UInt64).toUInt32 = 0 := rfl
                    rw [h0, u32_or_zero, u64_toUInt32_toUInt64_eq_mask, hrawV]
                  · apply hsame
                    unfold forwardStackLoadOp
                    simp [hfind, hself, hsrc, him, hse, hrawD]
              | b2 =>
                by_cases hrawD : maskHasReg e.rawRegs dst = true
                · simp only [hrawD, ↓reduceIte] at hop1
                  apply hstep_to_val _ hop1
                  have hrawV : st2.vm.getReg dst &&& 0xFFFF = v := by
                    simpa [maskWidth] using hraw dst hrawD
                  simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, stepSbpfIr, evalAlu64,
                    sext32To64_0xFFFF, IrState.setReg, Insn.slots]
                  rw [hvm]
                  change { ({ st2.vm with cu := st2.vm.cu - 1 }).setReg dst (st2.vm.getReg dst &&& 0xFFFF) with pc := st2.vm.pc + 1 } = _
                  rw [hrawV]
                · apply hsame
                  unfold forwardStackLoadOp
                  simp [hfind, hself, hsrc, him, hrawD]
              | b1 =>
                by_cases hrawD : maskHasReg e.rawRegs dst = true
                · simp only [hrawD, ↓reduceIte] at hop1
                  apply hstep_to_val _ hop1
                  have hrawV : st2.vm.getReg dst &&& 0xFF = v := by
                    simpa [maskWidth] using hraw dst hrawD
                  simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, stepSbpfIr, evalAlu64,
                    sext32To64_0xFF, IrState.setReg, Insn.slots]
                  rw [hvm]
                  change { ({ st2.vm with cu := st2.vm.cu - 1 }).setReg dst (st2.vm.getReg dst &&& 0xFF) with pc := st2.vm.pc + 1 } = _
                  rw [hrawV]
                · apply hsame
                  unfold forwardStackLoadOp
                  simp [hfind, hself, hsrc, him, hrawD]
              | b8 =>
                apply hsame
                unfold forwardStackLoadOp
                simp [hfind, hself, hsrc, him]

private theorem elimRedundantStore_step_eq (prog1 prog2 : IrProg) (sys : SyscallHandler)
    (w : MemWidth) (off : Int16) (val : UInt64) (orig op1 : IrOp)
    {st1 st2 : IrState} (hv1 : IrStateValid st1) (hv2 : IrStateValid st2)
    (hvm : st1.vm = st2.vm) (hver : prog1.version = prog2.version)
    (hslots : prog1.numSlots = prog2.numSlots)
    (hnone : ∀ p : Nat, prog1.ops[p]!.isNone = prog2.ops[p]!.isNone)
    (hop1 : prog1.ops[st1.vm.pc]! = some op1)
    (hop2 : prog2.ops[st2.vm.pc]! = some orig)
    (hcase : op1 = orig ∨
      (op1 = .nop 1 ∧ st2.vm.mem.store w (st2.vm.getReg 10 + sextInt64 off.toInt) val = some st2.vm.mem))
    (horig : ∀ (st : IrState), IrStateValid st → st.vm = st2.vm →
      ¬ (st2.vm.cu ≤ 0) → ¬ (st2.vm.pc ≥ prog2.numSlots) →
      match stepIr prog2 sys st with
      | .cont s' => s'.vm =
          match st2.vm.mem.store w (st2.vm.getReg 10 + sextInt64 off.toInt) val with
          | some m' => { st2.vm with cu := st2.vm.cu - 1, mem := m', pc := st2.vm.pc + 1 }
          | none => st2.vm
      | .halt c vm' =>
          st2.vm.mem.store w (st2.vm.getReg 10 + sextInt64 off.toInt) val = none ∧
          c = .accessViolation ∧ vm' = { st2.vm with cu := st2.vm.cu - 1 }
      | .contFused2 _ => False) :
    match stepIr prog1 sys st1, stepIr prog2 sys st2 with
    | .halt c1 vm1, .halt c2 vm2 => c1 = c2 ∧ vm1 = vm2
    | .cont s1',    .cont s2'    => s1'.vm = s2'.vm
    | .contFused2 s1', .contFused2 s2' => s1'.vm = s2'.vm
    | _, _ => False := by
  rcases hcase with rfl | ⟨rfl, hst⟩
  · rw [stepIr_eq_of_same_slot sys st1 hver hslots hnone (by rw [hop1, hvm, hop2])]
    exact stepIr_vm_eq_preserve prog2 sys hv1 hv2 hvm
  · by_cases hcu : st2.vm.cu ≤ 0
    · have hcu1 : st1.vm.cu ≤ 0 := by rw [hvm]; exact hcu
      simp only [stepIr, hcu, hcu1, ↓reduceIte]; exact ⟨trivial, hvm⟩
    · by_cases hpc : st2.vm.pc ≥ prog2.numSlots
      · have hpc1 : st1.vm.pc ≥ prog1.numSlots := by rw [hvm, hslots]; exact hpc
        have hcu1 : ¬ (st1.vm.cu ≤ 0) := by rw [hvm]; exact hcu
        simp only [stepIr, hcu, hcu1, hpc, hpc1, ↓reduceIte]; exact ⟨trivial, by rw [hvm]⟩
      · have hcu1 : ¬ (st1.vm.cu ≤ 0) := by rw [hvm]; exact hcu
        have hpc1 : ¬ (st1.vm.pc ≥ prog1.numSlots) := by rw [hvm, hslots]; exact hpc
        have horig2 := horig st2 hv2 rfl hcu hpc
        have h1_i64 : Int64.ofInt (1 : Nat) = (1 : Int64) := by decide
        have hstep1 : stepIr prog1 sys st1 = .cont { st1 with vm := { st2.vm with cu := st2.vm.cu - 1, pc := st2.vm.pc + 1 } } := by
          simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, h1_i64]
          rw [hvm]
        rw [hstep1]
        cases h2 : stepIr prog2 sys st2 with
        | cont s2' => simp only [h2, hst] at horig2; exact horig2.symm
        | halt _ _ => simp only [h2] at horig2; rw [hst] at horig2; cases horig2.1
        | contFused2 _ => simp only [h2] at horig2

/-- Exact single-step equivalence for `rewriteSpillOp` under `SlotCacheHolds`. -/
private theorem rewriteSpillOp_step_eq (prog1 prog2 : IrProg) (sys : SyscallHandler)
    (cache : SlotCache) (op : IrOp)
    {st1 st2 : IrState} (hv1 : IrStateValid st1) (hv2 : IrStateValid st2)
    (hvm : st1.vm = st2.vm) (hver : prog1.version = prog2.version)
    (hslots : prog1.numSlots = prog2.numSlots)
    (hnone : ∀ p : Nat, prog1.ops[p]!.isNone = prog2.ops[p]!.isNone)
    (hcache : SlotCacheHolds st2.vm cache)
    (hop1 : prog1.ops[st1.vm.pc]! = some (rewriteSpillOp prog2.version cache op))
    (hop2 : prog2.ops[st2.vm.pc]! = some op) :
    match stepIr prog1 sys st1, stepIr prog2 sys st2 with
    | .halt c1 vm1, .halt c2 vm2 => c1 = c2 ∧ vm1 = vm2
    | .cont s1',    .cont s2'    => s1'.vm = s2'.vm
    | .contFused2 s1', .contFused2 s2' => s1'.vm = s2'.vm
    | _, _ => False := by
  have hsame : rewriteSpillOp prog2.version cache op = op →
      match stepIr prog1 sys st1, stepIr prog2 sys st2 with
      | .halt c1 vm1, .halt c2 vm2 => c1 = c2 ∧ vm1 = vm2
      | .cont s1',    .cont s2'    => s1'.vm = s2'.vm
      | .contFused2 s1', .contFused2 s2' => s1'.vm = s2'.vm
      | _, _ => False := by
    intro heq
    rw [heq] at hop1
    rw [stepIr_eq_of_same_slot sys st1 hver hslots hnone (by rw [hop1, hvm, hop2])]
    exact stepIr_vm_eq_preserve prog2 sys hv1 hv2 hvm
  have hstoreRegCase : ∀ (w : MemWidth) (src : Reg) (off : Int16) (orig : IrOp),
      elimRedundantStoreRegOp cache w src off orig = orig ∨
      (elimRedundantStoreRegOp cache w src off orig = .nop 1 ∧
       st2.vm.mem.store w (st2.vm.getReg 10 + sextInt64 off.toInt) (st2.vm.getReg src) = some st2.vm.mem) := by
    intro w src off orig
    unfold elimRedundantStoreRegOp
    cases hfind : findSlot off w cache with
    | none => exact Or.inl rfl
    | some e =>
      by_cases hc : (e.writable && maskHasReg e.rawRegs src) = true
      · apply Or.inr
        refine ⟨by simp [hc], ?_⟩
        simp only [Bool.and_eq_true] at hc
        obtain ⟨heMem, heOff, heW⟩ := findSlot_spec off w cache e hfind
        obtain ⟨v, hload, _, hraw, _, hwr⟩ := hcache e heMem
        rw [heOff, heW] at hload hwr
        rw [heW] at hraw
        have hv : maskWidth w (st2.vm.getReg src) = v := hraw src hc.2
        rw [← hv] at hload
        exact GuestMem.store_idempotent_of_load_writable hload (hwr hc.1)
      · apply Or.inl; simp [hc]
  have hstoreImmCase : ∀ (w : MemWidth) (off : Int16) (imm : Int32) (orig : IrOp),
      elimRedundantStoreImmOp cache w off imm orig = orig ∨
      (elimRedundantStoreImmOp cache w off imm orig = .nop 1 ∧
       st2.vm.mem.store w (st2.vm.getReg 10 + sextInt64 off.toInt) (sext32To64 imm) = some st2.vm.mem) := by
    intro w off imm orig
    unfold elimRedundantStoreImmOp
    cases hfind : findSlot off w cache with
    | none => exact Or.inl rfl
    | some e =>
      cases him : e.immVal with
      | none => exact Or.inl (by simp [him])
      | some imm0 =>
        by_cases hc : (e.writable && (maskWidth w (sext32To64 imm0) == maskWidth w (sext32To64 imm))) = true
        · apply Or.inr
          refine ⟨by simp [him, hc], ?_⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨heMem, heOff, heW⟩ := findSlot_spec off w cache e hfind
          obtain ⟨v, hload, _, _, himm, hwr⟩ := hcache e heMem
          rw [heOff, heW] at hload hwr
          rw [heW] at himm
          have hv : maskWidth w (sext32To64 imm) = v := hc.2.symm.trans (himm imm0 him)
          rw [← hv] at hload
          exact GuestMem.store_idempotent_of_load_writable hload (hwr hc.1)
        · apply Or.inl; simp [him, hc]
  cases op with
  | sbpf insn =>
    cases insn with
    | ldx w dst base off =>
      by_cases hb : (base == 10) = true
      · have hb10 : base = 10 := beq_iff_eq.mp hb
        subst hb10
        simp only [rewriteSpillOp, beq_self_eq_true, ↓reduceIte] at hop1
        apply forwardStackLoadOp_step_eq prog1 prog2 sys cache w dst off _ hv1 hv2 hvm hver hslots hnone hcache hop1 hop2
        intro st _ hstvm hcu hpc
        simp only [stepIr, hstvm, hcu, hpc, hop2, ↓reduceIte, stepSbpfIr, Insn.slots, getReg_with_cu]
        cases hl : st2.vm.mem.load w (st2.vm.getReg 10 + sextInt64 off.toInt) <;> simp [IrState.setReg]
      · apply hsame; simp [rewriteSpillOp, hb]
    | stx w base src off =>
      by_cases hb : (base == 10) = true
      · have hb10 : base = 10 := beq_iff_eq.mp hb
        subst hb10
        simp only [rewriteSpillOp, beq_self_eq_true, ↓reduceIte] at hop1
        apply elimRedundantStore_step_eq prog1 prog2 sys w off (st2.vm.getReg src) _ _ hv1 hv2 hvm hver hslots hnone hop1 hop2
          (hstoreRegCase w src off _)
        intro st _ hstvm hcu hpc
        simp only [stepIr, hstvm, hcu, hpc, hop2, ↓reduceIte, stepSbpfIr, Insn.slots, getReg_with_cu]
        cases hs : st2.vm.mem.store w (st2.vm.getReg 10 + sextInt64 off.toInt) (st2.vm.getReg src) <;> simp
      · apply hsame; simp [rewriteSpillOp, hb]
    | stImm w base off imm =>
      by_cases hb : (base == 10) = true
      · have hb10 : base = 10 := beq_iff_eq.mp hb
        subst hb10
        simp only [rewriteSpillOp, beq_self_eq_true, ↓reduceIte] at hop1
        apply elimRedundantStore_step_eq prog1 prog2 sys w off (sext32To64 imm) _ _ hv1 hv2 hvm hver hslots hnone hop1 hop2
          (hstoreImmCase w off imm _)
        intro st _ hstvm hcu hpc
        simp only [stepIr, hstvm, hcu, hpc, hop2, ↓reduceIte, stepSbpfIr, Insn.slots, getReg_with_cu]
        cases hs : st2.vm.mem.store w (st2.vm.getReg 10 + sextInt64 off.toInt) (sext32To64 imm) <;> simp
      · apply hsame; simp [rewriteSpillOp, hb]
    | _ => apply hsame; rfl
  | fastStackLoad w dst off =>
    simp only [rewriteSpillOp] at hop1
    apply forwardStackLoadOp_step_eq prog1 prog2 sys cache w dst off _ hv1 hv2 hvm hver hslots hnone hcache hop1 hop2
    intro st hvst hstvm hcu hpc
    have hv1' : IrStateValid { st with vm := { st2.vm with cu := st2.vm.cu - 1 } } := by
      rw [← hstvm]; exact irStateValid_with_cu_pc hvst (st.vm.cu - 1) st.vm.pc
    simp only [stepIr, hstvm, hcu, hpc, hop2, ↓reduceIte, fastStackLoad_eq_slow _ _ hv1'.2, getReg_with_cu]
    cases hl : st2.vm.mem.load w (st2.vm.getReg 10 + sextInt64 off.toInt) <;> simp [IrState.setReg]
  | fastStackStoreReg w src off =>
    simp only [rewriteSpillOp] at hop1
    apply elimRedundantStore_step_eq prog1 prog2 sys w off (st2.vm.getReg src) _ _ hv1 hv2 hvm hver hslots hnone hop1 hop2
      (hstoreRegCase w src off _)
    intro st hvst hstvm hcu hpc
    have hv1' : IrStateValid { st with vm := { st2.vm with cu := st2.vm.cu - 1 } } := by
      rw [← hstvm]; exact irStateValid_with_cu_pc hvst (st.vm.cu - 1) st.vm.pc
    simp only [stepIr, hstvm, hcu, hpc, hop2, ↓reduceIte, fastStackStore_eq_slow _ _ hv1'.2, getReg_with_cu]
    cases hs : st2.vm.mem.store w (st2.vm.getReg 10 + sextInt64 off.toInt) (st2.vm.getReg src) <;> simp
  | fastStackStoreImm w off imm =>
    simp only [rewriteSpillOp] at hop1
    apply elimRedundantStore_step_eq prog1 prog2 sys w off (sext32To64 imm) _ _ hv1 hv2 hvm hver hslots hnone hop1 hop2
      (hstoreImmCase w off imm _)
    intro st hvst hstvm hcu hpc
    have hv1' : IrStateValid { st with vm := { st2.vm with cu := st2.vm.cu - 1 } } := by
      rw [← hstvm]; exact irStateValid_with_cu_pc hvst (st.vm.cu - 1) st.vm.pc
    simp only [stepIr, hstvm, hcu, hpc, hop2, ↓reduceIte, fastStackStore_eq_slow _ _ hv1'.2, getReg_with_cu]
    cases hs : st2.vm.mem.store w (st2.vm.getReg 10 + sextInt64 off.toInt) (sext32To64 imm) <;> simp
  | fastMemLoad w dst base off =>
    by_cases hb : (base == 10) = true
    · have hb10 : base = 10 := beq_iff_eq.mp hb
      subst hb10
      simp only [rewriteSpillOp, beq_self_eq_true, ↓reduceIte] at hop1
      apply forwardStackLoadOp_step_eq prog1 prog2 sys cache w dst off _ hv1 hv2 hvm hver hslots hnone hcache hop1 hop2
      intro st hvst hstvm hcu hpc
      have hv1' : IrStateValid { st with vm := { st2.vm with cu := st2.vm.cu - 1 } } := by
        rw [← hstvm]; exact irStateValid_with_cu_pc hvst (st.vm.cu - 1) st.vm.pc
      simp only [stepIr, hstvm, hcu, hpc, hop2, ↓reduceIte, stepFastMemOp, fastMemLoad_eq_slow _ _ hv1'.1, getReg_with_cu]
      cases hl : st2.vm.mem.load w (st2.vm.getReg 10 + sextInt64 off.toInt) <;> simp [IrState.setReg]
    · apply hsame; simp [rewriteSpillOp, hb]
  | fastMemStoreReg w base src off =>
    by_cases hb : (base == 10) = true
    · have hb10 : base = 10 := beq_iff_eq.mp hb
      subst hb10
      simp only [rewriteSpillOp, beq_self_eq_true, ↓reduceIte] at hop1
      apply elimRedundantStore_step_eq prog1 prog2 sys w off (st2.vm.getReg src) _ _ hv1 hv2 hvm hver hslots hnone hop1 hop2
        (hstoreRegCase w src off _)
      intro st hvst hstvm hcu hpc
      have hv1' : IrStateValid { st with vm := { st2.vm with cu := st2.vm.cu - 1 } } := by
        rw [← hstvm]; exact irStateValid_with_cu_pc hvst (st.vm.cu - 1) st.vm.pc
      simp only [stepIr, hstvm, hcu, hpc, hop2, ↓reduceIte, stepFastMemOp, fastMemStore_eq_slow _ _ hv1'.1, getReg_with_cu]
      cases hs : st2.vm.mem.store w (st2.vm.getReg 10 + sextInt64 off.toInt) (st2.vm.getReg src) <;> simp
    · apply hsame; simp [rewriteSpillOp, hb]
  | fastMemStoreImm w base off imm =>
    by_cases hb : (base == 10) = true
    · have hb10 : base = 10 := beq_iff_eq.mp hb
      subst hb10
      simp only [rewriteSpillOp, beq_self_eq_true, ↓reduceIte] at hop1
      apply elimRedundantStore_step_eq prog1 prog2 sys w off (sext32To64 imm) _ _ hv1 hv2 hvm hver hslots hnone hop1 hop2
        (hstoreImmCase w off imm _)
      intro st hvst hstvm hcu hpc
      have hv1' : IrStateValid { st with vm := { st2.vm with cu := st2.vm.cu - 1 } } := by
        rw [← hstvm]; exact irStateValid_with_cu_pc hvst (st.vm.cu - 1) st.vm.pc
      simp only [stepIr, hstvm, hcu, hpc, hop2, ↓reduceIte, stepFastMemOp, fastMemStore_eq_slow _ _ hv1'.1, getReg_with_cu]
      cases hs : st2.vm.mem.store w (st2.vm.getReg 10 + sextInt64 off.toInt) (sext32To64 imm) <;> simp
    · apply hsame; simp [rewriteSpillOp, hb]
  | checkedWindow wbase minOff span writable body =>
    cases body with
    | load w dst base off =>
      by_cases hb : (base == 10) = true
      · have hb10 : base = 10 := beq_iff_eq.mp hb
        subst hb10
        simp only [rewriteSpillOp, beq_self_eq_true, ↓reduceIte] at hop1
        apply forwardStackLoadOp_step_eq prog1 prog2 sys cache w dst off _ hv1 hv2 hvm hver hslots hnone hcache hop1 hop2
        intro st _ hstvm hcu hpc
        have hvw : ∀ lw, checkWindow st2.vm.mem wbase (st2.vm.getReg wbase) minOff span writable = some lw →
            WinValid { st2.vm with cu := st2.vm.cu - 1 } lw :=
          fun lw hlw => checkWindow_valid { st2.vm with cu := st2.vm.cu - 1 } wbase minOff span writable hlw
        simp only [stepIr, hstvm, hcu, hpc, hop2, ↓reduceIte, stepFastMemOp, fastMemLoad_eq_slow _ _ hvw, getReg_with_cu]
        cases hl : st2.vm.mem.load w (st2.vm.getReg 10 + sextInt64 off.toInt) <;> simp [IrState.setReg]
      · apply hsame; simp [rewriteSpillOp, hb]
    | storeReg w base src off =>
      by_cases hb : (base == 10) = true
      · have hb10 : base = 10 := beq_iff_eq.mp hb
        subst hb10
        simp only [rewriteSpillOp, beq_self_eq_true, ↓reduceIte] at hop1
        apply elimRedundantStore_step_eq prog1 prog2 sys w off (st2.vm.getReg src) _ _ hv1 hv2 hvm hver hslots hnone hop1 hop2
          (hstoreRegCase w src off _)
        intro st _ hstvm hcu hpc
        have hvw : ∀ lw, checkWindow st2.vm.mem wbase (st2.vm.getReg wbase) minOff span writable = some lw →
            WinValid { st2.vm with cu := st2.vm.cu - 1 } lw :=
          fun lw hlw => checkWindow_valid { st2.vm with cu := st2.vm.cu - 1 } wbase minOff span writable hlw
        simp only [stepIr, hstvm, hcu, hpc, hop2, ↓reduceIte, stepFastMemOp, fastMemStore_eq_slow _ _ hvw, getReg_with_cu]
        cases hs : st2.vm.mem.store w (st2.vm.getReg 10 + sextInt64 off.toInt) (st2.vm.getReg src) <;> simp
      · apply hsame; simp [rewriteSpillOp, hb]
    | storeImm w base off imm =>
      by_cases hb : (base == 10) = true
      · have hb10 : base = 10 := beq_iff_eq.mp hb
        subst hb10
        simp only [rewriteSpillOp, beq_self_eq_true, ↓reduceIte] at hop1
        apply elimRedundantStore_step_eq prog1 prog2 sys w off (sext32To64 imm) _ _ hv1 hv2 hvm hver hslots hnone hop1 hop2
          (hstoreImmCase w off imm _)
        intro st _ hstvm hcu hpc
        have hvw : ∀ lw, checkWindow st2.vm.mem wbase (st2.vm.getReg wbase) minOff span writable = some lw →
            WinValid { st2.vm with cu := st2.vm.cu - 1 } lw :=
          fun lw hlw => checkWindow_valid { st2.vm with cu := st2.vm.cu - 1 } wbase minOff span writable hlw
        simp only [stepIr, hstvm, hcu, hpc, hop2, ↓reduceIte, stepFastMemOp, fastMemStore_eq_slow _ _ hvw, getReg_with_cu]
        cases hs : st2.vm.mem.store w (st2.vm.getReg 10 + sextInt64 off.toInt) (sext32To64 imm) <;> simp
      · apply hsame; simp [rewriteSpillOp, hb]
  | nop _ | fusedCmpBranch _ _ | frameBump _ _ _ _ =>
    apply hsame; rfl

/-! ### 5.7 Transfer Soundness, EBB Loop Specification & `forwardStackSpills_sound` -/

/-- Well-founded mathematical specification of the incoming stack-slot cache at `pc`. -/
def inCacheAt (ops : Array (Option IrOp)) (preds : Array PredKind) (pc : Nat) : SlotCache :=
  match preds[pc]! with
  | .single src =>
    if _hlt : src < pc then
      match ops[src]! with
      | none => []
      | some op => transferSlotCache op (inCacheAt ops preds src)
    else []
  | .none | .multi => []
termination_by pc

private theorem forwardStackSpillsLoop_spec (ver : Version) (ops : Array (Option IrOp))
    (preds : Array PredKind) :
    ∀ (rem pc : Nat) (outCaches : Array SlotCache) (acc : Array (Option IrOp)),
      pc + rem = ops.size → outCaches.size = pc → acc.size = pc →
      (∀ i, i < pc →
        outCaches[i]! = (match ops[i]! with | none => [] | some op => transferSlotCache op (inCacheAt ops preds i)) ∧
        acc[i]! = Option.map (rewriteSpillOp ver (inCacheAt ops preds i)) ops[i]!) →
      let res := forwardStackSpillsLoop ver ops preds rem pc outCaches acc
      res.size = ops.size ∧
      (∀ i, i < ops.size → res[i]! = Option.map (rewriteSpillOp ver (inCacheAt ops preds i)) ops[i]!)
  | 0, pc, _, acc, hsum, _, haccSz, hprev => by
    have hpc : pc = ops.size := by omega
    subst hpc
    exact ⟨haccSz, fun i hi => (hprev i hi).2⟩
  | rem + 1, pc, outCaches, acc, hsum, houtSz, haccSz, hprev => by
    unfold forwardStackSpillsLoop
    dsimp only
    have hin : (match preds[pc]! with
                | .single src => if src < pc then outCaches[src]! else []
                | .none | .multi => []) = inCacheAt ops preds pc := by
      rw [inCacheAt]
      cases hp : preds[pc]! with
      | none => rfl
      | multi => rfl
      | single src =>
        by_cases hlt : src < pc
        · simp only [hlt, ↓reduceIte]
          exact (hprev src hlt).1
        · simp [hlt]
    rw [hin]
    let outC : SlotCache := match ops[pc]! with | none => [] | some op => transferSlotCache op (inCacheAt ops preds pc)
    let sl : Option IrOp := Option.map (rewriteSpillOp ver (inCacheAt ops preds pc)) ops[pc]!
    have hpair : (match ops[pc]! with
                  | none => (none, [])
                  | some op => (some (rewriteSpillOp ver (inCacheAt ops preds pc) op), transferSlotCache op (inCacheAt ops preds pc))) =
                 (sl, outC) := by
      dsimp only [sl, outC]; cases ops[pc]! <;> rfl
    rw [hpair]
    dsimp only
    apply forwardStackSpillsLoop_spec ver ops preds rem (pc + 1) (outCaches.push outC) (acc.push sl)
      (by omega) (by rw [Array.size_push, houtSz]) (by rw [Array.size_push, haccSz])
    intro i hi
    by_cases hlt : i < pc
    · have ho1 : i < outCaches.size := by omega
      have ho2 : i < (outCaches.push outC).size := by rw [Array.size_push]; omega
      have ha1 : i < acc.size := by omega
      have ha2 : i < (acc.push sl).size := by rw [Array.size_push]; omega
      rw [getElem!_pos (outCaches.push outC) i ho2, Array.getElem_push_lt ho1, ← getElem!_pos outCaches i ho1,
          getElem!_pos (acc.push sl) i ha2, Array.getElem_push_lt ha1, ← getElem!_pos acc i ha1]
      exact hprev i hlt
    · have heq : i = pc := by omega
      subst heq
      have ho2 : i < (outCaches.push outC).size := by rw [Array.size_push, houtSz]; omega
      have ha2 : i < (acc.push sl).size := by rw [Array.size_push, haccSz]; omega
      rw [getElem!_pos (outCaches.push outC) i ho2, getElem!_pos (acc.push sl) i ha2]
      have h1 : (outCaches.push outC)[i] = outC := by
        have hidx : i = outCaches.size := houtSz.symm
        subst hidx; exact Array.getElem_push_eq
      have h2 : (acc.push sl)[i] = sl := by
        have hidx : i = acc.size := haccSz.symm
        subst hidx; exact Array.getElem_push_eq
      exact ⟨h1, h2⟩

/-- Combined transfer soundness + CFG EBB step classification on `stepIr prog sys st`. -/
private theorem stepIr_ebb_preserve (prog : IrProg) {sys : SyscallHandler}
    (hsys : SyscallPcWf sys) (hno : progHasCallReg prog = false)
    {st st' : IrState} (hv : IrStateValid st) (hwf : RegsWf st.vm)
    (hreach : st.vm.pc < prog.ops.size → (computeReachable prog)[st.vm.pc]! = true)
    (hfr : ∀ f ∈ st.vm.frames, f.returnPc < prog.ops.size →
      (computeReachable prog)[f.returnPc]! = true ∧ (computeEbbPreds prog (computeReachable prog))[f.returnPc]! = .multi)
    (hcache : SlotCacheHolds st.vm (inCacheAt prog.ops (computeEbbPreds prog (computeReachable prog)) st.vm.pc))
    (hstep : stepIr prog sys st = .cont st' ∨ stepIr prog sys st = .contFused2 st') :
    (st'.vm.pc < prog.ops.size → (computeReachable prog)[st'.vm.pc]! = true) ∧
    (∀ f ∈ st'.vm.frames, f.returnPc < prog.ops.size →
      (computeReachable prog)[f.returnPc]! = true ∧ (computeEbbPreds prog (computeReachable prog))[f.returnPc]! = .multi) ∧
    SlotCacheHolds st'.vm (inCacheAt prog.ops (computeEbbPreds prog (computeReachable prog)) st'.vm.pc) := by
  let reach := computeReachable prog
  let preds := computeEbbPreds prog reach
  have hrc : ReachClosed prog reach := computeReachable_closed prog
  have hps := computeEbbPreds_spec prog reach
  have hpc_lt : st.vm.pc < prog.ops.size := by
    by_cases hlt : st.vm.pc < prog.ops.size
    · exact hlt
    · exfalso
      have hnone : prog.ops[st.vm.pc]! = none := getElem!_neg prog.ops st.vm.pc hlt
      rcases hstep with hs | hs <;> (
        unfold stepIr at hs
        split at hs
        · cases hs
        · split at hs
          · cases hs
          · simp [hnone] at hs)
  have hru : reach[st.vm.pc]! = true := hreach hpc_lt
  -- Helper: from a propagating transition `st.vm.pc → st'.vm.pc` preserving `SlotCacheHolds` for `transferSlotCache op`,
  -- deduce all 3 post-state conjuncts!
  have hprop_finish : ∀ (op : IrOp), prog.ops[st.vm.pc]! = some op →
      st'.vm.frames = st.vm.frames →
      st'.vm.pc ∈ opPropagateTargets st.vm.pc (some op) →
      st'.vm.pc ∈ opCfgTargets st.vm.pc (some op) →
      SlotCacheHolds st'.vm (transferSlotCache op (inCacheAt prog.ops preds st.vm.pc)) →
      (st'.vm.pc < prog.ops.size → reach[st'.vm.pc]! = true) ∧
      (∀ f ∈ st'.vm.frames, f.returnPc < prog.ops.size → reach[f.returnPc]! = true ∧ preds[f.returnPc]! = .multi) ∧
      SlotCacheHolds st'.vm (inCacheAt prog.ops preds st'.vm.pc) := by
    intro op hop hfeq hmemP hmemC htr
    refine ⟨fun hlt' => hrc.2.2 st.vm.pc hpc_lt hru st'.vm.pc (by rw [hop]; exact hmemC) hlt',
            by rw [hfeq]; exact hfr, ?_⟩
    unfold inCacheAt
    cases hp : preds[st'.vm.pc]! with
    | none | multi => intro e he; cases he
    | single src =>
      by_cases hltS : src < st'.vm.pc
      · simp only [hltS]
        have hlt' : st'.vm.pc < prog.ops.size := by
          by_cases h : st'.vm.pc < prog.ops.size
          · exact h
          · exfalso
            have hneg : preds[st'.vm.pc]! = .none := by
              rw [getElem!_neg preds st'.vm.pc (by rw [hps.1]; exact h)]; rfl
            rw [hneg] at hp; cases hp
        have hsrcEq : st.vm.pc = src :=
          computeEbbPreds_unique_pred prog reach hpc_lt hru hlt' (by rw [hop]; exact hmemP) hp
        subst hsrcEq
        rw [hop]; exact htr
      · simp only [hltS]; intro e he; cases he
  -- Helper: from a reset transition (`preds[pc']! = .multi` when `< ops.size`), `inCacheAt = []`!
  have hreset_cache : ∀ (pc' : Nat),
      (pc' < prog.ops.size → preds[pc']! = .multi) →
      SlotCacheHolds st'.vm (inCacheAt prog.ops preds pc') := by
    intro pc' hm
    unfold inCacheAt
    by_cases hlt' : pc' < prog.ops.size
    · rw [hm hlt']; intro e he; cases he
    · have hneg : preds[pc']! = .none := by
        rw [getElem!_neg preds pc' (by rw [hps.1]; exact hlt')]; rfl
      rw [hneg]; intro e he; cases he
  -- Extract the instruction at `st.vm.pc` and step
  have hv1 : IrStateValid { st with vm := { st.vm with cu := st.vm.cu - 1 } } :=
    irStateValid_with_cu_pc hv (st.vm.cu - 1) st.vm.pc
  have hwf1 : RegsWf { st.vm with cu := st.vm.cu - 1 } := hwf
  cases hstep with
  | inr hs =>
    unfold stepIr at hs
    split at hs; · cases hs
    split at hs; · cases hs
    cases hop : prog.ops[st.vm.pc]! with
    | none => simp [hop] at hs
    | some op =>
      simp only [hop] at hs
      cases op with
      | fusedCmpBranch fb _ =>
        simp only at hs
        cases hev : evalFusedBranch prog.version fb { st.vm with cu := st.vm.cu - 1 } with
        | none => simp [hev] at hs
        | some tgt =>
          simp only [hev] at hs
          split at hs; · cases hs
          simp only [IrStepOutcome.contFused2.injEq] at hs; subst hs
          have hmem : tgt ∈ fusedBranchSuccs fb := by
            cases fb <;> simp only [evalFusedBranch] at hev
            · injection hev with h; subst h; simp only [fusedBranchSuccs]; split <;> simp
            · injection hev with h; subst h; simp only [fusedBranchSuccs]; split <;> simp
            · injection hev with h; subst h; simp only [fusedBranchSuccs]; split <;> simp
            · injection hev with h; subst h; simp only [fusedBranchSuccs]; split <;> simp
            · split at hev
              · cases hev
              · injection hev with h; subst h; simp only [fusedBranchSuccs]; split <;> simp
            · split at hev
              · cases hev
              · injection hev with h; subst h; simp only [fusedBranchSuccs]; split <;> simp
            · split at hev
              · cases hev
              · injection hev with h; subst h; simp only [fusedBranchSuccs]; split <;> simp
            · split at hev
              · cases hev
              · injection hev with h; subst h; simp only [fusedBranchSuccs]; split <;> simp
          exact hprop_finish _ hop rfl hmem hmem hcache
      | sbpf insn =>
        unfold stepSbpfIr at hs
        cases insn <;> simp only at hs
        all_goals try cases hs
        all_goals try (split at hs <;> cases hs)
        · split at hs
          · cases hs
          · split at hs
            · cases hs
            · split at hs
              · cases hs
              · split at hs <;> cases hs
      | checkedWindow _ _ _ _ body =>
        cases body <;> simp only [stepFastMemOp] at hs <;> (split at hs <;> cases hs)
      | fastMemLoad _ _ _ _ | fastMemStoreReg _ _ _ _ | fastMemStoreImm _ _ _ _ =>
        simp only [stepFastMemOp] at hs; split at hs <;> cases hs
      | fastStackLoad _ _ _ | fastStackStoreReg _ _ _ | fastStackStoreImm _ _ _ =>
        simp only at hs; split at hs <;> cases hs
      | nop _ | frameBump _ _ _ _ => cases hs
  | inl hs =>
    unfold stepIr at hs
    split at hs; · cases hs
    split at hs; · cases hs
    cases hop : prog.ops[st.vm.pc]! with
    | none => simp [hop] at hs
    | some op =>
      simp only [hop] at hs
      cases op with
      | sbpf insn =>
        unfold stepSbpfIr at hs
        cases insn with
        | alu64Imm aop dst imm =>
          simp only [Insn.slots] at hs
          split at hs; · cases hs
          simp only [IrStepOutcome.cont.injEq] at hs; subst hs
          exact hprop_finish _ hop rfl (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)
            (slotCacheHolds_killRegCache hcache dst _ _ _)
        | alu64Reg aop dst src =>
          simp only [Insn.slots] at hs
          cases aop with
          | mov =>
            simp only [evalAlu64, IrStepOutcome.cont.injEq] at hs; subst hs
            exact hprop_finish _ hop rfl (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)
              (slotCacheHolds_copyRegCache hwf hcache dst src _ _)
          | add | sub | mul | div | mod | sdiv | smod | or | and | lsh | rsh | neg | xor | arsh | uhmul | shmul | hor64 =>
            split at hs; · cases hs
            simp only [IrStepOutcome.cont.injEq] at hs; subst hs
            exact hprop_finish _ hop rfl (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)
              (slotCacheHolds_killRegCache hcache dst _ _ _)
        | alu32Imm aop dst imm | alu32Reg aop dst src =>
          simp only [Insn.slots] at hs
          split at hs; · cases hs
          simp only [IrStepOutcome.cont.injEq] at hs; subst hs
          exact hprop_finish _ hop rfl (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)
            (slotCacheHolds_killRegCache hcache dst _ _ _)
        | endian k dst =>
          simp only [Insn.slots, IrStepOutcome.cont.injEq] at hs; subst hs
          exact hprop_finish _ hop rfl (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)
            (slotCacheHolds_killRegCache hcache dst _ _ _)
        | lddw dst imm =>
          simp only [Insn.slots, IrStepOutcome.cont.injEq] at hs; subst hs
          exact hprop_finish _ hop rfl (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)
            (slotCacheHolds_killRegCache hcache dst _ _ _)
        | ldx w dst base off =>
          simp only [Insn.slots, getReg_with_cu] at hs
          cases hl : st.vm.mem.load w (st.vm.getReg base + sextInt64 off.toInt) with
          | none => simp [hl] at hs
          | some v =>
            simp only [hl, IrStepOutcome.cont.injEq] at hs; subst hs
            apply hprop_finish _ hop rfl (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)
            simp only [transferSlotCache]
            by_cases hb : (base == 10) = true
            · simp only [hb, ↓reduceIte]
              have hb10 : base = 10 := beq_iff_eq.mp hb; subst hb10
              exact slotCacheHolds_recordLoadCache hwf hcache hl _ _
            · simp only [hb, Bool.false_eq_true, ↓reduceIte]
              exact slotCacheHolds_killRegCache hcache dst v _ _
        | stx w base src off =>
          simp only [Insn.slots, getReg_with_cu] at hs
          cases hst : st.vm.mem.store w (st.vm.getReg base + sextInt64 off.toInt) (st.vm.getReg src) with
          | none => simp [hst] at hs
          | some mem' =>
            simp only [hst, IrStepOutcome.cont.injEq] at hs; subst hs
            apply hprop_finish _ hop rfl (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)
            simp only [transferSlotCache]
            by_cases hb : (base == 10) = true
            · simp only [hb, ↓reduceIte]
              have hb10 : base = 10 := beq_iff_eq.mp hb; subst hb10
              exact slotCacheHolds_recordStoreRegCache hcache hst _ _
            · simp only [hb, Bool.false_eq_true, ↓reduceIte]; intro e he; cases he
        | stImm w base off imm =>
          simp only [Insn.slots, getReg_with_cu] at hs
          cases hst : st.vm.mem.store w (st.vm.getReg base + sextInt64 off.toInt) (sext32To64 imm) with
          | none => simp [hst] at hs
          | some mem' =>
            simp only [hst, IrStepOutcome.cont.injEq] at hs; subst hs
            apply hprop_finish _ hop rfl (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)
            simp only [transferSlotCache]
            by_cases hb : (base == 10) = true
            · simp only [hb, ↓reduceIte]
              have hb10 : base = 10 := beq_iff_eq.mp hb; subst hb10
              exact slotCacheHolds_recordStoreImmCache hcache hst _ _
            · simp only [hb, Bool.false_eq_true, ↓reduceIte]; intro e he; cases he
        | ja off =>
          simp only [IrStepOutcome.cont.injEq] at hs; subst hs
          exact hprop_finish _ hop rfl (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) hcache
        | jcc64Imm cond dst off imm | jcc64Reg cond dst src off
        | jcc32Imm cond dst off imm | jcc32Reg cond dst src off =>
          simp only [Insn.slots, IrStepOutcome.cont.injEq] at hs; subst hs
          apply hprop_finish _ hop rfl
          · dsimp only [opPropagateTargets, IrState.clearWins]
            split
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
          · dsimp only [opCfgTargets, IrState.clearWins]
            split
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
          · exact hcache
        | callImm tgt =>
          simp only [Insn.slots] at hs
          split at hs; · cases hs
          simp only [IrStepOutcome.cont.injEq] at hs; subst hs
          have hmemT_C : tgt ∈ opCfgTargets st.vm.pc prog.ops[st.vm.pc]! := by rw [hop]; exact List.mem_cons_self ..
          have hmemT_R : tgt ∈ opResetTargets st.vm.pc prog.ops[st.vm.pc]! := by rw [hop]; exact List.mem_cons_self ..
          have hmemR_C : st.vm.pc + 1 ∈ opCfgTargets st.vm.pc prog.ops[st.vm.pc]! := by
            rw [hop]; exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
          have hmemR_R : st.vm.pc + 1 ∈ opResetTargets st.vm.pc prog.ops[st.vm.pc]! := by
            rw [hop]; exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
          refine ⟨fun hlt => hrc.2.2 st.vm.pc hpc_lt hru tgt hmemT_C hlt, ?_, ?_⟩
          · intro f hf hflt
            rcases array_push_mem_frames _ _ f hf with hold | rfl
            · exact hfr f hold hflt
            · exact ⟨hrc.2.2 st.vm.pc hpc_lt hru (st.vm.pc + 1) hmemR_C hflt,
                     computeEbbPreds_reset_multi prog reach hpc_lt hru hflt hmemR_R⟩
          · exact hreset_cache tgt (fun hlt => computeEbbPreds_reset_multi prog reach hpc_lt hru hlt hmemT_R)
        | callSyscall hash =>
          simp only [Insn.slots] at hs
          cases hsysC : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
          | halt _ _ => simp [hsysC] at hs
          | cont vm' =>
            simp only [hsysC, IrStepOutcome.cont.injEq] at hs; subst hs
            obtain ⟨_, hpc', hfr'⟩ := hsys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } vm' hwf1 hsysC
            dsimp only at hpc' hfr'
            have hmemR_C : st.vm.pc + 1 ∈ opCfgTargets st.vm.pc prog.ops[st.vm.pc]! := by
              rw [hop]; exact List.mem_singleton.mpr rfl
            have hmemR_R : st.vm.pc + 1 ∈ opResetTargets st.vm.pc prog.ops[st.vm.pc]! := by
              rw [hop]; exact List.mem_singleton.mpr rfl
            refine ⟨fun hlt => ?_, by change ∀ f ∈ vm'.frames, _; rw [hfr']; exact hfr, ?_⟩
            · dsimp only [IrState.clearWins] at hlt ⊢
              rw [hpc'] at hlt ⊢
              exact hrc.2.2 st.vm.pc hpc_lt hru (st.vm.pc + 1) hmemR_C hlt
            · change SlotCacheHolds vm' (inCacheAt prog.ops preds vm'.pc)
              rw [hpc']
              exact hreset_cache (st.vm.pc + 1) (fun hlt => computeEbbPreds_reset_multi prog reach hpc_lt hru hlt hmemR_R)
        | callReg r =>
          exact absurd hop (progHasCallReg_false_slot hno st.vm.pc r)
        | exit =>
          simp only at hs
          split at hs
          · rename_i hpos
            simp only [IrStepOutcome.cont.injEq] at hs; subst hs
            have hmemB := array_back_bang_mem_frames st.vm.frames hpos
            refine ⟨fun hlt => (hfr _ hmemB hlt).1,
                    fun f hf hflt => hfr f (array_pop_mem_frames st.vm.frames f hf) hflt, ?_⟩
            exact hreset_cache st.vm.frames.back!.returnPc (fun hlt => (hfr _ hmemB hlt).2)
          · cases hs
      | nop cost =>
        simp only [IrStepOutcome.cont.injEq] at hs; subst hs
        exact hprop_finish _ hop rfl (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) hcache
      | fusedCmpBranch _ _ =>
        simp only at hs; split at hs; · cases hs
        split at hs <;> cases hs
      | checkedWindow wbase minOff span writable body =>
        have hvw : ∀ lw, checkWindow st.vm.mem wbase (st.vm.getReg wbase) minOff span writable = some lw →
            WinValid { st.vm with cu := st.vm.cu - 1 } lw :=
          fun lw hlw => checkWindow_valid { st.vm with cu := st.vm.cu - 1 } wbase minOff span writable hlw
        cases body with
        | load w dst base off =>
          simp only [stepFastMemOp, fastMemLoad_eq_slow _ _ hvw, getReg_with_cu] at hs
          cases hl : st.vm.mem.load w (st.vm.getReg base + sextInt64 off.toInt) with
          | none => simp [hl] at hs
          | some v =>
            simp only [hl, IrStepOutcome.cont.injEq] at hs; subst hs
            apply hprop_finish _ hop rfl (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)
            simp only [transferSlotCache]
            by_cases hb : (base == 10) = true
            · simp only [hb, ↓reduceIte]
              have hb10 : base = 10 := beq_iff_eq.mp hb; subst hb10
              exact slotCacheHolds_recordLoadCache hwf hcache hl _ _
            · simp only [hb, Bool.false_eq_true, ↓reduceIte]
              exact slotCacheHolds_killRegCache hcache dst v _ _
        | storeReg w base src off =>
          simp only [stepFastMemOp, fastMemStore_eq_slow _ _ hvw, getReg_with_cu] at hs
          cases hst : st.vm.mem.store w (st.vm.getReg base + sextInt64 off.toInt) (st.vm.getReg src) with
          | none => simp [hst] at hs
          | some mem' =>
            simp only [hst, IrStepOutcome.cont.injEq] at hs; subst hs
            apply hprop_finish _ hop rfl (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)
            simp only [transferSlotCache]
            by_cases hb : (base == 10) = true
            · simp only [hb, ↓reduceIte]
              have hb10 : base = 10 := beq_iff_eq.mp hb; subst hb10
              exact slotCacheHolds_recordStoreRegCache hcache hst _ _
            · simp only [hb, Bool.false_eq_true, ↓reduceIte]; intro e he; cases he
        | storeImm w base off imm =>
          simp only [stepFastMemOp, fastMemStore_eq_slow _ _ hvw, getReg_with_cu] at hs
          cases hst : st.vm.mem.store w (st.vm.getReg base + sextInt64 off.toInt) (sext32To64 imm) with
          | none => simp [hst] at hs
          | some mem' =>
            simp only [hst, IrStepOutcome.cont.injEq] at hs; subst hs
            apply hprop_finish _ hop rfl (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)
            simp only [transferSlotCache]
            by_cases hb : (base == 10) = true
            · simp only [hb, ↓reduceIte]
              have hb10 : base = 10 := beq_iff_eq.mp hb; subst hb10
              exact slotCacheHolds_recordStoreImmCache hcache hst _ _
            · simp only [hb, Bool.false_eq_true, ↓reduceIte]; intro e he; cases he
      | fastMemLoad w dst base off =>
        simp only [stepFastMemOp, fastMemLoad_eq_slow _ _ hv1.1, getReg_with_cu] at hs
        cases hl : st.vm.mem.load w (st.vm.getReg base + sextInt64 off.toInt) with
        | none => simp [hl] at hs
        | some v =>
          simp only [hl, IrStepOutcome.cont.injEq] at hs; subst hs
          apply hprop_finish _ hop rfl (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)
          simp only [transferSlotCache]
          by_cases hb : (base == 10) = true
          · simp only [hb, ↓reduceIte]
            have hb10 : base = 10 := beq_iff_eq.mp hb; subst hb10
            exact slotCacheHolds_recordLoadCache hwf hcache hl _ _
          · simp only [hb, Bool.false_eq_true, ↓reduceIte]
            exact slotCacheHolds_killRegCache hcache dst v _ _
      | fastMemStoreReg w base src off =>
        simp only [stepFastMemOp, fastMemStore_eq_slow _ _ hv1.1, getReg_with_cu] at hs
        cases hst : st.vm.mem.store w (st.vm.getReg base + sextInt64 off.toInt) (st.vm.getReg src) with
        | none => simp [hst] at hs
        | some mem' =>
          simp only [hst, IrStepOutcome.cont.injEq] at hs; subst hs
          apply hprop_finish _ hop rfl (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)
          simp only [transferSlotCache]
          by_cases hb : (base == 10) = true
          · simp only [hb, ↓reduceIte]
            have hb10 : base = 10 := beq_iff_eq.mp hb; subst hb10
            exact slotCacheHolds_recordStoreRegCache hcache hst _ _
          · simp only [hb, Bool.false_eq_true, ↓reduceIte]; intro e he; cases he
      | fastMemStoreImm w base off imm =>
        simp only [stepFastMemOp, fastMemStore_eq_slow _ _ hv1.1, getReg_with_cu] at hs
        cases hst : st.vm.mem.store w (st.vm.getReg base + sextInt64 off.toInt) (sext32To64 imm) with
        | none => simp [hst] at hs
        | some mem' =>
          simp only [hst, IrStepOutcome.cont.injEq] at hs; subst hs
          apply hprop_finish _ hop rfl (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)
          simp only [transferSlotCache]
          by_cases hb : (base == 10) = true
          · simp only [hb, ↓reduceIte]
            have hb10 : base = 10 := beq_iff_eq.mp hb; subst hb10
            exact slotCacheHolds_recordStoreImmCache hcache hst _ _
          · simp only [hb, Bool.false_eq_true, ↓reduceIte]; intro e he; cases he
      | frameBump _ _ _ _ =>
        simp only [IrStepOutcome.cont.injEq] at hs; subst hs
        exact hprop_finish _ hop rfl (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)
          (fun _ he => by cases he)
      | fastStackLoad w dst off =>
        simp only [fastStackLoad_eq_slow _ _ hv1.2, getReg_with_cu] at hs
        cases hl : st.vm.mem.load w (st.vm.getReg 10 + sextInt64 off.toInt) with
        | none => simp [hl] at hs
        | some v =>
          simp only [hl, IrStepOutcome.cont.injEq] at hs; subst hs
          exact hprop_finish _ hop rfl (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)
            (slotCacheHolds_recordLoadCache hwf hcache hl _ _)
      | fastStackStoreReg w src off =>
        simp only [fastStackStore_eq_slow _ _ hv1.2, getReg_with_cu] at hs
        cases hst : st.vm.mem.store w (st.vm.getReg 10 + sextInt64 off.toInt) (st.vm.getReg src) with
        | none => simp [hst] at hs
        | some mem' =>
          simp only [hst, IrStepOutcome.cont.injEq] at hs; subst hs
          exact hprop_finish _ hop rfl (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)
            (slotCacheHolds_recordStoreRegCache hcache hst _ _)
      | fastStackStoreImm w off imm =>
        simp only [fastStackStore_eq_slow _ _ hv1.2, getReg_with_cu] at hs
        cases hst : st.vm.mem.store w (st.vm.getReg 10 + sextInt64 off.toInt) (sext32To64 imm) with
        | none => simp [hst] at hs
        | some mem' =>
          simp only [hst, IrStepOutcome.cont.injEq] at hs; subst hs
          exact hprop_finish _ hop rfl (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)
            (slotCacheHolds_recordStoreImmCache hcache hst _ _)

/-- **Universal Exact Consensus Soundness of Pass 3 (`forwardStackSpills_sound`):**
    Bit-for-bit `StepOutcome` equality (`=`, preserving exact `ExitCode`, `cu`, `GuestMem`, `frames`, `pc`,
    AND EVERY register `r0..r10`) for ALL `IrProg`! -/
theorem forwardStackSpills_sound (prog : IrProg) {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    runIrFuel (forwardStackSpills prog) sys fuel st = runIrFuel prog sys fuel st := by
  unfold forwardStackSpills
  by_cases hcall : progHasCallReg prog = true
  · simp [hcall]
  · simp only [hcall, Bool.false_eq_true, ↓reduceIte]
    have hno : progHasCallReg prog = false := Bool.eq_false_iff.mpr hcall
    let reach := computeReachable prog
    let preds := computeEbbPreds prog reach
    let n := prog.ops.size
    let prog' : IrProg := {
      prog with
      ops := forwardStackSpillsLoop prog.version prog.ops preds n 0
               (Array.emptyWithCapacity n) (Array.emptyWithCapacity n)
    }
    have hloop := forwardStackSpillsLoop_spec prog.version prog.ops preds n 0
      (Array.emptyWithCapacity n) (Array.emptyWithCapacity n)
      (by omega) (by simp) (by simp) (fun _ h => absurd h (Nat.not_lt_zero _))
    have hsz' : prog'.ops.size = prog.ops.size := hloop.1
    have hnone : ∀ p : Nat, prog'.ops[p]!.isNone = prog.ops[p]!.isNone := by
      intro p
      by_cases hp : p < prog.ops.size
      · change (forwardStackSpillsLoop prog.version prog.ops preds n 0
          (Array.emptyWithCapacity n) (Array.emptyWithCapacity n))[p]!.isNone = prog.ops[p]!.isNone
        rw [hloop.2 p hp, Option.isNone_map]
      · have hp' : ¬ p < prog'.ops.size := by omega
        rw [getElem!_neg prog'.ops p hp', getElem!_neg prog.ops p hp]
    have hrc : ReachClosed prog reach := computeReachable_closed prog
    have hps := computeEbbPreds_spec prog reach
    have hstrong : ∀ (bound f : Nat) (st1 st2 : IrState),
        f ≤ bound → st1.vm = st2.vm → IrStateValid st1 → IrStateValid st2 → RegsWf st2.vm →
        (st2.vm.pc < prog.ops.size → reach[st2.vm.pc]! = true) →
        (∀ fr ∈ st2.vm.frames, fr.returnPc < prog.ops.size →
          reach[fr.returnPc]! = true ∧ preds[fr.returnPc]! = .multi) →
        SlotCacheHolds st2.vm (inCacheAt prog.ops preds st2.vm.pc) →
        runIrState prog' sys f st1 = runIrState prog sys f st2 := by
      intro bound
      induction bound with
      | zero =>
        intro f st1 st2 hle hvm _ _ _ _ _ _
        have hf0 : f = 0 := by omega
        subst hf0; simp [runIrState, hvm]
      | succ b ih =>
        intro f st1 st2 hle hvm hv1 hv2 hwf2 hreach2 hfr2 hcache2
        cases f with
        | zero => simp [runIrState, hvm]
        | succ m =>
          have hstepEq :
              match stepIr prog' sys st1, stepIr prog sys st2 with
              | .halt c1 vm1, .halt c2 vm2 => c1 = c2 ∧ vm1 = vm2
              | .cont s1',    .cont s2'    => s1'.vm = s2'.vm
              | .contFused2 s1', .contFused2 s2' => s1'.vm = s2'.vm
              | _, _ => False := by
            by_cases hlt : st2.vm.pc < prog.ops.size
            · cases hop2 : prog.ops[st2.vm.pc]! with
              | none =>
                have hop1 : prog'.ops[st1.vm.pc]! = none := by
                  rw [hvm]
                  change (forwardStackSpillsLoop prog.version prog.ops preds n 0
                    (Array.emptyWithCapacity n) (Array.emptyWithCapacity n))[st2.vm.pc]! = none
                  rw [hloop.2 st2.vm.pc hlt, hop2]; rfl
                rw [stepIr_eq_of_same_slot (prog1 := prog') (prog2 := prog) sys st1 rfl rfl hnone (by rw [hop1, hvm, hop2])]
                exact stepIr_vm_eq_preserve prog sys hv1 hv2 hvm
              | some op =>
                have hop1 : prog'.ops[st1.vm.pc]! =
                    some (rewriteSpillOp prog.version (inCacheAt prog.ops preds st2.vm.pc) op) := by
                  rw [hvm]
                  change (forwardStackSpillsLoop prog.version prog.ops preds n 0
                    (Array.emptyWithCapacity n) (Array.emptyWithCapacity n))[st2.vm.pc]! = _
                  rw [hloop.2 st2.vm.pc hlt, hop2]; rfl
                exact rewriteSpillOp_step_eq prog' prog sys (inCacheAt prog.ops preds st2.vm.pc) op
                  hv1 hv2 hvm rfl rfl hnone hcache2 hop1 hop2
            · have hop1 : prog'.ops[st1.vm.pc]! = none := by
                rw [hvm, getElem!_neg prog'.ops st2.vm.pc (by omega)]; rfl
              have hop2 : prog.ops[st2.vm.pc]! = none := getElem!_neg prog.ops st2.vm.pc hlt
              rw [stepIr_eq_of_same_slot (prog1 := prog') (prog2 := prog) sys st1 rfl rfl hnone (by rw [hop1, hvm, hop2])]
              exact stepIr_vm_eq_preserve prog sys hv1 hv2 hvm
          simp only [runIrState]
          cases h1 : stepIr prog' sys st1 with
          | halt c1 vm1 =>
            cases h2 : stepIr prog sys st2 with
            | halt c2 vm2 =>
              simp only [h1, h2] at hstepEq
              rcases hstepEq with ⟨rfl, rfl⟩; rfl
            | cont _ | contFused2 _ => simp only [h1, h2] at hstepEq
          | cont st1' =>
            cases h2 : stepIr prog sys st2 with
            | cont st2' =>
              simp only [h1, h2] at hstepEq
              obtain ⟨hreach', hfr', hcache'⟩ :=
                stepIr_ebb_preserve prog hsys hno hv2 hwf2 hreach2 hfr2 hcache2 (Or.inl h2)
              exact ih m st1' st2' (by omega) hstepEq
                ((stepIr_preserves_valid prog' sys hv1).1 h1)
                ((stepIr_preserves_valid prog sys hv2).1 h2)
                ((stepIr_preserves_regsWf prog hsys.toSyscallWf hwf2).1 h2)
                hreach' hfr' hcache'
            | halt _ _ | contFused2 _ => simp only [h1, h2] at hstepEq
          | contFused2 st1' =>
            cases h2 : stepIr prog sys st2 with
            | contFused2 st2' =>
              simp only [h1, h2] at hstepEq
              cases m with
              | zero => simp [hvm]
              | succ m' =>
                obtain ⟨hreach', hfr', hcache'⟩ :=
                  stepIr_ebb_preserve prog hsys hno hv2 hwf2 hreach2 hfr2 hcache2 (Or.inr h2)
                exact ih m' st1' st2' (by omega) hstepEq
                  ((stepIr_preserves_valid prog' sys hv1).2 h1)
                  ((stepIr_preserves_valid prog sys hv2).2 h2)
                  ((stepIr_preserves_regsWf prog hsys.toSyscallWf hwf2).2 h2)
                  hreach' hfr' hcache'
            | halt _ _ | cont _ => simp only [h1, h2] at hstepEq
    apply hstrong fuel fuel { vm := st } { vm := st } (Nat.le_refl _) rfl
      (irStateValid_init st) (irStateValid_init st) hwf
      (fun hlt => by rw [hentry] at hlt ⊢; exact hrc.2.1 hlt)
      (fun fr hmem => by rw [hframes] at hmem; simp at hmem)
    · unfold inCacheAt
      by_cases hlt : st.pc < prog.ops.size
      · rw [hentry] at hlt ⊢
        rw [hps.2.1 hlt]; intro e he; cases he
      · have hneg : preds[st.pc]! = .none := by
          rw [getElem!_neg preds st.pc (by rw [hps.1]; exact hlt)]; rfl
        rw [hneg]; intro e he; cases he

/-! ## Section 6: Composed `spillForward` Pipeline, Overwritten Dead-Spill Elimination & Telemetry -/

/-! ### 6.1 Composed `spillForward` & Whole-Pipeline Universal Soundness -/

/-- **Composed `O(N)` Verified Spill-Forwarding Pass (`spillForward`):**
    1. `renameDeadSpillWebs` — live-web dead-register renaming across clobbers (`SuperInsn.computeLiveness`)
    2. `cacheSpillsInNops` — zero-overhead dead `.nop 1` spill caching into dead registers
    3. `forwardStackSpills` — 1-pass EBB stack store-to-load spill forwarding across guard branches
       and redundant same-value stack-spill elimination across all 4 `MemWidth`s (`.b1/.b2/.b4/.b8`). -/
def spillForward (prog : IrProg) : IrProg :=
  forwardStackSpills (cacheSpillsInNops (renameDeadSpillWebs prog))

/-- Full IR optimization pipeline extended with `spillForward`:
    `peephole >>> windowedRce >>> dynamicFrame >>> spillForward`. -/
def optimizeIrWithSpillForward (prog : IrProg) : IrProg :=
  spillForward (optimizeIr prog)

/-- End-to-end verified sBPF `v0..v3` optimizer with `spillForward`:
    `liftSbpf >>> peephole >>> windowedRce >>> dynamicFrame >>> spillForward`. -/
def optimizeSbpfWithSpillForward (prog : VerifiedProgram) : IrProg :=
  spillForward (optimizeSbpf prog)

theorem renameDeadSpillWebs_entryPc (prog : IrProg) :
    (renameDeadSpillWebs prog).entryPc = prog.entryPc := by
  unfold renameDeadSpillWebs
  split
  · rfl
  · dsimp only; split <;> rfl

theorem cacheSpillsInNops_entryPc (prog : IrProg) :
    (cacheSpillsInNops prog).entryPc = prog.entryPc := rfl

theorem forwardStackSpills_entryPc (prog : IrProg) :
    (forwardStackSpills prog).entryPc = prog.entryPc := by
  unfold forwardStackSpills; split <;> rfl

theorem spillForward_entryPc (prog : IrProg) :
    (spillForward prog).entryPc = prog.entryPc := by
  unfold spillForward
  rw [forwardStackSpills_entryPc, cacheSpillsInNops_entryPc, renameDeadSpillWebs_entryPc]

private theorem tryFuseAt_entryPc (prog p' : IrProg) (k : Nat)
    (h : Trjitt.Pass.Peephole.tryFuseAt prog k = some p') :
    p'.entryPc = prog.entryPc := by
  unfold Trjitt.Pass.Peephole.tryFuseAt at h
  split at h
  · split at h
    · split at h
      · injection h with h; subst h; rfl
      · cases h
    · cases h
  · cases h

private theorem fuseCmpBranchAux_entryPc : ∀ (k : Nat) (prog : IrProg),
    (Trjitt.Pass.Peephole.fuseCmpBranchAux k prog).entryPc = prog.entryPc
  | 0, _ => rfl
  | k + 1, prog => by
    unfold Trjitt.Pass.Peephole.fuseCmpBranchAux
    dsimp only
    cases h : Trjitt.Pass.Peephole.tryFuseAt prog k with
    | none => exact fuseCmpBranchAux_entryPc k prog
    | some p' =>
      rw [fuseCmpBranchAux_entryPc k p']
      exact tryFuseAt_entryPc prog p' k h

private theorem optimizeIr_entryPc (prog : IrProg) :
    (optimizeIr prog).entryPc = prog.entryPc := by
  unfold optimizeIr Trjitt.Pass.DynamicFrame.dynamicFrame Trjitt.Pass.WindowedRce.windowedRce
    Trjitt.Pass.Peephole.peephole Trjitt.Pass.Peephole.fuseCmpBranch
    Trjitt.Pass.Peephole.elimIdentities
  split
  · exact fuseCmpBranchAux_entryPc _ _
  · exact fuseCmpBranchAux_entryPc _ _

/-- **Crown Universal (`∀ prog`) Exact Consensus Soundness Theorem (`spillForward_sound`):**
    Preserves exact `ExitCode`, exact remaining Solana compute units `cu`, exact `GuestMem`,
    exact `frames`, exact `pc`, and exact return register `r0` (on `.halt .ok`) for ALL `IrProg`! -/
theorem spillForward_sound (prog : IrProg) {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq (runIrFuel (spillForward prog) sys fuel st) (runIrFuel prog sys fuel st) := by
  unfold spillForward
  have hent2 : st.pc = (cacheSpillsInNops (renameDeadSpillWebs prog)).entryPc := by
    rw [cacheSpillsInNops_entryPc, renameDeadSpillWebs_entryPc]; exact hentry
  rw [forwardStackSpills_sound _ hsys fuel st hwf hent2 hframes]
  exact (cacheSpillsInNops_sound _ sys fuel st).trans
    (renameDeadSpillWebs_sound prog hsys fuel st hwf hentry hframes)

/-- Specialized universal theorem for `defaultSyscallHandler`. -/
theorem spillForward_sound_default (prog : IrProg) (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq
      (runIrFuel (spillForward prog) defaultSyscallHandler fuel st)
      (runIrFuel prog defaultSyscallHandler fuel st) :=
  spillForward_sound prog defaultSyscallHandler_pcWf fuel st hwf hentry hframes

/-! ### 6.2 Syscall-Free Programs Corollary (`spillForward_sound_noSyscall`) -/

private theorem stepIr_eq_of_noSyscall (prog : IrProg) (sys1 sys2 : SyscallHandler)
    (hno : ∀ (p : Nat) hash, prog.ops[p]! ≠ some (IrOp.sbpf (.callSyscall hash))) (st : IrState) :
    stepIr prog sys1 st = stepIr prog sys2 st := by
  unfold stepIr
  split; · rfl
  split; · rfl
  cases hop : prog.ops[st.vm.pc]! with
  | none => rfl
  | some op =>
    cases op with
    | sbpf insn =>
      cases insn with
      | callSyscall hash => exact absurd hop (hno st.vm.pc hash)
      | _ => rfl
    | _ => rfl

private theorem runIrState_eq_of_noSyscall (prog : IrProg) (sys1 sys2 : SyscallHandler)
    (hno : ∀ (p : Nat) hash, prog.ops[p]! ≠ some (IrOp.sbpf (.callSyscall hash))) :
    ∀ (bound f : Nat) (st : IrState), f ≤ bound →
      runIrState prog sys1 f st = runIrState prog sys2 f st
  | 0, f, st, hle => by
    have hf : f = 0 := by omega
    subst hf; rfl
  | b + 1, f, st, hle => by
    cases f with
    | zero => rfl
    | succ m =>
      simp only [runIrState, stepIr_eq_of_noSyscall prog sys1 sys2 hno st]
      cases stepIr prog sys2 st with
      | halt _ _ => rfl
      | cont st' => exact runIrState_eq_of_noSyscall prog sys1 sys2 hno b m st' (by omega)
      | contFused2 st' =>
        cases m with
        | zero => rfl
        | succ m' => exact runIrState_eq_of_noSyscall prog sys1 sys2 hno b m' st' (by omega)

private theorem renameRegOp_ne_callSyscall (rOld rFree : Reg) (op : IrOp) (hash : UInt32)
    (hne : op ≠ .sbpf (.callSyscall hash)) :
    renameRegOp rOld rFree op ≠ .sbpf (.callSyscall hash) := by
  cases op with
  | sbpf insn =>
    cases insn with
    | callSyscall h => intro heq; simp [renameRegOp] at heq; subst heq; exact hne rfl
    | _ => intro heq; simp [renameRegOp] at heq
  | _ => intro heq; simp [renameRegOp] at heq

private theorem rewriteSpillOp_ne_callSyscall (ver : Version) (cache : SlotCache) (op : IrOp) (hash : UInt32)
    (hne : op ≠ .sbpf (.callSyscall hash)) :
    rewriteSpillOp ver cache op ≠ .sbpf (.callSyscall hash) := by
  have hload : ∀ (w : MemWidth) (dst : Reg) (off : Int16) (orig : IrOp),
      orig ≠ .sbpf (.callSyscall hash) →
      forwardStackLoadOp ver cache w dst off orig ≠ .sbpf (.callSyscall hash) := by
    intro w dst off orig ho
    unfold forwardStackLoadOp
    cases findSlot off w cache with
    | none => exact ho
    | some e =>
      dsimp only
      split
      · intro h; cases h
      · cases findFirstSetReg e.exactRegs with
        | some _ => intro h; cases h
        | none =>
          cases e.immVal with
          | some _ => cases w <;> (intro h; cases h)
          | none =>
            cases w with
            | b8 => exact ho
            | b1 =>
              dsimp only; split
              · intro h; cases h
              · exact ho
            | b2 =>
              dsimp only; split
              · intro h; cases h
              · exact ho
            | b4 =>
              dsimp only; split
              · cases findFirstSetReg e.rawRegs with
                | some _ => intro h; cases h
                | none => exact ho
              · split
                · intro h; cases h
                · exact ho
  have hstR : ∀ (w : MemWidth) (src : Reg) (off : Int16) (orig : IrOp),
      orig ≠ .sbpf (.callSyscall hash) →
      elimRedundantStoreRegOp cache w src off orig ≠ .sbpf (.callSyscall hash) := by
    intro w src off orig ho
    unfold elimRedundantStoreRegOp
    cases findSlot off w cache with
    | none => exact ho
    | some _ =>
      dsimp only; split
      · intro h; cases h
      · exact ho
  have hstI : ∀ (w : MemWidth) (off : Int16) (imm : Int32) (orig : IrOp),
      orig ≠ .sbpf (.callSyscall hash) →
      elimRedundantStoreImmOp cache w off imm orig ≠ .sbpf (.callSyscall hash) := by
    intro w off imm orig ho
    unfold elimRedundantStoreImmOp
    cases findSlot off w cache with
    | none => exact ho
    | some e =>
      dsimp only
      cases e.immVal with
      | none => exact ho
      | some _ =>
        dsimp only; split
        · intro h; cases h
        · exact ho
  cases op with
  | sbpf insn =>
    cases insn with
    | ldx w dst base off =>
      dsimp only [rewriteSpillOp]; split
      · exact hload w dst off _ hne
      · exact hne
    | stx w base src off =>
      dsimp only [rewriteSpillOp]; split
      · exact hstR w src off _ hne
      · exact hne
    | stImm w base off imm =>
      dsimp only [rewriteSpillOp]; split
      · exact hstI w off imm _ hne
      · exact hne
    | _ => exact hne
  | fastStackLoad w dst off => exact hload w dst off _ hne
  | fastStackStoreReg w src off => exact hstR w src off _ hne
  | fastStackStoreImm w off imm => exact hstI w off imm _ hne
  | fastMemLoad w dst base off =>
    dsimp only [rewriteSpillOp]; split
    · exact hload w dst off _ hne
    · exact hne
  | fastMemStoreReg w base src off =>
    dsimp only [rewriteSpillOp]; split
    · exact hstR w src off _ hne
    · exact hne
  | fastMemStoreImm w base off imm =>
    dsimp only [rewriteSpillOp]; split
    · exact hstI w off imm _ hne
    · exact hne
  | checkedWindow _ _ _ _ body =>
    cases body with
    | load w dst base off =>
      dsimp only [rewriteSpillOp]; split
      · exact hload w dst off _ hne
      · exact hne
    | storeReg w base src off =>
      dsimp only [rewriteSpillOp]; split
      · exact hstR w src off _ hne
      · exact hne
    | storeImm w base off imm =>
      dsimp only [rewriteSpillOp]; split
      · exact hstI w off imm _ hne
      · exact hne
  | _ => exact hne

private theorem spillForward_noSyscall_slots {prog : IrProg}
    (hno : progHasCallSyscall prog = false) :
    ∀ (p : Nat) hash, (spillForward prog).ops[p]! ≠ some (IrOp.sbpf (.callSyscall hash)) := by
  have h0 : ∀ (p : Nat) hash, prog.ops[p]! ≠ some (IrOp.sbpf (.callSyscall hash)) :=
    progHasCallSyscall_false_slot hno
  have h1 : ∀ (p : Nat) hash, (renameDeadSpillWebs prog).ops[p]! ≠ some (IrOp.sbpf (.callSyscall hash)) := by
    intro p hash
    unfold renameDeadSpillWebs
    by_cases hc : progHasCallReg prog = true
    · simp only [hc, ↓reduceIte]; exact h0 p hash
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      let lb := (computeSpillLiveness prog).1
      let la := (computeSpillLiveness prog).2
      let wm := buildWebMapLoop prog.ops lb la (computeSafeLeaders prog) prog.ops.size 0 0#16 (Array.replicate prog.ops.size none)
      change (if webMapValidBool prog lb la (computeSafeLeaders prog) wm then
          { prog with ops := applyWebMapLoop prog.ops wm prog.ops.size 0 (Array.emptyWithCapacity prog.ops.size) }
        else prog).ops[p]! ≠ some (IrOp.sbpf (.callSyscall hash))
      split
      · have hlp := applyWebMapLoop_spec prog.ops wm prog.ops.size 0 (Array.emptyWithCapacity prog.ops.size)
          (by omega) (by simp) (fun _ h => absurd h (Nat.not_lt_zero _))
        change (applyWebMapLoop prog.ops wm prog.ops.size 0 (Array.emptyWithCapacity prog.ops.size))[p]! ≠ _
        by_cases hp : p < prog.ops.size
        · rw [hlp.2 p hp]
          cases hw : wm[p]! with
          | none => exact h0 p hash
          | some w =>
            cases hop : prog.ops[p]! with
            | none => simp
            | some op =>
              simp only [Option.map_some]
              intro heq; injection heq with heq
              exact renameRegOp_ne_callSyscall w.rOld w.rFree op hash
                (fun h => h0 p hash (by rw [hop, h])) heq
        · rw [getElem!_neg _ p (by rw [hlp.1]; exact hp)]; intro h; cases h
      · exact h0 p hash
  have h2 : ∀ (p : Nat) hash, (cacheSpillsInNops (renameDeadSpillWebs prog)).ops[p]! ≠ some (IrOp.sbpf (.callSyscall hash)) := by
    intro p hash
    let p1 := renameDeadSpillWebs prog
    have hlp := cacheSpillsInNopsLoop_spec p1.ops (liveRegsAfter p1) (computeSafeLeaders p1)
      p1.ops.size 0 0#16 (Array.emptyWithCapacity p1.ops.size)
      (by omega) (by simp) (fun _ h => absurd h (Nat.not_lt_zero _))
    change (cacheSpillsInNopsLoop p1.ops (liveRegsAfter p1) (computeSafeLeaders p1)
      p1.ops.size 0 0#16 (Array.emptyWithCapacity p1.ops.size))[p]! ≠ _
    by_cases hp : p < p1.ops.size
    · rcases hlp.2 p hp with heq | ⟨_, _, _, heq, _⟩
      · rw [heq]; exact h1 p hash
      · rw [heq]; intro hc; cases hc
    · rw [getElem!_neg _ p (by rw [hlp.1]; exact hp)]; intro h; cases h
  intro p hash
  let p2 := cacheSpillsInNops (renameDeadSpillWebs prog)
  change (forwardStackSpills p2).ops[p]! ≠ _
  unfold forwardStackSpills
  by_cases hc : progHasCallReg p2 = true
  · simp only [hc, ↓reduceIte]; exact h2 p hash
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    let preds := computeEbbPreds p2 (computeReachable p2)
    have hlp := forwardStackSpillsLoop_spec p2.version p2.ops preds p2.ops.size 0
      (Array.emptyWithCapacity p2.ops.size) (Array.emptyWithCapacity p2.ops.size)
      (by omega) (by simp) (by simp) (fun _ h => absurd h (Nat.not_lt_zero _))
    change (forwardStackSpillsLoop p2.version p2.ops preds p2.ops.size 0
      (Array.emptyWithCapacity p2.ops.size) (Array.emptyWithCapacity p2.ops.size))[p]! ≠ _
    by_cases hp : p < p2.ops.size
    · rw [hlp.2 p hp]
      cases hop : p2.ops[p]! with
      | none => simp
      | some op =>
        simp only [Option.map_some]
        intro heq; injection heq with heq
        exact rewriteSpillOp_ne_callSyscall p2.version (inCacheAt p2.ops preds p) op hash
          (fun h => h2 p hash (by rw [hop, h])) heq
    · rw [getElem!_neg _ p (by rw [hlp.1]; exact hp)]; intro h; cases h

/-- **Universal Syscall-Free Soundness (`spillForward_sound_noSyscall`):**
    When `prog` contains no `callSyscall`, `spillForward_sound` holds for ANY `sys : SyscallHandler`
    (zero extra `SyscallPcWf` requirement!). -/
theorem spillForward_sound_noSyscall (prog : IrProg) (hno : progHasCallSyscall prog = false)
    (sys : SyscallHandler) (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq (runIrFuel (spillForward prog) sys fuel st) (runIrFuel prog sys fuel st) := by
  have h1 : runIrFuel (spillForward prog) sys fuel st =
            runIrFuel (spillForward prog) defaultSyscallHandler fuel st :=
    runIrState_eq_of_noSyscall (spillForward prog) sys defaultSyscallHandler
      (spillForward_noSyscall_slots hno) fuel fuel { vm := st } (Nat.le_refl _)
  have h2 : runIrFuel prog sys fuel st =
            runIrFuel prog defaultSyscallHandler fuel st :=
    runIrState_eq_of_noSyscall prog sys defaultSyscallHandler
      (progHasCallSyscall_false_slot hno) fuel fuel { vm := st } (Nat.le_refl _)
  rw [h1, h2]
  exact spillForward_sound_default prog fuel st hwf hentry hframes

/-- **Full IR Pipeline + SpillForward Soundness (`optimizeIrWithSpillForward_sound`):**
    `peephole >>> windowedRce >>> dynamicFrame >>> spillForward` preserves exact `OutcomeObsEq`! -/
theorem optimizeIrWithSpillForward_sound (prog : IrProg) {sys : SyscallHandler}
    (hsys : SyscallPcWf sys) (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq (runIrFuel (optimizeIrWithSpillForward prog) sys fuel st) (runIrFuel prog sys fuel st) := by
  unfold optimizeIrWithSpillForward
  have hent' : st.pc = (optimizeIr prog).entryPc := by rw [optimizeIr_entryPc]; exact hentry
  exact (spillForward_sound (optimizeIr prog) hsys fuel st hwf hent' hframes).trans
    (optimizeIr_sound prog hsys.toSyscallWf fuel st hwf)

/-- **End-to-End sBPF `v0..v3` + SpillForward Crown Theorem (`optimizeSbpfWithSpillForward_sound`):**
    For ALL sBPF `v0..v3` programs `prog : VerifiedProgram`, executing
    `liftSbpf >>> peephole >>> windowedRce >>> dynamicFrame >>> spillForward` from `prog.entryPc`
    with empty call stack preserves 100% exact Solana consensus semantics (`ExitCode`, `cu`,
    `GuestMem`, `frames`, `pc`, `r0`)! -/
theorem optimizeSbpfWithSpillForward_sound (prog : VerifiedProgram) {sys : SyscallHandler}
    (hsys : SyscallPcWf sys) (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq (runIrFuel (optimizeSbpfWithSpillForward prog) sys fuel st)
                 (Sbpf.runFuel prog sys fuel st) := by
  unfold optimizeSbpfWithSpillForward optimizeSbpf
  have h := optimizeIrWithSpillForward_sound (liftSbpf prog) hsys fuel st hwf hentry hframes
  rw [liftSbpf_exact] at h
  exact h

theorem optimizeSbpfWithSpillForward_sound_default (prog : VerifiedProgram) (fuel : Nat)
    (st : VmState) (hwf : RegsWf st) (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq
      (runIrFuel (optimizeSbpfWithSpillForward prog) defaultSyscallHandler fuel st)
      (Sbpf.runFuel prog defaultSyscallHandler fuel st) :=
  optimizeSbpfWithSpillForward_sound prog defaultSyscallHandler_pcWf fuel st hwf hentry hframes

/-! ### 6.3 Overwritten Dead-Spill Elimination (`elimOverwrittenSpills`) & Exact Overwrite Collapse Soundness -/

/-- Extract `(off, w)` if `op` is a stack store `[r10 + off, w)`. -/
def opStackStoreSlot : IrOp → Option (Int16 × MemWidth)
  | .sbpf (.stx w base _ off) | .sbpf (.stImm w base off _)
  | .fastMemStoreReg w base _ off | .fastMemStoreImm w base off _
  | .checkedWindow _ _ _ _ (.storeReg w base _ off)
  | .checkedWindow _ _ _ _ (.storeImm w base off _) =>
    if base == 10 then some (off, w) else none
  | .fastStackStoreReg w _ off | .fastStackStoreImm w off _ => some (off, w)
  | _ => none

/-- Extract `(dst, off, w)` if `op` is a stack load `dst := [r10 + off, w)`. -/
def opStackLoadSlot : IrOp → Option (Reg × Int16 × MemWidth)
  | .sbpf (.ldx w dst base off) | .fastMemLoad w dst base off
  | .checkedWindow _ _ _ _ (.load w dst base off) =>
    if base == 10 then some (dst, off, w) else none
  | .fastStackLoad w dst off => some (dst, off, w)
  | _ => none

/-- Check whether `op` is a straight-line non-aliasing instruction w.r.t. stack slot `(off, w)`
    (pure register op not writing `r10`, `.nop`, or disjoint `[r10 + off', w']` load not writing `r10`). -/
def isNonInterferingStraightOp (off : Int16) (w : MemWidth) : IrOp → Bool
  | .sbpf (.alu64Imm _ dst _) | .sbpf (.alu64Reg _ dst _)
  | .sbpf (.alu32Imm _ dst _) | .sbpf (.alu32Reg _ dst _)
  | .sbpf (.endian _ dst) => dst != 10
  | .nop _ => true
  | .sbpf (.ldx w' dst base off') | .fastMemLoad w' dst base off'
  | .checkedWindow _ _ _ _ (.load w' dst base off') =>
    base == 10 && dst != 10 && slotDisjoint off' w' off w
  | .fastStackLoad w' dst off' =>
    dst != 10 && slotDisjoint off' w' off w
  | _ => false

/-- Strictly `O(N)` backward basic-block scan eliminating dead overwritten stack spills
    (`stx/stImm [r10 + off, w)` overwritten by a later same-`(off, w)` stack store in the
    same basic block with no intervening reads, aliasing writes, or control flow). -/
def elimOverwrittenSpillsLoop (ops : Array (Option IrOp)) (leaders : Array Bool) :
    Nat → List (Int16 × MemWidth) → Array (Option IrOp) → Array (Option IrOp)
  | 0, _, out => out
  | i + 1, mustWrite, out =>
    let (slot', mw1) :=
      match ops[i]! with
      | none => (none, [])
      | some op =>
        match opStackStoreSlot op with
        | some (off, w) =>
          if mustWrite.any (fun p => p.1 == off && p.2 == w) then
            (some (.nop 1), mustWrite)
          else
            (some op, ((off, w) :: mustWrite).take maxTrackedSlots)
        | none =>
          match opStackLoadSlot op with
          | some (dst, off', w') =>
            if dst == 10 then (some op, [])
            else (some op, mustWrite.filter fun p => slotDisjoint off' w' p.1 p.2)
          | none =>
            match op with
            | .sbpf (.alu64Imm _ dst _) | .sbpf (.alu64Reg _ dst _)
            | .sbpf (.alu32Imm _ dst _) | .sbpf (.alu32Reg _ dst _)
            | .sbpf (.endian _ dst) =>
              (some op, if dst == 10 then [] else mustWrite)
            | .nop _ => (some op, mustWrite)
            | _ => (some op, [])
    let mwNext := if leaders[i]! then [] else mw1
    elimOverwrittenSpillsLoop ops leaders i mwNext (out.set! i slot')

/-- **Overwritten Dead-Spill Elimination Pass (`elimOverwrittenSpills`):**
    Strictly `O(N)` single backward scan over basic blocks replacing dead overwritten
    stack stores with `.nop 1`. Note: unlike `spillForward` (which is exact at EVERY
    intermediate `cu`/`fuel` boundary), eliminating an overwritten different-value store
    collapses exact `GuestMem` equality upon executing the overwriting store
    (`elimOverwrittenSpills_pair_sound`, via `GuestMem.store_overwrite_same`). -/
def elimOverwrittenSpills (prog : IrProg) : IrProg :=
  let leaders := computeSafeLeaders prog
  let ops' := elimOverwrittenSpillsLoop prog.ops leaders prog.ops.size [] prog.ops
  { prog with ops := ops' }

/-- Intermediate-store relation: `s2` agrees with `s1` on all registers, `pc`, `cu`, `frames`,
    while `s2.mem` differs from `s1.mem` ONLY by a pending store `(w, vaddr, v1)` (`s1.mem.store w vaddr v1 = some s2.mem`). -/
def PendingStoreEq (w : MemWidth) (off : Int16) (s1 s2 : VmState) : Prop :=
  s1.regs = s2.regs ∧ s1.pc = s2.pc ∧ s1.cu = s2.cu ∧ s1.frames = s2.frames ∧
  ∃ v1 : UInt64, s1.mem.store w (s1.getReg 10 + sextInt64 off.toInt) v1 = some s2.mem

private theorem stepIr_pendingStoreEq_preserve (prog1 prog2 : IrProg) (sys : SyscallHandler)
    (w : MemWidth) (off : Int16) (op : IrOp)
    {st1 st2 st2' : IrState} (hv1 : IrStateValid st1) (hv2 : IrStateValid st2)
    (hver : prog1.version = prog2.version) (hslots : prog1.numSlots = prog2.numSlots)
    (hni : isNonInterferingStraightOp off w op = true)
    (hop1 : prog1.ops[st1.vm.pc]! = some op) (hop2 : prog2.ops[st2.vm.pc]! = some op)
    (hpend : PendingStoreEq w off st1.vm st2.vm)
    (h2 : stepIr prog2 sys st2 = .cont st2') :
    ∃ st1', stepIr prog1 sys st1 = .cont st1' ∧
      st1'.vm.pc = st2.vm.pc + 1 ∧ st2'.vm.pc = st2.vm.pc + 1 ∧
      PendingStoreEq w off st1'.vm st2'.vm := by
  obtain ⟨hregs, hpc, hcu_eq, hfr, v1, hst12⟩ := hpend
  have hget : ∀ r : Reg, st1.vm.getReg r = st2.vm.getReg r := fun r => by
    unfold VmState.getReg; rw [hregs]
  have hcu_nle : ¬ (st2.vm.cu ≤ 0) := by
    intro h; unfold stepIr at h2; simp [h] at h2
  have hpc_nlt : ¬ (st2.vm.pc ≥ prog2.numSlots) := by
    intro h; unfold stepIr at h2; simp [hcu_nle, h] at h2
  have hcu1 : ¬ (st1.vm.cu ≤ 0) := by rw [hcu_eq]; exact hcu_nle
  have hpc1 : ¬ (st1.vm.pc ≥ prog1.numSlots) := by rw [hpc, hslots]; exact hpc_nlt
  have hv1' : IrStateValid { st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } } :=
    irStateValid_with_cu_pc hv1 (st1.vm.cu - 1) st1.vm.pc
  have hv2' : IrStateValid { st2 with vm := { st2.vm with cu := st2.vm.cu - 1 } } :=
    irStateValid_with_cu_pc hv2 (st2.vm.cu - 1) st2.vm.pc
  have hsetReg_pend : ∀ (dst : Reg) (val : UInt64), dst ≠ 10 →
      PendingStoreEq w off
        { ({ st1.vm with cu := st1.vm.cu - 1 }).setReg dst val with pc := st1.vm.pc + 1 }
        { ({ st2.vm with cu := st2.vm.cu - 1 }).setReg dst val with pc := st2.vm.pc + 1 } := by
    intro dst val hne
    refine ⟨by simp [VmState.setReg, hregs], by dsimp only; rw [hpc], by simp [VmState.setReg, hcu_eq], hfr, v1, ?_⟩
    change st1.vm.mem.store w ((st1.vm.setReg dst val).getReg 10 + sextInt64 off.toInt) v1 = some st2.vm.mem
    rw [vmState_getReg_setReg_ne st1.vm dst 10 val hne.symm]; exact hst12
  have hload_finish : ∀ (w' : MemWidth) (dst : Reg) (off' : Int16)
      (w1New w2New : Option LiveWindow),
      dst ≠ 10 → slotDisjoint off' w' off w = true →
      (match st1.vm.mem.load w' (st1.vm.getReg 10 + sextInt64 off'.toInt) with
       | none => IrStepOutcome.halt .accessViolation { st1.vm with cu := st1.vm.cu - 1 }
       | some v => IrStepOutcome.cont ({ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 }, win := w1New }.setReg dst v (st1.vm.pc + 1))) = stepIr prog1 sys st1 →
      (match st2.vm.mem.load w' (st2.vm.getReg 10 + sextInt64 off'.toInt) with
       | none => IrStepOutcome.halt .accessViolation { st2.vm with cu := st2.vm.cu - 1 }
       | some v => IrStepOutcome.cont ({ st2 with vm := { st2.vm with cu := st2.vm.cu - 1 }, win := w2New }.setReg dst v (st2.vm.pc + 1))) = IrStepOutcome.cont st2' →
      ∃ st1', stepIr prog1 sys st1 = .cont st1' ∧
        st1'.vm.pc = st2.vm.pc + 1 ∧ st2'.vm.pc = st2.vm.pc + 1 ∧
        PendingStoreEq w off st1'.vm st2'.vm := by
    intro w' dst off' w1New w2New hne hdisj h1m h2m
    have hldEq : st2.vm.mem.load w' (st2.vm.getReg 10 + sextInt64 off'.toInt) =
                 st1.vm.mem.load w' (st1.vm.getReg 10 + sextInt64 off'.toInt) := by
      rw [← hget 10]
      exact GuestMem.load_of_store_disjoint_offset hdisj hst12
    rw [hldEq] at h2m
    cases hl : st1.vm.mem.load w' (st1.vm.getReg 10 + sextInt64 off'.toInt) with
    | none => simp [hl] at h2m
    | some v =>
      simp only [hl, IrStepOutcome.cont.injEq] at h2m; subst h2m
      simp only [hl] at h1m
      refine ⟨_, h1m.symm, by simp [IrState.setReg, hpc], by simp [IrState.setReg], hsetReg_pend dst v hne⟩
  cases op with
  | sbpf insn =>
    cases insn with
    | alu64Imm aop dst imm =>
      simp only [isNonInterferingStraightOp, bne_iff_ne] at hni
      simp only [stepIr, hcu_nle, hpc_nlt, hop2, ↓reduceIte, stepSbpfIr, Insn.slots, getReg_with_cu] at h2
      cases hev : evalAlu64 prog2.version aop true (st2.vm.getReg dst) (sext32To64 imm) with
      | none => simp [hev] at h2
      | some v =>
        simp only [hev, IrStepOutcome.cont.injEq] at h2; subst h2
        exact ⟨{ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }.setReg dst v (st1.vm.pc + 1),
          by simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, stepSbpfIr, Insn.slots, getReg_with_cu, hver, hget, hev],
          by simp [IrState.setReg, hpc], by simp [IrState.setReg], hsetReg_pend dst v hni⟩
    | alu64Reg aop dst src =>
      simp only [isNonInterferingStraightOp, bne_iff_ne] at hni
      simp only [stepIr, hcu_nle, hpc_nlt, hop2, ↓reduceIte, stepSbpfIr, Insn.slots, getReg_with_cu] at h2
      cases hev : evalAlu64 prog2.version aop false (st2.vm.getReg dst) (st2.vm.getReg src) with
      | none => simp [hev] at h2
      | some v =>
        simp only [hev, IrStepOutcome.cont.injEq] at h2; subst h2
        exact ⟨{ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }.setReg dst v (st1.vm.pc + 1),
          by simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, stepSbpfIr, Insn.slots, getReg_with_cu, hver, hget, hev],
          by simp [IrState.setReg, hpc], by simp [IrState.setReg], hsetReg_pend dst v hni⟩
    | alu32Imm aop dst imm =>
      simp only [isNonInterferingStraightOp, bne_iff_ne] at hni
      simp only [stepIr, hcu_nle, hpc_nlt, hop2, ↓reduceIte, stepSbpfIr, Insn.slots, getReg_with_cu] at h2
      cases hev : evalAlu32 prog2.version aop true (st2.vm.getReg dst) (sext32To64 imm) with
      | none => simp [hev] at h2
      | some v =>
        simp only [hev, IrStepOutcome.cont.injEq] at h2; subst h2
        exact ⟨{ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }.setReg dst v (st1.vm.pc + 1),
          by simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, stepSbpfIr, Insn.slots, getReg_with_cu, hver, hget, hev],
          by simp [IrState.setReg, hpc], by simp [IrState.setReg], hsetReg_pend dst v hni⟩
    | alu32Reg aop dst src =>
      simp only [isNonInterferingStraightOp, bne_iff_ne] at hni
      simp only [stepIr, hcu_nle, hpc_nlt, hop2, ↓reduceIte, stepSbpfIr, Insn.slots, getReg_with_cu] at h2
      cases hev : evalAlu32 prog2.version aop false (st2.vm.getReg dst) (st2.vm.getReg src) with
      | none => simp [hev] at h2
      | some v =>
        simp only [hev, IrStepOutcome.cont.injEq] at h2; subst h2
        exact ⟨{ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }.setReg dst v (st1.vm.pc + 1),
          by simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, stepSbpfIr, Insn.slots, getReg_with_cu, hver, hget, hev],
          by simp [IrState.setReg, hpc], by simp [IrState.setReg], hsetReg_pend dst v hni⟩
    | endian k dst =>
      simp only [isNonInterferingStraightOp, bne_iff_ne] at hni
      simp only [stepIr, hcu_nle, hpc_nlt, hop2, ↓reduceIte, stepSbpfIr, Insn.slots, getReg_with_cu,
        IrStepOutcome.cont.injEq] at h2; subst h2
      exact ⟨{ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }.setReg dst (evalEndian k (st2.vm.getReg dst)) (st1.vm.pc + 1),
        by simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, stepSbpfIr, Insn.slots, getReg_with_cu, hget],
        by simp [IrState.setReg, hpc], by simp [IrState.setReg],
        hsetReg_pend dst (evalEndian k (st2.vm.getReg dst)) hni⟩
    | ldx w' dst base off' =>
      simp only [isNonInterferingStraightOp, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hni
      obtain ⟨⟨rfl, hne10⟩, hdisj⟩ := hni
      apply hload_finish w' dst off' st1.win st2.win hne10 hdisj
      · simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, stepSbpfIr, Insn.slots, getReg_with_cu]; rfl
      · simp only [stepIr, hcu_nle, hpc_nlt, hop2, ↓reduceIte, stepSbpfIr, Insn.slots, getReg_with_cu] at h2; exact h2
    | _ => simp [isNonInterferingStraightOp] at hni
  | nop cost =>
    simp only [stepIr, hcu_nle, hpc_nlt, hop2, ↓reduceIte, IrStepOutcome.cont.injEq] at h2; subst h2
    exact ⟨{ st1 with vm := { st1.vm with cu := st1.vm.cu - Int64.ofInt cost, pc := st1.vm.pc + 1 } },
      by simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte],
      by dsimp only; rw [hpc], rfl,
      ⟨hregs, by dsimp only; rw [hpc], by dsimp only; rw [hcu_eq], hfr, v1, hst12⟩⟩
  | fastStackLoad w' dst off' =>
    simp only [isNonInterferingStraightOp, Bool.and_eq_true, bne_iff_ne] at hni
    apply hload_finish w' dst off' st1.win st2.win hni.1 hni.2
    · simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, fastStackLoad_eq_slow _ _ hv1'.2, getReg_with_cu]; rfl
    · simp only [stepIr, hcu_nle, hpc_nlt, hop2, ↓reduceIte, fastStackLoad_eq_slow _ _ hv2'.2, getReg_with_cu] at h2; exact h2
  | fastMemLoad w' dst base off' =>
    simp only [isNonInterferingStraightOp, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hni
    obtain ⟨⟨rfl, hne10⟩, hdisj⟩ := hni
    apply hload_finish w' dst off' st1.win st2.win hne10 hdisj
    · simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, stepFastMemOp, fastMemLoad_eq_slow _ _ hv1'.1, getReg_with_cu]; rfl
    · simp only [stepIr, hcu_nle, hpc_nlt, hop2, ↓reduceIte, stepFastMemOp, fastMemLoad_eq_slow _ _ hv2'.1, getReg_with_cu] at h2; exact h2
  | checkedWindow wbase minOff span writable body =>
    cases body with
    | load w' dst base off' =>
      simp only [isNonInterferingStraightOp, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hni
      obtain ⟨⟨rfl, hne10⟩, hdisj⟩ := hni
      have hvw1 : ∀ lw, checkWindow st1.vm.mem wbase (st1.vm.getReg wbase) minOff span writable = some lw →
          WinValid { st1.vm with cu := st1.vm.cu - 1 } lw :=
        fun lw hlw => checkWindow_valid { st1.vm with cu := st1.vm.cu - 1 } wbase minOff span writable hlw
      have hvw2 : ∀ lw, checkWindow st2.vm.mem wbase (st2.vm.getReg wbase) minOff span writable = some lw →
          WinValid { st2.vm with cu := st2.vm.cu - 1 } lw :=
        fun lw hlw => checkWindow_valid { st2.vm with cu := st2.vm.cu - 1 } wbase minOff span writable hlw
      apply hload_finish w' dst off'
        (checkWindow st1.vm.mem wbase (st1.vm.getReg wbase) minOff span writable)
        (checkWindow st2.vm.mem wbase (st2.vm.getReg wbase) minOff span writable) hne10 hdisj
      · simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, stepFastMemOp, fastMemLoad_eq_slow _ _ hvw1, getReg_with_cu]; rfl
      · simp only [stepIr, hcu_nle, hpc_nlt, hop2, ↓reduceIte, stepFastMemOp, fastMemLoad_eq_slow _ _ hvw2, getReg_with_cu] at h2; exact h2
    | _ => simp [isNonInterferingStraightOp] at hni
  | _ => simp [isNonInterferingStraightOp] at hni

/-- Helper: executing a `[r10 + off, w)` store collapses `PendingStoreEq w off st1.vm st2.vm`
    into **EXACT BIT-FOR-BIT `VmState` EQUALITY** (`st1'.vm = st2'.vm`) via `GuestMem.store_overwrite_same`! -/
private theorem stepIr_pendingStoreEq_collapse (prog1 prog2 : IrProg) (sys : SyscallHandler)
    (w : MemWidth) (off : Int16) (op : IrOp)
    {st1 st2 st2' : IrState} (hv1 : IrStateValid st1) (hv2 : IrStateValid st2)
    (hslots : prog1.numSlots = prog2.numSlots)
    (hstore : opStackStoreSlot op = some (off, w))
    (hop1 : prog1.ops[st1.vm.pc]! = some op) (hop2 : prog2.ops[st2.vm.pc]! = some op)
    (hpend : PendingStoreEq w off st1.vm st2.vm)
    (h2 : stepIr prog2 sys st2 = .cont st2') :
    ∃ st1', stepIr prog1 sys st1 = .cont st1' ∧ st1'.vm = st2'.vm := by
  obtain ⟨hregs, hpc, hcu_eq, hfr, v1, hst12⟩ := hpend
  have hget : ∀ r : Reg, st1.vm.getReg r = st2.vm.getReg r := fun r => by
    unfold VmState.getReg; rw [hregs]
  have hcu_nle : ¬ (st2.vm.cu ≤ 0) := by
    intro h; unfold stepIr at h2; simp [h] at h2
  have hpc_nlt : ¬ (st2.vm.pc ≥ prog2.numSlots) := by
    intro h; unfold stepIr at h2; simp [hcu_nle, h] at h2
  have hcu1 : ¬ (st1.vm.cu ≤ 0) := by rw [hcu_eq]; exact hcu_nle
  have hpc1 : ¬ (st1.vm.pc ≥ prog1.numSlots) := by rw [hpc, hslots]; exact hpc_nlt
  have hv1' : IrStateValid { st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } } :=
    irStateValid_with_cu_pc hv1 (st1.vm.cu - 1) st1.vm.pc
  have hv2' : IrStateValid { st2 with vm := { st2.vm with cu := st2.vm.cu - 1 } } :=
    irStateValid_with_cu_pc hv2 (st2.vm.cu - 1) st2.vm.pc
  have hcollapse : ∀ (val : UInt64) (w1New w2New : Option LiveWindow),
      (match st1.vm.mem.store w (st1.vm.getReg 10 + sextInt64 off.toInt) val with
       | none => IrStepOutcome.halt .accessViolation { st1.vm with cu := st1.vm.cu - 1 }
       | some m' => IrStepOutcome.cont { st1 with vm := { st1.vm with cu := st1.vm.cu - 1, mem := m', pc := st1.vm.pc + 1 }, win := w1New }) = stepIr prog1 sys st1 →
      (match st2.vm.mem.store w (st2.vm.getReg 10 + sextInt64 off.toInt) val with
       | none => IrStepOutcome.halt .accessViolation { st2.vm with cu := st2.vm.cu - 1 }
       | some m' => IrStepOutcome.cont { st2 with vm := { st2.vm with cu := st2.vm.cu - 1, mem := m', pc := st2.vm.pc + 1 }, win := w2New }) = IrStepOutcome.cont st2' →
      ∃ st1', stepIr prog1 sys st1 = .cont st1' ∧ st1'.vm = st2'.vm := by
    intro val w1New w2New h1m h2m
    cases hs2 : st2.vm.mem.store w (st2.vm.getReg 10 + sextInt64 off.toInt) val with
    | none => simp [hs2] at h2m
    | some m2' =>
      simp only [hs2, IrStepOutcome.cont.injEq] at h2m; subst h2m
      rw [← hget 10] at hs2
      have hs1 : st1.vm.mem.store w (st1.vm.getReg 10 + sextInt64 off.toInt) val = some m2' :=
        GuestMem.store_overwrite_same hst12 hs2
      simp only [hs1] at h1m
      refine ⟨_, h1m.symm, ?_⟩
      cases hvm1 : st1.vm with | mk r1 p1 c1 f1 m1 =>
      cases hvm2 : st2.vm with | mk r2 p2 c2 f2 m2 =>
      simp only [hvm1, hvm2] at hregs hpc hcu_eq hfr
      simp [hregs, hpc, hcu_eq, hfr]
  have hslot_unpack : ∀ (o' : Int16) (w' : MemWidth), some (o', w') = some (off, w) → o' = off ∧ w' = w := by
    intro o' w' h; injection h with h; exact Prod.mk.inj h
  have hslot_if : ∀ (base : Reg) (o' : Int16) (w' : MemWidth),
      (if base == 10 then some (o', w') else none) = some (off, w) → base = 10 ∧ o' = off ∧ w' = w := by
    intro base o' w' h
    split at h
    · rename_i hb; obtain ⟨ho, hw⟩ := hslot_unpack o' w' h; exact ⟨beq_iff_eq.mp hb, ho, hw⟩
    · cases h
  cases op with
  | sbpf insn =>
    cases insn with
    | stx w' base src off' =>
      obtain ⟨rfl, rfl, rfl⟩ := hslot_if base off' w' hstore
      apply hcollapse (st2.vm.getReg src) st1.win st2.win
      · simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, stepSbpfIr, Insn.slots, getReg_with_cu, hget]; rfl
      · simp only [stepIr, hcu_nle, hpc_nlt, hop2, ↓reduceIte, stepSbpfIr, Insn.slots, getReg_with_cu] at h2; exact h2
    | stImm w' base off' imm =>
      obtain ⟨rfl, rfl, rfl⟩ := hslot_if base off' w' hstore
      apply hcollapse (sext32To64 imm) st1.win st2.win
      · simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, stepSbpfIr, Insn.slots, getReg_with_cu]; rfl
      · simp only [stepIr, hcu_nle, hpc_nlt, hop2, ↓reduceIte, stepSbpfIr, Insn.slots, getReg_with_cu] at h2; exact h2
    | _ => simp [opStackStoreSlot] at hstore
  | fastStackStoreReg w' src off' =>
    obtain ⟨rfl, rfl⟩ := hslot_unpack off' w' hstore
    apply hcollapse (st2.vm.getReg src) st1.win st2.win
    · simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, fastStackStore_eq_slow _ _ hv1'.2, getReg_with_cu, hget]; rfl
    · simp only [stepIr, hcu_nle, hpc_nlt, hop2, ↓reduceIte, fastStackStore_eq_slow _ _ hv2'.2, getReg_with_cu] at h2; exact h2
  | fastStackStoreImm w' off' imm =>
    obtain ⟨rfl, rfl⟩ := hslot_unpack off' w' hstore
    apply hcollapse (sext32To64 imm) st1.win st2.win
    · simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, fastStackStore_eq_slow _ _ hv1'.2, getReg_with_cu]; rfl
    · simp only [stepIr, hcu_nle, hpc_nlt, hop2, ↓reduceIte, fastStackStore_eq_slow _ _ hv2'.2, getReg_with_cu] at h2; exact h2
  | fastMemStoreReg w' base src off' =>
    obtain ⟨rfl, rfl, rfl⟩ := hslot_if base off' w' hstore
    apply hcollapse (st2.vm.getReg src) st1.win st2.win
    · simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, stepFastMemOp, fastMemStore_eq_slow _ _ hv1'.1, getReg_with_cu, hget]; rfl
    · simp only [stepIr, hcu_nle, hpc_nlt, hop2, ↓reduceIte, stepFastMemOp, fastMemStore_eq_slow _ _ hv2'.1, getReg_with_cu] at h2; exact h2
  | fastMemStoreImm w' base off' imm =>
    obtain ⟨rfl, rfl, rfl⟩ := hslot_if base off' w' hstore
    apply hcollapse (sext32To64 imm) st1.win st2.win
    · simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, stepFastMemOp, fastMemStore_eq_slow _ _ hv1'.1, getReg_with_cu]; rfl
    · simp only [stepIr, hcu_nle, hpc_nlt, hop2, ↓reduceIte, stepFastMemOp, fastMemStore_eq_slow _ _ hv2'.1, getReg_with_cu] at h2; exact h2
  | checkedWindow wbase minOff span writable body =>
    cases body with
    | storeReg w' base src off' =>
      obtain ⟨rfl, rfl, rfl⟩ := hslot_if base off' w' hstore
      have hvw1 : ∀ lw, checkWindow st1.vm.mem wbase (st1.vm.getReg wbase) minOff span writable = some lw →
          WinValid { st1.vm with cu := st1.vm.cu - 1 } lw :=
        fun lw hlw => checkWindow_valid { st1.vm with cu := st1.vm.cu - 1 } wbase minOff span writable hlw
      have hvw2 : ∀ lw, checkWindow st2.vm.mem wbase (st2.vm.getReg wbase) minOff span writable = some lw →
          WinValid { st2.vm with cu := st2.vm.cu - 1 } lw :=
        fun lw hlw => checkWindow_valid { st2.vm with cu := st2.vm.cu - 1 } wbase minOff span writable hlw
      apply hcollapse (st2.vm.getReg src)
        (checkWindow st1.vm.mem wbase (st1.vm.getReg wbase) minOff span writable)
        (checkWindow st2.vm.mem wbase (st2.vm.getReg wbase) minOff span writable)
      · simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, stepFastMemOp, fastMemStore_eq_slow _ _ hvw1, getReg_with_cu, hget src]; rfl
      · simp only [stepIr, hcu_nle, hpc_nlt, hop2, ↓reduceIte, stepFastMemOp, fastMemStore_eq_slow _ _ hvw2, getReg_with_cu] at h2; exact h2
    | storeImm w' base off' imm =>
      obtain ⟨rfl, rfl, rfl⟩ := hslot_if base off' w' hstore
      have hvw1 : ∀ lw, checkWindow st1.vm.mem wbase (st1.vm.getReg wbase) minOff span writable = some lw →
          WinValid { st1.vm with cu := st1.vm.cu - 1 } lw :=
        fun lw hlw => checkWindow_valid { st1.vm with cu := st1.vm.cu - 1 } wbase minOff span writable hlw
      have hvw2 : ∀ lw, checkWindow st2.vm.mem wbase (st2.vm.getReg wbase) minOff span writable = some lw →
          WinValid { st2.vm with cu := st2.vm.cu - 1 } lw :=
        fun lw hlw => checkWindow_valid { st2.vm with cu := st2.vm.cu - 1 } wbase minOff span writable hlw
      apply hcollapse (sext32To64 imm)
        (checkWindow st1.vm.mem wbase (st1.vm.getReg wbase) minOff span writable)
        (checkWindow st2.vm.mem wbase (st2.vm.getReg wbase) minOff span writable)
      · simp only [stepIr, hcu1, hpc1, hop1, ↓reduceIte, stepFastMemOp, fastMemStore_eq_slow _ _ hvw1, getReg_with_cu]; rfl
      · simp only [stepIr, hcu_nle, hpc_nlt, hop2, ↓reduceIte, stepFastMemOp, fastMemStore_eq_slow _ _ hvw2, getReg_with_cu] at h2; exact h2
    | _ => simp [opStackStoreSlot] at hstore
  | _ => simp [opStackStoreSlot] at hstore

/-- Multi-step straight-line execution from `st` for `k` steps, returning the final `IrState` iff
    no step halts/faults in between. -/
def runIrContSteps (prog : IrProg) (sys : SyscallHandler) : Nat → IrState → Option IrState
  | 0, st => some st
  | k + 1, st =>
    match stepIr prog sys st with
    | .cont st' => runIrContSteps prog sys k st'
    | _ => none

private theorem runIrState_split_contSteps (prog : IrProg) (sys : SyscallHandler) :
    ∀ (k m : Nat) (st stEnd : IrState),
      runIrContSteps prog sys k st = some stEnd →
      runIrState prog sys (k + m) st = runIrState prog sys m stEnd
  | 0, _, _, _, h => by simp [runIrContSteps] at h; subst h; simp
  | k + 1, m, st, stEnd, h => by
    unfold runIrContSteps at h
    cases hs : stepIr prog sys st with
    | cont st' =>
      simp only [hs] at h
      rw [Nat.succ_add]
      simp only [runIrState, hs]
      exact runIrState_split_contSteps prog sys k m st' stEnd h
    | halt _ _ | contFused2 _ => simp [hs] at h

/-- **Exact Overwritten-Spill Collapse Soundness (`elimOverwrittenSpills_pair_sound`):**
    Replacing a dead stack store at `pc1` (`[r10 + off, w)`) with `.nop 1` before a sequence of
    `k` non-interfering straight-line instructions and an overwriting `[r10 + off, w)` store at
    `pc2 = pc1 + 1 + k` produces **100% BIT-FOR-BIT IDENTICAL `VmState`** once the overwriting
    store completes (via `GuestMem.store_overwrite_same`), assuming no fault/CU-exhaustion
    occurs strictly inside `[pc1, pc2]`! -/
theorem elimOverwrittenSpills_pair_sound (prog1 prog2 : IrProg) (sys : SyscallHandler)
    (w : MemWidth) (off : Int16) (pc1 k : Nat) (op1 op2 : IrOp)
    (hver : prog1.version = prog2.version) (hslots : prog1.numSlots = prog2.numSlots)
    (hstore1 : opStackStoreSlot op1 = some (off, w))
    (hstore2 : opStackStoreSlot op2 = some (off, w))
    (h1_nop : prog1.ops[pc1]! = some (.nop 1))
    (h2_st1 : prog2.ops[pc1]! = some op1)
    (hmid : ∀ j, j < k → ∃ opM,
      prog1.ops[pc1 + 1 + j]! = some opM ∧ prog2.ops[pc1 + 1 + j]! = some opM ∧
      isNonInterferingStraightOp off w opM = true)
    (h1_st2 : prog1.ops[pc1 + 1 + k]! = some op2)
    (h2_st2 : prog2.ops[pc1 + 1 + k]! = some op2)
    {st1 st2 st2End : IrState} (hv1 : IrStateValid st1) (hv2 : IrStateValid st2)
    (hvm : st1.vm = st2.vm) (hpc : st2.vm.pc = pc1)
    (hrun2 : runIrContSteps prog2 sys (k + 2) st2 = some st2End) :
    ∃ st1End, runIrContSteps prog1 sys (k + 2) st1 = some st1End ∧ st1End.vm = st2End.vm := by
  -- Step 1: at `pc1`, `prog1` executes `.nop 1` and `prog2` executes `op1` (`[r10 + off, w)` store),
  -- establishing `PendingStoreEq w off st1_1.vm st2_1.vm`!
  unfold runIrContSteps at hrun2
  cases hstep2_0 : stepIr prog2 sys st2 with
  | halt _ _ | contFused2 _ => simp [hstep2_0] at hrun2
  | cont st2_1 =>
    simp only [hstep2_0] at hrun2
    have hcu_nle : ¬ (st2.vm.cu ≤ 0) := by
      intro h; unfold stepIr at hstep2_0; simp [h] at hstep2_0
    have hpc_nlt : ¬ (st2.vm.pc ≥ prog2.numSlots) := by
      intro h; unfold stepIr at hstep2_0; simp [hcu_nle, h] at hstep2_0
    have hcu1 : ¬ (st1.vm.cu ≤ 0) := by rw [hvm]; exact hcu_nle
    have hpc1 : ¬ (st1.vm.pc ≥ prog1.numSlots) := by rw [hvm, hslots]; exact hpc_nlt
    have h1_i64 : Int64.ofInt (1 : Nat) = (1 : Int64) := by decide
    have hop1_pc : prog1.ops[st1.vm.pc]! = some (.nop 1) := by rw [hvm, hpc]; exact h1_nop
    have hstep1_0 : stepIr prog1 sys st1 = .cont { st1 with vm := { st2.vm with cu := st2.vm.cu - 1, pc := pc1 + 1 } } := by
      simp only [stepIr, hcu1, hpc1, hop1_pc, ↓reduceIte, h1_i64]
      rw [hvm, hpc]
    let st1_1 : IrState := { st1 with vm := { st2.vm with cu := st2.vm.cu - 1, pc := pc1 + 1 } }
    have hv1_1 : IrStateValid st1_1 := (stepIr_preserves_valid prog1 sys hv1).1 hstep1_0
    have hv2_1 : IrStateValid st2_1 := (stepIr_preserves_valid prog2 sys hv2).1 hstep2_0
    have hpend_0 : st2_1.vm.pc = pc1 + 1 ∧ PendingStoreEq w off st1_1.vm st2_1.vm := by
      have hv2' : IrStateValid { st2 with vm := { st2.vm with cu := st2.vm.cu - 1 } } :=
        irStateValid_with_cu_pc hv2 (st2.vm.cu - 1) st2.vm.pc
      have hslot_unpack : ∀ (o' : Int16) (w' : MemWidth), some (o', w') = some (off, w) → o' = off ∧ w' = w := by
        intro o' w' h; injection h with h; exact Prod.mk.inj h
      have hslot_if : ∀ (base : Reg) (o' : Int16) (w' : MemWidth),
          (if base == 10 then some (o', w') else none) = some (off, w) → base = 10 ∧ o' = off ∧ w' = w := by
        intro base o' w' h
        split at h
        · rename_i hb; obtain ⟨ho, hw⟩ := hslot_unpack o' w' h; exact ⟨beq_iff_eq.mp hb, ho, hw⟩
        · cases h
      have hop2_pc : prog2.ops[st2.vm.pc]! = some op1 := by rw [hpc]; exact h2_st1
      have hmk : ∀ (val : UInt64) (wNew : Option LiveWindow),
          (match st2.vm.mem.store w (st2.vm.getReg 10 + sextInt64 off.toInt) val with
           | none => IrStepOutcome.halt .accessViolation { st2.vm with cu := st2.vm.cu - 1 }
           | some m' => IrStepOutcome.cont { st2 with vm := { st2.vm with cu := st2.vm.cu - 1, mem := m', pc := st2.vm.pc + 1 }, win := wNew }) = IrStepOutcome.cont st2_1 →
          st2_1.vm.pc = pc1 + 1 ∧ PendingStoreEq w off st1_1.vm st2_1.vm := by
        intro val wNew hm
        cases hs : st2.vm.mem.store w (st2.vm.getReg 10 + sextInt64 off.toInt) val with
        | none => simp [hs] at hm
        | some m' =>
          simp only [hs, IrStepOutcome.cont.injEq] at hm; subst hm
          exact ⟨by dsimp only; rw [hpc], rfl, by dsimp only; rw [hpc], rfl, rfl, val, hs⟩
      cases op1 with
      | sbpf insn =>
        cases insn with
        | stx w' base src off' =>
          obtain ⟨rfl, rfl, rfl⟩ := hslot_if base off' w' hstore1
          exact hmk (st2.vm.getReg src) st2.win (by simp only [stepIr, hcu_nle, hpc_nlt, hop2_pc, ↓reduceIte, stepSbpfIr, Insn.slots, getReg_with_cu] at hstep2_0; exact hstep2_0)
        | stImm w' base off' imm =>
          obtain ⟨rfl, rfl, rfl⟩ := hslot_if base off' w' hstore1
          exact hmk (sext32To64 imm) st2.win (by simp only [stepIr, hcu_nle, hpc_nlt, hop2_pc, ↓reduceIte, stepSbpfIr, Insn.slots, getReg_with_cu] at hstep2_0; exact hstep2_0)
        | _ => simp [opStackStoreSlot] at hstore1
      | fastStackStoreReg w' src off' =>
        obtain ⟨rfl, rfl⟩ := hslot_unpack off' w' hstore1
        exact hmk (st2.vm.getReg src) st2.win (by simp only [stepIr, hcu_nle, hpc_nlt, hop2_pc, ↓reduceIte, fastStackStore_eq_slow _ _ hv2'.2, getReg_with_cu] at hstep2_0; exact hstep2_0)
      | fastStackStoreImm w' off' imm =>
        obtain ⟨rfl, rfl⟩ := hslot_unpack off' w' hstore1
        exact hmk (sext32To64 imm) st2.win (by simp only [stepIr, hcu_nle, hpc_nlt, hop2_pc, ↓reduceIte, fastStackStore_eq_slow _ _ hv2'.2, getReg_with_cu] at hstep2_0; exact hstep2_0)
      | fastMemStoreReg w' base src off' =>
        obtain ⟨rfl, rfl, rfl⟩ := hslot_if base off' w' hstore1
        exact hmk (st2.vm.getReg src) st2.win (by simp only [stepIr, hcu_nle, hpc_nlt, hop2_pc, ↓reduceIte, stepFastMemOp, fastMemStore_eq_slow _ _ hv2'.1, getReg_with_cu] at hstep2_0; exact hstep2_0)
      | fastMemStoreImm w' base off' imm =>
        obtain ⟨rfl, rfl, rfl⟩ := hslot_if base off' w' hstore1
        exact hmk (sext32To64 imm) st2.win (by simp only [stepIr, hcu_nle, hpc_nlt, hop2_pc, ↓reduceIte, stepFastMemOp, fastMemStore_eq_slow _ _ hv2'.1, getReg_with_cu] at hstep2_0; exact hstep2_0)
      | checkedWindow wbase minOff span writable body =>
        cases body with
        | storeReg w' base src off' =>
          obtain ⟨rfl, rfl, rfl⟩ := hslot_if base off' w' hstore1
          have hvw2 : ∀ lw, checkWindow st2.vm.mem wbase (st2.vm.getReg wbase) minOff span writable = some lw →
              WinValid { st2.vm with cu := st2.vm.cu - 1 } lw :=
            fun lw hlw => checkWindow_valid { st2.vm with cu := st2.vm.cu - 1 } wbase minOff span writable hlw
          exact hmk (st2.vm.getReg src) (checkWindow st2.vm.mem wbase (st2.vm.getReg wbase) minOff span writable)
            (by simp only [stepIr, hcu_nle, hpc_nlt, hop2_pc, ↓reduceIte, stepFastMemOp, fastMemStore_eq_slow _ _ hvw2, getReg_with_cu] at hstep2_0; exact hstep2_0)
        | storeImm w' base off' imm =>
          obtain ⟨rfl, rfl, rfl⟩ := hslot_if base off' w' hstore1
          have hvw2 : ∀ lw, checkWindow st2.vm.mem wbase (st2.vm.getReg wbase) minOff span writable = some lw →
              WinValid { st2.vm with cu := st2.vm.cu - 1 } lw :=
            fun lw hlw => checkWindow_valid { st2.vm with cu := st2.vm.cu - 1 } wbase minOff span writable hlw
          exact hmk (sext32To64 imm) (checkWindow st2.vm.mem wbase (st2.vm.getReg wbase) minOff span writable)
            (by simp only [stepIr, hcu_nle, hpc_nlt, hop2_pc, ↓reduceIte, stepFastMemOp, fastMemStore_eq_slow _ _ hvw2, getReg_with_cu] at hstep2_0; exact hstep2_0)
        | _ => simp [opStackStoreSlot] at hstore1
      | _ => simp [opStackStoreSlot] at hstore1
    -- Step 2: inductively step through the `k` non-interfering straight-line ops, then collapse at `op2`!
    have hmidInd : ∀ (rem cur : Nat) (s1 s2 : IrState),
        cur + rem = k → IrStateValid s1 → IrStateValid s2 →
        s2.vm.pc = pc1 + 1 + cur → PendingStoreEq w off s1.vm s2.vm →
        runIrContSteps prog2 sys (rem + 1) s2 = some st2End →
        ∃ st1End, runIrContSteps prog1 sys (rem + 1) s1 = some st1End ∧ st1End.vm = st2End.vm := by
      intro rem
      induction rem with
      | zero =>
        intro cur s1 s2 hsum hvs1 hvs2 hpcs2 hp hrun
        have hcur : cur = k := by omega
        subst hcur
        unfold runIrContSteps at hrun ⊢
        cases hs2 : stepIr prog2 sys s2 with
        | halt _ _ | contFused2 _ => simp [hs2] at hrun
        | cont s2' =>
          simp only [hs2, runIrContSteps, Option.some.injEq] at hrun; subst hrun
          have hp1 : prog1.ops[s1.vm.pc]! = some op2 := by rw [hp.2.1, hpcs2]; exact h1_st2
          have hp2 : prog2.ops[s2.vm.pc]! = some op2 := by rw [hpcs2]; exact h2_st2
          obtain ⟨s1', hs1, hvm'⟩ :=
            stepIr_pendingStoreEq_collapse prog1 prog2 sys w off op2 hvs1 hvs2 hslots hstore2 hp1 hp2 hp hs2
          exact ⟨s1', by simp [hs1, runIrContSteps], hvm'⟩
      | succ r ih =>
        intro cur s1 s2 hsum hvs1 hvs2 hpcs2 hp hrun
        obtain ⟨opM, hopM1, hopM2, hniM⟩ := hmid cur (by omega)
        unfold runIrContSteps at hrun ⊢
        cases hs2 : stepIr prog2 sys s2 with
        | halt _ _ | contFused2 _ => simp [hs2] at hrun
        | cont s2' =>
          simp only [hs2] at hrun
          have hp1 : prog1.ops[s1.vm.pc]! = some opM := by rw [hp.2.1, hpcs2]; exact hopM1
          have hp2 : prog2.ops[s2.vm.pc]! = some opM := by rw [hpcs2]; exact hopM2
          obtain ⟨s1', hs1, _, hpc2', hp'⟩ :=
            stepIr_pendingStoreEq_preserve prog1 prog2 sys w off opM hvs1 hvs2 hver hslots hniM hp1 hp2 hp hs2
          simp only [hs1]
          exact ih (cur + 1) s1' s2' (by omega)
            ((stepIr_preserves_valid prog1 sys hvs1).1 hs1)
            ((stepIr_preserves_valid prog2 sys hvs2).1 hs2)
            (by omega) hp' hrun
    obtain ⟨st1End, hrun1Mid, hvmEnd⟩ :=
      hmidInd k 0 st1_1 st2_1 (by omega) hv1_1 hv2_1 hpend_0.1 hpend_0.2 hrun2
    exact ⟨st1End, by unfold runIrContSteps; simp only [hstep1_0]; exact hrun1Mid, hvmEnd⟩

/-! ### 6.4 Telemetry & Stack-Access Counters -/

def isStackLoadOp (op : IrOp) : Bool :=
  (opStackLoadSlot op).isSome

def isStackStoreOp (op : IrOp) : Bool :=
  (opStackStoreSlot op).isSome

def countStackLoads (prog : IrProg) : Nat :=
  prog.ops.foldl (fun acc slot =>
    match slot with
    | some op => if isStackLoadOp op then acc + 1 else acc
    | none => acc) 0

def countStackStores (prog : IrProg) : Nat :=
  prog.ops.foldl (fun acc slot =>
    match slot with
    | some op => if isStackStoreOp op then acc + 1 else acc
    | none => acc) 0

structure SpillForwardStats where
  totalSlots                  : Nat
  renamedWebs                 : Nat
  nopSpillCaches              : Nat
  stackLoadsBefore            : Nat
  stackLoadsAfter             : Nat
  stackLoadsEliminated        : Nat
  stackStoresBefore           : Nat
  stackStoresAfter            : Nat
  redundantStoresEliminated   : Nat
  overwrittenStoresEliminated : Nat
  deriving Repr, BEq, DecidableEq

def collectSpillForwardStats (orig : IrProg) : SpillForwardStats :=
  let afterWeb := renameDeadSpillWebs orig
  let afterNop := cacheSpillsInNops afterWeb
  let afterFwd := forwardStackSpills afterNop
  let afterOvr := elimOverwrittenSpills afterFwd
  let ldBefore := countStackLoads orig
  let ldAfter  := countStackLoads afterFwd
  let stBefore := countStackStores orig
  let stAfter  := countStackStores afterFwd
  let stOvr    := countStackStores afterOvr
  { totalSlots                  := orig.numSlots
    renamedWebs                 := countRenamedWebs orig
    nopSpillCaches              := countNopSpillCaches afterWeb afterNop
    stackLoadsBefore            := ldBefore
    stackLoadsAfter             := ldAfter
    stackLoadsEliminated        := ldBefore - ldAfter
    stackStoresBefore           := stBefore
    stackStoresAfter            := stAfter
    redundantStoresEliminated   := stBefore - stAfter
    overwrittenStoresEliminated := stAfter - stOvr }

/-! ## Section 7: Concrete Non-Vacuity Proofs & `#trjitt_verify_axioms` Gates -/

/-- Exact 35-instruction sBPF v1 DeFi 8-field margin-account guard-and-reload kernel
    (matching `Trjitt.Bench.defiAccount8FieldProg`):
    - Block 0 (PC 0..19): `r10 -= 64`, 8 input loads, 3 stack spills `[r10-8], [r10-16], [r10-24]`,
      identity `endian .le64 4`, arithmetic, `mov r6, r0; jlt r6, r3, +12` guard branch.
    - Block 1 (PC 20..31): single-predecessor fallthrough reloading `[r10-8], [r10-16], [r10-24]`
      and committing updated fields.
    - Block 2 (PC 32..34): unhealthy position abort path. -/
def defiGuardReloadPatternProg : VerifiedProgram :=
  let insns : Array (Option Insn) := #[
    some (.alu64Imm .add 10 (-64)),      -- PC 0:  r10 -= 64
    some (.ldx .b8 2 1 0),               -- PC 1:  r2 := collateral
    some (.ldx .b8 3 1 8),               -- PC 2:  r3 := debt
    some (.ldx .b8 4 1 16),              -- PC 3:  r4 := oracle_price
    some (.ldx .b8 5 1 24),              -- PC 4:  r5 := ltv_bps
    some (.ldx .b8 6 1 32),              -- PC 5:  r6 := accrued_fee
    some (.ldx .b8 7 1 40),              -- PC 6:  r7 := delta_borrow
    some (.ldx .b8 8 1 48),              -- PC 7:  r8 := slot_ts
    some (.ldx .b8 9 1 56),              -- PC 8:  r9 := nonce
    some (.stx .b8 10 6 (-8)),           -- PC 9:  spill accrued_fee
    some (.stx .b8 10 8 (-16)),          -- PC 10: spill slot_ts
    some (.stx .b8 10 9 (-24)),          -- PC 11: spill nonce
    some (.endian .le64 4),              -- PC 12: identity
    some (.alu64Reg .add 3 7),           -- PC 13: new_debt
    some (.alu64Reg .mov 0 2),           -- PC 14: r0 := collateral
    some (.alu64Reg .mul 0 4),           -- PC 15: r0 := collateral * price
    some (.alu64Reg .mul 0 5),           -- PC 16: r0 := collateral * price * ltv_bps
    some (.alu64Imm .div 0 10000),       -- PC 17: r0 := max_borrow_value
    some (.alu64Reg .mov 6 0),           -- PC 18: clobbers r6 (dead temp!)
    some (.jcc64Reg .lt 6 3 12),         -- PC 19: if max_borrow < new_debt goto PC 32
    some (.ldx .b8 6 10 (-8)),           -- PC 20: reload accrued_fee
    some (.ldx .b8 8 10 (-16)),          -- PC 21: reload slot_ts
    some (.ldx .b8 9 10 (-24)),          -- PC 22: reload nonce
    some (.alu64Imm .rsh 7 8),           -- PC 23: fee_inc = delta_borrow >> 8
    some (.alu64Reg .add 6 7),           -- PC 24: accrued_fee += fee_inc
    some (.alu64Imm .add 8 1),           -- PC 25: slot_ts += 1
    some (.alu64Imm .add 9 1),           -- PC 26: nonce += 1
    some (.stx .b8 1 3 8),               -- PC 27: store new_debt
    some (.stx .b8 1 6 32),              -- PC 28: store accrued_fee
    some (.stx .b8 1 8 48),              -- PC 29: store slot_ts
    some (.stx .b8 1 9 56),              -- PC 30: store nonce
    some .exit,                          -- PC 31: exit
    some (.stImm .b8 1 40 0),            -- PC 32: clear delta_borrow
    some (.alu64Imm .mov 0 0),           -- PC 33: r0 := 0
    some .exit                           -- PC 34: exit
  ]
  let leaders : Array Bool :=
    (Array.replicate 35 false).set! 0 true |>.set! 20 true |>.set! 32 true
  { version := .v1, entryPc := 0, numSlots := 35, insns := insns, isLeader := leaders,
    blocks := #[], pcToBlock := Array.replicate 35 none }

/-- **Non-Vacuity Theorem 1 (Raw `liftSbpf` Guard-and-Reload Pattern):**
    On raw unoptimized `defiGuardReloadPatternProg`, Pass 1 (`renameDeadSpillWebs`) rescues
    the dead-temp clobber `r6 → r2` across PC 18..19, and Pass 3 (`forwardStackSpills`)
    propagates `[r10-8], [r10-16], [r10-24]` across the guard branch `PC 19 → PC 20`,
    eliminating ALL 3 stack reloads (`3 → 0`)! -/
theorem defiGuardReload_raw_nonvacuity :
    let ir := liftSbpf defiGuardReloadPatternProg
    countRenamedWebs ir = 1 ∧
    countStackLoads ir = 3 ∧
    countStackLoads (spillForward ir) = 0 ∧
    (spillForward ir).ops[20]! = some (.nop 1) ∧
    (spillForward ir).ops[21]! = some (.nop 1) ∧
    (spillForward ir).ops[22]! = some (.nop 1) := by
  decide +kernel

/-- **Non-Vacuity Theorem 2 (Full Pipeline `optimizeSbpfWithSpillForward`):**
    After `peephole >>> windowedRce >>> dynamicFrame`, `PC 18` is a `fusedCmpBranch` with
    unreachable dead shadow slot `PC 19`. Certified reachability + EBB predecessor analysis
    skips unreachable `PC 19` (`preds[20] = .single 18`) and eliminates ALL 3 `fastStackLoad`s
    (`3 → 0`)! -/
theorem defiGuardReload_opt_nonvacuity :
    let opt := optimizeSbpf defiGuardReloadPatternProg
    let optFwd := optimizeSbpfWithSpillForward defiGuardReloadPatternProg
    countStackLoads opt = 3 ∧
    countStackLoads optFwd = 0 ∧
    optFwd.ops[20]! = some (.nop 1) ∧
    optFwd.ops[21]! = some (.nop 1) ∧
    optFwd.ops[22]! = some (.nop 1) := by
  decide +kernel

/-- Concrete IR program exercising:
    1. Pass 2 dead-`.nop 1` spill caching before an in-place clobber (`add r6, r7`) + forwarding reload to `mov r6, rFree`,
    2. Redundant same-value stack-spill elimination (`stx [r10-16], r8` twice -> `.nop 1`),
    3. Sub-word `.b4` register forwarding, `.b2` immediate forwarding, and `.b1` self-masked forwarding! -/
def nopCacheRedundantSubwordIr : IrProg :=
  let ops : Array (Option IrOp) := #[
    some (.sbpf (.stx .b8 10 6 (-8))),       -- PC 0: spill r6
    some (.nop 1),                           -- PC 1: dead nop -> Pass 2 caches `mov rFree, r6`!
    some (.sbpf (.alu64Reg .add 6 7)),       -- PC 2: in-place clobber of live r6!
    some (.sbpf (.ldx .b8 6 10 (-8))),       -- PC 3: reload r6 -> forwarded to `mov r6, rFree`!
    some (.sbpf (.stx .b8 10 8 (-16))),      -- PC 4: spill r8
    some (.sbpf (.stx .b8 10 8 (-16))),      -- PC 5: redundant same-value spill -> `.nop 1`!
    some (.sbpf (.stImm .b2 10 (-20) 0x1234)), -- PC 6: 16-bit immediate spill
    some (.sbpf (.ldx .b2 5 10 (-20))),      -- PC 7: 16-bit reload -> `alu64Imm .mov 5 0x1234`!
    some (.sbpf (.stx .b4 10 3 (-24))),      -- PC 8: 32-bit spill r3
    some (.sbpf (.ldx .b4 4 10 (-24))),      -- PC 9: 32-bit reload -> `alu32Reg .mov 4 3`!
    some (.sbpf (.stx .b1 10 9 (-25))),      -- PC 10: 8-bit spill r9
    some (.sbpf (.ldx .b1 9 10 (-25))),      -- PC 11: 8-bit reload -> `alu64Imm .and 9 0xFF`!
    some (.sbpf (.alu64Reg .add 0 6)),       -- PC 12: use r6, r5, r4, r9 so all remain live
    some (.sbpf (.alu64Reg .add 0 5)),       -- PC 13
    some (.sbpf (.alu64Reg .add 0 4)),       -- PC 14
    some (.sbpf (.alu64Reg .add 0 9)),       -- PC 15
    some (.sbpf .exit)                       -- PC 16: exit
  ]
  { version := .v1, entryPc := 0, numSlots := 17, ops := ops,
    isLeader := (Array.replicate 17 false).set! 0 true }

/-- **Non-Vacuity Theorem 3 (Dead-NOP Spill Caching, Redundant Spill Elimination & All 4 `MemWidth`s):** -/
theorem nopCacheRedundantSubword_nonvacuity :
    let stats := collectSpillForwardStats nopCacheRedundantSubwordIr
    stats.nopSpillCaches = 1 ∧
    stats.stackLoadsBefore = 4 ∧
    stats.stackLoadsAfter = 0 ∧
    stats.stackLoadsEliminated = 4 ∧
    stats.redundantStoresEliminated = 1 := by
  decide +kernel

/-- Concrete IR program exercising backward overwritten dead-spill elimination (`elimOverwrittenSpills`). -/
def overwrittenSpillIr : IrProg :=
  let ops : Array (Option IrOp) := #[
    some (.sbpf (.stx .b8 10 6 (-8))),       -- PC 0: dead overwritten spill -> `.nop 1`!
    some (.sbpf (.alu64Imm .add 6 1)),       -- PC 1: modifies r6 (non-interfering straight op)
    some (.sbpf (.stx .b8 10 6 (-8))),       -- PC 2: overwrites `[r10 - 8]` with new r6
    some (.sbpf .exit)                       -- PC 3: exit
  ]
  { version := .v1, entryPc := 0, numSlots := 4, ops := ops,
    isLeader := (Array.replicate 4 false).set! 0 true }

/-- **Non-Vacuity Theorem 4 (Overwritten Dead-Spill Elimination):** -/
theorem overwrittenSpill_nonvacuity :
    countStackStores overwrittenSpillIr = 2 ∧
    countStackStores (elimOverwrittenSpills overwrittenSpillIr) = 1 ∧
    (elimOverwrittenSpills overwrittenSpillIr).ops[0]! = some (.nop 1) := by
  decide

/-! ### Axiom Verification Gates (`[propext, Classical.choice, Quot.sound]` ONLY) -/

#trjitt_verify_axioms Trjitt.Pass.SpillForward.readBytesLE_writeBytesLE_same
#trjitt_verify_axioms Trjitt.Pass.SpillForward.readBytesLE_writeBytesLE_disjoint
#trjitt_verify_axioms Trjitt.Pass.SpillForward.writeBytesLE_overwrite_same
#trjitt_verify_axioms Trjitt.Pass.SpillForward.writeBytesLE_idempotent_of_read
#trjitt_verify_axioms Trjitt.Pass.SpillForward.GuestMem.load_of_store_same
#trjitt_verify_axioms Trjitt.Pass.SpillForward.GuestMem.load_of_store_disjoint_offset
#trjitt_verify_axioms Trjitt.Pass.SpillForward.GuestMem.store_idempotent_of_load_writable
#trjitt_verify_axioms Trjitt.Pass.SpillForward.GuestMem.store_overwrite_same
#trjitt_verify_axioms Trjitt.Pass.SpillForward.computeReachable_closed
#trjitt_verify_axioms Trjitt.Pass.SpillForward.computeEbbPreds_spec
#trjitt_verify_axioms Trjitt.Pass.SpillForward.renameDeadSpillWebs_sound
#trjitt_verify_axioms Trjitt.Pass.SpillForward.cacheSpillsInNops_sound
#trjitt_verify_axioms Trjitt.Pass.SpillForward.forwardStackSpills_sound
#trjitt_verify_axioms Trjitt.Pass.SpillForward.spillForward_sound
#trjitt_verify_axioms Trjitt.Pass.SpillForward.spillForward_sound_default
#trjitt_verify_axioms Trjitt.Pass.SpillForward.spillForward_sound_noSyscall
#trjitt_verify_axioms Trjitt.Pass.SpillForward.optimizeIrWithSpillForward_sound
#trjitt_verify_axioms Trjitt.Pass.SpillForward.optimizeSbpfWithSpillForward_sound
#trjitt_verify_axioms Trjitt.Pass.SpillForward.optimizeSbpfWithSpillForward_sound_default
#trjitt_verify_axioms Trjitt.Pass.SpillForward.elimOverwrittenSpills_pair_sound
#trjitt_verify_axioms Trjitt.Pass.SpillForward.defiGuardReload_raw_nonvacuity
#trjitt_verify_axioms Trjitt.Pass.SpillForward.defiGuardReload_opt_nonvacuity
#trjitt_verify_axioms Trjitt.Pass.SpillForward.nopCacheRedundantSubword_nonvacuity
#trjitt_verify_axioms Trjitt.Pass.SpillForward.overwrittenSpill_nonvacuity

/-! ## Verified pass instance -/

/-- Stack-spill forwarding (control-flow sensitive: sound from entry states). -/
def _root_.Trjitt.Pass.Contract.VerifiedIrPass.spillForward : VerifiedIrPass where
  name       := "spillForward"
  run        := Trjitt.Pass.SpillForward.spillForward
  entryPc_eq := spillForward_entryPc
  sound      := fun prog _ hsys fuel st hst =>
    spillForward_sound prog hsys fuel st hst.regsWf hst.pc hst.frames

end Trjitt.Pass.SpillForward
