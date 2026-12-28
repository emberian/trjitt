/- SPDX-License-Identifier: Apache-2.0 -/
import Trjitt.Backend.Reach

/-!
# Slots and tables by machine words

The passes in front of the emitter go over every slot or every block several times. Here are the reads they share: the first word of a slot, where a
branch goes, and tables of 32-bit words, all by a `UInt32` that never becomes a number on the heap.
-/

namespace Trjitt.Backend.SlotWord

open Trjitt.Sbpf Trjitt.Ir Trjitt.FastByteSlab

/-- `2 ^ s * i`. -/
@[inline] def off (s : UInt64) (i : UInt32) : Nat := (i.toUInt64 <<< s).toNat

theorem off_eq {s : UInt64} (hs : s.toNat ≤ 4) (i : UInt32) : off s i = 2 ^ s.toNat * i.toNat := by
  have h := i.toNat_lt
  have h16 : 2 ^ s.toNat ≤ 16 := Nat.pow_le_pow_right (n := 2) (by decide) hs
  have hm : i.toNat * 2 ^ s.toNat ≤ i.toNat * 16 := Nat.mul_le_mul_left _ h16
  unfold off
  rw [UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt (by omega : s.toNat < 64), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

/-- The first word of slot `pc`. -/
@[inline] def lo (p : PackedIrProg) (pc : UInt32) : UInt64 := baReadU64LE p.slots (off 4 pc)

theorem lo_eq (p : PackedIrProg) (pc : UInt32) : lo p pc = baReadU64LE p.slots (16 * pc.toNat) := by
  unfold lo; rw [off_eq (by decide)]; rfl

/-- The text at `pc`. -/
@[inline] def raw (p : PackedIrProg) (pc : UInt32) : UInt64 := baReadU64LE p.rawText (off 3 pc)

theorem raw_eq (p : PackedIrProg) (pc : UInt32) : raw p pc = baReadU64LE p.rawText (pc.toNat * 8) := by
  unfold raw; rw [off_eq (by decide), Nat.mul_comm]; rfl

@[inline] def get (b : ByteArray) (i : UInt32) : UInt32 := baReadU32LE b (off 2 i)
@[inline] def put (b : ByteArray) (i v : UInt32) : ByteArray := baWriteU32LE b (off 2 i) v

/-- `jumpTargetPc`, for a program of fewer than `2 ^ 31` slots. -/
@[inline] def jump (pc : UInt32) (o : UInt16) : UInt32 :=
  let u := o.toUInt32
  if u < 0x8000 then pc + 1 + u else
  let d := 0x10000 - u
  if d ≤ pc + 1 then pc + 1 - d else 0

theorem jump_eq {pc : UInt32} (h : pc.toNat < 2 ^ 31) (o : UInt16) : (jump pc o).toNat = jumpTargetPc pc.toNat (Int16.ofUInt16 o) := by
  have hlt := o.toNat_lt
  have hi : (Int16.ofUInt16 o).toInt = if o.toNat < 32768 then (o.toNat : Int) else (o.toNat : Int) - 65536 := by
    change o.toBitVec.toInt = _
    rw [BitVec.toInt_eq_toNat_cond]
    change (if 2 * o.toNat < 2 ^ 16 then (o.toNat : Int) else (o.toNat : Int) - ((2 ^ 16 : Nat) : Int)) = _
    split <;> split <;> omega
  have h1 : (pc + 1).toNat = pc.toNat + 1 := by rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega
  unfold jump jumpTargetPc
  dsimp only
  rw [hi]
  by_cases hu : o.toNat < 32768
  · rw [ite_eq_left (UInt32.lt_iff_toNat_lt.mpr (by rw [UInt16.toNat_toUInt32]; exact hu)), ite_eq_left hu, UInt32.toNat_add, h1, UInt16.toNat_toUInt32]; omega
  · have hd : (0x10000 - o.toUInt32).toNat = 65536 - o.toNat := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [UInt16.toNat_toUInt32]; change o.toNat ≤ 65536; omega)), UInt16.toNat_toUInt32]; rfl
    rw [ite_eq_right (fun h => hu (by have := UInt32.lt_iff_toNat_lt.mp h; rwa [UInt16.toNat_toUInt32] at this)), ite_eq_right hu]
    split
    · rename_i hle
      have := UInt32.le_iff_toNat_le.mp hle
      rw [UInt32.toNat_sub_of_le _ _ hle, h1, hd]; rw [hd, h1] at this; omega
    · rename_i hle
      have : ¬ (65536 - o.toNat ≤ pc.toNat + 1) := fun h => hle (UInt32.le_iff_toNat_le.mpr (by rw [hd, h1]; exact h))
      change 0 = _; omega

/-- Whether `t` is among the tags whose bits are in `m`. -/
@[inline] def among (m : UInt32) (t : UInt8) : Bool := t < 32 && (m >>> t.toUInt32) &&& 1 != 0

theorem tag_all {p : UInt8 → Prop} (h : ∀ i : Fin 256, p (UInt8.ofNat i.val)) (t : UInt8) : p t := by
  have := h ⟨t.toNat, t.toNat_lt⟩
  rwa [show UInt8.ofNat t.toNat = t from UInt8.ofNat_toNat] at this

/-- The next slot of the text from `pc` on, before slot `n`, whose instruction is a call. -/
def nextCall (text : ByteArray) (n : UInt32) : Nat → UInt32 → UInt32
  | 0, pc => pc
  | k + 1, pc => if pc < n && (baReadU64LE text (off 3 pc)).toUInt8 != 0x85 then nextCall text n k (pc + 1) else pc

#trjitt_verify_axioms off_eq
#trjitt_verify_axioms jump_eq

end Trjitt.Backend.SlotWord
