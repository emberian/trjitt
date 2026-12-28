/- SPDX-License-Identifier: Apache-2.0 -/
import Trjitt.AxiomGate
import Trjitt.Ir.PackedCodec
import Trjitt.Ir.OpMeta
import Trjitt.Ir.SlabCursor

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

private theorem high_byte (x : UInt8) (s : UInt32) (h1 : 8 ≤ s.toNat) (h2 : s.toNat < 32) : (x.toUInt32 <<< s).toUInt8 = 0 := by
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h2]
  obtain ⟨k, hk⟩ : ∃ k, s.toNat = k + 8 := ⟨s.toNat - 8, by omega⟩
  rw [hk, Nat.pow_add, ← Nat.mul_assoc, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 32)]
  exact Nat.mul_mod_left _ _

private theorem high_half (x : UInt32) : (x.toUInt64 <<< 32).toUInt8 = 0 := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, Nat.shiftLeft_eq, show (32 : UInt64).toNat % 64 = 32 from rfl]
  show x.toNat * 2 ^ 32 % 2 ^ 64 % 2 ^ 8 = 0
  omega

/-- The lowest byte of a word that is there. -/
theorem low_byte (b : ByteArray) (o : Nat) (h : o + 8 ≤ b.size) : (baReadU64LE b o).toUInt8 = b.get! o := by
  unfold baReadU64LE baReadU32LE
  rw [ite_eq_left h, ite_eq_left (by omega : o + 4 ≤ b.size)]
  rw [UInt64.toUInt8_or, high_half, UInt8.or_zero, UInt32.toUInt8_toUInt64, UInt32.toUInt8_or, UInt32.toUInt8_or, UInt32.toUInt8_or,
    high_byte _ 8 (by decide) (by decide), high_byte _ 16 (by decide) (by decide), high_byte _ 24 (by decide) (by decide)]
  simp

/-- And its lower half. -/
theorem low_word (b : ByteArray) (o : Nat) (h : o + 8 ≤ b.size) : (baReadU64LE b o).toUInt32 = baReadU32LE b o := by
  unfold baReadU64LE
  rw [ite_eq_left h]
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, Nat.shiftLeft_eq, show (32 : UInt64).toNat % 64 = 32 from rfl]
  have a := (baReadU32LE b o).toNat_lt
  rw [Nat.or_mod_two_pow, Nat.mod_eq_of_lt a, show (baReadU32LE b (o + 4)).toNat * 2 ^ 32 % 2 ^ 64 % 2 ^ 32 = 0 by omega, Nat.or_zero]

/-- The next slot of the text from `pc` on, before slot `n`, whose instruction is a call. -/
def nextCall (text : ByteArray) (n : UInt32) : Nat → UInt32 → UInt32
  | 0, pc => pc
  | k + 1, pc => if pc < n && (baReadU64LE text (off 3 pc)).toUInt8 != 0x85 then nextCall text n k (pc + 1) else pc

/-! `nextCall` without fuel: the slot counts, and its byte is known to be there. -/

private theorem op_lt {text : ByteArray} {n pc : UInt32} (h : pc < n) (hn : n.toNat < 2 ^ 27 ∧ 8 * n.toNat ≤ text.size) : (pc <<< 3).toUSize.toNat < text.size := by
  have := UInt32.lt_iff_toNat_lt.mp h
  rw [SlabCursor.u32_toUSize_toNat, UInt32.toNat_shiftLeft, show (3 : UInt32).toNat % 32 = 3 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

private def callFrom (text : ByteArray) (n : UInt32) (hn : n.toNat < 2 ^ 27 ∧ 8 * n.toNat ≤ text.size) (pc : UInt32) : UInt32 :=
  if h : pc < n then if text.uget (pc <<< 3).toUSize (op_lt h hn) != 0x85 then callFrom text n hn (pc + 1) else pc else pc
termination_by n.toNat - pc.toNat
decreasing_by exact SlabCursor.next_lt h

private def nextCallSlow (text : ByteArray) (n : UInt32) : Nat → UInt32 → UInt32
  | 0, pc => pc
  | k + 1, pc => if pc < n && (baReadU64LE text (off 3 pc)).toUInt8 != 0x85 then nextCallSlow text n k (pc + 1) else pc

@[inline] private def nextCallFast (text : ByteArray) (n : UInt32) (k : Nat) (pc : UInt32) : UInt32 :=
  if hn : n.toNat < 2 ^ 27 ∧ 8 * n.toNat ≤ text.size then if n.toNat ≤ k then callFrom text n hn pc else nextCallSlow text n k pc
  else nextCallSlow text n k pc

private theorem slow_eq (text : ByteArray) (n : UInt32) : ∀ k pc, nextCallSlow text n k pc = nextCall text n k pc
  | 0, _ => rfl
  | k + 1, pc => by rw [nextCallSlow, nextCall, slow_eq text n k]

private theorem callFrom_eq (text : ByteArray) (n : UInt32) (hn : n.toNat < 2 ^ 27 ∧ 8 * n.toNat ≤ text.size) :
    ∀ (k : Nat) (pc : UInt32), n.toNat - pc.toNat ≤ k → callFrom text n hn pc = nextCall text n k pc
  | 0, pc, hk => by
    rw [callFrom, dite_eq_right (fun h => by have := UInt32.lt_iff_toNat_lt.mp h; omega)]; rfl
  | k + 1, pc, hk => by
    rw [callFrom, nextCall]
    by_cases h : pc < n
    · have lt := UInt32.lt_iff_toNat_lt.mp h
      have next : (pc + 1).toNat = pc.toNat + 1 := SlabCursor.u32_add_toNat (by show pc.toNat + 1 < 2 ^ 32; omega)
      have e : (baReadU64LE text (off 3 pc)).toUInt8 = text.uget (pc <<< 3).toUSize (op_lt h hn) := by
        rw [SlabCursor.uget_eq_get!, SlabCursor.u32_toUSize_toNat, UInt32.toNat_shiftLeft, show (3 : UInt32).toNat % 32 = 3 from rfl, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by omega), off_eq (by decide), show 2 ^ (3 : UInt64).toNat * pc.toNat = pc.toNat * 2 ^ 3 from Nat.mul_comm _ _]
        exact low_byte text _ (by omega)
      rw [dite_eq_left h, e, callFrom_eq text n hn k (pc + 1) (by omega), decide_eq_true h, Bool.true_and]
    · rw [dite_eq_right h, decide_eq_false h, Bool.false_and]; rfl

@[csimp] theorem nextCall_eq_fast : @nextCall = @nextCallFast := by
  funext text n k pc
  unfold nextCallFast
  split
  · split
    · exact (callFrom_eq text n _ k pc (by omega)).symm
    · exact (slow_eq text n k pc).symm
  · exact (slow_eq text n k pc).symm

#trjitt_verify_axioms nextCall_eq_fast
#trjitt_verify_axioms off_eq
#trjitt_verify_axioms jump_eq

end Trjitt.Backend.SlotWord
