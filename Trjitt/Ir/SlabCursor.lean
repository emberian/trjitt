import Trjitt.AxiomGate
import Trjitt.FastByteSlab
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedCodec

/-! # `UInt32` cursors over the slot slab

What a pass needs to walk `PackedIrProg.slots` with an unboxed cursor: positions and their bounds, single bytes of a slot, a bit of a
`BitSet`, and the 16-byte write. A slab of fewer than `2^27` slots has all its positions below `2^31`. -/
namespace Trjitt.Ir.SlabCursor

open Trjitt.FastByteSlab
open Trjitt.Ir

theorem u32_toUSize_toNat (x : UInt32) : x.toUSize.toNat = x.toNat := by
  have hsz : 2 ^ 32 ≤ USize.size := USize.le_size
  have hlt : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  simp [UInt32.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt (by omega : x.toNat < USize.size)]

theorem u32_shl4_toNat {pc : UInt32} (h : pc.toNat < 2 ^ 27) : (pc <<< 4).toNat = 16 * pc.toNat := by
  rw [UInt32.toNat_shiftLeft, show (4 : UInt32).toNat % 32 = 4 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

theorem u32_add_toNat {a k : UInt32} (h : a.toNat + k.toNat < 2 ^ 32) : (a + k).toNat = a.toNat + k.toNat := by
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt h]

theorem toUInt32_toNat {n : Nat} (h : n < 2 ^ 27) : n.toUInt32.toNat = n := by
  show n % 2 ^ 32 = n
  omega

theorem uget_eq_get! (b : ByteArray) (i : USize) (hi : i.toNat < b.size) : b.uget i hi = b.get! i.toNat := by
  change b.data[i.toNat]'hi = b.data[i.toNat]!
  exact (getElem!_pos b.data i.toNat hi).symm

/-- Byte `k` of slot `pc` lies in the slab. -/
theorem slot_byte_lt {slots : ByteArray} {n pc k : UInt32} (hlt : pc < n) (hn : n.toNat < 2 ^ 27)
    (hsz : slots.size = 16 * n.toNat) (hk : k.toNat < 16) : (pc <<< 4 + k).toUSize.toNat < slots.size := by
  have hpc : pc.toNat < n.toNat := UInt32.lt_iff_toNat_lt.mp hlt
  have hp : (pc <<< 4).toNat = 16 * pc.toNat := u32_shl4_toNat (by omega)
  rw [u32_toUSize_toNat, u32_add_toNat (by omega)]; omega

/-- `BitSet.test` at an unboxed index. -/
@[inline] def testU32 (bs : BitSet) (i : UInt32) : Bool :=
  if h : (i >>> 3).toNat < bs.bytes.size then
    ((bs.bytes.uget (i >>> 3).toUSize (by rw [u32_toUSize_toNat]; exact h) >>> (i &&& 7).toUInt8) &&& 1) == 1
  else false

theorem u32_shr3 (i : UInt32) : (i >>> 3).toNat = i.toNat / 8 := by
  rw [UInt32.toNat_shiftRight, show (3 : UInt32).toNat % 32 = 3 from rfl, Nat.shiftRight_eq_div_pow]

theorem u32_and7 (i : UInt32) : (i &&& 7).toNat = i.toNat % 8 := by
  rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 3

theorem testU32_eq (bs : BitSet) (i : UInt32) : testU32 bs i = bs.test i.toNat := by
  have h8 : (i &&& 7).toUInt8 = (i.toNat % 8).toUInt8 := by
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, u32_and7]
    exact (UInt8.toNat_ofNat').symm
  unfold testU32 BitSet.test
  simp only [uget_eq_get!, u32_toUSize_toNat, u32_shr3, h8]
  split <;> rfl

/-- A cursor that goes on by one comes closer to the end. -/
theorem next_lt {n pc : UInt32} (h : pc < n) : n.toNat - (pc + 1).toNat < n.toNat - pc.toNat := by
  have h := UInt32.lt_iff_toNat_lt.mp h
  have := n.toNat_lt
  rw [u32_add_toNat (by show pc.toNat + 1 < 2 ^ 32; omega), show (1 : UInt32).toNat = 1 from rfl]; omega

/-- What holds of all 256 bytes, which can be decided, holds of this one. -/
theorem u8_all {P : UInt8 → Prop} (h : ∀ k : Fin 256, P k.val.toUInt8) (t : UInt8) : P t := by
  have ht : t.toNat.toUInt8 = t := by
    apply UInt8.toNat_inj.mp
    show t.toNat % 256 = t.toNat
    exact Nat.mod_eq_of_lt t.toNat_lt
  exact ht ▸ h ⟨t.toNat, t.toNat_lt⟩

/-- `BitSet.set` at an unboxed index, on the bare bytes. -/
@[inline] def setU32 (bits : ByteArray) (i : UInt32) : ByteArray :=
  if h : (i >>> 3).toNat < bits.size then
    have h' : (i >>> 3).toUSize.toNat < bits.size := by rw [u32_toUSize_toNat]; exact h
    bits.uset (i >>> 3).toUSize (bits.uget (i >>> 3).toUSize h' ||| ((1 : UInt8) <<< (i &&& 7).toUInt8)) h'
  else bits

theorem setU32_eq (n : Nat) (bits : ByteArray) (i : UInt32) : (⟨n, setU32 bits i⟩ : BitSet) = (⟨n, bits⟩ : BitSet).set i.toNat := by
  have h8 : (i &&& 7).toUInt8 = (i.toNat % 8).toUInt8 := by
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, u32_and7]
    exact (UInt8.toNat_ofNat').symm
  have hu : ∀ (j : USize) (v : UInt8) (h : j.toNat < bits.size), bits.uset j v h = bits.set! j.toNat v := fun j v h => by
    show (⟨bits.data.set j.toNat v h⟩ : ByteArray) = ⟨bits.data.setIfInBounds j.toNat v⟩
    unfold Array.setIfInBounds
    exact congrArg ByteArray.mk (dite_eq_left h).symm
  unfold setU32 BitSet.set
  simp only [uget_eq_get!, u32_toUSize_toNat, u32_shr3, h8, hu]
  split <;> rfl

/-- `jumpTargetPc` in 32 bits, for a slot below `2^27`. -/
@[inline] def jumpU32 (pc : UInt32) (off : Int16) : UInt32 :=
  let x := pc + 1 + off.toInt32.toUInt32
  if x ≥ 0x80000000 then 0 else x

theorem jumpU32_eq {pc : UInt32} (h : pc.toNat < 2 ^ 27) (off : Int16) : (jumpU32 pc off).toNat = Sbpf.jumpTargetPc pc.toNat off := by
  have h1 := off.toInt_lt
  have h2 := off.le_toInt
  have h3 : (off.toInt32.toUInt32.toNat : Int) = off.toInt % 2 ^ 32 := by
    show (off.toInt32.toBitVec.toNat : Int) = _
    rw [← Int16.toInt_toInt32 off, Int32.toInt, BitVec.toInt_eq_toNat_cond]
    have := off.toInt32.toBitVec.isLt
    split <;> omega
  have h4 : (pc + 1 + off.toInt32.toUInt32).toNat = (pc.toNat + 1 + off.toInt32.toUInt32.toNat) % 2 ^ 32 := by
    rw [UInt32.toNat_add, u32_add_toNat (by show pc.toNat + 1 < 2 ^ 32; omega)]; rfl
  unfold jumpU32 Sbpf.jumpTargetPc
  dsimp only
  split
  · rename_i hx
    have hx := UInt32.le_iff_toNat_le.mp hx
    rw [h4, show (0x80000000 : UInt32).toNat = 2147483648 from rfl] at hx
    show 0 = _
    omega
  · rename_i hx
    have hx : (pc + 1 + off.toInt32.toUInt32).toNat < 2147483648 := UInt32.lt_iff_toNat_lt.mp (UInt32.not_le.mp hx)
    rw [h4] at hx ⊢
    omega

/-- The 16-byte write of a slot, out of line: the loops that call it stay small. -/
@[noinline] def writeSlotRawSlots (slots : ByteArray) (pos : Nat) (lo hi : UInt64) : ByteArray :=
  if pos + 16 ≤ slots.size then baWriteU64LE (baWriteU64LE slots pos lo) (pos + 8) hi else slots

theorem writeSlotRawSlots_size (slots : ByteArray) (pos : Nat) (lo hi : UInt64) :
    (writeSlotRawSlots slots pos lo hi).size = slots.size := by
  unfold writeSlotRawSlots
  split <;> simp [baWriteU64LE_size]

theorem mk_writeSlotRawSlots_eq_setSlot (p : PackedIrProg) (pc : Nat) (op : IrOpView) :
    { p with slots := writeSlotRawSlots p.slots (16 * pc) op.encodeSlot.1 op.encodeSlot.2 } = p.setSlot pc op := by
  rw [PackedIrProg.setSlot_eq_fast]
  cases p
  unfold writeSlotRawSlots PackedIrProg.setSlotFast
  dsimp only
  split <;> rfl

#trjitt_verify_axioms testU32_eq
#trjitt_verify_axioms setU32_eq
#trjitt_verify_axioms jumpU32_eq
#trjitt_verify_axioms mk_writeSlotRawSlots_eq_setSlot

end Trjitt.Ir.SlabCursor
