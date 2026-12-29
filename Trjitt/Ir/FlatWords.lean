-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatParts
import Trjitt.ArenaSlabs

/-!
# Words, bits and slots of the flat optimizer's tables

`r32`/`w32` and their kin at an unboxed index are the reads and writes of `FastByteSlab` at a `Nat`. A block's word `k` is `wordOf B b k`; a bit of a set is `BitSet.test`; a slot is `getSlotRaw`.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Ir.SlabCursor (u32_add_toNat toUInt32_toNat u32_toUSize_toNat)

/-! ## Numbers -/

/-- A shift that loses nothing multiplies. -/
theorem shl_nat {x k : UInt32} (c : Nat) (hk : k.toNat < 32) (hc : 2 ^ k.toNat = c) (h : c * x.toNat < 2 ^ 32) : (ShiftLeft.shiftLeft x k).toNat = c * x.toNat := by
  show (x <<< k).toNat = _
  rw [UInt32.toNat_shiftLeft, Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq, hc, Nat.mul_comm, Nat.mod_eq_of_lt h]
theorem shl2 {x : UInt32} (h : x.toNat < 2 ^ 30) : (ShiftLeft.shiftLeft x (2 : UInt32)).toNat = 4 * x.toNat := shl_nat 4 (by decide) rfl (by omega)
theorem shl3 {x : UInt32} (h : x.toNat < 2 ^ 29) : (ShiftLeft.shiftLeft x (3 : UInt32)).toNat = 8 * x.toNat := shl_nat 8 (by decide) rfl (by omega)
theorem shl4 {x : UInt32} (h : x.toNat < 2 ^ 28) : (ShiftLeft.shiftLeft x (4 : UInt32)).toNat = 16 * x.toNat := shl_nat 16 (by decide) rfl (by omega)
theorem shl5 {x : UInt32} (h : x.toNat < 2 ^ 27) : (ShiftLeft.shiftLeft x (5 : UInt32)).toNat = 32 * x.toNat := shl_nat 32 (by decide) rfl (by omega)
/-- What is left of a block's place whatever the block. -/
theorem shl5_mod (x : UInt32) : (ShiftLeft.shiftLeft x (5 : UInt32)).toNat = 32 * (x.toNat % 2 ^ 27) := by
  show (x <<< (5 : UInt32)).toNat = _
  rw [UInt32.toNat_shiftLeft, show (5 : UInt32).toNat % 32 = 5 from rfl, Nat.shiftLeft_eq]; omega

theorem succ_nat {x : UInt32} (h : x.toNat + 1 < 2 ^ 32) : (x + 1).toNat = x.toNat + 1 := u32_add_toNat (k := 1) h
theorem pred_nat {x : UInt32} (h : 0 < x.toNat) : (x - 1).toNat = x.toNat - 1 := by
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (show (1 : UInt32).toNat ≤ x.toNat from h))]; rfl
theorem u32_ofNat {x : UInt32} : x.toNat.toUInt32 = x := UInt32.toNat_inj.mp (UInt32.toNat_ofNat_of_lt x.toNat_lt)
theorem nat_u32 {n : Nat} (h : n < 2 ^ 32) : n.toUInt32.toNat = n := UInt32.toNat_ofNat_of_lt h

/-- Two halves side by side. -/
theorem pack_nat (a b : UInt32) : (a.toUInt64 ||| (b.toUInt64 <<< (32 : UInt64))).toNat = a.toNat + 2 ^ 32 * b.toNat := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, show (32 : UInt64).toNat % 64 = 32 from rfl,
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq]; omega
theorem hi_nat (v : UInt64) : ((v >>> (32 : UInt64)).toUInt32).toNat = v.toNat / 2 ^ 32 := by
  have := v.toNat_lt
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]; omega
theorem pack_lo (a b : UInt32) : (a.toUInt64 ||| (b.toUInt64 <<< (32 : UInt64))).toUInt32 = a := by
  apply UInt32.toNat_inj.mp; have := a.toNat_lt; rw [UInt64.toNat_toUInt32, pack_nat]; omega
theorem pack_hi (a b : UInt32) : ((a.toUInt64 ||| (b.toUInt64 <<< (32 : UInt64))) >>> (32 : UInt64)).toUInt32 = b := by
  apply UInt32.toNat_inj.mp; have := a.toNat_lt; rw [hi_nat, pack_nat]; omega

/-! ## Two words written at once -/

theorem read32_of64 (t : ByteArray) (o : Nat) (h : o + 8 ≤ t.size) :
    baReadU32LE t o = (baReadU64LE t o).toUInt32 ∧ baReadU32LE t (o + 4) = (baReadU64LE t o >>> (32 : UInt64)).toUInt32 := by
  have e : baReadU64LE t o = (baReadU32LE t o).toUInt64 ||| ((baReadU32LE t (o + 4)).toUInt64 <<< (32 : UInt64)) := by
    unfold baReadU64LE; rw [ite_eq_left h]
  rw [e, pack_lo, pack_hi]; exact ⟨rfl, rfl⟩
theorem read32_w64_lo (t : ByteArray) (o : Nat) (v : UInt64) (h : o + 8 ≤ t.size) : baReadU32LE (baWriteU64LE t o v) o = v.toUInt32 := by
  rw [(read32_of64 _ o (by rw [baWriteU64LE_size]; exact h)).1, baReadU64LE_write_self _ _ _ h]
theorem read32_w64_hi (t : ByteArray) (o : Nat) (v : UInt64) (h : o + 8 ≤ t.size) : baReadU32LE (baWriteU64LE t o v) (o + 4) = (v >>> (32 : UInt64)).toUInt32 := by
  rw [(read32_of64 _ o (by rw [baWriteU64LE_size]; exact h)).2, baReadU64LE_write_self _ _ _ h]
theorem read32_w64_ne (t : ByteArray) (o i : Nat) (v : UInt64) (h : o + 8 ≤ i ∨ i + 4 ≤ o) : baReadU32LE (baWriteU64LE t o v) i = baReadU32LE t i := by
  unfold baReadU32LE; rw [baWriteU64LE_size]
  split
  · repeat rw [baWriteU64LE_get!_out t o _ v (by omega)]
  · rfl

/-! ## The words of a block -/

theorem at_nat {b k : UInt32} (hb : b.toNat < 2 ^ 27) (hk : k.toNat < 32) : (ShiftLeft.shiftLeft b (5 : UInt32) + k).toNat = 32 * b.toNat + k.toNat := by
  rw [u32_add_toNat (by rw [shl5 hb]; omega), shl5 hb]
theorem fld_eq {b k : UInt32} (B : ByteArray) (hb : b.toNat < 2 ^ 27) (hk : k.toNat < 32) : fld B b k = wordOf B b.toNat k.toNat := by
  show baReadU32LE B (ShiftLeft.shiftLeft b (5 : UInt32) + k).toNat = _
  rw [at_nat hb hk]; rfl
theorem put_eq {b k : UInt32} (B : ByteArray) (v : UInt32) (hb : b.toNat < 2 ^ 27) (hk : k.toNat < 32) : put B b k v = baWriteU32LE B (32 * b.toNat + k.toNat) v := by
  show baWriteU32LE B (ShiftLeft.shiftLeft b (5 : UInt32) + k).toNat v = _
  rw [at_nat hb hk]
@[simp] theorem size_put (B : ByteArray) (b k v : UInt32) : (put B b k v).size = B.size := baWriteU32LE_size ..

theorem wordOf_put {b k : UInt32} (B : ByteArray) (v : UInt32) (hb : b.toNat < 2 ^ 27) (hk : k.toNat < 32) (h4 : k.toNat % 4 = 0) (hs : 32 * b.toNat + 32 ≤ B.size)
    (c j : Nat) (hj : j < 32) (hj4 : j % 4 = 0) : wordOf (put B b k v) c j = if c = b.toNat ∧ j = k.toNat then v else wordOf B c j := by
  rw [put_eq B v hb hk]; unfold wordOf
  split
  · rename_i h; rw [h.1, h.2]; exact baReadU32LE_write_self _ _ _ (by omega)
  · exact baReadU32LE_write_disjoint _ _ _ _ (by omega)
theorem wordOf_put_self {b k : UInt32} (B : ByteArray) (v : UInt32) (hb : b.toNat < 2 ^ 27) (hk : k.toNat < 32) (h4 : k.toNat % 4 = 0) (hs : 32 * b.toNat + 32 ≤ B.size) :
    wordOf (put B b k v) b.toNat k.toNat = v := by
  rw [put_eq B v hb hk]; exact baReadU32LE_write_self _ _ _ (by omega)
theorem wordOf_put_ne {b k : UInt32} (B : ByteArray) (v : UInt32) (hb : b.toNat < 2 ^ 27) (hk : k.toNat < 32) (h4 : k.toNat % 4 = 0) (c j : Nat) (hj : j < 32) (hj4 : j % 4 = 0)
    (h : c ≠ b.toNat ∨ j ≠ k.toNat) : wordOf (put B b k v) c j = wordOf B c j := by
  rw [put_eq B v hb hk]; exact baReadU32LE_write_disjoint _ _ _ _ (by omega)

/-- Words `k` and `k + 4` of a block written at once. -/
theorem wordOf_w64 {b k : UInt32} (B : ByteArray) (v : UInt64) (hb : b.toNat < 2 ^ 27) (hk : k.toNat < 28) (h4 : k.toNat % 4 = 0) (hs : 32 * b.toNat + 32 ≤ B.size)
    (c j : Nat) (hj : j < 32) (hj4 : j % 4 = 0) : wordOf (w64 B (ShiftLeft.shiftLeft b (5 : UInt32) + k) v) c j =
      if c = b.toNat ∧ j = k.toNat then v.toUInt32 else if c = b.toNat ∧ j = k.toNat + 4 then (v >>> (32 : UInt64)).toUInt32 else wordOf B c j := by
  unfold w64 wordOf; rw [at_nat hb (by omega)]
  split
  · rename_i h; rw [h.1, h.2]; exact read32_w64_lo _ _ _ (by omega)
  · split
    · rename_i h; rw [h.1, h.2, ← Nat.add_assoc]; exact read32_w64_hi _ _ _ (by omega)
    · exact read32_w64_ne _ _ _ _ (by omega)
theorem wordOf_w64_0 {b : UInt32} (B : ByteArray) (v : UInt64) (hb : b.toNat < 2 ^ 27) (hs : 32 * b.toNat + 32 ≤ B.size)
    (c j : Nat) (hj : j < 32) (hj4 : j % 4 = 0) : wordOf (w64 B (ShiftLeft.shiftLeft b (5 : UInt32)) v) c j =
      if c = b.toNat ∧ j = 0 then v.toUInt32 else if c = b.toNat ∧ j = 4 then (v >>> (32 : UInt64)).toUInt32 else wordOf B c j := by
  have h := wordOf_w64 (k := 0) B v hb (by decide) rfl hs c j hj hj4
  rw [UInt32.add_zero] at h; exact h
theorem ends_eq {b : UInt32} (B : ByteArray) (hb : b.toNat < 2 ^ 27) (hs : 32 * b.toNat + 32 ≤ B.size) :
    (ends B b).toUInt32 = wordOf B b.toNat 0 ∧ hi32 (ends B b) = wordOf B b.toNat 4 := by
  have h := read32_of64 B (32 * b.toNat) (by omega)
  unfold ends hi32 r64 wordOf; rw [shl5 hb]; exact ⟨h.1.symm, h.2.symm⟩

/-! ## Tables of single words -/

theorem r32_w32 (t : ByteArray) (i j v : UInt32) (h : i.toNat + 4 ≤ t.size) (hd : i = j ∨ i.toNat + 4 ≤ j.toNat ∨ j.toNat + 4 ≤ i.toNat) :
    r32 (w32 t i v) j = if i = j then v else r32 t j := by
  unfold r32 w32
  split
  · rename_i e; rw [← e]; exact baReadU32LE_write_self _ _ _ h
  · rename_i e; exact baReadU32LE_write_disjoint _ _ _ _ (hd.resolve_left e)
@[simp] theorem size_w32 (t : ByteArray) (i v : UInt32) : (w32 t i v).size = t.size := baWriteU32LE_size ..
@[simp] theorem size_w64 (t : ByteArray) (i : UInt32) (v : UInt64) : (w64 t i v).size = t.size := baWriteU64LE_size ..

/-! ## Bytes and bits -/

theorem r8_eq (t : ByteArray) (i : UInt32) : r8 t i = if i.toNat < t.size then t.get! i.toNat else 0 := by
  unfold r8; split
  · rw [SlabCursor.uget_eq_get!, u32_toUSize_toNat]
  · rfl
theorem r8_get (t : ByteArray) (i : UInt32) : r8 t i = t.get! i.toNat := by
  rw [r8_eq]; split
  · rfl
  · rename_i h; show 0 = t.data[i.toNat]!; rw [getElem!_neg t.data _ h]; rfl
theorem w8_eq (t : ByteArray) (i : UInt32) (v : UInt8) : w8 t i v = t.set! i.toNat v := by
  unfold w8; split
  · rename_i h
    show (⟨t.data.set i.toUSize.toNat v _⟩ : ByteArray) = ⟨t.data.setIfInBounds i.toNat v⟩
    simp only [u32_toUSize_toNat]; unfold Array.setIfInBounds
    exact congrArg ByteArray.mk (dite_eq_left h).symm
  · rename_i h; show t = ⟨t.data.setIfInBounds i.toNat v⟩; unfold Array.setIfInBounds
    have h : ¬ i.toNat < t.data.size := h
    rw [dite_eq_right h]
@[simp] theorem size_w8 (t : ByteArray) (i : UInt32) (v : UInt8) : (w8 t i v).size = t.size := by rw [w8_eq, ByteArray.size_set!]
theorem get_w8 (t : ByteArray) (i : UInt32) (v : UInt8) (j : Nat) (h : i.toNat < t.size) : (w8 t i v).get! j = if j = i.toNat then v else t.get! j := by
  rw [w8_eq]; show (t.data.setIfInBounds i.toNat v)[j]! = if _ then _ else t.data[j]!
  have h : i.toNat < t.data.size := h
  split
  · rename_i e; rw [e, getElem!_pos (t.data.setIfInBounds i.toNat v) _ (by simpa using h)]; simp
  · rename_i e
    by_cases hj : j < t.data.size
    · rw [getElem!_pos (t.data.setIfInBounds i.toNat v) _ (by simpa using hj), getElem!_pos t.data _ hj, Array.getElem_setIfInBounds_ne hj (Ne.symm e)]
    · rw [getElem!_neg (t.data.setIfInBounds i.toNat v) _ (by simpa using hj), getElem!_neg t.data _ hj]

theorem zero_bit (k : UInt8) : (((0 : UInt8) >>> k &&& 1) == 1) = false := by rw [UInt8.zero_shiftRight]; rfl

/-- A bit of a set, whatever the number of bits it says it has. -/
def tst (t : ByteArray) (i : Nat) : Bool := (⟨0, t⟩ : BitSet).test i
theorem tst_eq (n : Nat) (t : ByteArray) (i : Nat) : (⟨n, t⟩ : BitSet).test i = tst t i := rfl
theorem bit_eq (t : ByteArray) (i : UInt32) : bit t i = tst t i.toNat := by
  unfold tst; rw [← SlabCursor.testU32_eq]
  by_cases h : (ShiftRight.shiftRight i (3 : UInt32)).toNat < t.size
  · refine Eq.trans ?_ (dite_eq_left h).symm
    unfold bit r8; rw [dite_eq_left h]; rfl
  · refine Eq.trans ?_ (dite_eq_right h).symm
    unfold bit r8; rw [dite_eq_right h]
    exact zero_bit _
theorem setBit_eq (t : ByteArray) (i : UInt32) : setBit t i = ((⟨0, t⟩ : BitSet).set i.toNat).bytes := by
  rw [← SlabCursor.setU32_eq]
  show setBit t i = SlabCursor.setU32 t i
  by_cases h : (ShiftRight.shiftRight i (3 : UInt32)).toNat < t.size
  · refine Eq.trans ?_ (dite_eq_left h).symm
    unfold setBit w8 r8; dsimp only; rw [dite_eq_left h, dite_eq_left h]; rfl
  · refine Eq.trans ?_ (dite_eq_right h).symm
    unfold setBit w8; dsimp only; rw [dite_eq_right h]
@[simp] theorem size_setBit (t : ByteArray) (i : UInt32) : (setBit t i).size = t.size := size_w8 ..
theorem tst_setBit (t : ByteArray) (i : UInt32) (j : Nat) (h : i.toNat / 8 < t.size) : tst (setBit t i) j = (tst t j || decide (j = i.toNat)) := by
  rw [setBit_eq]; show ((⟨0, t⟩ : BitSet).set i.toNat).test j = _
  by_cases e : j = i.toNat
  · rw [e, BitSet.test_set_self _ _ h]; simp
  · rw [BitSet.test_set_ne _ _ _ (Ne.symm e)]; simp [e]; rfl
theorem tst_setBit_mono (t : ByteArray) (i : UInt32) (j : Nat) (h : tst t j = true) : tst (setBit t i) j = true := by
  rw [setBit_eq]; exact BitSet.test_set_mono _ _ _ h
theorem tst_setBit_self (t : ByteArray) (i : UInt32) (h : i.toNat / 8 < t.size) : tst (setBit t i) i.toNat = true := by
  rw [tst_setBit _ _ _ h]; simp
theorem tst_setBit_or (t : ByteArray) (i : UInt32) (j : Nat) (h : tst (setBit t i) j = true) : tst t j = true ∨ j = i.toNat := by
  by_cases e : j = i.toNat
  · exact .inr e
  · rw [setBit_eq] at h; exact .inl ((BitSet.test_set_ne ⟨0, t⟩ _ _ (Ne.symm e)).symm.trans h)

/-! ## New tables -/

theorem size_fresh (s k : UInt32) (h : s.toNat + 8 * k.toNat < 2 ^ 32) : (fresh s k).size = s.toNat + 8 * k.toNat := by
  show (ElfReloc.zeroByteArray (s + ShiftLeft.shiftLeft k (3 : UInt32)).toNat).size = _
  rw [ElfReloc.zeroByteArray_size, u32_add_toNat (by rw [shl3 (by omega)]; exact h), shl3 (by omega)]
theorem get_fresh (s k : UInt32) (i : Nat) : (fresh s k).get! i = 0 := ArenaSlabs.zeroByteArray_get! _ _
theorem r32_fresh (s k : UInt32) (i : Nat) : baReadU32LE (fresh s k) i = 0 := ArenaSlabs.baReadU32LE_zeroByteArray _ _
theorem tst_fresh (s k : UInt32) (i : Nat) : tst (fresh s k) i = false := by
  unfold tst BitSet.test; dsimp only; split
  · rw [show (fresh s k).get! (i / 8) = 0 from get_fresh ..]
    exact zero_bit _
  · rfl
theorem setSize_nat {n : UInt32} (h : n.toNat < 2 ^ 27) : (setSize n).toNat = 8 * ((n.toNat + 63) / 64) := by
  have e : (ShiftRight.shiftRight (n + 63) (6 : UInt32)).toNat = (n.toNat + 63) / 64 := by
    show ((n + 63) >>> (6 : UInt32)).toNat = _
    rw [UInt32.toNat_shiftRight, u32_add_toNat (k := 63) (by show _ + 63 < _; omega), Nat.shiftRight_eq_div_pow]; rfl
  unfold setSize; rw [shl3 (by rw [e]; omega), e]

/-! ## Slots -/

theorem raw_eq (p : PackedIrProg) (q : Nat) (h : 16 * q + 16 ≤ p.slots.size) : p.getSlotRaw q = (baReadU64LE p.slots (16 * q), baReadU64LE p.slots (16 * q + 8)) := by
  rw [PackedIrProg.getSlotRaw_eq_fast]; unfold PackedIrProg.getSlotRawFast; exact ite_eq_left h
theorem lo_eq {p : PackedIrProg} (h : Sized p) {q : UInt32} (hq : q.toNat < p.numSlots) : r64 p.slots (ShiftLeft.shiftLeft q (4 : UInt32)) = (p.getSlotRaw q.toNat).1 := by
  have := h.slots; have := h.lt
  unfold r64; rw [shl4 (by omega), raw_eq p _ (by omega)]
theorem hi_eq {p : PackedIrProg} (h : Sized p) {q : UInt32} (hq : q.toNat < p.numSlots) : r64 p.slots (ShiftLeft.shiftLeft q (4 : UInt32) + 8) = (p.getSlotRaw q.toNat).2 := by
  have := h.slots; have := h.lt
  unfold r64; rw [u32_add_toNat (k := 8) (by rw [shl4 (by omega)]; show _ + 8 < _; omega), shl4 (by omega), raw_eq p _ (by omega)]; rfl
theorem num_nat {p : PackedIrProg} (h : Sized p) : p.numSlots.toUInt32.toNat = p.numSlots := nat_u32 (by have := h.lt; omega)
theorem num_lt {p : PackedIrProg} (h : Sized p) {q : UInt32} : q < p.numSlots.toUInt32 ↔ q.toNat < p.numSlots := by rw [UInt32.lt_iff_toNat_lt, num_nat h]

/-! ## The operation behind a tag -/

theorem tag_nat (lo : UInt64) : (tagOf lo).toNat = (IrOpView.byte0 lo).toNat := by
  have h : (tagOf lo).toNat = lo.toUInt32.toNat % 256 := by unfold tagOf; rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
  rw [h, UInt64.toNat_toUInt32]; show _ = lo.toUInt8.toNat; rw [UInt64.toNat_toUInt8]; omega
theorem tag_byte (lo : UInt64) (k : UInt8) : tagOf lo = k.toUInt32 ↔ IrOpView.byte0 lo = k := by
  rw [← UInt32.toNat_inj, ← UInt8.toNat_inj, tag_nat, UInt8.toNat_toUInt32]

end Trjitt.Ir.FlatOptimizer
