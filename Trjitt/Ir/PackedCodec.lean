import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Ir.PackedIr
import Trjitt.Backend.BitVecBridges

/-!
# Unboxed `PackedIr` BitSet, 16-Byte Codec, & Slab Roundtrip Proofs (`Trjitt.Ir.PackedCodec`)

Pure-kernel (`0 sorry`, `0 bv_decide`, `0 native_decide`, strictly standard 3 axioms)
foundations for the 16-byte/slot unboxed `PackedIrProg` representation:
- `BitSet` lemmas (`test_set_self`, `test_set_ne`, `test_set_mono`, `size_clear`, `numBits_set`).
- `IrOpView.WellFormed` and `IrOpView.decodeSlot_encodeSlot` for all 30 `IrOpView` tags.
- `readU64LE_writeU64LE_self`, `readU64LE_writeU64LE_disjoint`,
  `PackedIrProg.getSlot_setSlot_self`, `PackedIrProg.getSlot_setSlot_ne`, and `PackedIrProg.setSlot_wf`.
- Canonical raw-word encoder (`writeRawWord`, `encodeInsnRaw`, `encodeRawTextLoop`) for lifting
  legacy `VerifiedProgram` values with valid `rawText`.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf
open Trjitt.Backend.BitVecBridges

/-! ## 1. Pure-Kernel `BitVec` / `UInt*` Shift & Narrowing Helpers -/

section BitHelpers

private theorem u8_shl_getLsbD (x s : UInt8) (hs : s.toNat < 8) (i : Nat) (hi : i < 8) :
    (x <<< s).toBitVec.getLsbD i =
      (decide (s.toNat ≤ i) && x.toBitVec.getLsbD (i - s.toNat)) := by
  have hmod : (s.toBitVec % 8#8).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 8 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt8.toBitVec_shiftLeft]
  change (x.toBitVec <<< (s.toBitVec % 8#8).toNat).getLsbD i = _
  rw [hmod, BitVec.getLsbD_shiftLeft]
  by_cases hlt : i < s.toNat
  · simp [hi, hlt, show ¬ (s.toNat ≤ i) by omega]
  · simp [hi, hlt, show s.toNat ≤ i by omega]

private theorem u8_shr_getLsbD (x s : UInt8) (hs : s.toNat < 8) (i : Nat) :
    (x >>> s).toBitVec.getLsbD i = x.toBitVec.getLsbD (s.toNat + i) := by
  have hmod : (s.toBitVec % 8#8).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 8 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt8.toBitVec_shiftRight]
  change (x.toBitVec >>> (s.toBitVec % 8#8).toNat).getLsbD i = _
  rw [hmod, BitVec.getLsbD_ushiftRight]

private theorem u16_shl_getLsbD (x s : UInt16) (hs : s.toNat < 16) (i : Nat) (hi : i < 16) :
    (x <<< s).toBitVec.getLsbD i =
      (decide (s.toNat ≤ i) && x.toBitVec.getLsbD (i - s.toNat)) := by
  have hmod : (s.toBitVec % 16#16).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 16 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt16.toBitVec_shiftLeft]
  change (x.toBitVec <<< (s.toBitVec % 16#16).toNat).getLsbD i = _
  rw [hmod, BitVec.getLsbD_shiftLeft]
  by_cases hlt : i < s.toNat
  · simp [hi, hlt, show ¬ (s.toNat ≤ i) by omega]
  · simp [hi, hlt, show s.toNat ≤ i by omega]

private theorem u16_shr_getLsbD (x s : UInt16) (hs : s.toNat < 16) (i : Nat) :
    (x >>> s).toBitVec.getLsbD i = x.toBitVec.getLsbD (s.toNat + i) := by
  have hmod : (s.toBitVec % 16#16).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 16 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt16.toBitVec_shiftRight]
  change (x.toBitVec >>> (s.toBitVec % 16#16).toNat).getLsbD i = _
  rw [hmod, BitVec.getLsbD_ushiftRight]

private theorem u32_shl_getLsbD (x s : UInt32) (hs : s.toNat < 32) (i : Nat) (hi : i < 32) :
    (x <<< s).toBitVec.getLsbD i =
      (decide (s.toNat ≤ i) && x.toBitVec.getLsbD (i - s.toNat)) := by
  have hmod : (s.toBitVec % 32#32).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 32 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt32.toBitVec_shiftLeft]
  change (x.toBitVec <<< (s.toBitVec % 32#32).toNat).getLsbD i = _
  rw [hmod, BitVec.getLsbD_shiftLeft]
  by_cases hlt : i < s.toNat
  · simp [hi, hlt, show ¬ (s.toNat ≤ i) by omega]
  · simp [hi, hlt, show s.toNat ≤ i by omega]

private theorem u64_shl_getLsbD (x s : UInt64) (hs : s.toNat < 64) (i : Nat) (hi : i < 64) :
    (x <<< s).toBitVec.getLsbD i =
      (decide (s.toNat ≤ i) && x.toBitVec.getLsbD (i - s.toNat)) := by
  have hmod : (s.toBitVec % 64#64).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 64 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt64.toBitVec_shiftLeft]
  change (x.toBitVec <<< (s.toBitVec % 64#64).toNat).getLsbD i = _
  rw [hmod, BitVec.getLsbD_shiftLeft]
  by_cases hlt : i < s.toNat
  · simp [hi, hlt, show ¬ (s.toNat ≤ i) by omega]
  · simp [hi, hlt, show s.toNat ≤ i by omega]

private theorem u64_shr_getLsbD (x s : UInt64) (hs : s.toNat < 64) (i : Nat) :
    (x >>> s).toBitVec.getLsbD i = x.toBitVec.getLsbD (s.toNat + i) := by
  have hmod : (s.toBitVec % 64#64).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 64 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt64.toBitVec_shiftRight]
  change (x.toBitVec >>> (s.toBitVec % 64#64).toNat).getLsbD i = _
  rw [hmod, BitVec.getLsbD_ushiftRight]

private theorem u8_toUInt16_getLsbD (x : UInt8) (i : Nat) :
    x.toUInt16.toBitVec.getLsbD i = (decide (i < 8) && x.toBitVec.getLsbD i) := by
  have h : x.toUInt16.toBitVec = x.toBitVec.setWidth 16 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
    have hx : x.toNat < 256 := x.toBitVec.isLt
    change x.toUInt16.toNat = x.toNat % 2 ^ 16
    rw [UInt8.toNat_toUInt16]; exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [h, BitVec.getLsbD_setWidth]
  by_cases hi : i < 8
  · simp [hi, show i < 16 by omega]
  · simp [hi, BitVec.getLsbD_of_ge x.toBitVec i (show 8 ≤ i by omega)]

private theorem u8_toUInt32_getLsbD (x : UInt8) (i : Nat) :
    x.toUInt32.toBitVec.getLsbD i = (decide (i < 8) && x.toBitVec.getLsbD i) := by
  have h : x.toUInt32.toBitVec = x.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
    have hx : x.toNat < 256 := x.toBitVec.isLt
    change x.toUInt32.toNat = x.toNat % 2 ^ 32
    rw [UInt8.toNat_toUInt32]; exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [h, BitVec.getLsbD_setWidth]
  by_cases hi : i < 8
  · simp [hi, show i < 32 by omega]
  · simp [hi, BitVec.getLsbD_of_ge x.toBitVec i (show 8 ≤ i by omega)]

private theorem u8_toUInt64_getLsbD (x : UInt8) (i : Nat) :
    x.toUInt64.toBitVec.getLsbD i = (decide (i < 8) && x.toBitVec.getLsbD i) := by
  have h : x.toUInt64.toBitVec = x.toBitVec.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
    have hx : x.toNat < 256 := x.toBitVec.isLt
    change x.toUInt64.toNat = x.toNat % 2 ^ 64
    rw [UInt8.toNat_toUInt64]; exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [h, BitVec.getLsbD_setWidth]
  by_cases hi : i < 8
  · simp [hi, show i < 64 by omega]
  · simp [hi, BitVec.getLsbD_of_ge x.toBitVec i (show 8 ≤ i by omega)]

private theorem u16_toUInt64_getLsbD (x : UInt16) (i : Nat) :
    x.toUInt64.toBitVec.getLsbD i = (decide (i < 16) && x.toBitVec.getLsbD i) := by
  have h : x.toUInt64.toBitVec = x.toBitVec.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
    have hx : x.toNat < 2 ^ 16 := x.toBitVec.isLt
    change x.toUInt64.toNat = x.toNat % 2 ^ 64
    rw [UInt16.toNat_toUInt64]; exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [h, BitVec.getLsbD_setWidth]
  by_cases hi : i < 16
  · simp [hi, show i < 64 by omega]
  · simp [hi, BitVec.getLsbD_of_ge x.toBitVec i (show 16 ≤ i by omega)]

private theorem u32_toUInt64_getLsbD (x : UInt32) (i : Nat) :
    x.toUInt64.toBitVec.getLsbD i = (decide (i < 32) && x.toBitVec.getLsbD i) := by
  rw [uint32_toUInt64_toBitVec, BitVec.getLsbD_setWidth]
  by_cases hi : i < 32
  · simp [hi, show i < 64 by omega]
  · simp [hi, BitVec.getLsbD_of_ge x.toBitVec i (show 32 ≤ i by omega)]

private theorem u16_toUInt8_getLsbD (w : UInt16) (i : Nat) (hi : i < 8) :
    w.toUInt8.toBitVec.getLsbD i = w.toBitVec.getLsbD i := by
  have h : w.toUInt8.toBitVec = w.toBitVec.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt16.toNat_toUInt8 _
  rw [h, BitVec.getLsbD_setWidth]; simp [hi]

private theorem u64_toUInt8_getLsbD (w : UInt64) (i : Nat) (hi : i < 8) :
    w.toUInt8.toBitVec.getLsbD i = w.toBitVec.getLsbD i := by
  have h : w.toUInt8.toBitVec = w.toBitVec.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt64.toNat_toUInt8 _
  rw [h, BitVec.getLsbD_setWidth]; simp [hi]

private theorem u64_toUInt16_getLsbD (w : UInt64) (i : Nat) (hi : i < 16) :
    w.toUInt16.toBitVec.getLsbD i = w.toBitVec.getLsbD i := by
  have h : w.toUInt16.toBitVec = w.toBitVec.setWidth 16 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt64.toNat_toUInt16 _
  rw [h, BitVec.getLsbD_setWidth]; simp [hi]

private theorem u64_toUInt32_getLsbD (w : UInt64) (i : Nat) (hi : i < 32) :
    w.toUInt32.toBitVec.getLsbD i = w.toBitVec.getLsbD i := by
  rw [uint64_toUInt32_toBitVec, BitVec.getLsbD_setWidth]; simp [hi]

end BitHelpers

/-! ## 2. `BitSet` Lemmas -/

namespace BitSet

@[simp] theorem bytes_empty (n : Nat) : (BitSet.empty n).bytes = zeroByteArray ((n + 7) / 8) := rfl

@[simp] theorem size_empty (n : Nat) : (BitSet.empty n).bytes.size = (n + 7) / 8 := by
  simp [BitSet.empty]

@[simp] theorem numBits_set (bs : BitSet) (idx : Nat) : (bs.set idx).numBits = bs.numBits := by
  dsimp only [set]; split <;> rfl

@[simp] theorem size_clear (bs : BitSet) (idx : Nat) : (bs.clear idx).bytes.size = bs.bytes.size := by
  dsimp only [clear]; split <;> simp [ByteArray.size_set!]

private theorem byteArray_get!_set!_self (b : ByteArray) (i : Nat) (v : UInt8) (h : i < b.size) :
    (b.set! i v).get! i = v :=
  getElem_bang_set_bang_self b.data i v h

private theorem byteArray_get!_set!_ne (b : ByteArray) (i j : Nat) (v : UInt8) (hne : i ≠ j) :
    (b.set! i v).get! j = b.get! j :=
  getElem_bang_set_bang_ne b.data i j v hne

private theorem u8_set_bit_test (cur : UInt8) (k : Nat) (hk : k < 8) :
    (((cur ||| ((1 : UInt8) <<< k.toUInt8)) >>> k.toUInt8) &&& (1 : UInt8)) = 1 := by
  have hkn : k.toUInt8.toNat = k := by
    simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show k < 256 by omega)]
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [UInt8.toBitVec_and, BitVec.getLsbD_and, u8_shr_getLsbD _ k.toUInt8 (by omega) j, hkn]
  have h1 : ∀ m : Fin 8, (1 : UInt8).toBitVec.getLsbD m.val = decide (m.val = 0) := by decide
  rw [h1 ⟨j, hj⟩]
  by_cases hj0 : j = 0
  · subst hj0
    rw [Nat.add_zero, UInt8.toBitVec_or, BitVec.getLsbD_or,
        u8_shl_getLsbD _ k.toUInt8 (by omega) k hk, hkn]
    simp
  · simp [hj0]

private theorem u8_set_other_bit_test (cur : UInt8) (k1 k2 : Nat)
    (hk1 : k1 < 8) (hk2 : k2 < 8) (hne : k1 ≠ k2) :
    (((cur ||| ((1 : UInt8) <<< k1.toUInt8)) >>> k2.toUInt8) &&& (1 : UInt8)) =
      ((cur >>> k2.toUInt8) &&& (1 : UInt8)) := by
  have hk1n : k1.toUInt8.toNat = k1 := by
    simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show k1 < 256 by omega)]
  have hk2n : k2.toUInt8.toNat = k2 := by
    simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show k2 < 256 by omega)]
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [UInt8.toBitVec_and, UInt8.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_and,
      u8_shr_getLsbD _ k2.toUInt8 (by omega) j, u8_shr_getLsbD _ k2.toUInt8 (by omega) j, hk2n]
  have h1 : ∀ m : Fin 8, (1 : UInt8).toBitVec.getLsbD m.val = decide (m.val = 0) := by decide
  rw [h1 ⟨j, hj⟩]
  by_cases hj0 : j = 0
  · subst hj0
    rw [Nat.add_zero, UInt8.toBitVec_or, BitVec.getLsbD_or,
        u8_shl_getLsbD _ k1.toUInt8 (by omega) k2 hk2, hk1n]
    by_cases hle : k1 ≤ k2
    · rw [h1 ⟨k2 - k1, by omega⟩]
      simp [hle, show k2 - k1 ≠ 0 by omega]
    · simp [hle]
  · simp [hj0]

theorem test_set_self (bs : BitSet) (idx : Nat) (h : idx / 8 < bs.bytes.size) :
    (bs.set idx).test idx = true := by
  unfold test set
  simp only [h, ↓reduceIte, ByteArray.size_set!]
  rw [byteArray_get!_set!_self _ _ _ h]
  rw [u8_set_bit_test _ (idx % 8) (Nat.mod_lt idx (by omega))]
  rfl

theorem test_set_ne (bs : BitSet) (idx1 idx2 : Nat) (hne : idx1 ≠ idx2) :
    (bs.set idx1).test idx2 = bs.test idx2 := by
  unfold test set
  by_cases h1 : idx1 / 8 < bs.bytes.size
  · simp only [h1, ↓reduceIte, ByteArray.size_set!]
    by_cases h2 : idx2 / 8 < bs.bytes.size
    · simp only [h2, ↓reduceIte]
      by_cases hbyte : idx1 / 8 = idx2 / 8
      · rw [← hbyte, byteArray_get!_set!_self _ _ _ h1]
        have hbit : idx1 % 8 ≠ idx2 % 8 := by omega
        rw [u8_set_other_bit_test _ (idx1 % 8) (idx2 % 8)
              (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hbit]
      · rw [byteArray_get!_set!_ne _ _ _ _ hbyte]
    · simp only [h2, ↓reduceIte]
  · simp only [h1, ↓reduceIte]

theorem test_set_mono (bs : BitSet) (idx1 idx2 : Nat) (ht : bs.test idx2 = true) :
    (bs.set idx1).test idx2 = true := by
  by_cases heq : idx1 = idx2
  · subst heq
    unfold test at ht
    by_cases hlt : idx1 / 8 < bs.bytes.size
    · exact test_set_self bs idx1 hlt
    · simp [hlt] at ht
  · rw [test_set_ne bs idx1 idx2 heq]; exact ht

end BitSet

/-! ## 3. Pure-Kernel `IrOpView.decodeSlot_encodeSlot` Roundtrip Proof -/

namespace IrOpView

/-- Well-formedness bounds required for lossless 16-byte `encodeSlot` / `decodeSlot` roundtrip. -/
def WellFormed : IrOpView → Prop
  | .checkedWindow ws _ _ _ _              => ws.toNat < 2
  | .fastWinLoad ws _ _ _ _ _              => ws.toNat < 2
  | .fastWinStoreReg ws _ _ _ _ _          => ws.toNat < 2
  | .fastWinStoreImm ws _ _ _ _ _          => ws.toNat < 2
  | .macroOp _ _ cuTaken cuAlt _ _ _ _ _ _ => cuTaken.toNat < 16 ∧ cuAlt.toNat < 16
  | _                                      => True

theorem ofInsn_wf (i : Insn) : (ofInsn i).WellFormed := by
  cases i <;> trivial

private theorem packLo_getLsbD (b0 b1 b2 b3 : UInt8) (u16a u16b : UInt16) (i : Nat) (hi : i < 64) :
    (packLo b0 b1 b2 b3 u16a u16b).toBitVec.getLsbD i =
      if i < 8 then b0.toBitVec.getLsbD i
      else if i < 16 then b1.toBitVec.getLsbD (i - 8)
      else if i < 24 then b2.toBitVec.getLsbD (i - 16)
      else if i < 32 then b3.toBitVec.getLsbD (i - 24)
      else if i < 48 then u16a.toBitVec.getLsbD (i - 32)
      else u16b.toBitVec.getLsbD (i - 48) := by
  unfold packLo
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or]
  rw [u64_shl_getLsbD _ 8 (by decide) i hi, u64_shl_getLsbD _ 16 (by decide) i hi,
      u64_shl_getLsbD _ 24 (by decide) i hi, u64_shl_getLsbD _ 32 (by decide) i hi,
      u64_shl_getLsbD _ 48 (by decide) i hi,
      u8_toUInt64_getLsbD, u8_toUInt64_getLsbD, u8_toUInt64_getLsbD, u8_toUInt64_getLsbD,
      u16_toUInt64_getLsbD, u16_toUInt64_getLsbD]
  have h8n  : (8  : UInt64).toNat = 8  := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl
  have h24n : (24 : UInt64).toNat = 24 := rfl
  have h32n : (32 : UInt64).toNat = 32 := rfl
  have h48n : (48 : UInt64).toNat = 48 := rfl
  simp only [h8n, h16n, h24n, h32n, h48n]
  split
  · rename_i h1
    simp [h1, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega,
          show ¬ (32 ≤ i) by omega, show ¬ (48 ≤ i) by omega]
  · split
    · rename_i h1 h2
      simp [h1, show 8 ≤ i by omega, show i - 8 < 8 by omega,
            show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega,
            show ¬ (32 ≤ i) by omega, show ¬ (48 ≤ i) by omega]
    · split
      · rename_i h1 h2 h3
        simp [h1, show ¬ (i - 8 < 8) by omega, show 16 ≤ i by omega, show i - 16 < 8 by omega,
              show ¬ (24 ≤ i) by omega, show ¬ (32 ≤ i) by omega, show ¬ (48 ≤ i) by omega]
      · split
        · rename_i h1 h2 h3 h4
          simp [h1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
                show 24 ≤ i by omega, show i - 24 < 8 by omega,
                show ¬ (32 ≤ i) by omega, show ¬ (48 ≤ i) by omega]
        · split
          · rename_i h1 h2 h3 h4 h5
            simp [h1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
                  show ¬ (i - 24 < 8) by omega, show 32 ≤ i by omega, show i - 32 < 16 by omega,
                  show ¬ (48 ≤ i) by omega]
          · rename_i h1 h2 h3 h4 h5
            simp [h1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
                  show ¬ (i - 24 < 8) by omega, show ¬ (i - 32 < 16) by omega,
                  show 48 ≤ i by omega, show i - 48 < 16 by omega]

@[simp] theorem byte0_packLo (b0 b1 b2 b3 : UInt8) (u16a u16b : UInt16) :
    byte0 (packLo b0 b1 b2 b3 u16a u16b) = b0 := by
  unfold byte0; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [u64_toUInt8_getLsbD _ i hi, packLo_getLsbD _ _ _ _ _ _ i (by omega)]; simp [hi]

@[simp] theorem byte1_packLo (b0 b1 b2 b3 : UInt8) (u16a u16b : UInt16) :
    byte1 (packLo b0 b1 b2 b3 u16a u16b) = b1 := by
  unfold byte1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [u64_toUInt8_getLsbD _ i hi, u64_shr_getLsbD _ 8 (by decide) i]
  change (packLo b0 b1 b2 b3 u16a u16b).toBitVec.getLsbD (8 + i) = _
  rw [packLo_getLsbD _ _ _ _ _ _ (8 + i) (by omega)]
  simp [show ¬ (8 + i < 8) by omega, show 8 + i < 16 by omega]

@[simp] theorem byte2_packLo (b0 b1 b2 b3 : UInt8) (u16a u16b : UInt16) :
    byte2 (packLo b0 b1 b2 b3 u16a u16b) = b2 := by
  unfold byte2; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [u64_toUInt8_getLsbD _ i hi, u64_shr_getLsbD _ 16 (by decide) i]
  change (packLo b0 b1 b2 b3 u16a u16b).toBitVec.getLsbD (16 + i) = _
  rw [packLo_getLsbD _ _ _ _ _ _ (16 + i) (by omega)]
  simp [show ¬ (16 + i < 8) by omega, show ¬ (16 + i < 16) by omega, show 16 + i < 24 by omega]

@[simp] theorem byte3_packLo (b0 b1 b2 b3 : UInt8) (u16a u16b : UInt16) :
    byte3 (packLo b0 b1 b2 b3 u16a u16b) = b3 := by
  unfold byte3; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [u64_toUInt8_getLsbD _ i hi, u64_shr_getLsbD _ 24 (by decide) i]
  change (packLo b0 b1 b2 b3 u16a u16b).toBitVec.getLsbD (24 + i) = _
  rw [packLo_getLsbD _ _ _ _ _ _ (24 + i) (by omega)]
  simp [show ¬ (24 + i < 8) by omega, show ¬ (24 + i < 16) by omega,
        show ¬ (24 + i < 24) by omega, show 24 + i < 32 by omega]

@[simp] theorem half2_packLo (b0 b1 b2 b3 : UInt8) (u16a u16b : UInt16) :
    half2 (packLo b0 b1 b2 b3 u16a u16b) = u16a := by
  unfold half2; apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [u64_toUInt16_getLsbD _ i hi, u64_shr_getLsbD _ 32 (by decide) i]
  change (packLo b0 b1 b2 b3 u16a u16b).toBitVec.getLsbD (32 + i) = _
  rw [packLo_getLsbD _ _ _ _ _ _ (32 + i) (by omega)]
  simp [show ¬ (32 + i < 8) by omega, show ¬ (32 + i < 16) by omega,
        show ¬ (32 + i < 24) by omega, show ¬ (32 + i < 32) by omega, show 32 + i < 48 by omega]

@[simp] theorem half3_packLo (b0 b1 b2 b3 : UInt8) (u16a u16b : UInt16) :
    half3 (packLo b0 b1 b2 b3 u16a u16b) = u16b := by
  unfold half3; apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [u64_toUInt16_getLsbD _ i hi, u64_shr_getLsbD _ 48 (by decide) i]
  change (packLo b0 b1 b2 b3 u16a u16b).toBitVec.getLsbD (48 + i) = _
  rw [packLo_getLsbD _ _ _ _ _ _ (48 + i) (by omega)]
  simp [show ¬ (48 + i < 8) by omega, show ¬ (48 + i < 16) by omega,
        show ¬ (48 + i < 24) by omega, show ¬ (48 + i < 32) by omega, show ¬ (48 + i < 48) by omega]

@[simp] theorem word0_packHi (lo32 hi32 : UInt32) :
    word0 (packHi lo32 hi32) = lo32 := by
  unfold word0 packHi; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [u64_toUInt32_getLsbD _ i hi, UInt64.toBitVec_or, BitVec.getLsbD_or,
      u64_shl_getLsbD _ 32 (by decide) i (by omega), u32_toUInt64_getLsbD]
  have h32n : (32 : UInt64).toNat = 32 := rfl
  simp [h32n, hi, show ¬ (32 ≤ i) by omega]

@[simp] theorem word1_packHi (lo32 hi32 : UInt32) :
    word1 (packHi lo32 hi32) = hi32 := by
  unfold word1 packHi; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [u64_toUInt32_getLsbD _ i hi, u64_shr_getLsbD _ 32 (by decide) i,
      UInt64.toBitVec_or, BitVec.getLsbD_or,
      u64_shl_getLsbD _ 32 (by decide) ((32 : UInt64).toNat + i) (by have : (32 : UInt64).toNat = 32 := rfl; omega),
      u32_toUInt64_getLsbD, u32_toUInt64_getLsbD]
  have h32n : (32 : UInt64).toNat = 32 := rfl
  simp [h32n, hi, show ¬ (32 + i < 32) by omega, show 32 ≤ 32 + i by omega]

private theorem u16_pack_lo (a b : UInt8) :
    (a.toUInt16 ||| (b.toUInt16 <<< (8 : UInt16))).toUInt8 = a := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [u16_toUInt8_getLsbD _ i hi, UInt16.toBitVec_or, BitVec.getLsbD_or,
      u16_shl_getLsbD _ 8 (by decide) i (by omega), u8_toUInt16_getLsbD]
  have h8n : (8 : UInt16).toNat = 8 := rfl
  simp [h8n, hi, show ¬ (8 ≤ i) by omega]

private theorem u16_pack_hi (a b : UInt8) :
    ((a.toUInt16 ||| (b.toUInt16 <<< (8 : UInt16))) >>> (8 : UInt16)).toUInt8 = b := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [u16_toUInt8_getLsbD _ i hi, u16_shr_getLsbD _ 8 (by decide) i,
      UInt16.toBitVec_or, BitVec.getLsbD_or,
      u16_shl_getLsbD _ 8 (by decide) ((8 : UInt16).toNat + i) (by have : (8 : UInt16).toNat = 8 := rfl; omega),
      u8_toUInt16_getLsbD, u8_toUInt16_getLsbD]
  have h8n : (8 : UInt16).toNat = 8 := rfl
  simp [h8n, hi, show ¬ (8 + i < 8) by omega, show 8 ≤ 8 + i by omega]

private theorem u8_lt2_cases (x : UInt8) (h : x.toNat < 2) : x = 0 ∨ x = 1 := by
  have hx : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases hx with h0 | h1
  · exact Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0))
  · exact Or.inr (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1))

private theorem u8_pack_nibble_lo (a b : UInt8) (ha : a.toNat < 16) :
    (((a &&& (0x0F : UInt8)) ||| ((b &&& (0x0F : UInt8)) <<< (4 : UInt8))) &&& (0x0F : UInt8)) = a := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h15 : ∀ k : Fin 8, (0x0F : UInt8).toBitVec.getLsbD k.val = decide (k.val < 4) := by decide
  have h4n : (4 : UInt8).toNat = 4 := rfl
  rw [UInt8.toBitVec_and, UInt8.toBitVec_or, UInt8.toBitVec_and, BitVec.getLsbD_and,
      BitVec.getLsbD_or, BitVec.getLsbD_and, u8_shl_getLsbD _ 4 (by decide) i hi, h4n, h15 ⟨i, hi⟩]
  by_cases hlt : i < 4
  · simp [hlt, show ¬ (4 ≤ i) by omega]
  · have ha0 : a.toBitVec.getLsbD i = false := by
      change Nat.testBit a.toNat i = false
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hp : 16 ≤ 2 ^ i := by
        calc 16 = 2 ^ 4 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.div_eq_of_lt (by omega)]; rfl
    simp [hlt, ha0]

private theorem u8_pack_nibble_hi (a b : UInt8) (hb : b.toNat < 16) :
    (((a &&& (0x0F : UInt8)) ||| ((b &&& (0x0F : UInt8)) <<< (4 : UInt8))) >>> (4 : UInt8)) = b := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h15 : ∀ k : Fin 8, (0x0F : UInt8).toBitVec.getLsbD k.val = decide (k.val < 4) := by decide
  have h4n : (4 : UInt8).toNat = 4 := rfl
  rw [u8_shr_getLsbD _ 4 (by decide) i, h4n]
  by_cases hlt : i < 4
  · have h4i : 4 + i < 8 := by omega
    rw [UInt8.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_and, BitVec.getLsbD_and,
        u8_shl_getLsbD _ 4 (by decide) (4 + i) h4i, h4n, UInt8.toBitVec_and, BitVec.getLsbD_and,
        h15 ⟨4 + i, h4i⟩, show 4 + i - 4 = i by omega, h15 ⟨i, hi⟩]
    simp [hlt, show ¬ (4 + i < 4) by omega, show 4 ≤ 4 + i by omega]
  · have hb0 : b.toBitVec.getLsbD i = false := by
      change Nat.testBit b.toNat i = false
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hp : 16 ≤ 2 ^ i := by
        calc 16 = 2 ^ 4 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.div_eq_of_lt (by omega)]; rfl
    rw [BitVec.getLsbD_of_ge _ (4 + i) (by omega), hb0]

private theorem int16_ofUInt16_toUInt16 (x : Int16) : Int16.ofUInt16 x.toUInt16 = x := by
  cases x; rfl

private theorem int32_ofUInt32_toUInt32 (x : Int32) : Int32.ofUInt32 x.toUInt32 = x := by
  cases x; rfl

/-- **Universal Pure-Kernel 16-Byte Slot Codec Roundtrip (`IrOpView.decodeSlot_encodeSlot`):**
    Encoding any well-formed `IrOpView` into `(lo, hi) : UInt64 × UInt64` and decoding back
    is the exact identity (`0 sorry`, `0 bv_decide`). -/
theorem decodeSlot_encodeSlot (op : IrOpView) (hwf : op.WellFormed) :
    decodeSlot (encodeSlot op).1 (encodeSlot op).2 = op := by
  cases op with
  | empty => rfl
  | alu64Imm op dst imm => simp [encodeSlot, decodeSlot, int32_ofUInt32_toUInt32]
  | alu64Reg op dst src => simp [encodeSlot, decodeSlot]
  | alu32Imm op dst imm => simp [encodeSlot, decodeSlot, int32_ofUInt32_toUInt32]
  | alu32Reg op dst src => simp [encodeSlot, decodeSlot]
  | endian kind dst => simp [encodeSlot, decodeSlot]
  | lddw dst imm64 => simp [encodeSlot, decodeSlot]
  | ldx w dst src off => simp [encodeSlot, decodeSlot, int16_ofUInt16_toUInt16]
  | stx w dst src off => simp [encodeSlot, decodeSlot, int16_ofUInt16_toUInt16]
  | stImm w dst off imm => simp [encodeSlot, decodeSlot, int16_ofUInt16_toUInt16, int32_ofUInt32_toUInt32]
  | ja off => simp [encodeSlot, decodeSlot, int16_ofUInt16_toUInt16]
  | jcc64Imm c dst off imm => simp [encodeSlot, decodeSlot, int16_ofUInt16_toUInt16, int32_ofUInt32_toUInt32]
  | jcc64Reg c dst src off => simp [encodeSlot, decodeSlot, int16_ofUInt16_toUInt16]
  | jcc32Imm c dst off imm => simp [encodeSlot, decodeSlot, int16_ofUInt16_toUInt16, int32_ofUInt32_toUInt32]
  | jcc32Reg c dst src off => simp [encodeSlot, decodeSlot, int16_ofUInt16_toUInt16]
  | callImm tgt => simp [encodeSlot, decodeSlot]
  | callSyscall hash => simp [encodeSlot, decodeSlot]
  | callReg r => simp [encodeSlot, decodeSlot]
  | exit => simp [encodeSlot, decodeSlot]
  | nop cu => simp [encodeSlot, decodeSlot]
  | frameBump delta => simp [encodeSlot, decodeSlot, int32_ofUInt32_toUInt32]
  | fastFrameLoad w dst off => simp [encodeSlot, decodeSlot, int16_ofUInt16_toUInt16]
  | fastFrameStoreReg w src off => simp [encodeSlot, decodeSlot, int16_ofUInt16_toUInt16]
  | fastFrameStoreImm w off imm => simp [encodeSlot, decodeSlot, int16_ofUInt16_toUInt16, int32_ofUInt32_toUInt32]
  | checkedWindow ws wr base minOff span =>
    rcases u8_lt2_cases ws hwf with rfl | rfl <;> cases wr <;>
      simp [encodeSlot, decodeSlot, int32_ofUInt32_toUInt32]
  | fastWinLoad ws w dst base origOff delta =>
    rcases u8_lt2_cases ws hwf with rfl | rfl <;> cases w <;>
      simp [encodeSlot, decodeSlot, memWidthToU8, memWidthOfU8, int16_ofUInt16_toUInt16]
  | fastWinStoreReg ws w base src origOff delta =>
    rcases u8_lt2_cases ws hwf with rfl | rfl <;> cases w <;>
      simp [encodeSlot, decodeSlot, memWidthToU8, memWidthOfU8, int16_ofUInt16_toUInt16]
  | fastWinStoreImm ws w base origOff delta imm =>
    rcases u8_lt2_cases ws hwf with rfl | rfl <;> cases w <;>
      simp [encodeSlot, decodeSlot, memWidthToU8, memWidthOfU8,
            int16_ofUInt16_toUInt16, int32_ofUInt32_toUInt32]
  | fusedCmpBranch is32 isImm aluOp cond dst src brOff aluImm cmpImm =>
    cases is32 <;> cases isImm <;> cases cond <;>
      simp only [encodeSlot, decodeSlot, byte0_packLo, byte1_packLo, byte2_packLo,
        half2_packLo, half3_packLo, word0_packHi, word1_packHi, aluOpOfU8_toU8,
        u16_pack_lo, u16_pack_hi, int16_ofUInt16_toUInt16, int32_ofUInt32_toUInt32] <;>
      rfl
  | macroOp kind spanSlots cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 =>
    simp only [encodeSlot, decodeSlot, byte0_packLo, byte1_packLo, byte2_packLo, byte3_packLo,
      half2_packLo, half3_packLo, word0_packHi, word1_packHi, MacroKind.ofU8_toU8,
      u16_pack_lo, u16_pack_hi, u8_pack_nibble_lo _ _ hwf.1, u8_pack_nibble_hi _ _ hwf.2]
    rfl

end IrOpView

/-! ## 4. Flat `ByteArray` `writeU64LE` / `readU64LE` & `PackedIrProg.getSlot_setSlot` -/

@[simp] theorem writeU64LE_size (buf : ByteArray) (off : Nat) (v : UInt64) :
    (writeU64LE buf off v).size = buf.size :=
  writeBytesLE_size buf off .b8 v

private theorem byteArray_get!_set!_self_aux (b : ByteArray) (i : Nat) (v : UInt8) (h : i < b.size) :
    (b.set! i v).get! i = v :=
  getElem_bang_set_bang_self b.data i v h

private theorem byteArray_get!_set!_ne_aux (b : ByteArray) (i j : Nat) (v : UInt8) (hne : i ≠ j) :
    (b.set! i v).get! j = b.get! j :=
  getElem_bang_set_bang_ne b.data i j v hne

private theorem writeU64LE_get!_0 (buf : ByteArray) (off : Nat) (v : UInt64) (h : off + 8 ≤ buf.size) :
    (writeU64LE buf off v).get! off = (v &&& 0xFF).toUInt8 := by
  simp only [writeU64LE, writeBytesLE]
  rw [byteArray_get!_set!_ne_aux _ _ _ _ (by omega), byteArray_get!_set!_ne_aux _ _ _ _ (by omega),
      byteArray_get!_set!_ne_aux _ _ _ _ (by omega), byteArray_get!_set!_ne_aux _ _ _ _ (by omega),
      byteArray_get!_set!_ne_aux _ _ _ _ (by omega), byteArray_get!_set!_ne_aux _ _ _ _ (by omega),
      byteArray_get!_set!_ne_aux _ _ _ _ (by omega), byteArray_get!_set!_self_aux _ _ _ (by omega)]

private theorem writeU64LE_get!_1 (buf : ByteArray) (off : Nat) (v : UInt64) (h : off + 8 ≤ buf.size) :
    (writeU64LE buf off v).get! (off + 1) = ((v >>> 8) &&& 0xFF).toUInt8 := by
  simp only [writeU64LE, writeBytesLE]
  rw [byteArray_get!_set!_ne_aux _ _ _ _ (by omega), byteArray_get!_set!_ne_aux _ _ _ _ (by omega),
      byteArray_get!_set!_ne_aux _ _ _ _ (by omega), byteArray_get!_set!_ne_aux _ _ _ _ (by omega),
      byteArray_get!_set!_ne_aux _ _ _ _ (by omega), byteArray_get!_set!_ne_aux _ _ _ _ (by omega),
      byteArray_get!_set!_self_aux _ _ _ (by simp [ByteArray.size_set!]; omega)]

private theorem writeU64LE_get!_2 (buf : ByteArray) (off : Nat) (v : UInt64) (h : off + 8 ≤ buf.size) :
    (writeU64LE buf off v).get! (off + 2) = ((v >>> 16) &&& 0xFF).toUInt8 := by
  simp only [writeU64LE, writeBytesLE]
  rw [byteArray_get!_set!_ne_aux _ _ _ _ (by omega), byteArray_get!_set!_ne_aux _ _ _ _ (by omega),
      byteArray_get!_set!_ne_aux _ _ _ _ (by omega), byteArray_get!_set!_ne_aux _ _ _ _ (by omega),
      byteArray_get!_set!_ne_aux _ _ _ _ (by omega),
      byteArray_get!_set!_self_aux _ _ _ (by simp [ByteArray.size_set!]; omega)]

private theorem writeU64LE_get!_3 (buf : ByteArray) (off : Nat) (v : UInt64) (h : off + 8 ≤ buf.size) :
    (writeU64LE buf off v).get! (off + 3) = ((v >>> 24) &&& 0xFF).toUInt8 := by
  simp only [writeU64LE, writeBytesLE]
  rw [byteArray_get!_set!_ne_aux _ _ _ _ (by omega), byteArray_get!_set!_ne_aux _ _ _ _ (by omega),
      byteArray_get!_set!_ne_aux _ _ _ _ (by omega), byteArray_get!_set!_ne_aux _ _ _ _ (by omega),
      byteArray_get!_set!_self_aux _ _ _ (by simp [ByteArray.size_set!]; omega)]

private theorem writeU64LE_get!_4 (buf : ByteArray) (off : Nat) (v : UInt64) (h : off + 8 ≤ buf.size) :
    (writeU64LE buf off v).get! (off + 4) = ((v >>> 32) &&& 0xFF).toUInt8 := by
  simp only [writeU64LE, writeBytesLE]
  rw [byteArray_get!_set!_ne_aux _ _ _ _ (by omega), byteArray_get!_set!_ne_aux _ _ _ _ (by omega),
      byteArray_get!_set!_ne_aux _ _ _ _ (by omega),
      byteArray_get!_set!_self_aux _ _ _ (by simp [ByteArray.size_set!]; omega)]

private theorem writeU64LE_get!_5 (buf : ByteArray) (off : Nat) (v : UInt64) (h : off + 8 ≤ buf.size) :
    (writeU64LE buf off v).get! (off + 5) = ((v >>> 40) &&& 0xFF).toUInt8 := by
  simp only [writeU64LE, writeBytesLE]
  rw [byteArray_get!_set!_ne_aux _ _ _ _ (by omega), byteArray_get!_set!_ne_aux _ _ _ _ (by omega),
      byteArray_get!_set!_self_aux _ _ _ (by simp [ByteArray.size_set!]; omega)]

private theorem writeU64LE_get!_6 (buf : ByteArray) (off : Nat) (v : UInt64) (h : off + 8 ≤ buf.size) :
    (writeU64LE buf off v).get! (off + 6) = ((v >>> 48) &&& 0xFF).toUInt8 := by
  simp only [writeU64LE, writeBytesLE]
  rw [byteArray_get!_set!_ne_aux _ _ _ _ (by omega),
      byteArray_get!_set!_self_aux _ _ _ (by simp [ByteArray.size_set!]; omega)]

private theorem writeU64LE_get!_7 (buf : ByteArray) (off : Nat) (v : UInt64) (h : off + 8 ≤ buf.size) :
    (writeU64LE buf off v).get! (off + 7) = ((v >>> 56) &&& 0xFF).toUInt8 := by
  simp only [writeU64LE, writeBytesLE]
  rw [byteArray_get!_set!_self_aux _ _ _ (by simp [ByteArray.size_set!]; omega)]

private theorem writeU64LE_get!_out (buf : ByteArray) (off j : Nat) (v : UInt64)
    (hout : j < off ∨ off + 8 ≤ j) :
    (writeU64LE buf off v).get! j = buf.get! j := by
  simp only [writeU64LE, writeBytesLE]
  rw [byteArray_get!_set!_ne_aux _ _ _ _ (by omega), byteArray_get!_set!_ne_aux _ _ _ _ (by omega),
      byteArray_get!_set!_ne_aux _ _ _ _ (by omega), byteArray_get!_set!_ne_aux _ _ _ _ (by omega),
      byteArray_get!_set!_ne_aux _ _ _ _ (by omega), byteArray_get!_set!_ne_aux _ _ _ _ (by omega),
      byteArray_get!_set!_ne_aux _ _ _ _ (by omega), byteArray_get!_set!_ne_aux _ _ _ _ (by omega)]

private theorem u8_byte0_toUInt32_getLsbD (v : UInt64) (i : Nat) :
    ((v &&& 0xFF).toUInt8).toUInt32.toBitVec.getLsbD i =
      (decide (i < 8) && v.toBitVec.getLsbD i) := by
  rw [u8_toUInt32_getLsbD]
  by_cases hi8 : i < 8
  · have hff : (0xFF : UInt64).toBitVec.getLsbD i = true := by
      have : ∀ m : Fin 8, (0xFF : UInt64).toBitVec.getLsbD m.val = true := by decide
      exact this ⟨i, hi8⟩
    rw [u64_toUInt8_getLsbD _ i hi8, UInt64.toBitVec_and, BitVec.getLsbD_and, hff]; simp [hi8]
  · simp [hi8]

private theorem u8_byte_toUInt32_getLsbD (v s : UInt64) (hs : s.toNat < 64) (i : Nat) :
    (((v >>> s) &&& 0xFF).toUInt8).toUInt32.toBitVec.getLsbD i =
      (decide (i < 8) && v.toBitVec.getLsbD (s.toNat + i)) := by
  rw [u8_toUInt32_getLsbD]
  by_cases hi8 : i < 8
  · have hff : (0xFF : UInt64).toBitVec.getLsbD i = true := by
      have : ∀ m : Fin 8, (0xFF : UInt64).toBitVec.getLsbD m.val = true := by decide
      exact this ⟨i, hi8⟩
    rw [u64_toUInt8_getLsbD _ i hi8, UInt64.toBitVec_and, BitVec.getLsbD_and,
        u64_shr_getLsbD _ s hs i, hff]
    simp [hi8]
  · simp [hi8]

private theorem readU32LE_writeU64LE_lo (buf : ByteArray) (off : Nat) (v : UInt64)
    (h : off + 8 ≤ buf.size) :
    readU32LE (writeU64LE buf off v) off = v.toUInt32 := by
  unfold readU32LE
  rw [writeU64LE_get!_0 buf off v h, writeU64LE_get!_1 buf off v h,
      writeU64LE_get!_2 buf off v h, writeU64LE_get!_3 buf off v h]
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [u64_toUInt32_getLsbD _ i hi]
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or]
  rw [u32_shl_getLsbD _ 8 (by decide) i hi, u32_shl_getLsbD _ 16 (by decide) i hi,
      u32_shl_getLsbD _ 24 (by decide) i hi,
      u8_byte0_toUInt32_getLsbD v i,
      u8_byte_toUInt32_getLsbD v 8 (by decide),
      u8_byte_toUInt32_getLsbD v 16 (by decide),
      u8_byte_toUInt32_getLsbD v 24 (by decide)]
  have h8n  : (8  : UInt32).toNat = 8  := rfl
  have h16n : (16 : UInt32).toNat = 16 := rfl
  have h24n : (24 : UInt32).toNat = 24 := rfl
  have g8n  : (8  : UInt64).toNat = 8  := rfl
  have g16n : (16 : UInt64).toNat = 16 := rfl
  have g24n : (24 : UInt64).toNat = 24 := rfl
  simp only [h8n, h16n, h24n, g8n, g16n, g24n]
  by_cases h1 : i < 8
  · simp [h1, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega]
  · by_cases h2 : i < 16
    · simp [h1, show 8 ≤ i by omega, show i - 8 < 8 by omega,
            show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega, show 8 + (i - 8) = i by omega]
    · by_cases h3 : i < 24
      · simp [h1, show ¬ (i - 8 < 8) by omega, show 16 ≤ i by omega, show i - 16 < 8 by omega,
              show ¬ (24 ≤ i) by omega, show 16 + (i - 16) = i by omega]
      · simp [h1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
              show 24 ≤ i by omega, show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]

private theorem readU32LE_writeU64LE_hi (buf : ByteArray) (off : Nat) (v : UInt64)
    (h : off + 8 ≤ buf.size) :
    readU32LE (writeU64LE buf off v) (off + 4) = (v >>> 32).toUInt32 := by
  unfold readU32LE
  have h5 : off + 4 + 1 = off + 5 := by omega
  have h6 : off + 4 + 2 = off + 6 := by omega
  have h7 : off + 4 + 3 = off + 7 := by omega
  rw [h5, h6, h7, writeU64LE_get!_4 buf off v h, writeU64LE_get!_5 buf off v h,
      writeU64LE_get!_6 buf off v h, writeU64LE_get!_7 buf off v h]
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [u64_toUInt32_getLsbD _ i hi, u64_shr_getLsbD _ 32 (by decide) i]
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or]
  rw [u32_shl_getLsbD _ 8 (by decide) i hi, u32_shl_getLsbD _ 16 (by decide) i hi,
      u32_shl_getLsbD _ 24 (by decide) i hi,
      u8_byte_toUInt32_getLsbD v 32 (by decide),
      u8_byte_toUInt32_getLsbD v 40 (by decide),
      u8_byte_toUInt32_getLsbD v 48 (by decide),
      u8_byte_toUInt32_getLsbD v 56 (by decide)]
  have h8n  : (8  : UInt32).toNat = 8  := rfl
  have h16n : (16 : UInt32).toNat = 16 := rfl
  have h24n : (24 : UInt32).toNat = 24 := rfl
  have g32n : (32 : UInt64).toNat = 32 := rfl
  have g40n : (40 : UInt64).toNat = 40 := rfl
  have g48n : (48 : UInt64).toNat = 48 := rfl
  have g56n : (56 : UInt64).toNat = 56 := rfl
  simp only [h8n, h16n, h24n, g32n, g40n, g48n, g56n]
  by_cases h1 : i < 8
  · simp [h1, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega]
  · by_cases h2 : i < 16
    · simp [h1, show 8 ≤ i by omega, show i - 8 < 8 by omega,
            show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega, show 40 + (i - 8) = 32 + i by omega]
    · by_cases h3 : i < 24
      · simp [h1, show ¬ (i - 8 < 8) by omega, show 16 ≤ i by omega, show i - 16 < 8 by omega,
              show ¬ (24 ≤ i) by omega, show 48 + (i - 16) = 32 + i by omega]
      · simp [h1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
              show 24 ≤ i by omega, show i - 24 < 8 by omega, show 56 + (i - 24) = 32 + i by omega]

theorem readU64LE_writeU64LE_self (buf : ByteArray) (off : Nat) (v : UInt64)
    (h : off + 8 ≤ buf.size) :
    readU64LE (writeU64LE buf off v) off = v := by
  unfold readU64LE
  rw [readU32LE_writeU64LE_lo buf off v h, readU32LE_writeU64LE_hi buf off v h]
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have g32n : (32 : UInt64).toNat = 32 := rfl
  rw [UInt64.toBitVec_or, BitVec.getLsbD_or, u64_shl_getLsbD _ 32 (by decide) i hi, g32n,
      u32_toUInt64_getLsbD, u32_toUInt64_getLsbD]
  by_cases h32 : i < 32
  · rw [u64_toUInt32_getLsbD _ i h32]
    simp [h32, show ¬ (32 ≤ i) by omega]
  · rw [u64_toUInt32_getLsbD _ (i - 32) (by omega), u64_shr_getLsbD _ 32 (by decide) (i - 32), g32n]
    simp [h32, show 32 ≤ i by omega, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]

theorem readU64LE_writeU64LE_disjoint (buf : ByteArray) (off1 off2 : Nat) (v : UInt64)
    (hdisj : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) :
    readU64LE (writeU64LE buf off1 v) off2 = readU64LE buf off2 := by
  unfold readU64LE readU32LE
  repeat rw [writeU64LE_get!_out buf off1 _ v (by omega)]

namespace PackedIrProg

@[simp] theorem setSlot_version (p : PackedIrProg) (pc : Nat) (op : IrOpView) :
    (p.setSlot pc op).version = p.version := by dsimp only [setSlot]; split <;> rfl

@[simp] theorem setSlot_cfg (p : PackedIrProg) (pc : Nat) (op : IrOpView) :
    (p.setSlot pc op).cfg = p.cfg := by dsimp only [setSlot]; split <;> rfl

@[simp] theorem setSlot_entryPc (p : PackedIrProg) (pc : Nat) (op : IrOpView) :
    (p.setSlot pc op).entryPc = p.entryPc := by dsimp only [setSlot]; split <;> rfl

@[simp] theorem setSlot_numSlots (p : PackedIrProg) (pc : Nat) (op : IrOpView) :
    (p.setSlot pc op).numSlots = p.numSlots := by dsimp only [setSlot]; split <;> rfl

@[simp] theorem setSlot_leaders (p : PackedIrProg) (pc : Nat) (op : IrOpView) :
    (p.setSlot pc op).leaders = p.leaders := by dsimp only [setSlot]; split <;> rfl

@[simp] theorem setSlot_rawText (p : PackedIrProg) (pc : Nat) (op : IrOpView) :
    (p.setSlot pc op).rawText = p.rawText := by dsimp only [setSlot]; split <;> rfl

@[simp] theorem setSlot_slots_size (p : PackedIrProg) (pc : Nat) (op : IrOpView) :
    (p.setSlot pc op).slots.size = p.slots.size := by
  dsimp only [setSlot]; split <;> simp [writeU64LE_size]

theorem setSlot_wf (p : PackedIrProg) (pc : Nat) (op : IrOpView) (hwf : PackedIrWf p) :
    PackedIrWf (p.setSlot pc op) :=
  { slotsSize := by rw [setSlot_slots_size, setSlot_numSlots]; exact hwf.slotsSize
    rawSize   := by rw [setSlot_rawText, setSlot_numSlots]; exact hwf.rawSize
    entryLt   := by rw [setSlot_entryPc, setSlot_numSlots]; exact hwf.entryLt
    entryLead := by unfold isLeader; rw [setSlot_leaders, setSlot_entryPc]; exact hwf.entryLead }

theorem getSlotRaw_setSlot_self (p : PackedIrProg) (pc : Nat) (op : IrOpView)
    (hlt : 16 * pc + 16 ≤ p.slots.size) :
    (p.setSlot pc op).getSlotRaw pc = op.encodeSlot := by
  dsimp only [getSlotRaw, setSlot]
  simp only [hlt, ↓reduceIte, writeU64LE_size]
  have h1 : 16 * pc + 8 ≤ p.slots.size := by omega
  have h2 : 16 * pc + 8 + 8 ≤ (writeU64LE p.slots (16 * pc) op.encodeSlot.1).size := by
    rw [writeU64LE_size]; omega
  rw [readU64LE_writeU64LE_disjoint _ (16 * pc + 8) (16 * pc) _ (Or.inr (by omega)),
      readU64LE_writeU64LE_self _ (16 * pc) _ h1,
      readU64LE_writeU64LE_self _ (16 * pc + 8) _ h2]

theorem getSlotRaw_setSlot_ne (p : PackedIrProg) (pc1 pc2 : Nat) (op : IrOpView) (hne : pc1 ≠ pc2) :
    (p.setSlot pc1 op).getSlotRaw pc2 = p.getSlotRaw pc2 := by
  dsimp only [getSlotRaw, setSlot]
  by_cases h1 : 16 * pc1 + 16 ≤ p.slots.size
  · simp only [h1, ↓reduceIte, writeU64LE_size]
    by_cases h2 : 16 * pc2 + 16 ≤ p.slots.size
    · simp only [h2, ↓reduceIte]
      have hd1 : 16 * pc1 + 8 + 8 ≤ 16 * pc2 ∨ 16 * pc2 + 8 ≤ 16 * pc1 + 8 := by omega
      have hd2 : 16 * pc1 + 8 ≤ 16 * pc2 ∨ 16 * pc2 + 8 ≤ 16 * pc1 := by omega
      have hd3 : 16 * pc1 + 8 + 8 ≤ 16 * pc2 + 8 ∨ 16 * pc2 + 8 + 8 ≤ 16 * pc1 + 8 := by omega
      have hd4 : 16 * pc1 + 8 ≤ 16 * pc2 + 8 ∨ 16 * pc2 + 8 + 8 ≤ 16 * pc1 := by omega
      rw [readU64LE_writeU64LE_disjoint _ (16 * pc1 + 8) (16 * pc2) _ hd1,
          readU64LE_writeU64LE_disjoint _ (16 * pc1) (16 * pc2) _ hd2,
          readU64LE_writeU64LE_disjoint _ (16 * pc1 + 8) (16 * pc2 + 8) _ hd3,
          readU64LE_writeU64LE_disjoint _ (16 * pc1) (16 * pc2 + 8) _ hd4]
    · simp only [h2, ↓reduceIte]
  · simp only [h1, ↓reduceIte]

theorem getSlot_setSlot_self (p : PackedIrProg) (pc : Nat) (op : IrOpView)
    (hlt : 16 * pc + 16 ≤ p.slots.size) (hwf : op.WellFormed) :
    (p.setSlot pc op).getSlot pc = op := by
  unfold getSlot
  rw [getSlotRaw_setSlot_self p pc op hlt]
  exact IrOpView.decodeSlot_encodeSlot op hwf

theorem getSlot_setSlot_ne (p : PackedIrProg) (pc1 pc2 : Nat) (op : IrOpView) (hne : pc1 ≠ pc2) :
    (p.setSlot pc1 op).getSlot pc2 = p.getSlot pc2 := by
  unfold getSlot
  rw [getSlotRaw_setSlot_ne p pc1 pc2 op hne]

end PackedIrProg

/-! ## 5. Canonical Raw-Word Encoder for `liftVerifiedProgram` -/

/-- Canonical 8-byte little-endian raw encoding of a single `RawWord`. -/
@[inline] def writeRawWord (buf : ByteArray) (pc : Nat) (w : RawWord) : ByteArray :=
  let base := 8 * pc
  let b1 : UInt8 := (w.dst &&& (0x0F : UInt8)) ||| ((w.src &&& (0x0F : UInt8)) <<< (4 : UInt8))
  let o16 := w.off.toUInt16
  let lo32 : UInt32 := w.opc.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (o16.toUInt32 <<< 16)
  let word : UInt64 := lo32.toUInt64 ||| (w.imm.toUInt64 <<< 32)
  writeU64LE buf base word

/-- Encode a canonical `Insn` into `1` (or `2` for `lddw`) raw 8-byte sBPF words. -/
def encodeInsnRaw (ver : Version) (pc : Nat) (insn : Insn) : RawWord × Option RawWord :=
  match insn with
  | .lddw dst imm64 =>
    ({ opc := 0x18, dst, src := 0, off := 0, imm := imm64.toUInt32 },
     some { opc := 0x00, dst := 0, src := 0, off := 0, imm := (imm64 >>> 32).toUInt32 })
  | .ldx w dst src off =>
    let opc : UInt8 := if ver.moveMemClasses then
      match w with | .b1 => 0x2c | .b2 => 0x3c | .b4 => 0x8c | .b8 => 0x9c
    else
      match w with | .b1 => 0x71 | .b2 => 0x69 | .b4 => 0x61 | .b8 => 0x79
    ({ opc, dst, src, off, imm := 0 }, none)
  | .stx w dst src off =>
    let opc : UInt8 := if ver.moveMemClasses then
      match w with | .b1 => 0x2f | .b2 => 0x3f | .b4 => 0x8f | .b8 => 0x9f
    else
      match w with | .b1 => 0x73 | .b2 => 0x6b | .b4 => 0x63 | .b8 => 0x7b
    ({ opc, dst, src, off, imm := 0 }, none)
  | .stImm w dst off imm =>
    let opc : UInt8 := if ver.moveMemClasses then
      match w with | .b1 => 0x27 | .b2 => 0x37 | .b4 => 0x87 | .b8 => 0x97
    else
      match w with | .b1 => 0x72 | .b2 => 0x6a | .b4 => 0x62 | .b8 => 0x7a
    ({ opc, dst, src := 0, off, imm := imm.toUInt32 }, none)
  | .alu64Imm op dst imm =>
    let opc : UInt8 := match op with
      | .add => 0x07 | .sub => 0x17 | .or => 0x47 | .and => 0x57 | .lsh => 0x67 | .rsh => 0x77
      | .neg => 0x87 | .xor => 0xa7 | .mov => 0xb7 | .arsh => 0xc7 | .hor64 => 0xf7
      | .mul => if ver.enablePqr then 0x96 else 0x27
      | .div => if ver.enablePqr then 0x56 else 0x37
      | .mod => if ver.enablePqr then 0x76 else 0x97
      | .uhmul => 0x36 | .shmul => 0xb6 | .sdiv => 0xd6 | .smod => 0xf6
    ({ opc, dst, src := 0, off := 0, imm := imm.toUInt32 }, none)
  | .alu64Reg op dst src =>
    let opc : UInt8 := match op with
      | .add => 0x0f | .sub => 0x1f | .or => 0x4f | .and => 0x5f | .lsh => 0x6f | .rsh => 0x7f
      | .neg => 0x8f | .xor => 0xaf | .mov => 0xbf | .arsh => 0xcf | .hor64 => 0xff
      | .mul => if ver.enablePqr then 0x9e else 0x2f
      | .div => if ver.enablePqr then 0x5e else 0x3f
      | .mod => if ver.enablePqr then 0x7e else 0x9f
      | .uhmul => 0x3e | .shmul => 0xbe | .sdiv => 0xde | .smod => 0xfe
    ({ opc, dst, src, off := 0, imm := 0 }, none)
  | .alu32Imm op dst imm =>
    let opc : UInt8 := match op with
      | .add => 0x04 | .sub => 0x14 | .or => 0x44 | .and => 0x54 | .lsh => 0x64 | .rsh => 0x74
      | .neg => 0x84 | .xor => 0xa4 | .mov => 0xb4 | .arsh => 0xc4
      | .mul => if ver.enablePqr then 0x86 else 0x24
      | .div => if ver.enablePqr then 0x46 else 0x34
      | .mod => if ver.enablePqr then 0x66 else 0x94
      | .sdiv => 0xc6 | .smod => 0xe6 | _ => 0x04
    ({ opc, dst, src := 0, off := 0, imm := imm.toUInt32 }, none)
  | .alu32Reg op dst src =>
    let opc : UInt8 := match op with
      | .add => 0x0c | .sub => 0x1c | .or => 0x4c | .and => 0x5c | .lsh => 0x6c | .rsh => 0x7c
      | .neg => 0x8c | .xor => 0xac | .mov => 0xbc | .arsh => 0xcc
      | .mul => if ver.enablePqr then 0x8e else 0x2c
      | .div => if ver.enablePqr then 0x4e else 0x3c
      | .mod => if ver.enablePqr then 0x6e else 0x9c
      | .sdiv => 0xce | .smod => 0xee | _ => 0x0c
    ({ opc, dst, src, off := 0, imm := 0 }, none)
  | .endian kind dst =>
    let (opc, imm) : UInt8 × UInt32 := match kind with
      | .le16 => (0xd4, 16) | .le32 => (0xd4, 32) | .le64 => (0xd4, 64)
      | .be16 => (0xdc, 16) | .be32 => (0xdc, 32) | .be64 => (0xdc, 64)
    ({ opc, dst, src := 0, off := 0, imm }, none)
  | .ja off => ({ opc := 0x05, dst := 0, src := 0, off, imm := 0 }, none)
  | .jcc64Imm c dst off imm =>
    let opc : UInt8 := match c with
      | .eq => 0x15 | .gt => 0x25 | .ge => 0x35 | .set => 0x45 | .ne => 0x55
      | .sgt => 0x65 | .sge => 0x75 | .lt => 0xa5 | .le => 0xb5 | .slt => 0xc5 | .sle => 0xd5
    ({ opc, dst, src := 0, off, imm := imm.toUInt32 }, none)
  | .jcc64Reg c dst src off =>
    let opc : UInt8 := match c with
      | .eq => 0x1d | .gt => 0x2d | .ge => 0x3d | .set => 0x4d | .ne => 0x5d
      | .sgt => 0x6d | .sge => 0x7d | .lt => 0xad | .le => 0xbd | .slt => 0xcd | .sle => 0xdd
    ({ opc, dst, src, off, imm := 0 }, none)
  | .jcc32Imm c dst off imm =>
    let opc : UInt8 := match c with
      | .eq => 0x16 | .gt => 0x26 | .ge => 0x36 | .set => 0x46 | .ne => 0x56
      | .sgt => 0x66 | .sge => 0x76 | .lt => 0xa6 | .le => 0xb6 | .slt => 0xc6 | .sle => 0xd6
    ({ opc, dst, src := 0, off, imm := imm.toUInt32 }, none)
  | .jcc32Reg c dst src off =>
    let opc : UInt8 := match c with
      | .eq => 0x1e | .gt => 0x2e | .ge => 0x3e | .set => 0x4e | .ne => 0x5e
      | .sgt => 0x6e | .sge => 0x7e | .lt => 0xae | .le => 0xbe | .slt => 0xce | .sle => 0xde
    ({ opc, dst, src, off, imm := 0 }, none)
  | .callImm tgt =>
    let rel : Int32 := Int32.ofInt ((tgt : Int) - (pc : Int) - 1)
    ({ opc := 0x85, dst := 0, src := 1, off := 0, imm := rel.toUInt32 }, none)
  | .callSyscall hash =>
    ({ opc := 0x85, dst := 0, src := 0, off := 0, imm := hash }, none)
  | .callReg r =>
    if ver.callxUsesDst then ({ opc := 0x8d, dst := r, src := 0, off := 0, imm := 0 }, none)
    else if ver.callxUsesSrc then ({ opc := 0x8d, dst := 0, src := r, off := 0, imm := 0 }, none)
    else ({ opc := 0x8d, dst := 0, src := 0, off := 0, imm := r.toUInt32 }, none)
  | .exit => ({ opc := 0x95, dst := 0, src := 0, off := 0, imm := 0 }, none)

def encodeRawTextLoop (prog : VerifiedProgram) : Nat → Nat → ByteArray → ByteArray
  | 0, _, buf => buf
  | rem + 1, i, buf =>
    let buf' := match prog.insns[i]! with
      | none => buf
      | some insn =>
        let (w0, w1?) := encodeInsnRaw prog.version i insn
        let b1 := writeRawWord buf i w0
        match w1? with
        | none    => b1
        | some w1 => writeRawWord b1 (i + 1) w1
    encodeRawTextLoop prog rem (i + 1) buf'

theorem encodeRawTextLoop_size (prog : VerifiedProgram) :
    ∀ rem i buf, (encodeRawTextLoop prog rem i buf).size = buf.size
  | 0, _, _ => rfl
  | rem + 1, i, buf => by
    unfold encodeRawTextLoop
    rw [encodeRawTextLoop_size]
    cases prog.insns[i]! with
    | none => rfl
    | some insn =>
      dsimp only
      cases (encodeInsnRaw prog.version i insn).2 <;> simp [writeRawWord, writeU64LE_size]

#trjitt_verify_axioms BitSet.test_set_self
#trjitt_verify_axioms BitSet.test_set_ne
#trjitt_verify_axioms IrOpView.decodeSlot_encodeSlot
#trjitt_verify_axioms readU64LE_writeU64LE_self
#trjitt_verify_axioms readU64LE_writeU64LE_disjoint
#trjitt_verify_axioms PackedIrProg.getSlot_setSlot_self
#trjitt_verify_axioms PackedIrProg.getSlot_setSlot_ne

end Trjitt.Ir
