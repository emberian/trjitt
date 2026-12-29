import Trjitt.Ir.QuickFrontModel

/-! # A table as cells of four bytes -/
namespace Trjitt.Ir.QuickFront
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

theorem u32_bits {a b : UInt32} (h : ∀ i, i < 32 → a.toBitVec.getLsbD i = b.toBitVec.getLsbD i) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq h)

theorem read32_congr {a b : ByteArray} {i : Nat} (hs : a.size = b.size) (h : ∀ k, i ≤ k → k < i + 4 → a.get! k = b.get! k) :
    baReadU32LE a i = baReadU32LE b i := by
  unfold baReadU32LE
  rw [hs, h i (by omega) (by omega), h (i + 1) (by omega) (by omega), h (i + 2) (by omega) (by omega), h (i + 3) (by omega) (by omega)]

theorem read64_congr {a b : ByteArray} {i : Nat} (hs : a.size = b.size) (h : ∀ k, i ≤ k → k < i + 8 → a.get! k = b.get! k) :
    baReadU64LE a i = baReadU64LE b i := by
  unfold baReadU64LE
  rw [hs, read32_congr hs fun k h1 h2 => h k h1 (by omega), read32_congr hs fun k h1 h2 => h k (by omega) (by omega)]

theorem pair_lo (a b : UInt32) : (pair a b).toUInt32 = a := IrOpView.word0_packHi a b
theorem pair_hi (a b : UInt32) : (pair a b ▷ 32).toUInt32 = b := IrOpView.word1_packHi a b
theorem pair_split (v : UInt64) : pair v.toUInt32 (v ▷ 32).toUInt32 = v := by
  apply UInt64.toNat_inj.mp
  have h1 : (v.toUInt32.toUInt64).toNat = v.toNat % 2 ^ 32 := by rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]
  have h3 : ((v ▷ 32).toUInt32).toNat = v.toNat / 2 ^ 32 := by
    have := v.toNat_lt
    show ((v >>> 32).toUInt32).toNat = _
    rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  have h2 : ((v ▷ 32).toUInt32.toUInt64 ◁ 32).toNat = v.toNat / 2 ^ 32 * 2 ^ 32 := by
    have := v.toNat_lt
    show ((v ▷ 32).toUInt32.toUInt64 <<< 32).toNat = _
    rw [UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, h3, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  unfold pair
  rw [UInt64.toNat_or, h1, h2, Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq]
  have := Nat.div_add_mod v.toNat (2 ^ 32)
  omega

/-- The cell `k` of `t`. -/
def cell (t : ByteArray) (k : Nat) : UInt32 := baReadU32LE t (4 * k)

theorem read64_cells (t : ByteArray) (k : Nat) (h : 4 * k + 8 ≤ t.size) : baReadU64LE t (4 * k) = pair (cell t k) (cell t (k + 1)) := by
  unfold baReadU64LE cell pair
  rw [ite_eq_left h]; rfl

theorem cell_w32 (t : ByteArray) (j k : Nat) (v : UInt32) (h : 4 * j + 4 ≤ t.size) : cell (baWriteU32LE t (4 * j) v) k = if k = j then v else cell t k := by
  unfold cell
  split
  · rename_i e; subst e; exact baReadU32LE_write_self _ _ _ h
  · exact baReadU32LE_write_disjoint _ _ _ _ (by omega)

theorem cell_w64 (t : ByteArray) (j k : Nat) (v : UInt64) (h : 4 * j + 8 ≤ t.size) :
    cell (baWriteU64LE t (4 * j) v) k = if k = j then v.toUInt32 else if k = j + 1 then (v ▷ 32).toUInt32 else cell t k := by
  have self := read64_cells (baWriteU64LE t (4 * j) v) j (by rw [baWriteU64LE_size]; exact h)
  rw [baReadU64LE_write_self _ _ _ h] at self
  split
  · rename_i e; subst e; have a := congrArg UInt64.toUInt32 self; rw [pair_lo] at a; exact a.symm
  · split
    · rename_i e; subst e; have a := congrArg (fun v : UInt64 => (v ▷ 32).toUInt32) self; rw [pair_hi] at a; exact a.symm
    · unfold cell
      exact read32_congr (baWriteU64LE_size _ _ _) fun i h1 h2 => baWriteU64LE_get!_out _ _ _ _ (by omega)

theorem cell_append_zero (t : ByteArray) (m k : Nat) (h : 4 * k + 4 ≤ t.size) : cell (t ++ zeroByteArray m) k = cell t k := by
  have g : ∀ i, i < t.size → (t ++ zeroByteArray m).get! i = t.get! i := by
    intro i hi
    show (t ++ zeroByteArray m).data[i]! = t.data[i]!
    have hi' : i < t.data.size := hi
    rw [ByteArray.data_append, getElem!_pos _ i (by rw [Array.size_append]; omega), getElem!_pos _ i hi', Array.getElem_append_left hi']
  unfold cell baReadU32LE
  rw [ite_eq_left h, ite_eq_left (by rw [ByteArray.size_append]; omega), g _ (by omega), g _ (by omega), g _ (by omega), g _ (by omega)]

/-! ## Words as numbers -/

theorem or_shl (a b k : Nat) (h : a < 2 ^ k) : a ||| b <<< k = a + b * 2 ^ k := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq, Nat.add_comm]

theorem read32_toNat (b : ByteArray) (i : Nat) (h : i + 4 ≤ b.size) :
    (baReadU32LE b i).toNat = (b.get! i).toNat + 2 ^ 8 * (b.get! (i + 1)).toNat + 2 ^ 16 * (b.get! (i + 2)).toNat + 2 ^ 24 * (b.get! (i + 3)).toNat := by
  unfold baReadU32LE
  rw [ite_eq_left h]
  have h0 := (b.get! i).toNat_lt
  have h1 := (b.get! (i + 1)).toNat_lt
  have h2 := (b.get! (i + 2)).toNat_lt
  have h3 := (b.get! (i + 3)).toNat_lt
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, show (8 : UInt32).toNat % 32 = 8 from rfl, show (16 : UInt32).toNat % 32 = 16 from rfl,
    show (24 : UInt32).toNat % 32 = 24 from rfl]
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    or_shl _ _ 8 (by omega), or_shl _ _ 16 (by omega), or_shl _ _ 24 (by omega)]
  omega

theorem read64_toNat (b : ByteArray) (i : Nat) (h : i + 8 ≤ b.size) :
    (baReadU64LE b i).toNat = (baReadU32LE b i).toNat + 2 ^ 32 * (baReadU32LE b (i + 4)).toNat := by
  unfold baReadU64LE
  rw [ite_eq_left h]
  have h0 := (baReadU32LE b i).toNat_lt
  have h1 := (baReadU32LE b (i + 4)).toNat_lt
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, show (32 : UInt64).toNat % 64 = 32 from rfl]
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), or_shl _ _ 32 (by omega)]
  omega

theorem shr_toNat (v k : UInt64) (h : k.toNat < 64) : (v ▷ k).toNat = v.toNat / 2 ^ k.toNat := by
  show (v >>> k).toNat = _
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow]

theorem b0_toNat (v : UInt64) : (IrOpView.byte0 v).toNat = v.toNat % 256 := UInt64.toNat_toUInt8 v
theorem b1_toNat (v : UInt64) : (IrOpView.byte1 v).toNat = v.toNat / 2 ^ 8 % 256 := by
  show ((v ▷ 8).toUInt8).toNat = _; rw [UInt64.toNat_toUInt8, shr_toNat v 8 (by decide)]; rfl
theorem b2_toNat (v : UInt64) : (IrOpView.byte2 v).toNat = v.toNat / 2 ^ 16 % 256 := by
  show ((v ▷ 16).toUInt8).toNat = _; rw [UInt64.toNat_toUInt8, shr_toNat v 16 (by decide)]; rfl
theorem b3_toNat (v : UInt64) : (IrOpView.byte3 v).toNat = v.toNat / 2 ^ 24 % 256 := by
  show ((v ▷ 24).toUInt8).toNat = _; rw [UInt64.toNat_toUInt8, shr_toNat v 24 (by decide)]; rfl
theorem b4_toNat (v : UInt64) : ((v ▷ 32).toUInt8).toNat = v.toNat / 2 ^ 32 % 256 := by
  rw [UInt64.toNat_toUInt8, shr_toNat v 32 (by decide)]; rfl
theorem h2_toNat (v : UInt64) : (IrOpView.half2 v).toNat = v.toNat / 2 ^ 32 % 65536 := by
  show ((v ▷ 32).toUInt16).toNat = _; rw [UInt64.toNat_toUInt16, shr_toNat v 32 (by decide)]; rfl
theorem h3_toNat (v : UInt64) : (IrOpView.half3 v).toNat = v.toNat / 2 ^ 48 % 65536 := by
  show ((v ▷ 48).toUInt16).toNat = _; rw [UInt64.toNat_toUInt16, shr_toNat v 48 (by decide)]; rfl

/-- The bytes of the first word of slot `q`. -/
theorem loW_bytes (s : ByteArray) (q : Nat) (h : 16 * q + 16 ≤ s.size) :
    s.get! (16 * q) = IrOpView.byte0 (loW s q) ∧ s.get! (16 * q + 1) = IrOpView.byte1 (loW s q) ∧ s.get! (16 * q + 2) = IrOpView.byte2 (loW s q) ∧
      s.get! (16 * q + 3) = IrOpView.byte3 (loW s q) ∧ s.get! (16 * q + 4) = (loW s q ▷ 32).toUInt8 ∧
      (s.get! (16 * q + 4)).toNat + 256 * (s.get! (16 * q + 5)).toNat = (IrOpView.half2 (loW s q)).toNat := by
  have e := read64_toNat s (16 * q) (by omega)
  rw [read32_toNat s (16 * q) (by omega), read32_toNat s (16 * q + 4) (by omega)] at e
  have := (s.get! (16 * q)).toNat_lt; have := (s.get! (16 * q + 1)).toNat_lt; have := (s.get! (16 * q + 2)).toNat_lt; have := (s.get! (16 * q + 3)).toNat_lt
  have := (s.get! (16 * q + 4)).toNat_lt; have := (s.get! (16 * q + 4 + 1)).toNat_lt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply UInt8.toNat_inj.mp; rw [b0_toNat]; unfold loW; omega
  · apply UInt8.toNat_inj.mp; rw [b1_toNat]; unfold loW; omega
  · apply UInt8.toNat_inj.mp; rw [b2_toNat]; unfold loW; omega
  · apply UInt8.toNat_inj.mp; rw [b3_toNat]; unfold loW; omega
  · apply UInt8.toNat_inj.mp; rw [b4_toNat]; unfold loW; omega
  · rw [h2_toNat, show 16 * q + 5 = 16 * q + 4 + 1 from rfl]; unfold loW; omega

/-- A write to the first word of slot `c`. -/
theorem loW_w64 (s : ByteArray) (c q : Nat) (v : UInt64) (h : 16 * c + 16 ≤ s.size) :
    loW (baWriteU64LE s (16 * c) v) q = (if q = c then v else loW s q) ∧ hiW (baWriteU64LE s (16 * c) v) q = hiW s q := by
  unfold loW hiW
  refine ⟨?_, baReadU64LE_write_disjoint _ _ _ _ (by omega)⟩
  split
  · rename_i e; subst e; exact baReadU64LE_write_self _ _ _ (by omega)
  · exact baReadU64LE_write_disjoint _ _ _ _ (by omega)

theorem toU32 {k : Nat} (h : k < 2 ^ 32) : k.toUInt32.toNat = k := Nat.mod_eq_of_lt h

theorem u32_of {a : UInt32} {k : Nat} (h : a.toNat = k) : a = k.toUInt32 := by rw [← h]; exact UInt32.ofNat_toNat.symm

end Trjitt.Ir.QuickFront
