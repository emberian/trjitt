import Trjitt.Decompile.SymExec

/-! Bit-level facts about little-endian reads, used by the symbolic memory. -/

namespace Trjitt.Decompile.Sym
set_option linter.unusedSimpArgs false
open Sbpf

theorem u8_bit (x : UInt8) (k : Nat) (h : 8 ≤ k) : x.toBitVec.getLsbD k = false :=
  BitVec.getLsbD_of_ge _ _ h

theorem u8_to64_bit (x : UInt8) (k : Nat) :
    x.toUInt64.toBitVec.getLsbD k = (decide (k < 8) && x.toBitVec.getLsbD k) := by
  rw [UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
  by_cases h : k < 8
  · simp [h, show k < 64 by omega]
  · simp [h, u8_bit x k (by omega)]

theorem u8_to16_bit (x : UInt8) (k : Nat) :
    x.toUInt16.toBitVec.getLsbD k = (decide (k < 8) && x.toBitVec.getLsbD k) := by
  rw [UInt8.toBitVec_toUInt16, BitVec.getLsbD_setWidth]
  by_cases h : k < 8
  · simp [h, show k < 16 by omega]
  · simp [h, u8_bit x k (by omega)]

theorem u8_to32_bit (x : UInt8) (k : Nat) :
    x.toUInt32.toBitVec.getLsbD k = (decide (k < 8) && x.toBitVec.getLsbD k) := by
  rw [UInt8.toBitVec_toUInt32, BitVec.getLsbD_setWidth]
  by_cases h : k < 8
  · simp [h, show k < 32 by omega]
  · simp [h, u8_bit x k (by omega)]

theorem u16_shl_bit (x : UInt16) (s : UInt16) (hs : s.toNat < 16) (k : Nat) :
    (x <<< s).toBitVec.getLsbD k =
      (decide (k < 16) && decide (s.toNat ≤ k) && x.toBitVec.getLsbD (k - s.toNat)) := by
  rw [UInt16.toBitVec_shiftLeft]
  change (x.toBitVec <<< (s.toBitVec % 16#16).toNat).getLsbD k = _
  rw [BitVec.getLsbD_shiftLeft]
  have : (s.toBitVec % 16#16).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; simp [Nat.mod_eq_of_lt hs]
  rw [this]
  by_cases h : k < 16 <;> by_cases h2 : k < s.toNat <;> simp [h, h2] <;> omega

theorem u32_shl_bit (x : UInt32) (s : UInt32) (hs : s.toNat < 32) (k : Nat) :
    (x <<< s).toBitVec.getLsbD k =
      (decide (k < 32) && decide (s.toNat ≤ k) && x.toBitVec.getLsbD (k - s.toNat)) := by
  rw [UInt32.toBitVec_shiftLeft]
  change (x.toBitVec <<< (s.toBitVec % 32#32).toNat).getLsbD k = _
  rw [BitVec.getLsbD_shiftLeft]
  have : (s.toBitVec % 32#32).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; simp [Nat.mod_eq_of_lt hs]
  rw [this]
  by_cases h : k < 32 <;> by_cases h2 : k < s.toNat <;> simp [h, h2] <;> omega

theorem u64_shl_bit (x : UInt64) (s : UInt64) (hs : s.toNat < 64) (k : Nat) :
    (x <<< s).toBitVec.getLsbD k =
      (decide (k < 64) && decide (s.toNat ≤ k) && x.toBitVec.getLsbD (k - s.toNat)) := by
  rw [UInt64.toBitVec_shiftLeft]
  change (x.toBitVec <<< (s.toBitVec % 64#64).toNat).getLsbD k = _
  rw [BitVec.getLsbD_shiftLeft]
  have : (s.toBitVec % 64#64).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; simp [Nat.mod_eq_of_lt hs]
  rw [this]
  by_cases h : k < 64 <;> by_cases h2 : k < s.toNat <;> simp [h, h2] <;> omega

theorem u64_shr_bit (x : UInt64) (s : UInt64) (hs : s.toNat < 64) (k : Nat) :
    (x >>> s).toBitVec.getLsbD k = x.toBitVec.getLsbD (s.toNat + k) := by
  rw [UInt64.toBitVec_shiftRight]
  change (x.toBitVec >>> (s.toBitVec % 64#64).toNat).getLsbD k = _
  rw [BitVec.getLsbD_ushiftRight]
  have : (s.toBitVec % 64#64).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; simp [Nat.mod_eq_of_lt hs]
  rw [this]

theorem u16_to64_bit (x : UInt16) (k : Nat) :
    x.toUInt64.toBitVec.getLsbD k = (decide (k < 16) && x.toBitVec.getLsbD k) := by
  rw [UInt16.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
  by_cases h : k < 16
  · simp [h, show k < 64 by omega]
  · simp [h, BitVec.getLsbD_of_ge x.toBitVec k (by omega)]

theorem u32_to64_bit (x : UInt32) (k : Nat) :
    x.toUInt64.toBitVec.getLsbD k = (decide (k < 32) && x.toBitVec.getLsbD k) := by
  rw [UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
  by_cases h : k < 32
  · simp [h, show k < 64 by omega]
  · simp [h, BitVec.getLsbD_of_ge x.toBitVec k (by omega)]

/-- Bit `k` of a little-endian read is bit `k % 8` of byte `k / 8`. -/
def byteBit (b : ByteArray) (o n k : Nat) : Bool :=
  decide (k < 8 * n) && (b.get! (o + k / 8)).toBitVec.getLsbD (k % 8)

theorem readU16_bit (b : ByteArray) (o k : Nat) :
    (readU16LE b o).toBitVec.getLsbD k = byteBit b o 2 k := by
  unfold readU16LE byteBit
  simp only [UInt16.toBitVec_or, BitVec.getLsbD_or, u16_shl_bit _ 8 (by decide), u8_to16_bit]
  have h8 : (8 : UInt16).toNat = 8 := rfl
  rw [h8]
  by_cases h1 : k < 8
  · simp [h1, show k < 16 by omega, show k / 8 = 0 by omega, show k % 8 = k by omega,
      show ¬ 8 ≤ k by omega]
  · by_cases h2 : k < 16
    · simp [h1, h2, show 8 ≤ k by omega, show k / 8 = 1 by omega, show k % 8 = k - 8 by omega,
        show k - 8 < 8 by omega, u8_bit _ k (by omega)]
    · simp [h1, h2, show ¬ k < 2 * 8 by omega]

theorem readU32_bit (b : ByteArray) (o k : Nat) :
    (readU32LE b o).toBitVec.getLsbD k = byteBit b o 4 k := by
  unfold readU32LE byteBit
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, u32_shl_bit _ 8 (by decide),
    u32_shl_bit _ 16 (by decide), u32_shl_bit _ 24 (by decide), u8_to32_bit]
  have h8 : (8 : UInt32).toNat = 8 := rfl
  have h16 : (16 : UInt32).toNat = 16 := rfl
  have h24 : (24 : UInt32).toNat = 24 := rfl
  rw [h8, h16, h24]
  by_cases h1 : k < 8
  · simp [h1, show k < 32 by omega, show k / 8 = 0 by omega, show k % 8 = k by omega,
      show ¬ 8 ≤ k by omega, show ¬ 16 ≤ k by omega, show ¬ 24 ≤ k by omega]
  by_cases h2 : k < 16
  · simp [h1, h2, show k < 32 by omega, show 8 ≤ k by omega, show k / 8 = 1 by omega,
      show k % 8 = k - 8 by omega, show k - 8 < 8 by omega, show ¬ 16 ≤ k by omega,
      show ¬ 24 ≤ k by omega, u8_bit _ k (by omega)]
  by_cases h3 : k < 24
  · simp [h1, h2, h3, show k < 32 by omega, show 8 ≤ k by omega, show 16 ≤ k by omega,
      show k / 8 = 2 by omega, show k % 8 = k - 16 by omega, show k - 16 < 8 by omega,
      show ¬ k - 8 < 8 by omega, show ¬ 24 ≤ k by omega, u8_bit _ k (by omega),
      u8_bit _ (k - 8) (by omega)]
  by_cases h4 : k < 32
  · simp [h1, h2, h3, h4, show 8 ≤ k by omega, show 16 ≤ k by omega, show 24 ≤ k by omega,
      show k / 8 = 3 by omega, show k % 8 = k - 24 by omega, show k - 24 < 8 by omega,
      show ¬ k - 8 < 8 by omega, show ¬ k - 16 < 8 by omega, u8_bit _ k (by omega),
      u8_bit _ (k - 8) (by omega), u8_bit _ (k - 16) (by omega)]
  · simp [h4, show ¬ k < 4 * 8 by omega]
    omega

theorem readU64_bit (b : ByteArray) (o k : Nat) :
    (readU64LE b o).toBitVec.getLsbD k = byteBit b o 8 k := by
  unfold readU64LE
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, u64_shl_bit _ 32 (by decide), u32_to64_bit,
    readU32_bit]
  have h32 : (32 : UInt64).toNat = 32 := rfl
  rw [h32]
  unfold byteBit
  by_cases h1 : k < 32
  · simp [h1, show k < 64 by omega, show ¬ 32 ≤ k by omega]
  by_cases h2 : k < 64
  · simp [h1, h2, show 32 ≤ k by omega, show k - 32 < 32 by omega,
      show (k - 32) / 8 = k / 8 - 4 by omega, show (k - 32) % 8 = k % 8 by omega,
      show o + 4 + (k / 8 - 4) = o + k / 8 by omega]
  · simp [h1, h2, show ¬ k < 8 * 8 by omega, show ¬ k - 32 < 32 by omega]

theorem readInput_bit (b : ByteArray) (w : MemWidth) (o k : Nat) :
    (readInput b w o).toBitVec.getLsbD k = byteBit b o w.bytes.toNat k := by
  cases w
  · simp only [readInput, u8_to64_bit, byteBit, show (MemWidth.b1.bytes).toNat = 1 from rfl]
    by_cases h : k < 8
    · simp [h, show k / 8 = 0 by omega, show k % 8 = k by omega]
    · simp [h]
  · simp only [readInput, u16_to64_bit, readU16_bit, show (MemWidth.b2.bytes).toNat = 2 from rfl]
    unfold byteBit
    by_cases h : k < 16 <;> simp [h] <;> omega
  · simp only [readInput, u32_to64_bit, readU32_bit, show (MemWidth.b4.bytes).toNat = 4 from rfl]
    unfold byteBit
    by_cases h : k < 32 <;> simp [h] <;> omega
  · simp only [readInput, readU64_bit, show (MemWidth.b8.bytes).toNat = 8 from rfl]

end Trjitt.Decompile.Sym
