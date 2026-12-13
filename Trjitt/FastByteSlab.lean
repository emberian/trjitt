import Trjitt.AxiomGate

/-!
# 1-Instruction C `@[extern]` Little-Endian `ByteArray` Slab Primitives (`Trjitt.FastByteSlab`)

Replaces 2–16 separate refcount/bounds-checked `ByteArray.get!` / `ByteArray.set!` calls per
unboxed slab access (`PackedIrProg` 16-byte slots, `CfgSummary` `UInt16`/`UInt32` tables,
`LegacyRegistry` flat `UInt32` lookup tables, and `SbpfSem.writeBytesLE`) with single-instruction
little-endian C primitives backed by `ffi/trjitt_ffi.c`:

- `baReadU16LE`  (`@[extern "trjitt_ba_read_u16_le"]`)  — 1 `MOVZX`/`LDRH` (`0` if OOB)
- `baReadU32LE`  (`@[extern "trjitt_ba_read_u32_le"]`)  — 1 `MOV`/`LDR` (`0` if OOB)
- `baReadU64LE`  (`@[extern "trjitt_ba_read_u64_le"]`)  — 1 `MOV`/`LDR` (`0` if OOB)
- `baWriteU16LE` (`@[extern "trjitt_ba_write_u16_le"]`) — 1 `lean_sarray_ensure_exclusive` + 1 store
- `baWriteU32LE` (`@[extern "trjitt_ba_write_u32_le"]`) — 1 `lean_sarray_ensure_exclusive` + 1 store
- `baWriteU64LE` (`@[extern "trjitt_ba_write_u64_le"]`) — 1 `lean_sarray_ensure_exclusive` + 1 store

Every primitive carries an exact pure-kernel Lean specification matching its C implementation on
all inputs (including out-of-bounds and partial-OOB offsets), with full pure-kernel roundtrip,
size-preservation, disjointness, and width-projection theorems (`#trjitt_verify_axioms`-gated).

Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO `bv_decide`,
ZERO `native_decide`.
-/

namespace Trjitt.FastByteSlab

/-! ## 1. C-Backed `@[extern]` Little-Endian Slab Readers & Writers -/

/-- Read a 16-bit little-endian integer at byte offset `off` (`0` if `off + 2 > b.size`). -/
@[extern "trjitt_ba_read_u16_le"]
def baReadU16LE (b : @& ByteArray) (off : @& Nat) : UInt16 :=
  if off + 2 ≤ b.size then
    (b.get! off).toUInt16 ||| ((b.get! (off + 1)).toUInt16 <<< 8)
  else
    0

/-- Read a 32-bit little-endian integer at byte offset `off` (`0` if `off + 4 > b.size`). -/
@[extern "trjitt_ba_read_u32_le"]
def baReadU32LE (b : @& ByteArray) (off : @& Nat) : UInt32 :=
  if off + 4 ≤ b.size then
    (b.get! off).toUInt32 |||
    ((b.get! (off + 1)).toUInt32 <<< 8) |||
    ((b.get! (off + 2)).toUInt32 <<< 16) |||
    ((b.get! (off + 3)).toUInt32 <<< 24)
  else
    0

/-- Read a 64-bit little-endian integer at byte offset `off` (`0` if `off + 8 > b.size`). -/
@[extern "trjitt_ba_read_u64_le"]
def baReadU64LE (b : @& ByteArray) (off : @& Nat) : UInt64 :=
  if off + 8 ≤ b.size then
    (baReadU32LE b off).toUInt64 ||| ((baReadU32LE b (off + 4)).toUInt64 <<< 32)
  else
    0

/-- Write a 16-bit little-endian integer in place at byte offset `off` (unchanged if `off + 2 > b.size`). -/
@[extern "trjitt_ba_write_u16_le"]
def baWriteU16LE (b : ByteArray) (off : @& Nat) (v : UInt16) : ByteArray :=
  if off + 2 ≤ b.size then
    let b := b.set! off (v &&& 0xFF).toUInt8
    b.set! (off + 1) ((v >>> 8) &&& 0xFF).toUInt8
  else
    b

/-- Write a 32-bit little-endian integer in place at byte offset `off` (unchanged if `off + 4 > b.size`). -/
@[extern "trjitt_ba_write_u32_le"]
def baWriteU32LE (b : ByteArray) (off : @& Nat) (v : UInt32) : ByteArray :=
  if off + 4 ≤ b.size then
    let b := b.set! off (v &&& 0xFF).toUInt8
    let b := b.set! (off + 1) ((v >>> 8) &&& 0xFF).toUInt8
    let b := b.set! (off + 2) ((v >>> 16) &&& 0xFF).toUInt8
    b.set! (off + 3) ((v >>> 24) &&& 0xFF).toUInt8
  else
    b

/-- Write a 64-bit little-endian integer in place at byte offset `off` (unchanged if `off + 8 > b.size`). -/
@[extern "trjitt_ba_write_u64_le"]
def baWriteU64LE (b : ByteArray) (off : @& Nat) (v : UInt64) : ByteArray :=
  if off + 8 ≤ b.size then
    let b := b.set! off (v &&& 0xFF).toUInt8
    let b := b.set! (off + 1) ((v >>> 8) &&& 0xFF).toUInt8
    let b := b.set! (off + 2) ((v >>> 16) &&& 0xFF).toUInt8
    let b := b.set! (off + 3) ((v >>> 24) &&& 0xFF).toUInt8
    let b := b.set! (off + 4) ((v >>> 32) &&& 0xFF).toUInt8
    let b := b.set! (off + 5) ((v >>> 40) &&& 0xFF).toUInt8
    let b := b.set! (off + 6) ((v >>> 48) &&& 0xFF).toUInt8
    b.set! (off + 7) ((v >>> 56) &&& 0xFF).toUInt8
  else
    b

/-! ## 2. Pure-Kernel Size Preservation, Disjointness, & Roundtrip Theorems -/

@[simp] theorem baWriteU16LE_size (b : ByteArray) (off : Nat) (v : UInt16) :
    (baWriteU16LE b off v).size = b.size := by
  unfold baWriteU16LE
  split <;> simp [ByteArray.size_set!]

@[simp] theorem baWriteU32LE_size (b : ByteArray) (off : Nat) (v : UInt32) :
    (baWriteU32LE b off v).size = b.size := by
  unfold baWriteU32LE
  split <;> simp [ByteArray.size_set!]

@[simp] theorem baWriteU64LE_size (b : ByteArray) (off : Nat) (v : UInt64) :
    (baWriteU64LE b off v).size = b.size := by
  unfold baWriteU64LE
  split <;> simp [ByteArray.size_set!]

private theorem ba_get!_set!_self (b : ByteArray) (i : Nat) (v : UInt8) (hi : i < b.size) :
    (b.set! i v).get! i = v := by
  change (b.data.setIfInBounds i v)[i]! = v
  simp [Array.setIfInBounds, hi]

private theorem ba_get!_set!_ne (b : ByteArray) (i j : Nat) (v : UInt8) (hne : i ≠ j) :
    (b.set! i v).get! j = b.get! j := by
  change (b.data.setIfInBounds i v)[j]! = b.data[j]!
  by_cases hi : i < b.size
  · by_cases hj : j < b.size
    · simp [Array.setIfInBounds, hi, hj, hne]
    · have hsz : (b.data.setIfInBounds i v).size = b.data.size := Array.size_setIfInBounds
      have hj' : ¬ j < (b.data.setIfInBounds i v).size := by rw [hsz]; exact hj
      rw [getElem!_neg _ j hj', getElem!_neg _ j hj]
  · simp [Array.setIfInBounds, hi]

theorem baWriteU16LE_get!_out (b : ByteArray) (off j : Nat) (v : UInt16)
    (hout : j < off ∨ off + 2 ≤ j) :
    (baWriteU16LE b off v).get! j = b.get! j := by
  unfold baWriteU16LE
  split
  · dsimp only
    rw [ba_get!_set!_ne _ _ _ _ (by omega), ba_get!_set!_ne _ _ _ _ (by omega)]
  · rfl

theorem baWriteU32LE_get!_out (b : ByteArray) (off j : Nat) (v : UInt32)
    (hout : j < off ∨ off + 4 ≤ j) :
    (baWriteU32LE b off v).get! j = b.get! j := by
  unfold baWriteU32LE
  split
  · dsimp only
    repeat rw [ba_get!_set!_ne _ _ _ _ (by omega)]
  · rfl

theorem baWriteU64LE_get!_out (b : ByteArray) (off j : Nat) (v : UInt64)
    (hout : j < off ∨ off + 8 ≤ j) :
    (baWriteU64LE b off v).get! j = b.get! j := by
  unfold baWriteU64LE
  split
  · dsimp only
    repeat rw [ba_get!_set!_ne _ _ _ _ (by omega)]
  · rfl

theorem baReadU16LE_write_disjoint (b : ByteArray) (off1 off2 : Nat) (v : UInt16)
    (hdisj : off1 + 2 ≤ off2 ∨ off2 + 2 ≤ off1) :
    baReadU16LE (baWriteU16LE b off1 v) off2 = baReadU16LE b off2 := by
  unfold baReadU16LE
  rw [baWriteU16LE_size]
  split
  · rw [baWriteU16LE_get!_out b off1 off2 v (by omega),
        baWriteU16LE_get!_out b off1 (off2 + 1) v (by omega)]
  · rfl

theorem baReadU32LE_write_disjoint (b : ByteArray) (off1 off2 : Nat) (v : UInt32)
    (hdisj : off1 + 4 ≤ off2 ∨ off2 + 4 ≤ off1) :
    baReadU32LE (baWriteU32LE b off1 v) off2 = baReadU32LE b off2 := by
  unfold baReadU32LE
  rw [baWriteU32LE_size]
  split
  · repeat rw [baWriteU32LE_get!_out b off1 _ v (by omega)]
  · rfl

theorem baReadU64LE_write_disjoint (b : ByteArray) (off1 off2 : Nat) (v : UInt64)
    (hdisj : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) :
    baReadU64LE (baWriteU64LE b off1 v) off2 = baReadU64LE b off2 := by
  unfold baReadU64LE baReadU32LE
  rw [baWriteU64LE_size]
  split
  · have h1 : off2 + 4 ≤ b.size := by omega
    simp only [h1, ↓reduceIte]
    repeat rw [baWriteU64LE_get!_out b off1 _ v (by omega)]
  · rfl

/-! ### Bit-Exact Little-Endian Byte Packing Lemmas -/

private theorem u16_shl_getLsbD (x s : UInt16) (hs : s.toNat < 16) (i : Nat) (hi : i < 16) :
    (x <<< s).toBitVec.getLsbD i = (decide (s.toNat ≤ i) && x.toBitVec.getLsbD (i - s.toNat)) := by
  have hm : (s.toBitVec % 16#16).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 16 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt16.toBitVec_shiftLeft]
  change (x.toBitVec <<< (s.toBitVec % 16#16).toNat).getLsbD i = _
  rw [hm, BitVec.getLsbD_shiftLeft]
  by_cases hlt : i < s.toNat
  · simp [hi, hlt, show ¬ (s.toNat ≤ i) by omega]
  · simp [hi, hlt, show s.toNat ≤ i by omega]

private theorem u16_shr_getLsbD (x s : UInt16) (hs : s.toNat < 16) (i : Nat) :
    (x >>> s).toBitVec.getLsbD i = x.toBitVec.getLsbD (s.toNat + i) := by
  have hm : (s.toBitVec % 16#16).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 16 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt16.toBitVec_shiftRight]
  change (x.toBitVec >>> (s.toBitVec % 16#16).toNat).getLsbD i = _
  rw [hm, BitVec.getLsbD_ushiftRight]

private theorem u32_shl_getLsbD (x s : UInt32) (hs : s.toNat < 32) (i : Nat) (hi : i < 32) :
    (x <<< s).toBitVec.getLsbD i = (decide (s.toNat ≤ i) && x.toBitVec.getLsbD (i - s.toNat)) := by
  have hm : (s.toBitVec % 32#32).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 32 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt32.toBitVec_shiftLeft]
  change (x.toBitVec <<< (s.toBitVec % 32#32).toNat).getLsbD i = _
  rw [hm, BitVec.getLsbD_shiftLeft]
  by_cases hlt : i < s.toNat
  · simp [hi, hlt, show ¬ (s.toNat ≤ i) by omega]
  · simp [hi, hlt, show s.toNat ≤ i by omega]

private theorem u32_shr_getLsbD (x s : UInt32) (hs : s.toNat < 32) (i : Nat) :
    (x >>> s).toBitVec.getLsbD i = x.toBitVec.getLsbD (s.toNat + i) := by
  have hm : (s.toBitVec % 32#32).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 32 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt32.toBitVec_shiftRight]
  change (x.toBitVec >>> (s.toBitVec % 32#32).toNat).getLsbD i = _
  rw [hm, BitVec.getLsbD_ushiftRight]

private theorem u64_shl_getLsbD (x s : UInt64) (hs : s.toNat < 64) (i : Nat) (hi : i < 64) :
    (x <<< s).toBitVec.getLsbD i = (decide (s.toNat ≤ i) && x.toBitVec.getLsbD (i - s.toNat)) := by
  have hm : (s.toBitVec % 64#64).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 64 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt64.toBitVec_shiftLeft]
  change (x.toBitVec <<< (s.toBitVec % 64#64).toNat).getLsbD i = _
  rw [hm, BitVec.getLsbD_shiftLeft]
  by_cases hlt : i < s.toNat
  · simp [hi, hlt, show ¬ (s.toNat ≤ i) by omega]
  · simp [hi, hlt, show s.toNat ≤ i by omega]

private theorem u64_shr_getLsbD (x s : UInt64) (hs : s.toNat < 64) (i : Nat) :
    (x >>> s).toBitVec.getLsbD i = x.toBitVec.getLsbD (s.toNat + i) := by
  have hm : (s.toBitVec % 64#64).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 64 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt64.toBitVec_shiftRight]
  change (x.toBitVec >>> (s.toBitVec % 64#64).toNat).getLsbD i = _
  rw [hm, BitVec.getLsbD_ushiftRight]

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
  · simp [hi, BitVec.getLsbD_of_ge x.toBitVec i (by omega)]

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
  · simp [hi, BitVec.getLsbD_of_ge x.toBitVec i (by omega)]

private theorem u32_toUInt64_getLsbD (x : UInt32) (i : Nat) :
    x.toUInt64.toBitVec.getLsbD i = (decide (i < 32) && x.toBitVec.getLsbD i) := by
  have h : x.toUInt64.toBitVec = x.toBitVec.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
    have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
    change x.toUInt64.toNat = x.toNat % 2 ^ 64
    rw [UInt32.toNat_toUInt64]; exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [h, BitVec.getLsbD_setWidth]
  by_cases hi : i < 32
  · simp [hi, show i < 64 by omega]
  · simp [hi, BitVec.getLsbD_of_ge x.toBitVec i (by omega)]

private theorem u16_toUInt8_getLsbD (x : UInt16) (i : Nat) (hi : i < 8) :
    x.toUInt8.toBitVec.getLsbD i = x.toBitVec.getLsbD i := by
  have h : x.toUInt8.toBitVec = x.toBitVec.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt16.toNat_toUInt8 _
  rw [h, BitVec.getLsbD_setWidth]; simp [hi]

private theorem u32_toUInt8_getLsbD (x : UInt32) (i : Nat) (hi : i < 8) :
    x.toUInt8.toBitVec.getLsbD i = x.toBitVec.getLsbD i := by
  have h : x.toUInt8.toBitVec = x.toBitVec.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt32.toNat_toUInt8 _
  rw [h, BitVec.getLsbD_setWidth]; simp [hi]

private theorem u64_toUInt8_getLsbD (x : UInt64) (i : Nat) (hi : i < 8) :
    x.toUInt8.toBitVec.getLsbD i = x.toBitVec.getLsbD i := by
  have h : x.toUInt8.toBitVec = x.toBitVec.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt64.toNat_toUInt8 _
  rw [h, BitVec.getLsbD_setWidth]; simp [hi]

private theorem u64_toUInt16_getLsbD (x : UInt64) (i : Nat) (hi : i < 16) :
    x.toUInt16.toBitVec.getLsbD i = x.toBitVec.getLsbD i := by
  have h : x.toUInt16.toBitVec = x.toBitVec.setWidth 16 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt64.toNat_toUInt16 _
  rw [h, BitVec.getLsbD_setWidth]; simp [hi]

private theorem u64_toUInt32_getLsbD (x : UInt64) (i : Nat) (hi : i < 32) :
    x.toUInt32.toBitVec.getLsbD i = x.toBitVec.getLsbD i := by
  have h : x.toUInt32.toBitVec = x.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt64.toNat_toUInt32 _
  rw [h, BitVec.getLsbD_setWidth]; simp [hi]

theorem baReadU16LE_write_self (b : ByteArray) (off : Nat) (v : UInt16)
    (h : off + 2 ≤ b.size) :
    baReadU16LE (baWriteU16LE b off v) off = v := by
  unfold baReadU16LE baWriteU16LE
  simp only [h, ↓reduceIte, ByteArray.size_set!]
  rw [ba_get!_set!_ne _ (off + 1) off _ (by omega),
      ba_get!_set!_self _ off _ (by omega),
      ba_get!_set!_self _ (off + 1) _ (by simp [ByteArray.size_set!]; omega)]
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hff : ∀ m : Fin 8, (0xFF : UInt16).toBitVec.getLsbD m.val = true := by decide
  have h8n : (8 : UInt16).toNat = 8 := rfl
  simp only [UInt16.toBitVec_or, BitVec.getLsbD_or]
  rw [u16_shl_getLsbD _ 8 (by decide) i hi, u8_toUInt16_getLsbD, u8_toUInt16_getLsbD, h8n]
  by_cases h8 : i < 8
  · rw [u16_toUInt8_getLsbD _ i h8, UInt16.toBitVec_and, BitVec.getLsbD_and, hff ⟨i, h8⟩]
    simp [h8, show ¬ (8 ≤ i) by omega]
  · have hsub : i - 8 < 8 := by omega
    rw [u16_toUInt8_getLsbD _ (i - 8) hsub, UInt16.toBitVec_and, BitVec.getLsbD_and,
        u16_shr_getLsbD _ 8 (by decide), h8n, hff ⟨i - 8, hsub⟩]
    simp [h8, hsub, show 8 ≤ i by omega, show 8 + (i - 8) = i by omega]

theorem baReadU32LE_write_self (b : ByteArray) (off : Nat) (v : UInt32)
    (h : off + 4 ≤ b.size) :
    baReadU32LE (baWriteU32LE b off v) off = v := by
  unfold baReadU32LE baWriteU32LE
  simp only [h, ↓reduceIte, ByteArray.size_set!]
  rw [ba_get!_set!_ne _ (off + 3) off _ (by omega),
      ba_get!_set!_ne _ (off + 2) off _ (by omega),
      ba_get!_set!_ne _ (off + 1) off _ (by omega),
      ba_get!_set!_self _ off _ (by omega),
      ba_get!_set!_ne _ (off + 3) (off + 1) _ (by omega),
      ba_get!_set!_ne _ (off + 2) (off + 1) _ (by omega),
      ba_get!_set!_self _ (off + 1) _ (by simp [ByteArray.size_set!]; omega),
      ba_get!_set!_ne _ (off + 3) (off + 2) _ (by omega),
      ba_get!_set!_self _ (off + 2) _ (by simp [ByteArray.size_set!]; omega),
      ba_get!_set!_self _ (off + 3) _ (by simp [ByteArray.size_set!]; omega)]
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hff : ∀ m : Fin 8, (0xFF : UInt32).toBitVec.getLsbD m.val = true := by decide
  have hbyte : ∀ (s : UInt32), s.toNat < 32 → ∀ k,
      (((v >>> s) &&& 0xFF).toUInt8).toUInt32.toBitVec.getLsbD k =
        (decide (k < 8) && v.toBitVec.getLsbD (s.toNat + k)) := by
    intro s hs k
    rw [u8_toUInt32_getLsbD]
    by_cases hk : k < 8
    · rw [u32_toUInt8_getLsbD _ k hk, UInt32.toBitVec_and, BitVec.getLsbD_and,
          u32_shr_getLsbD _ s hs k, hff ⟨k, hk⟩]
      simp [hk]
    · simp [hk]
  have h0 : ((v &&& 0xFF).toUInt8).toUInt32.toBitVec.getLsbD i =
      (decide (i < 8) && v.toBitVec.getLsbD i) := by
    have hsh : v = v >>> (0 : UInt32) := by apply UInt32.eq_of_toBitVec_eq; simp
    rw [hsh]
    have := hbyte 0 (by decide) i
    simpa using this
  have h8n : (8 : UInt32).toNat = 8 := rfl
  have h16n : (16 : UInt32).toNat = 16 := rfl
  have h24n : (24 : UInt32).toNat = 24 := rfl
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or]
  rw [u32_shl_getLsbD _ 8 (by decide) i hi,
      u32_shl_getLsbD _ 16 (by decide) i hi,
      u32_shl_getLsbD _ 24 (by decide) i hi,
      h0, hbyte 8 (by decide), hbyte 16 (by decide), hbyte 24 (by decide),
      h8n, h16n, h24n]
  by_cases c1 : i < 8
  · simp [c1, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega]
  · by_cases c2 : i < 16
    · simp [c1, show 8 ≤ i by omega, show i - 8 < 8 by omega,
            show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega, show 8 + (i - 8) = i by omega]
    · by_cases c3 : i < 24
      · simp [c1, show ¬ (i - 8 < 8) by omega, show 16 ≤ i by omega, show i - 16 < 8 by omega,
              show ¬ (24 ≤ i) by omega, show 16 + (i - 16) = i by omega]
      · simp [c1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
              show 24 ≤ i by omega, show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]

theorem baReadU64LE_write_self (b : ByteArray) (off : Nat) (v : UInt64)
    (h : off + 8 ≤ b.size) :
    baReadU64LE (baWriteU64LE b off v) off = v := by
  have h4a : off + 4 ≤ b.size := by omega
  have h4b : off + 4 + 4 ≤ b.size := by omega
  have hget : ∀ k, k < 8 →
      (baWriteU64LE b off v).get! (off + k) = ((v >>> (8 * k).toUInt64) &&& 0xFF).toUInt8 := by
    intro k hk
    unfold baWriteU64LE
    simp only [h, ↓reduceIte]
    have hkcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hkcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Nat.add_zero]
      rw [ba_get!_set!_ne _ (off + 7) off _ (by omega), ba_get!_set!_ne _ (off + 6) off _ (by omega),
          ba_get!_set!_ne _ (off + 5) off _ (by omega), ba_get!_set!_ne _ (off + 4) off _ (by omega),
          ba_get!_set!_ne _ (off + 3) off _ (by omega), ba_get!_set!_ne _ (off + 2) off _ (by omega),
          ba_get!_set!_ne _ (off + 1) off _ (by omega), ba_get!_set!_self _ off _ (by omega)]
      apply congrArg UInt64.toUInt8
      apply UInt64.eq_of_toBitVec_eq
      simp [UInt64.toBitVec_and]
    · rw [ba_get!_set!_ne _ (off + 7) (off + 1) _ (by omega), ba_get!_set!_ne _ (off + 6) (off + 1) _ (by omega),
          ba_get!_set!_ne _ (off + 5) (off + 1) _ (by omega), ba_get!_set!_ne _ (off + 4) (off + 1) _ (by omega),
          ba_get!_set!_ne _ (off + 3) (off + 1) _ (by omega), ba_get!_set!_ne _ (off + 2) (off + 1) _ (by omega),
          ba_get!_set!_self _ (off + 1) _ (by simp [ByteArray.size_set!]; omega)]; rfl
    · rw [ba_get!_set!_ne _ (off + 7) (off + 2) _ (by omega), ba_get!_set!_ne _ (off + 6) (off + 2) _ (by omega),
          ba_get!_set!_ne _ (off + 5) (off + 2) _ (by omega), ba_get!_set!_ne _ (off + 4) (off + 2) _ (by omega),
          ba_get!_set!_ne _ (off + 3) (off + 2) _ (by omega),
          ba_get!_set!_self _ (off + 2) _ (by simp [ByteArray.size_set!]; omega)]; rfl
    · rw [ba_get!_set!_ne _ (off + 7) (off + 3) _ (by omega), ba_get!_set!_ne _ (off + 6) (off + 3) _ (by omega),
          ba_get!_set!_ne _ (off + 5) (off + 3) _ (by omega), ba_get!_set!_ne _ (off + 4) (off + 3) _ (by omega),
          ba_get!_set!_self _ (off + 3) _ (by simp [ByteArray.size_set!]; omega)]; rfl
    · rw [ba_get!_set!_ne _ (off + 7) (off + 4) _ (by omega), ba_get!_set!_ne _ (off + 6) (off + 4) _ (by omega),
          ba_get!_set!_ne _ (off + 5) (off + 4) _ (by omega),
          ba_get!_set!_self _ (off + 4) _ (by simp [ByteArray.size_set!]; omega)]; rfl
    · rw [ba_get!_set!_ne _ (off + 7) (off + 5) _ (by omega), ba_get!_set!_ne _ (off + 6) (off + 5) _ (by omega),
          ba_get!_set!_self _ (off + 5) _ (by simp [ByteArray.size_set!]; omega)]; rfl
    · rw [ba_get!_set!_ne _ (off + 7) (off + 6) _ (by omega),
          ba_get!_set!_self _ (off + 6) _ (by simp [ByteArray.size_set!]; omega)]; rfl
    · rw [ba_get!_set!_self _ (off + 7) _ (by simp [ByteArray.size_set!]; omega)]; rfl
  have hbyte : ∀ (s : UInt64), s.toNat < 64 → ∀ k,
      (((v >>> s) &&& 0xFF).toUInt8).toUInt32.toBitVec.getLsbD k =
        (decide (k < 8) && v.toBitVec.getLsbD (s.toNat + k)) := by
    intro s hs k
    rw [u8_toUInt32_getLsbD]
    by_cases hk : k < 8
    · have hff : ∀ m : Fin 8, (0xFF : UInt64).toBitVec.getLsbD m.val = true := by decide
      rw [u64_toUInt8_getLsbD _ k hk, UInt64.toBitVec_and, BitVec.getLsbD_and,
          u64_shr_getLsbD _ s hs k, hff ⟨k, hk⟩]
      simp [hk]
    · simp [hk]
  unfold baReadU64LE baReadU32LE
  rw [baWriteU64LE_size]
  simp only [h, h4a, ↓reduceIte]
  have g0 := hget 0 (by omega); simp only [Nat.add_zero] at g0
  have g1 := hget 1 (by omega)
  have g2 := hget 2 (by omega)
  have g3 := hget 3 (by omega)
  have g4 := hget 4 (by omega)
  have g5 := hget 5 (by omega)
  have g6 := hget 6 (by omega)
  have g7 := hget 7 (by omega)
  rw [show off + 4 + 1 = off + 5 by omega,
      show off + 4 + 2 = off + 6 by omega,
      show off + 4 + 3 = off + 7 by omega,
      g0, g1, g2, g3, g4, g5, g6, g7]
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or]
  rw [u64_shl_getLsbD _ 32 (by decide) i hi, u32_toUInt64_getLsbD, u32_toUInt64_getLsbD]
  have h32n : (32 : UInt64).toNat = 32 := rfl
  rw [h32n]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.true_and, show ¬ (32 ≤ i) by omega, decide_false, Bool.false_and, Bool.or_false]
    simp only [UInt32.toBitVec_or, BitVec.getLsbD_or]
    rw [u32_shl_getLsbD _ 8 (by decide) i h32,
        u32_shl_getLsbD _ 16 (by decide) i h32,
        u32_shl_getLsbD _ 24 (by decide) i h32]
    have n0 : ((8 * 0 : Nat).toUInt64).toNat = 0 := rfl
    have n8 : ((8 * 1 : Nat).toUInt64).toNat = 8 := rfl
    have n16 : ((8 * 2 : Nat).toUInt64).toNat = 16 := rfl
    have n24 : ((8 * 3 : Nat).toUInt64).toNat = 24 := rfl
    rw [hbyte (8 * 0 : Nat).toUInt64 (by decide), hbyte (8 * 1 : Nat).toUInt64 (by decide),
        hbyte (8 * 2 : Nat).toUInt64 (by decide), hbyte (8 * 3 : Nat).toUInt64 (by decide)]
    have s8 : (8 : UInt32).toNat = 8 := rfl
    have s16 : (16 : UInt32).toNat = 16 := rfl
    have s24 : (24 : UInt32).toNat = 24 := rfl
    simp only [n0, n8, n16, n24, s8, s16, s24, Nat.zero_add]
    by_cases c1 : i < 8
    · simp [c1, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega]
    · by_cases c2 : i < 16
      · simp [c1, show 8 ≤ i by omega, show i - 8 < 8 by omega,
              show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega, show 8 + (i - 8) = i by omega]
      · by_cases c3 : i < 24
        · simp [c1, show ¬ (i - 8 < 8) by omega, show 16 ≤ i by omega, show i - 16 < 8 by omega,
                show ¬ (24 ≤ i) by omega, show 16 + (i - 16) = i by omega]
        · simp [c1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
                show 24 ≤ i by omega, show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]
  · have hsub : i - 32 < 32 := by omega
    simp only [h32, decide_false, Bool.false_and, Bool.false_or, show 32 ≤ i by omega, decide_true, Bool.true_and, hsub]
    simp only [UInt32.toBitVec_or, BitVec.getLsbD_or]
    rw [u32_shl_getLsbD _ 8 (by decide) (i - 32) hsub,
        u32_shl_getLsbD _ 16 (by decide) (i - 32) hsub,
        u32_shl_getLsbD _ 24 (by decide) (i - 32) hsub]
    have n32 : ((8 * 4 : Nat).toUInt64).toNat = 32 := rfl
    have n40 : ((8 * 5 : Nat).toUInt64).toNat = 40 := rfl
    have n48 : ((8 * 6 : Nat).toUInt64).toNat = 48 := rfl
    have n56 : ((8 * 7 : Nat).toUInt64).toNat = 56 := rfl
    rw [hbyte (8 * 4 : Nat).toUInt64 (by decide), hbyte (8 * 5 : Nat).toUInt64 (by decide),
        hbyte (8 * 6 : Nat).toUInt64 (by decide), hbyte (8 * 7 : Nat).toUInt64 (by decide)]
    have s8 : (8 : UInt32).toNat = 8 := rfl
    have s16 : (16 : UInt32).toNat = 16 := rfl
    have s24 : (24 : UInt32).toNat = 24 := rfl
    simp only [n32, n40, n48, n56, s8, s16, s24]
    by_cases c1 : i - 32 < 8
    · simp [c1, show ¬ (8 ≤ i - 32) by omega, show ¬ (16 ≤ i - 32) by omega,
            show ¬ (24 ≤ i - 32) by omega, show 32 + (i - 32) = i by omega]
    · by_cases c2 : i - 32 < 16
      · simp [c1, show 8 ≤ i - 32 by omega, show i - 32 - 8 < 8 by omega,
              show ¬ (16 ≤ i - 32) by omega, show ¬ (24 ≤ i - 32) by omega,
              show 40 + (i - 32 - 8) = i by omega]
      · by_cases c3 : i - 32 < 24
        · simp [c1, show ¬ (i - 32 - 8 < 8) by omega, show 16 ≤ i - 32 by omega,
                show i - 32 - 16 < 8 by omega, show ¬ (24 ≤ i - 32) by omega,
                show 48 + (i - 32 - 16) = i by omega]
        · simp [c1, show ¬ (i - 32 - 8 < 8) by omega, show ¬ (i - 32 - 16 < 8) by omega,
                show 24 ≤ i - 32 by omega, show i - 32 - 24 < 8 by omega,
                show 56 + (i - 32 - 24) = i by omega]

/-! ### Width-Projection Lemmas for Zero-Drift `@[csimp]` Bridges -/

theorem u64_toUInt16_byte0 (v : UInt64) :
    (v.toUInt16 &&& 0xFF).toUInt8 = (v &&& 0xFF).toUInt8 := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h16 : ∀ m : Fin 8, (0xFF : UInt16).toBitVec.getLsbD m.val = true := by decide
  have h64 : ∀ m : Fin 8, (0xFF : UInt64).toBitVec.getLsbD m.val = true := by decide
  rw [u16_toUInt8_getLsbD _ i hi, u64_toUInt8_getLsbD _ i hi,
      UInt16.toBitVec_and, UInt64.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_and,
      u64_toUInt16_getLsbD _ i (by omega), h16 ⟨i, hi⟩, h64 ⟨i, hi⟩]

theorem u64_toUInt16_byte1 (v : UInt64) :
    ((v.toUInt16 >>> 8) &&& 0xFF).toUInt8 = ((v >>> 8) &&& 0xFF).toUInt8 := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h16 : ∀ m : Fin 8, (0xFF : UInt16).toBitVec.getLsbD m.val = true := by decide
  have h64 : ∀ m : Fin 8, (0xFF : UInt64).toBitVec.getLsbD m.val = true := by decide
  have s16 : (8 : UInt16).toNat = 8 := rfl
  have s64 : (8 : UInt64).toNat = 8 := rfl
  rw [u16_toUInt8_getLsbD _ i hi, u64_toUInt8_getLsbD _ i hi,
      UInt16.toBitVec_and, UInt64.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_and,
      u16_shr_getLsbD _ 8 (by decide), u64_shr_getLsbD _ 8 (by decide),
      s16, s64, u64_toUInt16_getLsbD _ (8 + i) (by omega), h16 ⟨i, hi⟩, h64 ⟨i, hi⟩]

theorem u64_toUInt32_byte0 (v : UInt64) :
    (v.toUInt32 &&& 0xFF).toUInt8 = (v &&& 0xFF).toUInt8 := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h32 : ∀ m : Fin 8, (0xFF : UInt32).toBitVec.getLsbD m.val = true := by decide
  have h64 : ∀ m : Fin 8, (0xFF : UInt64).toBitVec.getLsbD m.val = true := by decide
  rw [u32_toUInt8_getLsbD _ i hi, u64_toUInt8_getLsbD _ i hi,
      UInt32.toBitVec_and, UInt64.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_and,
      u64_toUInt32_getLsbD _ i (by omega), h32 ⟨i, hi⟩, h64 ⟨i, hi⟩]

theorem u64_toUInt32_byte_sh (v : UInt64) (sh : Nat) (hsh : sh ≤ 24) :
    ((v.toUInt32 >>> sh.toUInt32) &&& 0xFF).toUInt8 = ((v >>> sh.toUInt64) &&& 0xFF).toUInt8 := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h32 : ∀ m : Fin 8, (0xFF : UInt32).toBitVec.getLsbD m.val = true := by decide
  have h64 : ∀ m : Fin 8, (0xFF : UInt64).toBitVec.getLsbD m.val = true := by decide
  have s32 : sh.toUInt32.toNat = sh := by
    simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show sh < 2 ^ 32 by omega)]
  have s64 : sh.toUInt64.toNat = sh := by
    simp [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show sh < 2 ^ 64 by omega)]
  rw [u32_toUInt8_getLsbD _ i hi, u64_toUInt8_getLsbD _ i hi,
      UInt32.toBitVec_and, UInt64.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_and,
      u32_shr_getLsbD _ sh.toUInt32 (by omega), u64_shr_getLsbD _ sh.toUInt64 (by omega),
      s32, s64, u64_toUInt32_getLsbD _ (sh + i) (by omega), h32 ⟨i, hi⟩, h64 ⟨i, hi⟩]

#trjitt_verify_axioms baWriteU16LE_size
#trjitt_verify_axioms baWriteU32LE_size
#trjitt_verify_axioms baWriteU64LE_size
#trjitt_verify_axioms baWriteU16LE_get!_out
#trjitt_verify_axioms baWriteU32LE_get!_out
#trjitt_verify_axioms baWriteU64LE_get!_out
#trjitt_verify_axioms baReadU16LE_write_disjoint
#trjitt_verify_axioms baReadU32LE_write_disjoint
#trjitt_verify_axioms baReadU64LE_write_disjoint
#trjitt_verify_axioms baReadU16LE_write_self
#trjitt_verify_axioms baReadU32LE_write_self
#trjitt_verify_axioms baReadU64LE_write_self
#trjitt_verify_axioms u64_toUInt16_byte0
#trjitt_verify_axioms u64_toUInt16_byte1
#trjitt_verify_axioms u64_toUInt32_byte0
#trjitt_verify_axioms u64_toUInt32_byte_sh

end Trjitt.FastByteSlab
