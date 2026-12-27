/-!
# Verified Solana sBPF ELF64 Dynamic Relocator & Murmur3-32 Syscall Hasher (`Trjitt.ElfReloc`)

Provides a pure, total, zero-dependency ELF64 `.so` loader and dynamic relocation engine for
real `cargo build-sbf` and `lean-svm` Solana sBPF `v0..v3` programs:

1. **Solana Murmur3-32 (`murmur3_32`, `murmur3_32_str`)**:
   - Exact little-endian Murmur3-32 (`seed := 0`) matching `solana_sbpf::ebpf::hash_symbol_name`.
   - Kernel-verified against all 20 canonical Solana runtime syscall hashes (`murmur3_32_known_vectors`).
2. **Full ELF64 Section-Header & `PT_DYNAMIC` Relocation Engine**:
   - Parses ELF64 section headers (`.text`, `.rodata`, `.data.rel.ro`, `.eh_frame`, `.dynsym`,
     `.dynstr`/`.strtab`, `.rel.dyn`) and `PT_DYNAMIC` (`DT_REL`, `DT_RELSZ`, `DT_SYMTAB`,
     `DT_STRTAB`, `DT_STRSZ`) with strict file/slice bounds validation.
   - Applies all three Solana sBPF relocation types:
     * `R_BPF_64_64` (`type = 1`): 64-bit `lddw` immediate split across `insn[0].imm` (low 32)
       and `insn[1].imm` (high 32), resolving `0x1_0000_0000 + offset`.
     * `R_BPF_64_RELATIVE` (`type = 8`): 64-bit relative fixup in `.text` (`lddw` in v0/v1 or
       `mov32` + `hor64` in v2) or `.rodata`/`.data.rel.ro`.
     * `R_BPF_64_32` (`type = 10`): resolves `call` targets. An `STT_FUNC` symbol with a
       non-zero `st_value` becomes a PC-relative internal `call` (`src = 1`,
       `imm = target_pc - (call_pc + 1)`) and is refused when it points outside `.text`; any
       other symbol is a syscall (`src = 0`, `imm = murmur3_32 symName`).
   - Tags legacy v0..v2 non-relocated PC-relative internal `call`s (`opc = 0x85, src = 0, imm ≠ -1`).
3. **Mechanized Soundness Theorems (`#trjitt_verify_axioms`-gated)**:
   - `applyReloc_preserves_size` & `applyReloc_preserves_text_size` (relocation patching never
     alters buffer length, `.text` byte length, or 8-byte alignment).
   - `packLddw64_unpack_roundtrip` & `writeLddw64_decode_roundtrip` (`∀ addr : UInt64`,
     splitting `addr` across `R_BPF_64_64` `imm_lo`/`imm_hi` reconstructs the exact 64-bit
     `lddw` immediate `(imm_lo.toUInt64) ||| (imm_hi.toUInt64 <<< 32)`).
   - `murmur3_32_known_vectors` (kernel-verified against 20 canonical Solana syscall hashes).

Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO `bv_decide`,
ZERO `native_decide`.
-/

namespace Trjitt.ElfReloc

/-- Pure-kernel helper appending `k` zero bytes onto `buf`. -/
def pushZeroBytes : Nat → ByteArray → ByteArray
  | 0, buf => buf
  | k + 1, buf => pushZeroBytes k (buf.push 0)

theorem pushZeroBytes_size (k : Nat) (buf : ByteArray) :
    (pushZeroBytes k buf).size = buf.size + k := by
  induction k generalizing buf with
  | zero => simp [pushZeroBytes]
  | succ k ih =>
    simp only [pushZeroBytes, ih, ByteArray.size_push]
    omega

/-- Allocate a flat unboxed `ByteArray` of `n` zero bytes (`@[extern "trjitt_zero_byte_array"]`). -/
@[extern "trjitt_zero_byte_array"]
def zeroByteArray (n : @& Nat) : ByteArray :=
  pushZeroBytes n (ByteArray.emptyWithCapacity n)

@[simp] theorem zeroByteArray_size (n : Nat) : (zeroByteArray n).size = n := by
  unfold zeroByteArray
  rw [pushZeroBytes_size]
  have h0 : (ByteArray.emptyWithCapacity n).size = 0 := rfl
  omega

/-! ## 1. Little-Endian Readers, Writers, and `LDDW` Split-Immediate Roundtrip Proofs -/

@[inline] def readU16LE (b : ByteArray) (i : Nat) : UInt16 :=
  (b.get! i).toUInt16 ||| ((b.get! (i + 1)).toUInt16 <<< 8)

@[inline] def readU32LE (b : ByteArray) (i : Nat) : UInt32 :=
  (b.get! i).toUInt32 |||
  ((b.get! (i + 1)).toUInt32 <<< 8) |||
  ((b.get! (i + 2)).toUInt32 <<< 16) |||
  ((b.get! (i + 3)).toUInt32 <<< 24)

@[inline] def readU64LE (b : ByteArray) (i : Nat) : UInt64 :=
  (readU32LE b i).toUInt64 ||| ((readU32LE b (i + 4)).toUInt64 <<< 32)

/-- Write a 32-bit little-endian integer into `b` at byte offset `off` (in-place size-preserving). -/
@[inline] def writeU32LE (b : ByteArray) (off : Nat) (v : UInt32) : ByteArray :=
  let b := b.set! off (v &&& 0xFF).toUInt8
  let b := b.set! (off + 1) ((v >>> 8) &&& 0xFF).toUInt8
  let b := b.set! (off + 2) ((v >>> 16) &&& 0xFF).toUInt8
  b.set! (off + 3) ((v >>> 24) &&& 0xFF).toUInt8

/-- Write a 64-bit little-endian integer into `b` at byte offset `off` (in-place size-preserving). -/
@[inline] def writeU64LE (b : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  let b := writeU32LE b off v.toUInt32
  writeU32LE b (off + 4) (v >>> 32).toUInt32

/-- Split a 64-bit virtual address into `(imm_lo, imm_hi)` for sBPF `LDDW` (`0x18`) / `R_BPF_64_64`. -/
@[inline] def packLddw64 (addr : UInt64) : UInt32 × UInt32 :=
  (addr.toUInt32, (addr >>> 32).toUInt32)

/-- Reconstruct a 64-bit `LDDW` immediate from `(imm_lo, imm_hi)` (matches `Sbpf.decodeAt` & `SbpfSem.stepInsn`). -/
@[inline] def unpackLddw64 (immLo immHi : UInt32) : UInt64 :=
  immLo.toUInt64 ||| (immHi.toUInt64 <<< 32)

/-- The 64-bit immediate split across the 16-byte instruction pair at byte offset `off`. -/
@[inline] def lddwImm (b : ByteArray) (off : Nat) : UInt64 :=
  unpackLddw64 (readU32LE b (off + 4)) (readU32LE b (off + 12))

/-- Patch a 16-byte sBPF `LDDW` (or v2 `mov32` + `hor64`) pair at byte offset `off` with 64-bit `addr`. -/
@[inline] def writeLddw64 (b : ByteArray) (off : Nat) (addr : UInt64) : ByteArray :=
  let (lo, hi) := packLddw64 addr
  let b := writeU32LE b (off + 4) lo
  writeU32LE b (off + 12) hi

theorem writeU32LE_size (b : ByteArray) (off : Nat) (v : UInt32) :
    (writeU32LE b off v).size = b.size := by
  simp [writeU32LE, ByteArray.size_set!]

theorem writeU64LE_size (b : ByteArray) (off : Nat) (v : UInt64) :
    (writeU64LE b off v).size = b.size := by
  simp [writeU64LE, writeU32LE_size]

theorem writeLddw64_size (b : ByteArray) (off : Nat) (addr : UInt64) :
    (writeLddw64 b off addr).size = b.size := by
  simp [writeLddw64, writeU32LE_size]

/-- **Universal `R_BPF_64_64` / `LDDW` 64-Bit Split-Immediate Roundtrip (`packLddw64_unpack_roundtrip`):**
For EVERY 64-bit virtual address `addr : UInt64`, splitting `addr` across `insn[0].imm` (`imm_lo`)
and `insn[1].imm` (`imm_hi`) reconstructs the exact 64-bit value `(imm_lo.toUInt64) ||| (imm_hi.toUInt64 <<< 32)`
decoded by `Trjitt.Sbpf.decodeAt` and executed by `Trjitt.Sbpf.stepInsn`! -/
theorem packLddw64_unpack_roundtrip (addr : UInt64) :
    unpackLddw64 (packLddw64 addr).1 (packLddw64 addr).2 = addr := by
  unfold packLddw64 unpackLddw64
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hlo : ∀ k, (addr.toUInt32.toUInt64.toBitVec).getLsbD k = (decide (k < 32) && addr.toBitVec.getLsbD k) := by
    intro k
    change ((addr.toBitVec.setWidth 32).setWidth 64).getLsbD k = _
    simp only [BitVec.getLsbD_setWidth]
    by_cases h64 : k < 64
    · by_cases h32 : k < 32
      · simp [h64, h32]
      · simp [h64, h32]
    · have h32 : ¬ k < 32 := by omega
      simp [h64, h32]
  have hhi : ∀ k, (((addr >>> 32).toUInt32.toUInt64 <<< 32).toBitVec).getLsbD k =
      (decide (32 ≤ k) && decide (k < 64) && addr.toBitVec.getLsbD k) := by
    intro k
    change (((((addr.toBitVec >>> (32#64).toNat).setWidth 32).setWidth 64) <<< (32#64).toNat)).getLsbD k = _
    have h32nat : (32#64 : BitVec 64).toNat = 32 := rfl
    rw [h32nat, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    by_cases hk64 : k < 64
    · by_cases hge32 : 32 ≤ k
      · have hlt32 : ¬ k < 32 := by omega
        have hsub32 : k - 32 < 32 := by omega
        have hsub64 : k - 32 < 64 := by omega
        have hadd : 32 + (k - 32) = k := by omega
        simp [hk64, hge32, hlt32, hsub32, hsub64, hadd]
      · have hlt32 : k < 32 := by omega
        simp [hk64, hge32, hlt32]
    · simp [hk64]
  change (addr.toUInt32.toUInt64.toBitVec ||| (((addr >>> 32).toUInt32.toUInt64 <<< 32).toBitVec)).getLsbD i =
    addr.toBitVec.getLsbD i
  rw [BitVec.getLsbD_or, hlo i, hhi i]
  by_cases h32 : i < 32
  · have hnotge : ¬ 32 ≤ i := by omega
    simp [h32, hnotge]
  · have hge : 32 ≤ i := by omega
    simp [h32, hge, hi]

private theorem byteArray_get_set_same (b : ByteArray) (i : Nat) (v : UInt8) (hi : i < b.size) :
    (b.set! i v).get! i = v := by
  change (b.data.setIfInBounds i v)[i]! = v
  simp [Array.setIfInBounds, hi]

private theorem byteArray_get_set_ne (b : ByteArray) (i j : Nat) (v : UInt8)
    (hi : i < b.size) (hj : j < b.size) (hne : i ≠ j) :
    (b.set! i v).get! j = b.get! j := by
  change (b.data.setIfInBounds i v)[j]! = b.data[j]!
  have hne' : i ≠ j := hne
  simp [Array.setIfInBounds, hi, hj, hne']

private theorem u32_le_bytes_roundtrip (v : UInt32) :
    ((v &&& 0xFF).toUInt8.toUInt32 |||
     (((v >>> 8) &&& 0xFF).toUInt8.toUInt32 <<< 8) |||
     (((v >>> 16) &&& 0xFF).toUInt8.toUInt32 <<< 16) |||
     (((v >>> 24) &&& 0xFF).toUInt8.toUInt32 <<< 24)) = v := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbyte : ∀ (sh : UInt32), sh.toNat ≤ 24 →
      (((v >>> sh) &&& 0xFF).toUInt8.toUInt32 <<< sh).toBitVec.getLsbD i =
        (decide (sh.toNat ≤ i ∧ i < sh.toNat + 8) && v.toBitVec.getLsbD i) := by
    intro sh hsh
    have hmod : sh.toNat % 32 = sh.toNat := Nat.mod_eq_of_lt (by omega)
    have hto : (((v >>> sh) &&& 0xFF).toUInt8.toUInt32 <<< sh).toBitVec =
        (((v.toBitVec >>> sh.toNat &&& 255#32).setWidth 8).setWidth 32) <<< sh.toNat := by
      simp only [UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight, UInt32.toBitVec_and,
                 UInt32.toBitVec_toUInt8, UInt8.toBitVec_toUInt32, UInt32.toBitVec_ofNat,
                 BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_umod]
      rw [show sh.toBitVec.toNat % BitVec.toNat (32 : BitVec 32) = sh.toNat from hmod]
    rw [hto, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    simp only [hi, decide_true, Bool.true_and]
    by_cases hge : sh.toNat ≤ i
    · by_cases hlt8 : i - sh.toNat < 8
      · have hnotlt : ¬ i < sh.toNat := by omega
        have hlt32 : i - sh.toNat < 32 := by omega
        have hi8 : i < sh.toNat + 8 := by omega
        have hadd : sh.toNat + (i - sh.toNat) = i := by omega
        have hff : (255#32 : BitVec 32).getLsbD (i - sh.toNat) = true := by
          simp only [BitVec.getLsbD_ofNat, hlt32, decide_true, Bool.true_and]
          rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
          exact decide_eq_true hlt8
        simp [hge, hnotlt, hlt8, hlt32, hi8, hadd, hff]
      · have hnot8 : ¬ i < sh.toNat + 8 := by omega
        simp [hge, hlt8, hnot8]
    · have hlt : i < sh.toNat := by omega
      simp [hge, hlt]
  have h0 : (v &&& 0xFF).toUInt8.toUInt32.toBitVec.getLsbD i =
      (decide (0 ≤ i ∧ i < 8) && v.toBitVec.getLsbD i) := by
    have := hbyte 0 (by decide)
    simpa using this
  have h8 := hbyte 8 (by decide)
  have h16 := hbyte 16 (by decide)
  have h24 := hbyte 24 (by decide)
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, h0, h8, h16, h24]
  have h8n : (8 : UInt32).toNat = 8 := rfl
  have h16n : (16 : UInt32).toNat = 16 := rfl
  have h24n : (24 : UInt32).toNat = 24 := rfl
  rw [h8n, h16n, h24n]
  by_cases c1 : i < 8
  · simp [c1, show ¬ 8 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega]
  · by_cases c2 : i < 16
    · simp [c1, c2, show 8 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega]
    · by_cases c3 : i < 24
      · simp [c1, c2, c3, show 8 ≤ i by omega, show 16 ≤ i by omega, show ¬ 24 ≤ i by omega]
      · simp [c1, c2, c3, show 8 ≤ i by omega, show 16 ≤ i by omega, show 24 ≤ i by omega, hi]

theorem readU32LE_writeU32LE_self (b : ByteArray) (off : Nat) (v : UInt32)
    (h : off + 4 ≤ b.size) :
    readU32LE (writeU32LE b off v) off = v := by
  unfold readU32LE writeU32LE
  dsimp only
  have h0 : off < b.size := by omega
  have h1 : off + 1 < b.size := by omega
  have h2 : off + 2 < b.size := by omega
  have h3 : off + 3 < b.size := by omega
  have s1 : (b.set! off (v &&& 0xFF).toUInt8).size = b.size := ByteArray.size_set! _ _ _
  have s2 : ((b.set! off (v &&& 0xFF).toUInt8).set! (off + 1) ((v >>> 8) &&& 0xFF).toUInt8).size = b.size := by
    simp [ByteArray.size_set!]
  have s3 : (((b.set! off (v &&& 0xFF).toUInt8).set! (off + 1) ((v >>> 8) &&& 0xFF).toUInt8).set! (off + 2)
      ((v >>> 16) &&& 0xFF).toUInt8).size = b.size := by
    simp [ByteArray.size_set!]
  rw [byteArray_get_set_ne _ (off + 3) off _ (by omega) (by omega) (by omega),
      byteArray_get_set_ne _ (off + 2) off _ (by omega) (by omega) (by omega),
      byteArray_get_set_ne _ (off + 1) off _ (by omega) (by omega) (by omega),
      byteArray_get_set_same _ off _ h0,
      byteArray_get_set_ne _ (off + 3) (off + 1) _ (by omega) (by omega) (by omega),
      byteArray_get_set_ne _ (off + 2) (off + 1) _ (by omega) (by omega) (by omega),
      byteArray_get_set_same _ (off + 1) _ (by omega),
      byteArray_get_set_ne _ (off + 3) (off + 2) _ (by omega) (by omega) (by omega),
      byteArray_get_set_same _ (off + 2) _ (by omega),
      byteArray_get_set_same _ (off + 3) _ (by omega)]
  exact u32_le_bytes_roundtrip v

theorem readU32LE_writeU32LE_disjoint (b : ByteArray) (off1 off2 : Nat) (v : UInt32)
    (h1 : off1 + 4 ≤ b.size) (h2 : off2 + 4 ≤ b.size)
    (hdisj : off1 + 4 ≤ off2 ∨ off2 + 4 ≤ off1) :
    readU32LE (writeU32LE b off1 v) off2 = readU32LE b off2 := by
  have hget : ∀ k, k < 4 → (writeU32LE b off1 v).get! (off2 + k) = b.get! (off2 + k) := by
    intro k hk
    unfold writeU32LE
    dsimp only
    have s1 : (b.set! off1 (v &&& 0xFF).toUInt8).size = b.size := ByteArray.size_set! _ _ _
    have s2 : ((b.set! off1 (v &&& 0xFF).toUInt8).set! (off1 + 1) ((v >>> 8) &&& 0xFF).toUInt8).size = b.size := by
      simp [ByteArray.size_set!]
    have s3 : (((b.set! off1 (v &&& 0xFF).toUInt8).set! (off1 + 1) ((v >>> 8) &&& 0xFF).toUInt8).set! (off1 + 2)
        ((v >>> 16) &&& 0xFF).toUInt8).size = b.size := by
      simp [ByteArray.size_set!]
    rw [byteArray_get_set_ne _ (off1 + 3) (off2 + k) _ (by omega) (by omega) (by omega),
        byteArray_get_set_ne _ (off1 + 2) (off2 + k) _ (by omega) (by omega) (by omega),
        byteArray_get_set_ne _ (off1 + 1) (off2 + k) _ (by omega) (by omega) (by omega),
        byteArray_get_set_ne _ off1 (off2 + k) _ (by omega) (by omega) (by omega)]
  unfold readU32LE
  have g0 := hget 0 (by omega)
  have g1 := hget 1 (by omega)
  have g2 := hget 2 (by omega)
  have g3 := hget 3 (by omega)
  simp only [Nat.add_zero] at g0
  rw [g0, g1, g2, g3]

/-- **Memory-Level `R_BPF_64_64` `LDDW` Roundtrip (`writeLddw64_decode_roundtrip`):**
For ANY buffer `b`, offset `off` with `off + 16 ≤ b.size`, and ANY 64-bit address `addr : UInt64`,
reading back `insn[0].imm` at `off + 4` and `insn[1].imm` at `off + 12` after `writeLddw64 b off addr`
and unpacking them recovers `addr` identically! -/
theorem writeLddw64_decode_roundtrip (b : ByteArray) (off : Nat) (addr : UInt64)
    (h : off + 16 ≤ b.size) :
    let b' := writeLddw64 b off addr
    unpackLddw64 (readU32LE b' (off + 4)) (readU32LE b' (off + 12)) = addr := by
  dsimp only [writeLddw64]
  have hs : (writeU32LE b (off + 4) (packLddw64 addr).1).size = b.size := writeU32LE_size _ _ _
  rw [readU32LE_writeU32LE_disjoint _ (off + 12) (off + 4) _ (by omega) (by omega) (Or.inr (by omega)),
      readU32LE_writeU32LE_self _ (off + 4) _ (by omega),
      readU32LE_writeU32LE_self _ (off + 12) _ (by omega)]
  exact packLddw64_unpack_roundtrip addr

/-! ## 2. Pure Total Solana Murmur3-32 (`murmur3_32`) & Kernel-Verified Syscall Hash Vectors -/

@[inline] def rotl32 (x : UInt32) (r : UInt32) : UInt32 :=
  (x <<< r) ||| (x >>> (32 - r))

@[inline] private def murmurBlock (h word : UInt32) : UInt32 :=
  let mixed := rotl32 (word * 0xcc9e2d51) 15 * 0x1b873593
  rotl32 (h ^^^ mixed) 13 * 5 + 0xe6546b64

@[inline] private def murmurFinish (h : UInt32) (len : Nat) : UInt32 :=
  let h := h ^^^ len.toUInt32
  let h := h ^^^ (h >>> 16)
  let h := h * 0x85ebca6b
  let h := h ^^^ (h >>> 13)
  let h := h * 0xc2b2ae35
  h ^^^ (h >>> 16)

/-- Pure total Solana Murmur3-32 hash over slice `[start, start + len)` of `ByteArray`
    (`0` `List UInt8` / `.extract` allocations; `seed := 0` matches `ebpf::hash_symbol_name`). -/
def murmur3_32_slice (data : ByteArray) (start len : Nat) (seed : UInt32 := 0) : UInt32 :=
  let c1 : UInt32 := 0xcc9e2d51
  let c2 : UInt32 := 0x1b873593
  let rec go (remBlocks idx : Nat) (h : UInt32) : UInt32 :=
    match remBlocks with
    | 0 => h
    | k + 1 =>
      go k (idx + 4) (murmurBlock h (readU32LE data idx))
  let nBlocks := len / 4
  let tailIdx := start + nBlocks * 4
  let h0 := go nBlocks start seed
  let h :=
    match len - nBlocks * 4 with
    | 3 =>
      let k0 : UInt32 :=
        (data.get! tailIdx).toUInt32 |||
        ((data.get! (tailIdx + 1)).toUInt32 <<< 8) |||
        ((data.get! (tailIdx + 2)).toUInt32 <<< 16)
      h0 ^^^ (rotl32 (k0 * c1) 15 * c2)
    | 2 =>
      let k0 : UInt32 :=
        (data.get! tailIdx).toUInt32 |||
        ((data.get! (tailIdx + 1)).toUInt32 <<< 8)
      h0 ^^^ (rotl32 (k0 * c1) 15 * c2)
    | 1 =>
      let k0 : UInt32 := (data.get! tailIdx).toUInt32
      h0 ^^^ (rotl32 (k0 * c1) 15 * c2)
    | _ => h0
  murmurFinish h len

/-- Pure total Solana Murmur3-32 hash indexing `ByteArray` directly via `ByteArray.get!`
    (`0` `List UInt8` cons-cell allocations; `seed := 0` matches Solana `ebpf::hash_symbol_name`). -/
def murmur3_32 (data : ByteArray) (seed : UInt32 := 0) : UInt32 :=
  murmur3_32_slice data 0 data.size seed

/-- Pure total Solana Murmur3-32 hash of an ASCII/UTF-8 symbol name (`seed := 0`). -/
def murmur3_32_str (name : String) (seed : UInt32 := 0) : UInt32 :=
  murmur3_32 name.toUTF8 seed

/-- **Kernel-Verified Canonical Solana Syscall Hash Vectors (`murmur3_32_known_vectors`):**
Proved directly in Lean's kernel (`0 native_decide`, `0 bv_decide`, `0 sorry`) against all 20
canonical Solana SVM Murmur3-32 (`seed = 0`) syscall symbol hashes. -/
theorem murmur3_32_known_vectors :
    murmur3_32_str "abort"                        = 0xb6fc1a11 ∧
    murmur3_32_str "sol_panic_"                   = 0x686093bb ∧
    murmur3_32_str "sol_log_"                     = 0x207559bd ∧
    murmur3_32_str "sol_log_64_"                  = 0x5c2a3178 ∧
    murmur3_32_str "sol_log_compute_units_"       = 0x52ba5096 ∧
    murmur3_32_str "sol_memcpy_"                  = 0x717cc4a3 ∧
    murmur3_32_str "sol_memmove_"                 = 0x434371f8 ∧
    murmur3_32_str "sol_memset_"                  = 0x3770fb22 ∧
    murmur3_32_str "sol_memcmp_"                  = 0x5fdcde31 ∧
    murmur3_32_str "sol_sha256"                   = 0x11f49d86 ∧
    murmur3_32_str "sol_keccak256"                = 0xd7793abb ∧
    murmur3_32_str "sol_blake3"                   = 0x174c5122 ∧
    murmur3_32_str "sol_create_program_address"   = 0x9377323c ∧
    murmur3_32_str "sol_try_find_program_address" = 0x48504a38 ∧
    murmur3_32_str "sol_invoke_signed_c"          = 0xa22b9c85 ∧
    murmur3_32_str "sol_invoke_signed_rust"       = 0xd7449092 ∧
    murmur3_32_str "sol_get_clock_sysvar"         = 0xd56b5fe9 ∧
    murmur3_32_str "sol_get_rent_sysvar"          = 0xbf7188f6 ∧
    murmur3_32_str "sol_set_return_data"          = 0xa226d3eb ∧
    murmur3_32_str "sol_get_return_data"          = 0x5d2245e4 := by
  decide

/-! ## 3. Verified Relocation Patch Kernel (`applyReloc`, `applyRelocs`) -/

/-- Canonical Solana ELF64 sBPF relocation type IDs (`r_info &&& 0xFFFFFFFF`). -/
abbrev R_BPF_NONE        : UInt32 := 0
abbrev R_BPF_64_64       : UInt32 := 1
abbrev R_BPF_64_RELATIVE : UInt32 := 8
abbrev R_BPF_64_32       : UInt32 := 10

/-- Resolved in-place relocation patch operating on the contiguous ELF image buffer. -/
inductive RelocPatch where
  /-- `R_BPF_64_64` (`type = 1`): 64-bit `lddw` split immediate at `off + 4` / `off + 12`. -/
  | bpf64_64 (roOff : Nat) (stValue : UInt64)
  /-- `R_BPF_64_RELATIVE` (`type = 8`) in `.text`: split `lddw` / `mov32+hor64` 64-bit pointer. -/
  | bpf64_relativeText (roOff : Nat)
  /-- `R_BPF_64_RELATIVE` (`type = 8`) in `.rodata` / `.data.rel.ro`: 64-bit data pointer. -/
  | bpf64_relativeData (roOff : Nat)
  /-- `R_BPF_64_32` (`type = 10`) resolved to an internal `.text` function (`src = 1`, PC-relative `imm`). -/
  | bpf64_32_internal (roOff : Nat) (relImm : UInt32)
  /-- `R_BPF_64_32` (`type = 10`) resolved to an external Solana syscall (`src = 0`, Murmur3-32 hash). -/
  | bpf64_32_syscall (roOff : Nat) (hash : UInt32)
  deriving Repr, BEq, DecidableEq

/-- Saturating addition on `UInt64` (pure unboxed `UInt64`, zero GMP `Nat` allocation). -/
@[inline] def satAddU64 (a b : UInt64) : UInt64 :=
  if a ≤ 0xFFFFFFFFFFFFFFFF - b then a + b else 0xFFFFFFFFFFFFFFFF

/-- Pure, total, size-preserving in-place relocation application on a contiguous ELF buffer. -/
@[inline] def applyReloc (buf : ByteArray) (p : RelocPatch) : ByteArray :=
  match p with
  | .bpf64_64 roOff stValue =>
    if roOff + 16 ≤ buf.size then
      let refdAddr := (readU32LE buf (roOff + 4)).toUInt64
      let addr0 := satAddU64 stValue refdAddr
      let addr := if addr0 < 0x100000000 then satAddU64 addr0 0x100000000 else addr0
      writeLddw64 buf roOff addr
    else buf
  | .bpf64_relativeText roOff =>
    if roOff + 16 ≤ buf.size then
      let vaLo := readU32LE buf (roOff + 4)
      let vaHi := readU32LE buf (roOff + 12)
      let refd0 := unpackLddw64 vaLo vaHi
      let refd := if refd0 < 0x100000000 then satAddU64 refd0 0x100000000 else refd0
      writeLddw64 buf roOff refd
    else buf
  | .bpf64_relativeData roOff =>
    if roOff + 8 ≤ buf.size then
      -- The runtime reads the 32-bit addend at `roOff + 4` (where toolchains before
      -- solana-labs/llvm-project#35 put it, and where every image that still carries
      -- relocations has it) and stores the rebased 64-bit address at `roOff`.
      let refd := (readU32LE buf (roOff + 4)).toUInt64
      writeU64LE buf roOff (satAddU64 0x100000000 refd)
    else buf
  | .bpf64_32_internal roOff relImm =>
    if roOff + 8 ≤ buf.size then
      let regs := (buf.get! (roOff + 1) &&& 0x0F) ||| 0x10
      let b1 := buf.set! (roOff + 1) regs
      writeU32LE b1 (roOff + 4) relImm
    else buf
  | .bpf64_32_syscall roOff hash =>
    if roOff + 8 ≤ buf.size then
      let regs := buf.get! (roOff + 1) &&& 0x0F
      let b1 := buf.set! (roOff + 1) regs
      writeU32LE b1 (roOff + 4) hash
    else buf

/-- Apply a list of resolved relocation patches sequentially. -/
def applyRelocs (buf : ByteArray) : List RelocPatch → ByteArray
  | [] => buf
  | p :: ps => applyRelocs (applyReloc buf p) ps

/-- Every individual `applyReloc` strictly preserves total buffer size. -/
theorem applyReloc_preserves_size (buf : ByteArray) (p : RelocPatch) :
    (applyReloc buf p).size = buf.size := by
  cases p with
  | bpf64_64 roOff stValue =>
    unfold applyReloc; dsimp only
    by_cases h : roOff + 16 ≤ buf.size
    · simp only [h, ↓reduceIte]; exact writeLddw64_size _ _ _
    · simp only [h, ↓reduceIte]
  | bpf64_relativeText roOff =>
    unfold applyReloc; dsimp only
    by_cases h : roOff + 16 ≤ buf.size
    · simp only [h, ↓reduceIte]; exact writeLddw64_size _ _ _
    · simp only [h, ↓reduceIte]
  | bpf64_relativeData roOff =>
    unfold applyReloc; dsimp only
    by_cases h : roOff + 8 ≤ buf.size
    · simp only [h, ↓reduceIte]; exact writeU64LE_size _ _ _
    · simp only [h, ↓reduceIte]
  | bpf64_32_internal roOff relImm =>
    unfold applyReloc; dsimp only
    by_cases h : roOff + 8 ≤ buf.size
    · simp only [h, ↓reduceIte]; rw [writeU32LE_size, ByteArray.size_set!]
    · simp only [h, ↓reduceIte]
  | bpf64_32_syscall roOff hash =>
    unfold applyReloc; dsimp only
    by_cases h : roOff + 8 ≤ buf.size
    · simp only [h, ↓reduceIte]; rw [writeU32LE_size, ByteArray.size_set!]
    · simp only [h, ↓reduceIte]

/-- Applying any list of relocation patches preserves total buffer size. -/
theorem applyRelocs_preserves_size (buf : ByteArray) (ps : List RelocPatch) :
    (applyRelocs buf ps).size = buf.size := by
  induction ps generalizing buf with
  | nil => rfl
  | cons p ps ih =>
    simp only [applyRelocs]
    rw [ih, applyReloc_preserves_size]

private theorem byteArray_extract_size (b : ByteArray) (start stop : Nat) :
    (b.extract start stop).size = min stop b.size - start :=
  ByteArray.size_extract

/-- **Relocation `.text` Length & Alignment Preservation Theorem (`applyReloc_preserves_text_size`):**
Applying ANY relocation patch `p` (or list `ps`) NEVER changes the extracted `.text` byte length
or its 8-byte sBPF instruction alignment! -/
theorem applyReloc_preserves_text_size (buf : ByteArray) (p : RelocPatch)
    (textOff textLen : Nat) (hbounds : textOff + textLen ≤ buf.size) :
    ((applyReloc buf p).extract textOff (textOff + textLen)).size = textLen ∧
    (textLen % 8 = 0 → ((applyReloc buf p).extract textOff (textOff + textLen)).size % 8 = 0) := by
  have hsz : (applyReloc buf p).size = buf.size := applyReloc_preserves_size buf p
  have hex : ((applyReloc buf p).extract textOff (textOff + textLen)).size = textLen := by
    rw [byteArray_extract_size, hsz]
    omega
  exact ⟨hex, fun hmod => by rw [hex]; exact hmod⟩

theorem applyRelocs_preserves_text_size (buf : ByteArray) (ps : List RelocPatch)
    (textOff textLen : Nat) (hbounds : textOff + textLen ≤ buf.size) :
    ((applyRelocs buf ps).extract textOff (textOff + textLen)).size = textLen ∧
    (textLen % 8 = 0 → ((applyRelocs buf ps).extract textOff (textOff + textLen)).size % 8 = 0) := by
  have hsz : (applyRelocs buf ps).size = buf.size := applyRelocs_preserves_size buf ps
  have hex : ((applyRelocs buf ps).extract textOff (textOff + textLen)).size = textLen := by
    rw [byteArray_extract_size, hsz]
    omega
  exact ⟨hex, fun hmod => by rw [hex]; exact hmod⟩

theorem readU64LE_writeU64LE_self (b : ByteArray) (off : Nat) (v : UInt64)
    (h : off + 8 ≤ b.size) :
    readU64LE (writeU64LE b off v) off = v := by
  unfold readU64LE writeU64LE
  dsimp only
  have hs : (writeU32LE b off v.toUInt32).size = b.size := writeU32LE_size _ _ _
  rw [readU32LE_writeU32LE_disjoint _ (off + 4) off _ (by omega) (by omega) (Or.inr (by omega)),
      readU32LE_writeU32LE_self _ off _ (by omega),
      readU32LE_writeU32LE_self _ (off + 4) _ (by omega)]
  exact packLddw64_unpack_roundtrip v

/-! ## 4. Full Solana ELF64 `.so` Loader (`.rel.dyn`/`.dynsym`/`.dynstr` + `PT_DYNAMIC`) -/

/-- Parsed and dynamically relocated ELF64 sBPF image returned to `Trjitt.Sbpf.parseElf`.
    `rodataFileOff?` is `some off` ONLY when `rodata` comes verbatim from a single un-relocated
    contiguous file slice `[off, off + rodata.size)` of the input ELF; it is `none` whenever
    `rodata` was synthesized across multiple sections or patched by relocations/call tagging. -/
structure RelocatedElf where
  eFlags         : UInt32
  rodata         : ByteArray
  rodataVaddr    : UInt64
  text           : ByteArray
  textVaddr      : UInt64
  entryPc        : Nat
  relocCount     : Nat := 0
  textFileOff    : Nat := 0
  rodataFileOff  : Nat := 0
  rodataFileOff? : Option Nat := none
  deriving Inhabited

structure ElfShdr where
  shName   : Nat
  shType   : UInt32
  shFlags  : UInt64
  shAddr   : UInt64
  shOffset : Nat
  shSize   : Nat
  shLink   : Nat
  deriving Inhabited

/-- Precomputed CAF UTF-8 byte patterns for zero-allocation ELF section name matching. -/
def secNameText      : ByteArray := ".text".toUTF8
def secNameRodata    : ByteArray := ".rodata".toUTF8
def secNameDataRelRo : ByteArray := ".data.rel.ro".toUTF8
def secNameEhFrame   : ByteArray := ".eh_frame".toUTF8
def secNameDynsym    : ByteArray := ".dynsym".toUTF8
def secNameDynstr    : ByteArray := ".dynstr".toUTF8
def secNameStrtab    : ByteArray := ".strtab".toUTF8
def secNameRelDyn    : ByteArray := ".rel.dyn".toUTF8
def secNameBss       : ByteArray := ".bss".toUTF8
def secNameData      : ByteArray := ".data".toUTF8
def secNameDataRel   : ByteArray := ".data.rel".toUTF8

/-- Tail-recursive NUL-byte scanner over `buf` starting at `i` for at most `fuel` bytes.
    Structurally recursive on `fuel` so both compiled C (zero allocation) and the Lean kernel
    (`decide +kernel`) reduce it without `partial` / `while`. -/
@[specialize] def cstrScanEnd (buf : ByteArray) (i : Nat) : Nat → Nat
  | 0 => i
  | fuel + 1 => if buf.get! i != 0 then cstrScanEnd buf (i + 1) fuel else i

/-- Compute `(start, len)` of a NUL-terminated string inside `[base, stop)` of `buf`
    with ZERO `ByteArray.extract` allocations. -/
@[inline] def cstrSliceBounds (buf : ByteArray) (base stop relOff : Nat) : Nat × Nat :=
  let start := base + relOff
  let lim := min stop buf.size
  if start ≥ lim then (start, 0)
  else (start, cstrScanEnd buf start (lim - start) - start)

theorem cstrScanEnd_spec (buf : ByteArray) (i fuel : Nat) :
    i ≤ cstrScanEnd buf i fuel ∧
    cstrScanEnd buf i fuel ≤ i + fuel ∧
    (∀ j, i ≤ j → j < cstrScanEnd buf i fuel → buf.get! j != 0) ∧
    (cstrScanEnd buf i fuel < i + fuel → buf.get! (cstrScanEnd buf i fuel) == 0) := by
  induction fuel generalizing i with
  | zero =>
    simp only [cstrScanEnd]
    refine ⟨Nat.le_refl _, Nat.le_refl _, fun _ h1 h2 => by omega, fun h => by omega⟩
  | succ fuel ih =>
    unfold cstrScanEnd
    split
    · rename_i hne
      obtain ⟨h1, h2, h3, h4⟩ := ih (i + 1)
      refine ⟨by omega, by omega, fun j hj1 hj2 => ?_, fun hlt => h4 (by omega)⟩
      by_cases hjeq : j = i
      · subst hjeq; exact hne
      · exact h3 j (by omega) hj2
    · rename_i heq
      have h0 : (buf.get! i == 0) = true := by
        cases h : (buf.get! i == 0)
        · exact absurd (by simp [bne, h]) heq
        · rfl
      exact ⟨Nat.le_refl _, by omega, fun _ h1 h2 => by omega, fun _ => h0⟩

theorem cstrSliceBounds_spec (buf : ByteArray) (base stop relOff : Nat) :
    let res := cstrSliceBounds buf base stop relOff
    let start := base + relOff
    let lim := min stop buf.size
    res.1 = start ∧
    res.1 + res.2 ≤ max start lim ∧
    (∀ j, start ≤ j → j < start + res.2 → buf.get! j != 0) ∧
    (start + res.2 < lim → buf.get! (start + res.2) == 0) := by
  dsimp only [cstrSliceBounds]
  split
  · rename_i hge
    refine ⟨rfl, by omega, fun _ h1 h2 => by omega, fun h => by omega⟩
  · rename_i hlt
    have ⟨h1, h2, h3, h4⟩ := cstrScanEnd_spec buf (base + relOff) (min stop buf.size - (base + relOff))
    refine ⟨rfl, by omega, fun j hj1 hj2 => h3 j hj1 (by omega), fun h => ?_⟩
    have hsub : base + relOff + (cstrScanEnd buf (base + relOff) (min stop buf.size - (base + relOff)) - (base + relOff)) =
        cstrScanEnd buf (base + relOff) (min stop buf.size - (base + relOff)) := by omega
    rw [hsub] at h ⊢
    exact h4 (by omega)

/-- Compare a slice `[start, start + len)` of `buf` against a precomputed `ByteArray`
    with ZERO heap allocations. -/
@[inline] def sliceEqBytes (buf : ByteArray) (start len : Nat) (pat : ByteArray) : Bool := Id.run do
  if len != pat.size then return false
  for i in [0:len] do
    if buf.get! (start + i) != pat.get! i then
      return false
  return true

/-- Does the slice `[start, start + len)` of `buf` begin with `pat`? -/
@[inline] def sliceStartsWith (buf : ByteArray) (start len : Nat) (pat : ByteArray) : Bool :=
  decide (pat.size ≤ len) && sliceEqBytes buf start pat.size pat

/-- The sections the runtime refuses to load a program with (Agave `Executable::validate`,
    Firedancer `fd_sbpf_elf_validate`): any name beginning with `.bss`, and a `SHF_WRITE | SHF_ALLOC`
    section whose name begins with `.data` but not `.data.rel`. -/
@[inline] def writableSection (buf : ByteArray) (nameStart nameLen : Nat) (shFlags : UInt64) : Bool :=
  sliceStartsWith buf nameStart nameLen secNameBss ||
  ((shFlags &&& 0x3) == 0x3 &&
    sliceStartsWith buf nameStart nameLen secNameData &&
    !sliceStartsWith buf nameStart nameLen secNameDataRel)

/-- `Elf64_Sym` at `symPos` has type `STT_FUNC` and a non-zero `st_value`: the runtime takes a
    call through it for an internal one, whatever its `st_shndx`. Every other symbol names a
    syscall. -/
@[inline] def symIsFunction (elf : ByteArray) (symPos : Nat) : Bool :=
  (elf.get! (symPos + 4) &&& 0x0F) == 2 && readU64LE elf (symPos + 8) != 0

/-- Hash a NUL-terminated symbol name inside `[base, stop)` of `buf` directly via `murmur3_32_slice`
    with ZERO `ByteArray.extract` allocations. -/
@[inline] def murmur3_32_cstr_slice (buf : ByteArray) (base stop relOff : Nat) : UInt32 :=
  let (start, len) := cstrSliceBounds buf base stop relOff
  murmur3_32_slice buf start len

structure DynTable where
  dtRel    : Option Nat := none
  dtRelSz  : Nat := 0
  dtSymtab : Option Nat := none
  dtStrtab : Option Nat := none
  dtStrsz  : Nat := 0
  deriving Inhabited

def parsePtDynamic (elf : ByteArray) (ePhoff ePhentsize ePhnum : Nat) : DynTable := Id.run do
  if ePhentsize < 56 || ePhoff + ePhnum * ePhentsize > elf.size then return {}
  let mut dynOff : Option Nat := none
  let mut dynSz : Nat := 0
  for i in [0:ePhnum] do
    let off := ePhoff + i * ePhentsize
    let pType := readU32LE elf off
    if pType == 2 then -- PT_DYNAMIC
      let pOffset := (readU64LE elf (off + 8)).toNat
      let pFilesz := (readU64LE elf (off + 32)).toNat
      if pOffset + pFilesz ≤ elf.size then
        dynOff := some pOffset
        dynSz := pFilesz
  match dynOff with
  | none => return {}
  | some dOff =>
    let mut tbl : DynTable := {}
    let nEntries := dynSz / 16
    for i in [0:nEntries] do
      let p := dOff + i * 16
      let tag := readU64LE elf p
      let val := (readU64LE elf (p + 8)).toNat
      if tag == 0 then break -- DT_NULL
      else if tag == 5 then tbl := { tbl with dtStrtab := some val }   -- DT_STRTAB
      else if tag == 6 then tbl := { tbl with dtSymtab := some val }   -- DT_SYMTAB
      else if tag == 10 then tbl := { tbl with dtStrsz := val }        -- DT_STRSZ
      else if tag == 17 then tbl := { tbl with dtRel := some val }     -- DT_REL
      else if tag == 18 then tbl := { tbl with dtRelSz := val }        -- DT_RELSZ
    return tbl

/-- The key the runtime gives an internal call target: Murmur3-32 of the target's 64-bit
    little-endian pc (Agave `register_function`, Firedancer `fd_pchash`). -/
def pcHash (pc : Nat) : UInt32 :=
  let x := pc.toUInt64
  murmurFinish (murmurBlock (murmurBlock 0 x.toUInt32) (x >>> 32).toUInt32) 8

/-- The bytes the runtime maps for the text: trjitt's `text` keeps every internal call in
    the relative form its decoder reads (`src = 1`, `imm = target - (pc + 1)`) and every
    syscall with `src = 0`, while the runtime's loader leaves the ELF's register byte on every
    call and writes `imm = pcHash target` for an internal one (Agave `elf.rs` relocation of
    `R_BPF_64_32` and `fixup_relative_calls`; `Svm.Elf`). Given the
    image before relocation `orig` and after `img`, with the text at `textOff`, return `img`
    with each internal call slot restored to the runtime's encoding. `origOff` locates
    the source text. With `none`, `orig` holds just one register byte per slot. -/
def runtimeCallEncoding (text orig img : ByteArray) (textOff : Nat) (origOff : Option Nat := some textOff) : ByteArray :=
  let rec go : Nat → Nat → ByteArray → ByteArray
    | 0, _, out => out
    | rem + 1, pc, out =>
      let pos := pc * 8
      let opc := text.get! pos
      if opc == 0x18 then
        match rem with
        | 0 => out
        | k + 1 => go k (pc + 2) out
      else if opc == 0x85 then
        -- The runtime restores the input register byte even on syscalls.
        let idx := match origOff with
          | some off => off + pos + 1
          | none => pc
        let out := out.set! (textOff + pos + 1) (orig.get! idx)
        let out :=
          if (text.get! (pos + 1)) >>> 4 == 1 then
            let tgt := (pc : Int) + 1 + (Int32.ofUInt32 (readU32LE text (pos + 4))).toInt
            if 0 ≤ tgt then writeU32LE out (textOff + pos + 4) (pcHash tgt.toNat) else out
          else out
        go rem (pc + 1) out
      else go rem (pc + 1) out
  go (text.size / 8) 0 img

/-- Structurally-recursive `LDDW`-safe loop for `tagLegacyInternalCalls`:
    - When opcode byte at `textRoOff + pc * 8` is `0x18` (`LDDW`, 16 bytes), advances by `pc + 2`
      so an upper 64-bit immediate word whose low byte happens to be `0x85` with `src = 0` is
      NEVER corrupted.
    - When `opc == 0x85 && src == 0 && imm ≠ 0xFFFFFFFF` and `!isRel32Slot[pc]`:
      tags `src := 1` (`regs ||| 0x10`) if target `pc + 1 + immS` is in `[0, numSlots)`.
      When `strictOob = true`, an out-of-bounds target throws an explicit error; when
      `strictOob = false` (section-less `PT_LOAD` ELF without `PT_DYNAMIC`), an out-of-bounds
      immediate is left as a pre-hashed `src = 0` syscall.
    Returns `(patchedBuf, modifiedAny)`. -/
@[specialize] private def tagCallsWhere (textRoOff numSlots : Nat) (isRel32Slot : Nat → Bool)
    (strictOob : Bool) : Nat → Nat → ByteArray → Bool → Except String (ByteArray × Bool)
  | 0, _, buf, modified => .ok (buf, modified)
  | rem + 1, pc, buf, modified =>
    if pc ≥ numSlots then
      .ok (buf, modified)
    else
      let pos := textRoOff + pc * 8
      if pos + 8 ≤ buf.size then
        let opc := buf.get! pos
        if opc == 0x18 then
          -- 16-byte LDDW: skip the 2nd immediate slot completely (`pc + 2`).
          match rem with
          | 0 => .ok (buf, modified)
          | rem' + 1 => tagCallsWhere textRoOff numSlots isRel32Slot strictOob rem' (pc + 2) buf modified
        else
          if opc == 0x85 && ((buf.get! (pos + 1) >>> 4) &&& 0x0F) == 0 then
            let regs := buf.get! (pos + 1)
            let imm := readU32LE buf (pos + 4)
            if imm != 0xFFFFFFFF && !isRel32Slot pc then
              let immS : Int32 := Int32.ofUInt32 imm
              let tgt : Int := (pc : Int) + 1 + immS.toInt
              if tgt < 0 || tgt ≥ numSlots then
                if strictOob then
                  .error s!"internal call out of bounds at pc={pc} -> target={tgt}"
                else
                  tagCallsWhere textRoOff numSlots isRel32Slot strictOob rem (pc + 1) buf modified
              else
                let out := buf.set! (pos + 1) (regs ||| 0x10)
                tagCallsWhere textRoOff numSlots isRel32Slot strictOob rem (pc + 1) out true
            else
              tagCallsWhere textRoOff numSlots isRel32Slot strictOob rem (pc + 1) buf modified
          else
            tagCallsWhere textRoOff numSlots isRel32Slot strictOob rem (pc + 1) buf modified
      else
        tagCallsWhere textRoOff numSlots isRel32Slot strictOob rem (pc + 1) buf modified

def tagLegacyInternalCallsGo (textRoOff numSlots : Nat) (isRel32Slot : Array Bool)
    (strictOob : Bool) : Nat → Nat → ByteArray → Bool → Except String (ByteArray × Bool) :=
  tagCallsWhere textRoOff numSlots (fun pc => isRel32Slot.getD pc false) strictOob

/-- Tag legacy v0..v2 non-relocated internal PC-relative calls (`opc = 0x85, src = 0, imm ≠ -1`)
    with `src = 1`, skipping 16-byte `LDDW` (`0x18`) second slots (`pc + 2`). -/
def tagLegacyInternalCallsWithFlag (buf : ByteArray) (textRoOff textSize : Nat)
    (isRel32Slot : Array Bool) (strictOob : Bool := true) : Except String (ByteArray × Bool) :=
  let numSlots := textSize / 8
  tagLegacyInternalCallsGo textRoOff numSlots isRel32Slot strictOob numSlots 0 buf false

/-- `LDDW`-safe legacy internal-call tagger returning the patched buffer. -/
def tagLegacyInternalCalls (buf : ByteArray) (textRoOff textSize : Nat)
    (isRel32Slot : Array Bool) (strictOob : Bool := true) : Except String ByteArray := do
  let (out, _) ← tagLegacyInternalCallsWithFlag buf textRoOff textSize isRel32Slot strictOob
  return out

/-- Universal buffer-size preservation for `tagLegacyInternalCallsGo`. -/
theorem tagLegacyInternalCallsGo_preserves_size (textRoOff numSlots : Nat)
    (isRel32Slot : Array Bool) (strictOob : Bool) :
    ∀ (rem pc : Nat) (buf : ByteArray) (modified : Bool) {out : ByteArray} {mod' : Bool},
      tagLegacyInternalCallsGo textRoOff numSlots isRel32Slot strictOob rem pc buf modified =
        .ok (out, mod') →
      out.size = buf.size := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pc buf modified out mod' hok
    cases rem with
    | zero =>
      simp only [tagLegacyInternalCallsGo, tagCallsWhere] at hok
      injection hok with h; cases h; rfl
    | succ r =>
      unfold tagLegacyInternalCallsGo tagCallsWhere at hok
      dsimp only at hok
      by_cases hge : pc ≥ numSlots
      · simp only [hge, ↓reduceIte] at hok
        injection hok with h; cases h; rfl
      · simp only [hge, ↓reduceIte] at hok
        by_cases hb : textRoOff + pc * 8 + 8 ≤ buf.size
        · simp only [hb, ↓reduceIte] at hok
          by_cases hlddw : (buf.get! (textRoOff + pc * 8) == 0x18) = true
          · simp only [hlddw, ↓reduceIte] at hok
            cases r with
            | zero => injection hok with h; cases h; rfl
            | succ r' => exact ih r' (by omega) (pc + 2) buf modified hok
          · simp only [hlddw] at hok
            by_cases hcall : (buf.get! (textRoOff + pc * 8) == 0x85 &&
                ((buf.get! (textRoOff + pc * 8 + 1) >>> 4) &&& 0x0F) == 0) = true
            · simp only [hcall, ↓reduceIte] at hok
              by_cases hrel : (readU32LE buf (textRoOff + pc * 8 + 4) != 0xFFFFFFFF &&
                  !isRel32Slot.getD pc false) = true
              · simp only [hrel, ↓reduceIte] at hok
                let tgt : Int := (pc : Int) + 1 + (Int32.ofUInt32 (readU32LE buf (textRoOff + pc * 8 + 4))).toInt
                by_cases hoob : (tgt < 0 || tgt ≥ numSlots) = true
                · simp only [tgt] at hoob
                  simp only [hoob, ↓reduceIte] at hok
                  cases strictOob
                  · simp only [Bool.false_eq_true, ↓reduceIte] at hok
                    exact ih r (by omega) (pc + 1) buf modified hok
                  · simp only [↓reduceIte] at hok; cases hok
                · simp only [tgt] at hoob
                  simp only [hoob] at hok
                  have hsz := ih r (by omega) (pc + 1)
                    (buf.set! (textRoOff + pc * 8 + 1) (buf.get! (textRoOff + pc * 8 + 1) ||| 0x10))
                    true hok
                  simpa [ByteArray.size_set!] using hsz
              · simp only [hrel] at hok
                exact ih r (by omega) (pc + 1) buf modified hok
            · simp only [hcall] at hok
              exact ih r (by omega) (pc + 1) buf modified hok
        · simp only [hb, ↓reduceIte] at hok
          exact ih r (by omega) (pc + 1) buf modified hok

/-- Universal `LDDW` 2nd-slot safety theorem: whenever slot `pc` is `LDDW` (`opc = 0x18`),
    `tagLegacyInternalCallsGo` advances directly to `pc + 2` without inspecting or modifying
    slot `pc + 1` even if slot `pc + 1`'s low byte is `0x85` with `src = 0`! -/
theorem tagLegacyInternalCallsGo_skips_lddw (textRoOff numSlots rem' pc : Nat)
    (isRel32Slot : Array Bool) (strictOob : Bool) (buf : ByteArray) (modified : Bool)
    (hpc : pc < numSlots) (hb : textRoOff + pc * 8 + 8 ≤ buf.size)
    (hlddw : buf.get! (textRoOff + pc * 8) == 0x18) :
    tagLegacyInternalCallsGo textRoOff numSlots isRel32Slot strictOob (rem' + 2) pc buf modified =
      tagLegacyInternalCallsGo textRoOff numSlots isRel32Slot strictOob rem' (pc + 2) buf modified := by
  have hnge : ¬ (pc ≥ numSlots) := by omega
  simp only [tagLegacyInternalCallsGo, tagCallsWhere, hnge, hb, hlddw, ↓reduceIte]

def copyBytesInto (dst : ByteArray) (dstOff : Nat) (src : ByteArray) (srcOff len : Nat) : ByteArray := Id.run do
  let mut out := dst
  if dstOff + len > out.size then
    out := out ++ zeroByteArray (dstOff + len - out.size)
  return src.copySlice srcOff out dstOff len

@[inline] def shRelBase (sh : ElfShdr) : Nat :=
  if sh.shAddr != 0 then sh.shAddr.toNat else sh.shOffset

/-- Merge two runs of section headers sorted by `shRelBase` in front of the reversed `acc`; of
    equal addresses the header of `xs` comes first. `fuel` is at least `xs.length + ys.length`. -/
def mergeRoRuns : Nat → List ElfShdr → List ElfShdr → List ElfShdr → List ElfShdr
  | 0, xs, ys, acc => acc.reverseAux (xs ++ ys)
  | _ + 1, [], ys, acc => acc.reverseAux ys
  | _ + 1, x :: xs, [], acc => acc.reverseAux (x :: xs)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if shRelBase y < shRelBase x then mergeRoRuns fuel (x :: xs) ys (y :: acc)
    else mergeRoRuns fuel xs (y :: ys) (x :: acc)

/-- Merge neighbouring runs, in front of the reversed `acc`. -/
def mergeRoPairs : List (List ElfShdr) → List (List ElfShdr) → List (List ElfShdr)
  | [], acc => acc.reverse
  | [xs], acc => (xs :: acc).reverse
  | xs :: ys :: rest, acc =>
    mergeRoPairs rest (mergeRoRuns (xs.length + ys.length) xs ys [] :: acc)

/-- Merge runs until one is left; `fuel` is at least the number of runs. -/
def mergeRoAll : Nat → List (List ElfShdr) → List ElfShdr
  | _, [] => []
  | _, [xs] => xs
  | 0, xs :: ys :: rest => (xs :: ys :: rest).flatten
  | fuel + 1, xs :: ys :: rest => mergeRoAll fuel (mergeRoPairs (xs :: ys :: rest) [])

/-- Stable merge sort of the read-only sections by address. An ELF file may name 65,535 sections
    `.rodata`, so the sort must not be quadratic. Every step is structurally recursive, so that the
    kernel evaluates it, which it does not do for `Array.qsort`. -/
def sortRoSections (xs : Array ElfShdr) : Array ElfShdr :=
  (mergeRoAll xs.size (xs.toList.map ([·]))).toArray

theorem mergeRoRuns_perm (fuel : Nat) (xs ys acc : List ElfShdr) :
    (mergeRoRuns fuel xs ys acc).Perm (acc ++ (xs ++ ys)) := by
  have rev (l r : List ElfShdr) : (l.reverseAux r).Perm (l ++ r) := by
    rw [List.reverseAux_eq]; exact (List.reverse_perm l).append_right r
  induction fuel generalizing xs ys acc with
  | zero => exact rev _ _
  | succ fuel ih =>
    match xs, ys with
    | [], ys => exact rev _ _
    | x :: xs, [] => simpa [mergeRoRuns] using rev acc (x :: xs)
    | x :: xs, y :: ys =>
      unfold mergeRoRuns
      split
      · refine (ih _ _ _).trans ?_
        have h : (y :: ((x :: xs) ++ ys)).Perm ((x :: xs) ++ y :: ys) := List.perm_middle.symm
        exact List.perm_middle.symm.trans (h.append_left acc)
      · refine (ih _ _ _).trans ?_
        exact List.perm_middle.symm

theorem mergeRoPairs_perm (runs acc : List (List ElfShdr)) :
    (mergeRoPairs runs acc).flatten.Perm (acc.flatten ++ runs.flatten) := by
  have rev (l : List (List ElfShdr)) : l.reverse.flatten.Perm l.flatten :=
    (List.reverse_perm l).flatten
  match runs with
  | [] => simpa [mergeRoPairs] using rev acc
  | [xs] =>
    refine (rev (xs :: acc)).trans ?_
    simpa using (List.perm_append_comm : (xs ++ acc.flatten).Perm _)
  | xs :: ys :: rest =>
    refine (mergeRoPairs_perm rest _).trans ?_
    have h := mergeRoRuns_perm (xs.length + ys.length) xs ys []
    simp only [List.flatten_cons, List.nil_append] at h ⊢
    refine ((h.append_right acc.flatten).append_right rest.flatten).trans ?_
    refine ((List.perm_append_comm : ((xs ++ ys) ++ acc.flatten).Perm _).append_right _).trans ?_
    simp [List.append_assoc]

theorem mergeRoAll_perm (fuel : Nat) (runs : List (List ElfShdr)) :
    (mergeRoAll fuel runs).Perm runs.flatten := by
  induction fuel generalizing runs with
  | zero => match runs with
    | [] => simp [mergeRoAll]
    | [xs] => simp [mergeRoAll]
    | xs :: ys :: rest => simp [mergeRoAll]
  | succ fuel ih => match runs with
    | [] => simp [mergeRoAll]
    | [xs] => simp [mergeRoAll]
    | xs :: ys :: rest =>
      unfold mergeRoAll
      refine (ih _).trans ?_
      simpa using mergeRoPairs_perm (xs :: ys :: rest) []

/-- Sorting loses no section and adds none. -/
theorem sortRoSections_perm (xs : Array ElfShdr) :
    (sortRoSections xs).toList.Perm xs.toList := by
  have h : (xs.toList.map ([·])).flatten = xs.toList := by
    induction xs.toList with
    | nil => rfl
    | cons x l ih => simpa using ih
  simpa [sortRoSections, h] using mergeRoAll_perm xs.size (xs.toList.map ([·]))

/-- Keep the original register bytes available without retaining the whole mapped
    image across relocation. If another section overlaps the text, the loader's
    copy order matters. Save only byte 1 of each mapped slot in that case. -/
@[noinline] private def callSource (elf orig : @& ByteArray) (sections : Array ElfShdr)
    (text : ElfShdr) (textOff : Nat) : ByteArray × Option Nat := Id.run do
  let start := shRelBase text
  if sections.any (fun sh =>
      let base := shRelBase sh
      base < start + text.shSize && start < base + sh.shSize &&
        (base != start || sh.shOffset != text.shOffset)) then
    let slots := text.shSize / 8
    let mut regs := ByteArray.emptyWithCapacity slots
    for pc in [:slots] do
      regs := regs.push (orig.get! (textOff + pc * 8 + 1))
    return (regs, none)
  return (elf, some text.shOffset)

/-- The mapped image is contiguous from the lowest section address. Check
    containment before subtracting that base, including for overlapping sections. -/
@[inline] def mappedRange (sections : Array ElfShdr) (start stop addr len : Nat) : Bool :=
  (start ≤ addr && addr + len ≤ stop) || sections.any fun sh =>
    let base := shRelBase sh
    base ≤ addr && addr + len ≤ base + sh.shSize

def touchesMapped (sections : Array ElfShdr) (addr len : Nat) : Bool :=
  sections.any fun sh =>
    let base := shRelBase sh
    addr < base + sh.shSize && base < addr + len

private def rel32Marks (elf : ByteArray) (rOffBase nRel textRelBase textRelEnd numSlots : Nat) :
    ByteArray := Id.run do
  let mut marks := zeroByteArray numSlots
  for i in [0:nRel] do
    let p := rOffBase + i * 16
    if readU32LE elf (p + 8) == R_BPF_64_32 then
      let rOff := (readU64LE elf p).toNat
      if rOff ≥ textRelBase && rOff < textRelEnd && (rOff - textRelBase) % 8 == 0 then
        let pc := (rOff - textRelBase) / 8
        if h : pc < marks.size then marks := marks.set pc 1 h
  return marks

private def markView (marks : ByteArray) : Array Bool := marks.data.map (· == 1)

/-- The `.text` slots that an `R_BPF_64_32` entry of the relocation table at `rOffBase`
    (`nRel` entries of 16 bytes) targets, for a text mapped at `[textRelBase, textRelEnd)`.
    Legacy PC-relative call tagging skips these slots. -/
def rel32Slots (elf : ByteArray) (rOffBase nRel textRelBase textRelEnd numSlots : Nat) :
    Array Bool :=
  markView (rel32Marks elf rOffBase nRel textRelBase textRelEnd numSlots)

private def tagMarked (buf : ByteArray) (off size : Nat) (marks : ByteArray) (strict : Bool) :=
  tagLegacyInternalCallsWithFlag buf off size (markView marks) strict

private def tagMarkedBytes (buf : ByteArray) (off size : Nat) (marks : ByteArray) (strict : Bool) :=
  tagCallsWhere off (size / 8) (fun pc => if h : pc < marks.size then marks[pc] == 1 else false)
    strict (size / 8) 0 buf false

@[csimp] private theorem tagMarked_eq : tagMarked = tagMarkedBytes := by
  funext buf off size marks strict
  have h : (fun pc => (markView marks).getD pc false) =
      (fun pc => if h : pc < marks.size then marks[pc] == 1 else false) := by
    funext pc
    by_cases hi : pc < marks.size
    · have hm : pc < (markView marks).size := by simpa [markView] using hi
      rw [Array.getD, dite_eq_left hm, dite_eq_left hi]
      simp [markView, ByteArray.getElem_eq_getElem_data]
    · have hm : ¬ pc < (markView marks).size := by simpa [markView] using hi
      rw [Array.getD, dite_eq_right hm, dite_eq_right hi]
  unfold tagMarked tagLegacyInternalCallsWithFlag tagLegacyInternalCallsGo tagMarkedBytes
  rw [h]

private def tagMarkedText (buf marks : ByteArray) (strict : Bool) : Except String ByteArray := do
  let (out, _) ← tagMarked buf 0 buf.size marks strict
  return out

/-- Index by symbol, never by hash. The first 32 entries cover the common
    case. Higher indices force a directory of 64-entry pages, bounded by
    the number of complete Elf64_Sym entries that can fit in the file.
    Only referenced names are scanned. All UInt32 values are cacheable. -/
private structure SymbolHashes where
  first : Thunk (Array (Thunk UInt32))
  rest : Thunk (Array (Thunk (Array (Thunk UInt32))))

private def symbolHashes (n : Nat) (f : Nat → UInt32) : SymbolHashes :=
  let first := Thunk.mk fun _ =>
    Array.ofFn fun slot : Fin 32 => Thunk.mk fun _ => f slot.val
  let rest := Thunk.mk fun _ =>
    Array.ofFn fun page : Fin ((n - 32 + 63) / 64) =>
      Thunk.mk fun _ => Array.ofFn fun slot : Fin 64 =>
        Thunk.mk fun _ => f (32 + page.val * 64 + slot.val)
  ⟨first, rest⟩

/-- Both relocation loops check the complete 24-byte symbol before lookup.
    No indirect function call on a hit. -/
private def SymbolHashes.get (s : SymbolHashes) (i : Nat) : UInt32 :=
  if hi : i < s.first.get.size then s.first.get[i].get else
  let j := i - 32
  if hp : j / 64 < s.rest.get.size then
    let page := s.rest.get[j / 64].get
    if hs : j % 64 < page.size then page[j % 64].get else 0
  else 0

private theorem symbolHashes_get (n : Nat) (f : Nat → UInt32) (i : Nat) (hi : i < n) :
    (symbolHashes n f).get i = f i := by
  simp only [symbolHashes, SymbolHashes.get, Thunk.get, Array.getElem_ofFn]
  split
  · rfl
  · rename_i h
    simp only [Array.size_ofFn] at h
    split
    · split
      · apply congrArg f
        omega
      · rename_i hs
        simp only [Array.size_ofFn] at hs
        omega
    · rename_i hp
      simp only [Array.size_ofFn] at hp
      omega

private def syscallHashes (elf : ByteArray) (symOff? : Option Nat) (strRange? : Option (Nat × Nat)) :
    SymbolHashes :=
  let symBase := symOff?.getD 0
  let (strBase, strEnd) := strRange?.getD (0, 0)
  symbolHashes ((elf.size - symBase) / 24) fun i =>
    murmur3_32_cstr_slice elf strBase strEnd (readU32LE elf (symBase + i * 24)).toNat

/-- The exact guard used before both cache accesses implies agreement with
    the original slice hash, including a zero or all-ones result. -/
private theorem syscallHashes_get (elf : ByteArray) (symBase strBase strEnd i : Nat)
    (hi : symBase + i * 24 + 24 ≤ elf.size) :
    (syscallHashes elf (some symBase) (some (strBase, strEnd))).get i =
      murmur3_32_cstr_slice elf strBase strEnd (readU32LE elf (symBase + i * 24)).toNat := by
  unfold syscallHashes
  apply symbolHashes_get
  simp only [Option.getD_some]
  omega

def loadRelocatedElf.relocateSections (elf : ByteArray) (symOff? : Option Nat)
    (strRange? : Option (Nat × Nat)) (textSh : ElfShdr) (sortedRo : Array ElfShdr)
    (lowestAddr textRelBase textRelEnd rOffBase : Nat) (fuel i : Nat)
    (rodata : ByteArray) (appliedCount : Nat) : Except String (ByteArray × Nat) :=
  let hashes := syscallHashes elf symOff? strRange?
  let rec go (fuel i : Nat)
      (rodata : ByteArray) (appliedCount : Nat) :
      Except String (ByteArray × Nat) := do
    match fuel with
    | 0 => return (rodata, appliedCount)
    | k + 1 =>
      let mut rodata := rodata
      let mut appliedCount := appliedCount
      let p := rOffBase + i * 16
      let rOffset := (readU64LE elf p).toNat
      let roOff := rOffset - lowestAddr
      let rInfo := readU64LE elf (p + 8)
      let rSym := (rInfo >>> 32).toNat
      let rType := (rInfo &&& 0xFFFFFFFF).toUInt32
      if rType == R_BPF_NONE then
        pure ()
      else if rType == R_BPF_64_64 then
        let some symBase := symOff? | throw "R_BPF_64_64 without .dynsym"
        let symPos := symBase + rSym * 24
        if symPos + 24 > elf.size then
          throw "R_BPF_64_64 symbol out of bounds"
        if !mappedRange sortedRo textRelBase textRelEnd rOffset 16 then throw "R_BPF_64_64 relocation target outside mapped sections"
        let stValue := readU64LE elf (symPos + 8)
        rodata := applyReloc rodata (.bpf64_64 roOff stValue)
        appliedCount := appliedCount + 1
      else if rType == R_BPF_64_RELATIVE then
        if rOffset ≥ textRelBase && rOffset < textRelEnd then
          if !mappedRange sortedRo textRelBase textRelEnd rOffset 16 then throw "R_BPF_64_RELATIVE .text out of bounds"
          if lddwImm rodata roOff == 0 then
            throw "R_BPF_64_RELATIVE invalid virtual address 0"
          rodata := applyReloc rodata (.bpf64_relativeText roOff)
          appliedCount := appliedCount + 1
        else
          if mappedRange sortedRo textRelBase textRelEnd rOffset 8 then
            rodata := applyReloc rodata (.bpf64_relativeData roOff)
            appliedCount := appliedCount + 1
          else
            -- The runtime relocates the ELF bytes before it copies the mapped sections out
            -- of them, so a target inside the file that meets no mapped section changes
            -- nothing the program sees (mainnet programdata 81093afaaee1cbe2… has such
            -- targets). One that is past the file or straddles a section is refused.
            if rOffset + 8 > elf.size || touchesMapped sortedRo rOffset 8 then
              throw "R_BPF_64_RELATIVE data target outside mapped sections"
      else if rType == R_BPF_64_32 then
        let some symBase := symOff? | throw "R_BPF_64_32 without .dynsym"
        let some _ := strRange? | throw "R_BPF_64_32 without .dynstr"
        let symPos := symBase + rSym * 24
        if symPos + 24 > elf.size then
          throw "R_BPF_64_32 symbol out of bounds"
        if !mappedRange sortedRo textRelBase textRelEnd rOffset 8 then throw "R_BPF_64_32 relocation target outside mapped sections"
        let textBaseU64 := textRelBase.toUInt64
        if symIsFunction elf symPos then
          let stValue := readU64LE elf (symPos + 8)
          if stValue < textBaseU64 || stValue ≥ satAddU64 textBaseU64 textSh.shSize.toUInt64 then
            throw "R_BPF_64_32 function target out of .text bounds"
          if rOffset < textRelBase || rOffset ≥ textRelEnd then
            throw "R_BPF_64_32 internal call outside .text"
          let callPc : Int := ((rOffset - textRelBase) / 8 : Nat)
          let targetPc : Int := ((stValue - textBaseU64).toNat / 8 : Nat)
          if targetPc - (callPc + 1) < -2147483648 || targetPc - (callPc + 1) > 2147483647 then
            throw "R_BPF_64_32 internal call displacement exceeds 32 bits"
          let relImm : Int32 := Int32.ofInt (targetPc - (callPc + 1))
          rodata := applyReloc rodata (.bpf64_32_internal roOff relImm.toUInt32)
        else
          let hash := hashes.get rSym
          rodata := applyReloc rodata (.bpf64_32_syscall roOff hash)
        appliedCount := appliedCount + 1
      else
        throw s!"unsupported BPF relocation type {rType}"
      go k (i + 1) rodata appliedCount
  go fuel i rodata appliedCount

def loadRelocatedElf.relocateSegments (elf : ByteArray) (textVaddr : UInt64) (dynTbl : DynTable)
    (textRelBase rodataRelBase : Nat) (strRange? : Option (Nat × Nat)) (rOffBase fuel i : Nat)
    (text rodata : ByteArray) (rodataRelocated : Bool) (appliedCount : Nat) :
    Except String (ByteArray × ByteArray × Bool × Nat) :=
  let hashes := syscallHashes elf dynTbl.dtSymtab strRange?
  let rec go (fuel i : Nat)
      (text : ByteArray) (rodata : ByteArray) (rodataRelocated : Bool) (appliedCount : Nat) :
      Except String (ByteArray × ByteArray × Bool × Nat) := do
    match fuel with
    | 0 => return (text, rodata, rodataRelocated, appliedCount)
    | k + 1 =>
      let mut text := text
      let mut rodata := rodata
      let mut rodataRelocated := rodataRelocated
      let mut appliedCount := appliedCount
      let p := rOffBase + i * 16
      let rOffset := (readU64LE elf p).toNat
      let rInfo := readU64LE elf (p + 8)
      let rSym := (rInfo >>> 32).toNat
      let rType := (rInfo &&& 0xFFFFFFFF).toUInt32
      if rType == R_BPF_NONE then
        pure ()
      else if rOffset ≥ textRelBase && rOffset < textRelBase + text.size then
        let tOff := rOffset - textRelBase
        if rType == R_BPF_64_64 then
          match dynTbl.dtSymtab with
          | some symBase =>
            let symPos := symBase + rSym * 24
            if symPos + 24 > elf.size then
              throw "R_BPF_64_64 symbol out of bounds"
            text := applyReloc text (.bpf64_64 tOff (readU64LE elf (symPos + 8)))
            appliedCount := appliedCount + 1
          | none => throw "R_BPF_64_64 without DT_SYMTAB"
        else if rType == R_BPF_64_RELATIVE then
          if tOff + 16 > text.size then throw "R_BPF_64_RELATIVE .text out of bounds"
          if lddwImm text tOff == 0 then
            throw "R_BPF_64_RELATIVE invalid virtual address 0"
          text := applyReloc text (.bpf64_relativeText tOff)
          appliedCount := appliedCount + 1
        else if rType == R_BPF_64_32 then
          match dynTbl.dtSymtab, strRange? with
          | some symBase, some _ =>
            let symPos := symBase + rSym * 24
            if symPos + 24 > elf.size then
              throw "R_BPF_64_32 symbol out of bounds"
            let textBaseRaw := if textVaddr ≥ 0x100000000 then textVaddr - 0x100000000 else textVaddr
            if symIsFunction elf symPos then
              let stValue := readU64LE elf (symPos + 8)
              if !((stValue ≥ textVaddr && stValue < satAddU64 textVaddr text.size.toUInt64) ||
                   (stValue ≥ textBaseRaw && stValue < satAddU64 textBaseRaw text.size.toUInt64)) then
                throw "R_BPF_64_32 function target out of .text bounds"
              let baseV := if stValue ≥ textVaddr then textVaddr else textBaseRaw
              let callPc : Int := (tOff / 8 : Nat)
              let targetPc : Int := ((stValue - baseV).toNat / 8 : Nat)
              if targetPc - (callPc + 1) < -2147483648 || targetPc - (callPc + 1) > 2147483647 then
                throw "R_BPF_64_32 internal call displacement exceeds 32 bits"
              let relImm : Int32 := Int32.ofInt (targetPc - (callPc + 1))
              text := applyReloc text (.bpf64_32_internal tOff relImm.toUInt32)
            else
              let hash := hashes.get rSym
              text := applyReloc text (.bpf64_32_syscall tOff hash)
            appliedCount := appliedCount + 1
          | _, _ => throw "R_BPF_64_32 without DT_SYMTAB/DT_STRTAB"
        else
          throw s!"unsupported BPF relocation type {rType}"
      else if rType == R_BPF_64_RELATIVE && rOffset ≥ rodataRelBase && rOffset + 8 ≤ rodataRelBase + rodata.size then
        let rOff := rOffset - rodataRelBase
        rodata := applyReloc rodata (.bpf64_relativeData rOff)
        rodataRelocated := true
        appliedCount := appliedCount + 1
      else
        throw s!"PT_DYNAMIC relocation (type={rType}) outside mapped segments"
      go k (i + 1) text rodata rodataRelocated appliedCount
  go fuel i text rodata rodataRelocated appliedCount

/-- Parse and dynamically relocate an sBPF `v0..v3` ELF64 little-endian `.so` binary.
Handles both:
- Section-based `v0..v2` Solana ELFs (`.text`, `.rodata`, `.data.rel.ro`, `.eh_frame`,
  `.rel.dyn`, `.dynsym`, `.dynstr` with `PT_DYNAMIC` fallback), and
- Strict SIMD-0189 `v3` (and section-less) `PT_LOAD` ELFs. -/
def loadRelocatedElf (elf : @& ByteArray) : Except String RelocatedElf := do
  if elf.size < 64 then throw "ELF header < 64 bytes"
  if elf.get! 0 != 0x7f || elf.get! 1 != 0x45 || elf.get! 2 != 0x4c || elf.get! 3 != 0x46 then
    throw "bad ELF magic"
  if elf.get! 4 != 2 || elf.get! 5 != 1 then
    throw "expected ELF64 little-endian"
  let eMachine := readU16LE elf 18
  if eMachine != 247 && eMachine != 263 then
    throw s!"unsupported e_machine {eMachine}"
  let eEntry := readU64LE elf 24
  let ePhoff := (readU64LE elf 32).toNat
  let eShoff := (readU64LE elf 40).toNat
  let eFlags := readU32LE elf 48
  let ePhentsize := (readU16LE elf 54).toNat
  let ePhnum := (readU16LE elf 56).toNat
  let eShentsize := (readU16LE elf 58).toNat
  let eShnum := (readU16LE elf 60).toNat
  let eShstrndx := (readU16LE elf 62).toNat
  if eFlags > 3 then
    throw s!"unsupported sBPF e_flags {eFlags}"

  let isStrictV3 := eFlags == 3

  -- Path 1: Section-based v0..v2 ELF64 loader with full `.rel.dyn` dynamic relocation
  if !isStrictV3 && eShnum > 0 && eShoff > 0 then
    if elf.get! 7 != 0 then
      throw "unsupported ELF OSABI"
    if readU16LE elf 16 != 3 then
      throw "unsupported ELF e_type (expected ET_DYN)"
    if eShentsize < 64 || eShoff + eShnum * eShentsize > elf.size || eShstrndx ≥ eShnum then
      throw "invalid section header table"
    let shstrHdrOff := eShoff + eShstrndx * eShentsize
    let shstrType := readU32LE elf (shstrHdrOff + 4)
    let shstrOff := (readU64LE elf (shstrHdrOff + 24)).toNat
    let shstrSize := (readU64LE elf (shstrHdrOff + 32)).toNat
    if shstrType != 8 && shstrOff + shstrSize > elf.size then
      throw "section name string table out of file bounds"
    let shstrBase := shstrOff
    let shstrEnd := if shstrType != 8 then shstrOff + shstrSize else shstrOff

    let rec readSections (fuel i : Nat)
        (allShdrs : Array ElfShdr)
        (textSh? : Option ElfShdr)
        (dynsymSh? : Option ElfShdr)
        (dynstrSh? : Option ElfShdr)
        (strtabSh? : Option ElfShdr)
        (reldynSh? : Option ElfShdr)
        (roSections : Array ElfShdr) :
        Except String (Array ElfShdr × Option ElfShdr × Option ElfShdr × Option ElfShdr × Option ElfShdr × Option ElfShdr × Array ElfShdr) := do
      match fuel with
      | 0 => return (allShdrs, textSh?, dynsymSh?, dynstrSh?, strtabSh?, reldynSh?, roSections)
      | k + 1 =>
        let mut allShdrs := allShdrs
        let mut textSh? := textSh?
        let mut dynsymSh? := dynsymSh?
        let mut dynstrSh? := dynstrSh?
        let mut strtabSh? := strtabSh?
        let mut reldynSh? := reldynSh?
        let mut roSections := roSections
        let off := eShoff + i * eShentsize
        let shName := (readU32LE elf off).toNat
        let shType := readU32LE elf (off + 4)
        let shFlags := readU64LE elf (off + 8)
        let shAddr := readU64LE elf (off + 16)
        let shOffset := (readU64LE elf (off + 24)).toNat
        let shSize := (readU64LE elf (off + 32)).toNat
        let shLink := (readU32LE elf (off + 40)).toNat
        -- `SHT_NOBITS` included: the runtime's validation makes no exception for it.
        if shOffset + shSize > elf.size then
          throw s!"section {i} out of file bounds"
        let sh : ElfShdr := { shName, shType, shFlags, shAddr, shOffset, shSize, shLink }
        allShdrs := allShdrs.push sh
        let (nameStart, nameLen) := cstrSliceBounds elf shstrBase shstrEnd shName
        if writableSection elf nameStart nameLen shFlags then
          throw "writable section not supported"
        if sliceEqBytes elf nameStart nameLen secNameText then
          if textSh?.isSome then
            throw "expected exactly one .text section"
          textSh? := some sh
          roSections := roSections.push sh
        else if sliceEqBytes elf nameStart nameLen secNameRodata ||
                sliceEqBytes elf nameStart nameLen secNameDataRelRo ||
                sliceEqBytes elf nameStart nameLen secNameEhFrame then
          -- A `SHT_NOBITS` section has no file bytes: it shapes the mapped bounds with its
          -- address alone (`Elf64Shdr::file_range` is `None` in the runtime's parser).
          roSections := roSections.push (if shType == 8 then { sh with shSize := 0 } else sh)
        else if sliceEqBytes elf nameStart nameLen secNameDynsym then
          dynsymSh? := some sh
        else if sliceEqBytes elf nameStart nameLen secNameDynstr then
          dynstrSh? := some sh
        else if sliceEqBytes elf nameStart nameLen secNameStrtab then
          strtabSh? := some sh
        else if sliceEqBytes elf nameStart nameLen secNameRelDyn then
          reldynSh? := some sh
        else
          if shType == 11 && dynsymSh?.isNone then dynsymSh? := some sh
          else if shType == 9 && reldynSh?.isNone then reldynSh? := some sh
        readSections k (i + 1)
          allShdrs textSh? dynsymSh? dynstrSh? strtabSh? reldynSh? roSections
    let (allShdrs, textSh?, dynsymSh?, dynstrSh?, strtabSh?, reldynSh?, roSections) ←
      readSections eShnum 0 (Array.emptyWithCapacity eShnum) none none none none none #[]
    -- Resolve `.dynstr` via `dynsym.sh_link` or `.strtab` fallback, plus `PT_DYNAMIC` fallback
    let dynstrSh? : Option ElfShdr :=
      if dynstrSh?.isSome then dynstrSh?
      else match dynsymSh? with
        | some ds => if ds.shLink < allShdrs.size then some allShdrs[ds.shLink]! else none
        | none => none
    let dynstrSh? : Option ElfShdr := if dynstrSh?.isSome then dynstrSh? else strtabSh?

    let dynTbl := parsePtDynamic elf ePhoff ePhentsize ePhnum
    let relSlice? : Option (Nat × Nat) :=
      match reldynSh? with
      | some s => some (s.shOffset, s.shSize)
      | none =>
        match dynTbl.dtRel with
        | some off => if off + dynTbl.dtRelSz ≤ elf.size then some (off, dynTbl.dtRelSz) else none
        | none => none
    let symOff? : Option Nat :=
      match dynsymSh? with
      | some s => some s.shOffset
      | none => dynTbl.dtSymtab
    -- Hoisted O(1) `.dynstr` slice bounds `[strBase, strEnd)` inside `elf` (zero full-table copy).
    let strRange? : Option (Nat × Nat) :=
      match dynstrSh? with
      | some s => some (s.shOffset, s.shOffset + s.shSize)
      | none =>
        match dynTbl.dtStrtab with
        | some off =>
          if off + dynTbl.dtStrsz ≤ elf.size then some (off, off + dynTbl.dtStrsz)
          else none
        | none => none

    let some textSh := textSh? | throw "expected exactly one .text section"
    if textSh.shType == 8 || textSh.shSize == 0 || textSh.shSize % 8 != 0 then
      throw "invalid .text section size"

    -- Sort read-only sections by effective address and compute contiguous `[lowestAddr, highestAddr)` span
    let sortedRo := sortRoSections roSections
    let rodataFileOff := if sortedRo.isEmpty then textSh.shOffset else sortedRo[0]!.shOffset
    -- Both bounds are folded over the array the copy loop below walks, starting from `.text`.
    let lowestAddr : Nat := sortedRo.foldl (fun lo sh => min lo (shRelBase sh)) (shRelBase textSh)
    let highestAddr : Nat :=
      sortedRo.foldl (fun hi sh => max hi (shRelBase sh + sh.shSize)) (shRelBase textSh + textSh.shSize)
    let roLen := highestAddr - lowestAddr
    -- Every mapped section lies inside the file, so a larger span is a hole chosen by `sh_addr`
    -- (the runtime's `parse_ro_sections` refuses a read-only buffer longer than the file).
    if roLen > elf.size then
      throw "read-only sections span more than the file"
    let textRelBase := shRelBase textSh
    let textRelEnd := textRelBase + textSh.shSize
    let textRoOff := textRelBase - lowestAddr

    -- Build contiguous read-only image (`rodata`) containing `.text`, `.rodata`, `.data.rel.ro`, `.eh_frame`
    let orig := sortedRo.foldl (fun img sh =>
      if sh.shSize > 0 then copyBytesInto img (shRelBase sh - lowestAddr) elf sh.shOffset sh.shSize
      else img) (zeroByteArray roLen)

    -- Collect `.text` slots targeted by `R_BPF_64_32` so legacy PC-relative call tagging skips them
    let marks :=
      match relSlice? with
      | some (rOffBase, rSize) =>
        rel32Marks elf rOffBase (rSize / 16) textRelBase textRelEnd (textSh.shSize / 8)
      | none => ByteArray.empty

    let (source, sourceOff) := callSource elf orig sortedRo textSh textRoOff
    let (rodataTagged, taggedAny) ← tagMarked orig textRoOff textSh.shSize marks true

    -- Resolve and apply all `.rel.dyn` dynamic relocations via our proved `applyReloc` kernel
    let (rodata, appliedCount) ← (match relSlice? with
    | some (rOffBase, rSize) => do
      let nRel := rSize / 16
      loadRelocatedElf.relocateSections elf symOff? strRange? textSh sortedRo lowestAddr textRelBase textRelEnd rOffBase
        nRel 0 rodataTagged 0
    | none => pure (rodataTagged, 0))

    let rodataVaddr : UInt64 :=
      if lowestAddr.toUInt64 ≥ 0x100000000 then lowestAddr.toUInt64
      else satAddU64 0x100000000 lowestAddr.toUInt64
    let textVaddr : UInt64 :=
      let tb := textRelBase.toUInt64
      if tb ≥ 0x100000000 then tb
      else satAddU64 0x100000000 tb
    let entryOff : UInt64 :=
      if eEntry ≥ textVaddr then eEntry - textVaddr
      else if satAddU64 eEntry 0x100000000 ≥ textVaddr then satAddU64 eEntry 0x100000000 - textVaddr
      else 0xFFFFFFFFFFFFFFFF
    if entryOff.toNat % 8 != 0 || entryOff.toNat ≥ textSh.shSize then
      throw "entry point out of .text bounds"
    let text := rodata.extract textRoOff (textRoOff + textSh.shSize)
    -- `rodataFileOff?` is `some off` ONLY when `rodata` comes verbatim from one single
    -- un-relocated contiguous file section (not synthesized across multiple sections or patched).
    let rodataFileOff? : Option Nat :=
      if appliedCount == 0 && !taggedAny && sortedRo.size == 1 && sortedRo[0]!.shSize == roLen then
        some sortedRo[0]!.shOffset
      else
        none
    return {
      eFlags
      rodata := runtimeCallEncoding text source rodata textRoOff sourceOff
      rodataVaddr
      text
      textVaddr
      entryPc := entryOff.toNat / 8
      relocCount := appliedCount
      textFileOff := textSh.shOffset
      rodataFileOff
      rodataFileOff?
    }

  -- Path 2: Strict SIMD-0189 sBPF v3 (or section-less) PT_LOAD ELF64 loader
  if ePhentsize < 56 || ePhoff + ePhnum * ePhentsize > elf.size then
    throw "invalid program header table"
  let rec readSegments (fuel i : Nat)
      (text : ByteArray)
      (textVaddr : UInt64)
      (textPVaddr : UInt64)
      (textFileOff : Nat)
      (rodata : ByteArray)
      (rodataVaddr : UInt64)
      (rodataPVaddr : UInt64)
      (rodataFileOff : Nat)
      (roSegCount : Nat) (foundText : Bool) :
      Except String (ByteArray × UInt64 × UInt64 × Nat × ByteArray × UInt64 × UInt64 × Nat × Nat × Bool) := do
    match fuel with
    | 0 => return (text, textVaddr, textPVaddr, textFileOff, rodata, rodataVaddr, rodataPVaddr, rodataFileOff, roSegCount, foundText)
    | k + 1 =>
      let mut text := text
      let mut textVaddr := textVaddr
      let mut textPVaddr := textPVaddr
      let mut textFileOff := textFileOff
      let mut rodata := rodata
      let mut rodataVaddr := rodataVaddr
      let mut rodataPVaddr := rodataPVaddr
      let mut rodataFileOff := rodataFileOff
      let mut roSegCount := roSegCount
      let mut foundText := foundText
      let off := ePhoff + i * ePhentsize
      let pType := readU32LE elf off
      let pFlags := readU32LE elf (off + 4)
      let pOffset := (readU64LE elf (off + 8)).toNat
      let pVaddr := readU64LE elf (off + 16)
      let pFilesz := (readU64LE elf (off + 32)).toNat
      if pType == 1 then -- PT_LOAD
        if pOffset + pFilesz > elf.size then
          throw "PT_LOAD out of bounds"
        let slice := elf.extract pOffset (pOffset + pFilesz)
        if (pFlags &&& 1) != 0 then -- PF_X (executable text)
          text := slice
          textFileOff := pOffset
          textVaddr := if pVaddr < 0x100000000 then pVaddr + 0x100000000 else pVaddr
          textPVaddr := pVaddr
          foundText := true
        else if (pFlags &&& 4) != 0 then -- PF_R (rodata)
          rodata := slice
          rodataFileOff := pOffset
          rodataPVaddr := pVaddr
          rodataVaddr := pVaddr
          roSegCount := roSegCount + 1
      readSegments k (i + 1)
        text textVaddr textPVaddr textFileOff rodata rodataVaddr rodataPVaddr rodataFileOff roSegCount foundText
  let (text, textVaddr, textPVaddr, textFileOff, rodata, rodataVaddr, rodataPVaddr, rodataFileOff, roSegCount, foundText) ←
    readSegments ePhnum 0 ByteArray.empty 0x100000000 0 0 ByteArray.empty (if isStrictV3 then 0 else 0x100000000) 0 0 0 false
  if !foundText then
    throw "no executable PT_LOAD segment"

  -- Optional PT_DYNAMIC relocation + LDDW-safe legacy internal call tagging for stripped v0..v2 ELFs
  let (text, rodata, rodataRelocated, appliedCount) ←
    (if isStrictV3 then pure (text, rodata, false, 0)
    else do
      let dynTbl := parsePtDynamic elf ePhoff ePhentsize ePhnum
      let textRelBase := if textPVaddr != 0 then textPVaddr.toNat else textFileOff
      let rodataRelBase := if rodataPVaddr != 0 then rodataPVaddr.toNat else rodataFileOff
      -- The relocation table, when `DT_REL` names one that lies inside the file.
      let relTable? : Option Nat :=
        match dynTbl.dtRel with
        | some rOffBase => if rOffBase + dynTbl.dtRelSz ≤ elf.size then some rOffBase else none
        | none => none
      let nRel := dynTbl.dtRelSz / 16
      -- Mark `.text` slots targeted by `R_BPF_64_32` before tagging legacy PC-relative internal calls
      let marks :=
        match relTable? with
        | some rOffBase =>
          rel32Marks elf rOffBase nRel textRelBase (textRelBase + text.size) (text.size / 8)
        | none => ByteArray.empty

      -- Tag legacy v0..v2 PC-relative internal calls in stripped PT_LOAD binaries (LDDW-safe!).
      let text ← tagMarkedText text marks relTable?.isSome

      -- Hoist `.dynstr` bounds check OUTSIDE the relocation loop (zero per-reloc `.extract` copies).
      let strRange? : Option (Nat × Nat) :=
        match dynTbl.dtStrtab with
        | some strBase =>
          if strBase + dynTbl.dtStrsz ≤ elf.size then some (strBase, strBase + dynTbl.dtStrsz)
          else none
        | none => none
      match relTable? with
      | some rOffBase =>
        loadRelocatedElf.relocateSegments elf textVaddr dynTbl textRelBase rodataRelBase strRange? rOffBase
          nRel 0 text rodata false 0
      | none => pure (text, rodata, false, 0))

  let hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)
  -- SIMD-0189 strict v3: the executable segment is loaded at exactly `0x1_0000_0000` and `e_entry`
  -- is an absolute vaddr inside it. Section-less legacy v0..v2 images may instead carry an
  -- unrebased `e_entry` (`+ 0x1_0000_0000`). Any other `e_entry` is an explicit error, never PC 0.
  if isStrictV3 && textPVaddr != 0x100000000 then
    throw s!"invalid v3 executable PT_LOAD p_vaddr {hex textPVaddr.toNat} (must be 0x100000000)"
  let textStart := textVaddr.toNat
  let entryNat := eEntry.toNat
  if entryNat < textStart && (isStrictV3 || entryNat + 0x100000000 < textStart) then
    throw s!"invalid e_entry {hex entryNat}: below executable segment vaddr {hex textStart}"
  let entryOff : Nat :=
    if entryNat ≥ textStart then entryNat - textStart else entryNat + 0x100000000 - textStart
  -- The strict parser refuses `p_filesz % 8 ≠ 0`; a section-less legacy image is held to the
  -- same slot alignment `.text` has on the section path.
  if text.size % 8 != 0 then
    throw "executable segment size is not a multiple of 8"
  if entryOff % 8 != 0 || entryOff ≥ text.size then
    throw "entry point out of .text bounds"
  let rodataFileOff? : Option Nat :=
    if roSegCount == 1 && !rodataRelocated then some rodataFileOff else none
  return {
    eFlags
    rodata
    rodataVaddr
    text
    textVaddr
    entryPc := entryOff / 8
    relocCount := appliedCount
    textFileOff
    rodataFileOff
    rodataFileOff?
  }

end Trjitt.ElfReloc
