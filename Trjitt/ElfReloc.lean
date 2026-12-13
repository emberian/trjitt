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
     * `R_BPF_64_32` (`type = 10`): resolves `call` targets — defined symbols in `.text`
       become PC-relative internal `call`s (`src = 1`, `imm = target_pc - (call_pc + 1)`),
       while undefined external symbols receive `src = 0` and `imm = murmur3_32 symName`.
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

/-- Pure structurally recursive Murmur3-32 over a byte list (`seed := 0` matches Solana `ebpf::hash_symbol_name`). -/
def murmur3_32_list (bs : List UInt8) (seed : UInt32 := 0) : UInt32 :=
  let c1 : UInt32 := 0xcc9e2d51
  let c2 : UInt32 := 0x1b873593
  let rec go (h : UInt32) : List UInt8 → UInt32
    | b0 :: b1 :: b2 :: b3 :: rest =>
      let k0 : UInt32 :=
        b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
      let k1 := rotl32 (k0 * c1) 15 * c2
      let h1 := rotl32 (h ^^^ k1) 13 * 5 + 0xe6546b64
      go h1 rest
    | [b0, b1, b2] =>
      let k0 : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16)
      h ^^^ (rotl32 (k0 * c1) 15 * c2)
    | [b0, b1] =>
      let k0 : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8)
      h ^^^ (rotl32 (k0 * c1) 15 * c2)
    | [b0] =>
      let k0 : UInt32 := b0.toUInt32
      h ^^^ (rotl32 (k0 * c1) 15 * c2)
    | [] => h
  let h := go seed bs
  let h := h ^^^ bs.length.toUInt32
  let h := h ^^^ (h >>> 16)
  let h := h * 0x85ebca6b
  let h := h ^^^ (h >>> 13)
  let h := h * 0xc2b2ae35
  h ^^^ (h >>> 16)

/-- Pure total Solana Murmur3-32 hash over a `ByteArray` (`seed := 0`). -/
def murmur3_32 (data : ByteArray) (seed : UInt32 := 0) : UInt32 :=
  murmur3_32_list data.data.toList seed

/-- Pure total Solana Murmur3-32 hash of an ASCII/UTF-8 symbol name (`seed := 0`). -/
def murmur3_32_str (name : String) (seed : UInt32 := 0) : UInt32 :=
  murmur3_32_list name.toUTF8.data.toList seed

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

/-- Saturating addition on `UInt64` (never wraps past `UInt64.size - 1`). -/
@[inline] def satAddU64 (a b : UInt64) : UInt64 :=
  if a.toNat + b.toNat < UInt64.size then a + b else 0xFFFFFFFFFFFFFFFF

/-- Pure, total, size-preserving in-place relocation application on a contiguous ELF buffer. -/
def applyReloc (buf : ByteArray) (p : RelocPatch) : ByteArray :=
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
      let refdLo := (readU32LE buf (roOff + 4)).toUInt64
      let addr := satAddU64 0x100000000 refdLo
      writeU64LE buf roOff addr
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

/-! ## 4. Full Solana ELF64 `.so` Loader (`.rel.dyn`/`.dynsym`/`.dynstr` + `PT_DYNAMIC`) -/

/-- Parsed and dynamically relocated ELF64 sBPF image returned to `Trjitt.Sbpf.parseElf`. -/
structure RelocatedElf where
  eFlags      : UInt32
  rodata      : ByteArray
  rodataVaddr : UInt64
  text        : ByteArray
  textVaddr   : UInt64
  entryPc     : Nat
  relocCount  : Nat := 0
  deriving Inhabited

private structure ElfShdr where
  shName   : Nat
  shType   : UInt32
  shFlags  : UInt64
  shAddr   : UInt64
  shOffset : Nat
  shSize   : Nat
  shLink   : Nat
  deriving Inhabited

private def readCStrBytes (buf : ByteArray) (off : Nat) : ByteArray := Id.run do
  if off ≥ buf.size then return ByteArray.empty
  let mut i := off
  while i < buf.size && buf.get! i != 0 do
    i := i + 1
  return buf.extract off i

private def bytesEqAscii (b : ByteArray) (s : String) : Bool :=
  b == s.toUTF8

private structure DynTable where
  dtRel    : Option Nat := none
  dtRelSz  : Nat := 0
  dtSymtab : Option Nat := none
  dtStrtab : Option Nat := none
  dtStrsz  : Nat := 0
  deriving Inhabited

private def parsePtDynamic (elf : ByteArray) (ePhoff ePhentsize ePhnum : Nat) : DynTable := Id.run do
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

/-- Tag legacy v0..v2 non-relocated internal PC-relative calls (`opc = 0x85, src = 0, imm ≠ -1`)
with `src = 1` so `Sbpf.decodeAt` decodes them cleanly as `.callImm`. `isRel32Slot[pc]` marks the
slots patched by an `R_BPF_64_32` relocation (O(1) per-slot lookup, linear overall). -/
private def tagLegacyInternalCalls (buf : ByteArray) (textRoOff textSize : Nat)
    (isRel32Slot : Array Bool) : Except String ByteArray := do
  let numSlots := textSize / 8
  let mut out := buf
  let mut pc := 0
  while pc < numSlots do
    let relOff := pc * 8
    let pos := textRoOff + relOff
    if pos + 8 ≤ out.size then
      let opc := out.get! pos
      let regs := out.get! (pos + 1)
      let src := (regs >>> 4) &&& 0x0F
      if opc == 0x85 && src == 0 then
        let imm := readU32LE out (pos + 4)
        if imm != 0xFFFFFFFF && !isRel32Slot.getD pc false then
          let immS : Int32 := Int32.ofUInt32 imm
          let tgt : Int := (pc : Int) + 1 + immS.toInt
          if tgt < 0 || tgt ≥ numSlots then
            throw s!"internal call out of bounds at pc={pc} -> target={tgt}"
          out := out.set! (pos + 1) (regs ||| 0x10)
    pc := pc + 1
  return out

private def copyBytesInto (dst : ByteArray) (dstOff : Nat) (src : ByteArray) (srcOff len : Nat) : ByteArray := Id.run do
  let mut out := dst
  if dstOff + len > out.size then
    out := out ++ ByteArray.mk (Array.replicate (dstOff + len - out.size) 0)
  return src.copySlice srcOff out dstOff len

/-- Parse and dynamically relocate an sBPF `v0..v3` ELF64 little-endian `.so` binary.
Handles both:
- Section-based `v0..v2` Solana ELFs (`.text`, `.rodata`, `.data.rel.ro`, `.eh_frame`,
  `.rel.dyn`, `.dynsym`, `.dynstr` with `PT_DYNAMIC` fallback), and
- Strict SIMD-0189 `v3` (and section-less) `PT_LOAD` ELFs. -/
def loadRelocatedElf (elf : ByteArray) : Except String RelocatedElf := do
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
    if eShentsize < 64 || eShoff + eShnum * eShentsize > elf.size || eShstrndx ≥ eShnum then
      throw "invalid section header table"
    let shstrHdrOff := eShoff + eShstrndx * eShentsize
    let shstrType := readU32LE elf (shstrHdrOff + 4)
    let shstrOff := (readU64LE elf (shstrHdrOff + 24)).toNat
    let shstrSize := (readU64LE elf (shstrHdrOff + 32)).toNat
    if shstrType != 8 && shstrOff + shstrSize > elf.size then
      throw "section name string table out of file bounds"
    let shstrBytes :=
      if shstrType != 8 then elf.extract shstrOff (shstrOff + shstrSize)
      else ByteArray.empty

    let mut allShdrs : Array ElfShdr := Array.emptyWithCapacity eShnum
    let mut textSh? : Option ElfShdr := none
    let mut dynsymSh? : Option ElfShdr := none
    let mut dynstrSh? : Option ElfShdr := none
    let mut strtabSh? : Option ElfShdr := none
    let mut reldynSh? : Option ElfShdr := none
    let mut roSections : Array ElfShdr := #[]

    for i in [0:eShnum] do
      let off := eShoff + i * eShentsize
      let shName := (readU32LE elf off).toNat
      let shType := readU32LE elf (off + 4)
      let shFlags := readU64LE elf (off + 8)
      let shAddr := readU64LE elf (off + 16)
      let shOffset := (readU64LE elf (off + 24)).toNat
      let shSize := (readU64LE elf (off + 32)).toNat
      let shLink := (readU32LE elf (off + 40)).toNat
      if shType != 8 && shOffset + shSize > elf.size then
        throw s!"section {i} out of file bounds"
      let sh : ElfShdr := { shName, shType, shFlags, shAddr, shOffset, shSize, shLink }
      allShdrs := allShdrs.push sh
      let name := readCStrBytes shstrBytes shName
      if bytesEqAscii name ".text" then
        textSh? := some sh
        roSections := roSections.push sh
      else if bytesEqAscii name ".rodata" || bytesEqAscii name ".data.rel.ro" || bytesEqAscii name ".eh_frame" then
        roSections := roSections.push sh
      else if bytesEqAscii name ".dynsym" then
        dynsymSh? := some sh
      else if bytesEqAscii name ".dynstr" then
        dynstrSh? := some sh
      else if bytesEqAscii name ".strtab" then
        strtabSh? := some sh
      else if bytesEqAscii name ".rel.dyn" then
        reldynSh? := some sh
      else
        if shType == 11 && dynsymSh?.isNone then dynsymSh? := some sh
        else if shType == 9 && reldynSh?.isNone then reldynSh? := some sh

    -- Resolve `.dynstr` via `dynsym.sh_link` or `.strtab` fallback, plus `PT_DYNAMIC` fallback
    if dynstrSh?.isNone then
      match dynsymSh? with
      | some ds =>
        if ds.shLink < allShdrs.size then
          dynstrSh? := some allShdrs[ds.shLink]!
      | none => pure ()
    if dynstrSh?.isNone then
      dynstrSh? := strtabSh?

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
    let strBytes? : Option ByteArray :=
      match dynstrSh? with
      | some s => some (elf.extract s.shOffset (s.shOffset + s.shSize))
      | none =>
        match dynTbl.dtStrtab with
        | some off =>
          if off + dynTbl.dtStrsz ≤ elf.size then some (elf.extract off (off + dynTbl.dtStrsz))
          else none
        | none => none

    let some textSh := textSh? | throw "missing .text section"
    if textSh.shSize == 0 || textSh.shSize % 8 != 0 then
      throw "invalid .text section size"

    -- Sort read-only sections by `shAddr` and compute contiguous `[lowestAddr, highestAddr)` span
    let sortedRo := roSections.qsort fun a b => a.shAddr < b.shAddr
    let mut lowestAddr : Nat := textSh.shAddr.toNat
    let mut highestAddr : Nat := textSh.shAddr.toNat + textSh.shSize
    for sh in sortedRo do
      let a := sh.shAddr.toNat
      if a < lowestAddr then lowestAddr := a
      if a + sh.shSize > highestAddr then highestAddr := a + sh.shSize
    let roLen := highestAddr - lowestAddr
    let textOff := textSh.shOffset
    let textEnd := textOff + textSh.shSize
    let textRoOff := textSh.shAddr.toNat - lowestAddr

    -- Build contiguous read-only image (`rodata`) containing `.text`, `.rodata`, `.data.rel.ro`, `.eh_frame`
    let mut rodata := ByteArray.mk (Array.replicate roLen 0)
    for sh in sortedRo do
      if sh.shSize > 0 then
        let dst := sh.shAddr.toNat - lowestAddr
        rodata := copyBytesInto rodata dst elf sh.shOffset sh.shSize

    -- Collect `.text` offsets targeted by `R_BPF_64_32` so legacy PC-relative call tagging skips them
    let mut isRel32Slot : Array Bool := Array.replicate (textSh.shSize / 8) false
    match relSlice? with
    | some (rOffBase, rSize) =>
      let nRel := rSize / 16
      for i in [0:nRel] do
        let p := rOffBase + i * 16
        let rInfo := readU64LE elf (p + 8)
        if (rInfo &&& 0xFFFFFFFF).toUInt32 == R_BPF_64_32 then
          let rOff := (readU64LE elf p).toNat
          if rOff ≥ textOff && rOff < textEnd then
            if (rOff - textOff) % 8 == 0 then
              isRel32Slot := isRel32Slot.set! ((rOff - textOff) / 8) true
    | none => pure ()

    rodata ← tagLegacyInternalCalls rodata textRoOff textSh.shSize isRel32Slot

    -- Map an ELF file offset (or section-relative vaddr) to its byte offset inside `rodata`
    let mapFileOffToRo (rOffset len : Nat) : Option Nat := Id.run do
      if rOffset ≥ textOff && rOffset + len ≤ textEnd then
        return some (textRoOff + (rOffset - textOff))
      for sh in sortedRo do
        if rOffset ≥ sh.shOffset && rOffset + len ≤ sh.shOffset + sh.shSize then
          return some ((sh.shAddr.toNat - lowestAddr) + (rOffset - sh.shOffset))
      return none

    -- Resolve and apply all `.rel.dyn` dynamic relocations via our proved `applyReloc` kernel
    let mut appliedCount : Nat := 0
    match relSlice? with
    | some (rOffBase, rSize) =>
      let nRel := rSize / 16
      for i in [0:nRel] do
        let p := rOffBase + i * 16
        let rOffset := (readU64LE elf p).toNat
        let rInfo := readU64LE elf (p + 8)
        let rSym := (rInfo >>> 32).toNat
        let rType := (rInfo &&& 0xFFFFFFFF).toUInt32
        if rType == R_BPF_NONE then
          pure ()
        else if rType == R_BPF_64_64 then
          let some symBase := symOff? | throw "R_BPF_64_64 without .dynsym"
          let symPos := symBase + rSym * 24
          if symPos + 24 > elf.size || rOffset + 16 > elf.size then
            throw "R_BPF_64_64 out of bounds"
          match mapFileOffToRo rOffset 16 with
          | some roOff =>
            let stValue := readU64LE elf (symPos + 8)
            rodata := applyReloc rodata (.bpf64_64 roOff stValue)
            appliedCount := appliedCount + 1
          | none => pure ()
        else if rType == R_BPF_64_RELATIVE then
          if rOffset ≥ textOff && rOffset < textEnd then
            if rOffset + 16 > elf.size then
              throw "R_BPF_64_RELATIVE .text out of bounds"
            match mapFileOffToRo rOffset 16 with
            | some roOff =>
              rodata := applyReloc rodata (.bpf64_relativeText roOff)
              appliedCount := appliedCount + 1
            | none => pure ()
          else
            if rOffset + 8 > elf.size then
              throw "R_BPF_64_RELATIVE data out of bounds"
            match mapFileOffToRo rOffset 8 with
            | some roOff =>
              rodata := applyReloc rodata (.bpf64_relativeData roOff)
              appliedCount := appliedCount + 1
            | none => pure ()
        else if rType == R_BPF_64_32 then
          let some symBase := symOff? | throw "R_BPF_64_32 without .dynsym"
          let some dstr := strBytes? | throw "R_BPF_64_32 without .dynstr"
          let symPos := symBase + rSym * 24
          if symPos + 24 > elf.size || rOffset + 8 > elf.size then
            throw "R_BPF_64_32 out of bounds"
          let stName := (readU32LE elf symPos).toNat
          let stShndx := readU16LE elf (symPos + 6)
          let stValue := readU64LE elf (symPos + 8)
          match mapFileOffToRo rOffset 8 with
          | some roOff =>
            let isInternal :=
              stShndx != 0 &&
              stValue ≥ textSh.shAddr &&
              stValue < satAddU64 textSh.shAddr textSh.shSize.toUInt64
            if isInternal then
              if rOffset < textOff || rOffset ≥ textEnd then
                throw "R_BPF_64_32 internal call outside .text"
              let callPc : Int := ((rOffset - textOff) / 8 : Nat)
              let targetPc : Int := ((stValue - textSh.shAddr).toNat / 8 : Nat)
              let relImm : Int32 := Int32.ofInt (targetPc - (callPc + 1))
              rodata := applyReloc rodata (.bpf64_32_internal roOff relImm.toUInt32)
            else
              let symName := readCStrBytes dstr stName
              let hash := murmur3_32 symName
              rodata := applyReloc rodata (.bpf64_32_syscall roOff hash)
            appliedCount := appliedCount + 1
          | none => pure ()
        else
          throw s!"unsupported BPF relocation type {rType}"
    | none => pure ()

    let rodataVaddr : UInt64 :=
      if lowestAddr.toUInt64 ≥ 0x100000000 then lowestAddr.toUInt64
      else satAddU64 0x100000000 lowestAddr.toUInt64
    let textVaddr : UInt64 :=
      if textSh.shAddr ≥ 0x100000000 then textSh.shAddr
      else satAddU64 0x100000000 textSh.shAddr
    let entryOff : UInt64 :=
      if eEntry ≥ textVaddr then eEntry - textVaddr
      else if satAddU64 eEntry 0x100000000 ≥ textVaddr then satAddU64 eEntry 0x100000000 - textVaddr
      else 0xFFFFFFFFFFFFFFFF
    if entryOff.toNat % 8 != 0 || entryOff.toNat ≥ textSh.shSize then
      throw "entry point out of .text bounds"
    let text := rodata.extract textRoOff (textRoOff + textSh.shSize)
    return {
      eFlags
      rodata
      rodataVaddr
      text
      textVaddr
      entryPc := entryOff.toNat / 8
      relocCount := appliedCount
    }

  -- Path 2: Strict SIMD-0189 sBPF v3 (or section-less) PT_LOAD ELF64 loader
  if ePhentsize < 56 || ePhoff + ePhnum * ePhentsize > elf.size then
    throw "invalid program header table"
  let mut text : ByteArray := ByteArray.empty
  let mut textVaddr : UInt64 := 0x100000000
  let mut textPVaddr : UInt64 := 0
  let mut textFileOff : Nat := 0
  let mut rodata : ByteArray := ByteArray.empty
  let mut rodataVaddr : UInt64 := if isStrictV3 then 0 else 0x100000000
  let mut foundText := false
  for i in [0:ePhnum] do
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
        rodataVaddr := pVaddr
  if !foundText then
    throw "no executable PT_LOAD segment"

  -- Optional PT_DYNAMIC relocation pass for stripped v0..v2 section-less ELFs
  let mut appliedCount : Nat := 0
  if !isStrictV3 then
    let dynTbl := parsePtDynamic elf ePhoff ePhentsize ePhnum
    match dynTbl.dtRel with
    | some rOffBase =>
      if rOffBase + dynTbl.dtRelSz ≤ elf.size then
        let nRel := dynTbl.dtRelSz / 16
        for i in [0:nRel] do
          let p := rOffBase + i * 16
          let rOffset := (readU64LE elf p).toNat
          let rInfo := readU64LE elf (p + 8)
          let rSym := (rInfo >>> 32).toNat
          let rType := (rInfo &&& 0xFFFFFFFF).toUInt32
          if rOffset ≥ textFileOff && rOffset < textFileOff + text.size then
            let tOff := rOffset - textFileOff
            if rType == R_BPF_64_64 then
              match dynTbl.dtSymtab with
              | some symBase =>
                let symPos := symBase + rSym * 24
                if symPos + 24 ≤ elf.size then
                  text := applyReloc text (.bpf64_64 tOff (readU64LE elf (symPos + 8)))
                  appliedCount := appliedCount + 1
              | none => throw "R_BPF_64_64 without DT_SYMTAB"
            else if rType == R_BPF_64_RELATIVE then
              text := applyReloc text (.bpf64_relativeText tOff)
              appliedCount := appliedCount + 1
            else if rType == R_BPF_64_32 then
              match dynTbl.dtSymtab, dynTbl.dtStrtab with
              | some symBase, some strBase =>
                let symPos := symBase + rSym * 24
                if symPos + 24 ≤ elf.size && strBase + dynTbl.dtStrsz ≤ elf.size then
                  let stName := (readU32LE elf symPos).toNat
                  let stShndx := readU16LE elf (symPos + 6)
                  let stValue := readU64LE elf (symPos + 8)
                  let textBaseRaw := if textVaddr ≥ 0x100000000 then textVaddr - 0x100000000 else textVaddr
                  let isInternal :=
                    stShndx != 0 &&
                    ((stValue ≥ textVaddr && stValue < satAddU64 textVaddr text.size.toUInt64) ||
                     (stValue ≥ textBaseRaw && stValue < satAddU64 textBaseRaw text.size.toUInt64))
                  if isInternal then
                    let baseV := if stValue ≥ textVaddr then textVaddr else textBaseRaw
                    let callPc : Int := (tOff / 8 : Nat)
                    let targetPc : Int := ((stValue - baseV).toNat / 8 : Nat)
                    let relImm : Int32 := Int32.ofInt (targetPc - (callPc + 1))
                    text := applyReloc text (.bpf64_32_internal tOff relImm.toUInt32)
                  else
                    let dstr := elf.extract strBase (strBase + dynTbl.dtStrsz)
                    let symName := readCStrBytes dstr stName
                    text := applyReloc text (.bpf64_32_syscall tOff (murmur3_32 symName))
                  appliedCount := appliedCount + 1
              | _, _ => throw "R_BPF_64_32 without DT_SYMTAB/DT_STRTAB"
    | none => pure ()

  let hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)
  -- SIMD-0189 strict v3: the executable segment is loaded at exactly `0x1_0000_0000` and `e_entry`
  -- is an absolute vaddr inside it. Section-less legacy v0..v2 images may instead carry an
  -- unrebased `e_entry` (`+ 0x1_0000_0000`). Any other `e_entry` is an explicit error, never PC 0.
  if isStrictV3 && textPVaddr != 0x100000000 then
    throw s!"invalid v3 executable PT_LOAD p_vaddr {hex textPVaddr.toNat} (must be 0x100000000)"
  let textStart := textVaddr.toNat
  let entryNat := eEntry.toNat
  let entryOff? : Option Nat :=
    if entryNat ≥ textStart then some (entryNat - textStart)
    else if !isStrictV3 && entryNat + 0x100000000 ≥ textStart then some (entryNat + 0x100000000 - textStart)
    else none
  let some entryOff := entryOff?
    | throw s!"invalid e_entry {hex entryNat}: below executable segment vaddr {hex textStart}"
  if entryOff % 8 != 0 || entryOff ≥ text.size then
    throw "entry point out of .text bounds"
  return {
    eFlags
    rodata
    rodataVaddr
    text
    textVaddr
    entryPc := entryOff / 8
    relocCount := appliedCount
  }

end Trjitt.ElfReloc
