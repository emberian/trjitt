import Trjitt.AxiomGate
import Trjitt.FastByteSlab
import Trjitt.ArenaSlabs
import Trjitt.Sbpf
import Trjitt.Tactics.FrameSpec
import Trjitt.Emit.X64Encoder
import Trjitt.Emit.Arm64Encoder
import Trjitt.Backend.ColdOp
import Trjitt.Backend.MachPlan

/-!
# Backward (`mcp` ↓) Single-Pass Assembler Engine, Unified `pc`-Indexed `ColdOp64` Table, & Return-Address `TrapSiteTable` (`Trjitt.Backend.BackwardBuf`)

Replaces forward 2-pass `rel8`/`rel32` branch relaxation, ARM64 `±1 MiB` island veneers,
duplicate `coldRawPool` slices, quadratic `O(B^2)` `callx` mid-block native clones, and
per-site executable `faultStubs` with a single-pass bottom-up architecture modeled on
LuaJIT's `lj_asm.c` (`mcp` decrementing from high addresses downward):

1. **Bottom-Up `BackwardBuf` (`mcp` ↓) & Suffix-Offset Discipline (`offFromEnd := cap - pos`):**
   - Pre-sized `RC=1` `ByteArray` slab (`buf.size = cap`, `mcp ≤ cap`, growing safely via
     `ensureSpace` while preserving every active suffix offset `offFromEnd = cap - pos`).
   - Cold tables, `.pc_table`, shared runtime helpers, and cold dispatchers are emitted FIRST
     at high addresses (small `offFromEnd`), followed by RPO basic blocks walked backward
     (`N - 1` down to `0`).
   - Bound targets are stored in an unboxed `ArenaSlabs.IVarSlab` (`0xFFFFFFFF = ⊥ → Some offFromEnd`).
   - **1.0-Pass Optimal Forward Branches (x86-64 & ARM64, ZERO fixups, ZERO pass-2 copy):**
     * On x86-64: `disp = curAfterFromEnd - tgtFromEnd` is independent of the branch's own
       length! Emits 2-byte `0xEB disp8` / `(0x70+cc) disp8` when `disp ∈ [-128, 127]`, else
       5B/6B `rel32` immediately with exact `Int32.ofInt disp`.
     * On ARM64: `wordDelta = (curAfterFromEnd + 4 - tgtFromEnd) / 4` is identical for 4B
       `B.cond`/`CBZ`/`CBNZ` (`imm19`, `±1 MiB`) and the `B imm26` word of 8B
       `B.!cond +2; B imm26` (`±128 MiB`), eliminating veneer islands completely.
   - **Zero-Shift Loop Back-Edges (`tgt` unresolved at emit time):**
     * Supports static `slotUpperBound ≤ 127` 2-byte `rel8` reservation (patched 1 byte in
       place via `baSetU8`), general `rel32` (`baWriteU32LE`), and ARM64 `B`/`BL`/`B.cond`/
       `CBZ`/`CBNZ` in-place word patching when `bindTargetHere tgt` fires — zero byte shifting.
   - **Final copy (`finalizeBackwardBuf`):** one pre-sized suffix copy (`O(codeSize)`
     `memcpy`), with universal pure-kernel theorems `BackwardSuffixInv`, `forwardJmp_disp_exact`,
     `forwardJcc_disp_exact`, `arm64ForwardBcond_exact`, and `backEdgePatch_disp_exact`.

2. **Unified Canonical `pc`-Indexed `ColdOp64` Table + `UnifiedColdEntry` + `TrapSiteTable`:**
   - `buildCanonicalColdTable`: emits ONE flat `8 * numSlots`-byte `ColdOp64` array indexed
     directly by `8 * guestPc` (`LDDW` occupies slots `pc` and `pc + 1`, matching `2 * 8 = 16`
     bytes), with proved `canonicalColdTable_size` and `readColdWordAt_pc_exact`.
   - `UnifiedColdEntry`: compact 12-byte `(startPc, endPc, cuRefund, mode, flags)` descriptor
     covering `ColdOoc`, `ColdDeopt`, and `callx` `coldMidBlock` in strictly `O(N)` space
     (`0` `O(B^2)` native tail clones, `0` duplicate `coldRawPool` slices).
   - `TrapSiteTable`: sorted 8-byte-per-entry `(retOffFromEnd, packedPcCuKind)` data-only table
     replacing executable `faultStubs`, with verified `O(log N)` binary search `lookupTrapSite_exact`.

Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO custom `axiom`,
ZERO `bv_decide`, ZERO `native_decide`, ZERO `Array (Option _)`.
-/

namespace Trjitt.Backend.BackwardBuf

open Trjitt.FastByteSlab
open Trjitt.ArenaSlabs
open Trjitt.Sbpf
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.Arm64Encoder
open Trjitt.Backend
open Trjitt.Backend.ColdOp

/-! ## 1. `baSetU8`, `ByteArray.copySlice`, & Bit-Exact Encoding Lemmas -/

/-- In-place 1-byte write (`RC=1` via `ByteArray.set!`), guarding bounds identically to `baWriteU*LE`. -/
@[inline] def baSetU8 (b : ByteArray) (off : Nat) (v : UInt8) : ByteArray :=
  if off < b.size then b.set! off v else b

@[simp] theorem baSetU8_size (b : ByteArray) (off : Nat) (v : UInt8) :
    (baSetU8 b off v).size = b.size := by
  unfold baSetU8
  split <;> simp [ByteArray.size_set!]

theorem baSetU8_get!_self (b : ByteArray) (off : Nat) (v : UInt8) (h : off < b.size) :
    (baSetU8 b off v).get! off = v := by
  unfold baSetU8
  simp only [h, ↓reduceIte]
  change (b.data.setIfInBounds off v)[off]! = v
  simp [Array.setIfInBounds, h]

theorem baSetU8_get!_ne (b : ByteArray) (off j : Nat) (v : UInt8) (hne : off ≠ j) :
    (baSetU8 b off v).get! j = b.get! j := by
  unfold baSetU8
  split
  · rename_i h
    change (b.data.setIfInBounds off v)[j]! = b.data[j]!
    by_cases hj : j < b.size
    · simp [Array.setIfInBounds, h, hj, hne]
    · have hsz : (b.data.setIfInBounds off v).size = b.data.size := Array.size_setIfInBounds
      have hj' : ¬ j < (b.data.setIfInBounds off v).size := by rw [hsz]; exact hj
      rw [getElem!_neg _ j hj', getElem!_neg _ j hj]
  · rfl

theorem copySlice_inPlace_size (src dest : ByteArray) (srcOff destOff len : Nat) (exact : Bool)
    (hsrc : srcOff + len ≤ src.size) (hdst : destOff + len ≤ dest.size) :
    (src.copySlice srcOff dest destOff len exact).size = dest.size := by
  unfold ByteArray.copySlice
  change (dest.data.extract 0 destOff ++ src.data.extract srcOff (srcOff + len) ++
          dest.data.extract (destOff + min len (src.data.size - srcOff))).size = dest.data.size
  have hsd : srcOff + len ≤ src.data.size := hsrc
  have hdd : destOff + len ≤ dest.data.size := hdst
  have hmin : min len (src.data.size - srcOff) = len := by omega
  rw [hmin]
  simp only [Array.size_append, Array.size_extract]
  omega

theorem copySlice_inPlace_get!_left (src dest : ByteArray) (srcOff destOff len j : Nat) (exact : Bool)
    (hsrc : srcOff + len ≤ src.size) (hdst : destOff + len ≤ dest.size) (hj : j < destOff) :
    (src.copySlice srcOff dest destOff len exact).get! j = dest.get! j := by
  unfold ByteArray.copySlice
  have hsd : srcOff + len ≤ src.data.size := hsrc
  have hdd : destOff + len ≤ dest.data.size := hdst
  have hmin : min len (src.data.size - srcOff) = len := by omega
  change (dest.data.extract 0 destOff ++ src.data.extract srcOff (srcOff + len) ++
          dest.data.extract (destOff + min len (src.data.size - srcOff)))[j]! = dest.data[j]!
  rw [hmin]
  have h1 : j < (dest.data.extract 0 destOff).size := by simp only [Array.size_extract]; omega
  have h12 : j < (dest.data.extract 0 destOff ++ src.data.extract srcOff (srcOff + len)).size := by
    simp only [Array.size_append]; omega
  have hall : j < (dest.data.extract 0 destOff ++ src.data.extract srcOff (srcOff + len) ++
      dest.data.extract (destOff + len)).size := by
    simp only [Array.size_append]; omega
  rw [getElem!_pos _ j hall, getElem!_pos dest.data j (by omega),
      Array.getElem_append_left h12, Array.getElem_append_left h1, Array.getElem_extract]
  simp

theorem copySlice_inPlace_get!_mid (src dest : ByteArray) (srcOff destOff len i : Nat) (exact : Bool)
    (hsrc : srcOff + len ≤ src.size) (hdst : destOff + len ≤ dest.size) (hi : i < len) :
    (src.copySlice srcOff dest destOff len exact).get! (destOff + i) = src.get! (srcOff + i) := by
  unfold ByteArray.copySlice
  have hsd : srcOff + len ≤ src.data.size := hsrc
  have hdd : destOff + len ≤ dest.data.size := hdst
  have hmin : min len (src.data.size - srcOff) = len := by omega
  change (dest.data.extract 0 destOff ++ src.data.extract srcOff (srcOff + len) ++
          dest.data.extract (destOff + min len (src.data.size - srcOff)))[destOff + i]! =
          src.data[srcOff + i]!
  rw [hmin]
  have hsz1 : (dest.data.extract 0 destOff).size = destOff := by simp only [Array.size_extract]; omega
  have hsz2 : (src.data.extract srcOff (srcOff + len)).size = len := by simp only [Array.size_extract]; omega
  have h12 : destOff + i < (dest.data.extract 0 destOff ++ src.data.extract srcOff (srcOff + len)).size := by
    simp only [Array.size_append, hsz1, hsz2]; omega
  have hall : destOff + i < (dest.data.extract 0 destOff ++ src.data.extract srcOff (srcOff + len) ++
      dest.data.extract (destOff + len)).size := by
    simp only [Array.size_append]; omega
  rw [getElem!_pos _ (destOff + i) hall, getElem!_pos src.data (srcOff + i) (by omega),
      Array.getElem_append_left h12, Array.getElem_append_right (by rw [hsz1]; omega)]
  simp only [hsz1, Nat.add_sub_cancel_left, Array.getElem_extract]

theorem copySlice_inPlace_get!_right (src dest : ByteArray) (srcOff destOff len j : Nat) (exact : Bool)
    (hsrc : srcOff + len ≤ src.size) (hdst : destOff + len ≤ dest.size)
    (hjlo : destOff + len ≤ j) (hjhi : j < dest.size) :
    (src.copySlice srcOff dest destOff len exact).get! j = dest.get! j := by
  unfold ByteArray.copySlice
  have hsd : srcOff + len ≤ src.data.size := hsrc
  have hdd : destOff + len ≤ dest.data.size := hdst
  have hmin : min len (src.data.size - srcOff) = len := by omega
  change (dest.data.extract 0 destOff ++ src.data.extract srcOff (srcOff + len) ++
          dest.data.extract (destOff + min len (src.data.size - srcOff)))[j]! = dest.data[j]!
  rw [hmin]
  have hsz1 : (dest.data.extract 0 destOff).size = destOff := by simp only [Array.size_extract]; omega
  have hsz2 : (src.data.extract srcOff (srcOff + len)).size = len := by simp only [Array.size_extract]; omega
  have hsz12 : (dest.data.extract 0 destOff ++ src.data.extract srcOff (srcOff + len)).size = destOff + len := by
    simp only [Array.size_append, hsz1, hsz2]
  have hjhiD : j < dest.data.size := hjhi
  have hall : j < (dest.data.extract 0 destOff ++ src.data.extract srcOff (srcOff + len) ++
      dest.data.extract (destOff + len)).size := by
    rw [Array.size_append, hsz12, Array.size_extract, Nat.min_self]
    omega
  rw [getElem!_pos _ j hall, getElem!_pos dest.data j hjhi,
      Array.getElem_append_right (by rw [hsz12]; exact hjlo)]
  simp only [hsz12, Array.getElem_extract]
  congr 1
  omega

/-- One allocation for the used suffix, with no growth on the final copy. -/
@[inline] def copyRange (a : ByteArray) (b e : Nat) : ByteArray :=
  let len := e - b
  a.copySlice b (ByteArray.emptyWithCapacity len) 0 len false

theorem byteArray_extract_size (a : ByteArray) (b e : Nat) (hbe : b ≤ e) (he : e ≤ a.size) :
    (copyRange a b e).size = e - b := by
  unfold copyRange ByteArray.copySlice
  change (ByteArray.empty.data.extract 0 0 ++ a.data.extract b (b + (e - b)) ++
          ByteArray.empty.data.extract (0 + min (e - b) (a.data.size - b))).size = e - b
  have hdd : e ≤ a.data.size := he
  simp only [Array.size_append, Array.size_extract]
  have hemp : ByteArray.empty.data.size = 0 := rfl
  rw [hemp]
  omega

theorem byteArray_extract_get! (a : ByteArray) (b e i : Nat)
    (hbe : b ≤ e) (he : e ≤ a.size) (hi : i < e - b) :
    (copyRange a b e).get! i = a.get! (b + i) := by
  unfold copyRange ByteArray.copySlice
  have hdd : e ≤ a.data.size := he
  change (ByteArray.empty.data.extract 0 0 ++ a.data.extract b (b + (e - b)) ++
          ByteArray.empty.data.extract (0 + min (e - b) (a.data.size - b)))[i]! = a.data[b + i]!
  have hsz0 : (ByteArray.empty.data.extract 0 0).size = 0 := by simp
  have hsz1 : (a.data.extract b (b + (e - b))).size = e - b := by simp only [Array.size_extract]; omega
  have h12 : i < (ByteArray.empty.data.extract 0 0 ++ a.data.extract b (b + (e - b))).size := by
    simp only [Array.size_append, hsz0, hsz1]; omega
  have hall : i < (ByteArray.empty.data.extract 0 0 ++ a.data.extract b (b + (e - b)) ++
      ByteArray.empty.data.extract (0 + min (e - b) (a.data.size - b))).size := by
    simp only [Array.size_append]; omega
  rw [getElem!_pos _ i hall, getElem!_pos a.data (b + i) (by omega),
      Array.getElem_append_left h12, Array.getElem_append_right (by rw [hsz0]; omega)]
  simp only [hsz0, Nat.sub_zero, Array.getElem_extract]

theorem byteArray_extract_baReadU32LE (a : ByteArray) (b e i : Nat)
    (hbe : b ≤ e) (he : e ≤ a.size) (hi : i + 4 ≤ e - b) :
    baReadU32LE (copyRange a b e) i = baReadU32LE a (b + i) := by
  unfold baReadU32LE
  rw [byteArray_extract_size a b e hbe he]
  have h1 : i + 4 ≤ e - b := hi
  have h2 : b + i + 4 ≤ a.size := by omega
  simp only [h1, h2, ↓reduceIte]
  rw [byteArray_extract_get! a b e i hbe he (by omega),
      byteArray_extract_get! a b e (i + 1) hbe he (by omega),
      byteArray_extract_get! a b e (i + 2) hbe he (by omega),
      byteArray_extract_get! a b e (i + 3) hbe he (by omega)]
  simp only [Nat.add_assoc]

theorem byteArray_extract_sliceAt (a : ByteArray) (b e off : Nat) (slice : List UInt8)
    (hbo : b ≤ off) (hoe : off + slice.length ≤ e) (he : e ≤ a.size)
    (hs : CodeBuf.SliceAt a off slice) :
    CodeBuf.SliceAt (copyRange a b e) (off - b) slice := by
  have hbe : b ≤ e := by omega
  refine ⟨by rw [byteArray_extract_size a b e hbe he]; omega, fun i hi => ?_⟩
  rw [byteArray_extract_get! a b e (off - b + i) hbe he (by omega),
      show b + (off - b + i) = off + i by omega]
  exact hs.2 i hi

/-! ### 1.1 Exact Signed Integer & BitVec Displacement Roundtrips -/

theorem int8_ofInt_toInt_exact (x : Int) (hlo : -128 ≤ x) (hhi : x ≤ 127) :
    (Int8.ofInt x).toInt = x := by
  change (BitVec.ofInt 8 x).toInt = x
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  have hdiv : ((2 ^ 8 : Nat) + 1 : Int) / 2 = 128 := by decide
  rw [hdiv]
  by_cases hnn : 0 ≤ x
  · rw [Int.emod_eq_of_lt hnn (by omega), ite_eq_left (by omega)]
  · have hm : x % (2 ^ 8 : Nat) = x + (2 ^ 8 : Nat) := by
      have h1 : (x + (2 ^ 8 : Nat)) % (2 ^ 8 : Nat) = x + (2 ^ 8 : Nat) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have h2 : (x + (2 ^ 8 : Nat)) % (2 ^ 8 : Nat) = x % (2 ^ 8 : Nat) :=
        Int.add_emod_right _ _
      omega
    rw [hm, ite_eq_right (by omega)]
    omega

theorem int32_ofInt_toInt_exact (x : Int) (hlo : -2147483648 ≤ x) (hhi : x ≤ 2147483647) :
    (Int32.ofInt x).toInt = x := by
  change (BitVec.ofInt 32 x).toInt = x
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  have hdiv : ((2 ^ 32 : Nat) + 1 : Int) / 2 = 2147483648 := by decide
  rw [hdiv]
  by_cases hnn : 0 ≤ x
  · rw [Int.emod_eq_of_lt hnn (by omega), ite_eq_left (by omega)]
  · have hm : x % (2 ^ 32 : Nat) = x + (2 ^ 32 : Nat) := by
      have h1 : (x + (2 ^ 32 : Nat)) % (2 ^ 32 : Nat) = x + (2 ^ 32 : Nat) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have h2 : (x + (2 ^ 32 : Nat)) % (2 ^ 32 : Nat) = x % (2 ^ 32 : Nat) :=
        Int.add_emod_right _ _
      omega
    rw [hm, ite_eq_right (by omega)]
    omega

theorem bv19_ofInt_toInt_exact (x : Int) (hlo : -262144 ≤ x) (hhi : x ≤ 262143) :
    (BitVec.ofInt 19 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  have hdiv : ((2 ^ 19 : Nat) + 1 : Int) / 2 = 262144 := by decide
  rw [hdiv]
  by_cases hnn : 0 ≤ x
  · rw [Int.emod_eq_of_lt hnn (by omega), ite_eq_left (by omega)]
  · have hm : x % (2 ^ 19 : Nat) = x + (2 ^ 19 : Nat) := by
      have h1 : (x + (2 ^ 19 : Nat)) % (2 ^ 19 : Nat) = x + (2 ^ 19 : Nat) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have h2 : (x + (2 ^ 19 : Nat)) % (2 ^ 19 : Nat) = x % (2 ^ 19 : Nat) :=
        Int.add_emod_right _ _
      omega
    rw [hm, ite_eq_right (by omega)]
    omega

theorem bv26_ofInt_toInt_exact (x : Int) (hlo : -33554432 ≤ x) (hhi : x ≤ 33554431) :
    (BitVec.ofInt 26 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  have hdiv : ((2 ^ 26 : Nat) + 1 : Int) / 2 = 33554432 := by decide
  rw [hdiv]
  by_cases hnn : 0 ≤ x
  · rw [Int.emod_eq_of_lt hnn (by omega), ite_eq_left (by omega)]
  · have hm : x % (2 ^ 26 : Nat) = x + (2 ^ 26 : Nat) := by
      have h1 : (x + (2 ^ 26 : Nat)) % (2 ^ 26 : Nat) = x + (2 ^ 26 : Nat) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have h2 : (x + (2 ^ 26 : Nat)) % (2 ^ 26 : Nat) = x % (2 ^ 26 : Nat) :=
        Int.add_emod_right _ _
      omega
    rw [hm, ite_eq_right (by omega)]
    omega

private theorem byteToU8_ofNat_u8 (b : UInt8) :
    byteToU8 (BitVec.ofNat 8 b.toNat) = b := by
  unfold byteToU8
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 8 b.toNat).toNat = b.toNat
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt b.toBitVec.isLt

private theorem byteToU8_le32_eq_u32LEBytes (w : UInt32) :
    (le32 w).map byteToU8 = CodeBuf.u32LEBytes w := by
  unfold le32 CodeBuf.u32LEBytes byteToU8
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 8 _).toNat = _
    rw [BitVec.toNat_ofNat]
    simp

private theorem baWriteU32LE_sliceAt_self (b : ByteArray) (off : Nat) (w : UInt32)
    (h : off + 4 ≤ b.size) :
    CodeBuf.SliceAt (baWriteU32LE b off w) off (CodeBuf.u32LEBytes w) := by
  have hu : ∀ x : UInt32, (x &&& 0xFF).toUInt8 = x.toUInt8 := fun x => by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (x &&& 0xFF).toUInt8.toNat = x.toUInt8.toNat
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_and]
    have hff : (0xFF : UInt32).toNat = 2 ^ 8 - 1 := by decide
    rw [hff, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  have heq : baWriteU32LE b off w = CodeBuf.patchU32LE b off w := by
    unfold baWriteU32LE CodeBuf.patchU32LE
    simp only [h, ↓reduceIte, hu]
  rw [heq]
  exact CodeBuf.sliceAt_patchU32LE_self b off w h

private theorem encodeB_extract_imm26 (imm26 : BitVec 26) :
    BitVec.extractLsb' 0 26 (encodeB imm26) = imm26 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold encodeB
  have h0 : ∀ m : Fin 26, (0x14000000#32).getLsbD m.val = false := by decide
  rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and, show i < 32 by omega, h0 ⟨i, hi⟩, Bool.false_or]

private theorem encodeBcond_extract_cond (cond : BitVec 4) (imm19 : BitVec 19) :
    BitVec.extractLsb' 0 4 (encodeBcond cond imm19) = cond := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold encodeBcond
  have h0 : ∀ m : Fin 4, (0x54000000#32).getLsbD m.val = false := by decide
  rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_or, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and, show i < 32 by omega, show i < 5 by omega,
             Bool.not_true, Bool.false_and, h0 ⟨i, hi⟩, Bool.false_or]

private theorem encodeBcond_extract_imm19 (cond : BitVec 4) (imm19 : BitVec 19) :
    BitVec.extractLsb' 5 19 (encodeBcond cond imm19) = imm19 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold encodeBcond
  have h0 : ∀ m : Fin 19, (0x54000000#32).getLsbD (5 + m.val) = false := by decide
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  have hcond : cond.getLsbD (5 + i) = false := BitVec.getLsbD_of_ge cond (5 + i) (by omega)
  simp only [hi, decide_true, Bool.true_and, show 5 + i < 32 by omega, show i < 32 by omega,
             show ¬ (5 + i < 5) by omega, decide_false, Bool.not_false,
             show 5 + i - 5 = i by omega, h0 ⟨i, hi⟩, hcond,
             Bool.false_or, Bool.or_false]

private theorem encodeCbz64_extract_rt (rt : BitVec 5) (imm19 : BitVec 19) :
    BitVec.extractLsb' 0 5 (encodeCbz64 rt imm19) = rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold encodeCbz64
  have h0 : ∀ m : Fin 5, (0xb4000000#32).getLsbD m.val = false := by decide
  rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_or, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and, show i < 32 by omega, Bool.not_true,
             Bool.false_and, h0 ⟨i, hi⟩, Bool.false_or]

private theorem encodeCbz64_extract_imm19 (rt : BitVec 5) (imm19 : BitVec 19) :
    BitVec.extractLsb' 5 19 (encodeCbz64 rt imm19) = imm19 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold encodeCbz64
  have h0 : ∀ m : Fin 19, (0xb4000000#32).getLsbD (5 + m.val) = false := by decide
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  have hrt : rt.getLsbD (5 + i) = false := BitVec.getLsbD_of_ge rt (5 + i) (by omega)
  simp only [hi, decide_true, Bool.true_and, show 5 + i < 32 by omega, show i < 32 by omega,
             show ¬ (5 + i < 5) by omega, decide_false, Bool.not_false,
             show 5 + i - 5 = i by omega, h0 ⟨i, hi⟩, hrt,
             Bool.false_or, Bool.or_false]

private theorem encodeCbnz64_extract_rt (rt : BitVec 5) (imm19 : BitVec 19) :
    BitVec.extractLsb' 0 5 (encodeCbnz64 rt imm19) = rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold encodeCbnz64
  have h0 : ∀ m : Fin 5, (0xb5000000#32).getLsbD m.val = false := by decide
  rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_or, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and, show i < 32 by omega, Bool.not_true,
             Bool.false_and, h0 ⟨i, hi⟩, Bool.false_or]

private theorem encodeCbnz64_extract_imm19 (rt : BitVec 5) (imm19 : BitVec 19) :
    BitVec.extractLsb' 5 19 (encodeCbnz64 rt imm19) = imm19 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold encodeCbnz64
  have h0 : ∀ m : Fin 19, (0xb5000000#32).getLsbD (5 + m.val) = false := by decide
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  have hrt : rt.getLsbD (5 + i) = false := BitVec.getLsbD_of_ge rt (5 + i) (by omega)
  simp only [hi, decide_true, Bool.true_and, show 5 + i < 32 by omega, show i < 32 by omega,
             show ¬ (5 + i < 5) by omega, decide_false, Bool.not_false,
             show 5 + i - 5 = i by omega, h0 ⟨i, hi⟩, hrt,
             Bool.false_or, Bool.or_false]

/-! ## 2. Mike Pall Bottom-Up (`mcp` ↓) Code Buffer (`BackwardBuf`) -/

/-- Kind of an unresolved loop back-edge reservation patched in place when `bindTargetHere` fires. -/
inductive BackFixupKind where
  | x64Rel8        -- 1-byte `Int8` disp at `patchFromEnd`, RIP-after at `refFromEnd`
  | x64Rel32       -- 4-byte `Int32` disp at `patchFromEnd`, RIP-after at `refFromEnd`
  | arm64B26       -- 4-byte `B imm26` word at `patchFromEnd = refFromEnd`
  | arm64Bl26      -- 4-byte `BL imm26` word at `patchFromEnd = refFromEnd`
  | arm64Bcond19   -- 4-byte `B.cond imm19` word at `patchFromEnd = refFromEnd`
  | arm64Cbz64     -- 4-byte `CBZ Xt, imm19` word at `patchFromEnd = refFromEnd`
  | arm64Cbnz64    -- 4-byte `CBNZ Xt, imm19` word at `patchFromEnd = refFromEnd`
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Byte width modified in place by a `BackFixupKind`. -/
@[inline] def BackFixupKind.patchWidth : BackFixupKind → Nat
  | .x64Rel8 => 1
  | _        => 4

/-- Pending loop back-edge patch record linked in an unboxed per-target chain (`nextIdx`).
    All offsets are suffix-relative (`cap - pos`), remaining invariant across buffer growth! -/
structure BackFixup where
  targetId     : UInt32
  patchFromEnd : UInt32
  refFromEnd   : UInt32
  kind         : BackFixupKind
  nextIdx      : UInt32
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Whether suffix offset `fe` lies inside the patch byte range of `fx`. -/
def BackFixup.CoversFromEnd (fx : BackFixup) (fe : Nat) : Prop :=
  let pfe := fx.patchFromEnd.toNat
  pfe - fx.kind.patchWidth < fe ∧ fe ≤ pfe

/-- **Bottom-Up (`mcp` ↓) Assembler Buffer (`BackwardBuf`):**
    - `buf`: pre-sized `RC=1` `ByteArray` of exact length `cap`, populated top-down from `cap` to `mcp`.
    - `labels`: write-once Kripke-monotone `IVarSlab` mapping bound target IDs to immutable
      suffix offsets `offFromEnd = cap - pos`.
    - `waiters`: flat `4 * labels.cap`-byte head table of per-target pending back-edge chains
      (`ivarBottom` = empty).
    - `backFixups`: compact array of pending loop back-edge reservations (`< 10%` of branches). -/
structure BackwardBuf where
  buf        : ByteArray
  cap        : Nat
  mcp        : Nat
  hBufSize   : buf.size = cap
  hMcp       : mcp ≤ cap
  labels     : IVarSlab
  waiters    : ByteArray
  hWait      : waiters.size = 4 * labels.cap
  backFixups : Array BackFixup

namespace BackwardBuf

/-- Allocate a pre-sized bottom-up `BackwardBuf` with `initCap` byte capacity and `numTargets`
    label slots (`mcp = initCap`, all labels unresolved `⊥`, all waiter heads `⊥`). -/
def empty (initCap numTargets : Nat) : BackwardBuf where
  buf        := zeroByteArray initCap
  cap        := initCap
  mcp        := initCap
  hBufSize   := zeroByteArray_size initCap
  hMcp       := Nat.le_refl initCap
  labels     := IVarSlab.empty numTargets
  waiters    := fillU32Loop ivarBottom numTargets 0 (zeroByteArray (4 * numTargets))
  hWait      := by rw [fillU32Loop_size, zeroByteArray_size]; rfl
  backFixups := Array.emptyWithCapacity (numTargets / 8 + 16)

/-- Number of bytes currently emitted in the active suffix `[mcp .. cap)`. -/
@[inline] def used (bb : BackwardBuf) : Nat :=
  bb.cap - bb.mcp

/-- Finalized byte offset in `finalizeBackwardBuf bb` corresponding to suffix offset `posFromEnd`. -/
@[inline] def finalOff (bb : BackwardBuf) (posFromEnd : Nat) : Nat :=
  bb.used - posFromEnd

/-- Read the byte at suffix offset `fromEnd` (`1 ≤ fromEnd ≤ cap`, buffer index `cap - fromEnd`). -/
@[inline] def byteAtFromEnd (bb : BackwardBuf) (fromEnd : Nat) : UInt8 :=
  bb.buf.get! (bb.cap - fromEnd)

/-- Byte-slice predicate expressed in immutable suffix coordinates: `slice` sits at
    `[cap - startFromEnd .. cap - startFromEnd + slice.length)` inside the active suffix. -/
def SliceAtFromEnd (bb : BackwardBuf) (startFromEnd : Nat) (slice : List UInt8) : Prop :=
  slice.length ≤ startFromEnd ∧
  startFromEnd ≤ bb.used ∧
  CodeBuf.SliceAt bb.buf (bb.cap - startFromEnd) slice

/-- **Universal Backward Suffix Invariance (`BackwardSuffixInv`):**
    Every active byte in `bb₁` (`1 ≤ fe ≤ bb₁.used`) outside the excluded suffix-offset predicate
    `excl` is strictly unchanged at the exact same suffix offset `fe` in `bb₂`, while active
    length grows monotonically (`bb₁.used ≤ bb₂.used`) and `labels` grows Kripke-monotonically. -/
def BackwardSuffixInv (excl : Nat → Prop) (bb₁ bb₂ : BackwardBuf) : Prop :=
  bb₁.used ≤ bb₂.used ∧
  IVarSlab.Le bb₁.labels bb₂.labels ∧
  ∀ fe : Nat, 1 ≤ fe → fe ≤ bb₁.used → ¬ excl fe →
    bb₂.byteAtFromEnd fe = bb₁.byteAtFromEnd fe

theorem BackwardSuffixInv.refl (excl : Nat → Prop) (bb : BackwardBuf) :
    BackwardSuffixInv excl bb bb :=
  ⟨Nat.le_refl _, IVarSlab.Le.refl _, fun _ _ _ _ => rfl⟩

theorem BackwardSuffixInv.trans {e1 e2 : Nat → Prop} {bb₁ bb₂ bb₃ : BackwardBuf}
    (h12 : BackwardSuffixInv e1 bb₁ bb₂) (h23 : BackwardSuffixInv e2 bb₂ bb₃) :
    BackwardSuffixInv (fun fe => e1 fe ∨ e2 fe) bb₁ bb₃ := by
  refine ⟨Nat.le_trans h12.1 h23.1, IVarSlab.Le.trans h12.2.1 h23.2.1, fun fe h1 hle hne => ?_⟩
  have hn1 : ¬ e1 fe := fun hc => hne (Or.inl hc)
  have hn2 : ¬ e2 fe := fun hc => hne (Or.inr hc)
  exact (h23.2.2 fe h1 (Nat.le_trans hle h12.1) hn2).trans (h12.2.2 fe h1 hle hn1)

theorem BackwardSuffixInv.weaken {e1 e2 : Nat → Prop} {bb₁ bb₂ : BackwardBuf}
    (himp : ∀ fe, e1 fe → e2 fe) (h : BackwardSuffixInv e1 bb₁ bb₂) :
    BackwardSuffixInv e2 bb₁ bb₂ :=
  ⟨h.1, h.2.1, fun fe h1 hle hne => h.2.2 fe h1 hle (fun hc => hne (himp fe hc))⟩

/-- Transfer any `SliceAtFromEnd` across an arbitrary `BackwardSuffixInv` whose excluded patch
    slots are disjoint from the slice's suffix offsets `(startFromEnd - slice.length, startFromEnd]`. -/
theorem BackwardSuffixInv.transferSlice {excl : Nat → Prop} {bb₁ bb₂ : BackwardBuf}
    {startFromEnd : Nat} {slice : List UInt8}
    (hinv : BackwardSuffixInv excl bb₁ bb₂)
    (hs : SliceAtFromEnd bb₁ startFromEnd slice)
    (hdisj : ∀ i, i < slice.length → ¬ excl (startFromEnd - i)) :
    SliceAtFromEnd bb₂ startFromEnd slice := by
  have huse : startFromEnd ≤ bb₂.used := Nat.le_trans hs.2.1 hinv.1
  have hlen : slice.length ≤ startFromEnd := hs.1
  have hcap2 : startFromEnd ≤ bb₂.cap := by
    have := bb₂.hMcp; unfold used at huse; omega
  refine ⟨hs.1, huse, ⟨by rw [bb₂.hBufSize]; omega, fun i hi => ?_⟩⟩
  have hfe1 : 1 ≤ startFromEnd - i := by omega
  have hfe2 : startFromEnd - i ≤ bb₁.used := by have := hs.2.1; omega
  have hsub2 : bb₂.cap - startFromEnd + i = bb₂.cap - (startFromEnd - i) := by omega
  have hsub1 : bb₁.cap - startFromEnd + i = bb₁.cap - (startFromEnd - i) := by
    have := hs.2.1; have := bb₁.hMcp; unfold used at *; omega
  rw [hsub2]
  have hbyte := hinv.2.2 (startFromEnd - i) hfe1 hfe2 (hdisj i hi)
  unfold byteAtFromEnd at hbyte
  rw [hbyte, ← hsub1]
  exact hs.2.2.2 i hi

/-! ### 2.1 Safe Suffix-Preserving Growth (`ensureSpace`) -/

/-- Double capacity when `mcp < need`, copying the active suffix `[mcp .. cap)` to the top of
    the new slab so EVERY `offFromEnd` remains bit-for-bit identical. Fast path (`need ≤ mcp`)
    is a zero-allocation no-op! -/
def ensureSpace (bb : BackwardBuf) (need : Nat) : BackwardBuf :=
  if need ≤ bb.mcp then bb
  else
    let u := bb.cap - bb.mcp
    let newCap := max (bb.cap * 2) (u + need + 64)
    let newMcp := newCap - u
    let dst := zeroByteArray newCap
    let newBuf := bb.buf.copySlice bb.mcp dst newMcp u false
    { buf        := newBuf
      cap        := newCap
      mcp        := newMcp
      hBufSize   := by
        dsimp only [newBuf, dst, u, newMcp, newCap]
        rw [copySlice_inPlace_size bb.buf (zeroByteArray _) bb.mcp _ (bb.cap - bb.mcp) false
              (by rw [bb.hBufSize]; have := bb.hMcp; omega)
              (by rw [zeroByteArray_size]; omega),
            zeroByteArray_size]
      hMcp       := Nat.sub_le _ _
      labels     := bb.labels
      waiters    := bb.waiters
      hWait      := bb.hWait
      backFixups := bb.backFixups }

theorem ensureSpace_mcp_ge (bb : BackwardBuf) (need : Nat) :
    need ≤ (bb.ensureSpace need).mcp := by
  unfold ensureSpace
  split
  · assumption
  · dsimp only; omega

theorem ensureSpace_used (bb : BackwardBuf) (need : Nat) :
    (bb.ensureSpace need).used = bb.used := by
  unfold ensureSpace used
  split
  · rfl
  · dsimp only; omega

theorem ensureSpace_labels (bb : BackwardBuf) (need : Nat) :
    (bb.ensureSpace need).labels = bb.labels := by
  unfold ensureSpace; split <;> rfl

theorem ensureSpace_waiters (bb : BackwardBuf) (need : Nat) :
    (bb.ensureSpace need).waiters = bb.waiters := by
  unfold ensureSpace; split <;> rfl

theorem ensureSpace_backFixups (bb : BackwardBuf) (need : Nat) :
    (bb.ensureSpace need).backFixups = bb.backFixups := by
  unfold ensureSpace; split <;> rfl

theorem ensureSpace_suffixInv (bb : BackwardBuf) (need : Nat) :
    BackwardSuffixInv (fun _ => False) bb (bb.ensureSpace need) := by
  unfold ensureSpace
  split
  · exact BackwardSuffixInv.refl _ bb
  · refine ⟨by unfold used; dsimp only; omega, IVarSlab.Le.refl _, fun fe h1 hle _ => ?_⟩
    unfold byteAtFromEnd used at *
    dsimp only
    let u := bb.cap - bb.mcp
    let newCap := max (bb.cap * 2) (u + need + 64)
    let newMcp := newCap - u
    have hidx : newCap - fe = newMcp + (u - fe) := by omega
    change (bb.buf.copySlice bb.mcp (zeroByteArray newCap) newMcp u false).get! (newCap - fe) =
      bb.buf.get! (bb.cap - fe)
    rw [hidx,
        copySlice_inPlace_get!_mid bb.buf (zeroByteArray newCap) bb.mcp newMcp u (u - fe) false
          (by rw [bb.hBufSize]; have := bb.hMcp; omega)
          (by rw [zeroByteArray_size]; omega)
          (by omega)]
    have hsrc : bb.mcp + (u - fe) = bb.cap - fe := by have := bb.hMcp; omega
    rw [hsrc]

/-! ### 2.2 Zero-Allocation Prepend Primitives (`mcp` ↓) -/

/-- Prepend a single byte `v` directly before `mcp` via `baSetU8` (`mcp := mcp - 1`). -/
@[inline] def prependU8 (bb : BackwardBuf) (v : UInt8) : BackwardBuf :=
  let b := bb.ensureSpace 1
  let newMcp := b.mcp - 1
  { b with
    buf      := baSetU8 b.buf newMcp v
    mcp      := newMcp
    hBufSize := by rw [baSetU8_size, b.hBufSize]
    hMcp     := Nat.le_trans (Nat.sub_le _ _) b.hMcp }

/-- Prepend a 16-bit little-endian integer directly before `mcp` via `baWriteU16LE` (`mcp := mcp - 2`). -/
@[inline] def prependU16LE (bb : BackwardBuf) (v : UInt16) : BackwardBuf :=
  let b := bb.ensureSpace 2
  let newMcp := b.mcp - 2
  { b with
    buf      := baWriteU16LE b.buf newMcp v
    mcp      := newMcp
    hBufSize := by rw [baWriteU16LE_size, b.hBufSize]
    hMcp     := Nat.le_trans (Nat.sub_le _ _) b.hMcp }

/-- Prepend a 32-bit little-endian integer directly before `mcp` via `baWriteU32LE` (`mcp := mcp - 4`). -/
@[inline] def prependU32LE (bb : BackwardBuf) (v : UInt32) : BackwardBuf :=
  let b := bb.ensureSpace 4
  let newMcp := b.mcp - 4
  { b with
    buf      := baWriteU32LE b.buf newMcp v
    mcp      := newMcp
    hBufSize := by rw [baWriteU32LE_size, b.hBufSize]
    hMcp     := Nat.le_trans (Nat.sub_le _ _) b.hMcp }

/-- Prepend a 64-bit little-endian integer directly before `mcp` via `baWriteU64LE` (`mcp := mcp - 8`). -/
@[inline] def prependU64LE (bb : BackwardBuf) (v : UInt64) : BackwardBuf :=
  let b := bb.ensureSpace 8
  let newMcp := b.mcp - 8
  { b with
    buf      := baWriteU64LE b.buf newMcp v
    mcp      := newMcp
    hBufSize := by rw [baWriteU64LE_size, b.hBufSize]
    hMcp     := Nat.le_trans (Nat.sub_le _ _) b.hMcp }

/-- Prepend a 32-bit ARMv8-A instruction word in little-endian order (`mcp := mcp - 4`). -/
@[inline] def prependArm64Word (bb : BackwardBuf) (w : BitVec 32) : BackwardBuf :=
  bb.prependU32LE (UInt32.ofBitVec w)

/-- Prepend an entire pre-encoded `ByteArray` block/table in a single `ByteArray.copySlice` C `memcpy`
    (`mcp := mcp - src.size`, `RC=1` in place when pre-sized!). -/
@[inline] def prependByteArray (bb : BackwardBuf) (src : ByteArray) : BackwardBuf :=
  let n := src.size
  if n == 0 then bb
  else
    let b := bb.ensureSpace n
    let newMcp := b.mcp - n
    { b with
      buf      := src.copySlice 0 b.buf newMcp n false
      mcp      := newMcp
      hBufSize := by
        have hge : n ≤ b.mcp := ensureSpace_mcp_ge bb n
        have hbm : b.mcp ≤ b.cap := b.hMcp
        rw [copySlice_inPlace_size src b.buf 0 newMcp n false
              (by omega)
              (by rw [b.hBufSize]; change (b.mcp - n) + n ≤ b.cap; omega),
            b.hBufSize]
      hMcp     := Nat.le_trans (Nat.sub_le _ _) b.hMcp }

/-- Prepend a `List UInt8` slice verbatim in forward order (`bs[0]` at lowest address `newMcp`,
    `bs[len-1]` at `oldMcp - 1`) by prepending bytes from right to left. -/
def prependBytes (bb : BackwardBuf) : List UInt8 → BackwardBuf
  | []      => bb
  | x :: xs => (bb.prependBytes xs).prependU8 x

@[simp] theorem prependU8_used (bb : BackwardBuf) (v : UInt8) :
    (bb.prependU8 v).used = bb.used + 1 := by
  unfold prependU8 used
  have hge := ensureSpace_mcp_ge bb 1
  have hu := ensureSpace_used bb 1
  unfold used at hu
  have hm := (bb.ensureSpace 1).hMcp
  dsimp only
  omega

@[simp] theorem prependU16LE_used (bb : BackwardBuf) (v : UInt16) :
    (bb.prependU16LE v).used = bb.used + 2 := by
  unfold prependU16LE used
  have hge := ensureSpace_mcp_ge bb 2
  have hu := ensureSpace_used bb 2
  unfold used at hu
  have hm := (bb.ensureSpace 2).hMcp
  dsimp only
  omega

@[simp] theorem prependU32LE_used (bb : BackwardBuf) (v : UInt32) :
    (bb.prependU32LE v).used = bb.used + 4 := by
  unfold prependU32LE used
  have hge := ensureSpace_mcp_ge bb 4
  have hu := ensureSpace_used bb 4
  unfold used at hu
  have hm := (bb.ensureSpace 4).hMcp
  dsimp only
  omega

@[simp] theorem prependU64LE_used (bb : BackwardBuf) (v : UInt64) :
    (bb.prependU64LE v).used = bb.used + 8 := by
  unfold prependU64LE used
  have hge := ensureSpace_mcp_ge bb 8
  have hu := ensureSpace_used bb 8
  unfold used at hu
  have hm := (bb.ensureSpace 8).hMcp
  dsimp only
  omega

@[simp] theorem prependArm64Word_used (bb : BackwardBuf) (w : BitVec 32) :
    (bb.prependArm64Word w).used = bb.used + 4 :=
  prependU32LE_used bb (UInt32.ofBitVec w)

@[simp] theorem prependByteArray_used (bb : BackwardBuf) (src : ByteArray) :
    (bb.prependByteArray src).used = bb.used + src.size := by
  unfold prependByteArray
  by_cases h0 : (src.size == 0) = true
  · have hz : src.size = 0 := beq_iff_eq.mp h0
    simp [hz]
  · have hf : (src.size == 0) = false := Bool.eq_false_iff.mpr h0
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    unfold used
    have hge := ensureSpace_mcp_ge bb src.size
    have hu := ensureSpace_used bb src.size
    unfold used at hu
    have hm := (bb.ensureSpace src.size).hMcp
    dsimp only
    omega

@[simp] theorem prependBytes_used (bb : BackwardBuf) (bs : List UInt8) :
    (bb.prependBytes bs).used = bb.used + bs.length := by
  induction bs with
  | nil => simp [prependBytes]
  | cons x xs ih =>
    simp only [prependBytes, prependU8_used, ih, List.length_cons]
    omega

theorem prependU8_suffixInv (bb : BackwardBuf) (v : UInt8) :
    BackwardSuffixInv (fun _ => False) bb (bb.prependU8 v) := by
  have h0 := ensureSpace_suffixInv bb 1
  have h1 : BackwardSuffixInv (fun _ => False) (bb.ensureSpace 1) (bb.prependU8 v) := by
    let b := bb.ensureSpace 1
    have hge : 1 ≤ b.mcp := ensureSpace_mcp_ge bb 1
    refine ⟨by unfold prependU8 used; change b.cap - b.mcp ≤ b.cap - (b.mcp - 1); have := b.hMcp; omega,
            IVarSlab.Le.refl _, fun fe h1 hle _ => ?_⟩
    have hle' : fe ≤ b.cap - b.mcp := hle
    unfold prependU8 byteAtFromEnd used at *
    change (baSetU8 b.buf (b.mcp - 1) v).get! (b.cap - fe) = b.buf.get! (b.cap - fe)
    exact baSetU8_get!_ne b.buf (b.mcp - 1) (b.cap - fe) v (by have := b.hMcp; omega)
  exact BackwardSuffixInv.weaken (fun _ h => by cases h <;> assumption) (h0.trans h1)

theorem prependU16LE_suffixInv (bb : BackwardBuf) (v : UInt16) :
    BackwardSuffixInv (fun _ => False) bb (bb.prependU16LE v) := by
  have h0 := ensureSpace_suffixInv bb 2
  have h1 : BackwardSuffixInv (fun _ => False) (bb.ensureSpace 2) (bb.prependU16LE v) := by
    let b := bb.ensureSpace 2
    have hge : 2 ≤ b.mcp := ensureSpace_mcp_ge bb 2
    refine ⟨by unfold prependU16LE used; change b.cap - b.mcp ≤ b.cap - (b.mcp - 2); have := b.hMcp; omega,
            IVarSlab.Le.refl _, fun fe h1 hle _ => ?_⟩
    have hle' : fe ≤ b.cap - b.mcp := hle
    unfold prependU16LE byteAtFromEnd used at *
    change (baWriteU16LE b.buf (b.mcp - 2) v).get! (b.cap - fe) = b.buf.get! (b.cap - fe)
    exact baWriteU16LE_get!_out b.buf (b.mcp - 2) (b.cap - fe) v (by right; have := b.hMcp; omega)
  exact BackwardSuffixInv.weaken (fun _ h => by cases h <;> assumption) (h0.trans h1)

theorem prependU32LE_suffixInv (bb : BackwardBuf) (v : UInt32) :
    BackwardSuffixInv (fun _ => False) bb (bb.prependU32LE v) := by
  have h0 := ensureSpace_suffixInv bb 4
  have h1 : BackwardSuffixInv (fun _ => False) (bb.ensureSpace 4) (bb.prependU32LE v) := by
    let b := bb.ensureSpace 4
    have hge : 4 ≤ b.mcp := ensureSpace_mcp_ge bb 4
    refine ⟨by unfold prependU32LE used; change b.cap - b.mcp ≤ b.cap - (b.mcp - 4); have := b.hMcp; omega,
            IVarSlab.Le.refl _, fun fe h1 hle _ => ?_⟩
    have hle' : fe ≤ b.cap - b.mcp := hle
    unfold prependU32LE byteAtFromEnd used at *
    change (baWriteU32LE b.buf (b.mcp - 4) v).get! (b.cap - fe) = b.buf.get! (b.cap - fe)
    exact baWriteU32LE_get!_out b.buf (b.mcp - 4) (b.cap - fe) v (by right; have := b.hMcp; omega)
  exact BackwardSuffixInv.weaken (fun _ h => by cases h <;> assumption) (h0.trans h1)

theorem prependU64LE_suffixInv (bb : BackwardBuf) (v : UInt64) :
    BackwardSuffixInv (fun _ => False) bb (bb.prependU64LE v) := by
  have h0 := ensureSpace_suffixInv bb 8
  have h1 : BackwardSuffixInv (fun _ => False) (bb.ensureSpace 8) (bb.prependU64LE v) := by
    let b := bb.ensureSpace 8
    have hge : 8 ≤ b.mcp := ensureSpace_mcp_ge bb 8
    refine ⟨by unfold prependU64LE used; change b.cap - b.mcp ≤ b.cap - (b.mcp - 8); have := b.hMcp; omega,
            IVarSlab.Le.refl _, fun fe h1 hle _ => ?_⟩
    have hle' : fe ≤ b.cap - b.mcp := hle
    unfold prependU64LE byteAtFromEnd used at *
    change (baWriteU64LE b.buf (b.mcp - 8) v).get! (b.cap - fe) = b.buf.get! (b.cap - fe)
    exact baWriteU64LE_get!_out b.buf (b.mcp - 8) (b.cap - fe) v (by right; have := b.hMcp; omega)
  exact BackwardSuffixInv.weaken (fun _ h => by cases h <;> assumption) (h0.trans h1)

theorem prependArm64Word_suffixInv (bb : BackwardBuf) (w : BitVec 32) :
    BackwardSuffixInv (fun _ => False) bb (bb.prependArm64Word w) :=
  prependU32LE_suffixInv bb (UInt32.ofBitVec w)

theorem prependByteArray_suffixInv (bb : BackwardBuf) (src : ByteArray) :
    BackwardSuffixInv (fun _ => False) bb (bb.prependByteArray src) := by
  unfold prependByteArray
  by_cases h0 : (src.size == 0) = true
  · simp only [h0, ↓reduceIte]; exact BackwardSuffixInv.refl _ bb
  · have hf : (src.size == 0) = false := Bool.eq_false_iff.mpr h0
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have hs0 := ensureSpace_suffixInv bb src.size
    let b := bb.ensureSpace src.size
    have hge : src.size ≤ b.mcp := ensureSpace_mcp_ge bb src.size
    have hs1 : BackwardSuffixInv (fun _ => False) b
        { b with
          buf := src.copySlice 0 b.buf (b.mcp - src.size) src.size false
          mcp := b.mcp - src.size
          hBufSize := by
            rw [copySlice_inPlace_size src b.buf 0 (b.mcp - src.size) src.size false
                  (by omega) (by rw [b.hBufSize]; have := b.hMcp; omega), b.hBufSize]
          hMcp := Nat.le_trans (Nat.sub_le _ _) b.hMcp } := by
      refine ⟨by unfold used; dsimp only; have := b.hMcp; omega,
              IVarSlab.Le.refl _, fun fe h1 hle _ => ?_⟩
      unfold byteAtFromEnd used at *
      dsimp only
      exact copySlice_inPlace_get!_right src b.buf 0 (b.mcp - src.size) src.size (b.cap - fe) false
        (by omega)
        (by rw [b.hBufSize]; have := b.hMcp; omega)
        (by have := b.hMcp; omega)
        (by rw [b.hBufSize]; have := b.hMcp; omega)
    exact BackwardSuffixInv.weaken (fun _ h => by cases h <;> assumption) (hs0.trans hs1)

theorem prependBytes_suffixInv (bb : BackwardBuf) (bs : List UInt8) :
    BackwardSuffixInv (fun _ => False) bb (bb.prependBytes bs) := by
  induction bs with
  | nil => exact BackwardSuffixInv.refl _ bb
  | cons x xs ih =>
    exact BackwardSuffixInv.weaken (fun _ h => by cases h <;> assumption)
      (ih.trans (prependU8_suffixInv _ x))

theorem prependU8_sliceAt (bb : BackwardBuf) (v : UInt8) :
    SliceAtFromEnd (bb.prependU8 v) (bb.used + 1) [v] := by
  have hused := prependU8_used bb v
  unfold SliceAtFromEnd
  let b := bb.ensureSpace 1
  have hge : 1 ≤ b.mcp := ensureSpace_mcp_ge bb 1
  have hu : b.cap - b.mcp = bb.cap - bb.mcp := ensureSpace_used bb 1
  have hbm : b.mcp ≤ b.cap := b.hMcp
  have hpos : b.cap - (bb.used + 1) = b.mcp - 1 := by unfold used at *; omega
  refine ⟨by simp, by rw [hused]; exact Nat.le_refl _, ?_⟩
  unfold prependU8
  change CodeBuf.SliceAt (baSetU8 b.buf (b.mcp - 1) v) (b.cap - (bb.used + 1)) [v]
  rw [hpos]
  refine ⟨by simp [baSetU8_size, b.hBufSize]; omega, fun i hi => ?_⟩
  simp only [List.length_cons, List.length_nil] at hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [Nat.add_zero, List.getElem_cons_zero]
  exact baSetU8_get!_self b.buf (b.mcp - 1) v (by rw [b.hBufSize]; omega)

theorem prependU32LE_sliceAt (bb : BackwardBuf) (w : UInt32) :
    SliceAtFromEnd (bb.prependU32LE w) (bb.used + 4) (CodeBuf.u32LEBytes w) := by
  have hused := prependU32LE_used bb w
  unfold SliceAtFromEnd
  let b := bb.ensureSpace 4
  have hge : 4 ≤ b.mcp := ensureSpace_mcp_ge bb 4
  have hu : b.cap - b.mcp = bb.cap - bb.mcp := ensureSpace_used bb 4
  have hbm : b.mcp ≤ b.cap := b.hMcp
  have hpos : b.cap - (bb.used + 4) = b.mcp - 4 := by unfold used at *; omega
  refine ⟨by simp [CodeBuf.u32LEBytes], by rw [hused]; exact Nat.le_refl _, ?_⟩
  unfold prependU32LE
  change CodeBuf.SliceAt (baWriteU32LE b.buf (b.mcp - 4) w) (b.cap - (bb.used + 4)) (CodeBuf.u32LEBytes w)
  rw [hpos]
  exact baWriteU32LE_sliceAt_self b.buf (b.mcp - 4) w (by rw [b.hBufSize]; omega)

theorem prependU32LE_read_self (bb : BackwardBuf) (w : UInt32) :
    baReadU32LE (bb.prependU32LE w).buf ((bb.prependU32LE w).cap - (bb.used + 4)) = w := by
  let b := bb.ensureSpace 4
  have hge : 4 ≤ b.mcp := ensureSpace_mcp_ge bb 4
  have hu : b.cap - b.mcp = bb.cap - bb.mcp := ensureSpace_used bb 4
  have hbm : b.mcp ≤ b.cap := b.hMcp
  have hpos : b.cap - (bb.used + 4) = b.mcp - 4 := by unfold used at *; omega
  unfold prependU32LE
  change baReadU32LE (baWriteU32LE b.buf (b.mcp - 4) w) (b.cap - (bb.used + 4)) = w
  rw [hpos]
  exact baReadU32LE_write_self b.buf (b.mcp - 4) w (by rw [b.hBufSize]; omega)

theorem prependByteArray_sliceAt (bb : BackwardBuf) (src : ByteArray) :
    ∀ i, i < src.size →
      (bb.prependByteArray src).buf.get! ((bb.prependByteArray src).cap - (bb.used + src.size) + i) =
        src.get! i := by
  intro i hi
  have hne : (src.size == 0) = false := by
    cases h : (src.size == 0)
    · rfl
    · have := beq_iff_eq.mp h; omega
  let b := bb.ensureSpace src.size
  have hge : src.size ≤ b.mcp := ensureSpace_mcp_ge bb src.size
  have hu : b.cap - b.mcp = bb.cap - bb.mcp := ensureSpace_used bb src.size
  have hbm : b.mcp ≤ b.cap := b.hMcp
  have hpos : b.cap - (bb.used + src.size) = b.mcp - src.size := by unfold used at *; omega
  unfold prependByteArray
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  change (src.copySlice 0 b.buf (b.mcp - src.size) src.size false).get! (b.cap - (bb.used + src.size) + i) = src.get! i
  rw [hpos]
  simpa using copySlice_inPlace_get!_mid src b.buf 0 (b.mcp - src.size) src.size i false
    (by omega) (by rw [b.hBufSize]; omega) hi

/-! ### 2.3 Pending Back-Edge Registration (`pushBackFixup`) -/

/-- Register a pending loop back-edge fixup on `tgt`'s per-target singly-linked chain (`O(1)`). -/
def pushBackFixup (bb : BackwardBuf) (tgt patchFromEnd refFromEnd : Nat) (kind : BackFixupKind) :
    BackwardBuf :=
  if hlt : tgt < bb.labels.cap then
    let head := baReadU32LE bb.waiters (4 * tgt)
    let newIdx := bb.backFixups.size.toUInt32
    let fx : BackFixup := {
      targetId     := tgt.toUInt32
      patchFromEnd := patchFromEnd.toUInt32
      refFromEnd   := refFromEnd.toUInt32
      kind         := kind
      nextIdx      := head
    }
    let waiters' := baWriteU32LE bb.waiters (4 * tgt) newIdx
    { bb with
      waiters    := waiters'
      hWait      := by rw [baWriteU32LE_size, bb.hWait]
      backFixups := bb.backFixups.push fx }
  else bb

theorem pushBackFixup_suffixInv (bb : BackwardBuf) (tgt pfe rfe : Nat) (kind : BackFixupKind) :
    BackwardSuffixInv (fun _ => False) bb (bb.pushBackFixup tgt pfe rfe kind) := by
  unfold pushBackFixup
  split <;> exact BackwardSuffixInv.refl _ bb

/-! ### 2.4 1.0-Pass x86-64 Forward & Loop Back-Edge Branch Emitters (`0` Pass-2 Copy!) -/

/-- **1.0-Pass x86-64 `JMP` Emitter (`emitX64Jmp`):**
    - Forward / already-bound target (`labels.get? tgt = some tgtFromEnd`):
      `disp = curAfterFromEnd - tgtFromEnd` (independent of branch length!).
      * If `-128 ≤ disp ≤ 127`: prepends 2-byte `0xEB disp8` (`0` fixups!).
      * Else: prepends 5-byte `0xE9 disp32` (`0` fixups!).
    - Unresolved loop back-edge (`labels.get? tgt = none`):
      * If `slotUpperBound ≤ 127`: reserves 2-byte `0xEB 0x00` + `x64Rel8` back-fixup.
      * Else: reserves 5-byte `0xE9 0 0 0 0` + `x64Rel32` back-fixup. -/
def emitX64Jmp (bb : BackwardBuf) (tgt : Nat) (slotUpperBound : Nat := 0xFFFFFFFF) : BackwardBuf :=
  let afterFromEnd := bb.used
  match bb.labels.get? tgt with
  | some tgtFromEnd =>
    let disp : Int := (afterFromEnd : Int) - (tgtFromEnd.toNat : Int)
    if -128 ≤ disp && disp ≤ 127 then
      let b1 := bb.prependU8 (Int8.ofInt disp).toUInt8
      b1.prependU8 0xEB
    else
      let b1 := bb.prependU32LE (Int32.ofInt disp).toUInt32
      b1.prependU8 0xE9
  | none =>
    if slotUpperBound ≤ 127 then
      let b1 := bb.prependU8 0
      let b2 := b1.prependU8 0xEB
      b2.pushBackFixup tgt (afterFromEnd + 1) afterFromEnd .x64Rel8
    else
      let b1 := bb.prependU32LE 0
      let b2 := b1.prependU8 0xE9
      b2.pushBackFixup tgt (afterFromEnd + 4) afterFromEnd .x64Rel32

/-- **1.0-Pass x86-64 `Jcc` Emitter (`emitX64Jcc`):**
    - Forward / already-bound target (`labels.get? tgt = some tgtFromEnd`):
      `disp = curAfterFromEnd - tgtFromEnd` (independent of branch length!).
      * If `-128 ≤ disp ≤ 127`: prepends 2-byte `(0x70+cc) disp8` (`0` fixups!).
      * Else: prepends 6-byte `0x0F (0x80+cc) disp32` (`0` fixups!).
    - Unresolved loop back-edge (`labels.get? tgt = none`):
      * If `slotUpperBound ≤ 127`: reserves 2-byte `(0x70+cc) 0x00` + `x64Rel8` back-fixup.
      * Else: reserves 6-byte `0x0F (0x80+cc) 0 0 0 0` + `x64Rel32` back-fixup. -/
def emitX64Jcc (bb : BackwardBuf) (cc : X64Cond) (tgt : Nat)
    (slotUpperBound : Nat := 0xFFFFFFFF) : BackwardBuf :=
  let afterFromEnd := bb.used
  match bb.labels.get? tgt with
  | some tgtFromEnd =>
    let disp : Int := (afterFromEnd : Int) - (tgtFromEnd.toNat : Int)
    if -128 ≤ disp && disp ≤ 127 then
      let opc8 := byteToU8 (BitVec.ofNat 8 (0x70 + cc.code))
      let b1 := bb.prependU8 (Int8.ofInt disp).toUInt8
      b1.prependU8 opc8
    else
      let opc32 := byteToU8 (BitVec.ofNat 8 (0x80 + cc.code))
      let b1 := bb.prependU32LE (Int32.ofInt disp).toUInt32
      let b2 := b1.prependU8 opc32
      b2.prependU8 0x0F
  | none =>
    if slotUpperBound ≤ 127 then
      let opc8 := byteToU8 (BitVec.ofNat 8 (0x70 + cc.code))
      let b1 := bb.prependU8 0
      let b2 := b1.prependU8 opc8
      b2.pushBackFixup tgt (afterFromEnd + 1) afterFromEnd .x64Rel8
    else
      let opc32 := byteToU8 (BitVec.ofNat 8 (0x80 + cc.code))
      let b1 := bb.prependU32LE 0
      let b2 := b1.prependU8 opc32
      let b3 := b2.prependU8 0x0F
      b3.pushBackFixup tgt (afterFromEnd + 4) afterFromEnd .x64Rel32

/-- **1.0-Pass x86-64 `CALL rel32` Emitter (`emitX64Call`):**
    Always 5 bytes (`0xE8 disp32`); resolves on the spot for forward/cold calls (`0` fixups!)
    and registers an `x64Rel32` back-fixup for backward calls to earlier functions. -/
def emitX64Call (bb : BackwardBuf) (tgt : Nat) : BackwardBuf :=
  let afterFromEnd := bb.used
  match bb.labels.get? tgt with
  | some tgtFromEnd =>
    let disp : Int := (afterFromEnd : Int) - (tgtFromEnd.toNat : Int)
    (bb.prependU32LE (Int32.ofInt disp).toUInt32).prependU8 0xE8
  | none =>
    ((bb.prependU32LE 0).prependU8 0xE8).pushBackFixup tgt (afterFromEnd + 4) afterFromEnd .x64Rel32

/-! ### 2.5 1.0-Pass ARM64 Forward & Loop Back-Edge Branch Emitters (`0` Veneer Islands!) -/

/-- **1.0-Pass ARM64 `B #imm26` Emitter (`emitArm64B`, `±128 MiB`):**
    Resolves on the spot when `tgt` is bound (`0` fixups), else reserves 4B `arm64B26` back-fixup. -/
def emitArm64B (bb : BackwardBuf) (tgt : Nat) : BackwardBuf :=
  let insFromEnd := bb.used + 4
  match bb.labels.get? tgt with
  | some tgtFromEnd =>
    let wordDelta : Int := ((insFromEnd : Int) - (tgtFromEnd.toNat : Int)) / 4
    bb.prependArm64Word (encodeB (BitVec.ofInt 26 wordDelta))
  | none =>
    (bb.prependArm64Word (encodeB 0#26)).pushBackFixup tgt insFromEnd insFromEnd .arm64B26

/-- **1.0-Pass ARM64 `BL #imm26` Emitter (`emitArm64Bl`, `±128 MiB`).** -/
def emitArm64Bl (bb : BackwardBuf) (tgt : Nat) : BackwardBuf :=
  let insFromEnd := bb.used + 4
  match bb.labels.get? tgt with
  | some tgtFromEnd =>
    let wordDelta : Int := ((insFromEnd : Int) - (tgtFromEnd.toNat : Int)) / 4
    bb.prependArm64Word (encodeBl (BitVec.ofInt 26 wordDelta))
  | none =>
    (bb.prependArm64Word (encodeBl 0#26)).pushBackFixup tgt insFromEnd insFromEnd .arm64Bl26

/-- **1.0-Pass ARM64 `B.cond` Emitter (`emitArm64Bcond`, ZERO Veneer Islands!):**
    - Forward / already-bound target (`labels.get? tgt = some tgtFromEnd`):
      `wordDelta = (curUsed + 4 - tgtFromEnd) / 4`.
      * If `-262144 ≤ wordDelta ≤ 262143` (`±1 MiB`): prepends 4-byte `B.cond imm19` (`0` fixups!).
      * Else (`±128 MiB`): prepends 8-byte `B.!cond +2; B imm26` (`+8` bytes skip, `0` fixups!).
    - Unresolved loop back-edge (`labels.get? tgt = none`):
      * If `maxBackWords ≤ 262143`: reserves 4-byte `B.cond 0` + `arm64Bcond19` back-fixup.
      * Else: reserves 8-byte `B.!cond +2; B 0` + `arm64B26` back-fixup. -/
def emitArm64Bcond (bb : BackwardBuf) (cond : BitVec 4) (tgt : Nat)
    (maxBackWords : Nat := 0xFFFFFFFF) : BackwardBuf :=
  let bFromEnd := bb.used + 4
  match bb.labels.get? tgt with
  | some tgtFromEnd =>
    let wordDelta : Int := ((bFromEnd : Int) - (tgtFromEnd.toNat : Int)) / 4
    if -262144 ≤ wordDelta && wordDelta ≤ 262143 then
      bb.prependArm64Word (encodeBcond cond (BitVec.ofInt 19 wordDelta))
    else
      let b1 := bb.prependArm64Word (encodeB (BitVec.ofInt 26 wordDelta))
      b1.prependArm64Word (encodeBcond (cond ^^^ 1#4) 2#19)
  | none =>
    if maxBackWords ≤ 262143 then
      (bb.prependArm64Word (encodeBcond cond 0#19)).pushBackFixup tgt bFromEnd bFromEnd .arm64Bcond19
    else
      let b1 := (bb.prependArm64Word (encodeB 0#26)).pushBackFixup tgt bFromEnd bFromEnd .arm64B26
      b1.prependArm64Word (encodeBcond (cond ^^^ 1#4) 2#19)

/-- **1.0-Pass ARM64 `CBZ Xt` Emitter (`emitArm64Cbz64`, ZERO Veneer Islands!):**
    Emits 4B `CBZ Xt, imm19` if forward target fits `±1 MiB`, else 8B `CBNZ Xt, +2; B imm26`. -/
def emitArm64Cbz64 (bb : BackwardBuf) (rt : BitVec 5) (tgt : Nat)
    (maxBackWords : Nat := 0xFFFFFFFF) : BackwardBuf :=
  let bFromEnd := bb.used + 4
  match bb.labels.get? tgt with
  | some tgtFromEnd =>
    let wordDelta : Int := ((bFromEnd : Int) - (tgtFromEnd.toNat : Int)) / 4
    if -262144 ≤ wordDelta && wordDelta ≤ 262143 then
      bb.prependArm64Word (encodeCbz64 rt (BitVec.ofInt 19 wordDelta))
    else
      let b1 := bb.prependArm64Word (encodeB (BitVec.ofInt 26 wordDelta))
      b1.prependArm64Word (encodeCbnz64 rt 2#19)
  | none =>
    if maxBackWords ≤ 262143 then
      (bb.prependArm64Word (encodeCbz64 rt 0#19)).pushBackFixup tgt bFromEnd bFromEnd .arm64Cbz64
    else
      let b1 := (bb.prependArm64Word (encodeB 0#26)).pushBackFixup tgt bFromEnd bFromEnd .arm64B26
      b1.prependArm64Word (encodeCbnz64 rt 2#19)

/-- **1.0-Pass ARM64 `CBNZ Xt` Emitter (`emitArm64Cbnz64`, ZERO Veneer Islands!):**
    Emits 4B `CBNZ Xt, imm19` if forward target fits `±1 MiB`, else 8B `CBZ Xt, +2; B imm26`. -/
def emitArm64Cbnz64 (bb : BackwardBuf) (rt : BitVec 5) (tgt : Nat)
    (maxBackWords : Nat := 0xFFFFFFFF) : BackwardBuf :=
  let bFromEnd := bb.used + 4
  match bb.labels.get? tgt with
  | some tgtFromEnd =>
    let wordDelta : Int := ((bFromEnd : Int) - (tgtFromEnd.toNat : Int)) / 4
    if -262144 ≤ wordDelta && wordDelta ≤ 262143 then
      bb.prependArm64Word (encodeCbnz64 rt (BitVec.ofInt 19 wordDelta))
    else
      let b1 := bb.prependArm64Word (encodeB (BitVec.ofInt 26 wordDelta))
      b1.prependArm64Word (encodeCbz64 rt 2#19)
  | none =>
    if maxBackWords ≤ 262143 then
      (bb.prependArm64Word (encodeCbnz64 rt 0#19)).pushBackFixup tgt bFromEnd bFromEnd .arm64Cbnz64
    else
      let b1 := (bb.prependArm64Word (encodeB 0#26)).pushBackFixup tgt bFromEnd bFromEnd .arm64B26
      b1.prependArm64Word (encodeCbz64 rt 2#19)

theorem emitX64Jmp_suffixInv (bb : BackwardBuf) (tgt slotUpperBound : Nat) :
    BackwardSuffixInv (fun _ => False) bb (bb.emitX64Jmp tgt slotUpperBound) := by
  unfold emitX64Jmp
  dsimp only
  cases bb.labels.get? tgt with
  | some _ =>
    dsimp only
    split
    · exact BackwardSuffixInv.weaken (fun _ h => by cases h <;> assumption)
        ((prependU8_suffixInv _ _).trans (prependU8_suffixInv _ _))
    · exact BackwardSuffixInv.weaken (fun _ h => by cases h <;> assumption)
        ((prependU32LE_suffixInv _ _).trans (prependU8_suffixInv _ _))
  | none =>
    dsimp only
    split
    · exact BackwardSuffixInv.weaken (fun _ h => by rcases h with (h | h) | h <;> assumption)
        (((prependU8_suffixInv _ _).trans (prependU8_suffixInv _ _)).trans
          (pushBackFixup_suffixInv _ _ _ _ _))
    · exact BackwardSuffixInv.weaken (fun _ h => by rcases h with (h | h) | h <;> assumption)
        (((prependU32LE_suffixInv _ _).trans (prependU8_suffixInv _ _)).trans
          (pushBackFixup_suffixInv _ _ _ _ _))

theorem emitX64Jcc_suffixInv (bb : BackwardBuf) (cc : X64Cond) (tgt slotUpperBound : Nat) :
    BackwardSuffixInv (fun _ => False) bb (bb.emitX64Jcc cc tgt slotUpperBound) := by
  unfold emitX64Jcc
  dsimp only
  cases bb.labels.get? tgt with
  | some _ =>
    dsimp only
    split
    · exact BackwardSuffixInv.weaken (fun _ h => by cases h <;> assumption)
        ((prependU8_suffixInv _ _).trans (prependU8_suffixInv _ _))
    · exact BackwardSuffixInv.weaken (fun _ h => by rcases h with (h | h) | h <;> assumption)
        (((prependU32LE_suffixInv _ _).trans (prependU8_suffixInv _ _)).trans
          (prependU8_suffixInv _ _))
  | none =>
    dsimp only
    split
    · exact BackwardSuffixInv.weaken (fun _ h => by rcases h with (h | h) | h <;> assumption)
        (((prependU8_suffixInv _ _).trans (prependU8_suffixInv _ _)).trans
          (pushBackFixup_suffixInv _ _ _ _ _))
    · exact BackwardSuffixInv.weaken (fun _ h => by rcases h with ((h | h) | h) | h <;> assumption)
        ((((prependU32LE_suffixInv _ _).trans (prependU8_suffixInv _ _)).trans
          (prependU8_suffixInv _ _)).trans (pushBackFixup_suffixInv _ _ _ _ _))

theorem emitArm64Bcond_suffixInv (bb : BackwardBuf) (cond : BitVec 4) (tgt maxBackWords : Nat) :
    BackwardSuffixInv (fun _ => False) bb (bb.emitArm64Bcond cond tgt maxBackWords) := by
  unfold emitArm64Bcond
  dsimp only
  cases bb.labels.get? tgt with
  | some _ =>
    dsimp only
    split
    · exact prependArm64Word_suffixInv _ _
    · exact BackwardSuffixInv.weaken (fun _ h => by cases h <;> assumption)
        ((prependArm64Word_suffixInv _ _).trans (prependArm64Word_suffixInv _ _))
  | none =>
    dsimp only
    split
    · exact BackwardSuffixInv.weaken (fun _ h => by cases h <;> assumption)
        ((prependArm64Word_suffixInv _ _).trans (pushBackFixup_suffixInv _ _ _ _ _))
    · exact BackwardSuffixInv.weaken (fun _ h => by rcases h with (h | h) | h <;> assumption)
        (((prependArm64Word_suffixInv _ _).trans (pushBackFixup_suffixInv _ _ _ _ _)).trans
          (prependArm64Word_suffixInv _ _))

theorem emitArm64Cbz64_suffixInv (bb : BackwardBuf) (rt : BitVec 5) (tgt maxBackWords : Nat) :
    BackwardSuffixInv (fun _ => False) bb (bb.emitArm64Cbz64 rt tgt maxBackWords) := by
  unfold emitArm64Cbz64
  dsimp only
  cases bb.labels.get? tgt with
  | some _ =>
    dsimp only
    split
    · exact prependArm64Word_suffixInv _ _
    · exact BackwardSuffixInv.weaken (fun _ h => by cases h <;> assumption)
        ((prependArm64Word_suffixInv _ _).trans (prependArm64Word_suffixInv _ _))
  | none =>
    dsimp only
    split
    · exact BackwardSuffixInv.weaken (fun _ h => by cases h <;> assumption)
        ((prependArm64Word_suffixInv _ _).trans (pushBackFixup_suffixInv _ _ _ _ _))
    · exact BackwardSuffixInv.weaken (fun _ h => by rcases h with (h | h) | h <;> assumption)
        (((prependArm64Word_suffixInv _ _).trans (pushBackFixup_suffixInv _ _ _ _ _)).trans
          (prependArm64Word_suffixInv _ _))

/-! ### 2.6 Target Binding & In-Place Loop Back-Edge Patching (`bindTargetHere`) -/

/-- Patch a single pending loop back-edge `fx` in place when its target binds at `tgtFromEnd`. -/
def patchBackFixup (buf : ByteArray) (cap tgtFromEnd : Nat) (fx : BackFixup) : ByteArray :=
  let pfe := fx.patchFromEnd.toNat
  let rfe := fx.refFromEnd.toNat
  let disp : Int := (rfe : Int) - (tgtFromEnd : Int)
  if pfe ≤ cap then
    let pos := cap - pfe
    match fx.kind with
    | .x64Rel8 =>
      baSetU8 buf pos (Int8.ofInt disp).toUInt8
    | .x64Rel32 =>
      baWriteU32LE buf pos (Int32.ofInt disp).toUInt32
    | .arm64B26 =>
      let wordDelta := disp / 4
      baWriteU32LE buf pos (UInt32.ofBitVec (encodeB (BitVec.ofInt 26 wordDelta)))
    | .arm64Bl26 =>
      let wordDelta := disp / 4
      baWriteU32LE buf pos (UInt32.ofBitVec (encodeBl (BitVec.ofInt 26 wordDelta)))
    | .arm64Bcond19 =>
      let wordDelta := disp / 4
      let orig := baReadU32LE buf pos
      let cond : BitVec 4 := BitVec.extractLsb' 0 4 orig.toBitVec
      baWriteU32LE buf pos (UInt32.ofBitVec (encodeBcond cond (BitVec.ofInt 19 wordDelta)))
    | .arm64Cbz64 =>
      let wordDelta := disp / 4
      let orig := baReadU32LE buf pos
      let rt : BitVec 5 := BitVec.extractLsb' 0 5 orig.toBitVec
      baWriteU32LE buf pos (UInt32.ofBitVec (encodeCbz64 rt (BitVec.ofInt 19 wordDelta)))
    | .arm64Cbnz64 =>
      let wordDelta := disp / 4
      let orig := baReadU32LE buf pos
      let rt : BitVec 5 := BitVec.extractLsb' 0 5 orig.toBitVec
      baWriteU32LE buf pos (UInt32.ofBitVec (encodeCbnz64 rt (BitVec.ofInt 19 wordDelta)))
  else buf

@[simp] theorem patchBackFixup_size (buf : ByteArray) (cap tgtFromEnd : Nat) (fx : BackFixup) :
    (patchBackFixup buf cap tgtFromEnd fx).size = buf.size := by
  unfold patchBackFixup
  dsimp only
  split
  · cases fx.kind <;> simp
  · rfl

theorem patchBackFixup_get!_out (buf : ByteArray) (cap tgtFromEnd j : Nat) (fx : BackFixup)
    (hout : j < cap - fx.patchFromEnd.toNat ∨
            cap - fx.patchFromEnd.toNat + fx.kind.patchWidth ≤ j) :
    (patchBackFixup buf cap tgtFromEnd fx).get! j = buf.get! j := by
  unfold patchBackFixup
  dsimp only
  split
  · cases hk : fx.kind <;> simp only [hk, BackFixupKind.patchWidth] at hout ⊢
    · exact baSetU8_get!_ne _ _ _ _ (by omega)
    · exact baWriteU32LE_get!_out _ _ _ _ hout
    · exact baWriteU32LE_get!_out _ _ _ _ hout
    · exact baWriteU32LE_get!_out _ _ _ _ hout
    · exact baWriteU32LE_get!_out _ _ _ _ hout
    · exact baWriteU32LE_get!_out _ _ _ _ hout
    · exact baWriteU32LE_get!_out _ _ _ _ hout
  · rfl

/-- Drain all pending back-edge fixups chained from `idx` for a target binding at `tgtFromEnd`. -/
def drainBackFixupsLoop (fixups : Array BackFixup) (cap tgtFromEnd : Nat) :
    Nat → UInt32 → ByteArray → ByteArray
  | 0, _, buf => buf
  | fuel + 1, idx, buf =>
    if idx == ivarBottom then buf
    else if h : idx.toNat < fixups.size then
      let fx := fixups[idx.toNat]'h
      let buf' := patchBackFixup buf cap tgtFromEnd fx
      drainBackFixupsLoop fixups cap tgtFromEnd fuel fx.nextIdx buf'
    else buf

@[simp] theorem drainBackFixupsLoop_size (fixups : Array BackFixup) (cap tgtFromEnd : Nat) :
    ∀ fuel idx buf, (drainBackFixupsLoop fixups cap tgtFromEnd fuel idx buf).size = buf.size
  | 0, _, _ => rfl
  | fuel + 1, idx, buf => by
    unfold drainBackFixupsLoop
    split
    · rfl
    · split
      · rw [drainBackFixupsLoop_size, patchBackFixup_size]
      · rfl

/-- **Bind Target at Current `mcp` (`bindTargetHere`):**
    1. Records `tgt := (cap - mcp).toUInt32` in the Kripke-monotone `IVarSlab` (`labels`).
    2. Drains `tgt`'s pending loop back-edge chain in `O(waiters(tgt))` in place (`0` byte shifts!). -/
def bindTargetHere (bb : BackwardBuf) (tgt : Nat) : BackwardBuf :=
  let tgtFromEnd := bb.used
  let labels' := bb.labels.resolve tgt tgtFromEnd.toUInt32
  if hlt : tgt < bb.labels.cap then
    let head := baReadU32LE bb.waiters (4 * tgt)
    let buf' := drainBackFixupsLoop bb.backFixups bb.cap tgtFromEnd bb.backFixups.size head bb.buf
    let waiters' := baWriteU32LE bb.waiters (4 * tgt) ivarBottom
    { buf        := buf'
      cap        := bb.cap
      mcp        := bb.mcp
      hBufSize   := by rw [drainBackFixupsLoop_size, bb.hBufSize]
      hMcp       := bb.hMcp
      labels     := labels'
      waiters    := waiters'
      hWait      := by
        have hcap : labels'.cap = bb.labels.cap := by
          dsimp only [labels']; unfold IVarSlab.resolve; split <;> rfl
        rw [baWriteU32LE_size, bb.hWait, hcap]
      backFixups := bb.backFixups }
  else
    { bb with
      labels := labels'
      hWait  := by
        have hcap : labels'.cap = bb.labels.cap := by
          dsimp only [labels']; unfold IVarSlab.resolve; split <;> rfl
        rw [bb.hWait, hcap] }

@[simp] theorem bindTargetHere_used (bb : BackwardBuf) (tgt : Nat) :
    (bb.bindTargetHere tgt).used = bb.used := by
  unfold bindTargetHere used
  dsimp only
  split <;> rfl

theorem bindTargetHere_kripke_mono (bb : BackwardBuf) (tgt : Nat) :
    IVarSlab.Le bb.labels (bb.bindTargetHere tgt).labels := by
  unfold bindTargetHere
  dsimp only
  split <;> exact IVarSlab.le_resolve bb.labels tgt bb.used.toUInt32

/-- Predicate identifying suffix offsets touched by any entry in a list of `BackFixup`s. -/
def BackChainCovers (chain : List BackFixup) (fe : Nat) : Prop :=
  ∃ fx ∈ chain, fx.CoversFromEnd fe

/-- Inductive characterization of the concrete waiter chain starting at `idx` in `fixups`. -/
inductive BackWaiterChain (fixups : Array BackFixup) : UInt32 → List BackFixup → Prop where
  | nil : BackWaiterChain fixups ivarBottom []
  | cons {idx : UInt32} {fx : BackFixup} {rest : List BackFixup}
      (hne : idx ≠ ivarBottom)
      (hlt : idx.toNat < fixups.size)
      (hfx : fixups[idx.toNat]'hlt = fx)
      (hrest : BackWaiterChain fixups fx.nextIdx rest) :
      BackWaiterChain fixups idx (fx :: rest)

private theorem drainBackFixupsLoop_get!_out (fixups : Array BackFixup) (cap tgtFromEnd : Nat) :
    ∀ {idx : UInt32} {chain : List BackFixup} {fuel : Nat} {buf : ByteArray} {fe : Nat},
      BackWaiterChain fixups idx chain →
      chain.length ≤ fuel →
      1 ≤ fe → fe ≤ cap →
      ¬ BackChainCovers chain fe →
      (drainBackFixupsLoop fixups cap tgtFromEnd fuel idx buf).get! (cap - fe) = buf.get! (cap - fe) := by
  intro idx chain fuel buf fe hch hlen hfe1 hfecap hnot
  induction hch generalizing fuel buf with
  | nil =>
    cases fuel with
    | zero => rfl
    | succ f => simp [drainBackFixupsLoop]
  | @cons idx fx rest hne hlt hfx hrest ih =>
    cases fuel with
    | zero => simp at hlen
    | succ f =>
      unfold drainBackFixupsLoop
      have hneB : (idx == ivarBottom) = false := beq_false_of_ne hne
      simp only [hneB, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte, hfx]
      have hnotHead : ¬ fx.CoversFromEnd fe := fun hc => hnot ⟨fx, List.mem_cons_self .., hc⟩
      have hnotTail : ¬ BackChainCovers rest fe := fun ⟨g, hg, hc⟩ =>
        hnot ⟨g, List.mem_cons_of_mem _ hg, hc⟩
      rw [ih (by simp at hlen; omega) hnotTail]
      unfold BackFixup.CoversFromEnd at hnotHead
      by_cases hpf : fx.patchFromEnd.toNat ≤ cap
      · apply patchBackFixup_get!_out
        by_cases hlt1 : fx.patchFromEnd.toNat < fe
        · left; omega
        · right; omega
      · unfold patchBackFixup; simp [hpf]

/-- **`bindTargetHere` Suffix Invariance (`bindTargetHere_suffixInv`):**
    Binding `tgt` leaves every active byte outside `tgt`'s pending back-edge patch slots
    strictly untouched and preserves all previously bound labels Kripke-monotonically! -/
theorem bindTargetHere_suffixInv (bb : BackwardBuf) (tgt : Nat) (chain : List BackFixup)
    (hlt : tgt < bb.labels.cap)
    (hch : BackWaiterChain bb.backFixups (baReadU32LE bb.waiters (4 * tgt)) chain)
    (hlen : chain.length ≤ bb.backFixups.size) :
    BackwardSuffixInv (BackChainCovers chain) bb (bb.bindTargetHere tgt) := by
  refine ⟨by rw [bindTargetHere_used]; exact Nat.le_refl _,
          bindTargetHere_kripke_mono bb tgt, fun fe h1 hle hnot => ?_⟩
  unfold bindTargetHere
  simp only [hlt, ↓reduceDIte]
  unfold byteAtFromEnd
  dsimp only
  have hfecap : fe ≤ bb.cap := by unfold used at hle; have := bb.hMcp; omega
  exact drainBackFixupsLoop_get!_out bb.backFixups bb.cap bb.used hch hlen h1 hfecap hnot

/-! ### 2.7 Single-`memcpy` Final Extraction (`finalizeBackwardBuf`) -/

/-- Finalize a bottom-up `BackwardBuf` in ONE `O(codeSize)` C `memcpy`. -/
@[inline] def finalizeBackwardBuf (bb : BackwardBuf) : ByteArray :=
  copyRange bb.buf bb.mcp bb.cap

@[simp] theorem finalizeBackwardBuf_size (bb : BackwardBuf) :
    (finalizeBackwardBuf bb).size = bb.used := by
  unfold finalizeBackwardBuf used
  exact byteArray_extract_size bb.buf bb.mcp bb.cap bb.hMcp (by rw [bb.hBufSize]; exact Nat.le_refl _)

theorem finalizeBackwardBuf_get! (bb : BackwardBuf) (i : Nat) (hi : i < bb.used) :
    (finalizeBackwardBuf bb).get! i = bb.buf.get! (bb.mcp + i) := by
  unfold finalizeBackwardBuf
  exact byteArray_extract_get! bb.buf bb.mcp bb.cap i bb.hMcp (by rw [bb.hBufSize]; exact Nat.le_refl _) hi

/-- Every `SliceAtFromEnd bb startFromEnd slice` transfers directly to `CodeBuf.SliceAt` at
    `finalOff bb startFromEnd = (cap - mcp) - startFromEnd` in `finalizeBackwardBuf bb`! -/
theorem finalizeBackwardBuf_sliceAt (bb : BackwardBuf) (startFromEnd : Nat) (slice : List UInt8)
    (hs : SliceAtFromEnd bb startFromEnd slice) :
    CodeBuf.SliceAt (finalizeBackwardBuf bb) (bb.finalOff startFromEnd) slice := by
  unfold finalizeBackwardBuf finalOff
  have huse := hs.2.1
  have hlen := hs.1
  have hm := bb.hMcp
  unfold used at *
  have hbo : bb.mcp ≤ bb.cap - startFromEnd := by omega
  have hoe : bb.cap - startFromEnd + slice.length ≤ bb.cap := by omega
  have hsub : bb.cap - startFromEnd - bb.mcp = bb.cap - bb.mcp - startFromEnd := by omega
  rw [← hsub]
  exact byteArray_extract_sliceAt bb.buf bb.mcp bb.cap (bb.cap - startFromEnd) slice
    hbo hoe (by rw [bb.hBufSize]; exact Nat.le_refl _) hs.2.2

theorem finalizeBackwardBuf_baReadU32LE (bb : BackwardBuf) (startFromEnd : Nat)
    (h4 : 4 ≤ startFromEnd) (hle : startFromEnd ≤ bb.used) :
    baReadU32LE (finalizeBackwardBuf bb) (bb.finalOff startFromEnd) =
      baReadU32LE bb.buf (bb.cap - startFromEnd) := by
  unfold finalizeBackwardBuf finalOff
  have hm := bb.hMcp
  unfold used at *
  rw [byteArray_extract_baReadU32LE bb.buf bb.mcp bb.cap (bb.cap - bb.mcp - startFromEnd)
        hm (by rw [bb.hBufSize]; exact Nat.le_refl _) (by omega),
      show bb.mcp + (bb.cap - bb.mcp - startFromEnd) = bb.cap - startFromEnd by omega]

/-! ### 2.8 Universal Displacement Exactness Theorems (`forwardJmp_disp_exact`, `forwardJcc_disp_exact`, `arm64ForwardBcond_exact`, `backEdgePatch_disp_exact`) -/

private theorem sliceAtFromEnd_prependU8_cons (bb : BackwardBuf) (x : UInt8) (xs : List UInt8)
    (hxs : SliceAtFromEnd bb bb.used xs) :
    SliceAtFromEnd (bb.prependU8 x) (bb.used + 1) (x :: xs) := by
  have hinv := prependU8_suffixInv bb x
  have htail := hinv.transferSlice hxs (fun _ _ => False.elim)
  have hhead := prependU8_sliceAt bb x
  have hused := prependU8_used bb x
  have hcap : bb.used + 1 ≤ (bb.prependU8 x).cap := by
    have h1 : (bb.prependU8 x).used ≤ (bb.prependU8 x).cap := by unfold used; exact Nat.sub_le _ _
    omega
  refine ⟨by have := hxs.1; simp; omega, by rw [hused]; exact Nat.le_refl _,
          ⟨by rw [(bb.prependU8 x).hBufSize]; have := hxs.1; simp; omega, fun i hi => ?_⟩⟩
  cases i with
  | zero =>
    have h0 := hhead.2.2.2 0 (by simp)
    simpa using h0
  | succ k =>
    have hk : k < xs.length := by simp at hi; omega
    have h1 := htail.2.2.2 k hk
    have hidx : (bb.prependU8 x).cap - (bb.used + 1) + (k + 1) = (bb.prependU8 x).cap - bb.used + k := by
      omega
    rw [hidx, List.getElem_cons_succ]
    exact h1

/-- **1.0-Pass Forward x86-64 `JMP` Displacement Exactness (`forwardJmp_disp_exact`):**
    When `tgt` is already bound at `tgtFromEnd` in `bb`, `bb.emitX64Jmp tgt` immediately emits
    either 2-byte `0xEB disp8` (when `disp ∈ [-128, 127]`) or 5-byte `0xE9 disp32` with ZERO
    fixups. After ANY further emission satisfying `BackwardSuffixInv excl bb₁ bbFinal` (disjoint
    from this instruction's bytes) and single-`memcpy` `finalizeBackwardBuf bbFinal`:
    1. The exact `X64Encoder.jmpRel8` or `X64Encoder.jmpRel32` bytes appear at `insOff = finalOff bbFinal insStartFromEnd`.
    2. The finalized target offset satisfies `(insOff + insLen : Int) + disp.toInt = finalOff bbFinal tgtFromEnd`! -/
theorem forwardJmp_disp_exact (bb bbFinal : BackwardBuf) (excl : Nat → Prop)
    (tgt slotUpperBound : Nat) (tgtFromEnd : UInt32)
    (hget : bb.labels.get? tgt = some tgtFromEnd)
    (htgtLe : tgtFromEnd.toNat ≤ bb.used)
    (hinv : BackwardSuffixInv excl (bb.emitX64Jmp tgt slotUpperBound) bbFinal)
    (hdisp32Lo : -2147483648 ≤ (bb.used : Int) - (tgtFromEnd.toNat : Int))
    (hdisp32Hi : (bb.used : Int) - (tgtFromEnd.toNat : Int) ≤ 2147483647)
    (hdisj : ∀ k, k < (if -128 ≤ (bb.used : Int) - (tgtFromEnd.toNat : Int) &&
                          (bb.used : Int) - (tgtFromEnd.toNat : Int) ≤ 127 then 2 else 5) →
             ¬ excl (bb.used + (if -128 ≤ (bb.used : Int) - (tgtFromEnd.toNat : Int) &&
                                   (bb.used : Int) - (tgtFromEnd.toNat : Int) ≤ 127 then 2 else 5) - k)) :
    let disp : Int := (bb.used : Int) - (tgtFromEnd.toNat : Int)
    let code := finalizeBackwardBuf bbFinal
    if -128 ≤ disp && disp ≤ 127 then
      let d8 := Int8.ofInt disp
      let insOff := bbFinal.finalOff (bb.used + 2)
      CodeBuf.SliceAt code insOff ((jmpRel8 d8).map byteToU8) ∧
      ((insOff + 2 : Nat) : Int) + d8.toInt = (bbFinal.finalOff tgtFromEnd.toNat : Int)
    else
      let d32 := Int32.ofInt disp
      let insOff := bbFinal.finalOff (bb.used + 5)
      CodeBuf.SliceAt code insOff ((jmpRel32 d32).map byteToU8) ∧
      ((insOff + 5 : Nat) : Int) + d32.toInt = (bbFinal.finalOff tgtFromEnd.toNat : Int) := by
  dsimp only
  let disp : Int := (bb.used : Int) - (tgtFromEnd.toNat : Int)
  by_cases hshort : (-128 ≤ (bb.used : Int) - (tgtFromEnd.toNat : Int) &&
                     (bb.used : Int) - (tgtFromEnd.toNat : Int) ≤ 127) = true
  · simp only [hshort, ↓reduceIte]
    have hcr := (Bool.and_eq_true _ _).mp hshort
    have hlo : -128 ≤ disp := decide_eq_true_eq.mp hcr.1
    have hhi : disp ≤ 127 := decide_eq_true_eq.mp hcr.2
    have hemit : bb.emitX64Jmp tgt slotUpperBound = (bb.prependU8 (Int8.ofInt disp).toUInt8).prependU8 0xEB := by
      unfold emitX64Jmp; rw [hget]; simp [disp, hshort]
    have hsl1 : SliceAtFromEnd (bb.prependU8 (Int8.ofInt disp).toUInt8)
        (bb.prependU8 (Int8.ofInt disp).toUInt8).used [(Int8.ofInt disp).toUInt8] := by
      rw [prependU8_used]; exact prependU8_sliceAt bb _
    have hsl2 : SliceAtFromEnd (bb.emitX64Jmp tgt slotUpperBound) (bb.used + 2)
        ((jmpRel8 (Int8.ofInt disp)).map byteToU8) := by
      rw [hemit]
      have hbytes : ((jmpRel8 (Int8.ofInt disp)).map byteToU8) = [0xEB, (Int8.ofInt disp).toUInt8] := by
        unfold jmpRel8; simp only [List.map_cons, List.map_nil, byteToU8_ofNat_u8]; rfl
      rw [hbytes]
      simpa [prependU8_used, Nat.add_assoc] using
        sliceAtFromEnd_prependU8_cons (bb.prependU8 (Int8.ofInt disp).toUInt8) 0xEB _ hsl1
    have hfin := finalizeBackwardBuf_sliceAt bbFinal (bb.used + 2) _
      (hinv.transferSlice hsl2 (fun i hi => by
        have hlen : ((jmpRel8 (Int8.ofInt disp)).map byteToU8).length = 2 := rfl
        rw [hlen] at hi
        simpa [disp, hshort] using hdisj i (by simpa [disp, hshort] using hi)))
    refine ⟨hfin, ?_⟩
    have huse : bb.used + 2 ≤ bbFinal.used := by
      have h1 := hinv.1; rw [hemit, prependU8_used, prependU8_used] at h1; omega
    unfold finalOff
    rw [int8_ofInt_toInt_exact disp hlo hhi]
    omega
  · simp only [hshort, Bool.false_eq_true, ↓reduceIte]
    have hsf : (-128 ≤ disp && disp ≤ 127) = false := Bool.eq_false_iff.mpr hshort
    have hemit : bb.emitX64Jmp tgt slotUpperBound =
        (bb.prependU32LE (Int32.ofInt disp).toUInt32).prependU8 0xE9 := by
      unfold emitX64Jmp; rw [hget]; simp [disp, hsf]
    have hsl1 : SliceAtFromEnd (bb.prependU32LE (Int32.ofInt disp).toUInt32)
        (bb.prependU32LE (Int32.ofInt disp).toUInt32).used
        (CodeBuf.u32LEBytes (Int32.ofInt disp).toUInt32) := by
      rw [prependU32LE_used]; exact prependU32LE_sliceAt bb _
    have hbytes : ((jmpRel32 (Int32.ofInt disp)).map byteToU8) =
        0xE9 :: CodeBuf.u32LEBytes (Int32.ofInt disp).toUInt32 := by
      unfold jmpRel32 le32i
      simp only [List.cons_append, List.nil_append, List.map_cons, byteToU8_le32_eq_u32LEBytes]
      rfl
    have hsl2 : SliceAtFromEnd (bb.emitX64Jmp tgt slotUpperBound) (bb.used + 5)
        ((jmpRel32 (Int32.ofInt disp)).map byteToU8) := by
      rw [hemit, hbytes]
      simpa [prependU32LE_used, Nat.add_assoc] using
        sliceAtFromEnd_prependU8_cons (bb.prependU32LE (Int32.ofInt disp).toUInt32) 0xE9 _ hsl1
    have hfin := finalizeBackwardBuf_sliceAt bbFinal (bb.used + 5) _
      (hinv.transferSlice hsl2 (fun i hi => by
        have hlen : ((jmpRel32 (Int32.ofInt disp)).map byteToU8).length = 5 := rfl
        rw [hlen] at hi
        simpa [disp, hsf] using hdisj i (by simpa [disp, hsf] using hi)))
    refine ⟨hfin, ?_⟩
    have huse : bb.used + 5 ≤ bbFinal.used := by
      have h1 := hinv.1; rw [hemit, prependU8_used, prependU32LE_used] at h1; omega
    unfold finalOff
    rw [int32_ofInt_toInt_exact disp hdisp32Lo hdisp32Hi]
    omega

/-- **1.0-Pass Forward x86-64 `Jcc` Displacement Exactness (`forwardJcc_disp_exact`):**
    Exact 2-byte `X64Encoder.jccRel8` or 6-byte `X64Encoder.jccRel32` encoding and target-offset
    preservation after arbitrary subsequent emission + `finalizeBackwardBuf` (`0` Pass-2 copy!). -/
theorem forwardJcc_disp_exact (bb bbFinal : BackwardBuf) (excl : Nat → Prop)
    (cc : X64Cond) (tgt slotUpperBound : Nat) (tgtFromEnd : UInt32)
    (hget : bb.labels.get? tgt = some tgtFromEnd)
    (htgtLe : tgtFromEnd.toNat ≤ bb.used)
    (hinv : BackwardSuffixInv excl (bb.emitX64Jcc cc tgt slotUpperBound) bbFinal)
    (hdisp32Lo : -2147483648 ≤ (bb.used : Int) - (tgtFromEnd.toNat : Int))
    (hdisp32Hi : (bb.used : Int) - (tgtFromEnd.toNat : Int) ≤ 2147483647)
    (hdisj : ∀ k, k < (if -128 ≤ (bb.used : Int) - (tgtFromEnd.toNat : Int) &&
                          (bb.used : Int) - (tgtFromEnd.toNat : Int) ≤ 127 then 2 else 6) →
             ¬ excl (bb.used + (if -128 ≤ (bb.used : Int) - (tgtFromEnd.toNat : Int) &&
                                   (bb.used : Int) - (tgtFromEnd.toNat : Int) ≤ 127 then 2 else 6) - k)) :
    let disp : Int := (bb.used : Int) - (tgtFromEnd.toNat : Int)
    let code := finalizeBackwardBuf bbFinal
    if -128 ≤ disp && disp ≤ 127 then
      let d8 := Int8.ofInt disp
      let insOff := bbFinal.finalOff (bb.used + 2)
      CodeBuf.SliceAt code insOff ((jccRel8 cc d8).map byteToU8) ∧
      ((insOff + 2 : Nat) : Int) + d8.toInt = (bbFinal.finalOff tgtFromEnd.toNat : Int)
    else
      let d32 := Int32.ofInt disp
      let insOff := bbFinal.finalOff (bb.used + 6)
      CodeBuf.SliceAt code insOff ((jccRel32 cc d32).map byteToU8) ∧
      ((insOff + 6 : Nat) : Int) + d32.toInt = (bbFinal.finalOff tgtFromEnd.toNat : Int) := by
  dsimp only
  let disp : Int := (bb.used : Int) - (tgtFromEnd.toNat : Int)
  by_cases hshort : (-128 ≤ (bb.used : Int) - (tgtFromEnd.toNat : Int) &&
                     (bb.used : Int) - (tgtFromEnd.toNat : Int) ≤ 127) = true
  · simp only [hshort, ↓reduceIte]
    have hcr := (Bool.and_eq_true _ _).mp hshort
    have hlo : -128 ≤ disp := decide_eq_true_eq.mp hcr.1
    have hhi : disp ≤ 127 := decide_eq_true_eq.mp hcr.2
    let opc8 := byteToU8 (BitVec.ofNat 8 (0x70 + cc.code))
    have hemit : bb.emitX64Jcc cc tgt slotUpperBound =
        (bb.prependU8 (Int8.ofInt disp).toUInt8).prependU8 opc8 := by
      unfold emitX64Jcc; rw [hget]; simp [disp, hshort, opc8]
    have hsl1 : SliceAtFromEnd (bb.prependU8 (Int8.ofInt disp).toUInt8)
        (bb.prependU8 (Int8.ofInt disp).toUInt8).used [(Int8.ofInt disp).toUInt8] := by
      rw [prependU8_used]; exact prependU8_sliceAt bb _
    have hbytes : ((jccRel8 cc (Int8.ofInt disp)).map byteToU8) = [opc8, (Int8.ofInt disp).toUInt8] := by
      unfold jccRel8; simp only [List.map_cons, List.map_nil, byteToU8_ofNat_u8, opc8]
    have hsl2 : SliceAtFromEnd (bb.emitX64Jcc cc tgt slotUpperBound) (bb.used + 2)
        ((jccRel8 cc (Int8.ofInt disp)).map byteToU8) := by
      rw [hemit, hbytes]
      simpa [prependU8_used, Nat.add_assoc] using
        sliceAtFromEnd_prependU8_cons (bb.prependU8 (Int8.ofInt disp).toUInt8) opc8 _ hsl1
    have hfin := finalizeBackwardBuf_sliceAt bbFinal (bb.used + 2) _
      (hinv.transferSlice hsl2 (fun i hi => by
        have hlen : ((jccRel8 cc (Int8.ofInt disp)).map byteToU8).length = 2 := rfl
        rw [hlen] at hi
        simpa [disp, hshort] using hdisj i (by simpa [disp, hshort] using hi)))
    refine ⟨hfin, ?_⟩
    have huse : bb.used + 2 ≤ bbFinal.used := by
      have h1 := hinv.1; rw [hemit, prependU8_used, prependU8_used] at h1; omega
    unfold finalOff
    rw [int8_ofInt_toInt_exact disp hlo hhi]
    omega
  · simp only [hshort, Bool.false_eq_true, ↓reduceIte]
    have hsf : (-128 ≤ disp && disp ≤ 127) = false := Bool.eq_false_iff.mpr hshort
    let opc32 := byteToU8 (BitVec.ofNat 8 (0x80 + cc.code))
    have hemit : bb.emitX64Jcc cc tgt slotUpperBound =
        ((bb.prependU32LE (Int32.ofInt disp).toUInt32).prependU8 opc32).prependU8 0x0F := by
      unfold emitX64Jcc; rw [hget]; simp [disp, hsf, opc32]
    have hsl1 : SliceAtFromEnd (bb.prependU32LE (Int32.ofInt disp).toUInt32)
        (bb.prependU32LE (Int32.ofInt disp).toUInt32).used
        (CodeBuf.u32LEBytes (Int32.ofInt disp).toUInt32) := by
      rw [prependU32LE_used]; exact prependU32LE_sliceAt bb _
    have hsl2 := sliceAtFromEnd_prependU8_cons (bb.prependU32LE (Int32.ofInt disp).toUInt32) opc32 _ hsl1
    have hsl2' : SliceAtFromEnd ((bb.prependU32LE (Int32.ofInt disp).toUInt32).prependU8 opc32)
        ((bb.prependU32LE (Int32.ofInt disp).toUInt32).prependU8 opc32).used
        (opc32 :: CodeBuf.u32LEBytes (Int32.ofInt disp).toUInt32) := by
      rw [prependU8_used]; exact hsl2
    have hbytes : ((jccRel32 cc (Int32.ofInt disp)).map byteToU8) =
        0x0F :: opc32 :: CodeBuf.u32LEBytes (Int32.ofInt disp).toUInt32 := by
      unfold jccRel32 le32i
      simp only [List.cons_append, List.nil_append, List.map_cons, byteToU8_le32_eq_u32LEBytes, opc32]
      rfl
    have hsl3 : SliceAtFromEnd (bb.emitX64Jcc cc tgt slotUpperBound) (bb.used + 6)
        ((jccRel32 cc (Int32.ofInt disp)).map byteToU8) := by
      rw [hemit, hbytes]
      simpa [prependU8_used, prependU32LE_used, Nat.add_assoc] using
        sliceAtFromEnd_prependU8_cons ((bb.prependU32LE (Int32.ofInt disp).toUInt32).prependU8 opc32) 0x0F _ hsl2'
    have hfin := finalizeBackwardBuf_sliceAt bbFinal (bb.used + 6) _
      (hinv.transferSlice hsl3 (fun i hi => by
        have hlen : ((jccRel32 cc (Int32.ofInt disp)).map byteToU8).length = 6 := rfl
        rw [hlen] at hi
        simpa [disp, hsf] using hdisj i (by simpa [disp, hsf] using hi)))
    refine ⟨hfin, ?_⟩
    have huse : bb.used + 6 ≤ bbFinal.used := by
      have h1 := hinv.1; rw [hemit, prependU8_used, prependU8_used, prependU32LE_used] at h1; omega
    unfold finalOff
    rw [int32_ofInt_toInt_exact disp hdisp32Lo hdisp32Hi]
    omega

/-- **1.0-Pass Forward ARM64 `B.cond` Exact Encoding & Zero-Veneer Target Preservation (`arm64ForwardBcond_exact`):**
    When `tgt` is already bound at 4-byte-aligned `tgtFromEnd` in 4-byte-aligned `bb`:
    - If `wordDelta ∈ [-262144, 262143]` (`±1 MiB`): emits 1 word `encodeBcond cond imm19` at
      `insOff = finalOff bbFinal (bb.used + 4)` with `insOff + 4 * imm19.toInt = finalOff bbFinal tgtFromEnd`!
    - Else (up to `±128 MiB`): emits 2 words `[encodeBcond (cond ^^^ 1#4) 2#19, encodeB imm26]` at
      `insOff = finalOff bbFinal (bb.used + 8)` so `!cond` skips +8 bytes to `insOff + 8` and
      `cond` falls through to `insOff + 4` and branches by `4 * imm26.toInt` straight to
      `finalOff bbFinal tgtFromEnd` (`0` veneer islands, `0` fixups!)! -/
theorem arm64ForwardBcond_exact (bb bbFinal : BackwardBuf) (excl : Nat → Prop)
    (cond : BitVec 4) (tgt maxBackWords : Nat) (tgtFromEnd : UInt32)
    (hget : bb.labels.get? tgt = some tgtFromEnd)
    (htgtLe : tgtFromEnd.toNat ≤ bb.used)
    (halign1 : bb.used % 4 = 0)
    (halign2 : tgtFromEnd.toNat % 4 = 0)
    (hinv : BackwardSuffixInv excl (bb.emitArm64Bcond cond tgt maxBackWords) bbFinal)
    (hwd26Lo : -33554432 ≤ (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4)
    (hwd26Hi : (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4 ≤ 33554431)
    (hdisj : ∀ k, k < (if -262144 ≤ (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4 &&
                          (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4 ≤ 262143 then 4 else 8) →
             ¬ excl (bb.used + (if -262144 ≤ (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4 &&
                                   (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4 ≤ 262143 then 4 else 8) - k)) :
    let wordDelta : Int := (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4
    let code := finalizeBackwardBuf bbFinal
    if -262144 ≤ wordDelta && wordDelta ≤ 262143 then
      let imm19 := BitVec.ofInt 19 wordDelta
      let insOff := bbFinal.finalOff (bb.used + 4)
      baReadU32LE code insOff = UInt32.ofBitVec (encodeBcond cond imm19) ∧
      (insOff : Int) + 4 * imm19.toInt = (bbFinal.finalOff tgtFromEnd.toNat : Int)
    else
      let imm26 := BitVec.ofInt 26 wordDelta
      let insOff := bbFinal.finalOff (bb.used + 8)
      baReadU32LE code insOff = UInt32.ofBitVec (encodeBcond (cond ^^^ 1#4) 2#19) ∧
      baReadU32LE code (insOff + 4) = UInt32.ofBitVec (encodeB imm26) ∧
      ((insOff + 4 : Nat) : Int) + 4 * imm26.toInt = (bbFinal.finalOff tgtFromEnd.toNat : Int) := by
  dsimp only
  let wordDelta : Int := (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4
  have hmul4 : 4 * wordDelta = ((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int) := by omega
  by_cases hnear : (-262144 ≤ (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4 &&
                    (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4 ≤ 262143) = true
  · simp only [hnear, ↓reduceIte]
    have hcr := (Bool.and_eq_true _ _).mp hnear
    have hlo : -262144 ≤ wordDelta := decide_eq_true_eq.mp hcr.1
    have hhi : wordDelta ≤ 262143 := decide_eq_true_eq.mp hcr.2
    let w := UInt32.ofBitVec (encodeBcond cond (BitVec.ofInt 19 wordDelta))
    have hemit : bb.emitArm64Bcond cond tgt maxBackWords = bb.prependU32LE w := by
      unfold emitArm64Bcond prependArm64Word
      dsimp only
      rw [hget]
      dsimp only
      simp only [hnear, ↓reduceIte]
      rfl
    have hsl1 : SliceAtFromEnd (bb.emitArm64Bcond cond tgt maxBackWords) (bb.used + 4) (CodeBuf.u32LEBytes w) := by
      rw [hemit]; exact prependU32LE_sliceAt bb w
    have hfin := finalizeBackwardBuf_sliceAt bbFinal (bb.used + 4) _
      (hinv.transferSlice hsl1 (fun i hi => by
        have hlen : (CodeBuf.u32LEBytes w).length = 4 := rfl
        rw [hlen] at hi
        have hdj := hdisj i (by simp only [hnear, ↓reduceIte]; exact hi)
        simp only [hnear, ↓reduceIte] at hdj
        exact hdj))
    have hread : baReadU32LE (finalizeBackwardBuf bbFinal) (bbFinal.finalOff (bb.used + 4)) = w := by
      unfold baReadU32LE
      have h4 : bbFinal.finalOff (bb.used + 4) + 4 ≤ (finalizeBackwardBuf bbFinal).size := by
        simpa [CodeBuf.u32LEBytes] using hfin.1
      simp only [h4, ↓reduceIte]
      have := CodeBuf.readU32LE_of_sliceAt hfin
      simpa [Sbpf.readU32LE] using this
    refine ⟨hread, ?_⟩
    have huse : bb.used + 4 ≤ bbFinal.used := by
      have h1 := hinv.1; rw [hemit, prependU32LE_used] at h1; omega
    unfold finalOff
    rw [bv19_ofInt_toInt_exact wordDelta hlo hhi]
    omega
  · simp only [hnear, Bool.false_eq_true, ↓reduceIte]
    have hnf : (-262144 ≤ (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4 &&
                (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4 ≤ 262143) = false :=
      Bool.eq_false_iff.mpr hnear
    let wB := UInt32.ofBitVec (encodeB (BitVec.ofInt 26 wordDelta))
    let wInv := UInt32.ofBitVec (encodeBcond (cond ^^^ 1#4) 2#19)
    have hemit : bb.emitArm64Bcond cond tgt maxBackWords = (bb.prependU32LE wB).prependU32LE wInv := by
      unfold emitArm64Bcond prependArm64Word
      dsimp only
      rw [hget]
      dsimp only
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      rfl
    have hslB0 : SliceAtFromEnd (bb.prependU32LE wB) (bb.used + 4) (CodeBuf.u32LEBytes wB) :=
      prependU32LE_sliceAt bb wB
    have hslB1 : SliceAtFromEnd (bb.emitArm64Bcond cond tgt maxBackWords) (bb.used + 4) (CodeBuf.u32LEBytes wB) := by
      rw [hemit]
      exact (prependU32LE_suffixInv _ wInv).transferSlice hslB0 (fun _ _ => False.elim)
    have hslInv1 : SliceAtFromEnd (bb.emitArm64Bcond cond tgt maxBackWords) (bb.used + 8) (CodeBuf.u32LEBytes wInv) := by
      rw [hemit]
      simpa [prependU32LE_used, Nat.add_assoc] using prependU32LE_sliceAt (bb.prependU32LE wB) wInv
    have hfinInv := finalizeBackwardBuf_sliceAt bbFinal (bb.used + 8) _
      (hinv.transferSlice hslInv1 (fun i hi => by
        have hlen : (CodeBuf.u32LEBytes wInv).length = 4 := rfl
        rw [hlen] at hi
        have hdj := hdisj i (by simp only [hnf, Bool.false_eq_true, ↓reduceIte]; omega)
        simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hdj
        exact hdj))
    have hfinB := finalizeBackwardBuf_sliceAt bbFinal (bb.used + 4) _
      (hinv.transferSlice hslB1 (fun i hi => by
        have hlen : (CodeBuf.u32LEBytes wB).length = 4 := rfl
        rw [hlen] at hi
        have hdj := hdisj (i + 4) (by simp only [hnf, Bool.false_eq_true, ↓reduceIte]; omega)
        simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hdj
        rwa [show bb.used + 8 - (i + 4) = bb.used + 4 - i by omega] at hdj))
    have huse : bb.used + 8 ≤ bbFinal.used := by
      have h1 := hinv.1; rw [hemit, prependU32LE_used, prependU32LE_used] at h1; omega
    have hoff4 : bbFinal.finalOff (bb.used + 8) + 4 = bbFinal.finalOff (bb.used + 4) := by
      unfold finalOff; omega
    have hreadInv : baReadU32LE (finalizeBackwardBuf bbFinal) (bbFinal.finalOff (bb.used + 8)) = wInv := by
      unfold baReadU32LE
      have h4 : bbFinal.finalOff (bb.used + 8) + 4 ≤ (finalizeBackwardBuf bbFinal).size := by
        simpa [CodeBuf.u32LEBytes] using hfinInv.1
      simp only [h4, ↓reduceIte]
      simpa [Sbpf.readU32LE] using CodeBuf.readU32LE_of_sliceAt hfinInv
    have hreadB : baReadU32LE (finalizeBackwardBuf bbFinal) (bbFinal.finalOff (bb.used + 8) + 4) = wB := by
      rw [hoff4]
      unfold baReadU32LE
      have h4 : bbFinal.finalOff (bb.used + 4) + 4 ≤ (finalizeBackwardBuf bbFinal).size := by
        simpa [CodeBuf.u32LEBytes] using hfinB.1
      simp only [h4, ↓reduceIte]
      simpa [Sbpf.readU32LE] using CodeBuf.readU32LE_of_sliceAt hfinB
    refine ⟨hreadInv, hreadB, ?_⟩
    unfold finalOff
    rw [bv26_ofInt_toInt_exact wordDelta hwd26Lo hwd26Hi]
    omega

/-- **1.0-Pass Forward ARM64 `CBZ Xt` Exact Encoding & Zero-Veneer Target Preservation (`arm64ForwardCbz_exact`).** -/
theorem arm64ForwardCbz_exact (bb bbFinal : BackwardBuf) (excl : Nat → Prop)
    (rt : BitVec 5) (tgt maxBackWords : Nat) (tgtFromEnd : UInt32)
    (hget : bb.labels.get? tgt = some tgtFromEnd)
    (htgtLe : tgtFromEnd.toNat ≤ bb.used)
    (halign1 : bb.used % 4 = 0)
    (halign2 : tgtFromEnd.toNat % 4 = 0)
    (hinv : BackwardSuffixInv excl (bb.emitArm64Cbz64 rt tgt maxBackWords) bbFinal)
    (hwd26Lo : -33554432 ≤ (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4)
    (hwd26Hi : (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4 ≤ 33554431)
    (hdisj : ∀ k, k < (if -262144 ≤ (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4 &&
                          (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4 ≤ 262143 then 4 else 8) →
             ¬ excl (bb.used + (if -262144 ≤ (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4 &&
                                   (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4 ≤ 262143 then 4 else 8) - k)) :
    let wordDelta : Int := (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4
    let code := finalizeBackwardBuf bbFinal
    if -262144 ≤ wordDelta && wordDelta ≤ 262143 then
      let imm19 := BitVec.ofInt 19 wordDelta
      let insOff := bbFinal.finalOff (bb.used + 4)
      baReadU32LE code insOff = UInt32.ofBitVec (encodeCbz64 rt imm19) ∧
      (insOff : Int) + 4 * imm19.toInt = (bbFinal.finalOff tgtFromEnd.toNat : Int)
    else
      let imm26 := BitVec.ofInt 26 wordDelta
      let insOff := bbFinal.finalOff (bb.used + 8)
      baReadU32LE code insOff = UInt32.ofBitVec (encodeCbnz64 rt 2#19) ∧
      baReadU32LE code (insOff + 4) = UInt32.ofBitVec (encodeB imm26) ∧
      ((insOff + 4 : Nat) : Int) + 4 * imm26.toInt = (bbFinal.finalOff tgtFromEnd.toNat : Int) := by
  dsimp only
  let wordDelta : Int := (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4
  have hmul4 : 4 * wordDelta = ((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int) := by omega
  by_cases hnear : (-262144 ≤ (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4 &&
                    (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4 ≤ 262143) = true
  · simp only [hnear, ↓reduceIte]
    have hcr := (Bool.and_eq_true _ _).mp hnear
    have hlo : -262144 ≤ wordDelta := decide_eq_true_eq.mp hcr.1
    have hhi : wordDelta ≤ 262143 := decide_eq_true_eq.mp hcr.2
    let w := UInt32.ofBitVec (encodeCbz64 rt (BitVec.ofInt 19 wordDelta))
    have hemit : bb.emitArm64Cbz64 rt tgt maxBackWords = bb.prependU32LE w := by
      unfold emitArm64Cbz64 prependArm64Word
      dsimp only
      rw [hget]
      dsimp only
      simp only [hnear, ↓reduceIte]
      rfl
    have hsl1 : SliceAtFromEnd (bb.emitArm64Cbz64 rt tgt maxBackWords) (bb.used + 4) (CodeBuf.u32LEBytes w) := by
      rw [hemit]; exact prependU32LE_sliceAt bb w
    have hfin := finalizeBackwardBuf_sliceAt bbFinal (bb.used + 4) _
      (hinv.transferSlice hsl1 (fun i hi => by
        have hlen : (CodeBuf.u32LEBytes w).length = 4 := rfl
        rw [hlen] at hi
        have hdj := hdisj i (by simp only [hnear, ↓reduceIte]; exact hi)
        simp only [hnear, ↓reduceIte] at hdj
        exact hdj))
    have hread : baReadU32LE (finalizeBackwardBuf bbFinal) (bbFinal.finalOff (bb.used + 4)) = w := by
      unfold baReadU32LE
      have h4 : bbFinal.finalOff (bb.used + 4) + 4 ≤ (finalizeBackwardBuf bbFinal).size := by
        simpa [CodeBuf.u32LEBytes] using hfin.1
      simp only [h4, ↓reduceIte]
      simpa [Sbpf.readU32LE] using CodeBuf.readU32LE_of_sliceAt hfin
    refine ⟨hread, ?_⟩
    have huse : bb.used + 4 ≤ bbFinal.used := by
      have h1 := hinv.1; rw [hemit, prependU32LE_used] at h1; omega
    unfold finalOff
    rw [bv19_ofInt_toInt_exact wordDelta hlo hhi]
    omega
  · simp only [hnear, Bool.false_eq_true, ↓reduceIte]
    have hnf : (-262144 ≤ (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4 &&
                (((bb.used + 4 : Nat) : Int) - (tgtFromEnd.toNat : Int)) / 4 ≤ 262143) = false :=
      Bool.eq_false_iff.mpr hnear
    let wB := UInt32.ofBitVec (encodeB (BitVec.ofInt 26 wordDelta))
    let wInv := UInt32.ofBitVec (encodeCbnz64 rt 2#19)
    have hemit : bb.emitArm64Cbz64 rt tgt maxBackWords = (bb.prependU32LE wB).prependU32LE wInv := by
      unfold emitArm64Cbz64 prependArm64Word
      dsimp only
      rw [hget]
      dsimp only
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      rfl
    have hslB0 : SliceAtFromEnd (bb.prependU32LE wB) (bb.used + 4) (CodeBuf.u32LEBytes wB) :=
      prependU32LE_sliceAt bb wB
    have hslB1 : SliceAtFromEnd (bb.emitArm64Cbz64 rt tgt maxBackWords) (bb.used + 4) (CodeBuf.u32LEBytes wB) := by
      rw [hemit]
      exact (prependU32LE_suffixInv _ wInv).transferSlice hslB0 (fun _ _ => False.elim)
    have hslInv1 : SliceAtFromEnd (bb.emitArm64Cbz64 rt tgt maxBackWords) (bb.used + 8) (CodeBuf.u32LEBytes wInv) := by
      rw [hemit]
      simpa [prependU32LE_used, Nat.add_assoc] using prependU32LE_sliceAt (bb.prependU32LE wB) wInv
    have hfinInv := finalizeBackwardBuf_sliceAt bbFinal (bb.used + 8) _
      (hinv.transferSlice hslInv1 (fun i hi => by
        have hlen : (CodeBuf.u32LEBytes wInv).length = 4 := rfl
        rw [hlen] at hi
        have hdj := hdisj i (by simp only [hnf, Bool.false_eq_true, ↓reduceIte]; omega)
        simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hdj
        exact hdj))
    have hfinB := finalizeBackwardBuf_sliceAt bbFinal (bb.used + 4) _
      (hinv.transferSlice hslB1 (fun i hi => by
        have hlen : (CodeBuf.u32LEBytes wB).length = 4 := rfl
        rw [hlen] at hi
        have hdj := hdisj (i + 4) (by simp only [hnf, Bool.false_eq_true, ↓reduceIte]; omega)
        simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hdj
        rwa [show bb.used + 8 - (i + 4) = bb.used + 4 - i by omega] at hdj))
    have huse : bb.used + 8 ≤ bbFinal.used := by
      have h1 := hinv.1; rw [hemit, prependU32LE_used, prependU32LE_used] at h1; omega
    have hoff4 : bbFinal.finalOff (bb.used + 8) + 4 = bbFinal.finalOff (bb.used + 4) := by
      unfold finalOff; omega
    have hreadInv : baReadU32LE (finalizeBackwardBuf bbFinal) (bbFinal.finalOff (bb.used + 8)) = wInv := by
      unfold baReadU32LE
      have h4 : bbFinal.finalOff (bb.used + 8) + 4 ≤ (finalizeBackwardBuf bbFinal).size := by
        simpa [CodeBuf.u32LEBytes] using hfinInv.1
      simp only [h4, ↓reduceIte]
      simpa [Sbpf.readU32LE] using CodeBuf.readU32LE_of_sliceAt hfinInv
    have hreadB : baReadU32LE (finalizeBackwardBuf bbFinal) (bbFinal.finalOff (bb.used + 8) + 4) = wB := by
      rw [hoff4]
      unfold baReadU32LE
      have h4 : bbFinal.finalOff (bb.used + 4) + 4 ≤ (finalizeBackwardBuf bbFinal).size := by
        simpa [CodeBuf.u32LEBytes] using hfinB.1
      simp only [h4, ↓reduceIte]
      simpa [Sbpf.readU32LE] using CodeBuf.readU32LE_of_sliceAt hfinB
    refine ⟨hreadInv, hreadB, ?_⟩
    unfold finalOff
    rw [bv26_ofInt_toInt_exact wordDelta hwd26Lo hwd26Hi]
    omega

/-- Pairwise disjointness of patch slots along a back-edge waiter chain. -/
def BackChainDisjoint : List BackFixup → Prop
  | [] => True
  | fx :: rest =>
    (∀ g ∈ rest, ∀ fe, fx.CoversFromEnd fe → ¬ g.CoversFromEnd fe) ∧
    BackChainDisjoint rest

/-- Exact expected patched bytes for one back-edge fixup `fx` targeting `tgtFromEnd` given its
    pre-patch 32-bit word `origWord` (needed only to preserve ARM64 `cond`/`rt` bits). -/
def patchedBackBytes (origWord : UInt32) (tgtFromEnd : Nat) (fx : BackFixup) : List UInt8 :=
  let disp : Int := (fx.refFromEnd.toNat : Int) - (tgtFromEnd : Int)
  match fx.kind with
  | .x64Rel8 => [(Int8.ofInt disp).toUInt8]
  | .x64Rel32 => CodeBuf.u32LEBytes (Int32.ofInt disp).toUInt32
  | .arm64B26 => CodeBuf.u32LEBytes (UInt32.ofBitVec (encodeB (BitVec.ofInt 26 (disp / 4))))
  | .arm64Bl26 => CodeBuf.u32LEBytes (UInt32.ofBitVec (encodeBl (BitVec.ofInt 26 (disp / 4))))
  | .arm64Bcond19 =>
    let cond : BitVec 4 := BitVec.extractLsb' 0 4 origWord.toBitVec
    CodeBuf.u32LEBytes (UInt32.ofBitVec (encodeBcond cond (BitVec.ofInt 19 (disp / 4))))
  | .arm64Cbz64 =>
    let rt : BitVec 5 := BitVec.extractLsb' 0 5 origWord.toBitVec
    CodeBuf.u32LEBytes (UInt32.ofBitVec (encodeCbz64 rt (BitVec.ofInt 19 (disp / 4))))
  | .arm64Cbnz64 =>
    let rt : BitVec 5 := BitVec.extractLsb' 0 5 origWord.toBitVec
    CodeBuf.u32LEBytes (UInt32.ofBitVec (encodeCbnz64 rt (BitVec.ofInt 19 (disp / 4))))

private theorem patchedBackBytes_length (origWord : UInt32) (tgtFromEnd : Nat) (fx : BackFixup) :
    (patchedBackBytes origWord tgtFromEnd fx).length = fx.kind.patchWidth := by
  unfold patchedBackBytes BackFixupKind.patchWidth
  cases fx.kind <;> rfl

private theorem patchBackFixup_sliceAt_self (buf : ByteArray) (cap tgtFromEnd : Nat) (fx : BackFixup)
    (hsz : buf.size = cap)
    (hw : fx.kind.patchWidth ≤ fx.patchFromEnd.toNat)
    (hle : fx.patchFromEnd.toNat ≤ cap) :
    CodeBuf.SliceAt (patchBackFixup buf cap tgtFromEnd fx) (cap - fx.patchFromEnd.toNat)
      (patchedBackBytes (baReadU32LE buf (cap - fx.patchFromEnd.toNat)) tgtFromEnd fx) := by
  unfold patchBackFixup patchedBackBytes
  simp only [hle, ↓reduceIte]
  cases hk : fx.kind <;> simp only [hk, BackFixupKind.patchWidth] at hw ⊢
  · refine ⟨by simp [baSetU8_size, hsz]; omega, fun i hi => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [Nat.add_zero, List.getElem_cons_zero]
    exact baSetU8_get!_self buf (cap - fx.patchFromEnd.toNat) _ (by rw [hsz]; omega)
  · exact baWriteU32LE_sliceAt_self buf (cap - fx.patchFromEnd.toNat) _ (by rw [hsz]; omega)
  · exact baWriteU32LE_sliceAt_self buf (cap - fx.patchFromEnd.toNat) _ (by rw [hsz]; omega)
  · exact baWriteU32LE_sliceAt_self buf (cap - fx.patchFromEnd.toNat) _ (by rw [hsz]; omega)
  · exact baWriteU32LE_sliceAt_self buf (cap - fx.patchFromEnd.toNat) _ (by rw [hsz]; omega)
  · exact baWriteU32LE_sliceAt_self buf (cap - fx.patchFromEnd.toNat) _ (by rw [hsz]; omega)
  · exact baWriteU32LE_sliceAt_self buf (cap - fx.patchFromEnd.toNat) _ (by rw [hsz]; omega)

private theorem drainBackFixupsLoop_resolves_all (fixups : Array BackFixup) (cap tgtFromEnd : Nat) :
    ∀ {idx : UInt32} {chain : List BackFixup} {fuel : Nat} {buf : ByteArray},
      buf.size = cap →
      BackWaiterChain fixups idx chain →
      BackChainDisjoint chain →
      chain.length ≤ fuel →
      (∀ fx ∈ chain, fx.kind.patchWidth ≤ fx.patchFromEnd.toNat ∧ fx.patchFromEnd.toNat ≤ cap) →
      ∀ fx ∈ chain,
        CodeBuf.SliceAt (drainBackFixupsLoop fixups cap tgtFromEnd fuel idx buf)
          (cap - fx.patchFromEnd.toNat)
          (patchedBackBytes (baReadU32LE buf (cap - fx.patchFromEnd.toNat)) tgtFromEnd fx) := by
  intro idx chain fuel buf hsz hch hdisj hlen hbounds
  induction hch generalizing fuel buf with
  | nil => intro fx hmem; cases hmem
  | @cons idx fx rest hne hlt hfx hrest ih =>
    cases fuel with
    | zero => simp at hlen
    | succ f =>
      unfold drainBackFixupsLoop
      have hneB : (idx == ivarBottom) = false := beq_false_of_ne hne
      simp only [hneB, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte, hfx]
      rcases hdisj with ⟨hheadDisj, htailDisj⟩
      have hheadBound := hbounds fx (List.mem_cons_self ..)
      have htailBounds : ∀ g ∈ rest, g.kind.patchWidth ≤ g.patchFromEnd.toNat ∧ g.patchFromEnd.toNat ≤ cap :=
        fun g hg => hbounds g (List.mem_cons_of_mem _ hg)
      intro target hmem
      rcases List.mem_cons.mp hmem with rfl | hmemTail
      · have hself := patchBackFixup_sliceAt_self buf cap tgtFromEnd target hsz hheadBound.1 hheadBound.2
        have hlenS := patchedBackBytes_length (baReadU32LE buf (cap - target.patchFromEnd.toNat)) tgtFromEnd target
        refine ⟨by rw [drainBackFixupsLoop_size, patchBackFixup_size, hsz, hlenS]; omega, fun i hi => ?_⟩
        have hfe1 : 1 ≤ target.patchFromEnd.toNat - i := by rw [hlenS] at hi; omega
        have hfecap : target.patchFromEnd.toNat - i ≤ cap := by omega
        have hcov : target.CoversFromEnd (target.patchFromEnd.toNat - i) := by
          unfold BackFixup.CoversFromEnd; rw [hlenS] at hi; omega
        have hnotRest : ¬ BackChainCovers rest (target.patchFromEnd.toNat - i) := by
          intro ⟨g, hg, hgc⟩
          exact hheadDisj g hg (target.patchFromEnd.toNat - i) hcov hgc
        have hsub : cap - target.patchFromEnd.toNat + i = cap - (target.patchFromEnd.toNat - i) := by omega
        rw [hsub,
            drainBackFixupsLoop_get!_out fixups cap tgtFromEnd hrest (by simp at hlen; omega) hfe1 hfecap hnotRest,
            ← hsub]
        exact hself.2 i hi
      · have hbuf'sz : (patchBackFixup buf cap tgtFromEnd fx).size = cap := by
          rw [patchBackFixup_size, hsz]
        have hrec := ih hbuf'sz htailDisj (by simp at hlen; omega) htailBounds target hmemTail
        have hgb := htailBounds target hmemTail
        -- `patchBackFixup` on `fx` did not touch `target`'s 4 bytes (disjointness!), so `baReadU32LE` is unchanged whenever width = 4!
        have horigEq : target.kind.patchWidth = 4 →
            baReadU32LE (patchBackFixup buf cap tgtFromEnd fx) (cap - target.patchFromEnd.toNat) =
            baReadU32LE buf (cap - target.patchFromEnd.toNat) := by
          intro hw4
          by_cases h4 : cap - target.patchFromEnd.toNat + 4 ≤ cap
          · unfold baReadU32LE
            rw [hbuf'sz, hsz]
            simp only [h4, ↓reduceIte]
            have hbyteOut : ∀ k, k < 4 →
                (patchBackFixup buf cap tgtFromEnd fx).get! (cap - target.patchFromEnd.toNat + k) =
                buf.get! (cap - target.patchFromEnd.toNat + k) := by
              intro k hk
              have htcov : target.CoversFromEnd (target.patchFromEnd.toNat - k) := by
                unfold BackFixup.CoversFromEnd; rw [hw4]; omega
              have hfn : ¬ fx.CoversFromEnd (target.patchFromEnd.toNat - k) := fun hfc =>
                hheadDisj target hmemTail (target.patchFromEnd.toNat - k) hfc htcov
              unfold BackFixup.CoversFromEnd at hfn
              apply patchBackFixup_get!_out
              have hfxLe := hheadBound.2
              have hsub : cap - target.patchFromEnd.toNat + k = cap - (target.patchFromEnd.toNat - k) := by omega
              rw [hsub]
              by_cases hlt1 : fx.patchFromEnd.toNat < target.patchFromEnd.toNat - k
              · left; omega
              · right; omega
            have h0 := hbyteOut 0 (by omega)
            simp only [Nat.add_zero] at h0
            rw [h0, hbyteOut 1 (by omega), hbyteOut 2 (by omega), hbyteOut 3 (by omega)]
          · unfold baReadU32LE; rw [hbuf'sz, hsz]; simp [h4]
        cases hk : target.kind
        · simpa [patchedBackBytes, hk] using hrec
        · simpa [patchedBackBytes, hk] using hrec
        · simpa [patchedBackBytes, hk] using hrec
        · simpa [patchedBackBytes, hk] using hrec
        · rw [← horigEq (by rw [hk]; rfl)]; exact hrec
        · rw [← horigEq (by rw [hk]; rfl)]; exact hrec
        · rw [← horigEq (by rw [hk]; rfl)]; exact hrec

/-- **Loop Back-Edge Patch & Finalization Exactness (`backEdgePatch_disp_exact`):**
    When `bindTargetHere tgt` fires at `tgtFromEnd = bb.used` and drains `tgt`'s disjoint waiter
    chain `chain`, followed by ANY further emission satisfying `BackwardSuffixInv excl (bb.bindTargetHere tgt) bbFinal`
    (disjoint from `fx`'s patch slot) and `finalizeBackwardBuf bbFinal`:
    1. Every `fx ∈ chain` appears with its exact patched displacement bytes `patchedBackBytes` at
       `patchOff = finalOff bbFinal fx.patchFromEnd` in `finalizeBackwardBuf bbFinal`!
    2. Its exact displacement `(fx.refFromEnd : Int) - (tgtFromEnd : Int)` equals the exact
       finalized offset delta `(finalOff bbFinal tgtFromEnd : Int) - (finalOff bbFinal fx.refFromEnd : Int)`! -/
theorem backEdgePatch_disp_exact (bb bbFinal : BackwardBuf) (excl : Nat → Prop)
    (tgt : Nat) (chain : List BackFixup) (fx : BackFixup)
    (hlt : tgt < bb.labels.cap)
    (hch : BackWaiterChain bb.backFixups (baReadU32LE bb.waiters (4 * tgt)) chain)
    (hdisj : BackChainDisjoint chain)
    (hlen : chain.length ≤ bb.backFixups.size)
    (hbounds : ∀ g ∈ chain, g.kind.patchWidth ≤ g.patchFromEnd.toNat ∧ g.patchFromEnd.toNat ≤ bb.used)
    (hmem : fx ∈ chain)
    (hrefLe : fx.refFromEnd.toNat ≤ bb.used)
    (hinv : BackwardSuffixInv excl (bb.bindTargetHere tgt) bbFinal)
    (hexclDisj : ∀ k, k < fx.kind.patchWidth → ¬ excl (fx.patchFromEnd.toNat - k)) :
    let code := finalizeBackwardBuf bbFinal
    let origWord := baReadU32LE bb.buf (bb.cap - fx.patchFromEnd.toNat)
    let tgtOff := bbFinal.finalOff bb.used
    let refOff := bbFinal.finalOff fx.refFromEnd.toNat
    let patchOff := bbFinal.finalOff fx.patchFromEnd.toNat
    CodeBuf.SliceAt code patchOff (patchedBackBytes origWord bb.used fx) ∧
    ((fx.refFromEnd.toNat : Int) - (bb.used : Int)) = (tgtOff : Int) - (refOff : Int) := by
  dsimp only
  have hfxB := hbounds fx hmem
  have hcapBounds : ∀ g ∈ chain, g.kind.patchWidth ≤ g.patchFromEnd.toNat ∧ g.patchFromEnd.toNat ≤ bb.cap :=
    fun g hg => ⟨(hbounds g hg).1, by have := (hbounds g hg).2; have := bb.hMcp; unfold used at *; omega⟩
  have hresolved := drainBackFixupsLoop_resolves_all bb.backFixups bb.cap bb.used
    bb.hBufSize hch hdisj hlen hcapBounds fx hmem
  have hsliceAfterBind : SliceAtFromEnd (bb.bindTargetHere tgt) fx.patchFromEnd.toNat
      (patchedBackBytes (baReadU32LE bb.buf (bb.cap - fx.patchFromEnd.toNat)) bb.used fx) := by
    unfold SliceAtFromEnd bindTargetHere
    simp only [hlt, ↓reduceDIte]
    rw [patchedBackBytes_length]
    refine ⟨hfxB.1, hfxB.2, hresolved⟩
  have hsliceFinal := hinv.transferSlice hsliceAfterBind (fun i hi => by
    rw [patchedBackBytes_length] at hi
    exact hexclDisj i hi)
  refine ⟨finalizeBackwardBuf_sliceAt bbFinal fx.patchFromEnd.toNat _ hsliceFinal, ?_⟩
  have huseFin : bb.used ≤ bbFinal.used := by
    have := hinv.1; rwa [bindTargetHere_used] at this
  unfold finalOff
  omega

/-- Concrete `x64Rel8` corollary of `backEdgePatch_disp_exact`: when `-128 ≤ refFromEnd - tgtFromEnd ≤ 127`
    (guaranteed whenever the loop body spans `≤ 128` bytes!), reading the 1-byte displacement at
    `patchOff` in `finalizeBackwardBuf bbFinal` recovers exact `Int8.ofInt disp` landing directly at `tgtOff`! -/
theorem backEdgePatch_x64Rel8_exact (bb bbFinal : BackwardBuf) (excl : Nat → Prop)
    (tgt : Nat) (chain : List BackFixup) (fx : BackFixup)
    (hkind : fx.kind = .x64Rel8)
    (hlt : tgt < bb.labels.cap)
    (hch : BackWaiterChain bb.backFixups (baReadU32LE bb.waiters (4 * tgt)) chain)
    (hdisj : BackChainDisjoint chain)
    (hlen : chain.length ≤ bb.backFixups.size)
    (hbounds : ∀ g ∈ chain, g.kind.patchWidth ≤ g.patchFromEnd.toNat ∧ g.patchFromEnd.toNat ≤ bb.used)
    (hmem : fx ∈ chain)
    (hrefLe : fx.refFromEnd.toNat ≤ bb.used)
    (hfitLo : -128 ≤ (fx.refFromEnd.toNat : Int) - (bb.used : Int))
    (hfitHi : (fx.refFromEnd.toNat : Int) - (bb.used : Int) ≤ 127)
    (hinv : BackwardSuffixInv excl (bb.bindTargetHere tgt) bbFinal)
    (hexclDisj : ¬ excl fx.patchFromEnd.toNat) :
    let code := finalizeBackwardBuf bbFinal
    let disp8 := Int8.ofInt ((fx.refFromEnd.toNat : Int) - (bb.used : Int))
    code.get! (bbFinal.finalOff fx.patchFromEnd.toNat) = disp8.toUInt8 ∧
    (bbFinal.finalOff fx.refFromEnd.toNat : Int) + disp8.toInt = (bbFinal.finalOff bb.used : Int) := by
  have hbase := backEdgePatch_disp_exact bb bbFinal excl tgt chain fx
    hlt hch hdisj hlen hbounds hmem hrefLe hinv (fun k hk => by
      rw [hkind] at hk; simp [BackFixupKind.patchWidth] at hk; subst hk; simpa using hexclDisj)
  dsimp only at hbase ⊢
  unfold patchedBackBytes at hbase
  rw [hkind] at hbase
  have hbyte := hbase.1.2 0 (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero] at hbyte
  refine ⟨hbyte, ?_⟩
  rw [int8_ofInt_toInt_exact _ hfitLo hfitHi, hbase.2]
  omega

end BackwardBuf

/-! ## 3. Unified Canonical `pc`-Indexed `ColdOp64` Table (`buildCanonicalColdTable`) -/

/-- Exact predicate identifying whether slot `pc` in `rawText : Array Insn` is the 2nd (64-bit
    immediate) slot of an `LDDW` instruction at `pc - 1`. Synchronizes 1-to-1 with linear
    `pc + 2` (`LDDW`) / `pc + 1` (all other ops) decoding with ZERO well-formedness assumptions! -/
def isLddwSecondSlot (rawText : Array Insn) : Nat → Bool
  | 0 => false
  | pc + 1 =>
    if isLddwSecondSlot rawText pc then false
    else
      if h : pc < rawText.size then
        match rawText[pc]'h with
        | .lddw _ _ => true
        | _ => false
      else false

private theorem isLddwSecondSlot_succ_of_ne_lddw (rawText : Array Insn) (pc : Nat)
    (hpc : pc < rawText.size)
    (hnot2 : isLddwSecondSlot rawText pc = false)
    (hne : ∀ dst imm64, rawText[pc]'hpc ≠ .lddw dst imm64) :
    isLddwSecondSlot rawText (pc + 1) = false := by
  unfold isLddwSecondSlot
  simp only [hnot2, Bool.false_eq_true, ↓reduceIte, hpc, ↓reduceDIte]

/-- Canonical 8-byte `ColdOp64` word at guest slot `pc`:
    - If `pc` is the 2nd slot of `LDDW` at `pc - 1`: holds the full 64-bit `imm64`.
    - Otherwise: holds `w0` from `encodeColdInsn ver rawText[pc]`, or `0` (`coldOpcEnd`) for
      control-flow/call/exit terminators. -/
def encodeColdSlot (ver : Version) (rawText : Array Insn) (pc : Nat) : UInt64 :=
  if h : pc < rawText.size then
    if isLddwSecondSlot rawText pc then
      match pc with
      | 0 => 0
      | p + 1 =>
        if hp : p < rawText.size then
          match rawText[p]'hp with
          | .lddw _ imm64 => imm64
          | _ => 0
        else 0
    else
      match encodeColdInsn ver (rawText[pc]'h) with
      | some (w0, _) => w0
      | none => 0
  else 0

private theorem encodeColdInsn_snd_some_iff (ver : Version) (insn : Insn) (w0 imm64 : UInt64) :
    encodeColdInsn ver insn = some (w0, some imm64) ↔
      ∃ dst, insn = .lddw dst imm64 ∧ w0 = packColdWord coldOpcLddw dst 0 0 0 := by
  cases insn with
  | lddw dst im =>
    simp only [encodeColdInsn, Option.some.injEq, Prod.mk.injEq, Insn.lddw.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨dst, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨dst', ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩
  | alu64Imm op _ _ =>
    cases op <;> simp [encodeColdInsn]
  | alu64Reg op _ _ =>
    cases op <;> simp [encodeColdInsn]
  | alu32Imm op _ _ =>
    cases op <;> simp [encodeColdInsn]
  | alu32Reg op _ _ =>
    cases op <;> simp [encodeColdInsn]
  | endian kind _ =>
    cases kind <;> simp [encodeColdInsn]
  | ldx w _ _ _ =>
    cases w <;> simp [encodeColdInsn]
  | stx w _ _ _ =>
    cases w <;> simp [encodeColdInsn]
  | stImm w _ _ _ =>
    cases w <;> simp [encodeColdInsn]
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _
  | callImm _ | callSyscall _ | callReg _ | exit =>
    simp [encodeColdInsn]

private theorem encodeColdInsn_lddw (ver : Version) (dst : Reg) (imm64 : UInt64) :
    encodeColdInsn ver (.lddw dst imm64) = some (packColdWord coldOpcLddw dst 0 0 0, some imm64) :=
  rfl

private def buildCanonicalColdTableLoop (ver : Version) (rawText : Array Insn) :
    Nat → Nat → ByteArray → ByteArray
  | 0, _, tbl => tbl
  | fuel + 1, pc, tbl =>
    if h : pc < rawText.size then
      match encodeColdInsn ver (rawText[pc]'h) with
      | some (w0, some imm64) =>
        let tbl1 := baWriteU64LE tbl (8 * pc) w0
        let tbl2 := if pc + 1 < rawText.size then baWriteU64LE tbl1 (8 * (pc + 1)) imm64 else tbl1
        buildCanonicalColdTableLoop ver rawText fuel (pc + 2) tbl2
      | some (w0, none) =>
        let tbl1 := baWriteU64LE tbl (8 * pc) w0
        buildCanonicalColdTableLoop ver rawText fuel (pc + 1) tbl1
      | none =>
        buildCanonicalColdTableLoop ver rawText fuel (pc + 1) tbl
    else tbl

/-- **Unified Canonical `pc`-Indexed `ColdOp64` Table (`buildCanonicalColdTable`):**
    Emits ONE flat `8 * rawText.size`-byte `ByteArray` indexed directly by `8 * guestPc`.
    - Every straight-line 1-slot instruction at `pc` sits at byte offset `8 * pc`.
    - Every 2-slot `LDDW dst imm64` at `pc` writes `packColdWord coldOpcLddw dst 0 0 0` at
      `8 * pc` and `imm64` at `8 * (pc + 1) = 8 * pc + 8` (`2 * 8 = 16` bytes), preserving
      exact `byteOff = 8 * pc` alignment for every subsequent instruction!
    - Control-flow / call / exit terminators leave `0` (`coldOpcEnd`). -/
def buildCanonicalColdTable (ver : Version) (rawText : Array Insn) : ByteArray :=
  buildCanonicalColdTableLoop ver rawText rawText.size 0 (zeroByteArray (8 * rawText.size))

private theorem buildCanonicalColdTableLoop_size (ver : Version) (rawText : Array Insn) :
    ∀ fuel pc tbl, (buildCanonicalColdTableLoop ver rawText fuel pc tbl).size = tbl.size
  | 0, _, _ => rfl
  | fuel + 1, pc, tbl => by
    unfold buildCanonicalColdTableLoop
    split
    · cases encodeColdInsn ver _ with
      | none => exact buildCanonicalColdTableLoop_size ver rawText fuel (pc + 1) tbl
      | some p =>
        cases p with
        | mk w0 o =>
          cases o with
          | none =>
            rw [buildCanonicalColdTableLoop_size, baWriteU64LE_size]
          | some imm64 =>
            dsimp only
            split
            · rw [buildCanonicalColdTableLoop_size, baWriteU64LE_size, baWriteU64LE_size]
            · rw [buildCanonicalColdTableLoop_size, baWriteU64LE_size]
    · rfl

/-- Exact byte size of `buildCanonicalColdTable`: `8 * rawText.size` (zero padding or duplication). -/
@[simp] theorem canonicalColdTable_size (ver : Version) (rawText : Array Insn) :
    (buildCanonicalColdTable ver rawText).size = 8 * rawText.size := by
  unfold buildCanonicalColdTable
  rw [buildCanonicalColdTableLoop_size, zeroByteArray_size]

private theorem buildCanonicalColdTableLoop_read_lt (ver : Version) (rawText : Array Insn) :
    ∀ fuel pc tbl k,
      k < pc →
      baReadU64LE (buildCanonicalColdTableLoop ver rawText fuel pc tbl) (8 * k) =
        baReadU64LE tbl (8 * k)
  | 0, _, _, _, _ => rfl
  | fuel + 1, pc, tbl, k, hlt => by
    unfold buildCanonicalColdTableLoop
    split
    · cases encodeColdInsn ver _ with
      | none =>
        exact buildCanonicalColdTableLoop_read_lt ver rawText fuel (pc + 1) tbl k (by omega)
      | some p =>
        cases p with
        | mk w0 o =>
          cases o with
          | none =>
            rw [buildCanonicalColdTableLoop_read_lt ver rawText fuel (pc + 1) _ k (by omega)]
            exact baReadU64LE_write_disjoint tbl (8 * pc) (8 * k) w0 (by right; omega)
          | some imm64 =>
            dsimp only
            split
            · rw [buildCanonicalColdTableLoop_read_lt ver rawText fuel (pc + 2) _ k (by omega),
                  baReadU64LE_write_disjoint _ (8 * (pc + 1)) (8 * k) imm64 (by right; omega),
                  baReadU64LE_write_disjoint tbl (8 * pc) (8 * k) w0 (by right; omega)]
            · rw [buildCanonicalColdTableLoop_read_lt ver rawText fuel (pc + 2) _ k (by omega),
                  baReadU64LE_write_disjoint tbl (8 * pc) (8 * k) w0 (by right; omega)]
    · rfl

private theorem buildCanonicalColdTableLoop_read_ge (ver : Version) (rawText : Array Insn) :
    ∀ fuel pc tbl k,
      tbl.size = 8 * rawText.size →
      rawText.size - pc ≤ fuel →
      isLddwSecondSlot rawText pc = false →
      (∀ j, pc ≤ j → j < rawText.size → baReadU64LE tbl (8 * j) = 0) →
      pc ≤ k →
      baReadU64LE (buildCanonicalColdTableLoop ver rawText fuel pc tbl) (8 * k) =
        encodeColdSlot ver rawText k
  | 0, pc, tbl, k, hsz, hfuel, _, hzero, hge => by
    unfold buildCanonicalColdTableLoop encodeColdSlot
    have hkge : ¬ k < rawText.size := by omega
    simp only [hkge, ↓reduceDIte]
    unfold baReadU64LE
    have hoob : ¬ 8 * k + 8 ≤ tbl.size := by rw [hsz]; omega
    simp [hoob]
  | fuel + 1, pc, tbl, k, hsz, hfuel, hnot2, hzero, hge => by
    unfold buildCanonicalColdTableLoop
    by_cases hpc : pc < rawText.size
    · simp only [hpc, ↓reduceDIte]
      cases henc : encodeColdInsn ver (rawText[pc]'hpc) with
      | none =>
        have hnotLddw : ∀ dst imm64, rawText[pc]'hpc ≠ .lddw dst imm64 := by
          intro dst imm64 h; rw [h, encodeColdInsn_lddw] at henc; cases henc
        have hnextNot2 : isLddwSecondSlot rawText (pc + 1) = false :=
          isLddwSecondSlot_succ_of_ne_lddw rawText pc hpc hnot2 hnotLddw
        by_cases heq : k = pc
        · subst heq
          rw [buildCanonicalColdTableLoop_read_lt ver rawText fuel (k + 1) tbl k (by omega),
              hzero k (Nat.le_refl _) hpc]
          unfold encodeColdSlot
          simp [hpc, hnot2, henc]
        · exact buildCanonicalColdTableLoop_read_ge ver rawText fuel (pc + 1) tbl k
            hsz (by omega) hnextNot2 (fun j hj1 hj2 => hzero j (by omega) hj2) (by omega)
      | some p =>
        cases p with
        | mk w0 o =>
          cases o with
          | none =>
            have hnotLddw : ∀ dst imm64, rawText[pc]'hpc ≠ .lddw dst imm64 := by
              intro dst imm64 h; rw [h, encodeColdInsn_lddw] at henc; cases henc
            have hnextNot2 : isLddwSecondSlot rawText (pc + 1) = false :=
              isLddwSecondSlot_succ_of_ne_lddw rawText pc hpc hnot2 hnotLddw
            by_cases heq : k = pc
            · subst heq
              rw [buildCanonicalColdTableLoop_read_lt ver rawText fuel (k + 1) _ k (by omega),
                  baReadU64LE_write_self tbl (8 * k) w0 (by rw [hsz]; omega)]
              unfold encodeColdSlot
              simp [hpc, hnot2, henc]
            · exact buildCanonicalColdTableLoop_read_ge ver rawText fuel (pc + 1)
                (baWriteU64LE tbl (8 * pc) w0) k
                (by rw [baWriteU64LE_size, hsz]) (by omega) hnextNot2
                (fun j hj1 hj2 => by
                  rw [baReadU64LE_write_disjoint tbl (8 * pc) (8 * j) w0 (by left; omega)]
                  exact hzero j (by omega) hj2)
                (by omega)
          | some imm64 =>
            dsimp only
            rcases (encodeColdInsn_snd_some_iff ver _ w0 imm64).mp henc with ⟨dst, hlddw, hw0⟩
            have hpc1Is2 : isLddwSecondSlot rawText (pc + 1) = true := by
              unfold isLddwSecondSlot
              simp only [hnot2, Bool.false_eq_true, ↓reduceIte, hpc, ↓reduceDIte, hlddw]
            have hpc2Not2 : isLddwSecondSlot rawText (pc + 2) = false := by
              unfold isLddwSecondSlot
              simp [hpc1Is2]
            by_cases heq0 : k = pc
            · subst heq0
              by_cases hpc1 : k + 1 < rawText.size
              · simp only [hpc1, ↓reduceIte]
                rw [buildCanonicalColdTableLoop_read_lt ver rawText fuel (k + 2) _ k (by omega),
                    baReadU64LE_write_disjoint _ (8 * (k + 1)) (8 * k) imm64 (by right; omega),
                    baReadU64LE_write_self tbl (8 * k) w0 (by rw [hsz]; omega)]
                unfold encodeColdSlot
                simp [hpc, hnot2, henc]
              · simp only [hpc1, ↓reduceIte]
                rw [buildCanonicalColdTableLoop_read_lt ver rawText fuel (k + 2) _ k (by omega),
                    baReadU64LE_write_self tbl (8 * k) w0 (by rw [hsz]; omega)]
                unfold encodeColdSlot
                simp [hpc, hnot2, henc]
            · by_cases heq1 : k = pc + 1
              · subst heq1
                by_cases hpc1 : pc + 1 < rawText.size
                · simp only [hpc1, ↓reduceIte]
                  rw [buildCanonicalColdTableLoop_read_lt ver rawText fuel (pc + 2) _ (pc + 1) (by omega),
                      baReadU64LE_write_self _ (8 * (pc + 1)) imm64
                        (by rw [baWriteU64LE_size, hsz]; omega)]
                  unfold encodeColdSlot
                  simp [hpc1, hpc1Is2, hpc, hlddw]
                · simp only [hpc1, ↓reduceIte]
                  rw [buildCanonicalColdTableLoop_read_lt ver rawText fuel (pc + 2) _ (pc + 1) (by omega)]
                  unfold encodeColdSlot baReadU64LE
                  have hoob : ¬ 8 * (pc + 1) + 8 ≤ (baWriteU64LE tbl (8 * pc) w0).size := by
                    rw [baWriteU64LE_size, hsz]; omega
                  simp only [hpc1, ↓reduceDIte, hoob, ↓reduceIte]
              · by_cases hpc1 : pc + 1 < rawText.size
                · simp only [hpc1, ↓reduceIte]
                  exact buildCanonicalColdTableLoop_read_ge ver rawText fuel (pc + 2)
                    (baWriteU64LE (baWriteU64LE tbl (8 * pc) w0) (8 * (pc + 1)) imm64) k
                    (by rw [baWriteU64LE_size, baWriteU64LE_size, hsz]) (by omega) hpc2Not2
                    (fun j hj1 hj2 => by
                      rw [baReadU64LE_write_disjoint _ (8 * (pc + 1)) (8 * j) imm64 (by left; omega),
                          baReadU64LE_write_disjoint tbl (8 * pc) (8 * j) w0 (by left; omega)]
                      exact hzero j (by omega) hj2)
                    (by omega)
                · simp only [hpc1, ↓reduceIte]
                  exact buildCanonicalColdTableLoop_read_ge ver rawText fuel (pc + 2)
                    (baWriteU64LE tbl (8 * pc) w0) k
                    (by rw [baWriteU64LE_size, hsz]) (by omega) hpc2Not2
                    (fun j hj1 hj2 => by omega)
                    (by omega)
    · simp only [hpc, ↓reduceDIte]
      unfold encodeColdSlot baReadU64LE
      have hkge : ¬ k < rawText.size := by omega
      have hoob : ¬ 8 * k + 8 ≤ tbl.size := by rw [hsz]; omega
      simp [hkge, hoob]

/-- **Universal `pc`-Indexed Cold Table Exactness (`readColdWordAt_pc_exact`):**
    For EVERY `ver`, EVERY `rawText : Array Insn`, and EVERY `pc : Nat`, reading the 64-bit
    little-endian word at byte offset `8 * pc` from `buildCanonicalColdTable ver rawText`
    recovers `encodeColdSlot ver rawText pc` identically! -/
theorem readColdWordAt_pc_exact (ver : Version) (rawText : Array Insn) (pc : Nat) :
    baReadU64LE (buildCanonicalColdTable ver rawText) (8 * pc) =
      encodeColdSlot ver rawText pc := by
  unfold buildCanonicalColdTable
  exact buildCanonicalColdTableLoop_read_ge ver rawText rawText.size 0
    (zeroByteArray (8 * rawText.size)) pc
    (zeroByteArray_size _) (by omega) rfl
    (fun j _ _ => baReadU64LE_zeroByteArray _ _) (Nat.zero_le _)

/-- Bridge from `Sbpf.readU64LE` (used in `Sbpf`/`ColdOp` specs) to `readColdWordAt_pc_exact`
    for all in-bounds `pc < rawText.size`. -/
theorem readU64LE_canonicalColdTable_exact (ver : Version) (rawText : Array Insn) (pc : Nat)
    (hpc : pc < rawText.size) :
    Sbpf.readU64LE (buildCanonicalColdTable ver rawText) (8 * pc) =
      encodeColdSlot ver rawText pc := by
  have h := readColdWordAt_pc_exact ver rawText pc
  unfold baReadU64LE baReadU32LE at h
  rw [canonicalColdTable_size] at h
  have h8 : 8 * pc + 8 ≤ 8 * rawText.size := by omega
  have h4a : 8 * pc + 4 ≤ 8 * rawText.size := by omega
  have h4b : 8 * pc + 4 + 4 ≤ 8 * rawText.size := by omega
  simp only [h8, h4a, ↓reduceIte] at h
  simpa [Sbpf.readU64LE, Sbpf.readU32LE] using h

/-- **Verified `LDDW` 2-Slot Alignment Theorem (`readColdWordAt_lddw_pair_exact`):**
    Whenever slot `pc` starts an `.lddw dst imm64` instruction (`isLddwSecondSlot = false`,
    `pc + 1 < rawText.size`), `buildCanonicalColdTable` places:
    1. `packColdWord coldOpcLddw dst 0 0 0` at byte offset `8 * pc` (slot `pc`), AND
    2. `imm64` at byte offset `8 * pc + 8 = 8 * (pc + 1)` (slot `pc + 1`),
    so the cold bytecode stepper's `+16` byte / `+2` pc advance stays locked to `byteOff = 8 * pc`! -/
theorem readColdWordAt_lddw_pair_exact (ver : Version) (rawText : Array Insn)
    (pc : Nat) (dst : Reg) (imm64 : UInt64)
    (hpc1 : pc + 1 < rawText.size)
    (hnot2 : isLddwSecondSlot rawText pc = false)
    (hinsn : rawText[pc]'(by omega) = .lddw dst imm64) :
    let tbl := buildCanonicalColdTable ver rawText
    baReadU64LE tbl (8 * pc) = packColdWord coldOpcLddw dst 0 0 0 ∧
    baReadU64LE tbl (8 * pc + 8) = imm64 ∧
    isLddwSecondSlot rawText (pc + 2) = false := by
  dsimp only
  have hpc : pc < rawText.size := by omega
  have h2 : isLddwSecondSlot rawText (pc + 1) = true := by
    unfold isLddwSecondSlot
    simp only [hnot2, Bool.false_eq_true, ↓reduceIte, hpc, ↓reduceDIte, hinsn]
  refine ⟨?_, ?_, ?_⟩
  · rw [readColdWordAt_pc_exact]
    unfold encodeColdSlot
    simp [hpc, hnot2, hinsn, encodeColdInsn]
  · rw [show 8 * pc + 8 = 8 * (pc + 1) by omega, readColdWordAt_pc_exact]
    unfold encodeColdSlot
    simp [hpc1, h2, hpc, hinsn]
  · unfold isLddwSecondSlot
    simp [h2]

/-- Zero-allocation direct builder from relocated `.text` bytes (`ir.rawText : ByteArray`),
    avoiding any intermediate `Array Insn` allocation when invoked from `X64Emit`/`Arm64Emit`. -/
def buildCanonicalColdTableRaw (ver : Version) (rawBytes : ByteArray) : ByteArray :=
  let numSlots := rawBytes.size / 8
  let rec go : Nat → Nat → ByteArray → ByteArray
    | 0, _, tbl => tbl
    | fuel + 1, pc, tbl =>
      if pc < numSlots then
        match decodeAt ver rawBytes pc with
        | .ok insn =>
          match encodeColdInsn ver insn with
          | some (w0, some imm64) =>
            let tbl1 := baWriteU64LE tbl (8 * pc) w0
            let tbl2 := if pc + 1 < numSlots then baWriteU64LE tbl1 (8 * (pc + 1)) imm64 else tbl1
            go fuel (pc + 2) tbl2
          | some (w0, none) =>
            go fuel (pc + 1) (baWriteU64LE tbl (8 * pc) w0)
          | none =>
            go fuel (pc + 1) tbl
        | .error _ => go fuel (pc + 1) tbl
      else tbl
  go numSlots 0 (zeroByteArray (8 * numSlots))

@[simp] theorem canonicalColdTableRaw_size (ver : Version) (rawBytes : ByteArray) :
    (buildCanonicalColdTableRaw ver rawBytes).size = 8 * (rawBytes.size / 8) := by
  unfold buildCanonicalColdTableRaw
  suffices ∀ fuel pc tbl,
      (buildCanonicalColdTableRaw.go ver rawBytes (rawBytes.size / 8) fuel pc tbl).size = tbl.size by
    rw [this, zeroByteArray_size]
  intro fuel
  induction fuel with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro pc tbl
    unfold buildCanonicalColdTableRaw.go
    split
    · split
      · split
        · dsimp only
          split
          · rw [ih, baWriteU64LE_size, baWriteU64LE_size]
          · rw [ih, baWriteU64LE_size]
        · rw [ih, baWriteU64LE_size]
        · exact ih _ _
      · exact ih _ _
    · rfl

/-! ## 4. Compact 12-Byte Dynamic-`halt_pc` `UnifiedColdEntry` Descriptors -/

/-- Cold stepper execution mode stored in `UnifiedColdEntry.mode`. -/
abbrev coldModeOoc      : UInt8 := 0   -- Block-entry OOC replay: refund `cuRefund`, step 1 CU/op until `rCu ≤ 0`
abbrev coldModeDeopt    : UInt8 := 1   -- Window-guard slow fallback: step `[startPc, endPc)` then return
abbrev coldModeCallxMid : UInt8 := 2   -- `callx` mid-block landing pad: step `[startPc, endPc)` 1 CU/op then jump to `endPc`

/-- Compact 12-byte unified cold-stepper descriptor replacing separate `oocStepDescs`,
    `deoptStepDescs`, duplicate `coldRawPool` slices, and quadratic `O(B^2)` `callx` mid-block
    native tail clones. Indexes directly into `buildCanonicalColdTable` at `8 * curPc`! -/
structure UnifiedColdEntry where
  startPc  : UInt32
  endPc    : UInt32
  cuRefund : UInt16
  mode     : UInt8
  flags    : UInt8 := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Pack `(cuRefund : u16, mode : u8, flags : u8)` into a single 32-bit little-endian word. -/
@[inline] def UnifiedColdEntry.packMeta (e : UnifiedColdEntry) : UInt32 :=
  e.cuRefund.toUInt32 ||| (e.mode.toUInt32 <<< 16) ||| (e.flags.toUInt32 <<< 24)

/-- Decode a 12-byte `UnifiedColdEntry` at entry index `idx` (byte offset `12 * idx`). -/
@[inline] def decodeUnifiedColdEntryAt (tbl : ByteArray) (idx : Nat) : UnifiedColdEntry :=
  let base := 12 * idx
  let sp := baReadU32LE tbl base
  let ep := baReadU32LE tbl (base + 4)
  let metaWord := baReadU32LE tbl (base + 8)
  { startPc  := sp
    endPc    := ep
    cuRefund := (metaWord &&& 0xFFFF).toUInt16
    mode     := ((metaWord >>> 16) &&& 0xFF).toUInt8
    flags    := ((metaWord >>> 24) &&& 0xFF).toUInt8 }

private def encodeUnifiedColdTableLoop (entries : Array UnifiedColdEntry) :
    Nat → Nat → ByteArray → ByteArray
  | 0, _, tbl => tbl
  | rem + 1, i, tbl =>
    if h : i < entries.size then
      let e := entries[i]'h
      let base := 12 * i
      let tbl1 := baWriteU32LE tbl base e.startPc
      let tbl2 := baWriteU32LE tbl1 (base + 4) e.endPc
      let tbl3 := baWriteU32LE tbl2 (base + 8) e.packMeta
      encodeUnifiedColdTableLoop entries rem (i + 1) tbl3
    else tbl

/-- Encode an array of `UnifiedColdEntry` descriptors into a flat `12 * entries.size`-byte slab. -/
def encodeUnifiedColdTable (entries : Array UnifiedColdEntry) : ByteArray :=
  encodeUnifiedColdTableLoop entries entries.size 0 (zeroByteArray (12 * entries.size))

private theorem encodeUnifiedColdTableLoop_size (entries : Array UnifiedColdEntry) :
    ∀ rem i tbl, (encodeUnifiedColdTableLoop entries rem i tbl).size = tbl.size
  | 0, _, _ => rfl
  | rem + 1, i, tbl => by
    unfold encodeUnifiedColdTableLoop
    split
    · rw [encodeUnifiedColdTableLoop_size, baWriteU32LE_size, baWriteU32LE_size, baWriteU32LE_size]
    · rfl

@[simp] theorem encodeUnifiedColdTable_size (entries : Array UnifiedColdEntry) :
    (encodeUnifiedColdTable entries).size = 12 * entries.size := by
  unfold encodeUnifiedColdTable
  rw [encodeUnifiedColdTableLoop_size, zeroByteArray_size]

private theorem u32_shl_lsb (x s : UInt32) (hs : s.toNat < 32) (i : Nat) (hi : i < 32) :
    (x <<< s).toBitVec.getLsbD i = (decide (s.toNat ≤ i) && x.toBitVec.getLsbD (i - s.toNat)) := by
  have hm : (s.toBitVec % 32#32).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 32 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt32.toBitVec_shiftLeft]
  change (x.toBitVec <<< (s.toBitVec % 32#32).toNat).getLsbD i = _
  rw [hm, BitVec.getLsbD_shiftLeft]
  by_cases hlt : i < s.toNat
  · simp [hi, hlt, show ¬ (s.toNat ≤ i) by omega]
  · simp [hi, hlt, show s.toNat ≤ i by omega]

private theorem u32_shr_lsb (x s : UInt32) (hs : s.toNat < 32) (i : Nat) :
    (x >>> s).toBitVec.getLsbD i = x.toBitVec.getLsbD (s.toNat + i) := by
  have hm : (s.toBitVec % 32#32).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 32 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt32.toBitVec_shiftRight]
  change (x.toBitVec >>> (s.toBitVec % 32#32).toNat).getLsbD i = _
  rw [hm, BitVec.getLsbD_ushiftRight]

private theorem u16_toUInt32_lsb (x : UInt16) (i : Nat) :
    x.toUInt32.toBitVec.getLsbD i = (decide (i < 16) && x.toBitVec.getLsbD i) := by
  have h : x.toUInt32.toBitVec = x.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
    have hx : x.toNat < 65536 := x.toBitVec.isLt
    change x.toUInt32.toNat = x.toNat % 2 ^ 32
    rw [UInt16.toNat_toUInt32]; exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [h, BitVec.getLsbD_setWidth]
  by_cases hi : i < 16
  · simp [hi, show i < 32 by omega]
  · simp [hi, BitVec.getLsbD_of_ge x.toBitVec i (by omega)]

private theorem u8_toUInt32_lsb (x : UInt8) (i : Nat) :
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

private theorem u32_toUInt16_lsb (x : UInt32) (i : Nat) (hi : i < 16) :
    x.toUInt16.toBitVec.getLsbD i = x.toBitVec.getLsbD i := by
  have h : x.toUInt16.toBitVec = x.toBitVec.setWidth 16 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt32.toNat_toUInt16 _
  rw [h, BitVec.getLsbD_setWidth]; simp [hi]

private theorem u32_toUInt8_lsb (x : UInt32) (i : Nat) (hi : i < 8) :
    x.toUInt8.toBitVec.getLsbD i = x.toBitVec.getLsbD i := by
  have h : x.toUInt8.toBitVec = x.toBitVec.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt32.toNat_toUInt8 _
  rw [h, BitVec.getLsbD_setWidth]; simp [hi]

private theorem packMeta_unpack_cuRefund (e : UnifiedColdEntry) :
    (e.packMeta &&& 0xFFFF).toUInt16 = e.cuRefund := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hmask : ∀ m : Fin 16, (0xFFFF : UInt32).toBitVec.getLsbD m.val = true := by decide
  unfold UnifiedColdEntry.packMeta
  rw [u32_toUInt16_lsb _ i hi, UInt32.toBitVec_and, BitVec.getLsbD_and, hmask ⟨i, hi⟩]
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.and_true]
  rw [u16_toUInt32_lsb, u32_shl_lsb _ 16 (by decide) i (by omega), u32_shl_lsb _ 24 (by decide) i (by omega)]
  have s16 : (16 : UInt32).toNat = 16 := rfl
  have s24 : (24 : UInt32).toNat = 24 := rfl
  simp [hi, s16, s24, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega]

private theorem packMeta_unpack_mode (e : UnifiedColdEntry) :
    ((e.packMeta >>> 16) &&& 0xFF).toUInt8 = e.mode := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hmask : ∀ m : Fin 8, (0xFF : UInt32).toBitVec.getLsbD m.val = true := by decide
  unfold UnifiedColdEntry.packMeta
  rw [u32_toUInt8_lsb _ i hi, UInt32.toBitVec_and, BitVec.getLsbD_and, hmask ⟨i, hi⟩,
      u32_shr_lsb _ 16 (by decide) i]
  have s16 : (16 : UInt32).toNat = 16 := rfl
  have s24 : (24 : UInt32).toNat = 24 := rfl
  rw [s16]
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.and_true]
  rw [u16_toUInt32_lsb, u32_shl_lsb _ 16 (by decide) (16 + i) (by omega),
      u32_shl_lsb _ 24 (by decide) (16 + i) (by omega), u8_toUInt32_lsb]
  simp [hi, s16, s24, show ¬ (16 + i < 16) by omega, show 16 ≤ 16 + i by omega,
        show ¬ (24 ≤ 16 + i) by omega, show 16 + i - 16 = i by omega]

private theorem packMeta_unpack_flags (e : UnifiedColdEntry) :
    ((e.packMeta >>> 24) &&& 0xFF).toUInt8 = e.flags := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hmask : ∀ m : Fin 8, (0xFF : UInt32).toBitVec.getLsbD m.val = true := by decide
  unfold UnifiedColdEntry.packMeta
  rw [u32_toUInt8_lsb _ i hi, UInt32.toBitVec_and, BitVec.getLsbD_and, hmask ⟨i, hi⟩,
      u32_shr_lsb _ 24 (by decide) i]
  have s16 : (16 : UInt32).toNat = 16 := rfl
  have s24 : (24 : UInt32).toNat = 24 := rfl
  rw [s24]
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.and_true]
  rw [u16_toUInt32_lsb, u32_shl_lsb _ 16 (by decide) (24 + i) (by omega),
      u32_shl_lsb _ 24 (by decide) (24 + i) (by omega), u8_toUInt32_lsb, u8_toUInt32_lsb]
  simp [hi, s16, s24, show ¬ (24 + i < 16) by omega, show 16 ≤ 24 + i by omega,
        show ¬ (24 + i - 16 < 8) by omega, show 24 ≤ 24 + i by omega, show 24 + i - 24 = i by omega]

private theorem encodeUnifiedColdTableLoop_read_lt (entries : Array UnifiedColdEntry) :
    ∀ rem i tbl k off,
      k < i → off = 0 ∨ off = 4 ∨ off = 8 →
      baReadU32LE (encodeUnifiedColdTableLoop entries rem i tbl) (12 * k + off) =
        baReadU32LE tbl (12 * k + off)
  | 0, _, _, _, _, _, _ => rfl
  | rem + 1, i, tbl, k, off, hlt, hoff => by
    unfold encodeUnifiedColdTableLoop
    split
    · rw [encodeUnifiedColdTableLoop_read_lt entries rem (i + 1) _ k off (by omega) hoff,
          baReadU32LE_write_disjoint _ (12 * i + 8) (12 * k + off) _ (by right; rcases hoff with rfl | rfl | rfl <;> omega),
          baReadU32LE_write_disjoint _ (12 * i + 4) (12 * k + off) _ (by right; rcases hoff with rfl | rfl | rfl <;> omega),
          baReadU32LE_write_disjoint _ (12 * i) (12 * k + off) _ (by right; rcases hoff with rfl | rfl | rfl <;> omega)]
    · rfl

private theorem encodeUnifiedColdTableLoop_decode (entries : Array UnifiedColdEntry) :
    ∀ rem i tbl k (hk : k < entries.size),
      tbl.size = 12 * entries.size →
      i + rem = entries.size →
      i ≤ k →
      decodeUnifiedColdEntryAt (encodeUnifiedColdTableLoop entries rem i tbl) k = entries[k]'hk
  | 0, i, _, k, hk, _, hsum, hle => by omega
  | rem + 1, i, tbl, k, hk, hsz, hsum, hle => by
    unfold encodeUnifiedColdTableLoop
    have hi : i < entries.size := by omega
    simp only [hi, ↓reduceDIte]
    by_cases heq : k = i
    · subst heq
      unfold decodeUnifiedColdEntryAt
      dsimp only
      let e := entries[k]'hi
      let tbl3 := baWriteU32LE (baWriteU32LE (baWriteU32LE tbl (12 * k) e.startPc) (12 * k + 4) e.endPc) (12 * k + 8) e.packMeta
      have hr0 := encodeUnifiedColdTableLoop_read_lt entries rem (k + 1) tbl3 k 0 (by omega) (Or.inl rfl)
      have hr4 := encodeUnifiedColdTableLoop_read_lt entries rem (k + 1) tbl3 k 4 (by omega) (Or.inr (Or.inl rfl))
      have hr8 := encodeUnifiedColdTableLoop_read_lt entries rem (k + 1) tbl3 k 8 (by omega) (Or.inr (Or.inr rfl))
      simp only [Nat.add_zero] at hr0
      rw [hr0, hr4, hr8]
      dsimp only [tbl3]
      rw [baReadU32LE_write_disjoint _ (12 * k + 8) (12 * k) _ (by right; omega),
          baReadU32LE_write_disjoint _ (12 * k + 4) (12 * k) _ (by right; omega),
          baReadU32LE_write_self tbl (12 * k) _ (by rw [hsz]; omega)]
      rw [baReadU32LE_write_disjoint _ (12 * k + 8) (12 * k + 4) _ (by right; omega),
          baReadU32LE_write_self _ (12 * k + 4) _ (by rw [baWriteU32LE_size, hsz]; omega)]
      rw [baReadU32LE_write_self _ (12 * k + 8) _ (by rw [baWriteU32LE_size, baWriteU32LE_size, hsz]; omega)]
      rw [packMeta_unpack_cuRefund, packMeta_unpack_mode, packMeta_unpack_flags]
    · exact encodeUnifiedColdTableLoop_decode entries rem (i + 1) _ k hk
        (by rw [baWriteU32LE_size, baWriteU32LE_size, baWriteU32LE_size, hsz]) (by omega) (by omega)

/-- **Bit-Exact `UnifiedColdEntry` Table Roundtrip (`decodeUnifiedColdEntryAt_exact`):**
    Decoding entry `idx < entries.size` from `encodeUnifiedColdTable entries` recovers `entries[idx]`
    identically (`12 B/entry`, covering `ColdOoc`, `ColdDeopt`, and `callx` `coldMidBlock`!). -/
theorem decodeUnifiedColdEntryAt_exact (entries : Array UnifiedColdEntry) (idx : Nat)
    (hidx : idx < entries.size) :
    decodeUnifiedColdEntryAt (encodeUnifiedColdTable entries) idx = entries[idx]'hidx := by
  unfold encodeUnifiedColdTable
  exact encodeUnifiedColdTableLoop_decode entries entries.size 0
    (zeroByteArray (12 * entries.size)) idx hidx (zeroByteArray_size _) (by omega) (Nat.zero_le _)

/-- Build linear `O(N)` `UnifiedColdEntry` records for all `callx` `.coldMidBlock pc nextLeaderPc`
    entries (replacing quadratic `O(B^2)` native mid-block tail clones + `oocAtPc` fault stubs!). -/
def buildCallxMidColdEntries (callxTable : Array CallxEntryKind) : Array UnifiedColdEntry :=
  callxTable.foldl (init := #[]) fun acc entry =>
    match entry with
    | .coldMidBlock pc nextLeaderPc =>
      acc.push { startPc := pc, endPc := nextLeaderPc, cuRefund := 0, mode := coldModeCallxMid, flags := 0 }
    | _ => acc

/-- **Linear `O(N)` Bound on `callx` Cold Mid-Block Entries (`buildCallxMidColdEntries_linear`):**
    Guarantees at most 1 12-byte entry per slot (`≤ callxTable.size`, `0` quadratic `O(B^2)` blowup!). -/
theorem buildCallxMidColdEntries_linear (callxTable : Array CallxEntryKind) :
    (buildCallxMidColdEntries callxTable).size ≤ callxTable.size := by
  unfold buildCallxMidColdEntries
  rw [← Array.foldl_toList]
  have hfold : ∀ (xs : List CallxEntryKind) (acc : Array UnifiedColdEntry),
      (xs.foldl (fun a e =>
        match e with
        | .coldMidBlock pc nextLeaderPc =>
          a.push { startPc := pc, endPc := nextLeaderPc, cuRefund := 0, mode := coldModeCallxMid, flags := 0 }
        | _ => a) acc).size ≤ acc.size + xs.length := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      cases x with
      | coldMidBlock pc nl =>
        dsimp only
        have h1 := ih (acc.push { startPc := pc, endPc := nl, cuRefund := 0, mode := coldModeCallxMid, flags := 0 })
        rw [Array.size_push] at h1
        omega
      | invalidTarget | directLeader _ =>
        dsimp only
        have h1 := ih acc
        omega
  simpa using hfold callxTable.toList #[]

/-! ## 5. LuaJIT/Wasm Sorted Return-Address `TrapSiteTable` & Verified `O(log N)` Binary Search -/

/-- Compact 4-bit trap kind enum packed into bits `28..31` of `TrapSiteTable.packedPcCuKind`. -/
abbrev trapKindOoc            : UInt8 := 0
abbrev trapKindDivByZero      : UInt8 := 1
abbrev trapKindDivOverflow    : UInt8 := 2
abbrev trapKindAvLoad1        : UInt8 := 3
abbrev trapKindAvLoad2        : UInt8 := 4
abbrev trapKindAvLoad4        : UInt8 := 5
abbrev trapKindAvLoad8        : UInt8 := 6
abbrev trapKindAvStore1       : UInt8 := 7
abbrev trapKindAvStore2       : UInt8 := 8
abbrev trapKindAvStore4       : UInt8 := 9
abbrev trapKindAvStore8       : UInt8 := 10
abbrev trapKindCallDepth      : UInt8 := 11
abbrev trapKindInvalidCall    : UInt8 := 12
abbrev trapKindSyscallAbort   : UInt8 := 13
abbrev trapKindOverrun        : UInt8 := 14
abbrev trapKindOverflowEscape : UInt8 := 15

/-- Pack `(pc : 19 bits [0..524287], cuRefund : 9 bits [0..511], kind : 4 bits [0..15])` into 1 `UInt32`. -/
@[inline] def packPcCuKind (pc : UInt32) (cuRefund : UInt16) (kind : UInt8) : UInt32 :=
  (pc &&& (0x7FFFF : UInt32)) |||
  ((cuRefund.toUInt32 &&& (0x1FF : UInt32)) <<< (19 : UInt32)) |||
  ((kind.toUInt32 &&& (0xF : UInt32)) <<< (28 : UInt32))

@[inline] def unpackTrapPc (packed : UInt32) : UInt32 :=
  packed &&& (0x7FFFF : UInt32)

@[inline] def unpackTrapCuRefund (packed : UInt32) : UInt16 :=
  ((packed >>> (19 : UInt32)) &&& (0x1FF : UInt32)).toUInt16

@[inline] def unpackTrapKind (packed : UInt32) : UInt8 :=
  ((packed >>> (28 : UInt32)) &&& (0xF : UInt32)).toUInt8

theorem unpackTrapPc_pack (pc : UInt32) (cuRefund : UInt16) (kind : UInt8)
    (hpc : pc.toNat < 2 ^ 19) :
    unpackTrapPc (packPcCuKind pc cuRefund kind) = pc := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold unpackTrapPc packPcCuKind
  have h19 : ∀ m : Fin 19, (0x7FFFF : UInt32).toBitVec.getLsbD m.val = true := by decide
  have h19f : ∀ m : Fin 13, (0x7FFFF : UInt32).toBitVec.getLsbD (19 + m.val) = false := by decide
  have s19 : (19 : UInt32).toNat = 19 := rfl
  have s28 : (28 : UInt32).toNat = 28 := rfl
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  rw [u32_shl_lsb _ 19 (by decide) i hi, u32_shl_lsb _ 28 (by decide) i hi, s19, s28]
  by_cases hlt : i < 19
  · rw [h19 ⟨i, hlt⟩]
    simp [show ¬ (19 ≤ i) by omega, show ¬ (28 ≤ i) by omega]
  · have hge : i - 19 < 13 := by omega
    have hmf := h19f ⟨i - 19, hge⟩
    rw [show 19 + (i - 19) = i by omega] at hmf
    rw [hmf, Bool.and_false]
    have hpcBit : pc.toBitVec.getLsbD i = false := by
      have hlt2 : pc.toBitVec.toNat < 2 ^ i := by
        have hpow : 2 ^ 19 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        change pc.toNat < 2 ^ i; omega
      rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow hlt2
    exact hpcBit.symm

theorem unpackTrapCuRefund_pack (pc : UInt32) (cuRefund : UInt16) (kind : UInt8)
    (hcu : cuRefund.toNat < 2 ^ 9) :
    unpackTrapCuRefund (packPcCuKind pc cuRefund kind) = cuRefund := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold unpackTrapCuRefund packPcCuKind
  have h9 : ∀ m : Fin 9, (0x1FF : UInt32).toBitVec.getLsbD m.val = true := by decide
  have h9f : ∀ m : Fin 7, (0x1FF : UInt32).toBitVec.getLsbD (9 + m.val) = false := by decide
  have h19f : ∀ m : Fin 13, (0x7FFFF : UInt32).toBitVec.getLsbD (19 + m.val) = false := by decide
  have s19 : (19 : UInt32).toNat = 19 := rfl
  have s28 : (28 : UInt32).toNat = 28 := rfl
  rw [u32_toUInt16_lsb _ i hi, UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_lsb _ 19 (by decide) i, s19]
  by_cases hlt : i < 9
  · rw [h9 ⟨i, hlt⟩, Bool.and_true]
    simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_and, BitVec.getLsbD_and]
    rw [u32_shl_lsb _ 19 (by decide) (19 + i) (by omega), u32_shl_lsb _ 28 (by decide) (19 + i) (by omega), s19, s28]
    have hmf := h19f ⟨i, by omega⟩
    rw [hmf, Bool.and_false, Bool.false_or]
    simp only [show 19 ≤ 19 + i by omega, decide_true, Bool.true_and,
               show ¬ (28 ≤ 19 + i) by omega, decide_false, Bool.false_and, Bool.or_false,
               show 19 + i - 19 = i by omega]
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, h9 ⟨i, hlt⟩, u16_toUInt32_lsb]
    simp [hi]
  · have hge : i - 9 < 7 := by omega
    have hmf := h9f ⟨i - 9, hge⟩
    rw [show 9 + (i - 9) = i by omega] at hmf
    rw [hmf, Bool.and_false]
    have hcuBit : cuRefund.toBitVec.getLsbD i = false := by
      have hlt2 : cuRefund.toBitVec.toNat < 2 ^ i := by
        have hpow : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        change cuRefund.toNat < 2 ^ i; omega
      rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow hlt2
    exact hcuBit.symm

theorem unpackTrapKind_pack (pc : UInt32) (cuRefund : UInt16) (kind : UInt8)
    (hk : kind.toNat < 16) :
    unpackTrapKind (packPcCuKind pc cuRefund kind) = kind := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold unpackTrapKind packPcCuKind
  have h4 : ∀ m : Fin 4, (0xF : UInt32).toBitVec.getLsbD m.val = true := by decide
  have h4f : ∀ m : Fin 4, (0xF : UInt32).toBitVec.getLsbD (4 + m.val) = false := by decide
  have h9f : ∀ m : Fin 4, (0x1FF : UInt32).toBitVec.getLsbD (9 + m.val) = false := by decide
  have h19f : ∀ m : Fin 13, (0x7FFFF : UInt32).toBitVec.getLsbD (19 + m.val) = false := by decide
  have s19 : (19 : UInt32).toNat = 19 := rfl
  have s28 : (28 : UInt32).toNat = 28 := rfl
  rw [u32_toUInt8_lsb _ i hi, UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_lsb _ 28 (by decide) i, s28]
  by_cases hlt : i < 4
  · rw [h4 ⟨i, hlt⟩, Bool.and_true]
    simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_and, BitVec.getLsbD_and]
    rw [u32_shl_lsb _ 19 (by decide) (28 + i) (by omega), u32_shl_lsb _ 28 (by decide) (28 + i) (by omega), s19, s28]
    have hmf1 := h19f ⟨9 + i, by omega⟩
    rw [show 19 + (9 + i) = 28 + i by omega] at hmf1
    have hmf2 := h9f ⟨i, hlt⟩
    rw [hmf1, Bool.and_false, Bool.false_or]
    simp only [show 19 ≤ 28 + i by omega, decide_true, Bool.true_and,
               show 28 ≤ 28 + i by omega, show 28 + i - 19 = 9 + i by omega,
               show 28 + i - 28 = i by omega]
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, hmf2, Bool.and_false, Bool.false_or,
        UInt32.toBitVec_and, BitVec.getLsbD_and, h4 ⟨i, hlt⟩, u8_toUInt32_lsb]
    simp [hi]
  · have hge : i - 4 < 4 := by omega
    have hmf := h4f ⟨i - 4, hge⟩
    rw [show 4 + (i - 4) = i by omega] at hmf
    rw [hmf, Bool.and_false]
    have hkBit : kind.toBitVec.getLsbD i = false := by
      have hlt2 : kind.toBitVec.toNat < 2 ^ i := by
        have hpow : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        change kind.toNat < 2 ^ i; omega
      rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow hlt2
    exact hkBit.symm

/-- **LuaJIT/Wasm Sorted Return-Address `TrapSiteTable`:**
    Flat 8-byte-per-entry data-only slab `(retOffFromEnd : UInt32, packedPcCuKind : UInt32)`
    replacing executable per-site `faultStubs`. During backward (`mcp` ↓) emission, `retOffFromEnd`
    grows strictly monotonically so entries arrive ALREADY sorted in ascending order (`O(1)` push!). -/
structure TrapSiteTable where
  buf   : ByteArray
  count : Nat
  hsz   : buf.size = 8 * count

namespace TrapSiteTable

/-- Empty `TrapSiteTable`. -/
def empty : TrapSiteTable where
  buf   := ByteArray.empty
  count := 0
  hsz   := rfl

/-- Read `retOffFromEnd : UInt32` of entry `i` (`0` if OOB). -/
@[inline] def retOffAt (t : TrapSiteTable) (i : Nat) : UInt32 :=
  baReadU32LE t.buf (8 * i)

/-- Read `packedPcCuKind : UInt32` of entry `i` (`0` if OOB). -/
@[inline] def packedAt (t : TrapSiteTable) (i : Nat) : UInt32 :=
  baReadU32LE t.buf (8 * i + 4)

/-- Strict ascending sort invariant on `retOffFromEnd` across `[0 .. count)`. -/
def Sorted (t : TrapSiteTable) : Prop :=
  ∀ i j, i < j → j < t.count → (t.retOffAt i).toNat < (t.retOffAt j).toNat

theorem sorted_empty : empty.Sorted := fun _ _ _ hj => by cases hj

/-- Append one 8-byte `(retOffFromEnd, packedPcCuKind)` record onto `t` (in `O(1)` amortized!). -/
def pushEntry (t : TrapSiteTable) (retOffFromEnd packedPcCuKind : UInt32) : TrapSiteTable :=
  let b1 := (((t.buf.push retOffFromEnd.toUInt8)
    |>.push (retOffFromEnd >>> 8).toUInt8)
    |>.push (retOffFromEnd >>> 16).toUInt8)
    |>.push (retOffFromEnd >>> 24).toUInt8
  let b2 := (((b1.push packedPcCuKind.toUInt8)
    |>.push (packedPcCuKind >>> 8).toUInt8)
    |>.push (packedPcCuKind >>> 16).toUInt8)
    |>.push (packedPcCuKind >>> 24).toUInt8
  { buf   := b2
    count := t.count + 1
    hsz   := by
      simp only [b2, b1, ByteArray.size_push, t.hsz]
      omega }

private theorem pushU32LE_get!_lt (b : ByteArray) (w : UInt32) (j : Nat) (hj : j < b.size) :
    ((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8).get! j =
      b.get! j := by
  rw [CodeBuf.byteArray_get!_push_lt _ _ (by simp [ByteArray.size_push]; omega),
      CodeBuf.byteArray_get!_push_lt _ _ (by simp [ByteArray.size_push]; omega),
      CodeBuf.byteArray_get!_push_lt _ _ (by simp [ByteArray.size_push]; omega),
      CodeBuf.byteArray_get!_push_lt _ _ hj]

private theorem pushU32LE_read_self (b : ByteArray) (w : UInt32) :
    baReadU32LE
      ((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8)
      b.size = w := by
  unfold baReadU32LE
  have hsz : ((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8).size = b.size + 4 := by
    simp [ByteArray.size_push]
  rw [hsz]
  simp only [Nat.le_refl, ↓reduceIte]
  rw [CodeBuf.byteArray_get!_push_lt _ _ (by simp [ByteArray.size_push]; omega),
      CodeBuf.byteArray_get!_push_lt _ _ (by simp [ByteArray.size_push]; omega),
      CodeBuf.byteArray_get!_push_lt _ _ (by simp [ByteArray.size_push]),
      CodeBuf.byteArray_get!_push_self]
  rw [CodeBuf.byteArray_get!_push_lt _ _ (by simp [ByteArray.size_push]),
      CodeBuf.byteArray_get!_push_lt _ _ (by simp [ByteArray.size_push]),
      show b.size + 1 = (b.push w.toUInt8).size by rw [ByteArray.size_push],
      CodeBuf.byteArray_get!_push_self]
  rw [CodeBuf.byteArray_get!_push_lt _ _ (by simp [ByteArray.size_push]),
      show b.size + 2 = ((b.push w.toUInt8).push (w >>> 8).toUInt8).size by simp [ByteArray.size_push],
      CodeBuf.byteArray_get!_push_self]
  rw [show b.size + 3 = (((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).size by
        simp [ByteArray.size_push],
      CodeBuf.byteArray_get!_push_self]
  exact CodeBuf.u32_le_pack_raw w

theorem retOffAt_pushEntry_lt (t : TrapSiteTable) (r p : UInt32) (i : Nat) (hi : i < t.count) :
    (t.pushEntry r p).retOffAt i = t.retOffAt i := by
  unfold retOffAt pushEntry baReadU32LE
  dsimp only
  have hsz1 : ((((t.buf.push r.toUInt8).push (r >>> 8).toUInt8).push (r >>> 16).toUInt8).push (r >>> 24).toUInt8).size = 8 * t.count + 4 := by
    simp [ByteArray.size_push, t.hsz]
  have hsz2 : ((((((((t.buf.push r.toUInt8).push (r >>> 8).toUInt8).push (r >>> 16).toUInt8).push (r >>> 24).toUInt8).push p.toUInt8).push (p >>> 8).toUInt8).push (p >>> 16).toUInt8).push (p >>> 24).toUInt8).size = 8 * t.count + 8 := by
    simp [ByteArray.size_push, t.hsz]
  rw [hsz2, t.hsz]
  have hc1 : 8 * i + 4 ≤ 8 * t.count + 8 := by omega
  have hc2 : 8 * i + 4 ≤ 8 * t.count := by omega
  simp only [hc1, hc2, ↓reduceIte]
  repeat rw [pushU32LE_get!_lt _ p _ (by rw [hsz1]; omega)]
  repeat rw [pushU32LE_get!_lt _ r _ (by rw [t.hsz]; omega)]

theorem retOffAt_pushEntry_self (t : TrapSiteTable) (r p : UInt32) :
    (t.pushEntry r p).retOffAt t.count = r := by
  unfold retOffAt pushEntry
  dsimp only
  let b1 := (((t.buf.push r.toUInt8).push (r >>> 8).toUInt8).push (r >>> 16).toUInt8).push (r >>> 24).toUInt8
  have hsz1 : b1.size = 8 * t.count + 4 := by simp [b1, ByteArray.size_push, t.hsz]
  have hsz2 : ((((b1.push p.toUInt8).push (p >>> 8).toUInt8).push (p >>> 16).toUInt8).push (p >>> 24).toUInt8).size = 8 * t.count + 8 := by
    simp [ByteArray.size_push, hsz1]
  have hread : baReadU32LE ((((b1.push p.toUInt8).push (p >>> 8).toUInt8).push (p >>> 16).toUInt8).push (p >>> 24).toUInt8) (8 * t.count) =
      baReadU32LE b1 (8 * t.count) := by
    unfold baReadU32LE
    rw [hsz2, hsz1]
    have h1 : 8 * t.count + 4 ≤ 8 * t.count + 8 := by omega
    have h2 : 8 * t.count + 4 ≤ 8 * t.count + 4 := Nat.le_refl _
    simp only [h1, h2, ↓reduceIte]
    rw [pushU32LE_get!_lt b1 p (8 * t.count) (by rw [hsz1]; omega),
        pushU32LE_get!_lt b1 p (8 * t.count + 1) (by rw [hsz1]; omega),
        pushU32LE_get!_lt b1 p (8 * t.count + 2) (by rw [hsz1]; omega),
        pushU32LE_get!_lt b1 p (8 * t.count + 3) (by rw [hsz1]; omega)]
  change baReadU32LE ((((b1.push p.toUInt8).push (p >>> 8).toUInt8).push (p >>> 16).toUInt8).push (p >>> 24).toUInt8) (8 * t.count) = r
  rw [hread, ← t.hsz]
  exact pushU32LE_read_self t.buf r

theorem packedAt_pushEntry_self (t : TrapSiteTable) (r p : UInt32) :
    (t.pushEntry r p).packedAt t.count = p := by
  unfold packedAt pushEntry
  dsimp only
  let b1 := (((t.buf.push r.toUInt8).push (r >>> 8).toUInt8).push (r >>> 16).toUInt8).push (r >>> 24).toUInt8
  have hsz1 : b1.size = 8 * t.count + 4 := by simp [b1, ByteArray.size_push, t.hsz]
  change baReadU32LE ((((b1.push p.toUInt8).push (p >>> 8).toUInt8).push (p >>> 16).toUInt8).push (p >>> 24).toUInt8) (8 * t.count + 4) = p
  rw [← hsz1]
  exact pushU32LE_read_self b1 p

/-- Appending a strictly larger `retOffFromEnd` (automatic during backward `mcp` ↓ emission!)
    preserves `TrapSiteTable.Sorted` in `O(1)` with ZERO sorting pass! -/
theorem pushEntry_sorted (t : TrapSiteTable) (r p : UInt32)
    (hsort : t.Sorted)
    (hgt : ∀ i, i < t.count → (t.retOffAt i).toNat < r.toNat) :
    (t.pushEntry r p).Sorted := by
  intro i j hij hj
  change j < t.count + 1 at hj
  by_cases hjlt : j < t.count
  · rw [retOffAt_pushEntry_lt t r p i (by omega), retOffAt_pushEntry_lt t r p j hjlt]
    exact hsort i j hij hjlt
  · have hjeq : j = t.count := by omega
    subst hjeq
    rw [retOffAt_pushEntry_lt t r p i (by omega), retOffAt_pushEntry_self]
    exact hgt i (by omega)

/-- Build a flat 8-byte/entry `TrapSiteTable` from an array of `(retOffFromEnd, packedPcCuKind)` pairs. -/
def ofArray (entries : Array (UInt32 × UInt32)) : TrapSiteTable :=
  entries.foldl (init := empty) fun acc (r, p) => acc.pushEntry r p

/-- **`O(log N)` Binary Search over Sorted `TrapSiteTable` (`lookupTrapSite`):**
    Halves `[lo, hi)` at every step (`≤ ⌊log₂(count)⌋ + 1` steps, structural recursion on `fuel`). -/
def lookupTrapSiteLoop (t : TrapSiteTable) (key : UInt32) : Nat → Nat → Nat → Option UInt32
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo ≥ hi then none
    else
      let mid := lo + (hi - lo) / 2
      let kMid := t.retOffAt mid
      if kMid == key then
        some (t.packedAt mid)
      else if kMid < key then
        lookupTrapSiteLoop t key fuel (mid + 1) hi
      else
        lookupTrapSiteLoop t key fuel lo mid

def lookupTrapSite (t : TrapSiteTable) (key : UInt32) : Option UInt32 :=
  lookupTrapSiteLoop t key t.count 0 t.count

private theorem lookupTrapSiteLoop_spec (t : TrapSiteTable) (key : UInt32) (hsort : t.Sorted) :
    ∀ fuel lo hi v,
      hi ≤ t.count →
      hi - lo ≤ fuel →
      (lookupTrapSiteLoop t key fuel lo hi = some v ↔
        ∃ i, lo ≤ i ∧ i < hi ∧ t.retOffAt i = key ∧ t.packedAt i = v)
  | 0, lo, hi, v, _, hspan => by
    unfold lookupTrapSiteLoop
    constructor
    · intro h; cases h
    · rintro ⟨i, h1, h2, _, _⟩; omega
  | fuel + 1, lo, hi, v, hhi, hspan => by
    unfold lookupTrapSiteLoop
    by_cases hge : lo ≥ hi
    · simp only [hge, ↓reduceIte]
      constructor
      · intro h; cases h
      · rintro ⟨i, h1, h2, _, _⟩; omega
    · simp only [hge, ↓reduceIte]
      let mid := lo + (hi - lo) / 2
      have hmidLo : lo ≤ mid := by omega
      have hmidHi : mid < hi := by omega
      have hmidCnt : mid < t.count := by omega
      by_cases heq : (t.retOffAt (lo + (hi - lo) / 2) == key) = true
      · simp only [heq, ↓reduceIte, Option.some.injEq]
        have hkm : t.retOffAt mid = key := beq_iff_eq.mp heq
        constructor
        · intro hv; exact ⟨mid, hmidLo, hmidHi, hkm, hv⟩
        · rintro ⟨i, hi1, hi2, hik, hiv⟩
          by_cases hcmp : i = mid
          · subst hcmp; exact hiv
          · exfalso
            rcases Nat.lt_or_gt_of_ne hcmp with hlt | hgt
            · have hlt' := hsort i mid hlt hmidCnt
              rw [hik, hkm] at hlt'; omega
            · have hlt' := hsort mid i hgt (by omega)
              rw [hik, hkm] at hlt'; omega
      · have heqf : (t.retOffAt (lo + (hi - lo) / 2) == key) = false := Bool.eq_false_iff.mpr heq
        have hne : t.retOffAt mid ≠ key := fun h => heq (beq_iff_eq.mpr h)
        simp only [heqf, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : t.retOffAt (lo + (hi - lo) / 2) < key
        · simp only [hlt, ↓reduceIte]
          rw [lookupTrapSiteLoop_spec t key hsort fuel (mid + 1) hi v hhi (by omega)]
          constructor
          · rintro ⟨i, h1, h2, h3, h4⟩; exact ⟨i, by omega, h2, h3, h4⟩
          · rintro ⟨i, h1, h2, h3, h4⟩
            have hiGt : mid < i := by
              by_cases hc : i ≤ mid
              · exfalso
                by_cases him : i = mid
                · subst him; exact hne h3
                · have hlt1 := hsort i mid (by omega) hmidCnt
                  have hlt2 : (t.retOffAt mid).toNat < key.toNat := hlt
                  rw [h3] at hlt1
                  omega
              · omega
            exact ⟨i, by omega, h2, h3, h4⟩
        · simp only [hlt, ↓reduceIte]
          have hgt : key.toNat < (t.retOffAt mid).toNat := by
            have hle : ¬ (t.retOffAt mid).toNat < key.toNat := hlt
            have hneNat : (t.retOffAt mid).toNat ≠ key.toNat := fun hn =>
              hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn))
            omega
          rw [lookupTrapSiteLoop_spec t key hsort fuel lo mid v (by omega) (by omega)]
          constructor
          · rintro ⟨i, h1, h2, h3, h4⟩; exact ⟨i, h1, by omega, h3, h4⟩
          · rintro ⟨i, h1, h2, h3, h4⟩
            have hiLt : i < mid := by
              by_cases hc : mid ≤ i
              · exfalso
                by_cases him : i = mid
                · subst him; exact hne h3
                · have hlt1 := hsort mid i (by omega) (by omega)
                  rw [h3] at hlt1
                  omega
              · omega
            exact ⟨i, h1, hiLt, h3, h4⟩

/-- **Universal `O(log N)` Binary Search Soundness & Completeness (`lookupTrapSite_exact`):**
    On any sorted `TrapSiteTable`, `t.lookupTrapSite key = some v` holds IF AND ONLY IF there
    exists an entry `i < t.count` with `t.retOffAt i = key` and `t.packedAt i = v`! -/
theorem lookupTrapSite_exact (t : TrapSiteTable) (key v : UInt32) (hsort : t.Sorted) :
    t.lookupTrapSite key = some v ↔
      ∃ i, i < t.count ∧ t.retOffAt i = key ∧ t.packedAt i = v := by
  unfold lookupTrapSite
  rw [lookupTrapSiteLoop_spec t key hsort t.count 0 t.count v (Nat.le_refl _) (by omega)]
  constructor
  · rintro ⟨i, _, h2, h3, h4⟩; exact ⟨i, h2, h3, h4⟩
  · rintro ⟨i, h2, h3, h4⟩; exact ⟨i, Nat.zero_le _, h2, h3, h4⟩

/-- Direct finalized-return-address lookup bridge: given a finalized `BackwardBuf` of size
    `code.size = bb.used` and a trap site recorded at `retOffFromEnd = t.retOffAt i ≤ bb.used`,
    converting the runtime return offset `finalRetOff = bb.finalOff retOffFromEnd` back to
    `code.size - finalRetOff` recovers `some (t.packedAt i)` in `O(log N)`! -/
theorem lookupTrapSite_finalOff_exact (bb : BackwardBuf) (t : TrapSiteTable)
    (i : Nat) (hsort : t.Sorted) (hi : i < t.count)
    (hle : (t.retOffAt i).toNat ≤ bb.used) :
    let code := bb.finalizeBackwardBuf
    let finalRetOff := bb.finalOff (t.retOffAt i).toNat
    t.lookupTrapSite (code.size - finalRetOff).toUInt32 = some (t.packedAt i) := by
  dsimp only
  have hkey : ((bb.finalizeBackwardBuf).size - bb.finalOff (t.retOffAt i).toNat).toUInt32 =
      t.retOffAt i := by
    rw [BackwardBuf.finalizeBackwardBuf_size]
    unfold BackwardBuf.finalOff
    rw [show bb.used - (bb.used - (t.retOffAt i).toNat) = (t.retOffAt i).toNat by omega]
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (t.retOffAt i).toNat % 2 ^ 32 = (t.retOffAt i).toNat
    exact Nat.mod_eq_of_lt (t.retOffAt i).toBitVec.isLt
  rw [hkey, lookupTrapSite_exact t (t.retOffAt i) (t.packedAt i) hsort]
  exact ⟨i, hi, rfl, rfl⟩

end TrapSiteTable

/-! ## 6. Generic RPO-Backward Layout Driver (`emitColdThenBlocksBackward`) -/

/-- Emit bottom-up layout in ONE pass:
    1. Cold data tables (`canonicalColdTable`, `unifiedColdTable`, `trapSiteTable`) & shared cold
       stubs at the bottom (high addresses, small `offFromEnd`, bound immediately in `labels`).
    2. Hot basic blocks walked backward (`N - 1` down to `0`), binding each block's target ID at
       its entry `mcp` (automatically resolving any loop back-edges targeting that block!). -/
def emitBlocksBackwardLoop (numBlocks : Nat)
    (emitOneBlock : Nat → BackwardBuf → BackwardBuf) :
    Nat → BackwardBuf → BackwardBuf
  | 0, bb => bb
  | idx + 1, bb =>
    let bb' := emitOneBlock idx bb
    emitBlocksBackwardLoop numBlocks emitOneBlock idx bb'

def emitBlocksBackward (numBlocks : Nat)
    (emitOneBlock : Nat → BackwardBuf → BackwardBuf)
    (bbCold : BackwardBuf) : BackwardBuf :=
  emitBlocksBackwardLoop numBlocks emitOneBlock numBlocks bbCold

theorem emitBlocksBackward_kripke_mono (numBlocks : Nat)
    (emitOneBlock : Nat → BackwardBuf → BackwardBuf)
    (hmono : ∀ idx bb, IVarSlab.Le bb.labels (emitOneBlock idx bb).labels)
    (bbCold : BackwardBuf) :
    IVarSlab.Le bbCold.labels (emitBlocksBackward numBlocks emitOneBlock bbCold).labels := by
  unfold emitBlocksBackward
  suffices ∀ rem bb, IVarSlab.Le bb.labels (emitBlocksBackwardLoop numBlocks emitOneBlock rem bb).labels from
    this numBlocks bbCold
  intro rem
  induction rem with
  | zero => intro bb; exact IVarSlab.Le.refl _
  | succ k ih =>
    intro bb
    unfold emitBlocksBackwardLoop
    exact IVarSlab.Le.trans (hmono k bb) (ih (emitOneBlock k bb))

/-! ## 7. Compile-Time Allowlist Axiom Gate (`#trjitt_verify_axioms`) -/

#trjitt_verify_axioms baSetU8_size
#trjitt_verify_axioms baSetU8_get!_self
#trjitt_verify_axioms baSetU8_get!_ne
#trjitt_verify_axioms copySlice_inPlace_size
#trjitt_verify_axioms copySlice_inPlace_get!_mid
#trjitt_verify_axioms copySlice_inPlace_get!_right
#trjitt_verify_axioms byteArray_extract_size
#trjitt_verify_axioms byteArray_extract_get!
#trjitt_verify_axioms byteArray_extract_sliceAt
#trjitt_verify_axioms BackwardBuf.ensureSpace_suffixInv
#trjitt_verify_axioms BackwardBuf.prependU8_suffixInv
#trjitt_verify_axioms BackwardBuf.prependU16LE_suffixInv
#trjitt_verify_axioms BackwardBuf.prependU32LE_suffixInv
#trjitt_verify_axioms BackwardBuf.prependU64LE_suffixInv
#trjitt_verify_axioms BackwardBuf.prependByteArray_suffixInv
#trjitt_verify_axioms BackwardBuf.prependBytes_suffixInv
#trjitt_verify_axioms BackwardBuf.emitX64Jmp_suffixInv
#trjitt_verify_axioms BackwardBuf.emitX64Jcc_suffixInv
#trjitt_verify_axioms BackwardBuf.emitArm64Bcond_suffixInv
#trjitt_verify_axioms BackwardBuf.emitArm64Cbz64_suffixInv
#trjitt_verify_axioms BackwardBuf.bindTargetHere_kripke_mono
#trjitt_verify_axioms BackwardBuf.bindTargetHere_suffixInv
#trjitt_verify_axioms BackwardBuf.finalizeBackwardBuf_size
#trjitt_verify_axioms BackwardBuf.finalizeBackwardBuf_sliceAt
#trjitt_verify_axioms BackwardBuf.forwardJmp_disp_exact
#trjitt_verify_axioms BackwardBuf.forwardJcc_disp_exact
#trjitt_verify_axioms BackwardBuf.arm64ForwardBcond_exact
#trjitt_verify_axioms BackwardBuf.arm64ForwardCbz_exact
#trjitt_verify_axioms BackwardBuf.backEdgePatch_disp_exact
#trjitt_verify_axioms BackwardBuf.backEdgePatch_x64Rel8_exact
#trjitt_verify_axioms canonicalColdTable_size
#trjitt_verify_axioms readColdWordAt_pc_exact
#trjitt_verify_axioms readU64LE_canonicalColdTable_exact
#trjitt_verify_axioms readColdWordAt_lddw_pair_exact
#trjitt_verify_axioms canonicalColdTableRaw_size
#trjitt_verify_axioms encodeUnifiedColdTable_size
#trjitt_verify_axioms decodeUnifiedColdEntryAt_exact
#trjitt_verify_axioms buildCallxMidColdEntries_linear
#trjitt_verify_axioms unpackTrapPc_pack
#trjitt_verify_axioms unpackTrapCuRefund_pack
#trjitt_verify_axioms unpackTrapKind_pack
#trjitt_verify_axioms TrapSiteTable.pushEntry_sorted
#trjitt_verify_axioms TrapSiteTable.lookupTrapSite_exact
#trjitt_verify_axioms TrapSiteTable.lookupTrapSite_finalOff_exact
#trjitt_verify_axioms emitBlocksBackward_kripke_mono

end Trjitt.Backend.BackwardBuf
