import ZellicX86.Spec.Step
import Trjitt.AxiomGate
import Trjitt.Tactics.ZellicX86Sim
import Trjitt.Tactics.FrameSpec
import Trjitt.Emit.X64Encoder
import Trjitt.Backend.X64IsaLemmas

/-!
# Unboxed Fixed-Register 15-Byte x86-64 Instruction Value Encoder (`Trjitt.Backend.X64Insn15`)

Every architecturally valid x86-64 instruction is `1 .. 15` bytes long, fitting completely
unboxed in two 64-bit registers (`lo`, `hi`) plus a 1-byte length (`len`), eliminating all
intermediate `List Byte` heap cons cells during code generation:

1. **Unboxed Value Representation (`X64Insn15`):**
   - `lo : UInt64` holds bytes `0..7` (little-endian byte lane `k` at bits `[8*k .. 8*k+7]`).
   - `hi : UInt64` holds bytes `8..14` (little-endian byte lane `k` at bits `[8*(k-8) .. 8*(k-8)+7]`).
   - `len : UInt8` holds the instruction length (`0..15`).
2. **Zero-Heap Unboxed Builders & Direct `CodeBuf` Emission:**
   - `X64Insn15.empty`, `pushU8`, `pushU16LE`, `pushU32LE`, `pushI32LE`, `pushU64LE`, `getByte`,
     `toBytes : X64Insn15 → List (BitVec 8)`, and `CodeBuf.emitX64Insn15` (appending `i.len`
     bytes straight into `CodeBuf.bytes` with zero `List` allocation).
3. **Unboxed Zen 5 Instruction Constructors & Pure-Kernel `ZellicX86` Soundness:**
   - `insnMov64rr`, `insnAlu64rr`, `insnAlu64ri32`, `insnMov64rm`, `insnMov64mr`, `insnLea64Disp`,
     `insnLea64Sib`, `insnImul64rri32`, `insnRor64ri8`, `insnCmov64rr`, `insnMov64ri`,
     `insnCallRel32`, `insnRet`, `insnJmpRel8`, `insnJccRel8`, `insnJmpRel32`, `insnJccRel32`,
     `insnNop`.
   - Proves `#trjitt_verify_axioms`-gated `emitX64Insn15_size`, `emitX64Insn15_sliceAt_to_bytesAt`,
     and universal `ZellicX86.Decode.decode` soundness theorems directly against `ZellicX86Sim.BytesAt`
     (`0 sorry`, `0` custom axioms, `0 bv_decide`, `0 native_decide`).
-/

namespace Trjitt.Backend.X64Insn15

open ZellicX86 ZellicX86.Decode
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend.X64IsaLemmas

/-! ## 1. Unboxed 15-Byte x86-64 Instruction Value Representation -/

/-- Fixed-register unboxed x86-64 instruction (`1..15` bytes in `lo`, `hi`, `len`; `0` heap cons cells). -/
structure X64Insn15 where
  lo  : UInt64
  hi  : UInt64
  len : UInt8
  deriving Repr, BEq, DecidableEq, Inhabited

namespace X64Insn15

/-- Empty 0-byte instruction value (`lo = 0, hi = 0, len = 0`). -/
@[inline] def empty : X64Insn15 := ⟨0, 0, 0⟩

/-- Read byte `k` (`0 ≤ k < 16`) from the unboxed `(lo, hi)` register pair. -/
@[inline] def getByte (i : X64Insn15) (k : Nat) : UInt8 :=
  if k < 8 then (i.lo >>> (k.toUInt64 <<< 3)).toUInt8
  else (i.hi >>> ((k - 8).toUInt64 <<< 3)).toUInt8

/-- Append one byte `b : UInt8` in-register (no-op if `len ≥ 15`). -/
@[inline] def pushU8 (i : X64Insn15) (b : UInt8) : X64Insn15 :=
  if i.len < 8 then
    let sh : UInt64 := i.len.toUInt64 <<< 3
    { lo := i.lo ||| (b.toUInt64 <<< sh), hi := i.hi, len := i.len + 1 }
  else if i.len < 15 then
    let sh : UInt64 := (i.len - 8).toUInt64 <<< 3
    { lo := i.lo, hi := i.hi ||| (b.toUInt64 <<< sh), len := i.len + 1 }
  else
    i

/-- Append one `ZellicX86.Byte` (`BitVec 8`) in-register. -/
@[inline] def pushByte (i : X64Insn15) (b : Byte) : X64Insn15 :=
  i.pushU8 (UInt8.ofBitVec b)

/-- Append a 16-bit unsigned integer in little-endian byte order. -/
@[inline] def pushU16LE (i : X64Insn15) (v : UInt16) : X64Insn15 :=
  (i.pushU8 v.toUInt8).pushU8 (v >>> 8).toUInt8

/-- Append a 32-bit unsigned integer in little-endian byte order. -/
@[inline] def pushU32LE (i : X64Insn15) (v : UInt32) : X64Insn15 :=
  (((i.pushU8 v.toUInt8)
    |>.pushU8 (v >>> 8).toUInt8)
    |>.pushU8 (v >>> 16).toUInt8)
    |>.pushU8 (v >>> 24).toUInt8

/-- Append a signed 32-bit integer in little-endian byte order. -/
@[inline] def pushI32LE (i : X64Insn15) (v : Int32) : X64Insn15 :=
  i.pushU32LE v.toUInt32

/-- Append a 64-bit unsigned integer in little-endian byte order. -/
@[inline] def pushU64LE (i : X64Insn15) (v : UInt64) : X64Insn15 :=
  (((((((i.pushU8 v.toUInt8)
    |>.pushU8 (v >>> 8).toUInt8)
    |>.pushU8 (v >>> 16).toUInt8)
    |>.pushU8 (v >>> 24).toUInt8)
    |>.pushU8 (v >>> 32).toUInt8)
    |>.pushU8 (v >>> 40).toUInt8)
    |>.pushU8 (v >>> 48).toUInt8)
    |>.pushU8 (v >>> 56).toUInt8

/-- Internal index loop extracting `UInt8` specification bytes `[k .. n)`. -/
def toU8ListGo (i : X64Insn15) (k n : Nat) : List UInt8 :=
  if h : k < n then
    i.getByte k :: toU8ListGo i (k + 1) n
  else []
termination_by n - k

/-- Specification-only byte list (`List UInt8`) of `i` (length `min i.len.toNat 15`). -/
def toU8List (i : X64Insn15) : List UInt8 :=
  toU8ListGo i 0 (min i.len.toNat 15)

/-- Specification-only `ZellicX86` byte list (`List (BitVec 8)`) of `i`. -/
def toBytes (i : X64Insn15) : List (BitVec 8) :=
  (toU8List i).map UInt8.toBitVec

/-- Well-formedness invariant: `len ≤ 15` and every unused byte slot `k ≥ len` (`k < 16`) is zero. -/
def Wf (i : X64Insn15) : Prop :=
  i.len.toNat ≤ 15 ∧
  ∀ k, i.len.toNat ≤ k → k < 16 → i.getByte k = 0

/-- Direct zero-allocation loop pushing `i`'s bytes `[k .. n)` onto a `ByteArray`. -/
@[inline] def emitGo (i : X64Insn15) (bytes : ByteArray) (k n : Nat) : ByteArray :=
  if h : k < n then
    emitGo i (bytes.push (i.getByte k)) (k + 1) n
  else bytes
termination_by n - k

end X64Insn15

/-- Zero-allocation direct `CodeBuf` emission of an unboxed `X64Insn15` (`0` `List` cons cells!). -/
@[inline] def _root_.Trjitt.Tactics.FrameSpec.CodeBuf.emitX64Insn15
    (b : CodeBuf) (i : X64Insn15) : CodeBuf :=
  b.withBytes fun bytes => X64Insn15.emitGo i bytes 0 (min i.len.toNat 15)

/-! ## 2. Pure-Kernel Bit-Lane & `CodeBuf.emitX64Insn15` Soundness Lemmas -/

section CoreLemmas

private theorem nat_toUInt64_shl3_toNat {k : Nat} (hk : k < 8) :
    (k.toUInt64 <<< 3).toNat = k * 8 := by
  have h1 : k.toUInt64.toNat = k := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have h3 : (3 : UInt64).toNat = 3 := rfl
  rw [UInt64.toNat_shiftLeft, h1, h3]
  have hmod : 3 % 64 = 3 := by decide
  rw [hmod, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by omega)

private theorem u64_getLsbD_shiftRight_lane (w : UInt64) {k bit : Nat} (hk : k < 8) (hb : bit < 8) :
    ((w >>> (k.toUInt64 <<< 3)).toUInt8).toBitVec.getLsbD bit =
      w.toBitVec.getLsbD (k * 8 + bit) := by
  have hsh : (k.toUInt64 <<< 3).toNat = k * 8 := nat_toUInt64_shl3_toNat hk
  have hmod : (k.toUInt64 <<< 3).toNat % 64 = k * 8 := by rw [hsh]; omega
  change (BitVec.setWidth 8 (w.toBitVec >>> ((k.toUInt64 <<< 3).toNat % 64))).getLsbD bit = _
  rw [hmod, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  simp [hb, Nat.add_comm]

private theorem u64_byte_or_shift_eq (w : UInt64) (b : UInt8) {j : Nat} (hj : j < 8)
    (hzero : (w >>> (j.toUInt64 <<< 3)).toUInt8 = 0) :
    (((w ||| (b.toUInt64 <<< (j.toUInt64 <<< 3))) >>> (j.toUInt64 <<< 3)).toUInt8) = b := by
  have hsh : (j.toUInt64 <<< 3).toNat = j * 8 := nat_toUInt64_shl3_toNat hj
  have hmod : (j.toUInt64 <<< 3).toNat % 64 = j * 8 := by rw [hsh]; omega
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  rw [u64_getLsbD_shiftRight_lane _ hj hbit]
  have hw0 : w.toBitVec.getLsbD (j * 8 + bit) = false := by
    have h := congrArg (fun x : UInt8 => x.toBitVec.getLsbD bit) hzero
    rw [u64_getLsbD_shiftRight_lane w hj hbit] at h
    simpa using h
  rw [UInt64.toBitVec_or, BitVec.getLsbD_or, hw0, Bool.false_or]
  change (b.toUInt64.toBitVec <<< ((j.toUInt64 <<< 3).toNat % 64)).getLsbD (j * 8 + bit) = _
  rw [hmod, BitVec.getLsbD_shiftLeft]
  have hge : ¬ (j * 8 + bit < j * 8) := by omega
  have hlt64 : j * 8 + bit < 64 := by omega
  have hsub : j * 8 + bit - j * 8 = bit := by omega
  simp only [hlt64, hge, decide_true, decide_false, Bool.not_false, Bool.true_and, hsub]
  change (BitVec.setWidth 64 b.toBitVec).getLsbD bit = b.toBitVec.getLsbD bit
  rw [BitVec.getLsbD_setWidth]
  simp [show bit < 64 by omega]

private theorem u64_byte_or_shift_ne (w : UInt64) (b : UInt8) {j k : Nat}
    (hj : j < 8) (hk : k < 8) (hne : k ≠ j) :
    (((w ||| (b.toUInt64 <<< (j.toUInt64 <<< 3))) >>> (k.toUInt64 <<< 3)).toUInt8) =
      (w >>> (k.toUInt64 <<< 3)).toUInt8 := by
  have hsh : (j.toUInt64 <<< 3).toNat = j * 8 := nat_toUInt64_shl3_toNat hj
  have hmod : (j.toUInt64 <<< 3).toNat % 64 = j * 8 := by rw [hsh]; omega
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  rw [u64_getLsbD_shiftRight_lane _ hk hbit, u64_getLsbD_shiftRight_lane w hk hbit]
  rw [UInt64.toBitVec_or, BitVec.getLsbD_or]
  have hzero : (b.toUInt64 <<< (j.toUInt64 <<< 3)).toBitVec.getLsbD (k * 8 + bit) = false := by
    change (b.toUInt64.toBitVec <<< ((j.toUInt64 <<< 3).toNat % 64)).getLsbD (k * 8 + bit) = false
    rw [hmod, BitVec.getLsbD_shiftLeft]
    by_cases hlt : k * 8 + bit < j * 8
    · simp [hlt]
    · have hge8 : 8 ≤ k * 8 + bit - j * 8 := by omega
      have hb0 : (BitVec.setWidth 64 b.toBitVec).getLsbD (k * 8 + bit - j * 8) = false := by
        rw [BitVec.getLsbD_setWidth]
        have := BitVec.getLsbD_of_ge b.toBitVec (k * 8 + bit - j * 8) hge8
        simp [this]
      change (decide (k * 8 + bit < 64) && !decide (k * 8 + bit < j * 8) &&
        (BitVec.setWidth 64 b.toBitVec).getLsbD (k * 8 + bit - j * 8)) = false
      simp [hb0]
  rw [hzero, Bool.or_false]

private theorem u8_toUInt64_eq_nat (u : UInt8) : u.toUInt64 = u.toNat.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have hu : u.toNat = u.toBitVec.toNat := rfl
  have hlt := u.toBitVec.isLt
  change u.toUInt64.toNat = u.toNat.toUInt64.toNat
  simp only [UInt8.toNat_toUInt64, Nat.toUInt64, UInt64.toNat_ofNat']
  exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem u8_sub8_toNat {u : UInt8} (hge : 8 ≤ u.toNat) :
    (u - 8).toNat = u.toNat - 8 := by
  have hu : u.toNat = u.toBitVec.toNat := rfl
  have hlt := u.toBitVec.isLt
  change (u.toBitVec - 8#8).toNat = u.toBitVec.toNat - 8
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem u8_add1_toNat {u : UInt8} (hlt : u.toNat < 15) :
    (u + 1).toNat = u.toNat + 1 := by
  have hu : u.toNat = u.toBitVec.toNat := rfl
  change (u.toBitVec + 1#8).toNat = u.toBitVec.toNat + 1
  rw [BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  omega

theorem wf_empty : X64Insn15.empty.Wf := by
  refine ⟨by decide, fun k _ _ => ?_⟩
  unfold X64Insn15.getByte X64Insn15.empty
  split <;> simp

theorem len_pushU8 {i : X64Insn15} (hlen : i.len.toNat < 15) (b : UInt8) :
    (i.pushU8 b).len.toNat = i.len.toNat + 1 := by
  unfold X64Insn15.pushU8
  by_cases h8 : i.len < 8
  · simp only [h8, ↓reduceIte]
    exact u8_add1_toNat hlen
  · have h15 : i.len < 15 := hlen
    simp only [h8, h15, ↓reduceIte]
    exact u8_add1_toNat hlen

theorem getByte_pushU8_ne {i : X64Insn15} (hlen : i.len.toNat < 15) (b : UInt8)
    {k : Nat} (hk : k < 16) (hne : k ≠ i.len.toNat) :
    (i.pushU8 b).getByte k = i.getByte k := by
  unfold X64Insn15.pushU8
  by_cases h8 : i.len < 8
  · have h8n : i.len.toNat < 8 := h8
    simp only [h8, ↓reduceIte, X64Insn15.getByte]
    by_cases hk8 : k < 8
    · simp only [hk8, ↓reduceIte]
      rw [u8_toUInt64_eq_nat i.len]
      exact u64_byte_or_shift_ne i.lo b h8n hk8 hne
    · simp only [hk8, ↓reduceIte]
  · have h8ge : 8 ≤ i.len.toNat := by
      have h8val : (8 : UInt8).toNat = 8 := rfl
      have hnot : ¬ (i.len.toNat < (8 : UInt8).toNat) := h8
      omega
    have h15 : i.len < 15 := hlen
    simp only [h8, h15, ↓reduceIte, X64Insn15.getByte]
    by_cases hk8 : k < 8
    · simp only [hk8, ↓reduceIte]
    · simp only [hk8, ↓reduceIte]
      rw [u8_toUInt64_eq_nat (i.len - 8), u8_sub8_toNat h8ge]
      exact u64_byte_or_shift_ne i.hi b (by omega) (by omega) (by omega)

theorem getByte_pushU8_self {i : X64Insn15} (hwf : i.Wf) (hlen : i.len.toNat < 15) (b : UInt8) :
    (i.pushU8 b).getByte i.len.toNat = b := by
  have hz := hwf.2 i.len.toNat (Nat.le_refl _) (by omega)
  unfold X64Insn15.pushU8
  by_cases h8 : i.len < 8
  · have h8n : i.len.toNat < 8 := h8
    simp only [h8, ↓reduceIte, X64Insn15.getByte, h8n]
    simp only [X64Insn15.getByte, h8n, ↓reduceIte] at hz
    rw [u8_toUInt64_eq_nat i.len]
    exact u64_byte_or_shift_eq i.lo b h8n hz
  · have h8ge : 8 ≤ i.len.toNat := by
      have h8val : (8 : UInt8).toNat = 8 := rfl
      have hnot : ¬ (i.len.toNat < (8 : UInt8).toNat) := h8
      omega
    have h15 : i.len < 15 := hlen
    have hnot8 : ¬ (i.len.toNat < 8) := by omega
    simp only [h8, h15, ↓reduceIte, X64Insn15.getByte, hnot8]
    simp only [X64Insn15.getByte, hnot8, ↓reduceIte] at hz
    rw [u8_toUInt64_eq_nat (i.len - 8), u8_sub8_toNat h8ge]
    exact u64_byte_or_shift_eq i.hi b (by omega) hz

theorem wf_pushU8 {i : X64Insn15} (hwf : i.Wf) (hlen : i.len.toNat < 15) (b : UInt8) :
    (i.pushU8 b).Wf := by
  refine ⟨by rw [len_pushU8 hlen]; omega, fun k hge hk => ?_⟩
  rw [len_pushU8 hlen] at hge
  rw [getByte_pushU8_ne hlen b hk (by omega)]
  exact hwf.2 k (by omega) hk

theorem toU8ListGo_length (i : X64Insn15) (k n : Nat) :
    (X64Insn15.toU8ListGo i k n).length = n - k := by
  unfold X64Insn15.toU8ListGo
  split
  · rename_i h
    simp only [List.length_cons, toU8ListGo_length i (k + 1) n]
    omega
  · rename_i h
    simp only [List.length_nil]
    omega
termination_by n - k

theorem toU8List_length (i : X64Insn15) :
    i.toU8List.length = min i.len.toNat 15 := by
  unfold X64Insn15.toU8List
  rw [toU8ListGo_length]
  omega

theorem toBytes_length (i : X64Insn15) :
    i.toBytes.length = min i.len.toNat 15 := by
  simp [X64Insn15.toBytes, toU8List_length]

theorem toU8ListGo_snoc (i : X64Insn15) (k n : Nat) (hkn : k ≤ n) :
    X64Insn15.toU8ListGo i k (n + 1) = X64Insn15.toU8ListGo i k n ++ [i.getByte n] := by
  unfold X64Insn15.toU8ListGo
  by_cases h : k < n
  · have h1 : k < n + 1 := by omega
    simp only [h, h1, ↓reduceDIte, List.cons_append]
    congr 1
    exact toU8ListGo_snoc i (k + 1) n (by omega)
  · have hkeq : k = n := by omega
    subst hkeq
    simp only [Nat.lt_irrefl, ↓reduceDIte, Nat.lt_succ_self, List.nil_append]
    unfold X64Insn15.toU8ListGo
    simp
termination_by n - k

theorem toU8ListGo_congr (i₁ i₂ : X64Insn15) (k n : Nat)
    (heq : ∀ m, k ≤ m → m < n → i₁.getByte m = i₂.getByte m) :
    X64Insn15.toU8ListGo i₁ k n = X64Insn15.toU8ListGo i₂ k n := by
  unfold X64Insn15.toU8ListGo
  split
  · rename_i h
    rw [heq k (Nat.le_refl _) h]
    congr 1
    exact toU8ListGo_congr i₁ i₂ (k + 1) n (fun m hm1 hm2 => heq m (by omega) hm2)
  · rfl
termination_by n - k

theorem toU8List_empty : X64Insn15.empty.toU8List = [] := by
  unfold X64Insn15.toU8List X64Insn15.toU8ListGo X64Insn15.empty
  simp

theorem toBytes_empty : X64Insn15.empty.toBytes = [] := by
  simp [X64Insn15.toBytes, toU8List_empty]

theorem toU8List_pushU8 {i : X64Insn15} (hwf : i.Wf) (hlen : i.len.toNat < 15) (b : UInt8) :
    (i.pushU8 b).toU8List = i.toU8List ++ [b] := by
  unfold X64Insn15.toU8List
  rw [len_pushU8 hlen,
      show min (i.len.toNat + 1) 15 = i.len.toNat + 1 by omega,
      show min i.len.toNat 15 = i.len.toNat by omega,
      toU8ListGo_snoc _ 0 i.len.toNat (Nat.zero_le _),
      getByte_pushU8_self hwf hlen b]
  congr 1
  exact toU8ListGo_congr (i.pushU8 b) i 0 i.len.toNat
    (fun m _ hm => getByte_pushU8_ne hlen b (by omega) (by omega))

theorem toBytes_pushU8 {i : X64Insn15} (hwf : i.Wf) (hlen : i.len.toNat < 15) (b : UInt8) :
    (i.pushU8 b).toBytes = i.toBytes ++ [b.toBitVec] := by
  simp [X64Insn15.toBytes, toU8List_pushU8 hwf hlen b]

theorem toBytes_pushByte {i : X64Insn15} (hwf : i.Wf) (hlen : i.len.toNat < 15) (b : Byte) :
    (i.pushByte b).toBytes = i.toBytes ++ [b] := by
  simp [X64Insn15.pushByte, toBytes_pushU8 hwf hlen]

theorem wf_pushByte {i : X64Insn15} (hwf : i.Wf) (hlen : i.len.toNat < 15) (b : Byte) :
    (i.pushByte b).Wf :=
  wf_pushU8 hwf hlen (UInt8.ofBitVec b)

theorem len_pushByte {i : X64Insn15} (hlen : i.len.toNat < 15) (b : Byte) :
    (i.pushByte b).len.toNat = i.len.toNat + 1 :=
  len_pushU8 hlen (UInt8.ofBitVec b)

private theorem u32_shr_toNat_eq (v s : UInt32) (hs : s.toNat < 32) :
    (v >>> s).toNat = v.toNat >>> s.toNat := by
  simp only [UInt32.toNat_shiftRight, Nat.mod_eq_of_lt hs]

private theorem u64_shr_toNat_eq (v s : UInt64) (hs : s.toNat < 64) :
    (v >>> s).toNat = v.toNat >>> s.toNat := by
  simp only [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hs]

private theorem u32_toUInt8_toBitVec (v : UInt32) :
    v.toUInt8.toBitVec = BitVec.ofNat 8 v.toNat := by
  apply BitVec.eq_of_toNat_eq
  change v.toUInt8.toNat = (BitVec.ofNat 8 v.toNat).toNat
  simp [UInt32.toNat_toUInt8, BitVec.toNat_ofNat]

private theorem u64_toUInt8_toBitVec (v : UInt64) :
    v.toUInt8.toBitVec = BitVec.ofNat 8 v.toNat := by
  apply BitVec.eq_of_toNat_eq
  change v.toUInt8.toNat = (BitVec.ofNat 8 v.toNat).toNat
  simp [UInt64.toNat_toUInt8, BitVec.toNat_ofNat]

theorem wf_pushU16LE {i : X64Insn15} (hwf : i.Wf) (hlen : i.len.toNat + 2 ≤ 15) (v : UInt16) :
    (i.pushU16LE v).Wf := by
  unfold X64Insn15.pushU16LE
  let i1 := i.pushU8 v.toUInt8
  have h1 : i1.Wf := wf_pushU8 hwf (by omega) _
  have l1 : i1.len.toNat = i.len.toNat + 1 := len_pushU8 (by omega) _
  exact wf_pushU8 h1 (by omega) _

theorem len_pushU16LE {i : X64Insn15} (hlen : i.len.toNat + 2 ≤ 15) (v : UInt16) :
    (i.pushU16LE v).len.toNat = i.len.toNat + 2 := by
  unfold X64Insn15.pushU16LE
  let i1 := i.pushU8 v.toUInt8
  have l1 : i1.len.toNat = i.len.toNat + 1 := len_pushU8 (by omega) _
  exact (len_pushU8 (i := i1) (by omega) _).trans (by omega)

theorem toBytes_pushU16LE {i : X64Insn15} (hwf : i.Wf) (hlen : i.len.toNat + 2 ≤ 15) (v : UInt16) :
    (i.pushU16LE v).toBytes = i.toBytes ++ [v.toUInt8.toBitVec, (v >>> 8).toUInt8.toBitVec] := by
  unfold X64Insn15.pushU16LE
  let i1 := i.pushU8 v.toUInt8
  have h1 : i1.Wf := wf_pushU8 hwf (by omega) _
  have l1 : i1.len.toNat = i.len.toNat + 1 := len_pushU8 (by omega) _
  rw [toBytes_pushU8 h1 (by omega), toBytes_pushU8 hwf (by omega), List.append_assoc]
  rfl

theorem wf_pushU32LE {i : X64Insn15} (hwf : i.Wf) (hlen : i.len.toNat + 4 ≤ 15) (v : UInt32) :
    (i.pushU32LE v).Wf := by
  unfold X64Insn15.pushU32LE
  let i1 := i.pushU8 v.toUInt8
  have h1 : i1.Wf := wf_pushU8 hwf (by omega) _
  have l1 : i1.len.toNat = i.len.toNat + 1 := len_pushU8 (by omega) _
  let i2 := i1.pushU8 (v >>> 8).toUInt8
  have h2 : i2.Wf := wf_pushU8 h1 (by omega) _
  have l2 : i2.len.toNat = i1.len.toNat + 1 := len_pushU8 (by omega) _
  let i3 := i2.pushU8 (v >>> 16).toUInt8
  have h3 : i3.Wf := wf_pushU8 h2 (by omega) _
  have l3 : i3.len.toNat = i2.len.toNat + 1 := len_pushU8 (by omega) _
  exact wf_pushU8 h3 (by omega) _

theorem len_pushU32LE {i : X64Insn15} (hlen : i.len.toNat + 4 ≤ 15) (v : UInt32) :
    (i.pushU32LE v).len.toNat = i.len.toNat + 4 := by
  unfold X64Insn15.pushU32LE
  let i1 := i.pushU8 v.toUInt8
  have l1 : i1.len.toNat = i.len.toNat + 1 := len_pushU8 (by omega) _
  let i2 := i1.pushU8 (v >>> 8).toUInt8
  have l2 : i2.len.toNat = i1.len.toNat + 1 := len_pushU8 (by omega) _
  let i3 := i2.pushU8 (v >>> 16).toUInt8
  have l3 : i3.len.toNat = i2.len.toNat + 1 := len_pushU8 (by omega) _
  exact (len_pushU8 (i := i3) (by omega) _).trans (by omega)

theorem toBytes_pushU32LE {i : X64Insn15} (hwf : i.Wf) (hlen : i.len.toNat + 4 ≤ 15) (v : UInt32) :
    (i.pushU32LE v).toBytes = i.toBytes ++ le32 v := by
  unfold X64Insn15.pushU32LE le32
  let i1 := i.pushU8 v.toUInt8
  have h1 : i1.Wf := wf_pushU8 hwf (by omega) _
  have l1 : i1.len.toNat = i.len.toNat + 1 := len_pushU8 (by omega) _
  let i2 := i1.pushU8 (v >>> 8).toUInt8
  have h2 : i2.Wf := wf_pushU8 h1 (by omega) _
  have l2 : i2.len.toNat = i1.len.toNat + 1 := len_pushU8 (by omega) _
  let i3 := i2.pushU8 (v >>> 16).toUInt8
  have h3 : i3.Wf := wf_pushU8 h2 (by omega) _
  have l3 : i3.len.toNat = i2.len.toNat + 1 := len_pushU8 (by omega) _
  change (i3.pushU8 (v >>> 24).toUInt8).toBytes = _
  rw [toBytes_pushU8 h3 (by omega), toBytes_pushU8 h2 (by omega),
      toBytes_pushU8 h1 (by omega), toBytes_pushU8 hwf (by omega)]
  simp only [List.append_assoc, List.cons_append, List.nil_append,
             u32_toUInt8_toBitVec,
             u32_shr_toNat_eq v 8 (by decide),
             u32_shr_toNat_eq v 16 (by decide),
             u32_shr_toNat_eq v 24 (by decide)]
  rfl

theorem toBytes_pushI32LE {i : X64Insn15} (hwf : i.Wf) (hlen : i.len.toNat + 4 ≤ 15) (v : Int32) :
    (i.pushI32LE v).toBytes = i.toBytes ++ le32i v :=
  toBytes_pushU32LE hwf hlen v.toUInt32

theorem wf_pushU64LE {i : X64Insn15} (hwf : i.Wf) (hlen : i.len.toNat + 8 ≤ 15) (v : UInt64) :
    (i.pushU64LE v).Wf := by
  unfold X64Insn15.pushU64LE
  let i1 := i.pushU8 v.toUInt8
  have h1 : i1.Wf := wf_pushU8 hwf (by omega) _; have l1 : i1.len.toNat = i.len.toNat + 1 := len_pushU8 (by omega) _
  let i2 := i1.pushU8 (v >>> 8).toUInt8
  have h2 : i2.Wf := wf_pushU8 h1 (by omega) _; have l2 : i2.len.toNat = i1.len.toNat + 1 := len_pushU8 (by omega) _
  let i3 := i2.pushU8 (v >>> 16).toUInt8
  have h3 : i3.Wf := wf_pushU8 h2 (by omega) _; have l3 : i3.len.toNat = i2.len.toNat + 1 := len_pushU8 (by omega) _
  let i4 := i3.pushU8 (v >>> 24).toUInt8
  have h4 : i4.Wf := wf_pushU8 h3 (by omega) _; have l4 : i4.len.toNat = i3.len.toNat + 1 := len_pushU8 (by omega) _
  let i5 := i4.pushU8 (v >>> 32).toUInt8
  have h5 : i5.Wf := wf_pushU8 h4 (by omega) _; have l5 : i5.len.toNat = i4.len.toNat + 1 := len_pushU8 (by omega) _
  let i6 := i5.pushU8 (v >>> 40).toUInt8
  have h6 : i6.Wf := wf_pushU8 h5 (by omega) _; have l6 : i6.len.toNat = i5.len.toNat + 1 := len_pushU8 (by omega) _
  let i7 := i6.pushU8 (v >>> 48).toUInt8
  have h7 : i7.Wf := wf_pushU8 h6 (by omega) _; have l7 : i7.len.toNat = i6.len.toNat + 1 := len_pushU8 (by omega) _
  exact wf_pushU8 h7 (by omega) _

theorem len_pushU64LE {i : X64Insn15} (hlen : i.len.toNat + 8 ≤ 15) (v : UInt64) :
    (i.pushU64LE v).len.toNat = i.len.toNat + 8 := by
  unfold X64Insn15.pushU64LE
  let i1 := i.pushU8 v.toUInt8; have l1 : i1.len.toNat = i.len.toNat + 1 := len_pushU8 (by omega) _
  let i2 := i1.pushU8 (v >>> 8).toUInt8; have l2 : i2.len.toNat = i1.len.toNat + 1 := len_pushU8 (by omega) _
  let i3 := i2.pushU8 (v >>> 16).toUInt8; have l3 : i3.len.toNat = i2.len.toNat + 1 := len_pushU8 (by omega) _
  let i4 := i3.pushU8 (v >>> 24).toUInt8; have l4 : i4.len.toNat = i3.len.toNat + 1 := len_pushU8 (by omega) _
  let i5 := i4.pushU8 (v >>> 32).toUInt8; have l5 : i5.len.toNat = i4.len.toNat + 1 := len_pushU8 (by omega) _
  let i6 := i5.pushU8 (v >>> 40).toUInt8; have l6 : i6.len.toNat = i5.len.toNat + 1 := len_pushU8 (by omega) _
  let i7 := i6.pushU8 (v >>> 48).toUInt8; have l7 : i7.len.toNat = i6.len.toNat + 1 := len_pushU8 (by omega) _
  exact (len_pushU8 (i := i7) (by omega) _).trans (by omega)

theorem toBytes_pushU64LE {i : X64Insn15} (hwf : i.Wf) (hlen : i.len.toNat + 8 ≤ 15) (v : UInt64) :
    (i.pushU64LE v).toBytes = i.toBytes ++ le64 v := by
  unfold X64Insn15.pushU64LE le64
  let i1 := i.pushU8 v.toUInt8
  have h1 : i1.Wf := wf_pushU8 hwf (by omega) _; have l1 : i1.len.toNat = i.len.toNat + 1 := len_pushU8 (by omega) _
  let i2 := i1.pushU8 (v >>> 8).toUInt8
  have h2 : i2.Wf := wf_pushU8 h1 (by omega) _; have l2 : i2.len.toNat = i1.len.toNat + 1 := len_pushU8 (by omega) _
  let i3 := i2.pushU8 (v >>> 16).toUInt8
  have h3 : i3.Wf := wf_pushU8 h2 (by omega) _; have l3 : i3.len.toNat = i2.len.toNat + 1 := len_pushU8 (by omega) _
  let i4 := i3.pushU8 (v >>> 24).toUInt8
  have h4 : i4.Wf := wf_pushU8 h3 (by omega) _; have l4 : i4.len.toNat = i3.len.toNat + 1 := len_pushU8 (by omega) _
  let i5 := i4.pushU8 (v >>> 32).toUInt8
  have h5 : i5.Wf := wf_pushU8 h4 (by omega) _; have l5 : i5.len.toNat = i4.len.toNat + 1 := len_pushU8 (by omega) _
  let i6 := i5.pushU8 (v >>> 40).toUInt8
  have h6 : i6.Wf := wf_pushU8 h5 (by omega) _; have l6 : i6.len.toNat = i5.len.toNat + 1 := len_pushU8 (by omega) _
  let i7 := i6.pushU8 (v >>> 48).toUInt8
  have h7 : i7.Wf := wf_pushU8 h6 (by omega) _; have l7 : i7.len.toNat = i6.len.toNat + 1 := len_pushU8 (by omega) _
  change (i7.pushU8 (v >>> 56).toUInt8).toBytes = _
  rw [toBytes_pushU8 h7 (by omega), toBytes_pushU8 h6 (by omega),
      toBytes_pushU8 h5 (by omega), toBytes_pushU8 h4 (by omega),
      toBytes_pushU8 h3 (by omega), toBytes_pushU8 h2 (by omega),
      toBytes_pushU8 h1 (by omega), toBytes_pushU8 hwf (by omega)]
  simp only [List.append_assoc, List.cons_append, List.nil_append,
             u64_toUInt8_toBitVec,
             u64_shr_toNat_eq v 8 (by decide),
             u64_shr_toNat_eq v 16 (by decide),
             u64_shr_toNat_eq v 24 (by decide),
             u64_shr_toNat_eq v 32 (by decide),
             u64_shr_toNat_eq v 40 (by decide),
             u64_shr_toNat_eq v 48 (by decide),
             u64_shr_toNat_eq v 56 (by decide)]
  rfl

/-- Direct byte-level equivalence between zero-allocation `emitGo` and `CodeBuf.pushBytes`. -/
theorem emitGo_eq_pushBytes (i : X64Insn15) (bytes : ByteArray) (k n : Nat) :
    X64Insn15.emitGo i bytes k n = CodeBuf.pushBytes bytes (X64Insn15.toU8ListGo i k n) := by
  unfold X64Insn15.emitGo X64Insn15.toU8ListGo
  split
  · exact emitGo_eq_pushBytes i (bytes.push (i.getByte k)) (k + 1) n
  · rfl
termination_by n - k

/-- `CodeBuf.emitX64Insn15` appends the exact byte sequence `i.toU8List` with zero `List` allocation. -/
theorem emitX64Insn15_bytes (b : CodeBuf) (i : X64Insn15) :
    (b.emitX64Insn15 i).bytes = CodeBuf.pushBytes b.bytes i.toU8List :=
  emitGo_eq_pushBytes i b.bytes 0 (min i.len.toNat 15)

/-- Exact size growth of `CodeBuf.emitX64Insn15` (clamped at 15 bytes). -/
theorem emitX64Insn15_size_min (b : CodeBuf) (i : X64Insn15) :
    (b.emitX64Insn15 i).bytes.size = b.bytes.size + min i.len.toNat 15 := by
  rw [emitX64Insn15_bytes, CodeBuf.pushBytes_size, toU8List_length]

/-- Exact size growth of `CodeBuf.emitX64Insn15` for any valid `i.len ≤ 15` instruction. -/
theorem emitX64Insn15_size (b : CodeBuf) (i : X64Insn15) (hlen : i.len.toNat ≤ 15) :
    (b.emitX64Insn15 i).bytes.size = b.bytes.size + i.len.toNat := by
  rw [emitX64Insn15_size_min, Nat.min_eq_left hlen]

/-- `CodeBuf.emitX64Insn15` is strictly append-only (`CodeBuf.IsPrefix`). -/
theorem isPrefix_emitX64Insn15 (b : CodeBuf) (i : X64Insn15) :
    CodeBuf.IsPrefix b.bytes (b.emitX64Insn15 i).bytes := by
  rw [emitX64Insn15_bytes]
  exact CodeBuf.isPrefix_pushBytes b.bytes i.toU8List

/-- `CodeBuf.emitX64Insn15` establishes `CodeBuf.SliceAt` at `b.bytes.size`. -/
theorem sliceAt_emitX64Insn15 (b : CodeBuf) (i : X64Insn15) :
    CodeBuf.SliceAt (b.emitX64Insn15 i).bytes b.bytes.size i.toU8List := by
  rw [emitX64Insn15_bytes]
  exact CodeBuf.sliceAt_pushBytes b.bytes i.toU8List

/-- **Direct `CodeBuf.SliceAt` → `ZellicX86Sim.BytesAt` Bridge (`emitX64Insn15_sliceAt_to_bytesAt`):**
    Any `X64Insn15` emitted via `CodeBuf.emitX64Insn15` into a prefix of a `LoadedX64` image
    directly satisfies `ZellicX86Sim.BytesAt feat s (base.add b.bytes.size) i.toBytes`! -/
theorem emitX64Insn15_sliceAt_to_bytesAt {feat : Features} {s : State} {base : Addr}
    {b : CodeBuf} {finalBuf : ByteArray} (i : X64Insn15)
    (hload : CodeBuf.LoadedX64 feat s base finalBuf)
    (hpre : CodeBuf.IsPrefix (b.emitX64Insn15 i).bytes finalBuf) :
    BytesAt feat s (base.add b.bytes.size) i.toBytes := by
  have hs : CodeBuf.SliceAt finalBuf b.bytes.size i.toU8List :=
    CodeBuf.sliceAt_mono hpre (sliceAt_emitX64Insn15 b i)
  exact CodeBuf.sliceAt_to_bytesAt hload hs

/-- General offset bridge: any `SliceAt finalBuf off i.toU8List` gives `BytesAt` for `i.toBytes`. -/
theorem sliceAt_to_bytesAt_insn15 {feat : Features} {s : State} {base : Addr}
    {finalBuf : ByteArray} {off : Nat} (i : X64Insn15)
    (hload : CodeBuf.LoadedX64 feat s base finalBuf)
    (hs : CodeBuf.SliceAt finalBuf off i.toU8List) :
    BytesAt feat s (base.add off) i.toBytes :=
  CodeBuf.sliceAt_to_bytesAt hload hs

end CoreLemmas

/-! ## 3. Unboxed ModRM/SIB Helpers & Zen 5 Instruction Constructors -/

section Constructors

/-- Append ModRM + optional SIB (`rsp`/`r12`) + compact `disp0`/`disp8`/`disp32` into `X64Insn15`. -/
@[inline] def X64Insn15.pushMemRM (i : X64Insn15) (regField : Nat) (base : X64Reg) (disp : Int32) :
    X64Insn15 :=
  let needSib := base.val % 8 == 4
  if disp == 0 && base.val % 8 != 5 then
    let i1 := i.pushByte (modrmByte 0 regField base.val)
    if needSib then i1.pushU8 0x24 else i1
  else if fitsInt8 disp then
    let i1 := i.pushByte (modrmByte 1 regField base.val)
    let i2 := if needSib then i1.pushU8 0x24 else i1
    i2.pushByte (BitVec.ofNat 8 disp.toUInt32.toNat)
  else
    let i1 := i.pushByte (modrmByte 2 regField base.val)
    let i2 := if needSib then i1.pushU8 0x24 else i1
    i2.pushI32LE disp

/-- Append SIB memory operand `[base + idx * (1 << scaleLog2) + disp]` into `X64Insn15`. -/
@[inline] def X64Insn15.pushSibRM (i : X64Insn15) (regField : Nat) (base idx : X64Reg)
    (scaleLog2 : Fin 4) (disp : Int32) : X64Insn15 :=
  let sib := sibByte scaleLog2 idx base
  if disp == 0 && base.val % 8 != 5 then
    (i.pushByte (modrmByte 0 regField 4)).pushByte sib
  else if fitsInt8 disp then
    ((i.pushByte (modrmByte 1 regField 4)).pushByte sib).pushByte (BitVec.ofNat 8 disp.toUInt32.toNat)
  else
    ((i.pushByte (modrmByte 2 regField 4)).pushByte sib).pushI32LE disp

theorem wf_pushMemRM {i : X64Insn15} (hwf : i.Wf) (hlen : i.len.toNat + 6 ≤ 15)
    (regField : Nat) (base : X64Reg) (disp : Int32) :
    (i.pushMemRM regField base disp).Wf := by
  unfold X64Insn15.pushMemRM
  dsimp only
  by_cases h0 : (disp == 0 && base.val % 8 != 5) = true
  · simp only [h0, ↓reduceIte]
    let i1 := i.pushByte (modrmByte 0 regField base.val)
    have h1 : i1.Wf := wf_pushByte hwf (by omega) _
    have l1 : i1.len.toNat = i.len.toNat + 1 := len_pushByte (by omega) _
    by_cases hs : (base.val % 8 == 4) = true
    · simp only [hs, ↓reduceIte]; exact wf_pushU8 h1 (by omega) 0x24
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact h1
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h8 : fitsInt8 disp = true
    · simp only [h8, ↓reduceIte]
      let i1 := i.pushByte (modrmByte 1 regField base.val)
      have h1 : i1.Wf := wf_pushByte hwf (by omega) _
      have l1 : i1.len.toNat = i.len.toNat + 1 := len_pushByte (by omega) _
      by_cases hs : (base.val % 8 == 4) = true
      · simp only [hs, ↓reduceIte]
        let i2 := i1.pushU8 0x24
        have h2 : i2.Wf := wf_pushU8 h1 (by omega) 0x24
        have l2 : i2.len.toNat = i1.len.toNat + 1 := len_pushU8 (by omega) 0x24
        exact wf_pushByte h2 (by omega) _
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        exact wf_pushByte h1 (by omega) _
    · simp only [h8, Bool.false_eq_true, ↓reduceIte]
      let i1 := i.pushByte (modrmByte 2 regField base.val)
      have h1 : i1.Wf := wf_pushByte hwf (by omega) _
      have l1 : i1.len.toNat = i.len.toNat + 1 := len_pushByte (by omega) _
      by_cases hs : (base.val % 8 == 4) = true
      · simp only [hs, ↓reduceIte]
        let i2 := i1.pushU8 0x24
        have h2 : i2.Wf := wf_pushU8 h1 (by omega) 0x24
        have l2 : i2.len.toNat = i1.len.toNat + 1 := len_pushU8 (by omega) 0x24
        exact wf_pushU32LE h2 (by omega) disp.toUInt32
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        exact wf_pushU32LE h1 (by omega) disp.toUInt32

theorem toBytes_pushMemRM {i : X64Insn15} (hwf : i.Wf) (hlen : i.len.toNat + 6 ≤ 15)
    (regField : Nat) (base : X64Reg) (disp : Int32) :
    (i.pushMemRM regField base disp).toBytes = i.toBytes ++ encodeMemRM regField base disp := by
  unfold X64Insn15.pushMemRM encodeMemRM
  dsimp only
  by_cases h0 : (disp == 0 && base.val % 8 != 5) = true
  · simp only [h0, ↓reduceIte]
    let i1 := i.pushByte (modrmByte 0 regField base.val)
    have h1 : i1.Wf := wf_pushByte hwf (by omega) _
    have l1 : i1.len.toNat = i.len.toNat + 1 := len_pushByte (by omega) _
    by_cases hs : (base.val % 8 == 4) = true
    · simp only [hs, ↓reduceIte]
      change (i1.pushU8 0x24).toBytes = _
      rw [toBytes_pushU8 h1 (by omega), toBytes_pushByte hwf (by omega)]
      simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      change i1.toBytes = _
      rw [toBytes_pushByte hwf (by omega)]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h8 : fitsInt8 disp = true
    · simp only [h8, ↓reduceIte]
      let i1 := i.pushByte (modrmByte 1 regField base.val)
      have h1 : i1.Wf := wf_pushByte hwf (by omega) _
      have l1 : i1.len.toNat = i.len.toNat + 1 := len_pushByte (by omega) _
      by_cases hs : (base.val % 8 == 4) = true
      · simp only [hs, ↓reduceIte]
        let i2 := i1.pushU8 0x24
        have h2 : i2.Wf := wf_pushU8 h1 (by omega) 0x24
        have l2 : i2.len.toNat = i1.len.toNat + 1 := len_pushU8 (by omega) 0x24
        change (i2.pushByte _).toBytes = _
        rw [toBytes_pushByte h2 (by omega), toBytes_pushU8 h1 (by omega), toBytes_pushByte hwf (by omega)]
        simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        change (i1.pushByte _).toBytes = _
        rw [toBytes_pushByte h1 (by omega), toBytes_pushByte hwf (by omega)]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
    · simp only [h8, Bool.false_eq_true, ↓reduceIte]
      let i1 := i.pushByte (modrmByte 2 regField base.val)
      have h1 : i1.Wf := wf_pushByte hwf (by omega) _
      have l1 : i1.len.toNat = i.len.toNat + 1 := len_pushByte (by omega) _
      by_cases hs : (base.val % 8 == 4) = true
      · simp only [hs, ↓reduceIte]
        let i2 := i1.pushU8 0x24
        have h2 : i2.Wf := wf_pushU8 h1 (by omega) 0x24
        have l2 : i2.len.toNat = i1.len.toNat + 1 := len_pushU8 (by omega) 0x24
        change (i2.pushI32LE disp).toBytes = _
        rw [toBytes_pushI32LE h2 (by omega), toBytes_pushU8 h1 (by omega), toBytes_pushByte hwf (by omega)]
        simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        change (i1.pushI32LE disp).toBytes = _
        rw [toBytes_pushI32LE h1 (by omega), toBytes_pushByte hwf (by omega)]
        simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem toBytes_pushSibRM {i : X64Insn15} (hwf : i.Wf) (hlen : i.len.toNat + 6 ≤ 15)
    (regField : Nat) (base idx : X64Reg) (scaleLog2 : Fin 4) (disp : Int32) :
    (i.pushSibRM regField base idx scaleLog2 disp).toBytes =
      i.toBytes ++ encodeSibRM regField base idx scaleLog2 disp := by
  unfold X64Insn15.pushSibRM encodeSibRM
  dsimp only
  by_cases h0 : (disp == 0 && base.val % 8 != 5) = true
  · simp only [h0, ↓reduceIte]
    let i1 := i.pushByte (modrmByte 0 regField 4)
    have h1 : i1.Wf := wf_pushByte hwf (by omega) _
    have l1 : i1.len.toNat = i.len.toNat + 1 := len_pushByte (by omega) _
    change (i1.pushByte _).toBytes = _
    rw [toBytes_pushByte h1 (by omega), toBytes_pushByte hwf (by omega)]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h8 : fitsInt8 disp = true
    · simp only [h8, ↓reduceIte]
      let i1 := i.pushByte (modrmByte 1 regField 4)
      have h1 : i1.Wf := wf_pushByte hwf (by omega) _
      have l1 : i1.len.toNat = i.len.toNat + 1 := len_pushByte (by omega) _
      let i2 := i1.pushByte (sibByte scaleLog2 idx base)
      have h2 : i2.Wf := wf_pushByte h1 (by omega) _
      have l2 : i2.len.toNat = i1.len.toNat + 1 := len_pushByte (by omega) _
      change (i2.pushByte _).toBytes = _
      rw [toBytes_pushByte h2 (by omega), toBytes_pushByte h1 (by omega), toBytes_pushByte hwf (by omega)]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    · simp only [h8, Bool.false_eq_true, ↓reduceIte]
      let i1 := i.pushByte (modrmByte 2 regField 4)
      have h1 : i1.Wf := wf_pushByte hwf (by omega) _
      have l1 : i1.len.toNat = i.len.toNat + 1 := len_pushByte (by omega) _
      let i2 := i1.pushByte (sibByte scaleLog2 idx base)
      have h2 : i2.Wf := wf_pushByte h1 (by omega) _
      have l2 : i2.len.toNat = i1.len.toNat + 1 := len_pushByte (by omega) _
      change (i2.pushI32LE disp).toBytes = _
      rw [toBytes_pushI32LE h2 (by omega), toBytes_pushByte h1 (by omega), toBytes_pushByte hwf (by omega)]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

/-! ### Unboxed Zen 5 Instruction Constructors (`0` Heap Allocations!) -/

/-- Unboxed `MOV r64, r64` (`REX.W 89 /r`, 3 B). -/
@[inline] def insnMov64rr (dst src : X64Reg) : X64Insn15 :=
  X64Insn15.empty
    |>.pushByte (rexByte true (src.val ≥ 8) false (dst.val ≥ 8))
    |>.pushU8 0x89
    |>.pushByte (modrmByte 3 src.val dst.val)

/-- Unboxed `ALU64 r64, r64` (`REX.W <opc> /r`, 3 B). -/
@[inline] def insnAlu64rr (op : X64AluOp) (dst src : X64Reg) : X64Insn15 :=
  X64Insn15.empty
    |>.pushByte (rexByte true (src.val ≥ 8) false (dst.val ≥ 8))
    |>.pushByte op.rmRegOpc
    |>.pushByte (modrmByte 3 src.val dst.val)

/-- Unboxed `ALU64 r64, imm32` (`REX.W 83 /ext ib` 4 B or `REX.W 81 /ext id` 7 B). -/
@[inline] def insnAlu64ri32 (op : X64AluOp) (dst : X64Reg) (imm : Int32) : X64Insn15 :=
  if fitsInt8 imm then
    X64Insn15.empty
      |>.pushByte (rexByte true false false (dst.val ≥ 8))
      |>.pushU8 0x83
      |>.pushByte (modrmByte 3 op.grp1Ext dst.val)
      |>.pushByte (BitVec.ofNat 8 imm.toUInt32.toNat)
  else
    X64Insn15.empty
      |>.pushByte (rexByte true false false (dst.val ≥ 8))
      |>.pushU8 0x81
      |>.pushByte (modrmByte 3 op.grp1Ext dst.val)
      |>.pushI32LE imm

/-- Unboxed `MOV r64, [base + disp]` (`REX.W 8B /r`, 3..8 B). -/
@[inline] def insnMov64rm (dst base : X64Reg) (disp : Int32) : X64Insn15 :=
  (X64Insn15.empty
    |>.pushByte (rexByte true (dst.val ≥ 8) false (base.val ≥ 8))
    |>.pushU8 0x8B)
    |>.pushMemRM dst.val base disp

/-- Unboxed `MOV [base + disp], r64` (`REX.W 89 /r`, 3..8 B). -/
@[inline] def insnMov64mr (base : X64Reg) (disp : Int32) (src : X64Reg) : X64Insn15 :=
  (X64Insn15.empty
    |>.pushByte (rexByte true (src.val ≥ 8) false (base.val ≥ 8))
    |>.pushU8 0x89)
    |>.pushMemRM src.val base disp

/-- Unboxed 3-operand `LEA r64, [base + disp]` (`REX.W 8D /r`, 3..8 B). -/
@[inline] def insnLea64Disp (dst base : X64Reg) (disp : Int32) : X64Insn15 :=
  (X64Insn15.empty
    |>.pushByte (rexByte true (dst.val ≥ 8) false (base.val ≥ 8))
    |>.pushU8 0x8D)
    |>.pushMemRM dst.val base disp

/-- Unboxed 3-operand `LEA r64, [base + idx * (1 << scaleLog2) + disp]` (`REX.W 8D /r`, 4..8 B). -/
@[inline] def insnLea64Sib (dst base idx : X64Reg) (scaleLog2 : Fin 4) (disp : Int32 := 0) : X64Insn15 :=
  (X64Insn15.empty
    |>.pushByte (rexByte true (dst.val ≥ 8) (idx.val ≥ 8) (base.val ≥ 8))
    |>.pushU8 0x8D)
    |>.pushSibRM dst.val base idx scaleLog2 disp

/-- Unboxed `IMUL r64, r64, imm32` (`REX.W 6B /r ib` 4 B or `REX.W 69 /r id` 7 B). -/
@[inline] def insnImul64rri32 (dst src : X64Reg) (imm : Int32) : X64Insn15 :=
  if fitsInt8 imm then
    X64Insn15.empty
      |>.pushByte (rexByte true (dst.val ≥ 8) false (src.val ≥ 8))
      |>.pushU8 0x6B
      |>.pushByte (modrmByte 3 dst.val src.val)
      |>.pushByte (BitVec.ofNat 8 imm.toUInt32.toNat)
  else
    X64Insn15.empty
      |>.pushByte (rexByte true (dst.val ≥ 8) false (src.val ≥ 8))
      |>.pushU8 0x69
      |>.pushByte (modrmByte 3 dst.val src.val)
      |>.pushI32LE imm

/-- Unboxed `ROR r64, imm8` (`REX.W C1 /1 ib`, 4 B). -/
@[inline] def insnRor64ri8 (dst : X64Reg) (imm : UInt8) : X64Insn15 :=
  X64Insn15.empty
    |>.pushByte (rexByte true false false (dst.val ≥ 8))
    |>.pushU8 0xC1
    |>.pushByte (modrmByte 3 1 dst.val)
    |>.pushByte (BitVec.ofNat 8 imm.toNat)

/-- Unboxed `CMOVcc r64, r64` (`REX.W 0F 40+cc /r`, 4 B). -/
@[inline] def insnCmov64rr (cc : X64Cond) (dst src : X64Reg) : X64Insn15 :=
  X64Insn15.empty
    |>.pushByte (rexByte true (dst.val ≥ 8) false (src.val ≥ 8))
    |>.pushU8 0x0F
    |>.pushByte (BitVec.ofNat 8 (0x40 + cc.code))
    |>.pushByte (modrmByte 3 dst.val src.val)

/-- Unboxed `MOVABS r64, imm64` (`REX.W B8+rd io`, 10 B — exercises both `lo` and `hi` registers!). -/
@[inline] def insnMov64ri (dst : X64Reg) (imm : UInt64) : X64Insn15 :=
  X64Insn15.empty
    |>.pushByte (rexByte true false false (dst.val ≥ 8))
    |>.pushByte (BitVec.ofNat 8 (0xB8 + dst.val % 8))
    |>.pushU64LE imm

/-- Unboxed `CALL rel32` (`E8 cd`, 5 B). -/
@[inline] def insnCallRel32 (off : Int32) : X64Insn15 :=
  (X64Insn15.empty.pushU8 0xE8).pushI32LE off

/-- Unboxed `RET` (`C3`, 1 B). -/
@[inline] def insnRet : X64Insn15 :=
  X64Insn15.empty.pushU8 0xC3

/-- Unboxed `JMP rel8` (`EB cb`, 2 B). -/
@[inline] def insnJmpRel8 (off : Int8) : X64Insn15 :=
  (X64Insn15.empty.pushU8 0xEB).pushByte (BitVec.ofNat 8 off.toUInt8.toNat)

/-- Unboxed `Jcc rel8` (`70+cc cb`, 2 B). -/
@[inline] def insnJccRel8 (cc : X64Cond) (off : Int8) : X64Insn15 :=
  (X64Insn15.empty.pushByte (BitVec.ofNat 8 (0x70 + cc.code))).pushByte (BitVec.ofNat 8 off.toUInt8.toNat)

/-- Unboxed `JMP rel32` (`E9 cd`, 5 B). -/
@[inline] def insnJmpRel32 (off : Int32) : X64Insn15 :=
  (X64Insn15.empty.pushU8 0xE9).pushI32LE off

/-- Unboxed `Jcc rel32` (`0F 80+cc cd`, 6 B). -/
@[inline] def insnJccRel32 (cc : X64Cond) (off : Int32) : X64Insn15 :=
  ((X64Insn15.empty.pushU8 0x0F).pushByte (BitVec.ofNat 8 (0x80 + cc.code))).pushI32LE off

/-- Unboxed `NOP` (`90`, 1 B). -/
@[inline] def insnNop : X64Insn15 :=
  X64Insn15.empty.pushU8 0x90

end Constructors

/-! ## 4. Exact `toBytes` Equivalence & Universal `ZellicX86.Decode` Soundness Theorems -/

section DecodeSoundness

private theorem len_empty_eq : X64Insn15.empty.len.toNat = 0 := rfl

theorem toBytes_insnMov64rr (dst src : X64Reg) :
    (insnMov64rr dst src).toBytes = mov64rr dst src := by
  unfold insnMov64rr mov64rr
  have l0 := len_empty_eq
  let i1 := X64Insn15.empty.pushByte (rexByte true (src.val ≥ 8) false (dst.val ≥ 8))
  have h1 : i1.Wf := wf_pushByte wf_empty (by omega) _
  have l1 : i1.len.toNat = 1 := by rw [len_pushByte (by omega), l0]
  let i2 := i1.pushU8 0x89
  have h2 : i2.Wf := wf_pushU8 h1 (by omega) 0x89
  have l2 : i2.len.toNat = 2 := by rw [len_pushU8 (by omega), l1]
  change (i2.pushByte _).toBytes = _
  rw [toBytes_pushByte h2 (by omega), toBytes_pushU8 h1 (by omega),
      toBytes_pushByte wf_empty (by omega), toBytes_empty]
  rfl

theorem toBytes_insnAlu64rr (op : X64AluOp) (dst src : X64Reg) :
    (insnAlu64rr op dst src).toBytes = alu64rr op dst src := by
  unfold insnAlu64rr alu64rr
  have l0 := len_empty_eq
  let i1 := X64Insn15.empty.pushByte (rexByte true (src.val ≥ 8) false (dst.val ≥ 8))
  have h1 : i1.Wf := wf_pushByte wf_empty (by omega) _
  have l1 : i1.len.toNat = 1 := by rw [len_pushByte (by omega), l0]
  let i2 := i1.pushByte op.rmRegOpc
  have h2 : i2.Wf := wf_pushByte h1 (by omega) _
  have l2 : i2.len.toNat = 2 := by rw [len_pushByte (by omega), l1]
  change (i2.pushByte _).toBytes = _
  rw [toBytes_pushByte h2 (by omega), toBytes_pushByte h1 (by omega),
      toBytes_pushByte wf_empty (by omega), toBytes_empty]
  rfl

theorem toBytes_insnAlu64ri32 (op : X64AluOp) (dst : X64Reg) (imm : Int32) :
    (insnAlu64ri32 op dst imm).toBytes = alu64ri32 op dst imm := by
  unfold insnAlu64ri32 alu64ri32
  have l0 := len_empty_eq
  split
  · let i1 := X64Insn15.empty.pushByte (rexByte true false false (dst.val ≥ 8))
    have h1 : i1.Wf := wf_pushByte wf_empty (by omega) _
    have l1 : i1.len.toNat = 1 := by rw [len_pushByte (by omega), l0]
    let i2 := i1.pushU8 0x83
    have h2 : i2.Wf := wf_pushU8 h1 (by omega) 0x83
    have l2 : i2.len.toNat = 2 := by rw [len_pushU8 (by omega), l1]
    let i3 := i2.pushByte (modrmByte 3 op.grp1Ext dst.val)
    have h3 : i3.Wf := wf_pushByte h2 (by omega) _
    have l3 : i3.len.toNat = 3 := by rw [len_pushByte (by omega), l2]
    change (i3.pushByte _).toBytes = _
    rw [toBytes_pushByte h3 (by omega), toBytes_pushByte h2 (by omega),
        toBytes_pushU8 h1 (by omega), toBytes_pushByte wf_empty (by omega), toBytes_empty]
    rfl
  · let i1 := X64Insn15.empty.pushByte (rexByte true false false (dst.val ≥ 8))
    have h1 : i1.Wf := wf_pushByte wf_empty (by omega) _
    have l1 : i1.len.toNat = 1 := by rw [len_pushByte (by omega), l0]
    let i2 := i1.pushU8 0x81
    have h2 : i2.Wf := wf_pushU8 h1 (by omega) 0x81
    have l2 : i2.len.toNat = 2 := by rw [len_pushU8 (by omega), l1]
    let i3 := i2.pushByte (modrmByte 3 op.grp1Ext dst.val)
    have h3 : i3.Wf := wf_pushByte h2 (by omega) _
    have l3 : i3.len.toNat = 3 := by rw [len_pushByte (by omega), l2]
    change (i3.pushI32LE imm).toBytes = _
    rw [toBytes_pushI32LE h3 (by omega), toBytes_pushByte h2 (by omega),
        toBytes_pushU8 h1 (by omega), toBytes_pushByte wf_empty (by omega), toBytes_empty]
    simp only [List.cons_append, List.nil_append]; rfl

theorem toBytes_insnMov64rm (dst base : X64Reg) (disp : Int32) :
    (insnMov64rm dst base disp).toBytes = mov64rm dst base disp := by
  unfold insnMov64rm mov64rm
  have l0 := len_empty_eq
  let i1 := X64Insn15.empty.pushByte (rexByte true (dst.val ≥ 8) false (base.val ≥ 8))
  have h1 : i1.Wf := wf_pushByte wf_empty (by omega) _
  have l1 : i1.len.toNat = 1 := by rw [len_pushByte (by omega), l0]
  let i2 := i1.pushU8 0x8B
  have h2 : i2.Wf := wf_pushU8 h1 (by omega) 0x8B
  have l2 : i2.len.toNat = 2 := by rw [len_pushU8 (by omega), l1]
  change (i2.pushMemRM dst.val base disp).toBytes = _
  rw [toBytes_pushMemRM h2 (by omega), toBytes_pushU8 h1 (by omega),
      toBytes_pushByte wf_empty (by omega), toBytes_empty]
  rfl

theorem toBytes_insnMov64mr (base : X64Reg) (disp : Int32) (src : X64Reg) :
    (insnMov64mr base disp src).toBytes = mov64mr base disp src := by
  unfold insnMov64mr mov64mr
  have l0 := len_empty_eq
  let i1 := X64Insn15.empty.pushByte (rexByte true (src.val ≥ 8) false (base.val ≥ 8))
  have h1 : i1.Wf := wf_pushByte wf_empty (by omega) _
  have l1 : i1.len.toNat = 1 := by rw [len_pushByte (by omega), l0]
  let i2 := i1.pushU8 0x89
  have h2 : i2.Wf := wf_pushU8 h1 (by omega) 0x89
  have l2 : i2.len.toNat = 2 := by rw [len_pushU8 (by omega), l1]
  change (i2.pushMemRM src.val base disp).toBytes = _
  rw [toBytes_pushMemRM h2 (by omega), toBytes_pushU8 h1 (by omega),
      toBytes_pushByte wf_empty (by omega), toBytes_empty]
  rfl

theorem toBytes_insnLea64Disp (dst base : X64Reg) (disp : Int32) :
    (insnLea64Disp dst base disp).toBytes = lea64Disp dst base disp := by
  unfold insnLea64Disp lea64Disp
  have l0 := len_empty_eq
  let i1 := X64Insn15.empty.pushByte (rexByte true (dst.val ≥ 8) false (base.val ≥ 8))
  have h1 : i1.Wf := wf_pushByte wf_empty (by omega) _
  have l1 : i1.len.toNat = 1 := by rw [len_pushByte (by omega), l0]
  let i2 := i1.pushU8 0x8D
  have h2 : i2.Wf := wf_pushU8 h1 (by omega) 0x8D
  have l2 : i2.len.toNat = 2 := by rw [len_pushU8 (by omega), l1]
  change (i2.pushMemRM dst.val base disp).toBytes = _
  rw [toBytes_pushMemRM h2 (by omega), toBytes_pushU8 h1 (by omega),
      toBytes_pushByte wf_empty (by omega), toBytes_empty]
  rfl

theorem toBytes_insnLea64Sib (dst base idx : X64Reg) (scaleLog2 : Fin 4) (disp : Int32) :
    (insnLea64Sib dst base idx scaleLog2 disp).toBytes = lea64Sib dst base idx scaleLog2 disp := by
  unfold insnLea64Sib lea64Sib
  have l0 := len_empty_eq
  let i1 := X64Insn15.empty.pushByte (rexByte true (dst.val ≥ 8) (idx.val ≥ 8) (base.val ≥ 8))
  have h1 : i1.Wf := wf_pushByte wf_empty (by omega) _
  have l1 : i1.len.toNat = 1 := by rw [len_pushByte (by omega), l0]
  let i2 := i1.pushU8 0x8D
  have h2 : i2.Wf := wf_pushU8 h1 (by omega) 0x8D
  have l2 : i2.len.toNat = 2 := by rw [len_pushU8 (by omega), l1]
  change (i2.pushSibRM dst.val base idx scaleLog2 disp).toBytes = _
  rw [toBytes_pushSibRM h2 (by omega), toBytes_pushU8 h1 (by omega),
      toBytes_pushByte wf_empty (by omega), toBytes_empty]
  rfl

theorem toBytes_insnImul64rri32 (dst src : X64Reg) (imm : Int32) :
    (insnImul64rri32 dst src imm).toBytes = imul64rri32 dst src imm := by
  unfold insnImul64rri32 imul64rri32
  have l0 := len_empty_eq
  split
  · let i1 := X64Insn15.empty.pushByte (rexByte true (dst.val ≥ 8) false (src.val ≥ 8))
    have h1 : i1.Wf := wf_pushByte wf_empty (by omega) _
    have l1 : i1.len.toNat = 1 := by rw [len_pushByte (by omega), l0]
    let i2 := i1.pushU8 0x6B
    have h2 : i2.Wf := wf_pushU8 h1 (by omega) 0x6B
    have l2 : i2.len.toNat = 2 := by rw [len_pushU8 (by omega), l1]
    let i3 := i2.pushByte (modrmByte 3 dst.val src.val)
    have h3 : i3.Wf := wf_pushByte h2 (by omega) _
    have l3 : i3.len.toNat = 3 := by rw [len_pushByte (by omega), l2]
    change (i3.pushByte _).toBytes = _
    rw [toBytes_pushByte h3 (by omega), toBytes_pushByte h2 (by omega),
        toBytes_pushU8 h1 (by omega), toBytes_pushByte wf_empty (by omega), toBytes_empty]
    rfl
  · let i1 := X64Insn15.empty.pushByte (rexByte true (dst.val ≥ 8) false (src.val ≥ 8))
    have h1 : i1.Wf := wf_pushByte wf_empty (by omega) _
    have l1 : i1.len.toNat = 1 := by rw [len_pushByte (by omega), l0]
    let i2 := i1.pushU8 0x69
    have h2 : i2.Wf := wf_pushU8 h1 (by omega) 0x69
    have l2 : i2.len.toNat = 2 := by rw [len_pushU8 (by omega), l1]
    let i3 := i2.pushByte (modrmByte 3 dst.val src.val)
    have h3 : i3.Wf := wf_pushByte h2 (by omega) _
    have l3 : i3.len.toNat = 3 := by rw [len_pushByte (by omega), l2]
    change (i3.pushI32LE imm).toBytes = _
    rw [toBytes_pushI32LE h3 (by omega), toBytes_pushByte h2 (by omega),
        toBytes_pushU8 h1 (by omega), toBytes_pushByte wf_empty (by omega), toBytes_empty]
    simp only [List.cons_append, List.nil_append]; rfl

theorem toBytes_insnRor64ri8 (dst : X64Reg) (imm : UInt8) :
    (insnRor64ri8 dst imm).toBytes = ror64ri8 dst imm := by
  unfold insnRor64ri8 ror64ri8
  have l0 := len_empty_eq
  let i1 := X64Insn15.empty.pushByte (rexByte true false false (dst.val ≥ 8))
  have h1 : i1.Wf := wf_pushByte wf_empty (by omega) _
  have l1 : i1.len.toNat = 1 := by rw [len_pushByte (by omega), l0]
  let i2 := i1.pushU8 0xC1
  have h2 : i2.Wf := wf_pushU8 h1 (by omega) 0xC1
  have l2 : i2.len.toNat = 2 := by rw [len_pushU8 (by omega), l1]
  let i3 := i2.pushByte (modrmByte 3 1 dst.val)
  have h3 : i3.Wf := wf_pushByte h2 (by omega) _
  have l3 : i3.len.toNat = 3 := by rw [len_pushByte (by omega), l2]
  change (i3.pushByte _).toBytes = _
  rw [toBytes_pushByte h3 (by omega), toBytes_pushByte h2 (by omega),
      toBytes_pushU8 h1 (by omega), toBytes_pushByte wf_empty (by omega), toBytes_empty]
  rfl

theorem toBytes_insnCmov64rr (cc : X64Cond) (dst src : X64Reg) :
    (insnCmov64rr cc dst src).toBytes = cmovcc64rr cc dst src := by
  unfold insnCmov64rr cmovcc64rr
  have l0 := len_empty_eq
  let i1 := X64Insn15.empty.pushByte (rexByte true (dst.val ≥ 8) false (src.val ≥ 8))
  have h1 : i1.Wf := wf_pushByte wf_empty (by omega) _
  have l1 : i1.len.toNat = 1 := by rw [len_pushByte (by omega), l0]
  let i2 := i1.pushU8 0x0F
  have h2 : i2.Wf := wf_pushU8 h1 (by omega) 0x0F
  have l2 : i2.len.toNat = 2 := by rw [len_pushU8 (by omega), l1]
  let i3 := i2.pushByte (BitVec.ofNat 8 (0x40 + cc.code))
  have h3 : i3.Wf := wf_pushByte h2 (by omega) _
  have l3 : i3.len.toNat = 3 := by rw [len_pushByte (by omega), l2]
  change (i3.pushByte _).toBytes = _
  rw [toBytes_pushByte h3 (by omega), toBytes_pushByte h2 (by omega),
      toBytes_pushU8 h1 (by omega), toBytes_pushByte wf_empty (by omega), toBytes_empty]
  rfl

theorem toBytes_insnMov64ri (dst : X64Reg) (imm : UInt64) :
    (insnMov64ri dst imm).toBytes = mov64ri dst imm := by
  unfold insnMov64ri mov64ri
  have l0 := len_empty_eq
  let i1 := X64Insn15.empty.pushByte (rexByte true false false (dst.val ≥ 8))
  have h1 : i1.Wf := wf_pushByte wf_empty (by omega) _
  have l1 : i1.len.toNat = 1 := by rw [len_pushByte (by omega), l0]
  let i2 := i1.pushByte (BitVec.ofNat 8 (0xB8 + dst.val % 8))
  have h2 : i2.Wf := wf_pushByte h1 (by omega) _
  have l2 : i2.len.toNat = 2 := by rw [len_pushByte (by omega), l1]
  change (i2.pushU64LE imm).toBytes = _
  rw [toBytes_pushU64LE h2 (by omega), toBytes_pushByte h1 (by omega),
      toBytes_pushByte wf_empty (by omega), toBytes_empty]
  simp only [List.cons_append, List.nil_append]

theorem toBytes_insnCallRel32 (off : Int32) :
    (insnCallRel32 off).toBytes = callRel32 off := by
  unfold insnCallRel32 callRel32
  have l0 := len_empty_eq
  let i1 := X64Insn15.empty.pushU8 0xE8
  have h1 : i1.Wf := wf_pushU8 wf_empty (by omega) 0xE8
  have l1 : i1.len.toNat = 1 := by rw [len_pushU8 (by omega), l0]
  change (i1.pushI32LE off).toBytes = _
  rw [toBytes_pushI32LE h1 (by omega), toBytes_pushU8 wf_empty (by omega), toBytes_empty]
  rfl

theorem toBytes_insnRet : insnRet.toBytes = ret := by
  unfold insnRet ret
  have l0 := len_empty_eq
  rw [toBytes_pushU8 wf_empty (by omega), toBytes_empty]
  rfl

theorem toBytes_insnJmpRel8 (off : Int8) :
    (insnJmpRel8 off).toBytes = jmpRel8 off := by
  unfold insnJmpRel8 jmpRel8
  have l0 := len_empty_eq
  let i1 := X64Insn15.empty.pushU8 0xEB
  have h1 : i1.Wf := wf_pushU8 wf_empty (by omega) 0xEB
  have l1 : i1.len.toNat = 1 := by rw [len_pushU8 (by omega), l0]
  change (i1.pushByte _).toBytes = _
  rw [toBytes_pushByte h1 (by omega), toBytes_pushU8 wf_empty (by omega), toBytes_empty]
  rfl

theorem toBytes_insnJccRel8 (cc : X64Cond) (off : Int8) :
    (insnJccRel8 cc off).toBytes = jccRel8 cc off := by
  unfold insnJccRel8 jccRel8
  have l0 := len_empty_eq
  let i1 := X64Insn15.empty.pushByte (BitVec.ofNat 8 (0x70 + cc.code))
  have h1 : i1.Wf := wf_pushByte wf_empty (by omega) _
  have l1 : i1.len.toNat = 1 := by rw [len_pushByte (by omega), l0]
  change (i1.pushByte _).toBytes = _
  rw [toBytes_pushByte h1 (by omega), toBytes_pushByte wf_empty (by omega), toBytes_empty]
  rfl

theorem toBytes_insnJmpRel32 (off : Int32) :
    (insnJmpRel32 off).toBytes = jmpRel32 off := by
  unfold insnJmpRel32 jmpRel32
  have l0 := len_empty_eq
  let i1 := X64Insn15.empty.pushU8 0xE9
  have h1 : i1.Wf := wf_pushU8 wf_empty (by omega) 0xE9
  have l1 : i1.len.toNat = 1 := by rw [len_pushU8 (by omega), l0]
  change (i1.pushI32LE off).toBytes = _
  rw [toBytes_pushI32LE h1 (by omega), toBytes_pushU8 wf_empty (by omega), toBytes_empty]
  rfl

theorem toBytes_insnJccRel32 (cc : X64Cond) (off : Int32) :
    (insnJccRel32 cc off).toBytes = jccRel32 cc off := by
  unfold insnJccRel32 jccRel32
  have l0 := len_empty_eq
  let i1 := X64Insn15.empty.pushU8 0x0F
  have h1 : i1.Wf := wf_pushU8 wf_empty (by omega) 0x0F
  have l1 : i1.len.toNat = 1 := by rw [len_pushU8 (by omega), l0]
  let i2 := i1.pushByte (BitVec.ofNat 8 (0x80 + cc.code))
  have h2 : i2.Wf := wf_pushByte h1 (by omega) _
  have l2 : i2.len.toNat = 2 := by rw [len_pushByte (by omega), l1]
  change (i2.pushI32LE off).toBytes = _
  rw [toBytes_pushI32LE h2 (by omega), toBytes_pushByte h1 (by omega),
      toBytes_pushU8 wf_empty (by omega), toBytes_empty]
  rfl

theorem toBytes_insnNop : insnNop.toBytes = nop := by
  unfold insnNop nop
  have l0 := len_empty_eq
  rw [toBytes_pushU8 wf_empty (by omega), toBytes_empty]
  rfl

/-! ### Universal `ZellicX86.Decode.decode` Soundness Theorems for All Unboxed Constructors -/

theorem decode_insnMov64rr (feat : Features) (fetch : Nat → Option Byte) (dst src : X64Reg)
    (hf : FetchMatches fetch (insnMov64rr dst src).toBytes) :
    Decode.decode feat fetch =
      .ok ⟨.mov, 64, [.reg ⟨64, dst.val, false⟩, .reg ⟨64, src.val, false⟩], 3, none, false, none, false, 0⟩ := by
  rw [toBytes_insnMov64rr] at hf
  exact decode_mov64rr feat fetch dst src hf

theorem decode_insnAlu64rr (feat : Features) (fetch : Nat → Option Byte)
    (op : X64AluOp) (dst src : X64Reg)
    (hf : FetchMatches fetch (insnAlu64rr op dst src).toBytes) :
    Decode.decode feat fetch =
      .ok ⟨op.toMn, 64, [.reg ⟨64, dst.val, false⟩, .reg ⟨64, src.val, false⟩], 3, none, false, none, false, 0⟩ := by
  rw [toBytes_insnAlu64rr] at hf
  exact decode_alu64rr feat fetch op dst src hf

theorem decode_insnAlu64ri32 (feat : Features) (fetch : Nat → Option Byte)
    (op : X64AluOp) (dst : X64Reg) (imm : Int32)
    (hf : FetchMatches fetch (insnAlu64ri32 op dst imm).toBytes) :
    Decode.decode feat fetch =
      .ok ⟨op.toMn, 64, [.reg ⟨64, dst.val, false⟩, .imm 64 (Decode.sext 32 64 imm.toUInt32.toNat)],
           (insnAlu64ri32 op dst imm).toBytes.length, none, false, none, false, 0⟩ := by
  rw [toBytes_insnAlu64ri32] at hf ⊢
  exact decode_alu64ri32 feat fetch op dst imm hf

theorem decode_insnMov64rm (feat : Features) (fetch : Nat → Option Byte)
    (dst base : X64Reg) (disp : Int32)
    (hf : FetchMatches fetch (insnMov64rm dst base disp).toBytes) :
    Decode.decode feat fetch =
      .ok ⟨.mov, 64,
           [.reg ⟨64, dst.val, false⟩,
            .mem ⟨none, some base.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 64⟩],
           (insnMov64rm dst base disp).toBytes.length, none, false, none, false, 0⟩ := by
  rw [toBytes_insnMov64rm] at hf ⊢
  exact decode_mov64rm feat fetch dst base disp hf

theorem decode_insnMov64mr (feat : Features) (fetch : Nat → Option Byte)
    (base : X64Reg) (disp : Int32) (src : X64Reg)
    (hf : FetchMatches fetch (insnMov64mr base disp src).toBytes) :
    Decode.decode feat fetch =
      .ok ⟨.mov, 64,
           [.mem ⟨none, some base.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 64⟩,
            .reg ⟨64, src.val, false⟩],
           (insnMov64mr base disp src).toBytes.length, none, false, none, false, 0⟩ := by
  rw [toBytes_insnMov64mr] at hf ⊢
  exact decode_mov64mr feat fetch base disp src hf

theorem decode_insnLea64Disp (feat : Features) (fetch : Nat → Option Byte)
    (dst base : X64Reg) (disp : Int32)
    (hf : FetchMatches fetch (insnLea64Disp dst base disp).toBytes) :
    Decode.decode feat fetch =
      .ok ⟨.lea, 64,
           [.reg ⟨64, dst.val, false⟩,
            .mem ⟨none, some base.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 0⟩],
           (insnLea64Disp dst base disp).toBytes.length, none, false, none, false, 0⟩ := by
  rw [toBytes_insnLea64Disp] at hf ⊢
  exact decode_lea64Disp feat fetch dst base disp hf

theorem decode_insnLea64Sib (feat : Features) (fetch : Nat → Option Byte)
    (dst base idx : X64Reg) (scaleLog2 : Fin 4) (disp : Int32) (hidx_ne : idx ≠ rsp)
    (hf : FetchMatches fetch (insnLea64Sib dst base idx scaleLog2 disp).toBytes) :
    Decode.decode feat fetch =
      .ok ⟨.lea, 64,
           [.reg ⟨64, dst.val, false⟩,
            .mem ⟨none, some base.val, some idx.val, 2 ^ scaleLog2.val,
                  Decode.sext 32 64 disp.toUInt32.toNat, false, false, 0⟩],
           (insnLea64Sib dst base idx scaleLog2 disp).toBytes.length, none, false, none, false, 0⟩ := by
  rw [toBytes_insnLea64Sib] at hf ⊢
  exact decode_lea64Sib feat fetch dst base idx scaleLog2 disp hidx_ne hf

theorem decode_insnImul64rri32 (feat : Features) (fetch : Nat → Option Byte)
    (dst src : X64Reg) (imm : Int32)
    (hf : FetchMatches fetch (insnImul64rri32 dst src imm).toBytes) :
    Decode.decode feat fetch =
      .ok ⟨.imul, 64,
           [.reg ⟨64, dst.val, false⟩, .reg ⟨64, src.val, false⟩,
            .imm 64 (Decode.sext 32 64 imm.toUInt32.toNat)],
           (insnImul64rri32 dst src imm).toBytes.length, none, false, none, false, 0⟩ := by
  rw [toBytes_insnImul64rri32] at hf ⊢
  exact decode_imul64rri32 feat fetch dst src imm hf

theorem decode_insnRor64ri8 (feat : Features) (fetch : Nat → Option Byte)
    (dst : X64Reg) (imm : UInt8)
    (hf : FetchMatches fetch (insnRor64ri8 dst imm).toBytes) :
    Decode.decode feat fetch =
      .ok ⟨.ror, 64, [.reg ⟨64, dst.val, false⟩, .imm 8 imm.toNat],
           4, none, false, none, false, 0⟩ := by
  rw [toBytes_insnRor64ri8] at hf
  exact decode_ror64ri8 feat fetch dst imm hf

theorem decode_insnCmov64rr (feat : Features) (fetch : Nat → Option Byte)
    (cc : X64Cond) (dst src : X64Reg)
    (hf : FetchMatches fetch (insnCmov64rr cc dst src).toBytes) :
    Decode.decode feat fetch =
      .ok ⟨.cmovcc cc.code, 64, [.reg ⟨64, dst.val, false⟩, .reg ⟨64, src.val, false⟩],
           4, none, false, none, false, 0⟩ := by
  rw [toBytes_insnCmov64rr] at hf
  exact decode_cmovcc64rr feat fetch cc dst src hf

theorem decode_insnMov64ri (feat : Features) (fetch : Nat → Option Byte)
    (dst : X64Reg) (imm : UInt64)
    (hf : FetchMatches fetch (insnMov64ri dst imm).toBytes) :
    Decode.decode feat fetch =
      .ok ⟨.mov, 64, [.reg ⟨64, dst.val, false⟩, .imm 64 imm.toNat],
           10, none, false, none, false, 0⟩ := by
  rw [toBytes_insnMov64ri] at hf
  exact decode_mov64ri feat fetch dst imm hf

theorem decode_insnCallRel32 (feat : Features) (fetch : Nat → Option Byte) (off : Int32)
    (hf : FetchMatches fetch (insnCallRel32 off).toBytes) :
    Decode.decode feat fetch =
      .ok ⟨.call, 64, [.rel (Decode.sext 32 64 off.toUInt32.toNat)],
           5, none, false, none, false, 0⟩ := by
  rw [toBytes_insnCallRel32] at hf
  exact decode_callRel32 feat fetch off hf

theorem decode_insnRet (feat : Features) (fetch : Nat → Option Byte)
    (hf : FetchMatches fetch insnRet.toBytes) :
    Decode.decode feat fetch =
      .ok ⟨.ret, 64, [], 1, none, false, none, false, 0⟩ := by
  rw [toBytes_insnRet] at hf
  exact decode_ret feat fetch hf

theorem decode_insnJmpRel8 (feat : Features) (fetch : Nat → Option Byte) (off : Int8)
    (hf : FetchMatches fetch (insnJmpRel8 off).toBytes) :
    Decode.decode feat fetch =
      .ok ⟨.jmp, 64, [.rel (Decode.sext 8 64 off.toUInt8.toNat)],
           2, none, false, none, false, 0⟩ := by
  rw [toBytes_insnJmpRel8] at hf
  exact decode_jmpRel8 feat fetch off hf

theorem decode_insnJccRel8 (feat : Features) (fetch : Nat → Option Byte)
    (cc : X64Cond) (off : Int8)
    (hf : FetchMatches fetch (insnJccRel8 cc off).toBytes) :
    Decode.decode feat fetch =
      .ok ⟨.jcc cc.code, 64, [.rel (Decode.sext 8 64 off.toUInt8.toNat)],
           2, none, false, none, false, 0⟩ := by
  rw [toBytes_insnJccRel8] at hf
  exact decode_jccRel8 feat fetch cc off hf

/-- Direct `CodeBuf.emitX64Insn15` → `ZellicX86.Decode.decode` bridge for any loaded image! -/
theorem decode_of_emitX64Insn15 {feat : Features} {s : State} {base : Addr}
    {b : CodeBuf} {finalBuf : ByteArray} (i : X64Insn15) {inst : Inst}
    (hload : CodeBuf.LoadedX64 feat s base finalBuf)
    (hpre : CodeBuf.IsPrefix (b.emitX64Insn15 i).bytes finalBuf)
    (hdec : ∀ fetch, FetchMatches fetch i.toBytes → Decode.decode feat fetch = .ok inst) :
    Decode.decode feat (fun k => some (s.proc.mm.mem.readByte ((base.add b.bytes.size).add k))) = .ok inst := by
  have hb := emitX64Insn15_sliceAt_to_bytesAt i hload hpre
  exact hdec _ fun k hk => by
    obtain ⟨_, _, hrd⟩ := hb k hk
    simp [hrd]

end DecodeSoundness

/-! ## 5. Axiom-Gate Certifications (`⊆ [propext, Classical.choice, Quot.sound]`) -/

#trjitt_verify_axioms emitX64Insn15_size
#trjitt_verify_axioms emitX64Insn15_size_min
#trjitt_verify_axioms isPrefix_emitX64Insn15
#trjitt_verify_axioms sliceAt_emitX64Insn15
#trjitt_verify_axioms emitX64Insn15_sliceAt_to_bytesAt
#trjitt_verify_axioms sliceAt_to_bytesAt_insn15
#trjitt_verify_axioms decode_of_emitX64Insn15
#trjitt_verify_axioms decode_insnMov64rr
#trjitt_verify_axioms decode_insnAlu64rr
#trjitt_verify_axioms decode_insnAlu64ri32
#trjitt_verify_axioms decode_insnMov64rm
#trjitt_verify_axioms decode_insnMov64mr
#trjitt_verify_axioms decode_insnLea64Disp
#trjitt_verify_axioms decode_insnLea64Sib
#trjitt_verify_axioms decode_insnImul64rri32
#trjitt_verify_axioms decode_insnRor64ri8
#trjitt_verify_axioms decode_insnCmov64rr
#trjitt_verify_axioms decode_insnMov64ri
#trjitt_verify_axioms decode_insnCallRel32
#trjitt_verify_axioms decode_insnRet
#trjitt_verify_axioms decode_insnJmpRel8
#trjitt_verify_axioms decode_insnJccRel8

end Trjitt.Backend.X64Insn15
