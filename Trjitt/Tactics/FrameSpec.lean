import Lean
import Trjitt.FastByteSlab
import Trjitt.AxiomGate
import Trjitt.Tactics.Core
import Trjitt.Tactics.LnsymSim
import Trjitt.Tactics.ZellicX86Sim
import Trjitt.Backend.Arm64IsaLemmas
import Trjitt.Emit.Arm64Stepper
import Trjitt.Emit.Arm64BranchFrames
import Trjitt.Emit.MemAndCallSim.Base
import Trjitt.Emit.MemAndCallSim.X64
import Trjitt.Backend.X64IsaLemmas
import Trjitt.Emit.X64Stepper

/-!
# Append-Only `CodeBuf`, Bitmask-Footprint Frame Calculus & Step Automation (`Trjitt.Tactics.FrameSpec`)

Provides two high-leverage foundations for native ARMv8-A (`LNSym`) and x86-64 (`ZellicX86`)
JIT compiler verification without `sorry`, `bv_decide`, `native_decide`, or `Lean.ofReduceBool`
(strictly `[propext, Classical.choice, Quot.sound]`, gated by `#trjitt_verify_axioms`):

1. **Unboxed Append-Only `CodeBuf` (`CodeBuf`, `CodeBuf.SliceAt`, `CodeBuf.IsPrefix`):**
   - Flat `ByteArray`-backed code buffer with `pcOffs : Array UInt32` and
     a packed nine-byte fixup slab for zero-`String`, zero-`List` native emission.
   - Append-monotonic slice preservation (`CodeBuf.sliceAt_emitBytes`, `CodeBuf.sliceAt_mono`),
     disjoint 4-byte fixup patching (`CodeBuf.sliceAt_patchU32LE_disjoint`,
     `CodeBuf.readI32LE_patchI32LE_self`), and direct bridges to `ZellicX86Sim.BytesAt` and
     `LnsymSim.ProgramLoadedAt`.
2. **Bitmask-Footprint Separation Frame Calculus (`Arm64Frame`, `Arm64StepSpec`, `X64Frame`, `X64StepSpec`):**
   - Sequences indexed by `regMod : UInt32` (bit `i` = host GPR `i` may be modified; bit `31` = flags)
     and `zoneMod : UInt8` (`0` = pure/no mem write, `1` = `ctx`, `2` = `hostStack`, `4` = `guestData`;
     code memory is never modified).
   - Compositional sequencing (`Arm64StepSpec.seq`, `X64StepSpec.seq`) and 1-line bitmask-disjoint
     frame rules (`Arm64StepSpec.frame`, `X64StepSpec.frame`), plus `Lean.Elab.Tactic` automation
     (`trjitt_frame`, `trjitt_arm64_seq`, `trjitt_x64_seq`).
-/

namespace Trjitt.Tactics.FrameSpec

open BitVec
open Trjitt.Sbpf
open Trjitt.Tactics
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Emit.X64Stepper

/-! ## Part 1: Append-Only Unboxed `CodeBuf` Foundation -/

/-- Packed little-endian patch offset, target ID and kind. The proof of
    alignment erases, leaving just a byte array at runtime. -/
structure FixupSlab where
  data : ByteArray
  aligned : data.size % 9 = 0

namespace FixupSlab

abbrev Entry := UInt32 × UInt32 × UInt8

@[inline] def emptyWithCapacity (n : Nat) : FixupSlab :=
  ⟨ByteArray.emptyWithCapacity (9 * n), rfl⟩

instance : Inhabited FixupSlab := ⟨emptyWithCapacity 0⟩

@[inline] def size (s : FixupSlab) := s.data.size / 9

@[inline] def read (s : FixupSlab) (i : Nat) : Entry :=
  let off := i * 9
  (FastByteSlab.baReadU32LE s.data off, FastByteSlab.baReadU32LE s.data (off + 4),
    s.data.get! (off + 8))

/-- Array view used by the layout and separation proofs. -/
def toArray (s : FixupSlab) : Array Entry :=
  Array.ofFn (n := s.size) fun i => s.read i.val

end FixupSlab

/-- Unboxed append-only native machine-code emission buffer backed by a flat `ByteArray` slab,
    an sBPF-PC-to-byte-offset table (`pcOffs`), and pending branch/call fixup records
    `(patchByteOff, targetId, fixupKind)`. -/
structure CodeBuf where
  bytes  : ByteArray := ByteArray.empty
  pcOffs : Array UInt32 := #[]
  fixupData : FixupSlab := default
  deriving Inhabited

namespace CodeBuf

/-- The proof API exposes the original sequence of triples. -/
def fixups (b : CodeBuf) := b.fixupData.toArray

@[simp] theorem fixups_mk (buf : ByteArray) (pcs : Array UInt32) (s : FixupSlab) :
    (mk buf pcs s).fixups = s.toArray := rfl

def fixupCount (b : CodeBuf) := b.fixups.size
def fixupAt (b : CodeBuf) (i : Nat) := b.fixups[i]!
def foldFixups {α : Type} (b : CodeBuf) (f : α → FixupSlab.Entry → α) (init : α) :=
  b.fixups.foldl f init

@[inline] def countPacked (b : CodeBuf) := b.fixupData.size
@[inline] def readPacked (b : CodeBuf) (i : Nat) :=
  if i < b.fixupData.size then b.fixupData.read i else default

@[csimp] theorem fixupCount_eq : fixupCount = countPacked := by
  funext b
  exact Array.size_ofFn

@[csimp] theorem fixupAt_eq : fixupAt = readPacked := by
  funext b i
  unfold fixupAt readPacked fixups FixupSlab.toArray
  by_cases h : i < b.fixupData.size
  · rw [getElem!_pos _ _ (by simpa using h), Array.getElem_ofFn, ite_eq_left h]
  · rw [getElem!_neg _ _ (by simpa using h), ite_eq_right h]

@[inline] def foldPacked {α : Type} (b : CodeBuf) (f : α → FixupSlab.Entry → α) (init : α) :=
  Fin.foldl b.fixupData.size (fun acc i => f acc (b.fixupData.read i.val)) init

@[csimp] theorem foldFixups_eq : @foldFixups = @foldPacked := by
  funext α b f init
  unfold foldFixups foldPacked fixups FixupSlab.toArray
  rw [← Array.foldl_toList, Array.toList_ofFn]
  suffices ∀ n (g : Fin n → FixupSlab.Entry) (a : α),
      (List.ofFn g).foldl f a = Fin.foldl n (fun x i => f x (g i)) a from this _ _ _
  intro n
  induction n with
  | zero => simp
  | succ n ih => intro g a; rw [List.ofFn_succ, List.foldl_cons, Fin.foldl_succ]; exact ih _ _

#trjitt_verify_axioms fixupCount_eq
#trjitt_verify_axioms fixupAt_eq
#trjitt_verify_axioms foldFixups_eq


/-- Pre-allocate an empty `CodeBuf` with capacity hints to avoid slab reallocations. -/
@[inline] def emptyWithCapacity (byteCap : Nat := 0) (pcCap : Nat := 0) (fixupCap : Nat := 0) :
    CodeBuf where
  bytes  := ByteArray.emptyWithCapacity byteCap
  pcOffs := Array.emptyWithCapacity pcCap
  fixupData := FixupSlab.emptyWithCapacity fixupCap

@[simp] theorem emptyWithCapacity_bytes_size (byteCap pcCap fixupCap : Nat) :
    (emptyWithCapacity byteCap pcCap fixupCap).bytes.size = 0 := rfl

/-- Little-endian 2-byte encoding of a `UInt16`. -/
@[inline] def u16LEBytes (v : UInt16) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8]

/-- Little-endian 4-byte encoding of a `UInt32`. -/
@[inline] def u32LEBytes (v : UInt32) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]

/-- Little-endian 4-byte encoding of a signed `Int32`. -/
@[inline] def i32LEBytes (v : Int32) : List UInt8 :=
  u32LEBytes v.toUInt32

/-- Flatten a list of 32-bit ARMv8-A instruction words into little-endian bytes. -/
def wordsToLEBytes : List (BitVec 32) → List UInt8
  | [] => []
  | w :: ws => u32LEBytes (UInt32.ofBitVec w) ++ wordsToLEBytes ws

/-- FBIP `RC=1` in-place `bytes` transformer (`rfl`-identical to `{ b with bytes := f b.bytes }`,
    but destructures `b` before calling `f` so `ByteArray.push` / `ByteArray.set!` mutates
    `bytes` at `RC == 1` instead of triggering `lean_copy_sarray`). -/
@[inline] abbrev withBytes (b : CodeBuf) (f : ByteArray → ByteArray) : CodeBuf :=
  match b with
  | ⟨bytes, pcOffs, fixups⟩ => ⟨f bytes, pcOffs, fixups⟩

/-- Append a single byte (`UInt8`) onto `b.bytes`. -/
@[inline] def emitU8 (b : CodeBuf) (v : UInt8) : CodeBuf :=
  match b with
  | ⟨bytes, pcOffs, fixups⟩ => ⟨bytes.push v, pcOffs, fixups⟩

@[simp, extern "trjitt_ba_push_pair"]
def pushPair (buf : ByteArray) (a b : UInt8) := (buf.push a).push b

@[simp, extern "trjitt_ba_push_triple"]
def pushTriple (buf : ByteArray) (a b c : UInt8) := ((buf.push a).push b).push c

/-- Append a 16-bit little-endian integer onto `b.bytes`. -/
@[inline] def emitU16LE (b : CodeBuf) (v : UInt16) : CodeBuf :=
  match b with
  | ⟨bytes, pcOffs, fixups⟩ =>
    ⟨pushPair bytes v.toUInt8 (v >>> 8).toUInt8, pcOffs, fixups⟩

/-- Append a word in one structural traversal during kernel reduction. Four
successive array pushes otherwise unfold four nested list recursions per
instruction when checking a concrete image. Compiled code appends one word via the equality below. -/
noncomputable def appendWord (buf : ByteArray) (v : UInt32) : ByteArray :=
  ⟨⟨List.rec (motive := fun _ => List UInt8) (u32LEBytes v)
    (fun x _ acc => x :: acc) buf.data.toList⟩⟩

@[extern "trjitt_ba_push_u32_le"]
def pushWord (buf : ByteArray) (v : UInt32) : ByteArray :=
  buf |>.push v.toUInt8 |>.push (v >>> 8).toUInt8
      |>.push (v >>> 16).toUInt8 |>.push (v >>> 24).toUInt8

/-- Append exactly nine bytes with one exclusivity and capacity check. -/
@[extern "trjitt_ba_push_fixup"]
def appendFixup (buf : ByteArray) (pos tgt : UInt32) (kind : UInt8) : ByteArray :=
  (pushWord (pushWord buf pos) tgt).push kind

@[inline] def pushFixup (s : FixupSlab) (pos tgt : UInt32) (kind : UInt8) : FixupSlab :=
  ⟨appendFixup s.data pos tgt kind, by
    simp only [appendFixup, pushWord, ByteArray.size_push]
    have := s.aligned
    omega⟩

@[csimp] theorem appendWord_eq_pushWord : appendWord = pushWord := by
  funext buf v
  apply ByteArray.ext
  apply Array.ext'
  simp [appendWord, pushWord, u32LEBytes]
  induction buf.data.toList with
  | nil => rfl
  | cons hd tl ih => exact congrArg (List.cons hd) ih

#trjitt_verify_axioms appendWord_eq_pushWord

@[simp] theorem size_appendWord (buf : ByteArray) (v : UInt32) :
    (appendWord buf v).size = buf.size + 4 := by
  simp [appendWord_eq_pushWord, pushWord, Nat.add_assoc]

#trjitt_verify_axioms size_appendWord

/-- Append a 32-bit little-endian integer onto `b.bytes`. -/
@[inline] def emitU32LE (b : CodeBuf) (v : UInt32) : CodeBuf :=
  match b with
  | ⟨bytes, pcOffs, fixups⟩ => ⟨appendWord bytes v, pcOffs, fixups⟩

/-- Append a signed 32-bit little-endian integer onto `b.bytes`. -/
@[inline] def emitI32LE (b : CodeBuf) (v : Int32) : CodeBuf :=
  b.emitU32LE v.toUInt32

/-- Append a single 32-bit ARMv8-A instruction word in little-endian order. -/
@[inline] def emitArm64Word (b : CodeBuf) (w : BitVec 32) : CodeBuf :=
  b.emitU32LE (UInt32.ofBitVec w)

/-- Low-level byte-pushing loop over `List UInt8`. -/
@[inline] def pushBytes (buf : ByteArray) : List UInt8 → ByteArray
  | [] => buf
  | x :: xs => pushBytes (buf.push x) xs

/-- Append a list of raw bytes onto `b.bytes`. -/
@[inline] def emitBytes (b : CodeBuf) (bs : List UInt8) : CodeBuf :=
  match b with
  | ⟨bytes, pcOffs, fixups⟩ => ⟨pushBytes bytes bs, pcOffs, fixups⟩

/-- Append a flat `ByteArray` chunk onto `b.bytes`. -/
@[inline] def emitByteArray (b : CodeBuf) (ba : ByteArray) : CodeBuf :=
  match b with
  | ⟨bytes, pcOffs, fixups⟩ => ⟨bytes ++ ba, pcOffs, fixups⟩

/-- Append a sequence of 32-bit ARMv8-A words in little-endian order. -/
def emitArm64Words (b : CodeBuf) : List (BitVec 32) → CodeBuf
  | [] => b
  | w :: ws => (b.emitArm64Word w).emitArm64Words ws

/-- Finish reading the current position before the next instruction mutates the
    buffer. Inlining this operation lets the compiler delay the size read, holding
    a second reference to the whole byte array across the next append. -/
@[noinline] def recordTarget (b : CodeBuf) (offsets : Array UInt32) (id : UInt32) :
    CodeBuf × Array UInt32 :=
  (b, offsets.set! id.toNat b.bytes.size.toUInt32)

theorem recordTarget_eq (b : CodeBuf) (offsets : Array UInt32) (id : UInt32) :
    b.recordTarget offsets id = (b, offsets.set! id.toNat b.bytes.size.toUInt32) := rfl

#trjitt_verify_axioms recordTarget_eq

/-- Record the current byte offset `b.bytes.size` for guest PC `pc` without mutating `b.bytes`. -/
@[inline] def markPc (b : CodeBuf) (pc : Nat) : CodeBuf :=
  match b with
  | ⟨bytes, pcOffs, fixups⟩ =>
    let off := bytes.size.toUInt32
    ⟨bytes, if pc < pcOffs.size then pcOffs.set! pc off else pcOffs.push off, fixups⟩

/-- Record a 4-byte `rel32` fixup at the current byte offset and reserve 4 zero bytes. -/
@[inline] def emitRel32Fixup (b : CodeBuf) (targetId : UInt32) (kind : UInt8 := 0) : CodeBuf :=
  match b with
  | ⟨bytes, pcOffs, fixups⟩ =>
    let patchOff := bytes.size.toUInt32
    let b1 : CodeBuf := ⟨bytes, pcOffs, pushFixup fixups patchOff targetId kind⟩
    b1.emitU32LE 0

/-- Patch a 4-byte little-endian `UInt32` in place at byte offset `patchPos` of `buf`. -/
@[inline] def patchU32LE (buf : ByteArray) (patchPos : Nat) (w : UInt32) : ByteArray :=
  (((buf.set! patchPos w.toUInt8).set! (patchPos + 1) (w >>> 8).toUInt8).set!
    (patchPos + 2) (w >>> 16).toUInt8).set! (patchPos + 3) (w >>> 24).toUInt8

/-- Patch a 4-byte little-endian signed `Int32` displacement in place at byte offset `patchPos`. -/
@[inline] def patchI32LE (buf : ByteArray) (patchPos : Nat) (disp : Int32) : ByteArray :=
  patchU32LE buf patchPos disp.toUInt32

/-- Read a signed 32-bit little-endian `Int32` displacement from `buf` at `pos`. -/
@[inline] def readI32LE (buf : ByteArray) (pos : Nat) : Int32 :=
  Int32.ofUInt32 (Sbpf.readU32LE buf pos)

/-! ### 1.1 Pure-Kernel `ByteArray` Push & Set Primitives -/

theorem byteArray_get!_push_lt (buf : ByteArray) (v : UInt8) {i : Nat} (hi : i < buf.size) :
    (buf.push v).get! i = buf.get! i := by
  cases buf with
  | mk data =>
    change (data.push v)[i]! = data[i]!
    have hi1 : i < data.size := hi
    have hi2 : i < (data.push v).size := by rw [Array.size_push]; omega
    rw [getElem!_pos _ i hi2, Array.getElem_push_lt hi1, ← getElem!_pos data i hi1]

theorem byteArray_get!_push_self (buf : ByteArray) (v : UInt8) :
    (buf.push v).get! buf.size = v := by
  cases buf with
  | mk data =>
    change (data.push v)[data.size]! = v
    rw [getElem!_pos _ data.size (by rw [Array.size_push]; omega), Array.getElem_push_eq]

theorem byteArray_size_set! (buf : ByteArray) (i : Nat) (v : UInt8) :
    (buf.set! i v).size = buf.size := by
  cases buf with
  | mk data =>
    change (data.set! i v).size = data.size
    simp [Array.set!_eq_setIfInBounds]

theorem patchU32LE_size (buf : ByteArray) (pos : Nat) (w : UInt32) :
    (patchU32LE buf pos w).size = buf.size := by
  unfold patchU32LE
  simp only [byteArray_size_set!]

private theorem u32_and_ff_toUInt8 (u : UInt32) : (u &&& 0xFF).toUInt8 = u.toUInt8 := by
  trjitt_bv_arith

theorem u32_le_pack_raw (w : UInt32) :
    w.toUInt8.toUInt32 |||
    ((w >>> 8).toUInt8.toUInt32 <<< 8) |||
    ((w >>> 16).toUInt8.toUInt32 <<< 16) |||
    ((w >>> 24).toUInt8.toUInt32 <<< 24) = w := by
  have h := Trjitt.Tactics.u32_le_pack_unpack w
  simpa only [u32_and_ff_toUInt8] using h

/-! ### 1.2 Append-Monotonic Slice Preservation (`SliceAt`, `IsPrefix`) -/

/-- Byte-level slice predicate: `slice` appears verbatim in `buf` starting at byte offset `off`. -/
def SliceAt (buf : ByteArray) (off : Nat) (slice : List UInt8) : Prop :=
  off + slice.length ≤ buf.size ∧
  ∀ (i : Nat) (hi : i < slice.length), buf.get! (off + i) = slice[i]

/-- Append-only prefix relation: `buf₁` is a byte-for-byte prefix of `buf₂`. -/
def IsPrefix (buf₁ buf₂ : ByteArray) : Prop :=
  buf₁.size ≤ buf₂.size ∧
  ∀ (i : Nat), i < buf₁.size → buf₂.get! i = buf₁.get! i

theorem IsPrefix.refl (buf : ByteArray) : IsPrefix buf buf :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem IsPrefix.trans {a b c : ByteArray} (h1 : IsPrefix a b) (h2 : IsPrefix b c) :
    IsPrefix a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun i hi => (h2.2 i (Nat.lt_of_lt_of_le hi h1.1)).trans (h1.2 i hi)⟩

theorem isPrefix_push (buf : ByteArray) (v : UInt8) : IsPrefix buf (buf.push v) :=
  ⟨by rw [ByteArray.size_push]; omega, fun _ hi => byteArray_get!_push_lt buf v hi⟩

theorem isPrefix_pushBytes (buf : ByteArray) (bs : List UInt8) :
    IsPrefix buf (pushBytes buf bs) := by
  induction bs generalizing buf with
  | nil => exact IsPrefix.refl buf
  | cons x xs ih =>
    exact (isPrefix_push buf x).trans (ih (buf.push x))

theorem isPrefix_emitU8 (b : CodeBuf) (v : UInt8) : IsPrefix b.bytes (b.emitU8 v).bytes :=
  isPrefix_push b.bytes v

theorem isPrefix_emitU16LE (b : CodeBuf) (v : UInt16) : IsPrefix b.bytes (b.emitU16LE v).bytes :=
  (isPrefix_push _ _).trans (isPrefix_push _ _)

theorem isPrefix_emitU32LE (b : CodeBuf) (v : UInt32) : IsPrefix b.bytes (b.emitU32LE v).bytes := by
  rw [emitU32LE, appendWord_eq_pushWord]
  exact (((isPrefix_push _ _).trans (isPrefix_push _ _)).trans (isPrefix_push _ _)).trans (isPrefix_push _ _)

theorem isPrefix_emitI32LE (b : CodeBuf) (v : Int32) : IsPrefix b.bytes (b.emitI32LE v).bytes :=
  isPrefix_emitU32LE b v.toUInt32

theorem isPrefix_emitBytes (b : CodeBuf) (bs : List UInt8) :
    IsPrefix b.bytes (b.emitBytes bs).bytes :=
  isPrefix_pushBytes b.bytes bs

theorem isPrefix_markPc (b : CodeBuf) (pc : Nat) : IsPrefix b.bytes (b.markPc pc).bytes :=
  IsPrefix.refl b.bytes

theorem isPrefix_emitRel32Fixup (b : CodeBuf) (targetId : UInt32) (kind : UInt8 := 0) :
    IsPrefix b.bytes (b.emitRel32Fixup targetId kind).bytes :=
  isPrefix_emitU32LE _ 0

theorem isPrefix_emitArm64Words (b : CodeBuf) (ws : List (BitVec 32)) :
    IsPrefix b.bytes (b.emitArm64Words ws).bytes := by
  induction ws generalizing b with
  | nil => exact IsPrefix.refl b.bytes
  | cons w ws ih => exact (isPrefix_emitU32LE b _).trans (ih _)

/-- **Append-Monotonic Slice Preservation (`CodeBuf.sliceAt_mono`):**
    If `buf₁` is a prefix of `buf₂`, every earlier `SliceAt buf₁ off slice` transfers automatically! -/
theorem sliceAt_mono {buf₁ buf₂ : ByteArray} {off : Nat} {slice : List UInt8}
    (hpre : IsPrefix buf₁ buf₂) (hs : SliceAt buf₁ off slice) :
    SliceAt buf₂ off slice :=
  ⟨Nat.le_trans hs.1 hpre.1, fun i hi =>
    (hpre.2 (off + i) (by have := hs.1; omega)).trans (hs.2 i hi)⟩

theorem pushBytes_size (buf : ByteArray) (bs : List UInt8) :
    (pushBytes buf bs).size = buf.size + bs.length := by
  induction bs generalizing buf with
  | nil => simp [pushBytes]
  | cons x xs ih =>
    simp only [pushBytes, List.length_cons]
    rw [ih (buf.push x), ByteArray.size_push]
    omega

theorem pushBytes_append (buf : ByteArray) (xs ys : List UInt8) :
    pushBytes buf (xs ++ ys) = pushBytes (pushBytes buf xs) ys := by
  induction xs generalizing buf with
  | nil => rfl
  | cons x xs ih => exact ih (buf.push x)

theorem sliceAt_pushBytes (buf : ByteArray) (bs : List UInt8) :
    SliceAt (pushBytes buf bs) buf.size bs := by
  induction bs generalizing buf with
  | nil => exact ⟨by simp [pushBytes], fun _ hi => nomatch hi⟩
  | cons x xs ih =>
    refine ⟨by rw [pushBytes_size]; omega, fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      have hpre := isPrefix_pushBytes (buf.push x) xs
      have hlt : buf.size < (buf.push x).size := by rw [ByteArray.size_push]; omega
      exact (hpre.2 buf.size hlt).trans (byteArray_get!_push_self buf x)
    | succ k =>
      have hk : k < xs.length := Nat.lt_of_succ_lt_succ hi
      have h1 := (ih (buf.push x)).2 k hk
      rw [ByteArray.size_push] at h1
      simpa [Nat.add_assoc, Nat.add_comm 1 k, pushBytes] using h1

/-- Appending `bs` via `emitBytes` establishes `SliceAt` at the previous buffer size `b.bytes.size`. -/
theorem sliceAt_emitBytes (b : CodeBuf) (bs : List UInt8) :
    SliceAt (b.emitBytes bs).bytes b.bytes.size bs :=
  sliceAt_pushBytes b.bytes bs

theorem sliceAt_emitU8 (b : CodeBuf) (v : UInt8) :
    SliceAt (b.emitU8 v).bytes b.bytes.size [v] :=
  sliceAt_pushBytes b.bytes [v]

theorem sliceAt_emitU16LE (b : CodeBuf) (v : UInt16) :
    SliceAt (b.emitU16LE v).bytes b.bytes.size (u16LEBytes v) :=
  sliceAt_pushBytes b.bytes (u16LEBytes v)

theorem sliceAt_emitU32LE (b : CodeBuf) (v : UInt32) :
    SliceAt (b.emitU32LE v).bytes b.bytes.size (u32LEBytes v) := by
  rw [emitU32LE, appendWord_eq_pushWord]
  exact sliceAt_pushBytes b.bytes (u32LEBytes v)

theorem sliceAt_emitI32LE (b : CodeBuf) (v : Int32) :
    SliceAt (b.emitI32LE v).bytes b.bytes.size (i32LEBytes v) :=
  sliceAt_emitU32LE b v.toUInt32

theorem sliceAt_emitRel32Fixup (b : CodeBuf) (targetId : UInt32) (kind : UInt8 := 0) :
    SliceAt (b.emitRel32Fixup targetId kind).bytes b.bytes.size (u32LEBytes 0) :=
  sliceAt_emitU32LE { b with fixupData := pushFixup b.fixupData b.bytes.size.toUInt32 targetId kind } 0

theorem emitArm64Words_bytes_eq (b : CodeBuf) (ws : List (BitVec 32)) :
    (b.emitArm64Words ws).bytes = pushBytes b.bytes (wordsToLEBytes ws) := by
  induction ws generalizing b with
  | nil => rfl
  | cons w ws ih =>
    simp only [emitArm64Words, wordsToLEBytes]
    rw [ih (b.emitArm64Word w), pushBytes_append, emitArm64Word, emitU32LE, appendWord_eq_pushWord]
    rfl

theorem sliceAt_emitArm64Words (b : CodeBuf) (ws : List (BitVec 32)) :
    SliceAt (b.emitArm64Words ws).bytes b.bytes.size (wordsToLEBytes ws) := by
  rw [emitArm64Words_bytes_eq]
  exact sliceAt_pushBytes b.bytes (wordsToLEBytes ws)

theorem SliceAt.append_left {buf : ByteArray} {off : Nat} {xs ys : List UInt8}
    (h : SliceAt buf off (xs ++ ys)) : SliceAt buf off xs := by
  refine ⟨by have := h.1; simp at this; omega, fun i hi => ?_⟩
  have h1 := h.2 i (by simp; omega)
  simpa [List.getElem_append_left hi] using h1

theorem SliceAt.append_right {buf : ByteArray} {off : Nat} {xs ys : List UInt8}
    (h : SliceAt buf off (xs ++ ys)) : SliceAt buf (off + xs.length) ys := by
  refine ⟨by have := h.1; simp at this; omega, fun i hi => ?_⟩
  have h1 := h.2 (xs.length + i) (by simp; omega)
  have hsub : xs.length + i - xs.length = i := Nat.add_sub_cancel_left _ _
  rw [Nat.add_assoc]
  simpa [List.getElem_append_right (Nat.le_add_right xs.length i), hsub] using h1

/-! ### 1.3 Disjoint 4-Byte Fixup Patching & Exact `Int32` Displacement Recovery -/

theorem byteArray_get!_patchU32LE_ne (buf : ByteArray) (patchPos i : Nat) (w : UInt32)
    (hdisj : i < patchPos ∨ patchPos + 4 ≤ i) :
    (patchU32LE buf patchPos w).get! i = buf.get! i := by
  unfold patchU32LE
  rw [byteArray_get!_set!_ne _ (patchPos + 3) i _ (by omega),
      byteArray_get!_set!_ne _ (patchPos + 2) i _ (by omega),
      byteArray_get!_set!_ne _ (patchPos + 1) i _ (by omega),
      byteArray_get!_set!_ne _ patchPos i _ (by omega)]

/-- **Disjoint Patch Preservation (`CodeBuf.sliceAt_patchU32LE_disjoint`):**
    Patching a 4-byte fixup at `[patchPos, patchPos + 4)` preserves every `SliceAt`
    lying on any disjoint byte interval `[off, off + slice.length)`. -/
theorem sliceAt_patchU32LE_disjoint {buf : ByteArray} {off patchPos : Nat}
    {slice : List UInt8} (w : UInt32)
    (hdisj : off + slice.length ≤ patchPos ∨ patchPos + 4 ≤ off)
    (hs : SliceAt buf off slice) :
    SliceAt (patchU32LE buf patchPos w) off slice := by
  refine ⟨by rw [patchU32LE_size]; exact hs.1, fun i hi => ?_⟩
  have hne : off + i < patchPos ∨ patchPos + 4 ≤ off + i := by omega
  rw [byteArray_get!_patchU32LE_ne buf patchPos (off + i) w hne]
  exact hs.2 i hi

theorem sliceAt_patchI32LE_disjoint {buf : ByteArray} {off patchPos : Nat}
    {slice : List UInt8} (disp : Int32)
    (hdisj : off + slice.length ≤ patchPos ∨ patchPos + 4 ≤ off)
    (hs : SliceAt buf off slice) :
    SliceAt (patchI32LE buf patchPos disp) off slice :=
  sliceAt_patchU32LE_disjoint disp.toUInt32 hdisj hs

/-- Patching `w : UInt32` at an in-bounds `patchPos` establishes `SliceAt` for `u32LEBytes w`. -/
theorem sliceAt_patchU32LE_self (buf : ByteArray) (patchPos : Nat) (w : UInt32)
    (hbound : patchPos + 4 ≤ buf.size) :
    SliceAt (patchU32LE buf patchPos w) patchPos (u32LEBytes w) := by
  refine ⟨by rw [patchU32LE_size]; simpa [u32LEBytes] using hbound, fun i hi => ?_⟩
  simp only [u32LEBytes, List.length_cons, List.length_nil] at hi
  unfold patchU32LE
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi4 with rfl | rfl | rfl | rfl
  · simp only [Nat.add_zero, u32LEBytes, List.getElem_cons_zero]
    rw [byteArray_get!_set!_ne _ (patchPos + 3) patchPos _ (by omega),
        byteArray_get!_set!_ne _ (patchPos + 2) patchPos _ (by omega),
        byteArray_get!_set!_ne _ (patchPos + 1) patchPos _ (by omega),
        byteArray_get!_set!_self _ patchPos _ (by omega)]
  · simp only [u32LEBytes, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [byteArray_get!_set!_ne _ (patchPos + 3) (patchPos + 1) _ (by omega),
        byteArray_get!_set!_ne _ (patchPos + 2) (patchPos + 1) _ (by omega),
        byteArray_get!_set!_self _ (patchPos + 1) _ (by rw [byteArray_size_set!]; omega)]
  · simp only [u32LEBytes, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [byteArray_get!_set!_ne _ (patchPos + 3) (patchPos + 2) _ (by omega),
        byteArray_get!_set!_self _ (patchPos + 2) _ (by simp only [byteArray_size_set!]; omega)]
  · simp only [u32LEBytes, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [byteArray_get!_set!_self _ (patchPos + 3) _ (by simp only [byteArray_size_set!]; omega)]

/-- Reading a 32-bit little-endian word from a `SliceAt` for `u32LEBytes w` recovers `w` exactly. -/
theorem readU32LE_of_sliceAt {buf : ByteArray} {pos : Nat} {w : UInt32}
    (hs : SliceAt buf pos (u32LEBytes w)) :
    Sbpf.readU32LE buf pos = w := by
  have h0 := hs.2 0 (by simp [u32LEBytes])
  have h1 := hs.2 1 (by simp [u32LEBytes])
  have h2 := hs.2 2 (by simp [u32LEBytes])
  have h3 := hs.2 3 (by simp [u32LEBytes])
  simp only [Nat.add_zero, u32LEBytes, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
  unfold Sbpf.readU32LE
  rw [h0, h1, h2, h3]
  exact u32_le_pack_raw w

private theorem readPackedWord {buf : ByteArray} {pos : Nat} {w : UInt32}
    (hs : SliceAt buf pos (u32LEBytes w)) :
    FastByteSlab.baReadU32LE buf pos = w := by
  have h : pos + 4 ≤ buf.size := hs.1
  unfold FastByteSlab.baReadU32LE
  rw [ite_eq_left h]
  exact readU32LE_of_sliceAt hs

@[simp] theorem toArray_pushFixup (s : FixupSlab) (p t : UInt32) (k : UInt8) :
    (pushFixup s p t k).toArray = s.toArray.push (p, t, k) := by
  let a := pushWord s.data p
  let b := pushWord a t
  have ha : a.size = s.data.size + 4 := by simp [a, pushWord]
  have hb : b.size = s.data.size + 8 := by simp [b, pushWord, ha]
  have hp : IsPrefix s.data a := isPrefix_pushBytes _ (u32LEBytes p)
  have ht : IsPrefix a b := isPrefix_pushBytes _ (u32LEBytes t)
  have hk := isPrefix_push b k
  have hall := (hp.trans ht).trans hk
  have last : s.size * 9 = s.data.size := by
    unfold FixupSlab.size
    have := s.aligned
    omega
  have sz : (pushFixup s p t k).size = s.size + 1 := by
    change (b.push k).size / 9 = _
    rw [ByteArray.size_push, hb]
    omega
  apply Array.ext
  · simp [FixupSlab.toArray, sz]
  · intro i hi hj
    simp only [FixupSlab.toArray, Array.size_ofFn, sz] at hi
    by_cases h : i < s.size
    · rw [Array.getElem_push_lt (by simpa [FixupSlab.toArray] using h)]
      simp only [FixupSlab.toArray, Array.getElem_ofFn, FixupSlab.read, FastByteSlab.baReadU32LE]
      have hdata : (pushFixup s p t k).data = b.push k := rfl
      simp only [hdata, ByteArray.size_push, hb, ite_eq_left (show i * 9 + 4 ≤ s.data.size + 8 + 1 by omega),
        ite_eq_left (show i * 9 + 4 + 4 ≤ s.data.size + 8 + 1 by omega),
        ite_eq_left (show i * 9 + 4 ≤ s.data.size by omega), ite_eq_left (show i * 9 + 4 + 4 ≤ s.data.size by omega)]
      repeat rw [hall.2 _ (by omega)]
    · have he : i = s.size := by omega
      subst i
      rw [Array.getElem_push (xs := s.toArray)]
      simp only [show s.toArray.size = s.size by simp [FixupSlab.toArray], Nat.lt_irrefl, ↓reduceDIte]
      simp only [FixupSlab.toArray, Array.getElem_ofFn, FixupSlab.read, last]
      have h1 : SliceAt (b.push k) s.data.size (u32LEBytes p) :=
        sliceAt_mono (ht.trans hk) (sliceAt_pushBytes _ _)
      have h2 : SliceAt (b.push k) a.size (u32LEBytes t) :=
        sliceAt_mono hk (sliceAt_pushBytes _ _)
      rw [ha] at h2
      exact Prod.ext (readPackedWord h1) (Prod.ext (readPackedWord h2)
        (hb ▸ byteArray_get!_push_self b k))

#trjitt_verify_axioms toArray_pushFixup

/-- Patching a 4-byte little-endian `UInt32` at `patchPos` yields exact `readU32LE = w`. -/
theorem readU32LE_patchU32LE_self (buf : ByteArray) (patchPos : Nat) (w : UInt32)
    (hbound : patchPos + 4 ≤ buf.size) :
    Sbpf.readU32LE (patchU32LE buf patchPos w) patchPos = w :=
  readU32LE_of_sliceAt (sliceAt_patchU32LE_self buf patchPos w hbound)

/-- Patching a 4-byte little-endian `Int32` displacement at `patchPos` establishes `SliceAt`
    for `i32LEBytes disp`. -/
theorem sliceAt_patchI32LE_self (buf : ByteArray) (patchPos : Nat) (disp : Int32)
    (hbound : patchPos + 4 ≤ buf.size) :
    SliceAt (patchI32LE buf patchPos disp) patchPos (i32LEBytes disp) :=
  sliceAt_patchU32LE_self buf patchPos disp.toUInt32 hbound

/-- Patching a 4-byte little-endian `Int32` displacement at `patchPos` recovers the exact `Int32`. -/
theorem readI32LE_patchI32LE_self (buf : ByteArray) (patchPos : Nat) (disp : Int32)
    (hbound : patchPos + 4 ≤ buf.size) :
    readI32LE (patchI32LE buf patchPos disp) patchPos = disp := by
  unfold readI32LE patchI32LE
  rw [readU32LE_patchU32LE_self buf patchPos disp.toUInt32 hbound]

/-! ### 1.4 Direct Bridges from `CodeBuf.SliceAt` to `ZellicX86Sim.BytesAt` and `LnsymSim.ProgramLoadedAt` -/

/-- A `ByteArray` code image `buf` is loaded and executable at `base` in `ZellicX86.State`. -/
def LoadedX64 (feat : ZellicX86.Features) (s : ZellicX86.State) (base : ZellicX86.Addr)
    (buf : ByteArray) : Prop :=
  ∀ (i : Nat), i < buf.size →
    (base.add i).canonical feat.la57 = true ∧
    (s.proc.mm.mem.check feat s.cpu.pkru .fetch (base.add i)).isNone = true ∧
    s.proc.mm.mem.readByte (base.add i) = (buf.get! i).toBitVec

/-- **x86-64 Bridge (`CodeBuf.sliceAt_to_bytesAt`):**
    Any `SliceAt buf off slice` inside a `LoadedX64` image immediately gives
    `ZellicX86Sim.BytesAt feat s (base.add off) (slice.map UInt8.toBitVec)`! -/
theorem sliceAt_to_bytesAt {feat : ZellicX86.Features} {s : ZellicX86.State}
    {base : ZellicX86.Addr} {buf : ByteArray} {off : Nat} {slice : List UInt8}
    (hload : LoadedX64 feat s base buf) (hs : SliceAt buf off slice) :
    BytesAt feat s (base.add off) (slice.map UInt8.toBitVec) := by
  intro i hi
  have hi' : i < slice.length := by simpa using hi
  have hlt : off + i < buf.size := by have := hs.1; omega
  obtain ⟨hcan, hchk, hrd⟩ := hload (off + i) hlt
  rw [addr_add_add]
  refine ⟨hcan, hchk, ?_⟩
  rw [hrd, hs.2 i hi']
  simp

/-- Any `BytesAt` covering the whole `ByteArray` implies `LoadedX64`. -/
theorem loadedX64_of_bytesAt {feat : ZellicX86.Features} {s : ZellicX86.State}
    {base : ZellicX86.Addr} {buf : ByteArray}
    (hb : BytesAt feat s base (buf.data.toList.map UInt8.toBitVec)) :
    LoadedX64 feat s base buf := by
  intro i hi
  have hi' : i < buf.data.size := hi
  have hlen : i < (buf.data.toList.map UInt8.toBitVec).length := by
    simp [hi]
  obtain ⟨hcan, hchk, hrd⟩ := hb i hlen
  refine ⟨hcan, hchk, ?_⟩
  rw [hrd]
  simp only [List.getElem_map]
  congr 1
  cases buf with
  | mk data =>
    change data.toList[i] = data[i]!
    rw [getElem!_pos data i hi', Array.getElem_toList]

/-- A `ByteArray` ARMv8-A code image `buf` is loaded into `s.program` at 4-byte aligned `base`. -/
def LoadedArm64 (s : ArmState) (base : BitVec 64) (buf : ByteArray) : Prop :=
  ∀ (wIdx : Nat), 4 * wIdx + 4 ≤ buf.size →
    fetch_inst (base + BitVec.ofNat 64 (4 * wIdx)) s = some (Sbpf.readU32LE buf (4 * wIdx)).toBitVec

theorem wordsToLEBytes_length (ws : List (BitVec 32)) :
    (wordsToLEBytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [wordsToLEBytes, u32LEBytes, List.length_append, List.length_cons, List.length_nil, ih]
    omega

theorem wordsToLEBytes_word_slice (ws : List (BitVec 32)) (i : Nat) (hi : i < ws.length) :
    ∀ (k : Nat) (hk : k < 4),
      (wordsToLEBytes ws)[4 * i + k]'(by rw [wordsToLEBytes_length]; omega) =
        (u32LEBytes (UInt32.ofBitVec ws[i]))[k]'(by simpa [u32LEBytes] using hk) := by
  induction ws generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons w rest ih =>
    intro k hk
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, wordsToLEBytes, List.getElem_cons_zero]
      have hlen : k < (u32LEBytes (UInt32.ofBitVec w)).length := by simpa [u32LEBytes] using hk
      rw [List.getElem_append_left hlen]
    | succ j =>
      have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
      simp only [wordsToLEBytes, List.getElem_cons_succ]
      have hge : (u32LEBytes (UInt32.ofBitVec w)).length ≤ 4 * (j + 1) + k := by
        simp only [u32LEBytes, List.length_cons, List.length_nil]; omega
      rw [List.getElem_append_right hge]
      have hsub : 4 * (j + 1) + k - (u32LEBytes (UInt32.ofBitVec w)).length = 4 * j + k := by
        simp only [u32LEBytes, List.length_cons, List.length_nil]; omega
      simpa only [hsub] using ih j hj k hk

/-- **ARMv8-A Bridge (`CodeBuf.sliceAt_to_programLoadedAt`):**
    Any word-aligned `SliceAt buf (4 * wordOff) (wordsToLEBytes words)` inside a `LoadedArm64`
    image immediately gives `LnsymSim.ProgramLoadedAt s (wordAddr base wordOff) words`! -/
theorem sliceAt_to_programLoadedAt {s : ArmState} {base : BitVec 64} {buf : ByteArray}
    {wordOff : Nat} {words : List (BitVec 32)}
    (hload : LoadedArm64 s base buf)
    (hs : SliceAt buf (4 * wordOff) (wordsToLEBytes words)) :
    ProgramLoadedAt s (wordAddr base wordOff) words := by
  intro i hi
  have hlen : (wordsToLEBytes words).length = 4 * words.length := wordsToLEBytes_length words
  have hbound : 4 * (wordOff + i) + 4 ≤ buf.size := by
    have := hs.1
    omega
  have hf := hload (wordOff + i) hbound
  rw [wordAddr_add]
  rw [hf]
  congr 1
  have hwordSlice : SliceAt buf (4 * (wordOff + i)) (u32LEBytes (UInt32.ofBitVec words[i])) := by
    refine ⟨by simpa [u32LEBytes] using hbound, fun k hk => ?_⟩
    have hk4 : k < 4 := by simpa [u32LEBytes] using hk
    have hidx : 4 * i + k < (wordsToLEBytes words).length := by omega
    have hg := hs.2 (4 * i + k) hidx
    have hadd : 4 * (wordOff + i) + k = 4 * wordOff + (4 * i + k) := by omega
    rw [hadd, hg]
    exact wordsToLEBytes_word_slice words i hi k hk4
  have hread := readU32LE_of_sliceAt hwordSlice
  rw [hread]

end CodeBuf

#trjitt_verify_axioms CodeBuf.sliceAt_mono
#trjitt_verify_axioms CodeBuf.sliceAt_emitBytes
#trjitt_verify_axioms CodeBuf.sliceAt_emitArm64Words
#trjitt_verify_axioms CodeBuf.sliceAt_patchU32LE_disjoint
#trjitt_verify_axioms CodeBuf.sliceAt_patchI32LE_disjoint
#trjitt_verify_axioms CodeBuf.readU32LE_patchU32LE_self
#trjitt_verify_axioms CodeBuf.readI32LE_patchI32LE_self
#trjitt_verify_axioms CodeBuf.sliceAt_to_bytesAt
#trjitt_verify_axioms CodeBuf.loadedX64_of_bytesAt
#trjitt_verify_axioms CodeBuf.sliceAt_to_programLoadedAt

/-! ## Part 2: Bitmask-Footprint Separation Frame Calculus (`Arm64Frame`, `X64Frame`) -/

section BitmaskAlgebra

/-- Bitmask with bit `i` set (`0 ≤ i < 31` for GPR `i`; `i = 31` for condition flags). -/
@[inline] def regBit (i : Nat) : UInt32 := (1 : UInt32) <<< i.toUInt32

/-- Bit 31 in `regMod` indicates condition flags (ARMv8-A NZCV / x86-64 RFLAGS) may be modified. -/
abbrev flagsBit : UInt32 := (1 : UInt32) <<< 31

/-- Bit 16 in an x86-64 `regMod` indicates the vector and opmask registers (`cpu.vec`:
    `ZMM0..31`, whose low parts are the `XMM`/`YMM` registers, `k0..7`, `MXCSR`) may be modified.
    The x86-64 GPRs use bits `0..15`. -/
abbrev vecBit : UInt32 := (1 : UInt32) <<< 16

/-- Disjoint memory-zone bitmask tags (`zoneMod : UInt8`).
    Code memory is NEVER modified (tag `0`). -/
abbrev zonePure      : UInt8 := 0
abbrev zoneCode      : UInt8 := 0
abbrev zoneCtx       : UInt8 := 1
abbrev zoneHostStack : UInt8 := 2
abbrev zoneGuestData : UInt8 := 4
abbrev zoneOther     : UInt8 := 0x80
abbrev zoneAll       : UInt8 := 0xFF

/-- ARMv8-A guest register mask: `sbpfGpr 0 .. sbpfGpr 10` = `x1 .. x11` (`0x00000FFE`). -/
abbrev arm64GuestRegsMask : UInt32 := 0x00000FFE

/-- ARMv8-A scratch pair `xTmp1` (`x13`), `xTmp2` (`x14`). -/
abbrev arm64Tmp12Mask : UInt32 := regBit 13 ||| regBit 14

/-- ARMv8-A full scratch triple `xTmp1..xTmp3` (`x13..x15`). -/
abbrev arm64Tmp123Mask : UInt32 := regBit 13 ||| regBit 14 ||| regBit 15

/-- Zen 5 x86-64 guest register mask: `rbx(3), rsi(6), rdi(7), r8(8)..r14(14)` (`0x00007FC8`; `rbp = xFrameTop`). -/
abbrev x64GuestRegsMask : UInt32 := 0x00007FC8

/-- x86-64 scratch triple: `rax(0), rcx(1), rdx(2)` (`0x00000007`). -/
abbrev x64ScratchMask : UInt32 := regBit 0 ||| regBit 1 ||| regBit 2

theorem u32_and_eq_zero_iff (a b : UInt32) :
    ((a &&& b) == 0) = true ↔ a.toBitVec &&& b.toBitVec = 0#32 := by
  trjitt_bv_arith

theorem u8_and_eq_zero_iff (a b : UInt8) :
    ((a &&& b) == 0) = true ↔ a.toBitVec &&& b.toBitVec = 0#8 := by
  trjitt_bv_arith

theorem u32_and_or_eq_zero_left {a b m : UInt32} (h : (((a ||| b) &&& m) == 0) = true) :
    ((a &&& m) == 0) = true := by
  rw [u32_and_eq_zero_iff] at h ⊢
  rw [UInt32.toBitVec_or] at h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbi := congrArg (fun x => x.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hbi ⊢
  cases ha : a.toBitVec.getLsbD i <;> cases hb : b.toBitVec.getLsbD i <;> cases hm : m.toBitVec.getLsbD i <;>
    simp [ha, hb, hm] at hbi ⊢

theorem u32_and_or_eq_zero_right {a b m : UInt32} (h : (((a ||| b) &&& m) == 0) = true) :
    ((b &&& m) == 0) = true := by
  rw [u32_and_eq_zero_iff] at h ⊢
  rw [UInt32.toBitVec_or] at h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbi := congrArg (fun x => x.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hbi ⊢
  cases ha : a.toBitVec.getLsbD i <;> cases hb : b.toBitVec.getLsbD i <;> cases hm : m.toBitVec.getLsbD i <;>
    simp [ha, hb, hm] at hbi ⊢

theorem u8_and_or_eq_zero_left {a b m : UInt8} (h : (((a ||| b) &&& m) == 0) = true) :
    ((a &&& m) == 0) = true := by
  rw [u8_and_eq_zero_iff] at h ⊢
  rw [UInt8.toBitVec_or] at h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbi := congrArg (fun x => x.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hbi ⊢
  cases ha : a.toBitVec.getLsbD i <;> cases hb : b.toBitVec.getLsbD i <;> cases hm : m.toBitVec.getLsbD i <;>
    simp [ha, hb, hm] at hbi ⊢

theorem u8_and_or_eq_zero_right {a b m : UInt8} (h : (((a ||| b) &&& m) == 0) = true) :
    ((b &&& m) == 0) = true := by
  rw [u8_and_eq_zero_iff] at h ⊢
  rw [UInt8.toBitVec_or] at h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbi := congrArg (fun x => x.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hbi ⊢
  cases ha : a.toBitVec.getLsbD i <;> cases hb : b.toBitVec.getLsbD i <;> cases hm : m.toBitVec.getLsbD i <;>
    simp [ha, hb, hm] at hbi ⊢

private theorem regBit_getLsbD {b i : Nat} (hb : b < 32) :
    (regBit b).toBitVec.getLsbD i = decide (i = b) := by
  unfold regBit
  have htoNat : b.toUInt32.toNat = b := by
    simp only [Nat.toUInt32, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  rw [Trjitt.Tactics.u32_toBitVec_shiftLeft_lt (1 : UInt32) b.toUInt32 (by omega), htoNat]
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hi32 : i < 32
  · by_cases hlt : i < b
    · have hne : i ≠ b := by omega
      simp [hi32, hlt, hne]
    · by_cases heq : i = b
      · subst heq
        simp [hi32]
      · simp [hi32, hlt, heq]; omega
  · have hne : i ≠ b := by omega
    simp [hi32, hne]

/-- Core register bitmask disjointness theorem: if `dep` and `mod_` share no bits and bit `b`
    is set in `dep`, then bit `b` is clear in `mod_`. -/
theorem u32_disj_regBit {dep mod_ : UInt32} {b : Nat} (hb : b < 32)
    (hdisj : ((dep &&& mod_) == 0) = true)
    (hin : ((dep &&& regBit b) != 0) = true) :
    ((mod_ &&& regBit b) == 0) = true := by
  rw [u32_and_eq_zero_iff] at hdisj ⊢
  have hne : dep.toBitVec &&& (regBit b).toBitVec ≠ 0#32 := by
    intro h0
    have hu : dep &&& regBit b = 0 := UInt32.toBitVec_inj.mp (by simpa [UInt32.toBitVec_and] using h0)
    simp [hu] at hin
  have hdep_true : dep.toBitVec.getLsbD b = true := by
    cases hdb : dep.toBitVec.getLsbD b with
    | true => rfl
    | false =>
      exfalso
      apply hne
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, regBit_getLsbD hb]
      by_cases hib : i = b
      · subst hib; simp [hdb]
      · simp [hib]
  have hmod_false : mod_.toBitVec.getLsbD b = false := by
    have hb0 := congrArg (fun x => x.getLsbD b) hdisj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hdep_true, Bool.true_and] at hb0
    exact hb0
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, regBit_getLsbD hb]
  by_cases hib : i = b
  · subst hib; simp [hmod_false]
  · simp [hib]

theorem u32_disj_flagsBit {dep mod_ : UInt32}
    (hdisj : ((dep &&& mod_) == 0) = true)
    (hin : ((dep &&& flagsBit) != 0) = true) :
    ((mod_ &&& flagsBit) == 0) = true :=
  u32_disj_regBit (b := 31) (by omega) hdisj hin

/-- Core memory-zone bitmask disjointness theorem: if `dep` and `mod_` are disjoint and
    zone `z` is a subset of `dep` (`z &&& dep == z`), then `mod_ &&& z == 0`. -/
theorem u8_disj_subset {dep mod_ z : UInt8}
    (hdisj : ((dep &&& mod_) == 0) = true)
    (hsub : ((z &&& dep) == z) = true) :
    ((mod_ &&& z) == 0) = true := by
  rw [u8_and_eq_zero_iff] at hdisj ⊢
  have hsubBv : z.toBitVec &&& dep.toBitVec = z.toBitVec := by
    have h := beq_iff_eq.mp hsub
    simpa [UInt8.toBitVec_and] using congrArg UInt8.toBitVec h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hd := congrArg (fun x => x.getLsbD i) hdisj
  have hs := congrArg (fun x => x.getLsbD i) hsubBv
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd hs ⊢
  cases h1 : dep.toBitVec.getLsbD i <;> cases h2 : mod_.toBitVec.getLsbD i <;> cases h3 : z.toBitVec.getLsbD i <;>
    simp [h1, h2, h3] at hd hs ⊢

theorem u32_and_subset_zero {m₁ m₂ mask : UInt32}
    (hsub : ((m₁ &&& m₂) == m₁) = true)
    (hzero : ((m₂ &&& mask) == 0) = true) :
    ((m₁ &&& mask) == 0) = true := by
  rw [u32_and_eq_zero_iff] at hzero ⊢
  have hsubBv : m₁.toBitVec &&& m₂.toBitVec = m₁.toBitVec := by
    have h := beq_iff_eq.mp hsub
    simpa [UInt32.toBitVec_and] using congrArg UInt32.toBitVec h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hz := congrArg (fun x => x.getLsbD i) hzero
  have hs := congrArg (fun x => x.getLsbD i) hsubBv
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hz hs ⊢
  cases h1 : m₁.toBitVec.getLsbD i <;> cases h2 : m₂.toBitVec.getLsbD i <;> cases h3 : mask.toBitVec.getLsbD i <;>
    simp [h1, h2, h3] at hz hs ⊢

theorem u8_and_subset_zero {z₁ z₂ mask : UInt8}
    (hsub : ((z₁ &&& z₂) == z₁) = true)
    (hzero : ((z₂ &&& mask) == 0) = true) :
    ((z₁ &&& mask) == 0) = true := by
  rw [u8_and_eq_zero_iff] at hzero ⊢
  have hsubBv : z₁.toBitVec &&& z₂.toBitVec = z₁.toBitVec := by
    have h := beq_iff_eq.mp hsub
    simpa [UInt8.toBitVec_and] using congrArg UInt8.toBitVec h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hz := congrArg (fun x => x.getLsbD i) hzero
  have hs := congrArg (fun x => x.getLsbD i) hsubBv
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hz hs ⊢
  cases h1 : z₁.toBitVec.getLsbD i <;> cases h2 : z₂.toBitVec.getLsbD i <;> cases h3 : mask.toBitVec.getLsbD i <;>
    simp [h1, h2, h3] at hz hs ⊢

theorem u8_or_eq_zero_left {z₁ z₂ : UInt8} (h : z₁ ||| z₂ = 0) : z₁ = 0 := by
  apply UInt8.toBitVec_inj.mp
  have hb : z₁.toBitVec ||| z₂.toBitVec = 0#8 := by
    simpa [UInt8.toBitVec_or] using congrArg UInt8.toBitVec h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' := congrArg (fun x => x.getLsbD i) hb
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi'
  simpa using hi'.1

theorem u8_or_eq_zero_right {z₁ z₂ : UInt8} (h : z₁ ||| z₂ = 0) : z₂ = 0 :=
  u8_or_eq_zero_left (z₁ := z₂) (z₂ := z₁) (by rw [UInt8.or_comm]; exact h)

theorem u8_subset_zero {z₁ : UInt8} (h : ((z₁ &&& 0) == z₁) = true) : z₁ = 0 := by
  have h' := beq_iff_eq.mp h
  rw [UInt8.and_zero] at h'
  exact h'.symm

theorem arm64GuestRegsMask_contains (i : Fin 11) :
    ((arm64GuestRegsMask &&& regBit (sbpfGpr i.val).toNat) != 0) = true := by
  revert i; decide

theorem arm64GuestRegsMask_contains_nat {i : Nat} (hi : i < 11) :
    ((arm64GuestRegsMask &&& regBit (sbpfGpr i).toNat) != 0) = true :=
  arm64GuestRegsMask_contains ⟨i, hi⟩

theorem x64GuestRegsMask_contains (i : Fin 10) :
    ((x64GuestRegsMask &&& regBit (Trjitt.Backend.X64IsaLemmas.hostReg i).val) != 0) = true := by
  revert i; decide

end BitmaskAlgebra

/-! ### 2.1 Memory-Zone Partition (`ZoneMap`) & `NativeArena` Mapping -/

section ZoneMaps

/-- Assigns every 64-bit host address to its disjoint memory zone tag
    (`0` = immutable code, `1` = `ctx`, `2` = `hostStack`, `4` = `guestData`, `0x80` = other). -/
abbrev ZoneMap := BitVec 64 → UInt8

/-- Conservative default zone map when no `NativeArena` is provided: every byte is tagged
    `zoneOther`, so any pure (`zoneMod = 0`) step preserves all memory unconditionally. -/
def defaultZoneMap : ZoneMap := fun _ => zoneOther

/-- Decidable membership of a 64-bit host address in a `HostSpan`. -/
@[inline] def spanContains (sp : HostSpan) (addr : BitVec 64) : Bool :=
  decide (sp.base.toNat ≤ addr.toNat ∧ addr.toNat < sp.base.toNat + sp.len)

/-- Canonical `ZoneMap` induced by a 7-span `NativeArena`. -/
def arenaZoneMap (a : NativeArena) : ZoneMap := fun addr =>
  if spanContains a.codeSpan addr then zoneCode
  else if spanContains a.ctxSpan addr then zoneCtx
  else if spanContains a.hostSpSpan addr then zoneHostStack
  else if spanContains a.rodataSpan addr || spanContains a.stackSpan addr ||
          spanContains a.heapSpan addr || spanContains a.inputSpan addr then zoneGuestData
  else zoneOther

private theorem spanContains_add {sp : HostSpan} (hcan : sp.canonicalLa48) {i : Nat} (hi : i < sp.len) :
    spanContains sp (sp.base + BitVec.ofNat 64 i) = true := by
  unfold HostSpan.canonicalLa48 la48UserLimit at hcan
  have hadd : (sp.base + BitVec.ofNat 64 i).toNat = sp.base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [spanContains, hadd, decide_eq_true_eq]
  omega

private theorem spanContains_false_of_disjoint {sp1 sp2 : HostSpan}
    (hcan1 : sp1.canonicalLa48) (hdisj : sp1.disjoint sp2)
    {i : Nat} (hi : i < sp1.len) :
    spanContains sp2 (sp1.base + BitVec.ofNat 64 i) = false := by
  unfold HostSpan.canonicalLa48 la48UserLimit at hcan1
  have hadd : (sp1.base + BitVec.ofNat 64 i).toNat = sp1.base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [spanContains, hadd, decide_eq_false_iff_not]
  rcases hdisj with h1 | h2 <;> omega

theorem arenaZoneMap_codeSpan {a : NativeArena} (hd : NativeArenaDisjoint a) {i : Nat} (hi : i < a.codeBytes) :
    arenaZoneMap a (a.codeBase + BitVec.ofNat 64 i) = zoneCode := by
  unfold arenaZoneMap
  have hc : spanContains a.codeSpan (a.codeBase + BitVec.ofNat 64 i) = true :=
    spanContains_add hd.code_canonical hi
  simp [hc]

theorem arenaZoneMap_ctxSpan {a : NativeArena} (hd : NativeArenaDisjoint a) {i : Nat} (hi : i < 2328) :
    arenaZoneMap a (a.ctxBase + BitVec.ofNat 64 i) = zoneCtx := by
  unfold arenaZoneMap
  have hdisj0 : a.ctxSpan.disjoint a.codeSpan :=
    hd.2 1 0 (by simp [NativeArena.allSpans_length]) (by simp [NativeArena.allSpans_length]) (by decide)
  have hnc : spanContains a.codeSpan (a.ctxBase + BitVec.ofNat 64 i) = false :=
    spanContains_false_of_disjoint hd.ctx_canonical hdisj0 hi
  have hc : spanContains a.ctxSpan (a.ctxBase + BitVec.ofNat 64 i) = true :=
    spanContains_add hd.ctx_canonical hi
  simp [hnc, hc]

theorem arenaZoneMap_hostSpSpan {a : NativeArena} (hd : NativeArenaDisjoint a) {i : Nat} (hi : i < a.spSize) :
    arenaZoneMap a (a.spBase + BitVec.ofNat 64 i) = zoneHostStack := by
  unfold arenaZoneMap
  have hdisj0 : a.hostSpSpan.disjoint a.codeSpan :=
    hd.2 2 0 (by simp [NativeArena.allSpans_length]) (by simp [NativeArena.allSpans_length]) (by decide)
  have hdisj1 : a.hostSpSpan.disjoint a.ctxSpan :=
    hd.2 2 1 (by simp [NativeArena.allSpans_length]) (by simp [NativeArena.allSpans_length]) (by decide)
  have hnc0 : spanContains a.codeSpan (a.spBase + BitVec.ofNat 64 i) = false :=
    spanContains_false_of_disjoint hd.hostSp_canonical hdisj0 hi
  have hnc1 : spanContains a.ctxSpan (a.spBase + BitVec.ofNat 64 i) = false :=
    spanContains_false_of_disjoint hd.hostSp_canonical hdisj1 hi
  have hc : spanContains a.hostSpSpan (a.spBase + BitVec.ofNat 64 i) = true :=
    spanContains_add hd.hostSp_canonical hi
  simp [hnc0, hnc1, hc]

theorem arenaZoneMap_regionSpan {a : NativeArena} (hd : NativeArenaDisjoint a) (rid : MemRegionId)
    {i : Nat} (hi : i < a.regionLen rid) :
    arenaZoneMap a (a.regionPtr rid + BitVec.ofNat 64 i) = zoneGuestData := by
  unfold arenaZoneMap
  have hcanR := hd.region_canonical rid
  have hidx : a.regionSpan rid = a.allSpans[(regionSpanIdx rid).val]'(by simp [NativeArena.allSpans_length]) :=
    a.regionSpan_eq_allSpans rid
  have hdisj0 : (a.regionSpan rid).disjoint a.codeSpan := by
    rw [hidx]; exact hd.2 (regionSpanIdx rid).val 0 (by simp [NativeArena.allSpans_length])
      (by simp [NativeArena.allSpans_length]) (by cases rid <;> decide)
  have hdisj1 : (a.regionSpan rid).disjoint a.ctxSpan := hd.region_disjoint_ctx rid
  have hdisj2 : (a.regionSpan rid).disjoint a.hostSpSpan := by
    rw [hidx]; exact hd.2 (regionSpanIdx rid).val 2 (by simp [NativeArena.allSpans_length])
      (by simp [NativeArena.allSpans_length]) (by cases rid <;> decide)
  have hnc0 : spanContains a.codeSpan (a.regionPtr rid + BitVec.ofNat 64 i) = false :=
    spanContains_false_of_disjoint hcanR hdisj0 hi
  have hnc1 : spanContains a.ctxSpan (a.regionPtr rid + BitVec.ofNat 64 i) = false :=
    spanContains_false_of_disjoint hcanR hdisj1 hi
  have hnc2 : spanContains a.hostSpSpan (a.regionPtr rid + BitVec.ofNat 64 i) = false :=
    spanContains_false_of_disjoint hcanR hdisj2 hi
  have hcr : spanContains (a.regionSpan rid) (a.regionPtr rid + BitVec.ofNat 64 i) = true :=
    spanContains_add hcanR hi
  cases rid <;> simp [NativeArena.regionSpan, NativeArena.regionPtr, NativeArena.regionLen] at hcr hnc0 hnc1 hnc2 ⊢ <;>
    simp [hnc0, hnc1, hnc2, hcr, NativeArena.rodataSpan, NativeArena.stackSpan, NativeArena.heapSpan, NativeArena.inputSpan]

end ZoneMaps

/-! ### 2.2 ARMv8-A Bitmask-Footprint Frame Calculus (`Arm64Frame`, `Arm64StepSpec`) -/

section Arm64FrameCalculus

/-- Bitmask-indexed frame relation on `ArmState`:
    - `ERR = .None`, `program` unchanged, `SP` (`X31`) preserved unconditionally.
    - Every GPR `r` with `(regMod &&& regBit r.toNat) == 0` is preserved.
    - If `(regMod &&& flagsBit) == 0`, all 4 NZCV flags are preserved.
    - Every memory byte at `addr` with `(zoneMod &&& zones addr) == 0` is preserved. -/
structure Arm64Frame (zones : ZoneMap) (regMod : UInt32) (zoneMod : UInt8)
    (s s' : ArmState) : Prop where
  err   : r .ERR s' = .None
  prog  : s'.program = s.program
  sp    : r (.GPR 31#5) s' = r (.GPR 31#5) s
  gpr   : ∀ reg : BitVec 5, ((regMod &&& regBit reg.toNat) == 0) = true →
            r (.GPR reg) s' = r (.GPR reg) s
  flags : ((regMod &&& flagsBit) == 0) = true →
            read_flag .N s' = read_flag .N s ∧
            read_flag .Z s' = read_flag .Z s ∧
            read_flag .C s' = read_flag .C s ∧
            read_flag .V s' = read_flag .V s
  mem   : ∀ addr : BitVec 64, ((zoneMod &&& zones addr) == 0) = true →
            s'.mem addr = s.mem addr

theorem Arm64Frame.refl (zones : ZoneMap) (s : ArmState) (herr : r .ERR s = .None) :
    Arm64Frame zones 0 0 s s :=
  ⟨herr, rfl, rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- Transitive composition of ARMv8-A frames accumulates register and zone footprints via bitwise OR. -/
theorem Arm64Frame.trans {zones : ZoneMap} {m₁ m₂ : UInt32} {z₁ z₂ : UInt8} {s s₁ s₂ : ArmState}
    (h₁ : Arm64Frame zones m₁ z₁ s s₁) (h₂ : Arm64Frame zones m₂ z₂ s₁ s₂) :
    Arm64Frame zones (m₁ ||| m₂) (z₁ ||| z₂) s s₂ where
  err   := h₂.err
  prog  := h₂.prog.trans h₁.prog
  sp    := h₂.sp.trans h₁.sp
  gpr   := fun reg h0 =>
    (h₂.gpr reg (u32_and_or_eq_zero_right h0)).trans (h₁.gpr reg (u32_and_or_eq_zero_left h0))
  flags := fun h0 => by
    have ⟨hn1, hz1, hc1, hv1⟩ := h₁.flags (u32_and_or_eq_zero_left h0)
    have ⟨hn2, hz2, hc2, hv2⟩ := h₂.flags (u32_and_or_eq_zero_right h0)
    exact ⟨hn2.trans hn1, hz2.trans hz1, hc2.trans hc1, hv2.trans hv1⟩
  mem   := fun addr h0 =>
    (h₂.mem addr (u8_and_or_eq_zero_right h0)).trans (h₁.mem addr (u8_and_or_eq_zero_left h0))

/-- Monotone widening of a frame's register/zone footprint (`m₁ ⊆ m₂`, `z₁ ⊆ z₂`). -/
theorem Arm64Frame.weaken {zones : ZoneMap} {m₁ m₂ : UInt32} {z₁ z₂ : UInt8} {s s' : ArmState}
    (h : Arm64Frame zones m₁ z₁ s s')
    (hm : ((m₁ &&& m₂) == m₁) = true) (hz : ((z₁ &&& z₂) == z₁) = true) :
    Arm64Frame zones m₂ z₂ s s' where
  err   := h.err
  prog  := h.prog
  sp    := h.sp
  gpr   := fun reg h0 => h.gpr reg (u32_and_subset_zero hm h0)
  flags := fun h0 => h.flags (u32_and_subset_zero hm h0)
  mem   := fun addr h0 => h.mem addr (u8_and_subset_zero hz h0)

/-- Any pure (`zoneMod = 0`) `Arm64Frame` preserves ALL of `s.mem` unconditionally. -/
theorem Arm64Frame.mem_eq_of_pure {zones : ZoneMap} {regMod : UInt32} {s s' : ArmState}
    (h : Arm64Frame zones regMod 0 s s') : s'.mem = s.mem := by
  funext addr
  exact h.mem addr (by simp)

theorem Arm64Frame.of_branchFrame {zones : ZoneMap} {s s' : ArmState} {pc' : BitVec 64}
    (h : BranchFrame s s' pc') :
    Arm64Frame zones (arm64Tmp12Mask ||| flagsBit) 0 s s' where
  err   := h.err
  prog  := h.prog
  sp    := h.gpr 31#5 (by decide) (by decide)
  gpr   := fun reg h0 => by
    have h1 : reg ≠ xTmp1 := by
      intro heq; subst heq; exact absurd h0 (by decide)
    have h2 : reg ≠ xTmp2 := by
      intro heq; subst heq; exact absurd h0 (by decide)
    exact h.gpr reg h1 h2
  flags := fun h0 => absurd h0 (by decide)
  mem   := fun addr _ => congrFun h.mem addr

theorem Arm64Frame.of_gprPcFrame {zones : ZoneMap} {s s' : ArmState} {pc' : BitVec 64}
    (h : GprPcFrame s s' pc') :
    Arm64Frame zones flagsBit 0 s s' where
  err   := h.err
  prog  := h.prog
  sp    := h.gpr 31#5
  gpr   := fun reg _ => h.gpr reg
  flags := fun h0 => absurd h0 (by decide)
  mem   := fun addr _ => congrFun h.mem addr

theorem Arm64Frame.of_w_pc (zones : ZoneMap) {s : ArmState} (pc' : BitVec 64)
    (herr : r .ERR s = .None) :
    Arm64Frame zones 0 0 s (w .PC pc' s) where
  err   := by rw [r_of_w_different (by decide)]; exact herr
  prog  := w_program
  sp    := r_of_w_different (by decide)
  gpr   := fun _ _ => r_of_w_different (fun h => StateField.noConfusion h)
  flags := fun _ =>
    ⟨r_of_w_different (by decide), r_of_w_different (by decide),
     r_of_w_different (by decide), r_of_w_different (by decide)⟩
  mem   := fun addr _ => by rw [ArmState.mem_w_eq_mem]

theorem Arm64Frame.of_w_gpr (zones : ZoneMap) {s : ArmState} (rd : BitVec 5) (h_rd : rd ≠ 31#5)
    (v : BitVec 64) (herr : r .ERR s = .None) :
    Arm64Frame zones (regBit rd.toNat) 0 s (w (.GPR rd) v s) where
  err   := by rw [r_of_w_different (fun h => StateField.noConfusion h)]; exact herr
  prog  := w_program
  sp    := r_of_w_different (fun h => h_rd (StateField.GPR.inj h).symm)
  gpr   := fun reg h0 => by
    have hne : reg ≠ rd := by
      intro heq; subst heq
      have hlt : reg.toNat < 32 := reg.isLt
      have hnz : ((regBit reg.toNat &&& regBit reg.toNat) == 0) = false := by
        rw [beq_eq_false_iff_ne]
        intro hzero
        have hb := congrArg (fun x : UInt32 => x.toBitVec.getLsbD reg.toNat) hzero
        simp [regBit_getLsbD hlt] at hb
      rw [hnz] at h0; cases h0
    exact r_of_w_different (fun h => hne (StateField.GPR.inj h))
  flags := fun _ =>
    ⟨r_of_w_different (fun h => StateField.noConfusion h),
     r_of_w_different (fun h => StateField.noConfusion h),
     r_of_w_different (fun h => StateField.noConfusion h),
     r_of_w_different (fun h => StateField.noConfusion h)⟩
  mem   := fun addr _ => by rw [ArmState.mem_w_eq_mem]

theorem Arm64Frame.of_write_pstate (zones : ZoneMap) {s : ArmState} (ps : PState)
    (herr : r .ERR s = .None) :
    Arm64Frame zones flagsBit 0 s (write_pstate ps s) where
  err   := by rw [r_err_write_pstate]; exact herr
  prog  := by simp [write_pstate, w_program]
  sp    := r_gpr_write_pstate 31#5 ps s
  gpr   := fun reg _ => r_gpr_write_pstate reg ps s
  flags := fun h0 => absurd h0 (by decide)
  mem   := fun addr _ => by simp [write_pstate, ArmState.mem_w_eq_mem]

/-- Predicate footprint declaration on `ArmState`: `P` depends ONLY on `ERR`, `program`, `SP`,
    registers whose bit is set in `depRegs`, flags if `flagsBit` is set in `depRegs`, and
    memory addresses whose zone tag lies inside `depZones`. -/
def Arm64DependsOnly (zones : ZoneMap) (P : ArmState → Prop)
    (depRegs : UInt32) (depZones : UInt8) : Prop :=
  ∀ s s' : ArmState,
    r .ERR s' = r .ERR s →
    s'.program = s.program →
    r (.GPR 31#5) s' = r (.GPR 31#5) s →
    (∀ reg : BitVec 5, reg ≠ 31#5 → ((depRegs &&& regBit reg.toNat) != 0) = true →
      r (.GPR reg) s' = r (.GPR reg) s) →
    (((depRegs &&& flagsBit) != 0) = true →
      read_flag .N s' = read_flag .N s ∧
      read_flag .Z s' = read_flag .Z s ∧
      read_flag .C s' = read_flag .C s ∧
      read_flag .V s' = read_flag .V s) →
    (∀ addr : BitVec 64, ((zones addr &&& depZones) == zones addr) = true →
      s'.mem addr = s.mem addr) →
    P s → P s'

/-- **1-Line Footprint Frame Preservation (`Arm64Frame.preserve`):**
    Any predicate `P` satisfying `Arm64DependsOnly zones P depRegs depZones` transfers
    across `Arm64Frame zones regMod zoneMod s s'` whenever `depRegs` is disjoint from `regMod`
    and `depZones` is disjoint from `zoneMod`! -/
theorem Arm64Frame.preserve {zones : ZoneMap} {regMod depRegs : UInt32} {zoneMod depZones : UInt8}
    {P : ArmState → Prop} {s s' : ArmState}
    (hf : Arm64Frame zones regMod zoneMod s s')
    (herr : r .ERR s = .None)
    (hdep : Arm64DependsOnly zones P depRegs depZones)
    (hdisjR : ((depRegs &&& regMod) == 0) = true)
    (hdisjZ : ((depZones &&& zoneMod) == 0) = true)
    (hp : P s) : P s' :=
  hdep s s' (hf.err.trans herr.symm) hf.prog hf.sp
    (fun reg _ hin => hf.gpr reg (u32_disj_regBit reg.isLt hdisjR hin))
    (fun hin => hf.flags (u32_disj_flagsBit hdisjR hin))
    (fun addr hsub => hf.mem addr (u8_disj_subset hdisjZ hsub))
    hp

theorem Arm64DependsOnly.and {zones : ZoneMap} {P Q : ArmState → Prop}
    {rP rQ : UInt32} {zP zQ : UInt8}
    (hP : Arm64DependsOnly zones P rP zP) (hQ : Arm64DependsOnly zones Q rQ zQ) :
    Arm64DependsOnly zones (fun s => P s ∧ Q s) (rP ||| rQ) (zP ||| zQ) := by
  intro s s' herr hprog hsp hgpr hflg hmem ⟨hp, hq⟩
  have hbitOrL : ∀ (a b c : UInt32), ((a &&& c) != 0) = true → (((a ||| b) &&& c) != 0) = true := by
    intro a b c h
    rw [bne_iff_ne] at h ⊢
    intro h0
    have hl := u32_and_or_eq_zero_left (a := a) (b := b) (m := c) (beq_iff_eq.mpr h0)
    exact h (beq_iff_eq.mp hl)
  have hbitOrR : ∀ (a b c : UInt32), ((b &&& c) != 0) = true → (((a ||| b) &&& c) != 0) = true := by
    intro a b c h
    rw [bne_iff_ne] at h ⊢
    intro h0
    have hr := u32_and_or_eq_zero_right (a := a) (b := b) (m := c) (beq_iff_eq.mpr h0)
    exact h (beq_iff_eq.mp hr)
  have hzOrL : ∀ (z a b : UInt8), ((z &&& a) == z) = true → ((z &&& (a ||| b)) == z) = true := by
    intro z a b h
    rw [beq_iff_eq] at h ⊢
    apply UInt8.toBitVec_inj.mp
    have hb := congrArg UInt8.toBitVec h
    simp only [UInt8.toBitVec_and, UInt8.toBitVec_or] at hb ⊢
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi' := congrArg (fun x => x.getLsbD i) hb
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at hi' ⊢
    cases h1 : z.toBitVec.getLsbD i <;> cases h2 : a.toBitVec.getLsbD i <;> cases h3 : b.toBitVec.getLsbD i <;>
      simp [h1, h2] at hi' ⊢
  have hzOrR : ∀ (z a b : UInt8), ((z &&& b) == z) = true → ((z &&& (a ||| b)) == z) = true := by
    intro z a b h
    rw [beq_iff_eq] at h ⊢
    apply UInt8.toBitVec_inj.mp
    have hb := congrArg UInt8.toBitVec h
    simp only [UInt8.toBitVec_and, UInt8.toBitVec_or] at hb ⊢
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi' := congrArg (fun x => x.getLsbD i) hb
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at hi' ⊢
    cases h1 : z.toBitVec.getLsbD i <;> cases h2 : a.toBitVec.getLsbD i <;> cases h3 : b.toBitVec.getLsbD i <;>
      simp [h1, h3] at hi' ⊢
  exact ⟨hP s s' herr hprog hsp (fun reg hne hin => hgpr reg hne (hbitOrL _ _ _ hin))
            (fun hin => hflg (hbitOrL _ _ _ hin)) (fun addr hsub => hmem addr (hzOrL _ _ _ hsub)) hp,
         hQ s s' herr hprog hsp (fun reg hne hin => hgpr reg hne (hbitOrR _ _ _ hin))
            (fun hin => hflg (hbitOrR _ _ _ hin)) (fun addr hsub => hmem addr (hzOrR _ _ _ hsub)) hq⟩

/-! #### Standard `Arm64DependsOnly` Instances for Compiler Predicates -/

theorem arm64DependsOnly_regRel (zones : ZoneMap) (vm : Sbpf.VmState) :
    Arm64DependsOnly zones (Arm64RegRel vm) arm64GuestRegsMask 0 := by
  intro s s' herr _ _ hgpr _ _ ⟨hsErr, hsz, hregs⟩
  refine ⟨herr.trans hsErr, hsz, fun i => ?_⟩
  have hne : sbpfGpr i.val ≠ 31#5 := sbpfGpr_ne_31 i.isLt
  rw [hgpr (sbpfGpr i.val) hne (arm64GuestRegsMask_contains i)]
  exact hregs i

theorem arm64DependsOnly_programLoadedAt (zones : ZoneMap) (base : BitVec 64)
    (words : List (BitVec 32)) :
    Arm64DependsOnly zones (fun s => ProgramLoadedAt s base words) 0 0 :=
  fun _ _ _ hprog _ _ _ _ hp => hp.of_program_eq hprog

theorem arm64DependsOnly_gpr (zones : ZoneMap) (reg : BitVec 5) (v : BitVec 64) :
    Arm64DependsOnly zones (fun s => r (.GPR reg) s = v)
      (if reg == 31#5 then 0 else regBit reg.toNat) 0 := by
  intro s s' _ _ hsp hgpr _ _ hv
  by_cases h31 : reg = 31#5
  · subst h31; exact hsp.trans hv
  · have hne : (reg == 31#5) = false := beq_eq_false_iff_ne.mpr h31
    have hin : (((if reg == 31#5 then 0 else regBit reg.toNat) &&& regBit reg.toNat) != 0) = true := by
      simp only [hne, Bool.false_eq_true, ↓reduceIte, bne_iff_ne]
      intro h0
      have hb := congrArg (fun x : UInt32 => x.toBitVec.getLsbD reg.toNat) h0
      simp [regBit_getLsbD reg.isLt] at hb
    exact (hgpr reg h31 hin).trans hv

theorem arm64DependsOnly_guestMemMapped {arena : NativeArena} (hd : NativeArenaDisjoint arena)
    (m : Sbpf.GuestMem) :
    Arm64DependsOnly (arenaZoneMap arena) (GuestMemMapped arena m) 0 zoneGuestData := by
  intro s s' _ _ _ _ _ hmem hm
  have hsync : ∀ (rid : MemRegionId) (reg : Sbpf.MemRegion),
      reg.data.size = arena.regionLen rid →
      RegionBytesSynced (arena.regionPtr rid) reg s →
      RegionBytesSynced (arena.regionPtr rid) reg s' := by
    intro rid reg hsz hreg i hi
    have hzi : arenaZoneMap arena (arena.regionPtr rid + BitVec.ofNat 64 i) = zoneGuestData :=
      arenaZoneMap_regionSpan hd rid (hsz ▸ hi)
    rw [hmem _ (by rw [hzi]; decide)]
    exact hreg i hi
  obtain ⟨hroS, hroW, hroB, hstS, hstW, hstB, hhpS, hhpW, hhpB, hinS, hinW, hinB⟩ := hm
  exact ⟨hroS, hroW, hsync .rodata m.rodata hroS hroB,
         hstS, hstW, hsync .stack  m.stack  hstS hstB,
         hhpS, hhpW, hsync .heap   m.heap   hhpS hhpB,
         hinS, hinW, hsync .input  m.input  hinS hinB⟩

private theorem read_mem_bytes_eq_of_mem_eq_slice {s s' : ArmState} {base : BitVec 64} {n : Nat}
    (hn : n ≤ 2 ^ 64)
    (h : ∀ k, k < n → s'.mem (base + BitVec.ofNat 64 k) = s.mem (base + BitVec.ofNat 64 k)) :
    read_mem_bytes n base s' = read_mem_bytes n base s := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.State.read_mem_bytes_eq_mem_read_bytes,
      Memory.getLsbD_read_bytes (by omega), Memory.getLsbD_read_bytes (by omega)]
  by_cases hlt : j < n * 8
  · rw [decide_eq_true hlt, Bool.true_and, Bool.true_and, h (j / 8) (by omega)]
  · simp [hlt]

private theorem ctx_read8_eq {arena : NativeArena} (hd : NativeArenaDisjoint arena)
    {s s' : ArmState} {off : Nat} (hoff : off + 8 ≤ 280)
    (hmem : ∀ addr : BitVec 64, ((arenaZoneMap arena addr &&& zoneCtx) == arenaZoneMap arena addr) = true →
      s'.mem addr = s.mem addr) :
    read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 off) s' =
      read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 off) s := by
  apply read_mem_bytes_eq_of_mem_eq_slice (by omega)
  intro k hk
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply hmem
  rw [arenaZoneMap_ctxSpan hd (by omega)]
  decide

theorem arm64DependsOnly_ctxMetadataLoaded {arena : NativeArena} (hd : NativeArenaDisjoint arena) :
    Arm64DependsOnly (arenaZoneMap arena) (CtxMetadataLoaded arena) (regBit 0) zoneCtx := by
  intro s s' _ _ _ hgpr _ hmem ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨(hgpr 0#5 (by decide) (by decide)).trans h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (ctx_read8_eq hd (off := 104) (by omega) hmem).trans h1
  · exact (ctx_read8_eq hd (off := 112) (by omega) hmem).trans h2
  · exact (ctx_read8_eq hd (off := 120) (by omega) hmem).trans h3
  · exact (ctx_read8_eq hd (off := 128) (by omega) hmem).trans h4
  · exact (ctx_read8_eq hd (off := 136) (by omega) hmem).trans h5
  · exact (ctx_read8_eq hd (off := 144) (by omega) hmem).trans h6
  · exact (ctx_read8_eq hd (off := 152) (by omega) hmem).trans h7
  · exact (ctx_read8_eq hd (off := 160) (by omega) hmem).trans h8

theorem arm64DependsOnly_ctxWriteLensLoaded {arena : NativeArena} (hd : NativeArenaDisjoint arena) :
    Arm64DependsOnly (arenaZoneMap arena) (CtxWriteLensLoaded arena) 0 zoneCtx := by
  intro s s' _ _ _ _ _ hmem ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (ctx_read8_eq hd (off := 200) (by omega) hmem).trans h1
  · exact (ctx_read8_eq hd (off := 208) (by omega) hmem).trans h2
  · exact (ctx_read8_eq hd (off := 216) (by omega) hmem).trans h3
  · exact (ctx_read8_eq hd (off := 224) (by omega) hmem).trans h4
  · exact (ctx_read8_eq hd (off := 232) (by omega) hmem).trans h5
  · exact (ctx_read8_eq hd (off := 240) (by omega) hmem).trans h6

/-- Direct pure-frame (`zoneMod = 0`) preservation of `GuestMemMapped` (needs no `NativeArenaDisjoint`). -/
theorem Arm64Frame.preserve_guestMemMapped_pure {zones : ZoneMap} {regMod : UInt32}
    {arena : NativeArena} {m : Sbpf.GuestMem} {s s' : ArmState}
    (hf : Arm64Frame zones regMod 0 s s') (hm : GuestMemMapped arena m s) :
    GuestMemMapped arena m s' := by
  have hmeq : s'.mem = s.mem := hf.mem_eq_of_pure
  obtain ⟨hroS, hroW, hroB, hstS, hstW, hstB, hhpS, hhpW, hhpB, hinS, hinW, hinB⟩ := hm
  exact ⟨hroS, hroW, fun i hi => by rw [hmeq]; exact hroB i hi,
         hstS, hstW, fun i hi => by rw [hmeq]; exact hstB i hi,
         hhpS, hhpW, fun i hi => by rw [hmeq]; exact hhpB i hi,
         hinS, hinW, fun i hi => by rw [hmeq]; exact hinB i hi⟩

/-- Direct pure-frame (`zoneMod = 0`) preservation of `CtxMetadataLoaded` (needs no `NativeArenaDisjoint`). -/
theorem Arm64Frame.preserve_ctxMetadataLoaded_pure {zones : ZoneMap} {regMod : UInt32}
    {arena : NativeArena} {s s' : ArmState}
    (hf : Arm64Frame zones regMod 0 s s')
    (h0 : ((regMod &&& regBit 0) == 0) = true)
    (hc : CtxMetadataLoaded arena s) :
    CtxMetadataLoaded arena s' := by
  have hmeq : s'.mem = s.mem := hf.mem_eq_of_pure
  have hrm : ∀ a, read_mem_bytes 8 a s' = read_mem_bytes 8 a s := fun a =>
    read_mem_bytes_eq_of_mem_eq_slice (by omega) (fun k _ => congrFun hmeq _)
  obtain ⟨hx0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
  exact ⟨(hf.gpr 0#5 h0).trans hx0,
         (hrm _).trans h1, (hrm _).trans h2, (hrm _).trans h3, (hrm _).trans h4,
         (hrm _).trans h5, (hrm _).trans h6, (hrm _).trans h7, (hrm _).trans h8⟩

/-- Direct preservation of `Arm64RegRel` across any `Arm64Frame` disjoint from `arm64GuestRegsMask`. -/
theorem Arm64Frame.preserve_regRel {zones : ZoneMap} {regMod : UInt32} {zoneMod : UInt8}
    {vm : Sbpf.VmState} {s s' : ArmState}
    (hf : Arm64Frame zones regMod zoneMod s s')
    (hdisj : ((arm64GuestRegsMask &&& regMod) == 0) = true)
    (hrel : Arm64RegRel vm s) :
    Arm64RegRel vm s' :=
  hf.preserve hrel.1 (arm64DependsOnly_regRel zones vm) hdisj (by simp) hrel

/-- Direct preservation of `ProgramLoadedAt` across any `Arm64Frame`. -/
theorem Arm64Frame.preserve_programLoadedAt {zones : ZoneMap} {regMod : UInt32} {zoneMod : UInt8}
    {base : BitVec 64} {words : List (BitVec 32)} {s s' : ArmState}
    (hf : Arm64Frame zones regMod zoneMod s s') (hp : ProgramLoadedAt s base words) :
    ProgramLoadedAt s' base words :=
  hp.of_program_eq hf.prog

/-- Composable symbolic stepping specification over any `Arm64NativeStepper stepFn`,
    indexed by step count `steps`, register footprint `regMod`, and memory-zone footprint `zoneMod`. -/
structure Arm64StepSpec (stepFn : ArmState → ArmState) (zones : ZoneMap)
    (steps : Nat) (regMod : UInt32) (zoneMod : UInt8)
    (Pre : ArmState → Prop) (Post : ArmState → ArmState → Prop) : Prop where
  sound : ∀ s : ArmState, r .ERR s = .None → Pre s →
    Arm64Frame zones regMod zoneMod s (runSteps stepFn steps s) ∧
    Post s (runSteps stepFn steps s)

namespace Arm64StepSpec

/-- Zero-step identity `Arm64StepSpec`. -/
theorem refl (stepFn : ArmState → ArmState) (zones : ZoneMap) (Pre : ArmState → Prop) :
    Arm64StepSpec stepFn zones 0 0 0 Pre (fun s s' => s' = s) :=
  ⟨fun s herr _ => ⟨Arm64Frame.refl zones s herr, rfl⟩⟩

/-- **Sequential Composition (`Arm64StepSpec.seq`):**
    Composes `spec₁` `(k₁, m₁, z₁)` followed by `spec₂` `(k₂, m₂, z₂)` into
    `(k₁ + k₂, m₁ ||| m₂, z₁ ||| z₂)`! -/
theorem seq {stepFn : ArmState → ArmState} {zones : ZoneMap}
    {k₁ k₂ : Nat} {m₁ m₂ : UInt32} {z₁ z₂ : UInt8}
    {Pre₁ Pre₂ : ArmState → Prop} {Post₁ Post₂ Post : ArmState → ArmState → Prop}
    (spec₁ : Arm64StepSpec stepFn zones k₁ m₁ z₁ Pre₁ Post₁)
    (spec₂ : Arm64StepSpec stepFn zones k₂ m₂ z₂ Pre₂ Post₂)
    (hlink : ∀ s s₁, r .ERR s = .None → Pre₁ s → Arm64Frame zones m₁ z₁ s s₁ → Post₁ s s₁ → Pre₂ s₁)
    (hpost : ∀ s s₁ s₂, r .ERR s = .None → Pre₁ s →
      Arm64Frame zones m₁ z₁ s s₁ → Post₁ s s₁ →
      Arm64Frame zones m₂ z₂ s₁ s₂ → Post₂ s₁ s₂ → Post s s₂) :
    Arm64StepSpec stepFn zones (k₁ + k₂) (m₁ ||| m₂) (z₁ ||| z₂) Pre₁ Post where
  sound := fun s herr hpre => by
    obtain ⟨hf₁, hp₁⟩ := spec₁.sound s herr hpre
    have hpre₂ : Pre₂ (runSteps stepFn k₁ s) := hlink s _ herr hpre hf₁ hp₁
    obtain ⟨hf₂, hp₂⟩ := spec₂.sound (runSteps stepFn k₁ s) hf₁.err hpre₂
    rw [runSteps_add]
    exact ⟨hf₁.trans hf₂, hpost s _ _ herr hpre hf₁ hp₁ hf₂ hp₂⟩

/-- **1-Line Footprint Frame Rule (`Arm64StepSpec.frame`):**
    Transfers any predicate `P` satisfying `Arm64DependsOnly zones P depRegs depZones` across
    `spec` whenever `depRegs &&& regMod == 0` and `depZones &&& zoneMod == 0`! -/
theorem frame {stepFn : ArmState → ArmState} {zones : ZoneMap}
    {k : Nat} {regMod depRegs : UInt32} {zoneMod depZones : UInt8}
    {Pre P : ArmState → Prop} {Post : ArmState → ArmState → Prop}
    (spec : Arm64StepSpec stepFn zones k regMod zoneMod Pre Post)
    (hdep : Arm64DependsOnly zones P depRegs depZones)
    (hdisjR : ((depRegs &&& regMod) == 0) = true := by decide)
    (hdisjZ : ((depZones &&& zoneMod) == 0) = true := by decide) :
    Arm64StepSpec stepFn zones k regMod zoneMod
      (fun s => Pre s ∧ P s) (fun s s' => Post s s' ∧ P s') where
  sound := fun s herr ⟨hpre, hp⟩ => by
    obtain ⟨hf, hpost⟩ := spec.sound s herr hpre
    exact ⟨hf, hpost, hf.preserve herr hdep hdisjR hdisjZ hp⟩

/-- Strengthen precondition / weaken postcondition on an `Arm64StepSpec`. -/
theorem conseq {stepFn : ArmState → ArmState} {zones : ZoneMap}
    {k : Nat} {m : UInt32} {z : UInt8}
    {Pre Pre' : ArmState → Prop} {Post Post' : ArmState → ArmState → Prop}
    (spec : Arm64StepSpec stepFn zones k m z Pre Post)
    (hpre : ∀ s, Pre' s → Pre s)
    (hpost : ∀ s s', r .ERR s = .None → Pre' s → Arm64Frame zones m z s s' → Post s s' → Post' s s') :
    Arm64StepSpec stepFn zones k m z Pre' Post' where
  sound := fun s herr hp' => by
    obtain ⟨hf, hpo⟩ := spec.sound s herr (hpre s hp')
    exact ⟨hf, hpost s _ herr hp' hf hpo⟩

/-- Wrap a single-step ARMv8-A theorem into a 1-step `Arm64StepSpec`. -/
theorem of_single {stepFn : ArmState → ArmState} {zones : ZoneMap}
    {m : UInt32} {z : UInt8} {Pre : ArmState → Prop} {Post : ArmState → ArmState → Prop}
    (h : ∀ s, r .ERR s = .None → Pre s → Arm64Frame zones m z s (stepFn s) ∧ Post s (stepFn s)) :
    Arm64StepSpec stepFn zones 1 m z Pre Post :=
  ⟨fun s herr hp => h s herr hp⟩

end Arm64StepSpec

end Arm64FrameCalculus

/-! ### 2.3 x86-64 Bitmask-Footprint Frame Calculus (`X64Frame`, `X64StepSpec`) -/

section X64FrameCalculus

open ZellicX86

/-- Bitmask-indexed frame relation on `ZellicX86.State`:
    - `TF = false`, `PKRU` preserved, memory permission checks (`mem.check`) preserved.
    - Every GPR `r : Fin 16` with `(regMod &&& regBit r.val) == 0` is preserved.
    - If `(regMod &&& flagsBit) == 0`, `RFLAGS` is preserved verbatim.
    - Every memory byte at `addr` with `(zoneMod &&& zones addr) == 0` is preserved
      (in particular, code bytes tagged `zoneCode = 0` are NEVER modified).
    - If `(regMod &&& vecBit) == 0`, the vector and opmask registers are preserved.
    - The alignment-check flag `AC`, the direction flag `DF` and the kernel's per-thread record (which holds the shadow
      stack) are preserved, whatever the footprint.
    - With `zoneMod = 0` the whole process state is preserved. Otherwise the address space
      changed by byte stores only (`stored`) and nothing else of the process changed (`rest`). -/
structure X64Frame (feat : Features) (zones : ZoneMap) (regMod : UInt32) (zoneMod : UInt8)
    (s s' : ZellicX86.State) : Prop where
  tf     : s'.cpu.rflags.tf = false
  pkru   : s'.cpu.pkru = s.cpu.pkru
  check  : ∀ (acc : Access) (addr : Addr),
             s'.proc.mm.mem.check feat s'.cpu.pkru acc addr =
             s.proc.mm.mem.check feat s.cpu.pkru acc addr
  gpr    : ∀ reg : ZellicX86.Reg, ((regMod &&& regBit reg.val) == 0) = true →
             s'.cpu.gpr.get reg = s.cpu.gpr.get reg
  flags  : ((regMod &&& flagsBit) == 0) = true → s'.cpu.rflags = s.cpu.rflags
  mem    : ∀ addr : Addr, ((zoneMod &&& zones addr) == 0) = true →
             s'.proc.mm.mem.readByte addr = s.proc.mm.mem.readByte addr
  vec    : ((regMod &&& vecBit) == 0) = true → s'.cpu.vec = s.cpu.vec
  acdf   : (s'.cpu.rflags.ac, s'.cpu.rflags.df) = (s.cpu.rflags.ac, s.cpu.rflags.df)
  thread : s'.thread = s.thread
  proc   : zoneMod = 0 → s'.proc = s.proc
  rest   : (s'.withMem s.proc.mm.mem).proc = s.proc
  stored : X86Stored s.proc.mm.mem s'.proc.mm.mem

theorem X64Frame.ac {feat : Features} {zones : ZoneMap} {regMod : UInt32} {zoneMod : UInt8}
    {s s' : ZellicX86.State} (h : X64Frame feat zones regMod zoneMod s s') :
    s'.cpu.rflags.ac = s.cpu.rflags.ac := congrArg Prod.fst h.acdf

/-- No emitted instruction changes the direction flag. -/
theorem X64Frame.df {feat : Features} {zones : ZoneMap} {regMod : UInt32} {zoneMod : UInt8}
    {s s' : ZellicX86.State} (h : X64Frame feat zones regMod zoneMod s s') :
    s'.cpu.rflags.df = s.cpu.rflags.df := congrArg Prod.snd h.acdf

theorem X64Frame.refl (feat : Features) (zones : ZoneMap) (s : ZellicX86.State)
    (htf : s.cpu.rflags.tf = false) :
    X64Frame feat zones 0 0 s s :=
  ⟨htf, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, .refl _⟩

/-- Replacing the memory of a state twice keeps the second. -/
theorem x64_rest_trans {s s₁ s₂ : ZellicX86.State}
    (h₁ : (s₁.withMem s.proc.mm.mem).proc = s.proc)
    (h₂ : (s₂.withMem s₁.proc.mm.mem).proc = s₁.proc) :
    (s₂.withMem s.proc.mm.mem).proc = s.proc :=
  (congrArg (fun p : Proc => ({ p with mm := { p.mm with mem := s.proc.mm.mem } } : Proc)) h₂).trans h₁

/-- Transitive composition of x86-64 frames accumulates register and zone footprints via bitwise OR. -/
theorem X64Frame.trans {feat : Features} {zones : ZoneMap} {m₁ m₂ : UInt32} {z₁ z₂ : UInt8}
    {s s₁ s₂ : ZellicX86.State}
    (h₁ : X64Frame feat zones m₁ z₁ s s₁) (h₂ : X64Frame feat zones m₂ z₂ s₁ s₂) :
    X64Frame feat zones (m₁ ||| m₂) (z₁ ||| z₂) s s₂ where
  tf     := h₂.tf
  pkru   := h₂.pkru.trans h₁.pkru
  check  := fun acc addr => (h₂.check acc addr).trans (h₁.check acc addr)
  gpr    := fun reg h0 =>
    (h₂.gpr reg (u32_and_or_eq_zero_right h0)).trans (h₁.gpr reg (u32_and_or_eq_zero_left h0))
  flags  := fun h0 =>
    (h₂.flags (u32_and_or_eq_zero_right h0)).trans (h₁.flags (u32_and_or_eq_zero_left h0))
  mem    := fun addr h0 =>
    (h₂.mem addr (u8_and_or_eq_zero_right h0)).trans (h₁.mem addr (u8_and_or_eq_zero_left h0))
  vec    := fun h0 =>
    (h₂.vec (u32_and_or_eq_zero_right h0)).trans (h₁.vec (u32_and_or_eq_zero_left h0))
  acdf   := h₂.acdf.trans h₁.acdf
  thread := h₂.thread.trans h₁.thread
  proc   := fun h0 =>
    (h₂.proc (u8_or_eq_zero_right h0)).trans (h₁.proc (u8_or_eq_zero_left h0))
  rest   := x64_rest_trans h₁.rest h₂.rest
  stored := h₁.stored.trans h₂.stored

/-- Monotone widening of an x86-64 frame's register/zone footprint (`m₁ ⊆ m₂`, `z₁ ⊆ z₂`). -/
theorem X64Frame.weaken {feat : Features} {zones : ZoneMap} {m₁ m₂ : UInt32} {z₁ z₂ : UInt8}
    {s s' : ZellicX86.State}
    (h : X64Frame feat zones m₁ z₁ s s')
    (hm : ((m₁ &&& m₂) == m₁) = true) (hz : ((z₁ &&& z₂) == z₁) = true) :
    X64Frame feat zones m₂ z₂ s s' where
  tf     := h.tf
  pkru   := h.pkru
  check  := h.check
  gpr    := fun reg h0 => h.gpr reg (u32_and_subset_zero hm h0)
  flags  := fun h0 => h.flags (u32_and_subset_zero hm h0)
  mem    := fun addr h0 => h.mem addr (u8_and_subset_zero hz h0)
  vec    := fun h0 => h.vec (u32_and_subset_zero hm h0)
  acdf   := h.acdf
  thread := h.thread
  proc   := fun h0 => h.proc (u8_subset_zero (by rw [h0] at hz; exact hz))
  rest   := h.rest
  stored := h.stored

/-- A memory-pure frame holds under any zone map. -/
theorem X64Frame.rezone {feat : Features} {zones zones' : ZoneMap} {regMod : UInt32}
    {s s' : ZellicX86.State} (h : X64Frame feat zones regMod 0 s s') :
    X64Frame feat zones' regMod 0 s s' where
  tf     := h.tf
  pkru   := h.pkru
  check  := h.check
  gpr    := h.gpr
  flags  := h.flags
  mem    := fun addr _ => by rw [h.proc rfl]
  vec    := h.vec
  acdf   := h.acdf
  thread := h.thread
  proc   := h.proc
  rest   := h.rest
  stored := h.stored

/-- Construct a pure (`zoneMod = 0`) `X64Frame` for a step that leaves the process, `pkru`, the
    vector registers, the thread record and `AC` alone. -/
theorem X64Frame.of_proc_eq {feat : Features} {zones : ZoneMap} {regMod : UInt32}
    {s s' : ZellicX86.State}
    (htf : s'.cpu.rflags.tf = false)
    (hpk : s'.cpu.pkru = s.cpu.pkru)
    (hproc : s'.proc = s.proc)
    (hvec : s'.cpu.vec = s.cpu.vec)
    (hthr : s'.thread = s.thread)
    (hac : (s'.cpu.rflags.ac, s'.cpu.rflags.df) = (s.cpu.rflags.ac, s.cpu.rflags.df))
    (hgpr : ∀ reg : ZellicX86.Reg, ((regMod &&& regBit reg.val) == 0) = true →
      s'.cpu.gpr.get reg = s.cpu.gpr.get reg)
    (hflg : ((regMod &&& flagsBit) == 0) = true → s'.cpu.rflags = s.cpu.rflags) :
    X64Frame feat zones regMod 0 s s' where
  tf     := htf
  pkru   := hpk
  check  := fun acc addr => by rw [hproc, hpk]
  gpr    := hgpr
  flags  := hflg
  mem    := fun addr _ => by rw [hproc]
  vec    := fun _ => hvec
  acdf   := hac
  thread := hthr
  proc   := fun _ => hproc
  rest   := by rw [← hproc]; rfl
  stored := by rw [hproc]; exact .refl _

/-- A pure frame for a step that writes vector registers (`MOVQ xmm, r64`): as `of_proc_eq`,
    with `vecBit` in the footprint in place of `cpu.vec` preservation. -/
theorem X64Frame.of_proc_eq_vec {feat : Features} {zones : ZoneMap} {regMod : UInt32}
    {s s' : ZellicX86.State}
    (htf : s'.cpu.rflags.tf = false)
    (hpk : s'.cpu.pkru = s.cpu.pkru)
    (hproc : s'.proc = s.proc)
    (hvec : ((regMod &&& vecBit) == 0) = true → s'.cpu.vec = s.cpu.vec)
    (hthr : s'.thread = s.thread)
    (hac : (s'.cpu.rflags.ac, s'.cpu.rflags.df) = (s.cpu.rflags.ac, s.cpu.rflags.df))
    (hgpr : ∀ reg : ZellicX86.Reg, ((regMod &&& regBit reg.val) == 0) = true →
      s'.cpu.gpr.get reg = s.cpu.gpr.get reg)
    (hflg : ((regMod &&& flagsBit) == 0) = true → s'.cpu.rflags = s.cpu.rflags) :
    X64Frame feat zones regMod 0 s s' where
  tf     := htf
  pkru   := hpk
  check  := fun acc addr => by rw [hproc, hpk]
  gpr    := hgpr
  flags  := hflg
  mem    := fun addr _ => by rw [hproc]
  vec    := hvec
  acdf   := hac
  thread := hthr
  proc   := fun _ => hproc
  rest   := by rw [← hproc]; rfl
  stored := by rw [hproc]; exact .refl _

/-- The frame of a store: the step replaced the memory by `writeBytes mem a bs` for a private,
    unaliased address space, every stored byte lies in a zone of `zoneMod`, and the step left
    `pkru`, the vector registers, the thread record and `AC` alone. This is what the store, push
    and call step lemmas establish. -/
theorem X64Frame.of_writeBytes {feat : Features} {zones : ZoneMap} {regMod : UInt32}
    {zoneMod : UInt8} {s s' : ZellicX86.State} {a : Addr} {bs : List Byte}
    (htf : s'.cpu.rflags.tf = false)
    (hpk : s'.cpu.pkru = s.cpu.pkru)
    (hproc : s'.proc = (s.withMem (writeBytes s.proc.mm.mem a bs)).proc)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hzone : ∀ i, i < bs.length → ((zoneMod &&& zones (a.add i)) == 0) = false)
    (hvec : ((regMod &&& vecBit) == 0) = true → s'.cpu.vec = s.cpu.vec)
    (hthr : s'.thread = s.thread)
    (hac : (s'.cpu.rflags.ac, s'.cpu.rflags.df) = (s.cpu.rflags.ac, s.cpu.rflags.df))
    (hgpr : ∀ reg : ZellicX86.Reg, ((regMod &&& regBit reg.val) == 0) = true →
      s'.cpu.gpr.get reg = s.cpu.gpr.get reg)
    (hflg : ((regMod &&& flagsBit) == 0) = true → s'.cpu.rflags = s.cpu.rflags) :
    X64Frame feat zones regMod zoneMod s s' := by
  have hmem : s'.proc.mm.mem = writeBytes s.proc.mm.mem a bs := by rw [hproc]; rfl
  refine ⟨htf, hpk, fun acc addr => ?_, hgpr, hflg, fun addr h0 => ?_, hvec, hac, hthr,
    fun h0 => ?_,
    (show (s'.withMem s.proc.mm.mem).proc =
        ((s.withMem (writeBytes s.proc.mm.mem a bs)).withMem s.proc.mm.mem).proc from
      congrArg (fun p : Proc => ({ p with mm := { p.mm with mem := s.proc.mm.mem } } : Proc)) hproc),
    by rw [hmem]; exact .writeBytes _ _ _⟩
  · rw [hmem, hpk]; exact x86_writeBytes_preserves_check _ feat _ acc a addr bs hna
  · rw [hmem]
    refine x86_readByte_writeBytes_other _ a addr bs hna (fun i hi heq => ?_)
    have := hzone i hi
    rw [← heq, h0] at this
    exact Bool.noConfusion this
  · subst h0
    cases bs with
    | nil => rw [hproc]; rfl
    | cons b bs =>
      have := hzone 0 (Nat.succ_pos _)
      simp at this

/-! #### What a frame preserves outside its footprint -/

/-- A memory-pure frame leaves the whole process state alone. -/
theorem X64Frame.proc_eq {feat : Features} {zones : ZoneMap} {regMod : UInt32}
    {s s' : ZellicX86.State} (hf : X64Frame feat zones regMod 0 s s') : s'.proc = s.proc :=
  hf.proc rfl

/-- Any frame keeps every mapped page on its own private frame. -/
theorem X64Frame.noAlias {feat : Features} {zones : ZoneMap} {regMod : UInt32} {zoneMod : UInt8}
    {s s' : ZellicX86.State} (hf : X64Frame feat zones regMod zoneMod s s')
    (h : X86PrivNoAlias s.proc.mm.mem) : X86PrivNoAlias s'.proc.mm.mem :=
  hf.stored.noAlias h

/-- Any frame keeps the page map. -/
theorem X64Frame.map_eq {feat : Features} {zones : ZoneMap} {regMod : UInt32} {zoneMod : UInt8}
    {s s' : ZellicX86.State} (hf : X64Frame feat zones regMod zoneMod s s') :
    s'.proc.mm.mem.map = s.proc.mm.mem.map :=
  hf.stored.map

/-- Any frame keeps the access rights of a host span. -/
theorem X64Frame.spanPerm {feat : Features} {zones : ZoneMap} {regMod : UInt32} {zoneMod : UInt8}
    {s s' : ZellicX86.State} (hf : X64Frame feat zones regMod zoneMod s s')
    {sp : HostSpan} {acc : Access} (h : X86SpanPerm feat s sp acc) : X86SpanPerm feat s' sp acc :=
  fun i hi => ⟨(h i hi).1, by rw [hf.check]; exact (h i hi).2⟩

/-- Any frame keeps alignment checking off. -/
theorem X64Frame.ac_false {feat : Features} {zones : ZoneMap} {regMod : UInt32} {zoneMod : UInt8}
    {s s' : ZellicX86.State} (hf : X64Frame feat zones regMod zoneMod s s')
    (h : s.cpu.rflags.ac = false) : s'.cpu.rflags.ac = false :=
  hf.ac.trans h

/-- Any frame keeps a thread without a shadow stack without one. -/
theorem X64Frame.shstk_none {feat : Features} {zones : ZoneMap} {regMod : UInt32} {zoneMod : UInt8}
    {s s' : ZellicX86.State} (hf : X64Frame feat zones regMod zoneMod s s')
    (h : s.thread.shstk = none) : s'.thread.shstk = none := by
  rw [hf.thread]; exact h

/-- A frame without `vecBit` keeps every vector register `ZMMn` (so every `XMMn`, `YMMn`). -/
theorem X64Frame.zmm {feat : Features} {zones : ZoneMap} {regMod : UInt32} {zoneMod : UInt8}
    {s s' : ZellicX86.State} (hf : X64Frame feat zones regMod zoneMod s s')
    (hv : ((regMod &&& vecBit) == 0) = true) (n : Fin 32) :
    s'.cpu.vec.zmm n = s.cpu.vec.zmm n := by
  rw [hf.vec hv]

/-- A frame without `vecBit` keeps every opmask register `kn`. -/
theorem X64Frame.opmask {feat : Features} {zones : ZoneMap} {regMod : UInt32} {zoneMod : UInt8}
    {s s' : ZellicX86.State} (hf : X64Frame feat zones regMod zoneMod s s')
    (hv : ((regMod &&& vecBit) == 0) = true) (n : Fin 8) :
    s'.cpu.vec.k n = s.cpu.vec.k n := by
  rw [hf.vec hv]

/-- Predicate footprint declaration on `ZellicX86.State`. -/
def X64DependsOnly (feat : Features) (zones : ZoneMap) (P : ZellicX86.State → Prop)
    (depRegs : UInt32) (depZones : UInt8) : Prop :=
  ∀ s s' : ZellicX86.State,
    s'.cpu.rflags.tf = s.cpu.rflags.tf →
    s'.cpu.pkru = s.cpu.pkru →
    (∀ (acc : Access) (addr : Addr),
      s'.proc.mm.mem.check feat s'.cpu.pkru acc addr =
      s.proc.mm.mem.check feat s.cpu.pkru acc addr) →
    (∀ reg : ZellicX86.Reg, ((depRegs &&& regBit reg.val) != 0) = true →
      s'.cpu.gpr.get reg = s.cpu.gpr.get reg) →
    (((depRegs &&& flagsBit) != 0) = true → s'.cpu.rflags = s.cpu.rflags) →
    (∀ addr : Addr, ((zones addr &&& depZones) == zones addr) = true →
      s'.proc.mm.mem.readByte addr = s.proc.mm.mem.readByte addr) →
    P s → P s'

/-- **1-Line Footprint Frame Preservation (`X64Frame.preserve`):**
    Any predicate `P` with `X64DependsOnly feat zones P depRegs depZones` transfers across
    `X64Frame feat zones regMod zoneMod s s'` whenever `(depRegs &&& regMod) == 0` and
    `(depZones &&& zoneMod) == 0`! -/
theorem X64Frame.preserve {feat : Features} {zones : ZoneMap}
    {regMod depRegs : UInt32} {zoneMod depZones : UInt8}
    {P : ZellicX86.State → Prop} {s s' : ZellicX86.State}
    (hf : X64Frame feat zones regMod zoneMod s s')
    (htf : s.cpu.rflags.tf = false)
    (hdep : X64DependsOnly feat zones P depRegs depZones)
    (hdisjR : ((depRegs &&& regMod) == 0) = true)
    (hdisjZ : ((depZones &&& zoneMod) == 0) = true)
    (hp : P s) : P s' :=
  hdep s s' (hf.tf.trans htf.symm) hf.pkru hf.check
    (fun reg hin => hf.gpr reg (u32_disj_regBit (by omega) hdisjR hin))
    (fun hin => hf.flags (u32_disj_flagsBit hdisjR hin))
    (fun addr hsub => hf.mem addr (u8_disj_subset hdisjZ hsub))
    hp

/-! #### Standard `X64DependsOnly` Instances for Compiler Predicates -/

theorem x64DependsOnly_simRel (feat : Features) (zones : ZoneMap) (vm : Sbpf.VmState) :
    X64DependsOnly feat zones (X64SimRel vm) x64GuestRegsMask 0 := by
  intro s s' htf _ _ hgpr _ _ ⟨hstf, hsz, hregs⟩
  refine ⟨htf.trans hstf, hsz, fun i => ?_⟩
  rw [hgpr (Trjitt.Backend.X64IsaLemmas.hostReg i) (x64GuestRegsMask_contains i)]
  exact hregs i

theorem x64DependsOnly_gpr (feat : Features) (zones : ZoneMap) (reg : ZellicX86.Reg)
    (v : BitVec 64) :
    X64DependsOnly feat zones (fun s => s.cpu.gpr.get reg = v) (regBit reg.val) 0 := by
  intro s s' _ _ _ hgpr _ _ hv
  have hin : ((regBit reg.val &&& regBit reg.val) != 0) = true := by
    rw [bne_iff_ne]
    intro h0
    have hb := congrArg (fun x : UInt32 => x.toBitVec.getLsbD reg.val) h0
    simp [regBit_getLsbD (by omega : reg.val < 32)] at hb
  exact (hgpr reg hin).trans hv

/-- `BytesAt` over addresses tagged as immutable code (`zones (base.add i) = 0`) has footprint `(0, 0)`. -/
theorem x64DependsOnly_bytesAt_code (feat : Features) (zones : ZoneMap)
    (base : Addr) (bs : List Byte)
    (hcode : ∀ i, i < bs.length → zones (base.add i) = 0) :
    X64DependsOnly feat zones (fun s => BytesAt feat s base bs) 0 0 := by
  intro s s' _ _ hchk _ _ hmem hb i hi
  obtain ⟨hcan, hfc, hrd⟩ := hb i hi
  refine ⟨hcan, ?_, ?_⟩
  · rw [hchk .fetch (base.add i)]; exact hfc
  · rw [hmem (base.add i) (by rw [hcode i hi]; decide)]; exact hrd

/-- Direct preservation of `X64SimRel` across any `X64Frame` disjoint from `x64GuestRegsMask`. -/
theorem X64Frame.preserve_simRel {feat : Features} {zones : ZoneMap}
    {regMod : UInt32} {zoneMod : UInt8} {vm : Sbpf.VmState} {s s' : ZellicX86.State}
    (hf : X64Frame feat zones regMod zoneMod s s')
    (hdisj : ((x64GuestRegsMask &&& regMod) == 0) = true)
    (hrel : X64SimRel vm s) :
    X64SimRel vm s' :=
  hf.preserve hrel.1 (x64DependsOnly_simRel feat zones vm) hdisj (by simp) hrel

/-- Direct preservation of `BytesAt` across any pure (`zoneMod = 0`) `X64Frame`. -/
theorem X64Frame.preserve_bytesAt_pure {feat : Features} {zones : ZoneMap}
    {regMod : UInt32} {base : Addr} {bs : List Byte} {s s' : ZellicX86.State}
    (hf : X64Frame feat zones regMod 0 s s') (hb : BytesAt feat s base bs) :
    BytesAt feat s' base bs := by
  intro i hi
  obtain ⟨hcan, hfc, hrd⟩ := hb i hi
  refine ⟨hcan, ?_, ?_⟩
  · rw [hf.check .fetch (base.add i)]; exact hfc
  · rw [hf.mem (base.add i) (by simp)]; exact hrd

/-- Direct preservation of `BytesAt` across ANY `X64Frame` when code addresses have zone `0`. -/
theorem X64Frame.preserve_bytesAt_code {feat : Features} {zones : ZoneMap}
    {regMod : UInt32} {zoneMod : UInt8} {base : Addr} {bs : List Byte} {s s' : ZellicX86.State}
    (hf : X64Frame feat zones regMod zoneMod s s')
    (hcode : ∀ i, i < bs.length → zones (base.add i) = 0)
    (hb : BytesAt feat s base bs) :
    BytesAt feat s' base bs := by
  intro i hi
  obtain ⟨hcan, hfc, hrd⟩ := hb i hi
  refine ⟨hcan, ?_, ?_⟩
  · rw [hf.check .fetch (base.add i)]; exact hfc
  · rw [hf.mem (base.add i) (by rw [hcode i hi]; simp)]; exact hrd

/-- Composable symbolic stepping specification over `ZellicX86.Profile`,
    indexed by step count `steps`, register footprint `regMod`, and memory-zone footprint `zoneMod`. -/
structure X64StepSpec (prof : Profile) (zones : ZoneMap)
    (steps : Nat) (regMod : UInt32) (zoneMod : UInt8)
    (Pre : ZellicX86.State → Prop) (Post : ZellicX86.State → ZellicX86.State → Prop) : Prop where
  sound : ∀ s : ZellicX86.State, s.cpu.rflags.tf = false → Pre s →
    ExecSteps prof steps s (fun s' =>
      X64Frame prof.feat zones regMod zoneMod s s' ∧ Post s s')

namespace X64StepSpec

/-- Zero-step identity `X64StepSpec`. -/
theorem refl (prof : Profile) (zones : ZoneMap) (Pre : ZellicX86.State → Prop) :
    X64StepSpec prof zones 0 0 0 Pre (fun s s' => s' = s) :=
  ⟨fun s htf _ => ExecSteps.zero ⟨X64Frame.refl prof.feat zones s htf, rfl⟩⟩

/-- **Sequential Composition (`X64StepSpec.seq`):**
    Composes `spec₁` `(k₁, m₁, z₁)` followed by `spec₂` `(k₂, m₂, z₂)` into
    `(k₁ + k₂, m₁ ||| m₂, z₁ ||| z₂)` universally across all `QuietOracle`s! -/
theorem seq {prof : Profile} {zones : ZoneMap}
    {k₁ k₂ : Nat} {m₁ m₂ : UInt32} {z₁ z₂ : UInt8}
    {Pre₁ Pre₂ : ZellicX86.State → Prop} {Post₁ Post₂ Post : ZellicX86.State → ZellicX86.State → Prop}
    (spec₁ : X64StepSpec prof zones k₁ m₁ z₁ Pre₁ Post₁)
    (spec₂ : X64StepSpec prof zones k₂ m₂ z₂ Pre₂ Post₂)
    (hlink : ∀ s s₁, s.cpu.rflags.tf = false → Pre₁ s →
      X64Frame prof.feat zones m₁ z₁ s s₁ → Post₁ s s₁ → Pre₂ s₁)
    (hpost : ∀ s s₁ s₂, s.cpu.rflags.tf = false → Pre₁ s →
      X64Frame prof.feat zones m₁ z₁ s s₁ → Post₁ s s₁ →
      X64Frame prof.feat zones m₂ z₂ s₁ s₂ → Post₂ s₁ s₂ → Post s s₂) :
    X64StepSpec prof zones (k₁ + k₂) (m₁ ||| m₂) (z₁ ||| z₂) Pre₁ Post where
  sound := fun s htf hpre =>
    (spec₁.sound s htf hpre).trans fun s₁ ⟨hf₁, hp₁⟩ =>
      (spec₂.sound s₁ hf₁.tf (hlink s s₁ htf hpre hf₁ hp₁)).mono fun s₂ ⟨hf₂, hp₂⟩ =>
        ⟨hf₁.trans hf₂, hpost s s₁ s₂ htf hpre hf₁ hp₁ hf₂ hp₂⟩

/-- **1-Line Footprint Frame Rule (`X64StepSpec.frame`):**
    Transfers any predicate `P` satisfying `X64DependsOnly prof.feat zones P depRegs depZones`
    across `spec` whenever `(depRegs &&& regMod) == 0` and `(depZones &&& zoneMod) == 0`! -/
theorem frame {prof : Profile} {zones : ZoneMap}
    {k : Nat} {regMod depRegs : UInt32} {zoneMod depZones : UInt8}
    {Pre P : ZellicX86.State → Prop} {Post : ZellicX86.State → ZellicX86.State → Prop}
    (spec : X64StepSpec prof zones k regMod zoneMod Pre Post)
    (hdep : X64DependsOnly prof.feat zones P depRegs depZones)
    (hdisjR : ((depRegs &&& regMod) == 0) = true := by decide)
    (hdisjZ : ((depZones &&& zoneMod) == 0) = true := by decide) :
    X64StepSpec prof zones k regMod zoneMod
      (fun s => Pre s ∧ P s) (fun s s' => Post s s' ∧ P s') where
  sound := fun s htf ⟨hpre, hp⟩ =>
    (spec.sound s htf hpre).mono fun _ ⟨hf, hpost⟩ =>
      ⟨hf, hpost, hf.preserve htf hdep hdisjR hdisjZ hp⟩

/-- Strengthen precondition / weaken postcondition on an `X64StepSpec`. -/
theorem conseq {prof : Profile} {zones : ZoneMap}
    {k : Nat} {m : UInt32} {z : UInt8}
    {Pre Pre' : ZellicX86.State → Prop} {Post Post' : ZellicX86.State → ZellicX86.State → Prop}
    (spec : X64StepSpec prof zones k m z Pre Post)
    (hpre : ∀ s, Pre' s → Pre s)
    (hpost : ∀ s s', s.cpu.rflags.tf = false → Pre' s →
      X64Frame prof.feat zones m z s s' → Post s s' → Post' s s') :
    X64StepSpec prof zones k m z Pre' Post' where
  sound := fun s htf hp' =>
    (spec.sound s htf (hpre s hp')).mono fun s' ⟨hf, hpo⟩ =>
      ⟨hf, hpost s s' htf hp' hf hpo⟩

end X64StepSpec

end X64FrameCalculus

/-! ## Part 3: `Lean.Elab.Tactic` Frame & Sequence Automation (`trjitt_frame`, `trjitt_arm64_seq`, `trjitt_x64_seq`) -/

section FrameTactics

open Lean Elab Tactic Meta

/-- Synthesize a pure-kernel proof of `((a &&& b) == 0) = true` via `of_decide_eq_true` / `rfl`
    (strictly `[propext, Classical.choice, Quot.sound]`, zero `native_decide`). -/
private def mkDecideEqTrue (lhs : Expr) : MetaM (Option Expr) := do
  let lhs' ← instantiateMVars lhs
  let eqProp ← mkEq lhs' (mkConst ``Bool.true)
  let defOk ← withTransparency .all (isDefEq lhs' (mkConst ``Bool.true))
  if defOk then
    return some (← mkEqRefl (mkConst ``Bool.true))
  let some decInst ← synthInstance? (← mkAppM ``Decidable #[eqProp]) | return none
  let dec ← mkAppOptM ``Decidable.decide #[eqProp, decInst]
  let decOk ← withTransparency .all (isDefEq dec (mkConst ``Bool.true))
  if decOk then
    return some (← mkAppOptM ``of_decide_eq_true #[eqProp, decInst, ← mkEqRefl (mkConst ``Bool.true)])
  return none

/-- An extracted frame edge `s₀ → s₁` in the local context. -/
private structure FrameEdge where
  src    : Expr
  dst    : Expr
  zones  : Expr
  regMod : Expr
  zoneMod : Expr
  proof  : Expr
  feat?  : Option Expr := none  -- `some feat` for `X64Frame`, `none` for `Arm64Frame`

/-- Collect all `Arm64Frame`, `BranchFrame`, and `GprPcFrame` edges from the local context,
    lifting `BranchFrame` and `GprPcFrame` to `Arm64Frame`. -/
private def collectArm64Edges : MetaM (Array FrameEdge) := do
  let mut edges : Array FrameEdge := #[]
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.isAppOfArity ``Arm64Frame 5 then
      let args := ty.getAppArgs
      edges := edges.push {
        zones := args[0]!, regMod := args[1]!, zoneMod := args[2]!,
        src := args[3]!, dst := args[4]!, proof := ldecl.toExpr
      }
    else if ty.isAppOfArity ``BranchFrame 3 then
      let args := ty.getAppArgs
      let defZ := mkConst ``defaultZoneMap
      let pf ← mkAppOptM ``Arm64Frame.of_branchFrame #[defZ, args[0]!, args[1]!, args[2]!, ldecl.toExpr]
      let regM ← mkAppM ``HOr.hOr #[mkConst ``arm64Tmp12Mask, mkConst ``flagsBit]
      let zeroZ ← mkAppOptM ``OfNat.ofNat #[mkConst ``UInt8, mkNatLit 0, none]
      edges := edges.push {
        zones := defZ, regMod := regM, zoneMod := zeroZ,
        src := args[0]!, dst := args[1]!, proof := pf
      }
    else if ty.isAppOfArity ``GprPcFrame 3 then
      let args := ty.getAppArgs
      let defZ := mkConst ``defaultZoneMap
      let pf ← mkAppOptM ``Arm64Frame.of_gprPcFrame #[defZ, args[0]!, args[1]!, args[2]!, ldecl.toExpr]
      let zeroZ ← mkAppOptM ``OfNat.ofNat #[mkConst ``UInt8, mkNatLit 0, none]
      edges := edges.push {
        zones := defZ, regMod := mkConst ``flagsBit, zoneMod := zeroZ,
        src := args[0]!, dst := args[1]!, proof := pf
      }
  return edges

/-- Collect all `X64Frame` edges from the local context. -/
private def collectX64Edges : MetaM (Array FrameEdge) := do
  let mut edges : Array FrameEdge := #[]
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.isAppOfArity ``X64Frame 6 then
      let args := ty.getAppArgs
      edges := edges.push {
        feat? := some args[0]!, zones := args[1]!, regMod := args[2]!, zoneMod := args[3]!,
        src := args[4]!, dst := args[5]!, proof := ldecl.toExpr
      }
  return edges

/-- Find a path of `Arm64Frame` edges from `src` to `dst` in `edges` (BFS) and compose it via
    `Arm64Frame.trans`. Returns `some (zones, regMod, zoneMod, proof)`. -/
private def findArm64FramePath (edges : Array FrameEdge) (src dst : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr)) := do
  -- Queue elements: `(currentNode, zones, regMod, zoneMod, proofFromSrcToCur)`
  let mut queue : Array (Expr × Expr × Expr × Expr × Expr) := #[]
  let mut visited : Array Expr := #[src]
  for e in edges do
    if ← isDefEq e.src src then
      if ← isDefEq e.dst dst then
        return some (e.zones, e.regMod, e.zoneMod, e.proof)
      queue := queue.push (e.dst, e.zones, e.regMod, e.zoneMod, e.proof)
      visited := visited.push e.dst
  let mut head : Nat := 0
  while head < queue.size do
    let (cur, curZ, curM, curZM, curPf) := queue[head]!
    head := head + 1
    for e in edges do
      if (← isDefEq e.src cur) && (← isDefEq e.zones curZ) then
        let already ← visited.anyM (fun v => isDefEq v e.dst)
        if !already then
          let nextPf ← mkAppM ``Arm64Frame.trans #[curPf, e.proof]
          let nextM ← mkAppM ``HOr.hOr #[curM, e.regMod]
          let nextZM ← mkAppM ``HOr.hOr #[curZM, e.zoneMod]
          if ← isDefEq e.dst dst then
            return some (curZ, nextM, nextZM, nextPf)
          visited := visited.push e.dst
          queue := queue.push (e.dst, curZ, nextM, nextZM, nextPf)
  return none

/-- Find a path of `X64Frame` edges from `src` to `dst` in `edges` (BFS) and compose it via
    `X64Frame.trans`. Returns `some (feat, zones, regMod, zoneMod, proof)`. -/
private def findX64FramePath (edges : Array FrameEdge) (src dst : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr)) := do
  let mut queue : Array (Expr × Expr × Expr × Expr × Expr × Expr) := #[]
  let mut visited : Array Expr := #[src]
  for e in edges do
    let some feat := e.feat? | continue
    if ← isDefEq e.src src then
      if ← isDefEq e.dst dst then
        return some (feat, e.zones, e.regMod, e.zoneMod, e.proof)
      queue := queue.push (e.dst, feat, e.zones, e.regMod, e.zoneMod, e.proof)
      visited := visited.push e.dst
  let mut head : Nat := 0
  while head < queue.size do
    let (cur, curF, curZ, curM, curZM, curPf) := queue[head]!
    head := head + 1
    for e in edges do
      let some feat := e.feat? | continue
      if (← isDefEq e.src cur) && (← isDefEq feat curF) && (← isDefEq e.zones curZ) then
        let already ← visited.anyM (fun v => isDefEq v e.dst)
        if !already then
          let nextPf ← mkAppM ``X64Frame.trans #[curPf, e.proof]
          let nextM ← mkAppM ``HOr.hOr #[curM, e.regMod]
          let nextZM ← mkAppM ``HOr.hOr #[curZM, e.zoneMod]
          if ← isDefEq e.dst dst then
            return some (curF, curZ, nextM, nextZM, nextPf)
          visited := visited.push e.dst
          queue := queue.push (e.dst, curF, curZ, nextM, nextZM, nextPf)
  return none

/-- Find a proof of `r .ERR s = .None` in the local context (or from an incoming `Arm64Frame` / `Arm64RegRel`). -/
private def findArm64ErrNone? (s : Expr) : MetaM (Option Expr) := do
  let lctx ← getLCtx
  let errApp ← mkAppM ``r #[mkConst ``StateField.ERR, s]
  let noneVal := mkConst ``StateError.None
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if let some (_, lhs, rhs) := ty.eq? then
      if (← isDefEq lhs errApp) && (← isDefEq rhs noneVal) then
        return some ldecl.toExpr
    if ty.isAppOfArity ``Arm64Frame 5 then
      if ← isDefEq ty.getAppArgs[4]! s then
        return some (← mkAppM ``Arm64Frame.err #[ldecl.toExpr])
    if ty.isAppOfArity ``Arm64RegRel 2 then
      if ← isDefEq ty.getAppArgs[1]! s then
        return some (← mkAppM ``And.left #[ldecl.toExpr])
  return none

/-- Find a proof of `s.cpu.rflags.tf = false` in the local context. -/
private def findX64TfFalse? (s : Expr) : MetaM (Option Expr) := do
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if let some (_, lhs, rhs) := ty.eq? then
      if rhs.isConstOf ``Bool.false then
        let cpu ← mkAppM ``ZellicX86.State.cpu #[s]
        let rfl_ ← mkAppM ``ZellicX86.Cpu.rflags #[cpu]
        let tf ← mkAppM ``ZellicX86.Rflags.tf #[rfl_]
        if ← isDefEq lhs tf then
          return some ldecl.toExpr
    if ty.isAppOfArity ``X64Frame 6 then
      if ← isDefEq ty.getAppArgs[5]! s then
        return some (← mkAppM ``X64Frame.tf #[ldecl.toExpr])
    if ty.isAppOfArity ``X64SimRel 2 then
      if ← isDefEq ty.getAppArgs[1]! s then
        return some (← mkAppM ``And.left #[ldecl.toExpr])
  return none

/-- Try to prove `((a &&& b) == 0) = true` for `UInt32` masks using pure kernel reduction. -/
private def proveU32Disj? (a b : Expr) : MetaM (Option Expr) := do
  let andE ← mkAppM ``HAnd.hAnd #[a, b]
  let zero32 ← mkAppOptM ``OfNat.ofNat #[mkConst ``UInt32, mkNatLit 0, none]
  let beqE ← mkAppM ``BEq.beq #[andE, zero32]
  mkDecideEqTrue beqE

/-- Try to prove `((a &&& b) == 0) = true` for `UInt8` masks using pure kernel reduction. -/
private def proveU8Disj? (a b : Expr) : MetaM (Option Expr) := do
  let andE ← mkAppM ``HAnd.hAnd #[a, b]
  let zero8 ← mkAppOptM ``OfNat.ofNat #[mkConst ``UInt8, mkNatLit 0, none]
  let beqE ← mkAppM ``BEq.beq #[andE, zero8]
  mkDecideEqTrue beqE

/-- Find a `NativeArenaDisjoint arena` hypothesis in the local context. -/
private def findArenaDisj? (arena : Expr) : MetaM (Option Expr) := do
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.isAppOfArity ``NativeArenaDisjoint 1 then
      if ← isDefEq ty.getAppArgs[0]! arena then
        return some ldecl.toExpr
  return none

/-- Prove `r (.GPR reg) s' = r (.GPR reg) s` from an `Arm64Frame` edge `(regMod, framePf)`. -/
private def proveArm64GprEq? (reg regMod framePf : Expr) : MetaM (Option Expr) := do
  -- Case 1: `reg = 31#5` (`SP` is preserved unconditionally!)
  let sp31 ← mkAppOptM ``OfNat.ofNat #[← mkAppM ``BitVec #[mkNatLit 5], mkNatLit 31, none]
  if ← isDefEq reg sp31 then
    return some (← mkAppM ``Arm64Frame.sp #[framePf])
  -- Case 2: `reg = sbpfGpr i` and `(arm64GuestRegsMask &&& regMod) == 0`
  if reg.isAppOfArity ``sbpfGpr 1 then
    let iExpr := reg.getAppArgs[0]!
    if let some hDisj ← proveU32Disj? (mkConst ``arm64GuestRegsMask) regMod then
      -- Search local context for `i < 11` or prove it if concrete
      let ltProp ← mkAppM ``LT.lt #[iExpr, mkNatLit 11]
      let mut hlt? : Option Expr := none
      let lctx ← getLCtx
      for ldecl in lctx do
        if ldecl.isImplementationDetail then continue
        if ← isDefEq ldecl.type ltProp then
          hlt? := some ldecl.toExpr
          break
      if hlt?.isNone then
        if let some decInst ← synthInstance? (← mkAppM ``Decidable #[ltProp]) then
          let dec ← mkAppOptM ``Decidable.decide #[ltProp, decInst]
          let ok ← withTransparency .all (isDefEq dec (mkConst ``Bool.true))
          if ok then
            hlt? := some (← mkAppOptM ``of_decide_eq_true #[ltProp, decInst, ← mkEqRefl (mkConst ``Bool.true)])
      if let some hlt := hlt? then
        let hin ← mkAppM ``arm64GuestRegsMask_contains_nat #[hlt]
        let rNat ← mkAppM ``BitVec.toNat #[reg]
        let rBit ← mkAppM ``regBit #[rNat]
        let _ := rBit
        let hregLt ← mkAppM ``BitVec.isLt #[reg]
        let hclear ← mkAppM ``u32_disj_regBit #[hregLt, hDisj, hin]
        return some (← mkAppM ``Arm64Frame.gpr #[framePf, reg, hclear])
  -- Case 3: direct concrete bitmask disjointness `(regMod &&& regBit reg.toNat) == 0`
  let rNat ← mkAppM ``BitVec.toNat #[reg]
  let rBit ← mkAppM ``regBit #[rNat]
  if let some hClear ← proveU32Disj? regMod rBit then
    return some (← mkAppM ``Arm64Frame.gpr #[framePf, reg, hClear])
  return none

/-- Prove `s'.cpu.gpr.get reg = s.cpu.gpr.get reg` from an `X64Frame` edge `(regMod, framePf)`. -/
private def proveX64GprEq? (reg regMod framePf : Expr) : MetaM (Option Expr) := do
  -- Case 1: `reg = hostReg i` and `(x64GuestRegsMask &&& regMod) == 0`
  if reg.isAppOfArity ``Trjitt.Backend.X64IsaLemmas.hostReg 1 then
    let iExpr := reg.getAppArgs[0]!
    if let some hDisj ← proveU32Disj? (mkConst ``x64GuestRegsMask) regMod then
      let hin ← mkAppM ``x64GuestRegsMask_contains #[iExpr]
      let rVal ← mkAppM ``Fin.val #[reg]
      let lt32Prop ← mkAppM ``LT.lt #[rVal, mkNatLit 32]
      let hlt16 ← mkAppM ``Fin.isLt #[reg]
      let hlt32 ← mkAppM ``Nat.lt_trans #[hlt16, ← mkAppOptM ``of_decide_eq_true
        #[← mkAppM ``LT.lt #[mkNatLit 16, mkNatLit 32], none, ← mkEqRefl (mkConst ``Bool.true)]]
      let _ := lt32Prop
      let hclear ← mkAppM ``u32_disj_regBit #[hlt32, hDisj, hin]
      return some (← mkAppM ``X64Frame.gpr #[framePf, reg, hclear])
  -- Case 2: direct concrete bitmask disjointness `(regMod &&& regBit reg.val) == 0`
  let rVal ← mkAppM ``Fin.val #[reg]
  let rBit ← mkAppM ``regBit #[rVal]
  if let some hClear ← proveU32Disj? regMod rBit then
    return some (← mkAppM ``X64Frame.gpr #[framePf, reg, hClear])
  return none

/-- Core `MetaM` solver behind `trjitt_frame`: automatically discharges preservation of
    `Arm64RegRel`, `X64SimRel`, `ProgramLoadedAt`, `BytesAt`, `GuestMemMapped`,
    `CtxMetadataLoaded`, `CtxWriteLensLoaded`, register equalities, `ERR`, `program`, `mem`,
    `tf`, `pkru`, and general `DependsOnly` predicates via bitmask disjointness (`decide`/`rfl`). -/
def runTrjittFrame : TacticM Unit := do
  let mvarId ← getMainGoal
  mvarId.withContext do
    let target ← instantiateMVars (← mvarId.getType)
    let armEdges ← collectArm64Edges
    let x64Edges ← collectX64Edges
    let lctx ← getLCtx
    -- 1. `Arm64RegRel vm s'`
    if target.isAppOfArity ``Arm64RegRel 2 then
      let vm := target.getAppArgs[0]!
      let dst := target.getAppArgs[1]!
      for ldecl in lctx do
        if ldecl.isImplementationDetail then continue
        let ty ← instantiateMVars ldecl.type
        if ty.isAppOfArity ``Arm64RegRel 2 then
          if ← isDefEq ty.getAppArgs[0]! vm then
            let src := ty.getAppArgs[1]!
            if ← isDefEq src dst then
              mvarId.assign ldecl.toExpr; return
            if let some (_, regMod, _, fpf) ← findArm64FramePath armEdges src dst then
              if let some hDisj ← proveU32Disj? (mkConst ``arm64GuestRegsMask) regMod then
                let pf ← mkAppM ``Arm64Frame.preserve_regRel #[fpf, hDisj, ldecl.toExpr]
                mvarId.assign pf; return
    -- 2. `X64SimRel vm s'`
    if target.isAppOfArity ``X64SimRel 2 then
      let vm := target.getAppArgs[0]!
      let dst := target.getAppArgs[1]!
      for ldecl in lctx do
        if ldecl.isImplementationDetail then continue
        let ty ← instantiateMVars ldecl.type
        if ty.isAppOfArity ``X64SimRel 2 then
          if ← isDefEq ty.getAppArgs[0]! vm then
            let src := ty.getAppArgs[1]!
            if ← isDefEq src dst then
              mvarId.assign ldecl.toExpr; return
            if let some (_, _, regMod, _, fpf) ← findX64FramePath x64Edges src dst then
              if let some hDisj ← proveU32Disj? (mkConst ``x64GuestRegsMask) regMod then
                let pf ← mkAppM ``X64Frame.preserve_simRel #[fpf, hDisj, ldecl.toExpr]
                mvarId.assign pf; return
    -- 3. `ProgramLoadedAt s' base words`
    if target.isAppOfArity ``ProgramLoadedAt 3 then
      let dst := target.getAppArgs[0]!
      let base := target.getAppArgs[1]!
      let words := target.getAppArgs[2]!
      for ldecl in lctx do
        if ldecl.isImplementationDetail then continue
        let ty ← instantiateMVars ldecl.type
        if ty.isAppOfArity ``ProgramLoadedAt 3 then
          if (← isDefEq ty.getAppArgs[1]! base) && (← isDefEq ty.getAppArgs[2]! words) then
            let src := ty.getAppArgs[0]!
            if ← isDefEq src dst then
              mvarId.assign ldecl.toExpr; return
            if let some (_, _, _, fpf) ← findArm64FramePath armEdges src dst then
              let pf ← mkAppM ``Arm64Frame.preserve_programLoadedAt #[fpf, ldecl.toExpr]
              mvarId.assign pf; return
    -- 4. `BytesAt feat s' base bs`
    if target.isAppOfArity ``BytesAt 4 then
      let feat := target.getAppArgs[0]!
      let dst := target.getAppArgs[1]!
      let base := target.getAppArgs[2]!
      let bs := target.getAppArgs[3]!
      for ldecl in lctx do
        if ldecl.isImplementationDetail then continue
        let ty ← instantiateMVars ldecl.type
        if ty.isAppOfArity ``BytesAt 4 then
          if (← isDefEq ty.getAppArgs[0]! feat) && (← isDefEq ty.getAppArgs[2]! base) &&
             (← isDefEq ty.getAppArgs[3]! bs) then
            let src := ty.getAppArgs[1]!
            if ← isDefEq src dst then
              mvarId.assign ldecl.toExpr; return
            if let some (_, _, _, zoneMod, fpf) ← findX64FramePath x64Edges src dst then
              let zero8 ← mkAppOptM ``OfNat.ofNat #[mkConst ``UInt8, mkNatLit 0, none]
              if ← withTransparency .all (isDefEq zoneMod zero8) then
                let pf ← mkAppM ``X64Frame.preserve_bytesAt_pure #[fpf, ldecl.toExpr]
                mvarId.assign pf; return
    -- 5. `GuestMemMapped arena m s'`
    if target.isAppOfArity ``GuestMemMapped 3 then
      let arena := target.getAppArgs[0]!
      let m := target.getAppArgs[1]!
      let dst := target.getAppArgs[2]!
      for ldecl in lctx do
        if ldecl.isImplementationDetail then continue
        let ty ← instantiateMVars ldecl.type
        if ty.isAppOfArity ``GuestMemMapped 3 then
          if (← isDefEq ty.getAppArgs[0]! arena) && (← isDefEq ty.getAppArgs[1]! m) then
            let src := ty.getAppArgs[2]!
            if ← isDefEq src dst then
              mvarId.assign ldecl.toExpr; return
            if let some (zmap, regMod, zoneMod, fpf) ← findArm64FramePath armEdges src dst then
              let zero8 ← mkAppOptM ``OfNat.ofNat #[mkConst ``UInt8, mkNatLit 0, none]
              if ← withTransparency .all (isDefEq zoneMod zero8) then
                let pf ← mkAppM ``Arm64Frame.preserve_guestMemMapped_pure #[fpf, ldecl.toExpr]
                mvarId.assign pf; return
              let aZmap ← mkAppM ``arenaZoneMap #[arena]
              if ← isDefEq zmap aZmap then
                if let (some hd, some herr) := (← findArenaDisj? arena, ← findArm64ErrNone? src) then
                  let zero32 ← mkAppOptM ``OfNat.ofNat #[mkConst ``UInt32, mkNatLit 0, none]
                  if let (some hR, some hZ) := (← proveU32Disj? zero32 regMod,
                                                ← proveU8Disj? (mkConst ``zoneGuestData) zoneMod) then
                    let hdep ← mkAppM ``arm64DependsOnly_guestMemMapped #[hd, m]
                    let pf ← mkAppM ``Arm64Frame.preserve #[fpf, herr, hdep, hR, hZ, ldecl.toExpr]
                    mvarId.assign pf; return
    -- 6. `CtxMetadataLoaded arena s'`
    if target.isAppOfArity ``CtxMetadataLoaded 2 then
      let arena := target.getAppArgs[0]!
      let dst := target.getAppArgs[1]!
      for ldecl in lctx do
        if ldecl.isImplementationDetail then continue
        let ty ← instantiateMVars ldecl.type
        if ty.isAppOfArity ``CtxMetadataLoaded 2 then
          if ← isDefEq ty.getAppArgs[0]! arena then
            let src := ty.getAppArgs[1]!
            if ← isDefEq src dst then
              mvarId.assign ldecl.toExpr; return
            if let some (zmap, regMod, zoneMod, fpf) ← findArm64FramePath armEdges src dst then
              let rb0 ← mkAppM ``regBit #[mkNatLit 0]
              let zero8 ← mkAppOptM ``OfNat.ofNat #[mkConst ``UInt8, mkNatLit 0, none]
              if ← withTransparency .all (isDefEq zoneMod zero8) then
                if let some h0 ← proveU32Disj? regMod rb0 then
                  let pf ← mkAppM ``Arm64Frame.preserve_ctxMetadataLoaded_pure #[fpf, h0, ldecl.toExpr]
                  mvarId.assign pf; return
              let aZmap ← mkAppM ``arenaZoneMap #[arena]
              if ← isDefEq zmap aZmap then
                if let (some hd, some herr) := (← findArenaDisj? arena, ← findArm64ErrNone? src) then
                  if let (some hR, some hZ) := (← proveU32Disj? rb0 regMod,
                                                ← proveU8Disj? (mkConst ``zoneCtx) zoneMod) then
                    let hdep ← mkAppM ``arm64DependsOnly_ctxMetadataLoaded #[hd]
                    let pf ← mkAppM ``Arm64Frame.preserve #[fpf, herr, hdep, hR, hZ, ldecl.toExpr]
                    mvarId.assign pf; return
    -- 7. `CtxWriteLensLoaded arena s'`
    if target.isAppOfArity ``CtxWriteLensLoaded 2 then
      let arena := target.getAppArgs[0]!
      let dst := target.getAppArgs[1]!
      for ldecl in lctx do
        if ldecl.isImplementationDetail then continue
        let ty ← instantiateMVars ldecl.type
        if ty.isAppOfArity ``CtxWriteLensLoaded 2 then
          if ← isDefEq ty.getAppArgs[0]! arena then
            let src := ty.getAppArgs[1]!
            if ← isDefEq src dst then
              mvarId.assign ldecl.toExpr; return
            if let some (zmap, regMod, zoneMod, fpf) ← findArm64FramePath armEdges src dst then
              let aZmap ← mkAppM ``arenaZoneMap #[arena]
              if ← isDefEq zmap aZmap then
                if let (some hd, some herr) := (← findArenaDisj? arena, ← findArm64ErrNone? src) then
                  let zero32 ← mkAppOptM ``OfNat.ofNat #[mkConst ``UInt32, mkNatLit 0, none]
                  if let (some hR, some hZ) := (← proveU32Disj? zero32 regMod,
                                                ← proveU8Disj? (mkConst ``zoneCtx) zoneMod) then
                    let hdep ← mkAppM ``arm64DependsOnly_ctxWriteLensLoaded #[hd]
                    let pf ← mkAppM ``Arm64Frame.preserve #[fpf, herr, hdep, hR, hZ, ldecl.toExpr]
                    mvarId.assign pf; return
    -- 8. Equalities: GPRs, `ERR`, `program`, `mem`, `tf`, `pkru`
    if let some (_, lhs, rhs) := target.eq? then
      -- 8a. ARM64 `r (.GPR reg) s' = r (.GPR reg) s` or `r (.GPR reg) s' = v`
      if lhs.isAppOfArity ``r 2 then
        let fld := lhs.getAppArgs[0]!
        let dst := lhs.getAppArgs[1]!
        if fld.isAppOfArity ``StateField.GPR 1 then
          let reg := fld.getAppArgs[0]!
          -- Direct `r (.GPR reg) s' = r (.GPR reg) s`
          if rhs.isAppOfArity ``r 2 then
            let rfld := rhs.getAppArgs[0]!
            let src := rhs.getAppArgs[1]!
            if ← isDefEq rfld fld then
              if ← isDefEq src dst then
                mvarId.assign (← mkEqRefl lhs); return
              if let some (_, regMod, _, fpf) ← findArm64FramePath armEdges src dst then
                if let some pf ← proveArm64GprEq? reg regMod fpf then
                  mvarId.assign pf; return
          -- Via `h : r (.GPR reg) s = v` in local context
          for ldecl in lctx do
            if ldecl.isImplementationDetail then continue
            let ty ← instantiateMVars ldecl.type
            if let some (_, hl, hr) := ty.eq? then
              if (← isDefEq hr rhs) && hl.isAppOfArity ``r 2 then
                if ← isDefEq hl.getAppArgs[0]! fld then
                  let src := hl.getAppArgs[1]!
                  if ← isDefEq src dst then
                    mvarId.assign ldecl.toExpr; return
                  if let some (_, regMod, _, fpf) ← findArm64FramePath armEdges src dst then
                    if let some pfEq ← proveArm64GprEq? reg regMod fpf then
                      let pf ← mkEqTrans pfEq ldecl.toExpr
                      mvarId.assign pf; return
        -- 8b. `r .ERR s' = .None`
        if fld.isConstOf ``StateField.ERR && rhs.isConstOf ``StateError.None then
          if let some pf ← findArm64ErrNone? dst then
            mvarId.assign pf; return
      -- 8c. `s'.program = s.program`
      if lhs.isAppOfArity ``ArmState.program 1 && rhs.isAppOfArity ``ArmState.program 1 then
        let dst := lhs.getAppArgs[0]!
        let src := rhs.getAppArgs[0]!
        if ← isDefEq src dst then
          mvarId.assign (← mkEqRefl lhs); return
        if let some (_, _, _, fpf) ← findArm64FramePath armEdges src dst then
          mvarId.assign (← mkAppM ``Arm64Frame.prog #[fpf]); return
      -- 8d. `s'.mem = s.mem` (for pure frames)
      if lhs.isAppOfArity ``ArmState.mem 1 && rhs.isAppOfArity ``ArmState.mem 1 then
        let dst := lhs.getAppArgs[0]!
        let src := rhs.getAppArgs[0]!
        if ← isDefEq src dst then
          mvarId.assign (← mkEqRefl lhs); return
        if let some (_, _, zoneMod, fpf) ← findArm64FramePath armEdges src dst then
          let zero8 ← mkAppOptM ``OfNat.ofNat #[mkConst ``UInt8, mkNatLit 0, none]
          if ← withTransparency .all (isDefEq zoneMod zero8) then
            mvarId.assign (← mkAppM ``Arm64Frame.mem_eq_of_pure #[fpf]); return
      -- 8e. x86-64 `s'.cpu.gpr.get reg = s.cpu.gpr.get reg` or `= v`
      if lhs.isAppOfArity ``ZellicX86.Gprs.get 2 then
        let gprObj := lhs.getAppArgs[0]!
        let reg := lhs.getAppArgs[1]!
        if gprObj.isAppOfArity ``ZellicX86.Cpu.gpr 1 then
          let cpuObj := gprObj.getAppArgs[0]!
          if cpuObj.isAppOfArity ``ZellicX86.State.cpu 1 then
            let dst := cpuObj.getAppArgs[0]!
            if rhs.isAppOfArity ``ZellicX86.Gprs.get 2 then
              let rgpr := rhs.getAppArgs[0]!
              let rreg := rhs.getAppArgs[1]!
              if (← isDefEq rreg reg) && rgpr.isAppOfArity ``ZellicX86.Cpu.gpr 1 then
                let rcpu := rgpr.getAppArgs[0]!
                if rcpu.isAppOfArity ``ZellicX86.State.cpu 1 then
                  let src := rcpu.getAppArgs[0]!
                  if ← isDefEq src dst then
                    mvarId.assign (← mkEqRefl lhs); return
                  if let some (_, _, regMod, _, fpf) ← findX64FramePath x64Edges src dst then
                    if let some pf ← proveX64GprEq? reg regMod fpf then
                      mvarId.assign pf; return
            for ldecl in lctx do
              if ldecl.isImplementationDetail then continue
              let ty ← instantiateMVars ldecl.type
              if let some (_, hl, hr) := ty.eq? then
                if (← isDefEq hr rhs) && hl.isAppOfArity ``ZellicX86.Gprs.get 2 then
                  if (← isDefEq hl.getAppArgs[1]! reg) && hl.getAppArgs[0]!.isAppOfArity ``ZellicX86.Cpu.gpr 1 then
                    let hcpu := hl.getAppArgs[0]!.getAppArgs[0]!
                    if hcpu.isAppOfArity ``ZellicX86.State.cpu 1 then
                      let src := hcpu.getAppArgs[0]!
                      if ← isDefEq src dst then
                        mvarId.assign ldecl.toExpr; return
                      if let some (_, _, regMod, _, fpf) ← findX64FramePath x64Edges src dst then
                        if let some pfEq ← proveX64GprEq? reg regMod fpf then
                          let pf ← mkEqTrans pfEq ldecl.toExpr
                          mvarId.assign pf; return
      -- 8f. `s'.cpu.rflags.tf = false`
      if rhs.isConstOf ``Bool.false && lhs.isAppOfArity ``ZellicX86.Rflags.tf 1 then
        let rfObj := lhs.getAppArgs[0]!
        if rfObj.isAppOfArity ``ZellicX86.Cpu.rflags 1 then
          let cpuObj := rfObj.getAppArgs[0]!
          if cpuObj.isAppOfArity ``ZellicX86.State.cpu 1 then
            if let some pf ← findX64TfFalse? cpuObj.getAppArgs[0]! then
              mvarId.assign pf; return
      -- 8g. `s'.cpu.pkru = s.cpu.pkru`
      if lhs.isAppOfArity ``ZellicX86.Cpu.pkru 1 && rhs.isAppOfArity ``ZellicX86.Cpu.pkru 1 then
        let c1 := lhs.getAppArgs[0]!
        let c2 := rhs.getAppArgs[0]!
        if c1.isAppOfArity ``ZellicX86.State.cpu 1 && c2.isAppOfArity ``ZellicX86.State.cpu 1 then
          let dst := c1.getAppArgs[0]!
          let src := c2.getAppArgs[0]!
          if ← isDefEq src dst then
            mvarId.assign (← mkEqRefl lhs); return
          if let some (_, _, _, _, fpf) ← findX64FramePath x64Edges src dst then
            mvarId.assign (← mkAppM ``X64Frame.pkru #[fpf]); return
    -- 9. General `P s'` via an `Arm64DependsOnly` or `X64DependsOnly` hypothesis in context
    for ldecl in lctx do
      if ldecl.isImplementationDetail then continue
      let ty ← instantiateMVars ldecl.type
      if ty.isAppOfArity ``Arm64DependsOnly 4 then
        let zmap := ty.getAppArgs[0]!
        let pred := ty.getAppArgs[1]!
        let depR := ty.getAppArgs[2]!
        let depZ := ty.getAppArgs[3]!
        for pdecl in lctx do
          if pdecl.isImplementationDetail then continue
          let pty ← instantiateMVars pdecl.type
          -- Try every `Arm64Frame` path whose target matches `target = pred dst`
          for e in armEdges do
            let appDst ← mkAppM' pred #[e.dst]
            if ← isDefEq appDst target then
              let appSrc ← mkAppM' pred #[e.src]
              if ← isDefEq appSrc pty then
                if (← isDefEq e.zones zmap) then
                  if let some herr ← findArm64ErrNone? e.src then
                    if let (some hR, some hZ) := (← proveU32Disj? depR e.regMod,
                                                  ← proveU8Disj? depZ e.zoneMod) then
                      let pf ← mkAppM ``Arm64Frame.preserve #[e.proof, herr, ldecl.toExpr, hR, hZ, pdecl.toExpr]
                      mvarId.assign pf; return
      if ty.isAppOfArity ``X64DependsOnly 5 then
        let feat := ty.getAppArgs[0]!
        let zmap := ty.getAppArgs[1]!
        let pred := ty.getAppArgs[2]!
        let depR := ty.getAppArgs[3]!
        let depZ := ty.getAppArgs[4]!
        for pdecl in lctx do
          if pdecl.isImplementationDetail then continue
          let pty ← instantiateMVars pdecl.type
          for e in x64Edges do
            let some ef := e.feat? | continue
            let appDst ← mkAppM' pred #[e.dst]
            if ← isDefEq appDst target then
              let appSrc ← mkAppM' pred #[e.src]
              if ← isDefEq appSrc pty then
                if (← isDefEq ef feat) && (← isDefEq e.zones zmap) then
                  if let some htf ← findX64TfFalse? e.src then
                    if let (some hR, some hZ) := (← proveU32Disj? depR e.regMod,
                                                  ← proveU8Disj? depZ e.zoneMod) then
                      let pf ← mkAppM ``X64Frame.preserve #[e.proof, htf, ldecl.toExpr, hR, hZ, pdecl.toExpr]
                      mvarId.assign pf; return
    throwError "trjitt_frame: could not discharge frame goal `{target}` from context frames"

/-- `trjitt_frame`: discharges preservation of `Arm64RegRel`, `X64SimRel`, `ProgramLoadedAt`,
    `BytesAt`, `GuestMemMapped`, `CtxMetadataLoaded`, `CtxWriteLensLoaded`, GPR equalities,
    and general `DependsOnly` predicates across chains of `Arm64Frame`/`X64Frame` hypotheses
    using bitmask disjointness (`decide` / `rfl`). -/
elab "trjitt_frame" : tactic => runTrjittFrame

/-- Destructure every conjunction (`∧`) hypothesis in the local context so `trjitt_arm64_seq`
    and `trjitt_x64_seq` handle arbitrary multi-conjunct pre/postconditions automatically. -/
private def splitAndHyps : TacticM Unit := do
  let mut progress := true
  while progress do
    progress := false
    let mvarId ← getMainGoal
    let splitTarget? ← mvarId.withContext do
      let lctx ← getLCtx
      for ldecl in lctx do
        if ldecl.isImplementationDetail then continue
        let ty ← instantiateMVars ldecl.type
        if ty.isAppOfArity ``And 2 then
          return some ldecl.fvarId
      return none
    if let some fvarId := splitTarget? then
      let subgoals ← mvarId.cases fvarId
      replaceMainGoal (subgoals.toList.map (·.mvarId))
      progress := true

elab "trjitt_split_hyps" : tactic => splitAndHyps

/-- `trjitt_arm64_seq`: chains two (or a list of) straight-line `Arm64StepSpec` lemmas with
    automatic `wordAddr_add` / `wordAddr_succ` / `runSteps_add` offset normalization,
    `regMod ||| ...` & `zoneMod ||| ...` accumulation, and `trjitt_frame` side-condition closure. -/
syntax "trjitt_arm64_seq" ("[" term,* "]")? : tactic

macro_rules
  | `(tactic| trjitt_arm64_seq) =>
    `(tactic| (
      trjitt_split_hyps
      simp only [wordAddr_add, wordAddr_succ, runSteps_add, Nat.add_assoc] at *
      all_goals try trjitt_frame
      all_goals try decide))
  | `(tactic| trjitt_arm64_seq [$s1, $s2]) =>
    `(tactic| (
      refine Arm64StepSpec.seq $s1 $s2 ?_ ?_
      · intro _s _s1 _herr _hpre _hf1 _hp1
        trjitt_split_hyps
        simp only [wordAddr_add, wordAddr_succ, Nat.add_assoc] at *
        repeat (first | constructor | assumption | trjitt_frame | rfl | omega | decide)
      · intro _s _s1 _s2 _herr _hpre _hf1 _hp1 _hf2 _hp2
        trjitt_split_hyps
        simp only [wordAddr_add, wordAddr_succ, Nat.add_assoc] at *
        repeat (first | constructor | assumption | trjitt_frame | rfl | omega | decide)))
  | `(tactic| trjitt_arm64_seq [$s1, $s2, $ss,*]) =>
    `(tactic| (
      refine Arm64StepSpec.seq (Arm64StepSpec.seq $s1 $s2
        (fun _s _s1 _herr _hpre _hf1 _hp1 => by
          trjitt_split_hyps
          simp only [wordAddr_add, wordAddr_succ, Nat.add_assoc] at *
          repeat (first | constructor | assumption | trjitt_frame | rfl | omega | decide))
        (fun _s _s1 _s2 _herr _hpre _hf1 _hp1 _hf2 _hp2 => by
          simp only [wordAddr_add, wordAddr_succ, Nat.add_assoc] at *
          exact ⟨_s1, _hf1, _hp1, _hf2, _hp2⟩))
        (by trjitt_arm64_seq [$ss,*]) ?_ ?_
      all_goals (
        intro _s _s1
        trjitt_split_hyps
        simp only [wordAddr_add, wordAddr_succ, Nat.add_assoc] at *
        try (repeat (first | constructor | assumption | trjitt_frame | rfl | omega | decide)))))

/-- `trjitt_x64_seq`: chains two (or a list of) straight-line `X64StepSpec` lemmas with
    automatic `addr_add_add` / `addr_add_zero` offset normalization, `regMod ||| ...` &
    `zoneMod ||| ...` accumulation, and `trjitt_frame` side-condition closure. -/
syntax "trjitt_x64_seq" ("[" term,* "]")? : tactic

macro_rules
  | `(tactic| trjitt_x64_seq) =>
    `(tactic| (
      trjitt_split_hyps
      simp only [addr_add_add, addr_add_zero, Nat.add_assoc] at *
      all_goals try trjitt_frame
      all_goals try decide))
  | `(tactic| trjitt_x64_seq [$s1, $s2]) =>
    `(tactic| (
      refine X64StepSpec.seq $s1 $s2 ?_ ?_
      · intro _s _s1 _htf _hpre _hf1 _hp1
        trjitt_split_hyps
        simp only [addr_add_add, addr_add_zero, Nat.add_assoc] at *
        repeat (first | constructor | assumption | trjitt_frame | rfl | omega | decide)
      · intro _s _s1 _s2 _htf _hpre _hf1 _hp1 _hf2 _hp2
        trjitt_split_hyps
        simp only [addr_add_add, addr_add_zero, Nat.add_assoc] at *
        repeat (first | constructor | assumption | trjitt_frame | rfl | omega | decide)))
  | `(tactic| trjitt_x64_seq [$s1, $s2, $ss,*]) =>
    `(tactic| (
      refine X64StepSpec.seq (X64StepSpec.seq $s1 $s2
        (fun _s _s1 _htf _hpre _hf1 _hp1 => by
          trjitt_split_hyps
          simp only [addr_add_add, addr_add_zero, Nat.add_assoc] at *
          repeat (first | constructor | assumption | trjitt_frame | rfl | omega | decide))
        (fun _s _s1 _s2 _htf _hpre _hf1 _hp1 _hf2 _hp2 => by
          simp only [addr_add_add, addr_add_zero, Nat.add_assoc] at *
          exact ⟨_s1, _hf1, _hp1, _hf2, _hp2⟩))
        (by trjitt_x64_seq [$ss,*]) ?_ ?_
      all_goals (
        intro _s _s1
        trjitt_split_hyps
        simp only [addr_add_add, addr_add_zero, Nat.add_assoc] at *
        try (repeat (first | constructor | assumption | trjitt_frame | rfl | omega | decide)))))

end FrameTactics

/-! ## Part 4: Self-Contained Tactic & Frame Calculus Smoke Tests -/

section SelfTests

/-- Smoke test: `trjitt_frame` transfers `Arm64RegRel`, `ProgramLoadedAt`, `GuestMemMapped`,
    `CtxMetadataLoaded`, and GPR equalities across a 2-step `Arm64Frame` chain via bitmask disjointness. -/
theorem test_trjitt_frame_arm64_chain
    (arena : NativeArena) (hd : NativeArenaDisjoint arena) (vm : Sbpf.VmState)
    (m : Sbpf.GuestMem) (cb : BitVec 64) (words : List (BitVec 32))
    (s0 s1 s2 : ArmState)
    (hrel : Arm64RegRel vm s0)
    (hprog : ProgramLoadedAt s0 cb words)
    (hmem : GuestMemMapped arena m s0)
    (hctx : CtxMetadataLoaded arena s0)
    (hcu : r (.GPR xCu) s0 = 42#64)
    (hf1 : Arm64Frame (arenaZoneMap arena) (regBit 13 ||| flagsBit) 0 s0 s1)
    (hf2 : Arm64Frame (arenaZoneMap arena) (regBit 14) zoneHostStack s1 s2) :
    Arm64RegRel vm s2 ∧ ProgramLoadedAt s2 cb words ∧ GuestMemMapped arena m s2 ∧
      CtxMetadataLoaded arena s2 ∧ r (.GPR xCu) s2 = 42#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> trjitt_frame

/-- Smoke test: `trjitt_frame` transfers `X64SimRel`, `BytesAt`, and `r15` across a 2-step `X64Frame` chain. -/
theorem test_trjitt_frame_x64_chain
    (feat : ZellicX86.Features) (vm : Sbpf.VmState) (base : ZellicX86.Addr)
    (bs : List ZellicX86.Byte) (s0 s1 s2 : ZellicX86.State)
    (hrel : X64SimRel vm s0)
    (hbytes : BytesAt feat s0 base bs)
    (hr15 : s0.cpu.gpr.get Trjitt.Emit.X64Encoder.r15 = 99#64)
    (hf1 : X64Frame feat defaultZoneMap (regBit 0 ||| flagsBit) 0 s0 s1)
    (hf2 : X64Frame feat defaultZoneMap (regBit 1 ||| regBit 2) 0 s1 s2) :
    X64SimRel vm s2 ∧ BytesAt feat s2 base bs ∧
      s2.cpu.gpr.get Trjitt.Emit.X64Encoder.r15 = 99#64 := by
  refine ⟨?_, ?_, ?_⟩ <;> trjitt_frame

/-- Smoke test: `trjitt_arm64_seq` composes two straight-line `Arm64StepSpec`s with automatic
    `wordAddr_add` normalization and `regMod ||| ...` accumulation, followed by 1-line `.frame`. -/
theorem test_trjitt_arm64_seq_and_frame
    (stepFn : ArmState → ArmState) (zones : ZoneMap) (cb : BitVec 64) (off : Nat) (vm : Sbpf.VmState)
    (s1 : Arm64StepSpec stepFn zones 1 (regBit 13) 0
      (fun s => r .PC s = wordAddr cb off)
      (fun _ s' => r .PC s' = wordAddr cb (off + 1)))
    (s2 : Arm64StepSpec stepFn zones 2 (regBit 14 ||| flagsBit) 0
      (fun s => r .PC s = wordAddr cb (off + 1))
      (fun _ s' => r .PC s' = wordAddr cb (off + 1 + 2))) :
    Arm64StepSpec stepFn zones (1 + 2) (regBit 13 ||| (regBit 14 ||| flagsBit)) (0 ||| 0)
      (fun s => r .PC s = wordAddr cb off ∧ Arm64RegRel vm s)
      (fun _ s' => r .PC s' = wordAddr cb (off + 3) ∧ Arm64RegRel vm s') := by
  have hseq : Arm64StepSpec stepFn zones (1 + 2) (regBit 13 ||| (regBit 14 ||| flagsBit)) (0 ||| 0)
      (fun s => r .PC s = wordAddr cb off)
      (fun _ s' => r .PC s' = wordAddr cb (off + 3)) := by
    trjitt_arm64_seq [s1, s2]
  exact hseq.frame (arm64DependsOnly_regRel zones vm)

/-- Smoke test: `trjitt_x64_seq` composes two straight-line `X64StepSpec`s with automatic
    `addr_add_add` normalization and `regMod ||| ...` accumulation, followed by 1-line `.frame`. -/
theorem test_trjitt_x64_seq_and_frame
    (prof : ZellicX86.Profile) (zones : ZoneMap) (base : ZellicX86.Addr) (vm : Sbpf.VmState)
    (s1 : X64StepSpec prof zones 1 (regBit 0) 0
      (fun s => s.cpu.rip = base)
      (fun _ s' => s'.cpu.rip = base.add 3))
    (s2 : X64StepSpec prof zones 1 (regBit 2 ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add 3)
      (fun _ s' => s'.cpu.rip = (base.add 3).add 4)) :
    X64StepSpec prof zones (1 + 1) (regBit 0 ||| (regBit 2 ||| flagsBit)) (0 ||| 0)
      (fun s => s.cpu.rip = base ∧ X64SimRel vm s)
      (fun _ s' => s'.cpu.rip = base.add 7 ∧ X64SimRel vm s') := by
  have hseq : X64StepSpec prof zones (1 + 1) (regBit 0 ||| (regBit 2 ||| flagsBit)) (0 ||| 0)
      (fun s => s.cpu.rip = base)
      (fun _ s' => s'.cpu.rip = base.add 7) := by
    trjitt_x64_seq [s1, s2]
  exact hseq.frame (x64DependsOnly_simRel prof.feat zones vm)

/-- Smoke test: real `Arm64NativeStepper` `MOVZ xTmp1, #imm16` + `CMP xTmp1, #imm12`
    wrapped as `Arm64StepSpec`s, sequenced by `trjitt_arm64_seq`, and framed with `Arm64RegRel`
    and `ProgramLoadedAt` in 1 line! -/
theorem test_real_arm64_stepper_seq_frame
    {stepFn : ArmState → ArmState} (S : Arm64NativeStepper stepFn)
    (zones : ZoneMap) (cb : BitVec 64) (off : Nat) (imm16 : BitVec 16) (imm12 : BitVec 12)
    (vm : Sbpf.VmState) :
    Arm64StepSpec stepFn zones (1 + 1) (regBit 13 ||| flagsBit) (0 ||| 0)
      (fun s =>
        r .PC s = wordAddr cb off ∧
        ProgramLoadedAt s (wordAddr cb off)
          [Trjitt.Emit.Arm64Encoder.encodeMovz64 xTmp1 imm16 0#2,
           Trjitt.Emit.Arm64Encoder.encodeCmpImm64 xTmp1 imm12] ∧
        Arm64RegRel vm s)
      (fun _ s' =>
        r .PC s' = wordAddr cb (off + 2) ∧
        r (.GPR xTmp1) s' = BitVec.ofNat 64 imm16.toNat ∧
        Arm64RegRel vm s') := by
  let w0 := Trjitt.Emit.Arm64Encoder.encodeMovz64 xTmp1 imm16 0#2
  let w1 := Trjitt.Emit.Arm64Encoder.encodeCmpImm64 xTmp1 imm12
  have hstep1 : Arm64StepSpec stepFn zones 1 (regBit 13) 0
      (fun s => r .PC s = wordAddr cb off ∧ ProgramLoadedAt s (wordAddr cb off) [w0, w1])
      (fun _ s' => r .PC s' = wordAddr cb (off + 1) ∧
                   r (.GPR xTmp1) s' = BitVec.ofNat 64 imm16.toNat ∧
                   ProgramLoadedAt s' (wordAddr cb off) [w0, w1]) := by
    apply Arm64StepSpec.of_single
    intro s herr ⟨hpc, hprog⟩
    have hf0 : fetch_inst (wordAddr cb off) s = some w0 := hprog.fetch_zero
    rw [stepper_MOVZ S s (wordAddr cb off) xTmp1 imm16 (by decide) herr hpc hf0, wordAddr_succ]
    have hfr : Arm64Frame zones (regBit 13) 0 s
        (w (.GPR xTmp1) (BitVec.ofNat 64 imm16.toNat) (w .PC (wordAddr cb (off + 1)) s)) := by
      have h1 := Arm64Frame.of_w_pc zones (s := s) (wordAddr cb (off + 1)) herr
      have h2 := Arm64Frame.of_w_gpr zones (s := w .PC (wordAddr cb (off + 1)) s) xTmp1 (by decide)
        (BitVec.ofNat 64 imm16.toNat) h1.err
      simpa using h1.trans h2
    refine ⟨hfr, ?_, ?_, ?_⟩
    · simp [r_of_w_different, r_of_w_same]
    · simp [r_of_w_same]
    · trjitt_frame
  have hstep2 : Arm64StepSpec stepFn zones 1 flagsBit 0
      (fun s => r .PC s = wordAddr cb (off + 1) ∧
                r (.GPR xTmp1) s = BitVec.ofNat 64 imm16.toNat ∧
                ProgramLoadedAt s (wordAddr cb off) [w0, w1])
      (fun _ s' => r .PC s' = wordAddr cb (off + 1 + 1) ∧
                   r (.GPR xTmp1) s' = BitVec.ofNat 64 imm16.toNat) := by
    apply Arm64StepSpec.of_single
    intro s herr ⟨hpc, htmp, hprog⟩
    have hf1 : fetch_inst (wordAddr cb (off + 1)) s = some w1 := by
      simpa [wordAddr_add, wordAddr_succ] using hprog.fetch_at 1 (by simp)
    rw [stepper_CMP_imm S s (wordAddr cb (off + 1)) xTmp1 imm12 herr hpc hf1, wordAddr_succ]
    let ps := (AddWithCarry (r (.GPR xTmp1) s) (~~~(BitVec.zeroExtend 64 imm12)) 1#1).snd
    have hfr : Arm64Frame zones flagsBit 0 s
        (write_pstate ps (w .PC (wordAddr cb (off + 1 + 1)) s)) := by
      have h1 := Arm64Frame.of_w_pc zones (s := s) (wordAddr cb (off + 1 + 1)) herr
      have h2 := Arm64Frame.of_write_pstate zones
        (s := w .PC (wordAddr cb (off + 1 + 1)) s) ps h1.err
      simpa using h1.trans h2
    refine ⟨hfr, ?_, ?_⟩
    · rw [r_pc_write_pstate, r_of_w_same]
    · trjitt_frame
  have hseq : Arm64StepSpec stepFn zones (1 + 1) (regBit 13 ||| flagsBit) (0 ||| 0)
      (fun s => r .PC s = wordAddr cb off ∧ ProgramLoadedAt s (wordAddr cb off) [w0, w1])
      (fun _ s' => r .PC s' = wordAddr cb (off + 2) ∧ r (.GPR xTmp1) s' = BitVec.ofNat 64 imm16.toNat) := by
    trjitt_arm64_seq [hstep1, hstep2]
  exact (hseq.frame (arm64DependsOnly_regRel zones vm)).conseq
    (fun _ ⟨hpc, hprog, hrel⟩ => ⟨⟨hpc, hprog⟩, hrel⟩)
    (fun _ _ _ _ _ ⟨⟨hpc, htmp⟩, hrel⟩ => ⟨hpc, htmp, hrel⟩)

/-- Smoke test: `CodeBuf` append + `emitRel32Fixup` + trailing code + disjoint `patchI32LE`
    preserves earlier/later slices and bridges straight into `ZellicX86Sim.BytesAt`! -/
theorem test_codeBuf_emit_patch_bytesAt
    (feat : ZellicX86.Features) (s : ZellicX86.State) (base : ZellicX86.Addr)
    (pre post : List UInt8) (disp : Int32) :
    let b0 := CodeBuf.emptyWithCapacity 64
    let b1 := b0.emitBytes pre
    let fixPos := b1.bytes.size
    let b2 := b1.emitRel32Fixup 0 0
    let postPos := b2.bytes.size
    let b3 := b2.emitBytes post
    let patched := CodeBuf.patchI32LE b3.bytes fixPos disp
    CodeBuf.LoadedX64 feat s base patched →
      BytesAt feat s (base.add 0) (pre.map UInt8.toBitVec) ∧
      BytesAt feat s (base.add postPos) (post.map UInt8.toBitVec) ∧
      CodeBuf.readI32LE patched fixPos = disp := by
  intro b0 b1 fixPos b2 postPos b3 patched hload
  have hpre1 : CodeBuf.SliceAt b1.bytes 0 pre := CodeBuf.sliceAt_emitBytes b0 pre
  have hpre3 : CodeBuf.SliceAt b3.bytes 0 pre :=
    CodeBuf.sliceAt_mono
      ((CodeBuf.isPrefix_emitRel32Fixup b1 0 0).trans (CodeBuf.isPrefix_emitBytes b2 post)) hpre1
  have hfixSz : fixPos = pre.length := by
    simp [fixPos, b1, b0, CodeBuf.emitBytes, CodeBuf.pushBytes_size]
  have hprePatched : CodeBuf.SliceAt patched 0 pre :=
    CodeBuf.sliceAt_patchI32LE_disjoint disp (Or.inl (by omega)) hpre3
  have hpost3 : CodeBuf.SliceAt b3.bytes postPos post := CodeBuf.sliceAt_emitBytes b2 post
  have hpostOff : postPos = fixPos + 4 := by
    simp [postPos, fixPos, b2, CodeBuf.emitRel32Fixup, CodeBuf.emitU32LE, ByteArray.size_push]
  have hpostPatched : CodeBuf.SliceAt patched postPos post :=
    CodeBuf.sliceAt_patchI32LE_disjoint disp (Or.inr (by omega)) hpost3
  have hbound : fixPos + 4 ≤ b3.bytes.size := by
    have := hpost3.1; omega
  exact ⟨CodeBuf.sliceAt_to_bytesAt hload hprePatched,
         CodeBuf.sliceAt_to_bytesAt hload hpostPatched,
         CodeBuf.readI32LE_patchI32LE_self b3.bytes fixPos disp hbound⟩

end SelfTests

#trjitt_verify_axioms u32_disj_regBit
#trjitt_verify_axioms u8_disj_subset
#trjitt_verify_axioms arenaZoneMap_codeSpan
#trjitt_verify_axioms arenaZoneMap_ctxSpan
#trjitt_verify_axioms arenaZoneMap_hostSpSpan
#trjitt_verify_axioms arenaZoneMap_regionSpan
#trjitt_verify_axioms Arm64Frame.trans
#trjitt_verify_axioms Arm64Frame.weaken
#trjitt_verify_axioms Arm64Frame.of_branchFrame
#trjitt_verify_axioms Arm64Frame.preserve
#trjitt_verify_axioms arm64DependsOnly_regRel
#trjitt_verify_axioms arm64DependsOnly_programLoadedAt
#trjitt_verify_axioms arm64DependsOnly_guestMemMapped
#trjitt_verify_axioms arm64DependsOnly_ctxMetadataLoaded
#trjitt_verify_axioms Arm64StepSpec.seq
#trjitt_verify_axioms Arm64StepSpec.frame
#trjitt_verify_axioms X64Frame.trans
#trjitt_verify_axioms X64Frame.weaken
#trjitt_verify_axioms X64Frame.rezone
#trjitt_verify_axioms X64Frame.of_proc_eq
#trjitt_verify_axioms X64Frame.of_proc_eq_vec
#trjitt_verify_axioms X64Frame.of_writeBytes
#trjitt_verify_axioms X64Frame.proc_eq
#trjitt_verify_axioms X64Frame.noAlias
#trjitt_verify_axioms X64Frame.map_eq
#trjitt_verify_axioms X64Frame.spanPerm
#trjitt_verify_axioms X64Frame.ac_false
#trjitt_verify_axioms X64Frame.shstk_none
#trjitt_verify_axioms X64Frame.zmm
#trjitt_verify_axioms X64Frame.opmask
#trjitt_verify_axioms X64Frame.preserve
#trjitt_verify_axioms x64DependsOnly_simRel
#trjitt_verify_axioms x64DependsOnly_bytesAt_code
#trjitt_verify_axioms X64StepSpec.seq
#trjitt_verify_axioms X64StepSpec.frame
#trjitt_verify_axioms test_trjitt_frame_arm64_chain
#trjitt_verify_axioms test_trjitt_frame_x64_chain
#trjitt_verify_axioms test_trjitt_arm64_seq_and_frame
#trjitt_verify_axioms test_trjitt_x64_seq_and_frame
#trjitt_verify_axioms test_real_arm64_stepper_seq_frame
#trjitt_verify_axioms test_codeBuf_emit_patch_bytesAt

end Trjitt.Tactics.FrameSpec
