import Trjitt.Backend.X64LayoutProofs

/-!
# The growth law of the x86-64 emitters

`Grew b₀ b` says the cursor `b` was reached from the cursor `b₀` by emission: the buffer did
not shrink, and when it stays below 4 GiB (a fixup stores its patch offset in 32 bits) a
well-formed `b₀` is extended by a well-formed `b` in the sense of `X64Ext`, and a `b₀` that is
well formed for relaxation stays so. It is closed under composition and holds for every
encoder of `X64CodeBuf`, for a fixed `rel32` fixup, for the two relaxable branches, for a short
back edge with its pinning, and for an in-place patch of a byte the emitter itself appended
after `b₀`. Instances let type-class resolution walk a nest of emitter applications.

A helper that patches its own displacements after the fact (`emitCheckedLoadPtr`,
`emitX64OocPureShared`, `emitX64SyscallTramp`, a conditional branch with a refund) is not a
byte prefix of its result at any cursor strictly inside it, so `X64Ext` from such an interior
cursor to a later buffer is false. Every patch lands at or after the cursor the helper was
entered with and happens before the helper returns, so the helper as a whole satisfies `Grew`
from its entry cursor.
-/

namespace Trjitt.Backend.X64DriverWalk

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs
open ZellicX86 (Byte)

/-- The cursor `b` was reached from the cursor `b₀` by emission. -/
class Grew (b₀ b : CodeBuf) : Prop where
  le : b₀.bytes.size ≤ b.bytes.size
  ext : b.bytes.size < 2 ^ 32 → CodeBufFixupsWf b₀ → X64Ext b₀ b ∧ CodeBufFixupsWf b
  relax : b.bytes.size < 2 ^ 32 → X64RelaxFixupsWf b₀ → X64RelaxFixupsWf b

namespace Grew

instance refl (b : CodeBuf) : Grew b b where
  le := Nat.le_refl _
  ext := fun _ hw => ⟨X64Ext.refl b, hw⟩
  relax := fun _ h => h

theorem trans {b₁ b₂ b₃ : CodeBuf} (h₁ : Grew b₁ b₂) (h₂ : Grew b₂ b₃) : Grew b₁ b₃ where
  le := Nat.le_trans h₁.le h₂.le
  ext := fun hs hw => by
    have hle := h₂.le
    obtain ⟨e1, w1⟩ := h₁.ext (by omega) hw
    obtain ⟨e2, w2⟩ := h₂.ext hs w1
    exact ⟨e1.trans e2, w2⟩
  relax := fun hs hr => by
    have hle := h₂.le
    exact h₂.relax hs (h₁.relax (by omega) hr)

/-- Bytes appended with no fixup recorded. -/
theorem pure {b₀ b b' : CodeBuf} (h : Grew b₀ b) (hfix : b'.fixups = b.fixups)
    (hpre : CodeBuf.IsPrefix b.bytes b'.bytes) : Grew b₀ b' :=
  h.trans
    { le := hpre.1
      ext := fun _ hw => ⟨X64Ext.of_pure hpre hfix, hw.of_appendBytes hfix hpre.1⟩
      relax := fun hs hr => relaxWf_of_pure hr hpre hfix hs }

/-- Opcode bytes `b → b1` followed by one recorded fixup; a relaxable kind has its opcode
    bytes in front of it. -/
theorem push {b₀ b b1 : CodeBuf} (h : Grew b₀ b) (tid : UInt32) (kind : UInt8)
    (hfix1 : b1.fixups = b.fixups) (hpre : CodeBuf.IsPrefix b.bytes b1.bytes)
    (hj : kind = fixupKindJmpRelax → b.bytes.size + 1 ≤ b1.bytes.size)
    (hc : kind = fixupKindJccRelax → b.bytes.size + 2 ≤ b1.bytes.size) :
    Grew b₀ (b1.emitRel32Fixup tid kind) := by
  have hsz := emitRel32Fixup_size b1 tid kind
  have hle := hpre.1
  refine h.trans ⟨by omega, fun hs hw => ?_, fun hs hr => relaxWf_push hr hfix1 hle hs hj hc⟩
  have hat : (b1.bytes.size.toUInt32).toNat = b1.bytes.size := toUInt32_toNat_of_lt (by omega)
  have hfx : (b1.emitRel32Fixup tid kind).fixups =
      b.fixups.push (b1.bytes.size.toUInt32, tid, kind) := by
    rw [emitRel32Fixup_fixups, hfix1]
  have hspan : b.bytes.size ≤ x64FixupSpanStart (b1.bytes.size.toUInt32, tid, kind) := by
    unfold x64FixupSpanStart
    dsimp only
    split
    · rename_i hk
      have := hj (beq_iff_eq.mp hk)
      omega
    · split
      · rename_i hk
        have := hc (beq_iff_eq.mp hk)
        omega
      · omega
  exact ⟨X64Ext.of_pushFixup (hpre.trans (CodeBuf.isPrefix_emitRel32Fixup b1 tid kind)) _ hfx hspan,
    hw.of_pushFixup _ tid kind hfx (by omega) (by omega)⟩

end Grew

/-! ## In-place patches -/

/-- `y` is `x` with bytes at offsets `≥ n` overwritten in place. -/
class Patched (n : Nat) (x y : ByteArray) : Prop where
  size : y.size = x.size
  keep : ∀ i, i < n → y.get! i = x.get! i

theorem byteArray_get!_set!_ne (buf : ByteArray) {i p : Nat} (v : UInt8) (h : i ≠ p) :
    (buf.set! p v).get! i = buf.get! i := by
  cases buf with
  | mk data =>
    change (data.set! p v)[i]! = data[i]!
    simp [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds_ne (Ne.symm h)]

instance Patched.refl (n : Nat) (x : ByteArray) : Patched n x x := ⟨rfl, fun _ _ => rfl⟩

/-- One byte written at or after the size of a cursor `X` reached from `b₀`. -/
instance Patched.set {b₀ : CodeBuf} {x y : ByteArray} (X : CodeBuf) (k : Nat) (v : UInt8)
    [hX : Grew b₀ X] [h : Patched b₀.bytes.size x y] :
    Patched b₀.bytes.size x (y.set! (X.bytes.size + k) v) where
  size := by rw [CodeBuf.byteArray_size_set!, h.size]
  keep := fun i hi => by
    have := hX.le
    rw [byteArray_get!_set!_ne _ _ (by omega), h.keep i hi]

instance Patched.patchU32LE {b₀ : CodeBuf} {x y : ByteArray} (X : CodeBuf) (k : Nat) (w : UInt32)
    [hX : Grew b₀ X] [h : Patched b₀.bytes.size x y] :
    Patched b₀.bytes.size x (CodeBuf.patchU32LE y (X.bytes.size + k) w) where
  size := by rw [CodeBuf.patchU32LE_size, h.size]
  keep := fun i hi => by
    have := hX.le
    rw [CodeBuf.byteArray_get!_patchU32LE_ne _ _ _ _ (by omega), h.keep i hi]

instance Patched.patchI32LE {b₀ : CodeBuf} {x y : ByteArray} (X : CodeBuf) (k : Nat) (d : Int32)
    [Grew b₀ X] [Patched b₀.bytes.size x y] :
    Patched b₀.bytes.size x (CodeBuf.patchI32LE y (X.bytes.size + k) d) :=
  Patched.patchU32LE X k d.toUInt32

/-- A cursor whose bytes were patched in place at or after the start of the emission. -/
instance grew_patched {b₀ b : CodeBuf} (y : ByteArray) [h : Grew b₀ b]
    [hp : Patched b₀.bytes.size b.bytes y] : Grew b₀ ⟨y, b.pcOffs, b.fixupData⟩ where
  le := by
    have := h.le
    change b₀.bytes.size ≤ y.size
    rw [hp.size]
    exact this
  ext := fun hs hw => by
    have hsz : y.size = b.bytes.size := hp.size
    obtain ⟨e, w⟩ := h.ext (by rw [← hsz]; exact hs) hw
    refine ⟨⟨⟨by rw [hsz]; exact e.bytes.1, fun i hi => ?_⟩, e.count, e.same, e.later⟩,
      ⟨fun f hf => by rw [hsz]; exact w.inBounds f hf, w.sorted⟩⟩
    exact (hp.keep i hi).trans (e.bytes.2 i hi)
  relax := fun hs hr => by
    have hsz : y.size = b.bytes.size := hp.size
    have hb := h.relax (by rw [← hsz]; exact hs) hr
    exact ⟨hs, fun i hi => by rw [hsz]; exact hb.inBounds i hi, hb.ordered⟩

/-! ## Byte-level prefix steps -/

theorem pfx_push {a x : ByteArray} (v : UInt8) (h : CodeBuf.IsPrefix a x) :
    CodeBuf.IsPrefix a (x.push v) := h.trans (CodeBuf.isPrefix_push x v)

theorem pfx_pushPair {a x : ByteArray} (u v : UInt8) (h : CodeBuf.IsPrefix a x) :
    CodeBuf.IsPrefix a (CodeBuf.pushPair x u v) := pfx_push _ (pfx_push _ h)

theorem pfx_pushTriple {a x : ByteArray} (u v w : UInt8) (h : CodeBuf.IsPrefix a x) :
    CodeBuf.IsPrefix a (CodeBuf.pushTriple x u v w) := pfx_push _ (pfx_push _ (pfx_push _ h))

theorem pfx_pushBytes {a x : ByteArray} (bs : List UInt8) (h : CodeBuf.IsPrefix a x) :
    CodeBuf.IsPrefix a (CodeBuf.pushBytes x bs) := h.trans (CodeBuf.isPrefix_pushBytes x bs)

theorem pfx_pushByteList {a x : ByteArray} (bs : List Byte) (h : CodeBuf.IsPrefix a x) :
    CodeBuf.IsPrefix a (pushByteList x bs) := by
  rw [pushByteList_eq_pushBytes]; exact pfx_pushBytes _ h

theorem pfx_pushRexOpt {a x : ByteArray} (r xx b : Bool) (h : CodeBuf.IsPrefix a x) :
    CodeBuf.IsPrefix a (pushRexOpt x r xx b) := by
  rw [pushRexOpt_eq]; exact pfx_pushByteList _ h

theorem pfx_pushLe32 {a x : ByteArray} (v : UInt32) (h : CodeBuf.IsPrefix a x) :
    CodeBuf.IsPrefix a (pushLe32 x v) := by
  rw [pushLe32_eq]; exact pfx_pushByteList _ h

theorem pfx_pushLe32i {a x : ByteArray} (v : Int32) (h : CodeBuf.IsPrefix a x) :
    CodeBuf.IsPrefix a (pushLe32i x v) := by
  rw [pushLe32i_eq]; exact pfx_pushByteList _ h

theorem pfx_pushLe64 {a x : ByteArray} (v : UInt64) (h : CodeBuf.IsPrefix a x) :
    CodeBuf.IsPrefix a (pushLe64 x v) := by
  rw [pushLe64_eq]; exact pfx_pushByteList _ h

theorem pfx_pushMemRM {a x : ByteArray} (f : Nat) (base : X64Reg) (disp : Int32)
    (h : CodeBuf.IsPrefix a x) : CodeBuf.IsPrefix a (pushMemRM x f base disp) := by
  rw [pushMemRM_eq]; exact pfx_pushByteList _ h

theorem pfx_pushSibRM {a x : ByteArray} (f : Nat) (base idx : X64Reg) (sc : Fin 4) (disp : Int32)
    (h : CodeBuf.IsPrefix a x) : CodeBuf.IsPrefix a (pushSibRM x f base idx sc disp) := by
  rw [pushSibRM_eq]; exact pfx_pushByteList _ h

theorem pfx_pushMovq {a x : ByteArray} (opc xmm : UInt8) (gpr : X64Reg)
    (h : CodeBuf.IsPrefix a x) : CodeBuf.IsPrefix a (pushMovq x opc xmm gpr) :=
  pfx_push _ (pfx_push _ (pfx_push _ (pfx_push _ (pfx_push _ h))))

theorem pfx_ite {a x y : ByteArray} {c : Prop} [Decidable c] (h1 : CodeBuf.IsPrefix a x)
    (h2 : CodeBuf.IsPrefix a y) : CodeBuf.IsPrefix a (if c then x else y) := by
  split <;> assumption

theorem pfx_append {a x : ByteArray} (y : ByteArray) (h : CodeBuf.IsPrefix a x) :
    CodeBuf.IsPrefix a (x ++ y) := by
  refine h.trans ⟨by rw [ByteArray.size_append]; omega, fun i hi => ?_⟩
  have hi' : i < x.data.size := hi
  change (x ++ y).data[i]! = x.data[i]!
  rw [ByteArray.data_append, getElem!_pos _ i (by rw [Array.size_append]; omega),
    getElem!_pos _ i hi', Array.getElem_append_left hi']

/-- Walk a nest of byte pushes back to the buffer it started from. -/
macro "x64_prefix" : tactic => `(tactic| (
  dsimp only [CodeBuf.withBytes]
  repeat (first
    | with_reducible exact CodeBuf.IsPrefix.refl _
    | with_reducible apply pfx_pushSibRM
    | with_reducible apply pfx_pushMovq
    | with_reducible apply pfx_pushMemRM
    | with_reducible apply pfx_pushRexOpt
    | with_reducible apply pfx_pushLe32i
    | with_reducible apply pfx_pushLe32
    | with_reducible apply pfx_pushLe64
    | with_reducible apply pfx_pushByteList
    | with_reducible apply pfx_pushBytes
    | with_reducible apply pfx_pushTriple
    | with_reducible apply pfx_pushPair
    | with_reducible apply pfx_ite
    | with_reducible apply pfx_append
    | with_reducible apply pfx_push)))

/-! ## Every `X64CodeBuf` encoder -/


instance grew_emitX64List {b₀ : CodeBuf} (b : CodeBuf) (bs : List Byte)
    [h : Grew b₀ b] : Grew b₀ (emitX64List b bs) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitX64List; x64_prefix)

instance grew_emitMovqXmmFromGpr {b₀ : CodeBuf} (b : CodeBuf) (xmm : UInt8) (gpr : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitMovqXmmFromGpr b xmm gpr) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovqXmmFromGpr; x64_prefix)

instance grew_emitMovqGprFromXmm {b₀ : CodeBuf} (b : CodeBuf) (gpr : X64Reg) (xmm : UInt8)
    [h : Grew b₀ b] : Grew b₀ (emitMovqGprFromXmm b gpr xmm) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovqGprFromXmm; x64_prefix)

instance grew_emitMov64rr {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitMov64rr b dst src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov64rr; x64_prefix)

instance grew_emitMov32rr {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitMov32rr b dst src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov32rr; x64_prefix)

instance grew_emitMov64ri {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : UInt64)
    [h : Grew b₀ b] : Grew b₀ (emitMov64ri b dst imm) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov64ri; x64_prefix)

instance grew_emitMov64ri32 {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : Int32)
    [h : Grew b₀ b] : Grew b₀ (emitMov64ri32 b dst imm) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov64ri32; x64_prefix)

instance grew_emitMov32ri {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : UInt32)
    [h : Grew b₀ b] : Grew b₀ (emitMov32ri b dst imm) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov32ri; x64_prefix)

instance grew_emitMovsxd {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitMovsxd b dst src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovsxd; x64_prefix)

instance grew_emitMovzx8_64 {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitMovzx8_64 b dst src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovzx8_64; x64_prefix)

instance grew_emitMovzx16_64 {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitMovzx16_64 b dst src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovzx16_64; x64_prefix)

instance grew_emitMovsx8_64 {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitMovsx8_64 b dst src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovsx8_64; x64_prefix)

instance grew_emitMovsx16_64 {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitMovsx16_64 b dst src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovsx16_64; x64_prefix)

instance grew_emitSetcc8r {b₀ : CodeBuf} (b : CodeBuf) (cc : X64Cond) (dst : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitSetcc8r b cc dst) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitSetcc8r; x64_prefix)

instance grew_emitMov64rm {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg) (disp : Int32)
    [h : Grew b₀ b] : Grew b₀ (emitMov64rm b dst base disp) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov64rm; x64_prefix)

instance grew_emitMov32rm {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg) (disp : Int32)
    [h : Grew b₀ b] : Grew b₀ (emitMov32rm b dst base disp) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov32rm; x64_prefix)

instance grew_emitMovzx8rm {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg) (disp : Int32)
    [h : Grew b₀ b] : Grew b₀ (emitMovzx8rm b dst base disp) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovzx8rm; x64_prefix)

instance grew_emitMovzx16rm {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg) (disp : Int32)
    [h : Grew b₀ b] : Grew b₀ (emitMovzx16rm b dst base disp) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovzx16rm; x64_prefix)

instance grew_emitMov64rmSib {b₀ : CodeBuf} (b : CodeBuf) (dst base idx : X64Reg) (scaleLog2 : Fin 4) (disp : Int32)
    [h : Grew b₀ b] : Grew b₀ (emitMov64rmSib b dst base idx scaleLog2 disp) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov64rmSib; x64_prefix)

instance grew_emitMov64mr {b₀ : CodeBuf} (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitMov64mr b base disp src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov64mr; x64_prefix)

instance grew_emitMov32mr {b₀ : CodeBuf} (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitMov32mr b base disp src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov32mr; x64_prefix)

instance grew_emitMov16mr {b₀ : CodeBuf} (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitMov16mr b base disp src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov16mr; x64_prefix)

instance grew_emitMov8mr {b₀ : CodeBuf} (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitMov8mr b base disp src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov8mr; x64_prefix)

instance grew_emitMov32mi {b₀ : CodeBuf} (b : CodeBuf) (base : X64Reg) (disp : Int32) (imm : UInt32)
    [h : Grew b₀ b] : Grew b₀ (emitMov32mi b base disp imm) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov32mi; x64_prefix)

instance grew_emitXor64rm {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg) (disp : Int32)
    [h : Grew b₀ b] : Grew b₀ (emitXor64rm b dst base disp) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitXor64rm; x64_prefix)

instance grew_emitAlu64rr {b₀ : CodeBuf} (b : CodeBuf) (op : X64AluOp) (dst src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitAlu64rr b op dst src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitAlu64rr; x64_prefix)

instance grew_emitAlu32rr {b₀ : CodeBuf} (b : CodeBuf) (op : X64AluOp) (dst src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitAlu32rr b op dst src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitAlu32rr; x64_prefix)

instance grew_emitAlu64ri32 {b₀ : CodeBuf} (b : CodeBuf) (op : X64AluOp) (dst : X64Reg) (imm : Int32)
    [h : Grew b₀ b] : Grew b₀ (emitAlu64ri32 b op dst imm) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitAlu64ri32; x64_prefix)

instance grew_emitAlu32ri32 {b₀ : CodeBuf} (b : CodeBuf) (op : X64AluOp) (dst : X64Reg) (imm : Int32)
    [h : Grew b₀ b] : Grew b₀ (emitAlu32ri32 b op dst imm) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitAlu32ri32; x64_prefix)

instance grew_emitAdc64rr {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitAdc64rr b dst src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitAdc64rr; x64_prefix)

instance grew_emitSbb64rr {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitSbb64rr b dst src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitSbb64rr; x64_prefix)

instance grew_emitAdc64ri8 {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : Int8)
    [h : Grew b₀ b] : Grew b₀ (emitAdc64ri8 b dst imm) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitAdc64ri8; x64_prefix)

instance grew_emitSbb64ri8 {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : Int8)
    [h : Grew b₀ b] : Grew b₀ (emitSbb64ri8 b dst imm) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitSbb64ri8; x64_prefix)

instance grew_emitCmovcc64rr {b₀ : CodeBuf} (b : CodeBuf) (cc : X64Cond) (dst src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitCmovcc64rr b cc dst src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitCmovcc64rr; x64_prefix)

instance grew_emitTest64rr {b₀ : CodeBuf} (b : CodeBuf) (x y : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitTest64rr b x y) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitTest64rr; x64_prefix)

instance grew_emitTest32rr {b₀ : CodeBuf} (b : CodeBuf) (x y : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitTest32rr b x y) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitTest32rr; x64_prefix)

instance grew_emitTest64ri32 {b₀ : CodeBuf} (b : CodeBuf) (x : X64Reg) (imm : Int32)
    [h : Grew b₀ b] : Grew b₀ (emitTest64ri32 b x imm) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitTest64ri32; x64_prefix)

instance grew_emitTest32ri32 {b₀ : CodeBuf} (b : CodeBuf) (x : X64Reg) (imm : UInt32)
    [h : Grew b₀ b] : Grew b₀ (emitTest32ri32 b x imm) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitTest32ri32; x64_prefix)

instance grew_emitNeg64 {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitNeg64 b dst) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitNeg64; x64_prefix)

instance grew_emitNeg32 {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitNeg32 b dst) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitNeg32; x64_prefix)

instance grew_emitImul64rr {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitImul64rr b dst src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitImul64rr; x64_prefix)

instance grew_emitImul32rr {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitImul32rr b dst src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitImul32rr; x64_prefix)

instance grew_emitImul64rri32 {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg) (imm : Int32)
    [h : Grew b₀ b] : Grew b₀ (emitImul64rri32 b dst src imm) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitImul64rri32; x64_prefix)

instance grew_emitImul32rri32 {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg) (imm : Int32)
    [h : Grew b₀ b] : Grew b₀ (emitImul32rri32 b dst src imm) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitImul32rri32; x64_prefix)

instance grew_emitMul64 {b₀ : CodeBuf} (b : CodeBuf) (src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitMul64 b src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMul64; x64_prefix)

instance grew_emitImul64Wide {b₀ : CodeBuf} (b : CodeBuf) (src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitImul64Wide b src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitImul64Wide; x64_prefix)

instance grew_emitDiv64 {b₀ : CodeBuf} (b : CodeBuf) (src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitDiv64 b src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitDiv64; x64_prefix)

instance grew_emitIdiv64 {b₀ : CodeBuf} (b : CodeBuf) (src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitIdiv64 b src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitIdiv64; x64_prefix)

instance grew_emitDiv32 {b₀ : CodeBuf} (b : CodeBuf) (src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitDiv32 b src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitDiv32; x64_prefix)

instance grew_emitIdiv32 {b₀ : CodeBuf} (b : CodeBuf) (src : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitIdiv32 b src) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitIdiv32; x64_prefix)

instance grew_emitCqo {b₀ : CodeBuf} (b : CodeBuf) 
    [h : Grew b₀ b] : Grew b₀ (emitCqo b ) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitCqo; x64_prefix)

instance grew_emitCdq {b₀ : CodeBuf} (b : CodeBuf) 
    [h : Grew b₀ b] : Grew b₀ (emitCdq b ) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitCdq; x64_prefix)

instance grew_emitShift64cl {b₀ : CodeBuf} (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitShift64cl b op dst) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitShift64cl; x64_prefix)

instance grew_emitShift32cl {b₀ : CodeBuf} (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitShift32cl b op dst) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitShift32cl; x64_prefix)

instance grew_emitShift64imm {b₀ : CodeBuf} (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8)
    [h : Grew b₀ b] : Grew b₀ (emitShift64imm b op dst imm) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitShift64imm; x64_prefix)

instance grew_emitShift32imm {b₀ : CodeBuf} (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8)
    [h : Grew b₀ b] : Grew b₀ (emitShift32imm b op dst imm) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitShift32imm; x64_prefix)

instance grew_emitRor64ri8 {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : UInt8)
    [h : Grew b₀ b] : Grew b₀ (emitRor64ri8 b dst imm) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitRor64ri8; x64_prefix)

instance grew_emitRor32ri8 {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : UInt8)
    [h : Grew b₀ b] : Grew b₀ (emitRor32ri8 b dst imm) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitRor32ri8; x64_prefix)

instance grew_emitRor16imm {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : UInt8)
    [h : Grew b₀ b] : Grew b₀ (emitRor16imm b dst imm) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitRor16imm; x64_prefix)

instance grew_emitBswap64 {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitBswap64 b dst) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitBswap64; x64_prefix)

instance grew_emitBswap32 {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitBswap32 b dst) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitBswap32; x64_prefix)

instance grew_emitLeaRipRel {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (disp : Int32)
    [h : Grew b₀ b] : Grew b₀ (emitLeaRipRel b dst disp) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitLeaRipRel; x64_prefix)

instance grew_emitLea64Disp {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg) (disp : Int32)
    [h : Grew b₀ b] : Grew b₀ (emitLea64Disp b dst base disp) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitLea64Disp; x64_prefix)

instance grew_emitLea64Sib {b₀ : CodeBuf} (b : CodeBuf) (dst base idx : X64Reg) (scaleLog2 : Fin 4) (disp : Int32)
    [h : Grew b₀ b] : Grew b₀ (emitLea64Sib b dst base idx scaleLog2 disp) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitLea64Sib; x64_prefix)

instance grew_emitJmpRel8 {b₀ : CodeBuf} (b : CodeBuf) (off : Int8)
    [h : Grew b₀ b] : Grew b₀ (emitJmpRel8 b off) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitJmpRel8; x64_prefix)

instance grew_emitJmpRel32 {b₀ : CodeBuf} (b : CodeBuf) (off : Int32)
    [h : Grew b₀ b] : Grew b₀ (emitJmpRel32 b off) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitJmpRel32; x64_prefix)

instance grew_emitJmpReg {b₀ : CodeBuf} (b : CodeBuf) (tgt : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitJmpReg b tgt) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitJmpReg; x64_prefix)

instance grew_emitJccRel8 {b₀ : CodeBuf} (b : CodeBuf) (cc : X64Cond) (off : Int8)
    [h : Grew b₀ b] : Grew b₀ (emitJccRel8 b cc off) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitJccRel8; x64_prefix)

instance grew_emitJccRel32 {b₀ : CodeBuf} (b : CodeBuf) (cc : X64Cond) (off : Int32)
    [h : Grew b₀ b] : Grew b₀ (emitJccRel32 b cc off) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitJccRel32; x64_prefix)

instance grew_emitPush64 {b₀ : CodeBuf} (b : CodeBuf) (r : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitPush64 b r) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitPush64; x64_prefix)

instance grew_emitPop64 {b₀ : CodeBuf} (b : CodeBuf) (r : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitPop64 b r) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitPop64; x64_prefix)

instance grew_emitCallRel32 {b₀ : CodeBuf} (b : CodeBuf) (off : Int32)
    [h : Grew b₀ b] : Grew b₀ (emitCallRel32 b off) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitCallRel32; x64_prefix)

instance grew_emitCallReg {b₀ : CodeBuf} (b : CodeBuf) (tgt : X64Reg)
    [h : Grew b₀ b] : Grew b₀ (emitCallReg b tgt) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitCallReg; x64_prefix)

instance grew_emitRet {b₀ : CodeBuf} (b : CodeBuf) 
    [h : Grew b₀ b] : Grew b₀ (emitRet b ) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitRet; x64_prefix)

instance grew_emitNop {b₀ : CodeBuf} (b : CodeBuf) 
    [h : Grew b₀ b] : Grew b₀ (emitNop b ) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitNop; x64_prefix)


/-! ## Primitive appends, fixups and branches -/

instance grew_emitU8 {b₀ : CodeBuf} (b : CodeBuf) (v : UInt8)
    [h : Grew b₀ b] : Grew b₀ (b.emitU8 v) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl) (CodeBuf.isPrefix_emitU8 b v)

instance grew_emitU16LE {b₀ : CodeBuf} (b : CodeBuf) (v : UInt16)
    [h : Grew b₀ b] : Grew b₀ (b.emitU16LE v) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl) (CodeBuf.isPrefix_emitU16LE b v)

instance grew_emitU32LE {b₀ : CodeBuf} (b : CodeBuf) (v : UInt32)
    [h : Grew b₀ b] : Grew b₀ (b.emitU32LE v) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl) (CodeBuf.isPrefix_emitU32LE b v)

instance grew_emitByteArray {b₀ : CodeBuf} (b : CodeBuf) (ba : ByteArray)
    [h : Grew b₀ b] : Grew b₀ (b.emitByteArray ba) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; exact pfx_append ba (CodeBuf.IsPrefix.refl _))

instance grew_markPc {b₀ : CodeBuf} (b : CodeBuf) (pc : Nat)
    [h : Grew b₀ b] : Grew b₀ (b.markPc pc) :=
  h.pure (markPc_fixups b pc) (by rw [markPc_bytes]; exact CodeBuf.IsPrefix.refl _)

/-- A fixed `rel32` fixup. -/
instance grew_emitRel32Fixup_fixed {b₀ : CodeBuf} (b : CodeBuf) (id : UInt32)
    [h : Grew b₀ b] : Grew b₀ (b.emitRel32Fixup id fixupKindRel32) :=
  h.push id fixupKindRel32 rfl (CodeBuf.IsPrefix.refl _)
    (fun hk => absurd hk (by decide)) (fun hk => absurd hk (by decide))

/-- A table entry holding the offset of its target from the table. -/
instance grew_emitPcTableFixup {b₀ : CodeBuf} (b : CodeBuf) (id : UInt32)
    [h : Grew b₀ b] : Grew b₀ (emitPcTableFixup b id) :=
  h.push id fixupKindPcTableEntry rfl (CodeBuf.IsPrefix.refl _)
    (fun hk => absurd hk (by decide)) (fun hk => absurd hk (by decide))

instance grew_emitJmpRelaxFixup {b₀ : CodeBuf} (b : CodeBuf) (id : UInt32)
    [h : Grew b₀ b] : Grew b₀ (emitJmpRelaxFixup b id) :=
  h.push (b1 := b.emitU8 0xE9) id fixupKindJmpRelax (by rcases b with ⟨_, _, _⟩; rfl)
    (CodeBuf.isPrefix_emitU8 b 0xE9)
    (fun _ => by
      have : (b.emitU8 0xE9).bytes.size = b.bytes.size + 1 := ByteArray.size_push
      omega)
    (fun hk => absurd hk (by decide))

instance grew_emitJccRelaxFixup {b₀ : CodeBuf} (b : CodeBuf) (cc : X64Cond) (id : UInt32)
    [h : Grew b₀ b] : Grew b₀ (emitJccRelaxFixup b cc id) :=
  h.push (b1 := (b.emitU8 0x0F).emitU8 ((0x80 + cc.code).toUInt8)) id fixupKindJccRelax
    (by rcases b with ⟨_, _, _⟩; rfl)
    ((CodeBuf.isPrefix_emitU8 b 0x0F).trans (CodeBuf.isPrefix_emitU8 _ _))
    (fun hk => absurd hk (by decide))
    (fun _ => by
      have : ((b.emitU8 0x0F).emitU8 ((0x80 + cc.code).toUInt8)).bytes.size = b.bytes.size + 2 := by
        change ((b.bytes.push 0x0F).push _).size = _
        rw [ByteArray.size_push, ByteArray.size_push]
      omega)

/-- A short back edge: two bytes, no fixup, earlier relaxable fixups in its reach pinned. -/
instance grew_emitBackEdge {b₀ : CodeBuf} (b : CodeBuf) (cc : Option X64Cond) (target : UInt32)
    [h : Grew b₀ b] : Grew b₀ (emitBackEdge b cc target) :=
  h.trans
    { le := by rw [emitBackEdge_size]; omega
      ext := fun _ hw => ⟨ext_emitBackEdge b cc target, wf_emitBackEdge hw cc target⟩
      relax := fun hs hr => relaxWf_emitBackEdge hr cc target hs }

instance grew_ite {b₀ x y : CodeBuf} {c : Prop} [Decidable c]
    [h1 : Grew b₀ x] [h2 : Grew b₀ y] : Grew b₀ (if c then x else y) := by
  split <;> assumption

instance grew_emitLocalBranch {b₀ : CodeBuf} (b : CodeBuf) (cc : Option X64Cond)
    (tid target : UInt32) [Grew b₀ b] : Grew b₀ (emitLocalBranch b cc tid target) := by
  cases cc with
  | none => rw [emitLocalBranch_none]; infer_instance
  | some c => rw [emitLocalBranch_some]; infer_instance

instance grew_emitJmpFixup {b₀ : CodeBuf} (b : CodeBuf) (id : UInt32)
    [Grew b₀ b] : Grew b₀ (emitJmpFixup b id) := by
  unfold emitJmpFixup; infer_instance

instance grew_emitJccFixup {b₀ : CodeBuf} (b : CodeBuf) (cc : X64Cond)
    (id : UInt32) [Grew b₀ b] : Grew b₀ (emitJccFixup b cc id) := by
  unfold emitJccFixup; infer_instance

instance grew_emitCallFixup {b₀ : CodeBuf} (b : CodeBuf) (id : UInt32)
    [Grew b₀ b] : Grew b₀ (emitCallFixup b id) := by
  unfold emitCallFixup; infer_instance

instance grew_emitLeaRipFixup {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg)
    (id : UInt32) [Grew b₀ b] : Grew b₀ (emitLeaRipFixup b dst id) := by
  unfold emitLeaRipFixup; infer_instance

/-! ## `X64EmitOps` helpers -/

instance grew_emitAdd64rm {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg)
    (disp : Int32) [h : Grew b₀ b] : Grew b₀ (emitAdd64rm b dst base disp) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitAdd64rm; x64_prefix)

instance grew_emitSub64rm {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg)
    (disp : Int32) [h : Grew b₀ b] : Grew b₀ (emitSub64rm b dst base disp) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitSub64rm; x64_prefix)

instance grew_emitGuessSlot {b₀ : CodeBuf} (b : CodeBuf) (dst src ctx : X64Reg) [h : Grew b₀ b] :
    Grew b₀ (emitGuessSlot b dst src ctx) := by
  unfold emitGuessSlot; infer_instance

instance grew_emitCmp64rm {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg)
    (disp : Int32) [h : Grew b₀ b] : Grew b₀ (emitCmp64rm b dst base disp) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitCmp64rm; x64_prefix)

instance grew_emitGuessTry {b₀ : CodeBuf} (b : CodeBuf) (wr : Bool) (span : UInt32) (w o : X64Reg) [h : Grew b₀ b] :
    Grew b₀ (emitGuessTry b wr span w o) := by
  unfold emitGuessTry; cases wr <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

instance grew_emitImm64Compact {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg)
    (v : UInt64) [Grew b₀ b] : Grew b₀ (emitImm64Compact b dst v) := by
  unfold emitImm64Compact; infer_instance

instance grew_emitSext32Compact {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg)
    (imm : Int32) [Grew b₀ b] : Grew b₀ (emitSext32Compact b dst imm) := by
  unfold emitSext32Compact; infer_instance

instance grew_emitLoadGuestReg {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg)
    (r : Reg) [Grew b₀ b] : Grew b₀ (emitLoadGuestReg b dst r) := by
  unfold emitLoadGuestReg; infer_instance

instance grew_emitMemLoadWidth {b₀ : CodeBuf} (b : CodeBuf) (w : MemWidth)
    (dst base : X64Reg) (disp : Int32) [Grew b₀ b] :
    Grew b₀ (emitMemLoadWidth b w dst base disp) := by
  unfold emitMemLoadWidth; cases w <;> infer_instance

instance grew_emitMemStoreWidth {b₀ : CodeBuf} (b : CodeBuf) (w : MemWidth)
    (base : X64Reg) (disp : Int32) (src : X64Reg) [Grew b₀ b] :
    Grew b₀ (emitMemStoreWidth b w base disp src) := by
  unfold emitMemStoreWidth; cases w <;> infer_instance

instance grew_resolveGuestSrc {b₀ : CodeBuf} (b : CodeBuf) (r : Reg)
    (scratch : X64Reg) [Grew b₀ b] : Grew b₀ (resolveGuestSrc b r scratch).1 := by
  unfold resolveGuestSrc; split <;> infer_instance

instance grew_emitX64FastFrameLoad {b₀ : CodeBuf} (b : CodeBuf)
    (w : MemWidth) (dst : Reg) (off : Int16) [Grew b₀ b] :
    Grew b₀ (emitX64FastFrameLoad b w dst off) := by
  unfold emitX64FastFrameLoad; infer_instance

instance grew_emitX64FastFrameStoreReg {b₀ : CodeBuf} (b : CodeBuf)
    (w : MemWidth) (src : Reg) (off : Int16) [Grew b₀ b] :
    Grew b₀ (emitX64FastFrameStoreReg b w src off) := by
  unfold emitX64FastFrameStoreReg; infer_instance

instance grew_emitX64FastFrameStoreImm {b₀ : CodeBuf} (b : CodeBuf)
    (w : MemWidth) (off : Int16) (imm : Int32) [Grew b₀ b] :
    Grew b₀ (emitX64FastFrameStoreImm b w off imm) := by
  unfold emitX64FastFrameStoreImm; cases w <;> infer_instance

instance grew_emitX64FastWinLoad {b₀ : CodeBuf} (b : CodeBuf)
    (ws : UInt8) (w : MemWidth) (dst : Reg) (delta : UInt16) [Grew b₀ b] :
    Grew b₀ (emitX64FastWinLoad b ws w dst delta) := by
  unfold emitX64FastWinLoad; infer_instance

instance grew_emitX64FastWinStoreReg {b₀ : CodeBuf} (b : CodeBuf)
    (ws : UInt8) (w : MemWidth) (src : Reg) (delta : UInt16) [Grew b₀ b] :
    Grew b₀ (emitX64FastWinStoreReg b ws w src delta) := by
  unfold emitX64FastWinStoreReg; infer_instance

instance grew_emitX64FastWinStoreImm {b₀ : CodeBuf} (b : CodeBuf)
    (ws : UInt8) (w : MemWidth) (delta : UInt16) (imm : Int32) [Grew b₀ b] :
    Grew b₀ (emitX64FastWinStoreImm b ws w delta imm) := by
  unfold emitX64FastWinStoreImm; cases w <;> infer_instance

instance grew_emitX64WinStart {b₀ : CodeBuf} (b : CodeBuf) (wReg : X64Reg)
    (baseReg : Reg) (minOff : Int32) [Grew b₀ b] :
    Grew b₀ (emitX64WinStart b wReg baseReg minOff) := by
  unfold emitX64WinStart; infer_instance

instance grew_foldl_push {b₀ : CodeBuf} (regs : List X64Reg) (b : CodeBuf)
    [h : Grew b₀ b] : Grew b₀ (regs.foldl emitPush64 b) := by
  induction regs generalizing b with
  | nil => exact h
  | cons r rs ih => exact ih (emitPush64 b r)

instance grew_foldl_pop {b₀ : CodeBuf} (regs : List X64Reg) (b : CodeBuf)
    [h : Grew b₀ b] : Grew b₀ (regs.foldl emitPop64 b) := by
  induction regs generalizing b with
  | nil => exact h
  | cons r rs ih => exact ih (emitPop64 b r)



/-- Unfold the control flow of an emitter and let instance resolution walk each branch. -/
syntax "grew_auto" : tactic
macro_rules
  | `(tactic| grew_auto) => `(tactic| first
      | infer_instance
      | (dsimp only; infer_instance)
      | (split <;> grew_auto)
      | (dsimp only; split <;> grew_auto))

/-! ## `X64EmitOps` emitters -/

instance grew_emitX64PinFrame {b₀ : CodeBuf} (b : CodeBuf) (idx : X64Reg) (bias : Nat) [Grew b₀ b] :
    Grew b₀ (emitX64PinFrame b idx bias) := by
  unfold emitX64PinFrame; grew_auto

instance grew_emitX64ConstUdiv64Plan {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (plan : Trjitt.Emit.ConstDiv.Udiv64Magic) [Grew b₀ b] :
    Grew b₀ (emitX64ConstUdiv64Plan b dst plan) := by
  unfold emitX64ConstUdiv64Plan; grew_auto

instance grew_emitX64ConstUmod64Plan {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (d : UInt64) (plan : Trjitt.Emit.ConstDiv.Udiv64Magic) [Grew b₀ b] :
    Grew b₀ (emitX64ConstUmod64Plan b dst d plan) := by
  unfold emitX64ConstUmod64Plan; grew_auto

instance grew_emitX64ConstUdiv32Plan {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (plan : Trjitt.Emit.ConstDiv.Udiv32Magic) [Grew b₀ b] :
    Grew b₀ (emitX64ConstUdiv32Plan b dst plan) := by
  unfold emitX64ConstUdiv32Plan; grew_auto

instance grew_emitX64ConstUmod32Plan {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (d : UInt32) (plan : Trjitt.Emit.ConstDiv.Udiv32Magic) [Grew b₀ b] :
    Grew b₀ (emitX64ConstUmod32Plan b dst d plan) := by
  unfold emitX64ConstUmod32Plan; grew_auto

instance grew_emitX64Lddw {b₀ : CodeBuf} (b : CodeBuf) (dst : Reg) (imm : UInt64) [Grew b₀ b] :
    Grew b₀ (emitX64Lddw b dst imm) := by
  unfold emitX64Lddw; grew_auto

instance grew_emitX64Endian {b₀ : CodeBuf} (b : CodeBuf) (kind : EndianKind) (dst : Reg) [Grew b₀ b] :
    Grew b₀ (emitX64Endian b kind dst) := by
  unfold emitX64Endian; grew_auto

instance grew_emitX64Alu64ImmPure {b₀ : CodeBuf} (ver : Version) (b : CodeBuf) (op : AluOp) (dst : X64Reg) (imm : Int32) [Grew b₀ b] :
    Grew b₀ ((emitX64Alu64ImmPure ver b op dst imm).1) := by
  unfold emitX64Alu64ImmPure; grew_auto

instance grew_emitX64Alu64RegPure {b₀ : CodeBuf} (b : CodeBuf) (op : AluOp) (dst src : X64Reg) [Grew b₀ b] :
    Grew b₀ ((emitX64Alu64RegPure b op dst src).1) := by
  unfold emitX64Alu64RegPure; grew_auto

instance grew_emitX64Cmp64Imm {b₀ : CodeBuf} (b : CodeBuf) (cond : JmpCond) (lhs : Reg) (imm : Int32) [Grew b₀ b] :
    Grew b₀ (emitX64Cmp64Imm b cond lhs imm) := by
  unfold emitX64Cmp64Imm; grew_auto

instance grew_emitX64Cmp64Reg {b₀ : CodeBuf} (b : CodeBuf) (cond : JmpCond) (lhs rhs : Reg) [Grew b₀ b] :
    Grew b₀ (emitX64Cmp64Reg b cond lhs rhs) := by
  unfold emitX64Cmp64Reg; grew_auto

instance grew_emitX64Cmp32Imm {b₀ : CodeBuf} (b : CodeBuf) (cond : JmpCond) (lhs : Reg) (imm : Int32) [Grew b₀ b] :
    Grew b₀ (emitX64Cmp32Imm b cond lhs imm) := by
  unfold emitX64Cmp32Imm; grew_auto

instance grew_emitX64Cmp32Reg {b₀ : CodeBuf} (b : CodeBuf) (cond : JmpCond) (lhs rhs : Reg) [Grew b₀ b] :
    Grew b₀ (emitX64Cmp32Reg b cond lhs rhs) := by
  unfold emitX64Cmp32Reg; grew_auto

instance grew_emitX64PubkeyEqCmp {b₀ : CodeBuf} (b : CodeBuf) (wa wb : UInt8) (da db : UInt16) [Grew b₀ b] :
    Grew b₀ (emitX64PubkeyEqCmp b wa wb da db) := by
  unfold emitX64PubkeyEqCmp; grew_auto

instance grew_emitX64MacroCuRefund {b₀ : CodeBuf} (b : CodeBuf) (tmp : X64Reg) (cc : X64Cond) (ct ca : UInt8) [Grew b₀ b] :
    Grew b₀ (emitX64MacroCuRefund b tmp cc ct ca) := by
  unfold emitX64MacroCuRefund; grew_auto

instance grew_reloadWindows {b₀ : CodeBuf} (b : CodeBuf) (c0 c1 s0 s1 : Bool) [Grew b₀ b] :
    Grew b₀ (reloadWindows b c0 c1 s0 s1) := by
  unfold reloadWindows; grew_auto

instance grew_emitAdd64rmSib {b₀ : CodeBuf} (b : CodeBuf) (dst base idx : X64Reg) (sc : Fin 4)
    (disp : Int32) [h : Grew b₀ b] : Grew b₀ (emitAdd64rmSib b dst base idx sc disp) :=
  h.pure (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitAdd64rmSib; x64_prefix)

instance grew_emitX64InitRegionSlot {b₀ : CodeBuf} (b : CodeBuf) (tblOff : Int32) (tag : Nat) (ctxBase : X64Reg) (p l : Int32) (chk : Bool) (tblBase : X64Reg) [Grew b₀ b] :
    Grew b₀ (emitX64InitRegionSlot b tblOff tag ctxBase p l chk tblBase) := by
  unfold emitX64InitRegionSlot; grew_auto

instance grew_emitX64InitRegionTables {b₀ : CodeBuf} (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) (ctxBase : X64Reg) (ro wr : Int32) (tblBase : X64Reg) [Grew b₀ b] :
    Grew b₀ (emitX64InitRegionTables ver cfg b ctxBase ro wr tblBase) := by
  unfold emitX64InitRegionTables; dsimp only [List.foldl]; infer_instance

instance grew_emitX64SubSpanChunks {b₀ : CodeBuf} (chunks : List Int32) (b : CodeBuf)
    (miss : UInt32) [h : Grew b₀ b] : Grew b₀ (emitX64SubSpanChunks b chunks miss) := by
  induction chunks generalizing b with
  | nil => exact h
  | cons c cs ih => unfold emitX64SubSpanChunks; exact ih _

instance grew_emitX64AddSpanChunks {b₀ : CodeBuf} (chunks : List Int32) (b : CodeBuf)
    [h : Grew b₀ b] : Grew b₀ (emitX64AddSpanChunks b chunks) := by
  induction chunks generalizing b with
  | nil => exact h
  | cons c cs ih => unfold emitX64AddSpanChunks; exact ih _

instance grew_emitX64IndexedWinGuard {b₀ : CodeBuf} (b : CodeBuf) (g : WindowGuardPlan) (t : Int32) (miss : UInt32) (ic sp : Bool) [Grew b₀ b] :
    Grew b₀ (emitX64IndexedWinGuard b g t miss ic sp) := by
  unfold emitX64IndexedWinGuard; grew_auto

/-! ## Emitters returning a cursor with clobber bits -/

instance grew_fst_ite {b₀ : CodeBuf} {α : Type} {c : Prop} [Decidable c] {p q : CodeBuf × α}
    [h1 : Grew b₀ p.1] [h2 : Grew b₀ q.1] : Grew b₀ (if c then p else q).1 := by
  split <;> assumption

instance grew_emitX64Alu64Imm {b₀ : CodeBuf} (ver : Version) (b : CodeBuf) (op : AluOp) (dst : Reg)
    (imm : Int32) (z o : UInt32) [Grew b₀ b] : Grew b₀ (emitX64Alu64Imm ver b op dst imm z o).1 := by
  unfold emitX64Alu64Imm
  cases op <;> dsimp only <;> first
    | infer_instance
    | (generalize Trjitt.Emit.ConstDiv.chooseUdiv64Magic _ = m
       cases m <;> dsimp only <;> infer_instance)

instance grew_emitX64Alu64Reg {b₀ : CodeBuf} (b : CodeBuf) (op : AluOp) (dst src : Reg)
    (z o : UInt32) [Grew b₀ b] : Grew b₀ (emitX64Alu64Reg b op dst src z o).1 := by
  unfold emitX64Alu64Reg
  cases op <;> dsimp only <;> infer_instance

instance grew_emitX64Alu32Imm {b₀ : CodeBuf} (ver : Version) (b : CodeBuf) (op : AluOp) (dst : Reg)
    (imm : Int32) (z o : UInt32) [Grew b₀ b] : Grew b₀ (emitX64Alu32Imm ver b op dst imm z o).1 := by
  unfold emitX64Alu32Imm
  cases op <;> dsimp only <;> first
    | infer_instance
    | (generalize Trjitt.Emit.ConstDiv.chooseUdiv32Magic _ = m
       cases m <;> dsimp only <;> infer_instance)

instance grew_emitX64Alu32Reg {b₀ : CodeBuf} (ver : Version) (b : CodeBuf) (op : AluOp)
    (dst src : Reg) (z o : UInt32) [Grew b₀ b] :
    Grew b₀ (emitX64Alu32Reg ver b op dst src z o).1 := by
  unfold emitX64Alu32Reg
  cases op <;> dsimp only <;> infer_instance

instance grew_emitX64Alu64ImmToBuf {b₀ : CodeBuf} (ver : Version) (b : CodeBuf) (op : AluOp)
    (dst : Reg) (imm : Int32) (z o : UInt32) (s0 s1 : Bool) [Grew b₀ b] :
    Grew b₀ (emitX64Alu64ImmToBuf ver b op dst imm z o s0 s1) := by
  unfold emitX64Alu64ImmToBuf; dsimp only; infer_instance

instance grew_emitX64Alu64RegToBuf {b₀ : CodeBuf} (b : CodeBuf) (op : AluOp) (dst src : Reg)
    (z o : UInt32) (s0 s1 : Bool) [Grew b₀ b] :
    Grew b₀ (emitX64Alu64RegToBuf b op dst src z o s0 s1) := by
  unfold emitX64Alu64RegToBuf; dsimp only; infer_instance

instance grew_emitX64Alu32ImmToBuf {b₀ : CodeBuf} (ver : Version) (b : CodeBuf) (op : AluOp)
    (dst : Reg) (imm : Int32) (z o : UInt32) (s0 s1 : Bool) [Grew b₀ b] :
    Grew b₀ (emitX64Alu32ImmToBuf ver b op dst imm z o s0 s1) := by
  unfold emitX64Alu32ImmToBuf; dsimp only; infer_instance

instance grew_emitX64Alu32RegToBuf {b₀ : CodeBuf} (ver : Version) (b : CodeBuf) (op : AluOp)
    (dst src : Reg) (z o : UInt32) (s0 s1 : Bool) [Grew b₀ b] :
    Grew b₀ (emitX64Alu32RegToBuf ver b op dst src z o s0 s1) := by
  unfold emitX64Alu32RegToBuf; dsimp only; infer_instance

/-! ## Slow-path memory access: the `rel8` skip over the fault path is patched in place -/

instance grew_emitCheckedLoadPtr {b₀ : CodeBuf} (b : CodeBuf) (w : MemWidth) (src : Reg)
    (disp : Int32) (t f : UInt32) [Grew b₀ b] : Grew b₀ (emitCheckedLoadPtr b w src disp t f) := by
  unfold emitCheckedLoadPtr; dsimp only; infer_instance

instance grew_emitX64SlowLoad {b₀ : CodeBuf} (b : CodeBuf) (w : MemWidth) (dst src : Reg)
    (off : Int16) (t f : UInt32) [Grew b₀ b] : Grew b₀ (emitX64SlowLoad b w dst src off t f) := by
  unfold emitX64SlowLoad; dsimp only; infer_instance

instance grew_emitX64SlowStoreReg {b₀ : CodeBuf} (b : CodeBuf) (w : MemWidth) (dst src : Reg)
    (off : Int16) (t f : UInt32) [Grew b₀ b] :
    Grew b₀ (emitX64SlowStoreReg b w dst src off t f) := by
  unfold emitX64SlowStoreReg; dsimp only; infer_instance

instance grew_emitX64SlowStoreImm {b₀ : CodeBuf} (b : CodeBuf) (w : MemWidth) (dst : Reg)
    (off : Int16) (imm : Int32) (t f : UInt32) [Grew b₀ b] :
    Grew b₀ (emitX64SlowStoreImm b w dst off imm t f) := by
  unfold emitX64SlowStoreImm
  cases w <;> dsimp only <;> infer_instance

instance grew_fst_dite {b₀ : CodeBuf} {α : Type} {c : Prop} [Decidable c] {p : c → CodeBuf × α}
    {q : ¬ c → CodeBuf × α} [h1 : ∀ h, Grew b₀ (p h).1] [h2 : ∀ h, Grew b₀ (q h).1] :
    Grew b₀ (if h : c then p h else q h).1 := by
  split
  · exact h1 _
  · exact h2 _

instance grew_emitX64MacroStraightLine {b₀ : CodeBuf} (b : CodeBuf) (kind : MacroKind)
    (ct ca : UInt8) (r0 r1 r2 r3 : UInt8) (a0 a1 : UInt32) [Grew b₀ b] :
    Grew b₀ (emitX64MacroStraightLine b kind ct ca r0 r1 r2 r3 a0 a1).1 := by
  unfold emitX64MacroStraightLine
  cases kind <;> dsimp only <;> first
    | infer_instance
    | (generalize Trjitt.Emit.ConstDiv.chooseUdiv64Magic _ = m
       cases m <;> dsimp only <;> infer_instance)
    | (generalize Trjitt.Emit.ConstDiv.chooseUdiv32Magic _ = m
       cases m <;> dsimp only <;> infer_instance)
    | ((repeat' split) <;> infer_instance)

instance grew_emitX64MacroStraightLineToBuf {b₀ : CodeBuf} (b : CodeBuf) (kind : MacroKind)
    (ct ca : UInt8) (r0 r1 r2 r3 : UInt8) (a0 a1 : UInt32) (s0 s1 : Bool) [Grew b₀ b] :
    Grew b₀ (emitX64MacroStraightLineToBuf b kind ct ca r0 r1 r2 r3 a0 a1 s0 s1) := by
  unfold emitX64MacroStraightLineToBuf; dsimp only; infer_instance

/-! ## Bytes appended through `withBytes` -/

/-- `y` is `x` with bytes appended. -/
class Appended (x y : ByteArray) : Prop where
  pre : CodeBuf.IsPrefix x y

instance Appended.refl (x : ByteArray) : Appended x x := ⟨CodeBuf.IsPrefix.refl x⟩

instance Appended.push {x y : ByteArray} (v : UInt8) [h : Appended x y] : Appended x (y.push v) :=
  ⟨pfx_push v h.pre⟩

instance Appended.pushMemRMFast {x y : ByteArray} (f : Nat) (base : X64Reg) (disp : Int32)
    [h : Appended x y] : Appended x (pushMemRMFast y f base disp) :=
  ⟨by rw [← pushMemRM_eq_fast]; exact pfx_pushMemRM f base disp h.pre⟩

instance grew_appended {b₀ b : CodeBuf} (y : ByteArray) [h : Grew b₀ b]
    [hp : Appended b.bytes y] : Grew b₀ ⟨y, b.pcOffs, b.fixupData⟩ :=
  h.pure rfl hp.pre

instance grew_withBytes_appended {b₀ b : CodeBuf} (f : ByteArray → ByteArray) [h : Grew b₀ b]
    [hp : Appended b.bytes (f b.bytes)] : Grew b₀ (b.withBytes f) := by
  rcases b with ⟨bytes, pcs, fx⟩
  exact grew_appended (b := ⟨bytes, pcs, fx⟩) (f bytes)

instance grew_withBytes_patched {b₀ b : CodeBuf} (f : ByteArray → ByteArray) [h : Grew b₀ b]
    [hp : Patched b₀.bytes.size b.bytes (f b.bytes)] : Grew b₀ (b.withBytes f) := by
  rcases b with ⟨bytes, pcs, fx⟩
  exact grew_patched (b := ⟨bytes, pcs, fx⟩) (f bytes)

/-! ## `X64Emit` buffer emitters -/

instance grew_emitX64Prologue {b₀ : CodeBuf} (b : CodeBuf) (e r : UInt32) (f : Bool) (bias : Nat)
    [Grew b₀ b] : Grew b₀ (emitX64Prologue b e r f bias) := by
  unfold emitX64Prologue; dsimp only; infer_instance

instance grew_emitX64Entry {b₀ : CodeBuf} (ir : PackedIrProg) (t : FixedTargets) (e : UInt32) (f : Bool)
    (b : CodeBuf) [Grew b₀ b] : Grew b₀ (emitX64Entry ir t e f b) := by
  unfold emitX64Entry emitX64EmptyEntry; dsimp only; split <;> infer_instance

instance grew_emitX64EpilogueCommon {b₀ : CodeBuf} (b : CodeBuf) [Grew b₀ b] :
    Grew b₀ (emitX64EpilogueCommon b) := by
  unfold emitX64EpilogueCommon; dsimp only; infer_instance

instance grew_emitX64FaultShared {b₀ : CodeBuf} (b : CodeBuf) (t : FixedTargets) [Grew b₀ b] :
    Grew b₀ (emitX64FaultShared b t) := by
  unfold emitX64FaultShared; dsimp only; infer_instance

instance grew_emitColdTransfer {b₀ : CodeBuf} (b : CodeBuf) (pc cu short wide : UInt32)
    (isCall : Bool) [Grew b₀ b] : Grew b₀ (emitColdTransfer b pc cu short wide isCall) := by
  unfold emitColdTransfer
  cases isCall <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

instance grew_emitSpentArgs {b₀ : CodeBuf} (b : CodeBuf) (pc : UInt32) [Grew b₀ b] : Grew b₀ (emitSpentArgs b pc) := by
  unfold emitSpentArgs; infer_instance

instance grew_emitSpentGate {b₀ : CodeBuf} (b : CodeBuf) (t : FixedTargets) (pc : UInt32) [Grew b₀ b] : Grew b₀ (emitSpentGate b t pc) := by
  unfold emitSpentGate; infer_instance

instance grew_emitShortGate {b₀ : CodeBuf} (b : CodeBuf) (t : FixedTargets) (pc : UInt32) (n : Nat) [Grew b₀ b] :
    Grew b₀ (emitShortGate b t pc n) := by
  unfold emitShortGate; infer_instance

instance grew_emitRung {b₀ : CodeBuf} (b : CodeBuf) (t : FixedTargets) (k : Nat) (pc next : UInt32) [Grew b₀ b] :
    Grew b₀ (emitRung b t k pc next) := by
  unfold emitRung; dsimp only; infer_instance

/-- The `jle` over the partial-refund path is patched once the landing is known. -/
instance grew_emitX64OocPureShared {b₀ : CodeBuf} (b : CodeBuf) (t : FixedTargets) [Grew b₀ b] :
    Grew b₀ (emitX64OocPureShared b t) := by
  unfold emitX64OocPureShared; dsimp only; infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Three forward `rel32` displacements are patched once their landings are known. -/
instance grew_emitX64SyscallTramp {b₀ : CodeBuf} (b : CodeBuf) (t : FixedTargets) [Grew b₀ b] :
    Grew b₀ (emitX64SyscallTramp b t) := by
  unfold emitX64SyscallTramp; dsimp only; infer_instance

theorem grew_pieces (l s : UInt32) (is : List X64CallKit.Item) : ∀ b : CodeBuf, Grew b (is.foldl (X64MemRoutine.emitPiece l s) b) := by
  induction is with
  | nil => exact fun b => Grew.refl b
  | cons i is ih =>
    refine fun b => Grew.trans ?_ (ih _)
    cases i <;> (simp only [X64MemRoutine.emitPiece]; infer_instance)

theorem grew_pieces3 (l s tl : UInt32) (is : List X64CallKit.Item) :
    ∀ b : CodeBuf, Grew b (is.foldl (X64MemRoutine.emitPiece3 l s tl) b) := by
  induction is with
  | nil => exact fun b => Grew.refl b
  | cons i is ih =>
    refine fun b => Grew.trans ?_ (ih _)
    cases i <;> (simp only [X64MemRoutine.emitPiece3]; infer_instance)

theorem front_first (b : CodeBuf) (l s tl : UInt32) :
    Grew (emitX64List b (Trjitt.Emit.X64Encoder.mov64rm rdx rsp 16)) (X64MemRoutine.emitX64MemFront b l s tl) := by
  have e : X64MemRoutine.frontCode = .ins (Trjitt.Emit.X64Encoder.mov64rm rdx rsp 16) :: X64MemRoutine.frontCode.tail := by
    unfold X64MemRoutine.frontCode X64MemRoutine.frontItems X64MemRoutine.gateItems
    simp only [List.cons_append, List.tail_cons]
  unfold X64MemRoutine.emitX64MemFront
  rw [e, List.foldl_cons]
  exact grew_pieces3 _ _ _ _ _

instance grew_emitSyscallFront {b₀ : CodeBuf} (cfg : AgaveConfig) (b : CodeBuf) (t : FixedTargets) [h : Grew b₀ b] :
    Grew b₀ (emitSyscallFront cfg b t) := by
  unfold emitSyscallFront
  split
  · exact h
  · exact h.trans (grew_pieces3 _ _ _ _ b)

theorem grew_foldl {b₀ : CodeBuf} (f : CodeBuf → X64Reg → CodeBuf) (hf : ∀ b r, Grew b (f b r)) :
    ∀ (l : List X64Reg) (b : CodeBuf), Grew b₀ b → Grew b₀ (l.foldl f b)
  | [], _, h => h
  | r :: l, b, h => grew_foldl f hf l (f b r) (h.trans (hf b r))

instance grew_emitX64ExitPopRet {b₀ : CodeBuf} (n : Nat) (step : Int32) (b : CodeBuf) [Grew b₀ b] :
    Grew b₀ (emitX64ExitPopRet n step b) := by
  unfold emitX64ExitPopRet; dsimp only
  haveI := grew_foldl (b₀ := b₀) emitPop64 (fun b r => inferInstance) (heldRegs n).reverse _
    (inferInstance : Grew b₀ (emitAlu64ri32 (if backStep n step == 0 then b else emitAlu64ri32 b .sub rbp (backStep n step)) .add rsp (frameGap n)))
  infer_instance

instance grew_emitX64CalleeFrame {b₀ : CodeBuf} (n : Nat) (step : Int32) (b : CodeBuf)
    [Grew b₀ b] : Grew b₀ (emitX64CalleeFrame n step b) := by
  unfold emitX64CalleeFrame; dsimp only
  haveI := grew_foldl (b₀ := b₀) emitPush64 (fun b r => inferInstance) (heldRegs n) b inferInstance
  infer_instance

instance grew_emitX64CalleePrologue {b₀ : CodeBuf} (n : Nat) (ver : Version) (cfg : AgaveConfig)
    (fault : UInt32) (b : CodeBuf) [Grew b₀ b] :
    Grew b₀ (emitX64CalleePrologue n ver cfg fault b) := by
  unfold emitX64CalleePrologue; dsimp only; infer_instance

/-- A conditional exit with a refund skips the refund and the jump with a `rel8` branch
    patched once both are emitted. -/
instance grew_emitBranchWithOptionalRefund {b₀ : CodeBuf} (b : CodeBuf) (cc : Option X64Cond)
    (tid : UInt32) (refund : Nat) (target : UInt32) [Grew b₀ b] :
    Grew b₀ (emitBranchWithOptionalRefund b cc tid refund target) := by
  unfold emitBranchWithOptionalRefund
  cases cc <;> dsimp only <;> infer_instance

instance grew_emitSsePubkey {b₀ : CodeBuf} (b : CodeBuf) (wa wb : UInt8) (da db : UInt16)
    [Grew b₀ b] : Grew b₀ (emitSsePubkey b wa wb da db) := by
  unfold emitSsePubkey; dsimp only; infer_instance

/-! ## `X64ColdStepper` call sequence and entries -/

instance grew_lookupCallPc {b₀ : CodeBuf} (b : CodeBuf) (pc : X64Reg) (table : UInt32)
    [Grew b₀ b] : Grew b₀ (X64ColdStepper.lookupCallPc b pc table) := by
  unfold X64ColdStepper.lookupCallPc; dsimp only; infer_instance

instance grew_emitX64TargetCheck {b₀ : CodeBuf} (b : CodeBuf) (ok : X64Cond) (epi : UInt32) [Grew b₀ b] :
    Grew b₀ (emitX64TargetCheck b ok epi) := by
  unfold emitX64TargetCheck; dsimp only; infer_instance

instance grew_emitX64CallxStub {b₀ : CodeBuf} (b : CodeBuf) (step maxD : Int32) (tv ns : UInt64) (t : FixedTargets)
    [Grew b₀ b] : Grew b₀ (emitX64CallxStub b step maxD tv ns t) := by
  unfold emitX64CallxStub; dsimp only; infer_instance

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The two `rel8` branches around the direct-leader path are patched in place. -/
instance grew_emitX64RsbCallPcTableSeq {b₀ : CodeBuf} (ver : Version) (cfg : AgaveConfig)
    (b : CodeBuf) (t m : UInt32) [Grew b₀ b] :
    Grew b₀ (X64ColdStepper.emitX64RsbCallPcTableSeq ver cfg b t m) := by
  unfold X64ColdStepper.emitX64RsbCallPcTableSeq; dsimp only; infer_instance

instance grew_emitX64ColdOocEntry {b₀ : CodeBuf} (b : CodeBuf) (t : UInt32) [Grew b₀ b] :
    Grew b₀ (X64ColdStepper.emitX64ColdOocEntry b t) := by
  unfold X64ColdStepper.emitX64ColdOocEntry; dsimp only; infer_instance

instance grew_emitX64ColdDeoptEntry {b₀ : CodeBuf} (b : CodeBuf) (t : UInt32) [Grew b₀ b] :
    Grew b₀ (X64ColdStepper.emitX64ColdDeoptEntry b t) := by
  unfold X64ColdStepper.emitX64ColdDeoptEntry; dsimp only; infer_instance

instance grew_emitX64ColdMidEntry {b₀ : CodeBuf} (b : CodeBuf) (t : UInt32) [Grew b₀ b] :
    Grew b₀ (X64ColdStepper.emitX64ColdMidEntry b t) := by
  unfold X64ColdStepper.emitX64ColdMidEntry; dsimp only; infer_instance

#trjitt_verify_axioms Grew.trans
#trjitt_verify_axioms Grew.pure
#trjitt_verify_axioms Grew.push
#trjitt_verify_axioms grew_patched
#trjitt_verify_axioms grew_emitRel32Fixup_fixed
#trjitt_verify_axioms grew_emitJmpRelaxFixup
#trjitt_verify_axioms grew_emitJccRelaxFixup
#trjitt_verify_axioms grew_emitBackEdge
#trjitt_verify_axioms grew_emitLocalBranch
#trjitt_verify_axioms grew_emitMov64rmSib
#trjitt_verify_axioms grew_emitX64Alu64ImmToBuf
#trjitt_verify_axioms grew_emitX64Alu64RegToBuf
#trjitt_verify_axioms grew_emitX64Alu32ImmToBuf
#trjitt_verify_axioms grew_emitX64Alu32RegToBuf
#trjitt_verify_axioms grew_emitX64MacroStraightLineToBuf
#trjitt_verify_axioms grew_emitX64SlowLoad
#trjitt_verify_axioms grew_emitX64SlowStoreReg
#trjitt_verify_axioms grew_emitX64SlowStoreImm
#trjitt_verify_axioms grew_emitX64Prologue
#trjitt_verify_axioms grew_emitX64Entry
#trjitt_verify_axioms grew_emitX64EpilogueCommon
#trjitt_verify_axioms grew_emitX64FaultShared
#trjitt_verify_axioms grew_emitX64OocPureShared
#trjitt_verify_axioms grew_emitX64SyscallTramp
#trjitt_verify_axioms grew_emitX64CalleePrologue
#trjitt_verify_axioms grew_emitBranchWithOptionalRefund
#trjitt_verify_axioms grew_emitX64InitRegionTables
#trjitt_verify_axioms grew_emitX64RsbCallPcTableSeq

end Trjitt.Backend.X64DriverWalk
