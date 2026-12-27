import Trjitt.Backend.X64LazyLinkProofs

/-!
# Append-only emission: `Appends`

`Appends P b b'` says `b'` is `b` with code appended, and every fixup recorded on the way
targets an id satisfying `P`. It is closed under composition, holds for every x86-64 encoder
of `X64CodeBuf`, and yields `CodeBufExtends` and `CodeBufFixupsWf` for the result once the
result is known to be shorter than 4 GiB (a fixup stores its patch offset in 32 bits).
Instances let type-class resolution walk a nest of emitter applications.
-/

namespace Trjitt.Backend.X64Lazy
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Emit.X64Encoder
open X64IsaLemmas X64Emit X64CodeBuf X64EmitOps
open Trjitt.Backend.TargetCfgSim
open ZellicX86 (Byte)

class Appends (P : UInt32 → Prop) (b b' : CodeBuf) : Prop where
  pre : CodeBuf.IsPrefix b.bytes b'.bytes
  fix : ∃ tail : List Fixup, b'.fixups.toList = b.fixups.toList ++ tail ∧
    (∀ f ∈ tail, P f.2.1) ∧
    (b'.bytes.size < 2 ^ 32 →
      (∀ f ∈ tail, b.bytes.size ≤ f.1.toNat ∧ f.1.toNat + 4 ≤ b'.bytes.size) ∧
      FixupListSorted tail)

/-- A target id the fixups of an emitter are allowed to name. -/
class IdOk (P : UInt32 → Prop) (id : UInt32) : Prop where
  ok : P id

instance (id : UInt32) : IdOk (fun _ => True) id := ⟨trivial⟩

namespace Appends

instance refl (P : UInt32 → Prop) (b : CodeBuf) : Appends P b b where
  pre := CodeBuf.IsPrefix.refl _
  fix := ⟨[], by simp, (fun _ h => by cases h),
    fun _ => ⟨(fun _ h => by cases h), List.Pairwise.nil⟩⟩

theorem trans {P : UInt32 → Prop} {b₁ b₂ b₃ : CodeBuf} (h₁ : Appends P b₁ b₂)
    (h₂ : Appends P b₂ b₃) : Appends P b₁ b₃ where
  pre := h₁.pre.trans h₂.pre
  fix := by
    obtain ⟨t1, e1, p1, w1⟩ := h₁.fix
    obtain ⟨t2, e2, p2, w2⟩ := h₂.fix
    refine ⟨t1 ++ t2, by rw [e2, e1, List.append_assoc], fun f hf => ?_, fun hs => ?_⟩
    · rcases List.mem_append.mp hf with h | h
      · exact p1 f h
      · exact p2 f h
    · have hle := h₂.pre.1
      obtain ⟨b1, s1⟩ := w1 (by omega)
      obtain ⟨b2, s2⟩ := w2 hs
      have hle1 := h₁.pre.1
      refine ⟨fun f hf => ?_, s1.append s2 (fun f hf g hg => ?_)⟩
      · rcases List.mem_append.mp hf with h | h
        · have := b1 f h; omega
        · have := b2 f h; omega
      · have := b1 f hf; have := b2 g hg; omega

theorem of_prefix {P : UInt32 → Prop} {b b' : CodeBuf} (hfx : b'.fixupData = b.fixupData)
    (hpre : CodeBuf.IsPrefix b.bytes b'.bytes) : Appends P b b' where
  pre := hpre
  fix := ⟨[], by simp [CodeBuf.fixups, hfx], (fun _ h => by cases h),
    fun _ => ⟨(fun _ h => by cases h), List.Pairwise.nil⟩⟩

theorem mono {P Q : UInt32 → Prop} {b b' : CodeBuf} (hPQ : ∀ i, P i → Q i) (h : Appends P b b') :
    Appends Q b b' where
  pre := h.pre
  fix := by
    obtain ⟨t, e, p, w⟩ := h.fix
    exact ⟨t, e, fun f hf => hPQ _ (p f hf), w⟩

theorem size_le {P : UInt32 → Prop} {b b' : CodeBuf} (h : Appends P b b') :
    b.bytes.size ≤ b'.bytes.size := h.pre.1

theorem «extends» {P : UInt32 → Prop} {b b' : CodeBuf} (h : Appends P b b')
    (hs : b'.bytes.size < 2 ^ 32) : CodeBufExtends b b' := by
  obtain ⟨t, e, _, w⟩ := h.fix
  exact ⟨h.pre, t, e, fun f hf => ((w hs).1 f hf).1⟩

theorem wf {P : UInt32 → Prop} {b b' : CodeBuf} (h : Appends P b b')
    (hs : b'.bytes.size < 2 ^ 32) (hw : CodeBufFixupsWf b) : CodeBufFixupsWf b' := by
  obtain ⟨t, e, _, w⟩ := h.fix
  obtain ⟨hb, hsort⟩ := w hs
  have hle := h.pre.1
  constructor
  · intro f hf
    rw [e] at hf
    rcases List.mem_append.mp hf with h1 | h1
    · have := hw.inBounds f h1; omega
    · exact (hb f h1).2
  · rw [e]
    exact hw.sorted.append hsort (fun f hf g hg => by
      have := hw.inBounds f hf; have := (hb g hg).1; omega)

/-- Every fixup of the result is an old one or targets an allowed id. -/
theorem ids {P : UInt32 → Prop} {b b' : CodeBuf} (h : Appends P b b') :
    ∀ f ∈ b'.fixups.toList, f ∈ b.fixups.toList ∨ P f.2.1 := by
  obtain ⟨t, e, p, _⟩ := h.fix
  intro f hf
  rw [e] at hf
  rcases List.mem_append.mp hf with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (p f h1)

/-- An emitter that may name no target records no fixup. -/
theorem fixups_eq {b b' : CodeBuf} (h : Appends (fun _ => False) b b') : b'.fixups = b.fixups := by
  obtain ⟨t, e, p, _⟩ := h.fix
  have : t = [] := List.eq_nil_iff_forall_not_mem.mpr fun f hf => p f hf
  rw [this, List.append_nil] at e
  exact Array.toList_inj.mp e

end Appends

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
    | with_reducible apply pfx_push)))

/-! ## Every `X64CodeBuf` encoder appends -/

instance appends_emitX64List {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (bs : List Byte)
    [h : Appends P b₀ b] : Appends P b₀ (emitX64List b bs) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitX64List; x64_prefix))

instance appends_emitMovqXmmFromGpr {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (xmm : UInt8) (gpr : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitMovqXmmFromGpr b xmm gpr) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovqXmmFromGpr; x64_prefix))

instance appends_emitMovqGprFromXmm {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (gpr : X64Reg) (xmm : UInt8)
    [h : Appends P b₀ b] : Appends P b₀ (emitMovqGprFromXmm b gpr xmm) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovqGprFromXmm; x64_prefix))

instance appends_emitMov64rr {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitMov64rr b dst src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov64rr; x64_prefix))

instance appends_emitMov32rr {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitMov32rr b dst src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov32rr; x64_prefix))

instance appends_emitMov64ri {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : UInt64)
    [h : Appends P b₀ b] : Appends P b₀ (emitMov64ri b dst imm) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov64ri; x64_prefix))

instance appends_emitMov64ri32 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : Int32)
    [h : Appends P b₀ b] : Appends P b₀ (emitMov64ri32 b dst imm) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov64ri32; x64_prefix))

instance appends_emitMov32ri {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : UInt32)
    [h : Appends P b₀ b] : Appends P b₀ (emitMov32ri b dst imm) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov32ri; x64_prefix))

instance appends_emitMovsxd {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitMovsxd b dst src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovsxd; x64_prefix))

instance appends_emitMovzx8_64 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitMovzx8_64 b dst src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovzx8_64; x64_prefix))

instance appends_emitMovzx16_64 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitMovzx16_64 b dst src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovzx16_64; x64_prefix))

instance appends_emitMovsx8_64 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitMovsx8_64 b dst src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovsx8_64; x64_prefix))

instance appends_emitMovsx16_64 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitMovsx16_64 b dst src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovsx16_64; x64_prefix))

instance appends_emitSetcc8r {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (cc : X64Cond) (dst : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitSetcc8r b cc dst) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitSetcc8r; x64_prefix))

instance appends_emitMov64rm {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg) (disp : Int32)
    [h : Appends P b₀ b] : Appends P b₀ (emitMov64rm b dst base disp) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov64rm; x64_prefix))

instance appends_emitMov32rm {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg) (disp : Int32)
    [h : Appends P b₀ b] : Appends P b₀ (emitMov32rm b dst base disp) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov32rm; x64_prefix))

instance appends_emitMovzx8rm {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg) (disp : Int32)
    [h : Appends P b₀ b] : Appends P b₀ (emitMovzx8rm b dst base disp) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovzx8rm; x64_prefix))

instance appends_emitMovzx16rm {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg) (disp : Int32)
    [h : Appends P b₀ b] : Appends P b₀ (emitMovzx16rm b dst base disp) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovzx16rm; x64_prefix))

instance appends_emitMov64rmSib {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst base idx : X64Reg) (scaleLog2 : Fin 4) (disp : Int32)
    [h : Appends P b₀ b] : Appends P b₀ (emitMov64rmSib b dst base idx scaleLog2 disp) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov64rmSib; x64_prefix))

instance appends_emitMov64mr {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitMov64mr b base disp src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov64mr; x64_prefix))

instance appends_emitMov32mr {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitMov32mr b base disp src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov32mr; x64_prefix))

instance appends_emitMov16mr {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitMov16mr b base disp src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov16mr; x64_prefix))

instance appends_emitMov8mr {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitMov8mr b base disp src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov8mr; x64_prefix))

instance appends_emitMov32mi {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (base : X64Reg) (disp : Int32) (imm : UInt32)
    [h : Appends P b₀ b] : Appends P b₀ (emitMov32mi b base disp imm) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov32mi; x64_prefix))

instance appends_emitMov64mi {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (base : X64Reg) (disp : Int32) (imm : Int32)
    [h : Appends P b₀ b] : Appends P b₀ (emitMov64mi b base disp imm) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov64mi; x64_prefix))

instance appends_emitXor64rm {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg) (disp : Int32)
    [h : Appends P b₀ b] : Appends P b₀ (emitXor64rm b dst base disp) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitXor64rm; x64_prefix))

instance appends_emitAlu64rr {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (op : X64AluOp) (dst src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitAlu64rr b op dst src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitAlu64rr; x64_prefix))

instance appends_emitAlu32rr {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (op : X64AluOp) (dst src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitAlu32rr b op dst src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitAlu32rr; x64_prefix))

instance appends_emitAlu64ri32 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (op : X64AluOp) (dst : X64Reg) (imm : Int32)
    [h : Appends P b₀ b] : Appends P b₀ (emitAlu64ri32 b op dst imm) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitAlu64ri32; x64_prefix))

instance appends_emitAlu32ri32 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (op : X64AluOp) (dst : X64Reg) (imm : Int32)
    [h : Appends P b₀ b] : Appends P b₀ (emitAlu32ri32 b op dst imm) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitAlu32ri32; x64_prefix))

instance appends_emitAdc64rr {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitAdc64rr b dst src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitAdc64rr; x64_prefix))

instance appends_emitSbb64rr {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitSbb64rr b dst src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitSbb64rr; x64_prefix))

instance appends_emitAdc64ri8 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : Int8)
    [h : Appends P b₀ b] : Appends P b₀ (emitAdc64ri8 b dst imm) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitAdc64ri8; x64_prefix))

instance appends_emitSbb64ri8 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : Int8)
    [h : Appends P b₀ b] : Appends P b₀ (emitSbb64ri8 b dst imm) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitSbb64ri8; x64_prefix))

instance appends_emitCmovcc64rr {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (cc : X64Cond) (dst src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitCmovcc64rr b cc dst src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitCmovcc64rr; x64_prefix))

instance appends_emitTest64rr {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (x y : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitTest64rr b x y) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitTest64rr; x64_prefix))

instance appends_emitTest32rr {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (x y : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitTest32rr b x y) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitTest32rr; x64_prefix))

instance appends_emitTest64ri32 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (x : X64Reg) (imm : Int32)
    [h : Appends P b₀ b] : Appends P b₀ (emitTest64ri32 b x imm) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitTest64ri32; x64_prefix))

instance appends_emitTest32ri32 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (x : X64Reg) (imm : UInt32)
    [h : Appends P b₀ b] : Appends P b₀ (emitTest32ri32 b x imm) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitTest32ri32; x64_prefix))

instance appends_emitNeg64 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitNeg64 b dst) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitNeg64; x64_prefix))

instance appends_emitNeg32 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitNeg32 b dst) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitNeg32; x64_prefix))

instance appends_emitImul64rr {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitImul64rr b dst src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitImul64rr; x64_prefix))

instance appends_emitImul32rr {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitImul32rr b dst src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitImul32rr; x64_prefix))

instance appends_emitImul64rri32 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg) (imm : Int32)
    [h : Appends P b₀ b] : Appends P b₀ (emitImul64rri32 b dst src imm) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitImul64rri32; x64_prefix))

instance appends_emitImul32rri32 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg) (imm : Int32)
    [h : Appends P b₀ b] : Appends P b₀ (emitImul32rri32 b dst src imm) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitImul32rri32; x64_prefix))

instance appends_emitMul64 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitMul64 b src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMul64; x64_prefix))

instance appends_emitImul64Wide {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitImul64Wide b src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitImul64Wide; x64_prefix))

instance appends_emitDiv64 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitDiv64 b src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitDiv64; x64_prefix))

instance appends_emitIdiv64 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitIdiv64 b src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitIdiv64; x64_prefix))

instance appends_emitDiv32 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitDiv32 b src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitDiv32; x64_prefix))

instance appends_emitIdiv32 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (src : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitIdiv32 b src) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitIdiv32; x64_prefix))

instance appends_emitCqo {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) 
    [h : Appends P b₀ b] : Appends P b₀ (emitCqo b ) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitCqo; x64_prefix))

instance appends_emitCdq {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) 
    [h : Appends P b₀ b] : Appends P b₀ (emitCdq b ) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitCdq; x64_prefix))

instance appends_emitShift64cl {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitShift64cl b op dst) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitShift64cl; x64_prefix))

instance appends_emitShift32cl {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitShift32cl b op dst) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitShift32cl; x64_prefix))

instance appends_emitShift64imm {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8)
    [h : Appends P b₀ b] : Appends P b₀ (emitShift64imm b op dst imm) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitShift64imm; x64_prefix))

instance appends_emitShift32imm {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8)
    [h : Appends P b₀ b] : Appends P b₀ (emitShift32imm b op dst imm) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitShift32imm; x64_prefix))

instance appends_emitRor64ri8 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : UInt8)
    [h : Appends P b₀ b] : Appends P b₀ (emitRor64ri8 b dst imm) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitRor64ri8; x64_prefix))

instance appends_emitRor32ri8 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : UInt8)
    [h : Appends P b₀ b] : Appends P b₀ (emitRor32ri8 b dst imm) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitRor32ri8; x64_prefix))

instance appends_emitRor16imm {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : UInt8)
    [h : Appends P b₀ b] : Appends P b₀ (emitRor16imm b dst imm) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitRor16imm; x64_prefix))

instance appends_emitBswap64 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitBswap64 b dst) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitBswap64; x64_prefix))

instance appends_emitBswap32 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitBswap32 b dst) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitBswap32; x64_prefix))

instance appends_emitLeaRipRel {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (disp : Int32)
    [h : Appends P b₀ b] : Appends P b₀ (emitLeaRipRel b dst disp) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitLeaRipRel; x64_prefix))

instance appends_emitLea64Disp {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg) (disp : Int32)
    [h : Appends P b₀ b] : Appends P b₀ (emitLea64Disp b dst base disp) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitLea64Disp; x64_prefix))

instance appends_emitLea64Sib {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst base idx : X64Reg) (scaleLog2 : Fin 4) (disp : Int32)
    [h : Appends P b₀ b] : Appends P b₀ (emitLea64Sib b dst base idx scaleLog2 disp) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitLea64Sib; x64_prefix))

instance appends_emitJmpRel8 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (off : Int8)
    [h : Appends P b₀ b] : Appends P b₀ (emitJmpRel8 b off) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitJmpRel8; x64_prefix))

instance appends_emitJmpRel32 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (off : Int32)
    [h : Appends P b₀ b] : Appends P b₀ (emitJmpRel32 b off) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitJmpRel32; x64_prefix))

instance appends_emitJmpReg {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (tgt : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitJmpReg b tgt) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitJmpReg; x64_prefix))

instance appends_emitJccRel8 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (cc : X64Cond) (off : Int8)
    [h : Appends P b₀ b] : Appends P b₀ (emitJccRel8 b cc off) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitJccRel8; x64_prefix))

instance appends_emitJccRel32 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (cc : X64Cond) (off : Int32)
    [h : Appends P b₀ b] : Appends P b₀ (emitJccRel32 b cc off) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitJccRel32; x64_prefix))

instance appends_emitPush64 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (r : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitPush64 b r) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitPush64; x64_prefix))

instance appends_emitPop64 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (r : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitPop64 b r) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitPop64; x64_prefix))

instance appends_emitCallRel32 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (off : Int32)
    [h : Appends P b₀ b] : Appends P b₀ (emitCallRel32 b off) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitCallRel32; x64_prefix))

instance appends_emitCallReg {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (tgt : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitCallReg b tgt) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitCallReg; x64_prefix))

instance appends_emitRet {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) 
    [h : Appends P b₀ b] : Appends P b₀ (emitRet b ) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitRet; x64_prefix))

instance appends_emitNop {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) 
    [h : Appends P b₀ b] : Appends P b₀ (emitNop b ) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitNop; x64_prefix))


/-! ## Primitive appends, fixups and branches of the emitters -/

instance appends_emitU8 {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (v : UInt8)
    [h : Appends P b₀ b] : Appends P b₀ (b.emitU8 v) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl) (CodeBuf.isPrefix_emitU8 b v))

instance appends_emitU16LE {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (v : UInt16)
    [h : Appends P b₀ b] : Appends P b₀ (b.emitU16LE v) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl) (CodeBuf.isPrefix_emitU16LE b v))

instance appends_emitU32LE {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (v : UInt32)
    [h : Appends P b₀ b] : Appends P b₀ (b.emitU32LE v) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl) (CodeBuf.isPrefix_emitU32LE b v))

instance appends_emitRel32Fixup {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (id : UInt32)
    (kind : UInt8) [h : Appends P b₀ b] [hid : IdOk P id] :
    Appends P b₀ (b.emitRel32Fixup id kind) :=
  h.trans
    { pre := CodeBuf.isPrefix_emitRel32Fixup b id kind
      fix := by
        have hsz : (b.emitRel32Fixup id kind).bytes.size = b.bytes.size + 4 := by
          simp [CodeBuf.emitRel32Fixup, CodeBuf.emitU32LE, ByteArray.size_push, Nat.add_assoc]
        have hfx : (b.emitRel32Fixup id kind).fixups = b.fixups.push (b.bytes.size.toUInt32, id, kind) :=
          CodeBuf.toArray_pushFixup b.fixupData _ _ _
        refine ⟨[(b.bytes.size.toUInt32, id, kind)], by rw [hfx, Array.toList_push],
          (fun f hf => by rw [List.mem_singleton] at hf; subst hf; exact hid.ok), fun hs => ?_⟩
        have hpo : b.bytes.size.toUInt32.toNat = b.bytes.size := natToUInt32_toNat (by omega)
        refine ⟨fun f hf => ?_, List.pairwise_singleton _ _⟩
        rw [List.mem_singleton] at hf
        subst hf
        exact ⟨by rw [hpo]; exact Nat.le_refl _, by rw [hpo, hsz]; exact Nat.le_refl _⟩ }

instance appends_ite {P : UInt32 → Prop} {b₀ x y : CodeBuf} {c : Prop} [Decidable c]
    [h1 : Appends P b₀ x] [h2 : Appends P b₀ y] : Appends P b₀ (if c then x else y) := by
  split <;> assumption

instance appends_emitJmpFixup {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (id : UInt32)
    [Appends P b₀ b] [IdOk P id] : Appends P b₀ (emitJmpFixup b id) := by
  unfold emitJmpFixup; infer_instance

instance appends_emitJccFixup {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (cc : X64Cond)
    (id : UInt32) [Appends P b₀ b] [IdOk P id] : Appends P b₀ (emitJccFixup b cc id) := by
  unfold emitJccFixup; infer_instance

instance appends_emitCallFixup {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (id : UInt32)
    [Appends P b₀ b] [IdOk P id] : Appends P b₀ (emitCallFixup b id) := by
  unfold emitCallFixup; infer_instance

instance appends_emitLeaRipFixup {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg)
    (id : UInt32) [Appends P b₀ b] [IdOk P id] : Appends P b₀ (emitLeaRipFixup b dst id) := by
  unfold emitLeaRipFixup; infer_instance

/-! ## The `X64EmitOps` helpers the lazy emitter calls directly -/

instance appends_emitAdd64rm {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg)
    (disp : Int32) [h : Appends P b₀ b] : Appends P b₀ (emitAdd64rm b dst base disp) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitAdd64rm; x64_prefix))

instance appends_emitSub64rm {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg)
    (disp : Int32) [h : Appends P b₀ b] : Appends P b₀ (emitSub64rm b dst base disp) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitSub64rm; x64_prefix))

instance appends_emitGuessSlot {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst src ctx : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitGuessSlot b dst src ctx) := by
  unfold emitGuessSlot; infer_instance

instance appends_emitCmp64rm {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg)
    (disp : Int32) [h : Appends P b₀ b] : Appends P b₀ (emitCmp64rm b dst base disp) :=
  h.trans (Appends.of_prefix (by rcases b with ⟨_, _, _⟩; rfl)
    (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitCmp64rm; x64_prefix))

instance appends_emitGuessTry {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (wr : Bool) (span : UInt32) (w o : X64Reg)
    [h : Appends P b₀ b] : Appends P b₀ (emitGuessTry b wr span w o) := by
  unfold emitGuessTry
  split
  · cases wr <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance
  · split
    · cases wr <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance
    · cases wr <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

instance appends_emitImm64Compact {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg)
    (v : UInt64) [Appends P b₀ b] : Appends P b₀ (emitImm64Compact b dst v) := by
  unfold emitImm64Compact; infer_instance

instance appends_emitSext32Compact {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg)
    (imm : Int32) [Appends P b₀ b] : Appends P b₀ (emitSext32Compact b dst imm) := by
  unfold emitSext32Compact; infer_instance

instance appends_emitLoadGuestReg {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg)
    (r : Reg) [Appends P b₀ b] : Appends P b₀ (emitLoadGuestReg b dst r) := by
  unfold emitLoadGuestReg; infer_instance

instance appends_emitMemLoadWidth {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (w : MemWidth)
    (dst base : X64Reg) (disp : Int32) [Appends P b₀ b] :
    Appends P b₀ (emitMemLoadWidth b w dst base disp) := by
  unfold emitMemLoadWidth; cases w <;> infer_instance

instance appends_emitMemStoreWidth {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (w : MemWidth)
    (base : X64Reg) (disp : Int32) (src : X64Reg) [Appends P b₀ b] :
    Appends P b₀ (emitMemStoreWidth b w base disp src) := by
  unfold emitMemStoreWidth; cases w <;> infer_instance

instance appends_resolveGuestSrc {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (r : Reg)
    (scratch : X64Reg) [Appends P b₀ b] : Appends P b₀ (resolveGuestSrc b r scratch).1 := by
  unfold resolveGuestSrc; split <;> infer_instance

instance appends_emitX64FastFrameLoad {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf)
    (w : MemWidth) (dst : Reg) (off : Int16) [Appends P b₀ b] :
    Appends P b₀ (emitX64FastFrameLoad b w dst off) := by
  unfold emitX64FastFrameLoad; infer_instance

instance appends_emitX64FastFrameStoreReg {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf)
    (w : MemWidth) (src : Reg) (off : Int16) [Appends P b₀ b] :
    Appends P b₀ (emitX64FastFrameStoreReg b w src off) := by
  unfold emitX64FastFrameStoreReg; infer_instance

instance appends_emitX64FastFrameStoreImm {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf)
    (w : MemWidth) (off : Int16) (imm : Int32) [Appends P b₀ b] :
    Appends P b₀ (emitX64FastFrameStoreImm b w off imm) := by
  unfold emitX64FastFrameStoreImm emitFastStoreImmAt; cases w <;> infer_instance

instance appends_emitX64FastWinLoad {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf)
    (ws : UInt8) (w : MemWidth) (dst : Reg) (delta : UInt16) [Appends P b₀ b] :
    Appends P b₀ (emitX64FastWinLoad b ws w dst delta) := by
  unfold emitX64FastWinLoad; infer_instance

instance appends_emitX64FastWinStoreReg {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf)
    (ws : UInt8) (w : MemWidth) (src : Reg) (delta : UInt16) [Appends P b₀ b] :
    Appends P b₀ (emitX64FastWinStoreReg b ws w src delta) := by
  unfold emitX64FastWinStoreReg; infer_instance

instance appends_emitX64FastWinStoreImm {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf)
    (ws : UInt8) (w : MemWidth) (delta : UInt16) (imm : Int32) [Appends P b₀ b] :
    Appends P b₀ (emitX64FastWinStoreImm b ws w delta imm) := by
  unfold emitX64FastWinStoreImm emitFastStoreImmAt; cases w <;> infer_instance

instance appends_emitX64WinStart {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (wReg : X64Reg)
    (baseReg : Reg) (minOff : Int32) [Appends P b₀ b] :
    Appends P b₀ (emitX64WinStart b wReg baseReg minOff) := by
  unfold emitX64WinStart; infer_instance

instance appends_foldl_push {P : UInt32 → Prop} {b₀ : CodeBuf} (regs : List X64Reg) (b : CodeBuf)
    [h : Appends P b₀ b] : Appends P b₀ (regs.foldl emitPush64 b) := by
  induction regs generalizing b with
  | nil => exact h
  | cons r rs ih => exact ih (emitPush64 b r)

instance appends_foldl_pop {P : UInt32 → Prop} {b₀ : CodeBuf} (regs : List X64Reg) (b : CodeBuf)
    [h : Appends P b₀ b] : Appends P b₀ (regs.foldl emitPop64 b) := by
  induction regs generalizing b with
  | nil => exact h
  | cons r rs ih => exact ih (emitPop64 b r)


/-! ## Shared runtime helpers (any target id) -/

/-- No restriction on target ids. -/
abbrev AnyId : UInt32 → Prop := fun _ => True

instance appends_emitJmpRelaxFixup {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (id : UInt32)
    [Appends P b₀ b] [IdOk P id] : Appends P b₀ (emitJmpRelaxFixup b id) := by
  unfold emitJmpRelaxFixup; infer_instance

instance appends_emitJccRelaxFixup {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (cc : X64Cond)
    (id : UInt32) [Appends P b₀ b] [IdOk P id] : Appends P b₀ (emitJccRelaxFixup b cc id) := by
  unfold emitJccRelaxFixup; infer_instance

instance appends_emitPcTableFixup {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf)
    (id : UInt32) [Appends P b₀ b] [IdOk P id] : Appends P b₀ (emitPcTableFixup b id) := by
  unfold emitPcTableFixup; infer_instance

instance appends_emitX64SubSpanChunks {P : UInt32 → Prop} {b₀ : CodeBuf} (chunks : List Int32)
    (b : CodeBuf) (miss : UInt32) [h : Appends P b₀ b] [IdOk P miss] :
    Appends P b₀ (emitX64SubSpanChunks b chunks miss) := by
  induction chunks generalizing b with
  | nil => exact h
  | cons c cs ih => unfold emitX64SubSpanChunks; exact ih _

instance appends_emitX64AddSpanChunks {P : UInt32 → Prop} {b₀ : CodeBuf} (chunks : List Int32)
    (b : CodeBuf) [h : Appends P b₀ b] :
    Appends P b₀ (emitX64AddSpanChunks b chunks) := by
  induction chunks generalizing b with
  | nil => exact h
  | cons c cs ih => unfold emitX64AddSpanChunks; exact ih _

instance appends_emitX64PinFrame {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf) (idx : X64Reg)
    (bias : Nat) [Appends P b₀ b] : Appends P b₀ (emitX64PinFrame b idx bias) := by
  unfold emitX64PinFrame; infer_instance

instance appends_emitX64Prologue {b₀ : CodeBuf} (b : CodeBuf) (e r : UInt32) (f : Bool) (bias : Nat)
    [Appends AnyId b₀ b] : Appends AnyId b₀ (emitX64Prologue b e r f bias) := by
  unfold emitX64Prologue; dsimp only; infer_instance

instance appends_emitX64EpilogueCommon {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf)
    [Appends P b₀ b] : Appends P b₀ (emitX64EpilogueCommon b) := by
  unfold emitX64EpilogueCommon; dsimp only; infer_instance

instance appends_emitX64FaultShared {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf)
    (t : FixedTargets) (epi : UInt32) [Appends P b₀ b] [IdOk P t.faultTable] [IdOk P epi] :
    Appends P b₀ (emitX64FaultShared b t epi) := by
  unfold emitX64FaultShared; dsimp only; infer_instance

instance appends_emitX64ExitPopRet {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf)
    [Appends P b₀ b] : Appends P b₀ (emitX64ExitPopRet 5 0 b) := by
  simp only [emitX64ExitPopRet, heldRegs_at, backStep_at, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil]
  infer_instance

instance appends_emitX64CalleeFrame {P : UInt32 → Prop} {b₀ : CodeBuf} (step : Int32) (b : CodeBuf)
    [Appends P b₀ b] : Appends P b₀ (emitX64CalleeFrame 5 step b) := by
  simp only [emitX64CalleeFrame, heldRegs_at, List.foldl_cons, List.foldl_nil]; infer_instance

instance appends_emitX64InitRegionSlot {P : UInt32 → Prop} {b₀ : CodeBuf} (b : CodeBuf)
    (tblOff : Int32) (tag : Nat) (ctxBase : X64Reg) (p l : Int32) (chk : Bool) (tblBase : X64Reg)
    [Appends P b₀ b] : Appends P b₀ (emitX64InitRegionSlot b tblOff tag ctxBase p l chk tblBase) := by
  unfold emitX64InitRegionSlot; dsimp only; infer_instance

instance appends_emitX64InitRegionTables {b₀ : CodeBuf} (ver : Version) (cfg : AgaveConfig)
    (b : CodeBuf) (ctxBase : X64Reg) (ro wr : Int32) (tblBase : X64Reg)
    [Appends AnyId b₀ b] : Appends AnyId b₀ (emitX64InitRegionTables ver cfg b ctxBase ro wr tblBase) := by
  unfold emitX64InitRegionTables; dsimp only [List.foldl]; infer_instance


/-- The four shared runtime helpers that back-patch their own rel8/rel32 fields in place
    (`ByteArray.set!` / `patchI32LE` at offsets inside their own code). They only ever touch
    bytes they emitted: `patchingHelpersAppend` in `X64LazyPatchProofs`. -/
structure PatchingHelpersAppend : Prop where
  syscallTramp : ∀ (b : CodeBuf) (t : FixedTargets), Appends AnyId b (emitX64SyscallTramp b t)
  translate : ∀ (ver : Version) (cfg : AgaveConfig) (wr : Bool) (b : CodeBuf) (r? : Option UInt32),
    Appends AnyId b (emitX64TranslateHelper ver cfg wr b r?)
  extFast : ∀ (wr : Bool) (b : CodeBuf) (ctxOff : Int32),
    Appends AnyId b (emitX64ExtFast wr b ctxOff)
  resolveExt : ∀ (wr : Bool) (b : CodeBuf),
    Appends AnyId b (X64ColdStepper.emitX64ResolveWindowExtHelper wr b)

/-! ## The lazy emitters -/

@[simp] theorem allocTarget_cb (st : EmitState) : st.allocTarget.1.cb = st.cb := by
  rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl

@[simp] theorem allocTarget_targets (st : EmitState) : st.allocTarget.1.targets = st.targets := by
  rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl

theorem codeBufFixupsWf_initial (n : Nat) : CodeBufFixupsWf (initial n).cb :=
  CodeBufFixupsWf.emptyWithCapacity _ _ _

theorem appends_debitBlock (s : EmitState) (pc cost : Nat) :
    Appends AnyId s.cb (debitBlock s pc cost).cb := by
  unfold debitBlock
  simp only [withCb_cb]
  infer_instance

theorem appends_memory (st : EmitState) (pc refund : Nat) (wr : Bool) (w : MemWidth) (base : Reg)
    (off : Int16) (access : CodeBuf → CodeBuf)
    (haccess : ∀ b₀ b : CodeBuf, Appends AnyId b₀ b → Appends AnyId b₀ (access b)) :
    Appends AnyId st.cb (memory st pc refund wr w base off access).cb := by
  unfold memory
  simp only [withCb_cb]
  exact haccess _ _ inferInstance

theorem appends_emitSingleton (st : EmitState) (wr : Bool) (span epilogue low : UInt32) :
    Appends AnyId st.cb (emitSingleton st wr span epilogue low).cb := by
  unfold emitSingleton
  dsimp only
  cases low == 0 <;> simp only [withCb_cb, markTargetHere_cb, allocTarget_cb, ↓reduceIte, Bool.false_eq_true] <;> infer_instance

theorem appends_resolver (st : EmitState) (owner callback table : UInt64) (slow : Bool) :
    Appends AnyId st.cb (resolver st owner callback table slow).cb := by
  unfold resolver
  cases slow <;>
    simp only [withCb_cb, markTargetHere_cb, allocTarget_cb, Bool.false_eq_true, ↓reduceIte,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] <;>
    infer_instance

theorem appends_callThunk (st : EmitState) (ir : PackedIrProg) (indirect : Bool) (dest : UInt32) :
    Appends AnyId st.cb (callThunk st ir indirect dest).cb := by
  unfold callThunk
  cases indirect <;>
    simp only [withCb_cb, markTargetHere_cb, allocTarget_cb, Bool.false_eq_true, ↓reduceIte,
      Bool.not_true, Bool.not_false] <;>
    infer_instance

theorem appends_emitRunProbe (st : EmitState) (access : UInt8) :
    Appends AnyId st.cb (emitRunProbe st access).cb := by
  unfold emitRunProbe
  simp only [withCb_cb, markTargetHere_cb, allocTarget_cb]
  infer_instance

instance idOk_eq (t : UInt32) : IdOk (fun i => i = t) t := ⟨rfl⟩

theorem emitU32LE_bytes (b : CodeBuf) (v : UInt32) :
    (b.emitU32LE v).bytes = CodeBuf.pushBytes b.bytes (CodeBuf.u32LEBytes v) := by
  rcases b with ⟨bytes, pcs, fx⟩
  simp [CodeBuf.emitU32LE, CodeBuf.appendWord_eq_pushWord, CodeBuf.pushWord, CodeBuf.pushBytes,
    CodeBuf.u32LEBytes]

/-- `emitOp` only appends, given that the shared `emitX64Op` it falls back to does. Every
    lazy-only lowering (r10-alias frame access, probe + window access, direct and indirect call
    thunks, guest `exit`) is proved here. -/
theorem appends_emitOp (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc refund : Nat)
    (op : IrOpView) (direct : Bool)
    (hord : Appends AnyId st.cb (emitX64Op ir plan st pc op (refund + 1) 0 false false).cb) :
    Appends AnyId st.cb (emitOp ir plan st pc refund op direct).cb := by
  unfold emitOp
  cases op <;> dsimp only <;>
    first
    | with_reducible exact hord
    | (repeat' split) <;>
        first
        | with_reducible exact hord
        | (simp only [withCb_cb]; infer_instance)
        | (apply appends_memory; intro b₀ b h; infer_instance)

#trjitt_verify_axioms appends_emitOp

#trjitt_verify_axioms Appends.trans
#trjitt_verify_axioms Appends.wf
#trjitt_verify_axioms Appends.extends
#trjitt_verify_axioms appends_emitRel32Fixup
#trjitt_verify_axioms appends_emitMov64rmSib
#trjitt_verify_axioms appends_emitX64Prologue
#trjitt_verify_axioms appends_emitX64InitRegionTables
#trjitt_verify_axioms appends_emitX64CalleeFrame
#trjitt_verify_axioms appends_resolver
#trjitt_verify_axioms appends_callThunk
#trjitt_verify_axioms appends_emitRunProbe
#trjitt_verify_axioms appends_debitBlock

end Trjitt.Backend.X64Lazy
