import Trjitt.Backend.X64IdBig

/-!
# The shared cold stepper pays for its labels

`owesP_core`: `emitX64ColdStepperCore` allocates at most 400 labels more than it emits bytes. The labels it
allocates up front have no code in front of them, so the count starts with a fixed allowance.
-/

namespace Trjitt.Backend.X64DriverTotal
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

/-- The labels allocated from `p` to `q` are covered by the bytes added, up to `k`. -/
class OwesP (k : Nat) (p q : CodeBuf × Array UInt32) : Prop where
  le : q.2.size + p.1.bytes.size ≤ p.2.size + q.1.bytes.size + k

theorem OwesP.after {k n : Nat} {p q r : CodeBuf × Array UInt32} (h1 : OwesP k p q) (h2 : OwesP n q r) :
    OwesP (k + n) p r := ⟨by have := h1.le; have := h2.le; omega⟩

instance owesP_base {k : Nat} {b₀ : CodeBuf} {o₀ : Array UInt32} (b : CodeBuf) [g : Grew b₀ b] :
    OwesP k (b₀, o₀) (b, o₀) := ⟨by have := g.le; dsimp only; omega⟩

instance owesP_alloc {k : Nat} {p : CodeBuf × Array UInt32} (b : CodeBuf) (o : Array UInt32) [h : OwesP k p (b, o)] :
    OwesP (k + 1) p (b, (allocLbl o).2) := ⟨by
  have := h.le
  have e : (allocLbl o).2.size = o.size + 1 := by simp [allocLbl]
  dsimp only at *; omega⟩

instance owesP_code {k : Nat} {p : CodeBuf × Array UInt32} (q : CodeBuf × Array UInt32) (b : CodeBuf)
    [h : OwesP k p q] [g : Grew q.1 b] : OwesP k p (b, q.2) := ⟨by have := h.le; have := g.le; dsimp only; omega⟩

instance owesP_record {k : Nat} {p : CodeBuf × Array UInt32} (b : CodeBuf) (o : Array UInt32) (id : UInt32)
    [h : OwesP k p (b, o)] : OwesP k p (b.recordTarget o id) := ⟨by
  have := h.le
  have e1 := recordTarget_snd_size b o id
  have e2 : (b.recordTarget o id).1 = b := rfl
  rw [e1, e2]; exact this⟩

theorem owesP_case_self (q : CodeBuf × Array UInt32) (tag : UInt8) (body : CodeBuf → CodeBuf) (done : UInt32)
    (hb : ∀ b, Grew b (body b)) : OwesP 0 q (emitX64ColdCase q tag body done) := by
  rcases q with ⟨b, o⟩
  unfold emitX64ColdCase
  dsimp only
  have g : Big b (emitJmpFixup (body (emitJccFixup (emitAlu32ri32 b .cmp rax (Int32.ofInt tag.toNat)) .ne
      (allocLbl o).1)) done) :=
    big_jmp (g := Grew.trans (inferInstance : Grew b (emitJccFixup (emitAlu32ri32 b .cmp rax
      (Int32.ofInt tag.toNat)) .ne (allocLbl o).1)) (hb _)) _ _
  have e : (allocLbl o).2.size = o.size + 1 := by simp [allocLbl]
  refine ⟨?_⟩
  rw [recordTarget_snd_size]
  show _ ≤ o.size + (emitJmpFixup _ done).bytes.size + 0
  have := g.le
  dsimp only
  omega

instance owesP_case {k : Nat} {p : CodeBuf × Array UInt32} (q : CodeBuf × Array UInt32) (tag : UInt8)
    (body : CodeBuf → CodeBuf) (done : UInt32) [h : OwesP k p q] [hb : ∀ b, Grew b (body b)] :
    OwesP k p (emitX64ColdCase q tag body done) := h.after (owesP_case_self q tag body done hb)

instance owesP_ite {k : Nat} {p x y : CodeBuf × Array UInt32} {c : Prop} [Decidable c] [h1 : OwesP k p x]
    [h2 : OwesP k p y] : OwesP k p (if c then x else y) := by split <;> assumption

theorem owesP_alu64Cases (b₀ : CodeBuf) (o₀ : Array UInt32) (l1 l2 l3 : UInt32) :
    OwesP 40 (b₀, o₀) (emitX64ColdAlu64Cases (b₀, o₀) l1 l2 l3) := by
  unfold emitX64ColdAlu64Cases; dsimp only; infer_instance

theorem owesP_alu32Cases (b₀ : CodeBuf) (o₀ : Array UInt32) (l1 l2 l3 : UInt32) :
    OwesP 40 (b₀, o₀) (emitX64ColdAlu32Cases (b₀, o₀) l1 l2 l3) := by
  unfold emitX64ColdAlu32Cases; dsimp only; infer_instance

theorem owesP_memCases (b₀ : CodeBuf) (o₀ : Array UInt32) (l1 l2 l3 l4 l5 l6 l7 : UInt32) :
    OwesP 40 (b₀, o₀) (emitX64ColdMemAndEndianCases (b₀, o₀) l1 l2 l3 l4 l5 l6 l7) := by
  unfold emitX64ColdMemAndEndianCases; dsimp only; infer_instance

theorem owesP_jccDispatch (b₀ : CodeBuf) (o₀ : Array UInt32) (is32 : Bool) (l1 l2 : UInt32) :
    OwesP 40 (b₀, o₀) (emitX64ColdJccDispatch (b₀, o₀) is32 l1 l2) := by
  unfold emitX64ColdJccDispatch; simp only [List.foldl]; infer_instance

instance owesP_alu64 {k : Nat} {p : CodeBuf × Array UInt32} (q : CodeBuf × Array UInt32) (l1 l2 l3 : UInt32)
    [h : OwesP k p q] : OwesP (k + 40) p (emitX64ColdAlu64Cases q l1 l2 l3) :=
  h.after (owesP_alu64Cases q.1 q.2 l1 l2 l3)

instance owesP_alu32 {k : Nat} {p : CodeBuf × Array UInt32} (q : CodeBuf × Array UInt32) (l1 l2 l3 : UInt32)
    [h : OwesP k p q] : OwesP (k + 40) p (emitX64ColdAlu32Cases q l1 l2 l3) :=
  h.after (owesP_alu32Cases q.1 q.2 l1 l2 l3)

instance owesP_mem {k : Nat} {p : CodeBuf × Array UInt32} (q : CodeBuf × Array UInt32)
    (l1 l2 l3 l4 l5 l6 l7 : UInt32) [h : OwesP k p q] :
    OwesP (k + 40) p (emitX64ColdMemAndEndianCases q l1 l2 l3 l4 l5 l6 l7) :=
  h.after (owesP_memCases q.1 q.2 l1 l2 l3 l4 l5 l6 l7)

instance owesP_jcc {k : Nat} {p : CodeBuf × Array UInt32} (q : CodeBuf × Array UInt32) (is32 : Bool)
    (l1 l2 : UInt32) [h : OwesP k p q] : OwesP (k + 40) p (emitX64ColdJccDispatch q is32 l1 l2) :=
  h.after (owesP_jccDispatch q.1 q.2 is32 l1 l2)

theorem owesP_midCases (bias : Nat) (b₀ : CodeBuf) (o₀ : Array UInt32) (mc : X64ColdMidConfig)
    (l1 l2 l3 l4 l5 l6 l7 l8 : UInt32) :
    OwesP 120 (b₀, o₀) (emitX64ColdMidCases bias (b₀, o₀) mc l1 l2 l3 l4 l5 l6 l7 l8) := by
  unfold emitX64ColdMidCases; dsimp only; infer_instance

instance owesP_mid {k : Nat} {p : CodeBuf × Array UInt32} (bias : Nat) (q : CodeBuf × Array UInt32)
    (mc : X64ColdMidConfig) (l1 l2 l3 l4 l5 l6 l7 l8 : UInt32) [h : OwesP k p q] :
    OwesP (k + 120) p (emitX64ColdMidCases bias q mc l1 l2 l3 l4 l5 l6 l7 l8) :=
  h.after (owesP_midCases bias q.1 q.2 mc l1 l2 l3 l4 l5 l6 l7 l8)

/-- **The shared stepper pays for its labels**, up to a constant. -/
theorem owesP_core (b₀ : CodeBuf) (o₀ : Array UInt32) (pool tl ts epi : UInt32)
    (mid : Option X64ColdMidConfig) (dict bias : Nat) :
    OwesP 400 (b₀, o₀) (emitX64ColdStepperCore b₀ o₀ pool tl ts epi mid dict bias) := by
  unfold emitX64ColdStepperCore
  cases mid <;> dsimp only <;> infer_instance

#trjitt_verify_axioms owesP_core

end Trjitt.Backend.X64DriverTotal
