import Trjitt.Backend.X64IdBig

/-!
# The ids of a compiled program are paid for by its bytes

`DriverFits` asks for fewer than `2 ^ 32` target ids besides a pass-one buffer below 2 GiB. The second
gives the first: whatever allocates an id also emits a branch or a call to it, or leaves a pending stub
whose code comes later, so a program has at most as many ids as reserved ones, blocks and bytes together.

`Owes k s t` says that the ids allocated between `s` and `t` are covered by the bytes and pending stubs
added there, up to `k`. `Big` is what pays. `X64IdCount` puts the emitters together.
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
open ZellicX86 (Byte)

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-! ## Ids against bytes and pending stubs -/

abbrev pend (s : EmitState) : Nat := s.faultStubs.size + s.exitStubs.size

/-- The ids allocated from `s` to `t` are covered by the bytes and stubs added, up to `k`. -/
class Owes (k : Nat) (s t : EmitState) : Prop where
  le : t.targetOffs.size + s.cb.bytes.size + pend s ≤ s.targetOffs.size + t.cb.bytes.size + pend t + k

theorem Owes.trans {j k : Nat} {s t u : EmitState} (h1 : Owes j s t) (h2 : Owes k t u) : Owes (j + k) s u :=
  ⟨by have := h1.le; have := h2.le; omega⟩

theorem Owes.after {k : Nat} {s t u : EmitState} (h1 : Owes k s t) (h2 : Owes 0 t u) : Owes k s u := h1.trans h2

instance owes_refl (k : Nat) (s : EmitState) : Owes k s s := ⟨by omega⟩

/-- A state operation that leaves the cursor and the pending stubs alone. -/
theorem Owes.quiet {k n : Nat} {s t u : EmitState} (h : Owes k s t) (h1 : u.targetOffs.size ≤ t.targetOffs.size + n)
    (h2 : u.cb = t.cb) (h3 : u.faultStubs = t.faultStubs) (h4 : u.exitStubs = t.exitStubs) : Owes (k + n) s u :=
  ⟨by have := h.le; unfold pend at *; rw [h2, h3, h4]; omega⟩

instance (priority := low) owes_code {k : Nat} {s : EmitState} (t : EmitState) (f : CodeBuf → CodeBuf)
    [h : Owes k s t] [g : ∀ b, Grew b (f b)] : Owes k s (t.withCb f) := by
  have := h.le; have := (g t.cb).le
  rcases t with ⟨tk, b⟩
  exact ⟨by
    show tk.targetOffs.size + _ + _ ≤ _ + (f b).bytes.size + (tk.faultStubs.size + tk.exitStubs.size) + k
    dsimp only [pend] at *; omega⟩

instance owes_big {k : Nat} {s : EmitState} (t : EmitState) (f : CodeBuf → CodeBuf)
    [h : Owes 5 s t] [g : ∀ b, Big b (f b)] : Owes k s (t.withCb f) := by
  have := h.le; have := (g t.cb).le
  rcases t with ⟨tk, b⟩
  exact ⟨by
    show tk.targetOffs.size + _ + _ ≤ _ + (f b).bytes.size + (tk.faultStubs.size + tk.exitStubs.size) + k
    dsimp only [pend] at *; omega⟩

instance (priority := low) owes_withTargets {k : Nat} {s : EmitState} (t : EmitState) (f : CodeBuf → FixedTargets → CodeBuf)
    [h : Owes k s t] [g : ∀ b T, Grew b (f b T)] : Owes k s (t.withTargets f) := by
  rw [withTargets_eq]; infer_instance

instance owes_alloc {k : Nat} {s : EmitState} (t : EmitState) [h : Owes k s t] : Owes (k + 1) s t.allocTarget.1 := by
  obtain ⟨h1, _, _, _, h5, h6, _⟩ := allocTarget_facts t
  exact h.quiet (by rw [h1, Array.size_push]; omega) (allocTarget_cb t) h5 h6

instance owes_mark {k : Nat} {s : EmitState} (t : EmitState) (id : UInt32) [h : Owes k s t] :
    Owes k s (t.markTargetHere id) := by
  obtain ⟨_, m2, m3, _⟩ := mark_tasks t id
  exact h.quiet (n := 0) (by rw [mark_size]; omega) (markTargetHere_cb t id) m2 m3

instance owes_fault {k : Nat} {s : EmitState} (t : EmitState) (pc : UInt32) (r : Int) (e : ExitCode) (l q : UInt8)
    [h : Owes k s t] : Owes k s (t.allocFaultStub pc r e l q).1 := by
  have := h.le
  rcases t with ⟨⟨_, o, _, f, x, _, _, _, _, _⟩, b⟩
  exact ⟨by show (o.push 0).size + _ + _ ≤ _ + b.bytes.size + ((f.push _).size + x.size) + k
            rw [Array.size_push, Array.size_push]; dsimp only [pend] at *; omega⟩

instance owes_exit {k : Nat} {s : EmitState} (t : EmitState) (pc : UInt32) (r : Int)
    [h : Owes k s t] : Owes k s (t.allocExitStub pc r).1 := by
  have := h.le
  rcases t with ⟨⟨_, o, _, f, x, _, _, _, _, _⟩, b⟩
  exact ⟨by show (o.push 0).size + _ + _ ≤ _ + b.bytes.size + (f.size + (x.push _).size) + k
            rw [Array.size_push, Array.size_push]; dsimp only [pend] at *; omega⟩

instance owes_stubFor {k : Nat} {s : EmitState} (t : EmitState) (key : SharedStub) [h : Owes k s t] :
    Owes (k + 1) s (t.stubFor key).1 := by
  unfold EmitState.stubFor
  split
  · exact h.quiet (n := 1) (Nat.le_succ _) rfl rfl rfl
  · rcases t with ⟨⟨_, o, _, _, _, _, _, _, _, _⟩, _⟩
    exact h.quiet (n := 1) (by show (o.push 0).size ≤ o.size + 1; rw [Array.size_push]; omega) rfl rfl rfl

instance owes_push {k : Nat} {s : EmitState} (t : EmitState) (d : ColdDeoptTask) [h : Owes k s t] :
    Owes k s (t.pushColdDeopt d) := by
  rcases t with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact h.quiet (n := 0) (Nat.le_refl _) rfl rfl rfl

instance owes_run {k : Nat} {s : EmitState} (t : EmitState) (ir : PackedIrProg) (sp ep c : Nat) [h : Owes k s t] :
    Owes k s (t.appendColdRun ir sp ep c).1 := by
  unfold EmitState.appendColdRun
  split
  case isFalse => exact h
  rcases t with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact h.quiet (n := 0) (Nat.le_refl _) rfl rfl rfl

instance owes_ite {k : Nat} {s x y : EmitState} {c : Prop} [Decidable c] [h1 : Owes k s x] [h2 : Owes k s y] :
    Owes k s (if c then x else y) := by split <;> assumption

instance owes_fst_ite {k : Nat} {s : EmitState} {α : Type} {c : Prop} [Decidable c] {p q : EmitState × α}
    [h1 : Owes k s p.1] [h2 : Owes k s q.1] : Owes k s (if c then p else q).1 := by split <;> assumption

instance owes_eta {k : Nat} {s : EmitState} (t : EmitState) [h : Owes k s t] : Owes k s ⟨t.toEmitTasks, t.cb⟩ := h

/-- One loop iteration that covers its own ids. -/
class OwesStep (t : EmitState) (m : Id (ForInStep EmitState)) : Prop where
  owes : Owes 0 t (stepVal m.run)

instance owesStep_yield {t : EmitState} (u : EmitState) [h : Owes 0 t u] : OwesStep t (pure (ForInStep.yield u)) := ⟨h⟩

theorem owes_loop {k : Nat} {s : EmitState} (r : Std.Legacy.Range) (init : EmitState)
    (f : Nat → EmitState → Id (ForInStep EmitState)) (h : Owes k s init) (hf : ∀ i t, OwesStep t (f i t)) :
    Owes k s (forIn r init f : Id EmitState).run :=
  forIn_range_inv (fun t => Owes k s t) r init f h fun i t ht => ht.after (hf i t).owes

instance owes_forIn {k : Nat} {s : EmitState} (r : Std.Legacy.Range) (init : EmitState)
    (f : Nat → EmitState → Id (ForInStep EmitState)) [h : Owes k s init] [hf : ∀ i t, OwesStep t (f i t)] :
    Owes k s (forIn r init f : Id EmitState).run := owes_loop r init f h hf

theorem owes_foldl {α : Type} (f : EmitState → α → EmitState) (hf : ∀ t a, Owes 0 t (f t a)) (l : List α) :
    ∀ t : EmitState, Owes 0 t (l.foldl f t) := by
  induction l with
  | nil => exact fun t => owes_refl 0 t
  | cons a l ih => exact fun t => (hf t a).after (ih _)

/-! ## The slot emitters -/

theorem owes_aluAt (st : EmitState) (ver : Version) (pc : UInt32) (refund : Int) (s0 s1 is32 isImm : Bool)
    (op : AluOp) (dst src : Reg) (imm : Int32) : Owes 0 st (emitAluAt st ver pc refund s0 s1 is32 isImm op dst src imm) := by
  unfold emitAluAt
  cases op <;> dsimp only <;> infer_instance

instance owes_emitAluAt {k : Nat} {s : EmitState} (st : EmitState) (ver : Version) (pc : UInt32)
    (refund : Int) (s0 s1 is32 isImm : Bool) (op : AluOp) (dst src : Reg) (imm : Int32) [h : Owes k s st] :
    Owes k s (emitAluAt st ver pc refund s0 s1 is32 isImm op dst src imm) := h.after (owes_aluAt ..)

/-- No arm of `emitX64Op` allocates an id it does not pay for. -/
theorem owes_op (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc : Nat) (op : IrOpView) (paid : Int) (cuB : Nat)
    (w0 w1 slow : Bool) (redirect : Option (UInt32 × Bool)) (memStart : Option Nat) :
    Owes 0 st (emitX64Op ir plan st pc op paid cuB w0 w1 slow redirect memStart) := by
  unfold emitX64Op
  rcases redirect with _ | ⟨dest, inv⟩ <;> cases op <;> dsimp only <;> first
    | infer_instance
    | ((repeat' split) <;> first
        | infer_instance
        | (simp only [Id.run_bind, Id.run_pure]; infer_instance))

instance owes_emitX64Op {k : Nat} {s : EmitState} (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc : Nat)
    (op : IrOpView) (paid : Int) (cuB : Nat) (w0 w1 slow : Bool) (redirect : Option (UInt32 × Bool))
    (memStart : Option Nat := none) [h : Owes k s st] :
    Owes k s (emitX64Op ir plan st pc op paid cuB w0 w1 slow redirect memStart) := h.after (owes_op ..)

#trjitt_verify_axioms owes_op

end Trjitt.Backend.X64DriverTotal
