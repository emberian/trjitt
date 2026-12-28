import Trjitt.Backend.X64DriverStubs

/-!
# A run of stubs binds each id once

The driver emits pending stubs in a loop: bind the stub's id to the cursor, then append its code. That
code may allocate and bind further ids of its own. `Keeps` says an emission leaves every id that
already existed alone, and the pending lists too. `stubs_bind` then reads the binding of one stub out
of a whole loop whose ids are distinct.
-/

namespace Trjitt.Backend.X64DriverTotal
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Backend Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk

/-- `t` was reached from `s` without binding an id that existed in `s` or touching a pending list. -/
class Keeps (s t : EmitState) : Prop where
  size    : s.targetOffs.size ≤ t.targetOffs.size
  targets : t.targets = s.targets
  exits   : t.exitStubs = s.exitStubs
  faults  : t.faultStubs = s.faultStubs
  shared  : t.sharedStubs = s.sharedStubs
  keep    : t.targetOffs.size < 2 ^ 32 → s.targets.skip = 0 →
    ∀ i, i < s.targetOffs.size → t.targetOffs[i]! = s.targetOffs[i]!

/-- `id` was allocated between `s` and `t`. -/
class NewId (s t : EmitState) (id : UInt32) : Prop where
  new : t.targetOffs.size < 2 ^ 32 → s.targets.skip = 0 → s.targetOffs.size ≤ id.toNat

instance Keeps.refl (s : EmitState) : Keeps s s := ⟨Nat.le_refl _, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩

theorem Keeps.trans {s t u : EmitState} (h1 : Keeps s t) (h2 : Keeps t u) : Keeps s u where
  size := Nat.le_trans h1.size h2.size
  targets := h2.targets.trans h1.targets
  exits := h2.exits.trans h1.exits
  faults := h2.faults.trans h1.faults
  shared := h2.shared.trans h1.shared
  keep := fun hS hs i hi => by
    have := h2.size
    rw [h2.keep hS (by rw [h1.targets]; exact hs) i (Nat.lt_of_lt_of_le hi h1.size),
      h1.keep (by omega) hs i hi]

instance keeps_withCb {s : EmitState} (t : EmitState) (f : CodeBuf → CodeBuf) [h : Keeps s t] :
    Keeps s (t.withCb f) := h.trans (by rcases t with ⟨_, _⟩; exact ⟨Nat.le_refl _, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩)

instance keeps_alloc {s : EmitState} (t : EmitState) [h : Keeps s t] : Keeps s t.allocTarget.1 := by
  obtain ⟨h1, h2, _, _, h5, h6, h7, _⟩ := allocTarget_facts t
  exact h.trans ⟨by rw [h1, Array.size_push]; omega, h2, h6, h5, h7, fun _ _ i hi => by
    rw [h1, push_get!_of_lt hi]⟩

instance newId_alloc {s t : EmitState} (u : EmitState) [h : Keeps s u] [w : Len u.allocTarget.1 t] :
    NewId s t u.allocTarget.2 where
  new := fun hS hs => by
    obtain ⟨h1, _, h3, _⟩ := allocTarget_facts u
    have := w.size
    rw [h1, Array.size_push] at this
    have := h.size
    rw [h3, h.targets, hs, alloc_id (by omega)]
    omega

instance keeps_mark {s : EmitState} (t : EmitState) (id : UInt32) [h : Keeps s t] [n : NewId s t id] :
    Keeps s (t.markTargetHere id) := by
  obtain ⟨_, m2, m3, m4, _, _⟩ := mark_tasks t id
  refine ⟨by rw [mark_size]; exact h.size, by rw [markTargetHere_targets]; exact h.targets, m3.trans h.exits,
    m2.trans h.faults, m4.trans h.shared, fun hS hs i hi => ?_⟩
  rw [mark_size] at hS
  have := n.new hS hs
  rw [mark_offs _ _ (by rw [h.targets]; exact hs), set!_get!_ne _ (by omega)]
  exact h.keep hS hs i hi

/-- One stub of a loop: its id bound at the cursor, then its code. -/
structure StubStep {α : Type} (id : α → UInt32) (step : EmitState → α → EmitState) : Prop where
  keeps : ∀ s a, Keeps (s.markTargetHere (id a)) (step s a)
  grew  : ∀ s a, Grew s.cb (step s a).cb

section Fold
variable {α : Type} {id : α → UInt32} {step : EmitState → α → EmitState}

theorem StubStep.size (H : StubStep id step) (s : EmitState) (a : α) :
    s.targetOffs.size ≤ (step s a).targetOffs.size := by
  have := (H.keeps s a).size; rwa [mark_size] at this

theorem StubStep.fold_facts (H : StubStep id step) (l : List α) : ∀ s : EmitState,
    Grew s.cb (l.foldl step s).cb ∧ s.targetOffs.size ≤ (l.foldl step s).targetOffs.size ∧
      (l.foldl step s).targets = s.targets ∧ (l.foldl step s).exitStubs = s.exitStubs ∧
      (l.foldl step s).faultStubs = s.faultStubs ∧ (l.foldl step s).sharedStubs = s.sharedStubs := by
  induction l with
  | nil => exact fun s => ⟨Grew.refl _, Nat.le_refl _, rfl, rfl, rfl, rfl⟩
  | cons a l ih =>
    intro s
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (step s a)
    have k := H.keeps s a
    obtain ⟨_, m2, m3, m4, _, _⟩ := mark_tasks s (id a)
    exact ⟨(H.grew s a).trans h1, Nat.le_trans (H.size s a) h2,
      h3.trans (k.targets.trans (markTargetHere_targets _ _)), h4.trans (k.exits.trans m3),
      h5.trans (k.faults.trans m2), h6.trans (k.shared.trans m4)⟩

/-- Stubs with other ids leave an entry alone. -/
theorem StubStep.fold_keep (H : StubStep id step) {i : Nat} (l : List α) : ∀ s : EmitState,
    (l.foldl step s).targetOffs.size < 2 ^ 32 → s.targets.skip = 0 → i < s.targetOffs.size →
    (∀ a ∈ l, (id a).toNat ≠ i) → (l.foldl step s).targetOffs[i]! = s.targetOffs[i]! := by
  induction l with
  | nil => intro s _ _ _ _; rfl
  | cons a l ih =>
    intro s hS hs hi hn
    have k := H.keeps s a
    have hf := (H.fold_facts l (step s a)).2.1
    rw [List.foldl_cons] at hS ⊢
    rw [ih (step s a) hS (by rw [k.targets, markTargetHere_targets]; exact hs) (Nat.lt_of_lt_of_le hi (H.size s a))
        (fun b hb => hn b (List.mem_cons_of_mem _ hb)),
      k.keep (by omega) (by rw [markTargetHere_targets]; exact hs) i (by rw [mark_size]; exact hi),
      mark_offs _ _ hs, set!_get!_ne _ (hn a List.mem_cons_self)]

/-- **The binding of one stub in a loop over distinct ids.** Its id holds the cursor its code starts at. -/
theorem StubStep.stubs_bind (H : StubStep id step) {l1 l2 : List α} {a : α} (s : EmitState)
    (hS : ((l1 ++ a :: l2).foldl step s).targetOffs.size < 2 ^ 32) (hs : s.targets.skip = 0)
    (ha : (id a).toNat < s.targetOffs.size) (hne : ∀ b ∈ l2, (id b).toNat ≠ (id a).toNat) :
    ((l1 ++ a :: l2).foldl step s).targetOffs[(id a).toNat]! = (l1.foldl step s).cb.bytes.size.toUInt32 ∧
      Grew s.cb (l1.foldl step s).cb ∧
      Grew (step (l1.foldl step s) a).cb ((l1 ++ a :: l2).foldl step s).cb := by
  rw [List.foldl_append, List.foldl_cons] at hS ⊢
  obtain ⟨g1, z1, t1, _⟩ := H.fold_facts l1 s
  generalize l1.foldl step s = u at g1 z1 t1 hS ⊢
  have k := H.keeps u a
  have hu : u.targets.skip = 0 := by rw [t1]; exact hs
  have hau : (id a).toNat < u.targetOffs.size := Nat.lt_of_lt_of_le ha z1
  obtain ⟨g2, z2, _⟩ := H.fold_facts l2 (step u a)
  refine ⟨?_, g1, g2⟩
  rw [H.fold_keep l2 _ hS (by rw [k.targets, markTargetHere_targets]; exact hu)
      (Nat.lt_of_lt_of_le hau (H.size u a)) hne,
    k.keep (by omega) (by rw [markTargetHere_targets]; exact hu) _ (by rw [mark_size]; exact hau),
    mark_get hu hau]

end Fold

/-! ## The driver's loops -/

theorem exit_step (ir : PackedIrProg) (inp : X64Stream.Input) :
    StubStep ExitStubTask.targetId (fun s e => exitNext ir inp e s) where
  keeps := fun s e => by unfold exitNext; infer_instance
  grew := fun s e => by unfold exitNext; dsimp only; infer_instance

theorem fault_step (ir : PackedIrProg) (inp : X64Stream.Input) :
    StubStep FaultStubTask.targetId (fun s f => faultNext ir inp f s) where
  keeps := fun s f => by unfold faultNext; infer_instance
  grew := fun s f => by unfold faultNext; dsimp only; infer_instance

theorem shared_step (ir : PackedIrProg) (inp : X64Stream.Input) :
    StubStep (α := SharedStub × UInt32) Prod.snd (fun s kt => sharedNext ir inp kt.1 kt.2 s) where
  keeps := fun s kt => by
    unfold sharedNext
    cases kt.1 <;> dsimp only
    · unfold emitSingleton; dsimp only; infer_instance
    · unfold emitProbe; dsimp only; infer_instance
    · infer_instance
    · infer_instance
    · infer_instance
    · infer_instance
  grew := fun s kt => by
    unfold sharedNext
    cases kt.1 <;> dsimp only <;> infer_instance

#trjitt_verify_axioms StubStep.stubs_bind
#trjitt_verify_axioms exit_step
#trjitt_verify_axioms fault_step
#trjitt_verify_axioms shared_step

end Trjitt.Backend.X64DriverTotal
