import Trjitt.Backend.X64StubBind
import Trjitt.Backend.X64IdBlock

/-!
# Every deopt slice has labels of its own

The hot loop queues a task per guarded slice; the cold phase binds its miss labels. `tame_hot`: no two pending tasks,
stubs or exits of a program share an id. `Leaves` is emission that rebinds no label that was there before.
-/

namespace Trjitt.Backend.X64DriverTotal

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 8000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-! ## Pending ids -/

/-- The labels the cold phase binds for a task. The rejoin label of an ordinary slice is bound in the hot code. -/
def taskIds (d : ColdDeoptTask) : List Nat :=
  d.targetId.toNat :: ((d.external.map fun e => e.1.toNat).toList ++ if d.loopOoc.isSome then [d.rejoinTgt.toNat] else [])

/-- An id a stub is waiting to be bound to. -/
def StubId (t : EmitState) (i : Nat) : Prop :=
  (∃ f ∈ t.faultStubs, f.targetId.toNat = i) ∨ (∃ e ∈ t.exitStubs, e.targetId.toNat = i) ∨
    ∃ (k : SharedStub) (v : UInt32), t.sharedStubs[k]? = some v ∧ v.toNat = i

def Pending (t : EmitState) (i : Nat) : Prop := StubId t i ∨ ∃ d ∈ t.coldDeopts, i ∈ taskIds d

/-- No label is waiting to be bound twice on behalf of a deopt task. -/
structure Tame (t : EmitState) : Prop where
  lt    : ∀ i, Pending t i → i < t.targetOffs.size
  pair  : t.coldDeopts.toList.Pairwise fun a b => ∀ i ∈ taskIds a, i ∉ taskIds b
  nodup : ∀ d ∈ t.coldDeopts, (taskIds d).Nodup
  stub  : ∀ d ∈ t.coldDeopts, ∀ i ∈ taskIds d, ¬ StubId t i

/-- Emission whose new pending ids are ids it allocated. -/
class Tidy (s t : EmitState) : Prop where
  size    : s.targetOffs.size ≤ t.targetOffs.size
  targets : t.targets = s.targets
  stubs   : t.targetOffs.size < 2 ^ 32 → s.targets.skip = 0 → ∀ i, StubId t i → StubId s i ∨ s.targetOffs.size ≤ i
  pend    : t.targetOffs.size < 2 ^ 32 → s.targets.skip = 0 → ∀ i, Pending t i → Pending s i ∨ s.targetOffs.size ≤ i
  tame    : t.targetOffs.size < 2 ^ 32 → s.targets.skip = 0 → Tame s → Tame t

instance Tidy.refl (s : EmitState) : Tidy s s := ⟨Nat.le_refl _, rfl, fun _ _ _ h => .inl h, fun _ _ _ h => .inl h, fun _ _ h => h⟩

theorem Tidy.trans {s t u : EmitState} (h1 : Tidy s t) (h2 : Tidy t u) : Tidy s u where
  size := Nat.le_trans h1.size h2.size
  targets := h2.targets.trans h1.targets
  stubs := fun hS hs i hi => by
    have z1 := h1.size; have z2 := h2.size
    rcases h2.stubs hS (by rw [h1.targets]; exact hs) i hi with h | h
    · exact h1.stubs (by omega) hs i h
    · exact .inr (by omega)
  pend := fun hS hs i hi => by
    have z1 := h1.size; have z2 := h2.size
    rcases h2.pend hS (by rw [h1.targets]; exact hs) i hi with h | h
    · exact h1.pend (by omega) hs i h
    · exact .inr (by omega)
  tame := fun hS hs h => h2.tame hS (by rw [h1.targets]; exact hs) (h1.tame (by have := h2.size; omega) hs h)

/-- A step that leaves the pending lists alone. -/
theorem Tidy.quiet {s t u : EmitState} (h : Tidy s t) (h1 : t.targetOffs.size ≤ u.targetOffs.size) (h2 : u.targets = t.targets)
    (h3 : u.faultStubs = t.faultStubs) (h4 : u.exitStubs = t.exitStubs) (h5 : u.sharedStubs = t.sharedStubs)
    (h6 : u.coldDeopts = t.coldDeopts) : Tidy s u := by
  have eS : ∀ i, StubId u i ↔ StubId t i := fun i => by unfold StubId; rw [h3, h4, h5]
  have eP : ∀ i, Pending u i ↔ Pending t i := fun i => by unfold Pending; rw [eS, h6]
  refine h.trans ⟨h1, h2, fun _ _ i hi => .inl ((eS i).mp hi), fun _ _ i hi => .inl ((eP i).mp hi), fun _ _ T => ?_⟩
  exact ⟨fun i hi => Nat.lt_of_lt_of_le (T.lt i ((eP i).mp hi)) h1, by rw [h6]; exact T.pair, by rw [h6]; exact T.nodup,
    by rw [h6]; exact fun d hd i hi hs => T.stub d hd i hi ((eS i).mp hs)⟩

/-- A step that queues one stub under an id it allocated. -/
theorem Tidy.stub {s t u : EmitState} (h : Tidy s t) (h1 : u.targetOffs.size = t.targetOffs.size + 1) (h2 : u.targets = t.targets)
    (h3 : u.targetOffs.size < 2 ^ 32 → t.targets.skip = 0 → ∀ i, StubId u i → StubId t i ∨ i = t.targetOffs.size)
    (h4 : u.coldDeopts = t.coldDeopts) : Tidy s u := by
  refine h.trans ⟨by omega, h2, fun hS hs i hi => (h3 hS hs i hi).imp id fun h => by omega, fun hS hs i hi => ?_, fun hS hs T => ?_⟩
  · rcases hi with hi | hi
    · rcases h3 hS hs i hi with h | h
      · exact .inl (.inl h)
      · exact .inr (by omega)
    · rw [h4] at hi; exact .inl (.inr hi)
  · refine ⟨fun i hi => ?_, by rw [h4]; exact T.pair, by rw [h4]; exact T.nodup, by
      rw [h4]
      intro d hd i hi hs'
      rcases h3 hS hs i hs' with h | h
      · exact T.stub d hd i hi h
      · have := T.lt i (.inr ⟨d, hd, hi⟩); omega⟩
    rcases hi with hi | hi
    · rcases h3 hS hs i hi with h | h
      · have := T.lt i (.inl h); omega
      · omega
    · rw [h4] at hi; have := T.lt i (.inr hi); omega

instance (priority := low) tidy_code {s : EmitState} (t : EmitState) (f : CodeBuf → CodeBuf) [h : Tidy s t] : Tidy s (t.withCb f) := by
  rcases t with ⟨_, _⟩; exact h.quiet (Nat.le_refl _) rfl rfl rfl rfl rfl

instance tidy_alloc {s : EmitState} (t : EmitState) [h : Tidy s t] : Tidy s t.allocTarget.1 := by
  obtain ⟨h1, h2, _, h4, h5, h6, h7, _⟩ := allocTarget_facts t
  exact h.quiet (by rw [h1, Array.size_push]; omega) h2 h5 h6 h7 h4

instance tidy_mark {s : EmitState} (t : EmitState) (id : UInt32) [h : Tidy s t] : Tidy s (t.markTargetHere id) := by
  obtain ⟨m1, m2, m3, m4, _, _⟩ := mark_tasks t id
  exact h.quiet (by rw [mark_size]; omega) (markTargetHere_targets _ _) m2 m3 m4 m1

theorem new_id {o : Array UInt32} {T : FixedTargets} (h : (o.push (0 : UInt32)).size < 2 ^ 32) (hs : T.skip = 0) :
    (o.size + T.skip).toUInt32.toNat = o.size := by
  rw [Array.size_push] at h; rw [hs]; exact alloc_id h

instance tidy_fault {s : EmitState} (t : EmitState) (pc : UInt32) (r : Nat) (e : ExitCode) (l q : UInt8) [h : Tidy s t] :
    Tidy s (t.allocFaultStub pc r e l q).1 := by
  rcases t with ⟨⟨T, o, fd, f, x, cd, ss, cp, a, b⟩, cb⟩
  refine h.stub (Array.size_push _) rfl (fun hS hs i hi => ?_) rfl
  rcases hi with ⟨g, hg, rfl⟩ | hi
  · rcases Array.mem_push.mp hg with hg | rfl
    · exact .inl (.inl ⟨g, hg, rfl⟩)
    · exact .inr (new_id hS hs)
  · exact .inl (.inr hi)

instance tidy_exit {s : EmitState} (t : EmitState) (pc : UInt32) (r : Nat) [h : Tidy s t] : Tidy s (t.allocExitStub pc r).1 := by
  rcases t with ⟨⟨T, o, fd, f, x, cd, ss, cp, a, b⟩, cb⟩
  refine h.stub (Array.size_push _) rfl (fun hS hs i hi => ?_) rfl
  rcases hi with hi | ⟨g, hg, rfl⟩ | hi
  · exact .inl (.inl hi)
  · rcases Array.mem_push.mp hg with hg | rfl
    · exact .inl (.inr (.inl ⟨g, hg, rfl⟩))
    · exact .inr (new_id hS hs)
  · exact .inl (.inr (.inr hi))

instance tidy_stubFor {s : EmitState} (t : EmitState) (key : SharedStub) [h : Tidy s t] : Tidy s (t.stubFor key).1 := by
  unfold EmitState.stubFor
  split
  · exact h
  · rcases t with ⟨⟨T, o, fd, f, x, cd, ss, cp, a, b⟩, cb⟩
    refine h.stub (Array.size_push _) rfl (fun hS hs i hi => ?_) rfl
    rcases hi with hi | hi | ⟨k, v, hk, rfl⟩
    · exact .inl (.inl hi)
    · exact .inl (.inr (.inl hi))
    · have hk' : (ss.insert key (o.size + T.skip).toUInt32)[k]? = some v := hk
      rw [Std.HashMap.getElem?_insert] at hk'
      split at hk'
      · cases hk'; exact .inr (new_id hS hs)
      · exact .inl (.inr (.inr ⟨k, v, hk', rfl⟩))

instance tidy_run {s : EmitState} (t : EmitState) (ir : PackedIrProg) (sp ep c : Nat) [h : Tidy s t] :
    Tidy s (t.appendColdRun ir sp ep c).1 := by
  unfold EmitState.appendColdRun
  split
  case isFalse => exact h
  rcases t with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact h.quiet (Nat.le_refl _) rfl rfl rfl rfl rfl

/-- `i` is not waiting to be bound in `t`, and was allocated since `s`. -/
structure Free (s t : EmitState) (i : Nat) : Prop where
  lo : s.targetOffs.size ≤ i
  hi : i < t.targetOffs.size
  no : ¬ Pending t i

/-- An allocated id stays free until something queues it. -/
theorem free_alloc {s t : EmitState} (u : EmitState) (h : Tidy s u) (w : Tidy u.allocTarget.1 t) (hS : t.targetOffs.size < 2 ^ 32)
    (hs : s.targets.skip = 0) (T : Tame s) : Free s t u.allocTarget.2.toNat ∧ u.allocTarget.2.toNat = u.targetOffs.size := by
  obtain ⟨h1, h2, h3, _⟩ := allocTarget_facts u
  have z1 := w.size
  have z0 := h.size
  have hu : u.targets.skip = 0 := by rw [h.targets]; exact hs
  rw [h1, Array.size_push] at z1
  have e : u.allocTarget.2.toNat = u.targetOffs.size := by rw [h3, hu, alloc_id (by omega)]
  refine ⟨⟨by omega, by omega, fun hp => ?_⟩, e⟩
  rcases w.pend hS (by rw [h2]; exact hu) _ hp with hp | hp
  · have hq : Pending u u.allocTarget.2.toNat := by
      obtain ⟨_, _, _, h4, h5, h6, h7, _⟩ := allocTarget_facts u
      unfold Pending StubId at hp ⊢; rwa [h4, h5, h6, h7] at hp
    have := (h.tame (by omega) hs T).lt _ hq
    omega
  · rw [h1, Array.size_push] at hp; omega

/-- Queueing a task whose ids are free. -/
theorem Tidy.push {s t : EmitState} (h : Tidy s t) (d : ColdDeoptTask)
    (hd : t.targetOffs.size < 2 ^ 32 → s.targets.skip = 0 → Tame s → (taskIds d).Nodup ∧ ∀ i ∈ taskIds d, Free s t i)
    (hlo : t.targetOffs.size < 2 ^ 32 → s.targets.skip = 0 → ∀ i ∈ taskIds d, s.targetOffs.size ≤ i) :
    Tidy s (t.pushColdDeopt d) := by
  have e : (t.pushColdDeopt d).targetOffs = t.targetOffs ∧ (t.pushColdDeopt d).targets = t.targets ∧
      (t.pushColdDeopt d).coldDeopts = t.coldDeopts.push d ∧ ∀ i, StubId (t.pushColdDeopt d) i ↔ StubId t i := by
    rcases t with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact ⟨rfl, rfl, rfl, fun _ => Iff.rfl⟩
  obtain ⟨e1, e2, e3, e4⟩ := e
  refine ⟨by rw [e1]; exact h.size, e2.trans h.targets, fun hS hs i hi => h.stubs (by rwa [e1] at hS) hs i ((e4 i).mp hi), fun hS hs i hi => ?_, fun hS hs T => ?_⟩
  · rw [e1] at hS
    rcases hi with hi | ⟨g, hg, hi⟩
    · exact h.pend hS hs i (.inl ((e4 i).mp hi))
    · rw [e3] at hg
      rcases Array.mem_push.mp hg with hg | rfl
      · exact h.pend hS hs i (.inr ⟨g, hg, hi⟩)
      · exact .inr (hlo hS hs i hi)
  · rw [e1] at hS
    obtain ⟨k1, k2⟩ := hd hS hs T
    have T' := h.tame hS hs T
    refine ⟨fun i hi => ?_, ?_, ?_, ?_⟩
    · rw [e1]
      rcases hi with hi | ⟨g, hg, hi⟩
      · exact T'.lt i (.inl ((e4 i).mp hi))
      · rw [e3] at hg
        rcases Array.mem_push.mp hg with hg | rfl
        · exact T'.lt i (.inr ⟨g, hg, hi⟩)
        · exact (k2 i hi).hi
    · rw [e3, Array.toList_push, List.pairwise_append]
      refine ⟨T'.pair, List.pairwise_singleton _ _, fun a ha b hb i hi hi' => ?_⟩
      rw [List.mem_singleton] at hb; subst hb
      exact (k2 i hi').no (.inr ⟨a, Array.mem_toList_iff.mp ha, hi⟩)
    · rw [e3]; intro g hg
      rcases Array.mem_push.mp hg with hg | rfl
      · exact T'.nodup g hg
      · exact k1
    · rw [e3]; intro g hg i hi hs'
      rcases Array.mem_push.mp hg with hg | rfl
      · exact T'.stub g hg i hi ((e4 i).mp hs')
      · exact (k2 i hi).no (.inl ((e4 i).mp hs'))

instance tidy_ite {s x y : EmitState} {c : Prop} [Decidable c] [h1 : Tidy s x] [h2 : Tidy s y] : Tidy s (if c then x else y) := by
  split <;> assumption

instance tidy_fst_ite {s : EmitState} {α : Type} {c : Prop} [Decidable c] {p q : EmitState × α} [h1 : Tidy s p.1] [h2 : Tidy s q.1] :
    Tidy s (if c then p else q).1 := by split <;> assumption

instance tidy_eta {s : EmitState} (t : EmitState) [h : Tidy s t] : Tidy s ⟨t.toEmitTasks, t.cb⟩ := h

theorem Tidy.of_tasks {s t u : EmitState} (h : Tidy s t) (e : u.toEmitTasks = t.toEmitTasks) : Tidy s u :=
  h.quiet (by rw [e]; exact Nat.le_refl _) (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e])

class TidyStep (t : EmitState) (m : Id (ForInStep EmitState)) : Prop where
  tidy : Tidy t (stepVal m.run)

instance tidyStep_yield {t : EmitState} (u : EmitState) [h : Tidy t u] : TidyStep t (pure (ForInStep.yield u)) := ⟨h⟩

theorem tidy_loop {s : EmitState} (r : Std.Legacy.Range) (init : EmitState) (f : Nat → EmitState → Id (ForInStep EmitState))
    (h : Tidy s init) (hf : ∀ i t, TidyStep t (f i t)) : Tidy s (forIn r init f : Id EmitState).run :=
  forIn_range_inv (fun t => Tidy s t) r init f h fun i t ht => ht.trans (hf i t).tidy

instance tidy_forIn {s : EmitState} (r : Std.Legacy.Range) (init : EmitState) (f : Nat → EmitState → Id (ForInStep EmitState))
    [h : Tidy s init] [hf : ∀ i t, TidyStep t (f i t)] : Tidy s (forIn r init f : Id EmitState).run := tidy_loop r init f h hf

theorem tidy_foldl {α : Type} (f : EmitState → α → EmitState) (hf : ∀ t a, Tidy t (f t a)) (l : List α) :
    ∀ t : EmitState, Tidy t (l.foldl f t) := by
  induction l with
  | nil => exact fun t => .refl t
  | cons a l ih => exact fun t => (hf t a).trans (ih _)

/-! ## The slot emitters -/

theorem tidy_aluAt (st : EmitState) (ver : Version) (pc : UInt32) (refund : Nat) (s0 s1 is32 isImm : Bool)
    (op : AluOp) (dst src : Reg) (imm : Int32) : Tidy st (emitAluAt st ver pc refund s0 s1 is32 isImm op dst src imm) := by
  unfold emitAluAt
  cases op <;> dsimp only <;> infer_instance

instance tidy_emitAluAt {s : EmitState} (st : EmitState) (ver : Version) (pc : UInt32)
    (refund : Nat) (s0 s1 is32 isImm : Bool) (op : AluOp) (dst src : Reg) (imm : Int32) [h : Tidy s st] :
    Tidy s (emitAluAt st ver pc refund s0 s1 is32 isImm op dst src imm) := h.trans (tidy_aluAt ..)

theorem tidy_op (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc : Nat) (op : IrOpView) (bmax cuB : Nat)
    (w0 w1 slow : Bool) (redirect : Option (UInt32 × Bool)) :
    Tidy st (emitX64Op ir plan st pc op bmax cuB w0 w1 slow redirect) := by
  unfold emitX64Op
  rcases redirect with _ | ⟨dest, inv⟩ <;> cases op <;> dsimp only <;> first
    | infer_instance
    | ((repeat' split) <;> first
        | infer_instance
        | (simp only [Id.run_bind, Id.run_pure]; infer_instance))

instance tidy_emitX64Op {s : EmitState} (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc : Nat)
    (op : IrOpView) (bmax cuB : Nat) (w0 w1 slow : Bool) (redirect : Option (UInt32 × Bool)) [h : Tidy s st] :
    Tidy s (emitX64Op ir plan st pc op bmax cuB w0 w1 slow redirect) := h.trans (tidy_op ..)

theorem tidy_sliceOp (ir : PackedIrProg) (env : SliceEnv) (pc cu : Nat) (tk : EmitTasks) (b : CodeBuf) :
    Tidy ⟨tk, b⟩ (sliceOp ir env pc cu tk b) := by
  simp only [sliceOp, emitX64SliceBody.go]
  split
  · exact .refl _
  · generalize ir.getSlot pc = op
    cases op with
    | fastFrameStoreReg w src off =>
      cases w <;> dsimp only <;> (repeat' split) <;> first
        | infer_instance
        | exact Tidy.of_tasks (.refl _) rfl
    | fastFrameLoad w dst off =>
      cases w <;> dsimp only <;> (repeat' split) <;> first
        | infer_instance
        | exact Tidy.of_tasks (.refl _) rfl
    | _ => dsimp only <;> (repeat' split) <;> first
        | infer_instance
        | exact Tidy.of_tasks (.refl _) rfl

theorem tidy_goE (ir : PackedIrProg) (env : SliceEnv) : ∀ (fuel pc cu : Nat) (tk : EmitTasks) (b : CodeBuf),
    Tidy ⟨tk, b⟩ (goE ir env pc cu fuel tk b)
  | 0, pc, cu, tk, b => by simp only [goE, emitX64SliceBody.go]; exact .refl _
  | fuel + 1, pc, cu, tk, b => by
    by_cases hlt : pc < env.endPc
    · rw [go_succ ir env pc cu fuel tk b hlt]
      exact (tidy_sliceOp ir env pc cu tk b).trans (tidy_goE ir env fuel _ _ _ _)
    · rw [go_done ir env pc cu (fuel + 1) tk b (by omega)]; exact .refl _

instance tidy_body {s : EmitState} (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (sPc ePc bMax cuStart : Nat) (w0 w1 slow : Bool) (xmm : X64Xmm.Plan) [h : Tidy s st] :
    Tidy s (emitX64SliceBody ir plan st sPc ePc bMax cuStart w0 w1 slow xmm) := by
  rw [emitX64SliceBody_eq]
  exact h.trans (tidy_goE ir ⟨plan, ePc, bMax, w0, w1, slow, xmm⟩ _ _ _ _ _)

/-! ## Windows -/

instance tidy_probeSite {s : EmitState} (st : EmitState) (g : WindowGuardPlan) (spill : Bool) (deopt : UInt32)
    [h : Tidy s st] : Tidy s (emitProbeSite st g spill deopt) := by
  unfold emitProbeSite; dsimp only; infer_instance

instance tidy_firstProbe {s : EmitState} (st : EmitState) (g : WindowGuardPlan) (spill : Bool) (deopt : UInt32)
    [h : Tidy s st] : Tidy s (firstProbe st g spill deopt).1 := by
  unfold firstProbe; dsimp only; infer_instance

instance tidy_coveredEdge {s : EmitState} (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc : Nat)
    (route : Option (UInt32 × UInt32 × UInt32)) [h : Tidy s st] : Tidy s (emitCoveredEdge ir plan st pc route) := by
  unfold emitCoveredEdge
  rcases route with _ | ⟨body, cu, ooc⟩ <;> dsimp only <;> infer_instance

instance tidy_restore {s : EmitState} (st : EmitState) (g : WindowGuardPlan) (u : X64Xmm.Use) (spill : Bool)
    (miss : UInt32) [h : Tidy s st] : Tidy s (restoreWindow st g u spill miss) := by
  unfold restoreWindow; dsimp only; infer_instance

instance tidy_saveWindows {s : EmitState} (st : EmitState) (h : X64Xmm.Hint) [Tidy s st] : Tidy s (saveWindows st h) := by
  unfold saveWindows; dsimp only; infer_instance

instance tidy_clear {s : EmitState} (st : EmitState) (mask : UInt16) [h : Tidy s st] : Tidy s (clearWindows st mask) :=
  h.of_tasks (clearWindows_tasks st mask)

instance tidy_repair {s : EmitState} (st : EmitState) (h : X64Xmm.Hint) [t : Tidy s st] : Tidy s (repairReplay st h) := by
  unfold repairReplay
  exact (inferInstance : Tidy s (clearWindows st h.invalidate)).trans
    (tidy_foldl _ (fun t f => by (try dsimp only); infer_instance) _ _)

theorem alloc_num {s t : EmitState} (u : EmitState) (h : Tidy s u) (w : Tidy u.allocTarget.1 t) (hS : t.targetOffs.size < 2 ^ 32)
    (hs : s.targets.skip = 0) : u.allocTarget.2.toNat = u.targetOffs.size := by
  obtain ⟨h1, h2, h3, _⟩ := allocTarget_facts u
  have z1 := w.size
  rw [h1, Array.size_push] at z1
  rw [h3, h.targets, hs, alloc_id (by omega)]

/-- The miss label of a first probe is an id it allocated. -/
theorem firstProbe_num {s t : EmitState} (u : EmitState) (g : WindowGuardPlan) (spill : Bool) (deopt : UInt32) (h : Tidy s u)
    (w : Tidy (firstProbe u g spill deopt).1 t) (hS : t.targetOffs.size < 2 ^ 32) (hs : s.targets.skip = 0) :
    ∀ e, (firstProbe u g spill deopt).2 = some e → u.targetOffs.size ≤ e.1.toNat := by
  unfold firstProbe at w ⊢
  split
  · intro e he; cases he
  · rename_i hc
    rw [ite_eq_right hc] at w
    dsimp only at w ⊢
    intro e he
    cases he
    exact Nat.le_of_eq (alloc_num u h (Tidy.trans (by infer_instance) w) hS hs).symm

/-- The miss label of a first probe is free behind it. -/
theorem firstProbe_free {s t : EmitState} (u : EmitState) (g : WindowGuardPlan) (spill : Bool) (deopt : UInt32) (h : Tidy s u)
    (w : Tidy (firstProbe u g spill deopt).1 t) (hS : t.targetOffs.size < 2 ^ 32) (hs : s.targets.skip = 0) (T : Tame s) :
    ∀ e, (firstProbe u g spill deopt).2 = some e → Free s t e.1.toNat := by
  unfold firstProbe at w ⊢
  split
  · intro e he; cases he
  · rename_i hc
    rw [ite_eq_right hc] at w
    dsimp only at w ⊢
    intro e he
    cases he
    exact (free_alloc u h (Tidy.trans (by infer_instance) w) hS hs T).1

/-- What is known of the miss label a task carries. -/
class ExtNew (s u t : EmitState) (ext : Option (UInt32 × UInt32 × UInt32)) : Prop where
  num  : t.targetOffs.size < 2 ^ 32 → s.targets.skip = 0 → ∀ e, ext = some e → u.targetOffs.size ≤ e.1.toNat
  free : t.targetOffs.size < 2 ^ 32 → s.targets.skip = 0 → Tame s → ∀ e, ext = some e → Free s t e.1.toNat

instance ExtNew.absent {s u t : EmitState} : ExtNew s u t none := ⟨fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩

instance ExtNew.probe {s t : EmitState} (u : EmitState) (g : WindowGuardPlan) (spill : Bool) (deopt : UInt32) [h : Tidy s u]
    [w : Tidy (firstProbe u g spill deopt).1 t] : ExtNew s u t (firstProbe u g spill deopt).2 :=
  ⟨firstProbe_num u g spill deopt h w, firstProbe_free u g spill deopt h w⟩

/-- Queueing a task whose target was allocated first, its rejoin label next and its miss label behind them. -/
theorem push_task {st t : EmitState} (d : ColdDeoptTask) (hd : d.targetId = st.allocTarget.2)
    (hr : d.rejoinTgt = st.allocTarget.1.allocTarget.2) (w : Tidy st.allocTarget.1.allocTarget.1 t)
    (he : ExtNew st st.allocTarget.1.allocTarget.1 t d.external) : Tidy st (t.pushColdDeopt d) := by
  have w1 : Tidy st.allocTarget.1 t := Tidy.trans inferInstance w
  have w0 : Tidy st t := Tidy.trans inferInstance w1
  have z1 : st.allocTarget.1.targetOffs.size = st.targetOffs.size + 1 := by
    rw [(allocTarget_facts st).1, Array.size_push]
  have z2 : st.allocTarget.1.allocTarget.1.targetOffs.size = st.targetOffs.size + 2 := by
    rw [(allocTarget_facts _).1, Array.size_push, z1]
  have num : t.targetOffs.size < 2 ^ 32 → st.targets.skip = 0 → d.targetId.toNat = st.targetOffs.size ∧
      d.rejoinTgt.toNat = st.targetOffs.size + 1 := fun hS hs => by
    rw [hd, hr, alloc_num st (.refl st) w1 hS hs, alloc_num (s := st) st.allocTarget.1 inferInstance w hS hs]
    exact ⟨rfl, z1⟩
  refine w0.push d (fun hS hs T => ?_) (fun hS hs i hi => ?_)
  · obtain ⟨n1, n2⟩ := num hS hs
    have f1 := (free_alloc st (.refl st) w1 hS hs T).1
    have f2 := (free_alloc (s := st) st.allocTarget.1 inferInstance w hS hs T).1
    rw [← hd] at f1
    rw [← hr] at f2
    have k1 := he.num hS hs
    have k2 := he.free hS hs T
    unfold taskIds
    cases hx : d.external with
    | none =>
      cases d.loopOoc with
      | none => simpa using f1
      | some l =>
        simp only [Option.map_none, Option.toList_none, Option.isSome_some, ↓reduceIte, List.nil_append, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true, forall_eq_or_imp, forall_eq]
        exact ⟨by omega, f1, f2⟩
    | some e =>
      have q1 := k1 e hx
      have q2 := k2 e hx
      cases d.loopOoc with
      | none =>
        simp only [Option.map_some, Option.toList_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.append_nil,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true, forall_eq_or_imp, forall_eq]
        exact ⟨by omega, f1, q2⟩
      | some l =>
        simp only [Option.map_some, Option.toList_some, Option.isSome_some, ↓reduceIte, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true,
          forall_eq_or_imp, forall_eq]
        exact ⟨by omega, f1, q2, f2⟩
  · obtain ⟨n1, n2⟩ := num hS hs
    have k1 := he.num hS hs
    unfold taskIds at hi
    rw [List.mem_cons, List.mem_append] at hi
    rcases hi with rfl | hi | hi
    · omega
    · cases hx : d.external with
      | none => rw [hx] at hi; simp at hi
      | some e => rw [hx] at hi; have := k1 e hx; simp at hi; omega
    · split at hi
      · rw [List.mem_singleton] at hi; omega
      · cases hi

instance tidy_push {st t : EmitState} (a b c e f : UInt32) (ext : Option (UInt32 × UInt32 × UInt32)) (l : Option UInt32)
    [w : Tidy st.allocTarget.1.allocTarget.1 t] [he : ExtNew st st.allocTarget.1.allocTarget.1 t ext] :
    Tidy st (t.pushColdDeopt ⟨st.allocTarget.2, a, b, c, e, f, st.allocTarget.1.allocTarget.2, ext, l⟩) :=
  push_task _ rfl rfl w he

/-! ## Slices, loops, blocks -/

theorem tidy_slice (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (blk : MachBlock) (sl : MachSlice)
    (body : Option UInt32) (route : Option (UInt32 × UInt32 × UInt32)) (xmm : X64Xmm.Plan) :
    Tidy st (emitX64Slice ir plan st blk sl body route xmm) := by
  unfold emitX64Slice
  cases body <;> dsimp only <;>
    cases hx : ((X64Xmm.hint xmm sl.startPc.toNat).first.xmm == 0) <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> split
  all_goals (repeat' split) <;> infer_instance

theorem tidy_loopGuards (st : EmitState) (blk : MachBlock) (kind : SliceKind) (ooc : UInt32) :
    Tidy st (loopGuards st blk kind ooc) := by
  unfold loopGuards
  cases kind with
  | plain => exact .refl st
  | guarded1 a => dsimp only; infer_instance
  | guarded2 a b => dsimp only; infer_instance

instance tidy_guards {s : EmitState} (st : EmitState) (blk : MachBlock) (kind : SliceKind) (ooc : UInt32) [h : Tidy s st] :
    Tidy s (loopGuards st blk kind ooc) := h.trans (tidy_loopGuards ..)

instance tidy_debit {s : EmitState} (st : EmitState) (cost ooc : UInt32) [h : Tidy s st] : Tidy s (debit st cost ooc) := by
  unfold debit; infer_instance

instance tidy_iteration {s : EmitState} (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (blk : MachBlock) (tail : LoopSuperblock.Tail) (redirect : Option (UInt32 × Bool)) [Tidy s st] :
    Tidy s (emitIteration ir plan st blk tail redirect) := by
  unfold emitIteration; dsimp only; infer_instance

theorem tidy_loop_block (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (blk : MachBlock) (kind : SliceKind)
    (loop : LoopSuperblock.Plan) (ooc : UInt32) (child : Option (MachBlock × UInt32)) :
    Tidy st (emitLoop ir plan st blk kind loop ooc child) := by
  unfold emitLoop
  simp only [LoopSuperblock.copies, List.foldl]
  rcases child with _ | ⟨c, cold⟩ <;> dsimp only <;> split <;> infer_instance

theorem tidy_ordinary (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (blk : MachBlock) (ooc? : Option UInt32)
    (kind : SliceKind) (body : Option UInt32) (route : Option (UInt32 × UInt32 × UInt32)) (xmm : X64Xmm.Plan) :
    Tidy st (emitOrdinaryBlock ir plan st blk ooc? kind body route xmm) := by
  have fold : ∀ t, Tidy st t → Tidy st (blk.slices.foldl (fun acc sl =>
      if sl.startPc == blk.startPc then emitX64Slice ir plan acc blk { sl with kind } body route xmm
      else emitX64Slice ir plan acc blk sl (xmm := xmm)) t) := by
    intro t ht
    rw [← Array.foldl_toList]
    exact ht.trans (tidy_foldl _ (fun u sl => by
      split
      · exact tidy_slice ..
      · exact tidy_slice ..) _ _)
  unfold emitOrdinaryBlock
  cases ooc? with
  | none =>
    dsimp only
    split
    · infer_instance
    · exact fold _ (by infer_instance)
  | some ooc =>
    dsimp only
    split
    · infer_instance
    · exact fold _ (by infer_instance)

theorem tidy_open (st : EmitState) (inc : UInt16) (pc : UInt32) : Tidy st (blockOpen st inc pc) := by
  unfold blockOpen blockHead
  dsimp only
  split <;> infer_instance

theorem tidy_block (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (i : Nat) (blk : MachBlock)
    (next? : Option Nat) (ooc? : Option UInt32) (kind : SliceKind) (body : Option UInt32)
    (route : Option (UInt32 × UInt32 × UInt32)) (childOoc : UInt32) (xmm : X64Xmm.Plan) (nextBlock : Option MachBlock) :
    Tidy st (emitX64Block ir plan st i blk next? ooc? kind body route childOoc xmm nextBlock) := by
  rw [emitX64Block_split]
  refine (tidy_open st (X64Xmm.hint xmm blk.startPc.toNat).incoming blk.startPc).trans ?_
  generalize blockOpen st (X64Xmm.hint xmm blk.startPc.toNat).incoming blk.startPc = t
  have ord := tidy_ordinary ir plan t blk ooc? kind body route xmm
  unfold blockRest
  dsimp only
  generalize hX : (if (body.isSome || route.isSome) = true then _ else _ : EmitState) = X
  haveI : Tidy t X := by
    rw [← hX]
    split
    · exact ord
    · cases ooc? with
      | none => exact ord
      | some ooc =>
        dsimp only
        split
        · exact tidy_loop_block ..
        · exact ord
  infer_instance

theorem tidy_hot (ir : PackedIrProg) (inp : X64Stream.Input) : ∀ i, Tidy (hotStart ir inp) (hot ir inp i).1
  | 0 => .refl _
  | i + 1 => by
    refine (tidy_hot ir inp i).trans ?_
    have h1 : Tidy (hot ir inp i).1 (blockIn ir inp i (hot ir inp i).1) := by
      unfold blockIn
      split
      · exact tidy_alloc _
      · exact .refl _
    exact h1.trans (tidy_block (i := i) ..)

theorem tame_start (ir : PackedIrProg) (inp : X64Stream.Input) : Tame (hotStart ir inp) := by
  have e : (hotStart ir inp).coldDeopts = #[] ∧ ∀ i, ¬ StubId (hotStart ir inp) i := by
    refine ⟨rfl, fun i hi => ?_⟩
    rcases hi with ⟨f, hf, _⟩ | ⟨f, hf, _⟩ | ⟨k, v, hk, _⟩
    · have hf' : f ∈ (#[] : Array FaultStubTask) := hf
      simp at hf'
    · have hf' : f ∈ (#[] : Array ExitStubTask) := hf
      simp at hf'
    · have hk' : ({} : Std.HashMap SharedStub UInt32)[k]? = some v := hk
      simp at hk'
  refine ⟨fun i hi => ?_, by rw [e.1]; exact List.Pairwise.nil, by rw [e.1]; simp, by rw [e.1]; simp⟩
  rcases hi with hi | ⟨d, hd, _⟩
  · exact absurd hi (e.2 i)
  · rw [e.1] at hd; simp at hd

/-- **Behind the hot loop no two pending labels are the same.** -/
theorem tame_hot (ir : PackedIrProg) (inp : X64Stream.Input) (i : Nat) (hS : (hot ir inp i).1.targetOffs.size < 2 ^ 32) :
    Tame (hot ir inp i).1 := (tidy_hot ir inp i).tame hS rfl (tame_start ir inp)

#trjitt_verify_axioms tidy_slice
#trjitt_verify_axioms tame_hot

end Trjitt.Backend.X64DriverTotal
