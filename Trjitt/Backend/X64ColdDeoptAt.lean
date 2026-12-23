import Trjitt.Backend.X64ColdDeoptLabel

/-!
# Where a deopt slice's labels lead

`compiled_deopt`: for every task the hot code queued, the final target table binds the label the guards branch to, and the
one the first probe branches to, to the code `deoptNext` wrote for that task.
-/

namespace Trjitt.Backend.X64DriverTotal

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 8000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem grew_deoptNext (ir : PackedIrProg) (inp : X64Stream.Input) (b : ColdDeoptTask) (s : EmitState) :
    Grew s.cb (deoptNext ir inp b s).cb := by
  unfold deoptNext
  cases h2 : b.external <;> cases h1 : b.loopOoc <;>
    simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, Id.run_pure, Id.run_bind] <;>
    (repeat' split) <;> (simp only [Id.run_pure]; (try unfold debit); infer_instance)

section Compiled
variable {ir : PackedIrProg} {plan : MachPlan} (h : DriverFits ir plan)
include h

/-- The state in which the driver writes the code of a task, with the tasks in front of it done. -/
abbrev deoptAt (ir : PackedIrProg) (plan : MachPlan) (l : List ColdDeoptTask) : EmitState :=
  l.foldl (fun s t => deoptNext ir (drvInp plan) t s) (sHot ir (drvInp plan))

/-- **A label bound in front of the state `S` of the cold phase is final**, unless a task behind `S` binds it or a stub waits for it. -/
theorem late_label {l : List ColdDeoptTask} {S : EmitState}
    (eD : sDeopt ir (drvInp plan) = l.foldl (fun s t => deoptNext ir (drvInp plan) t s) S) (hsk : S.targets.skip = 0) {i : Nat}
    (hB : fixedIds ir (drvInp plan) ≤ i) (hi : i < S.targetOffs.size) (hl : ∀ b ∈ l, i ∉ taskIds b) (hp : ¬ StubId S i) :
    i < (sFault ir (drvInp plan)).targetOffs.size ∧ (sFault ir (drvInp plan)).targetOffs[i]! = S.targetOffs[i]! := by
  have hSm : Small (sDeopt ir (drvInp plan)) := small_ooc h (Nat.zero_le _)
  have w2 : Tidy S (sDeopt ir (drvInp plan)) := by rw [eD]; exact tidy_foldl _ (fun t a => tidy_tail ir _ a t) _ _
  -- the tasks behind it
  have k1 : ∀ (l : List ColdDeoptTask) (s : EmitState), (∀ b ∈ l, i ∉ taskIds b) →
      (l.foldl (fun s t => deoptNext ir (drvInp plan) t s) s).targetOffs.size < 2 ^ 32 → s.targets.skip = 0 →
      i < s.targetOffs.size → (l.foldl (fun s t => deoptNext ir (drvInp plan) t s) s).targetOffs[i]! = s.targetOffs[i]! := by
    intro l; induction l with
    | nil => exact fun s _ _ _ _ => rfl
    | cons b l ih =>
      intro s hb hS hs his
      have L := leaves_deoptNext ir (drvInp plan) b s
      have z : (deoptNext ir (drvInp plan) b s).targetOffs.size ≤
          (l.foldl (fun s t => deoptNext ir (drvInp plan) t s) (deoptNext ir (drvInp plan) b s)).targetOffs.size :=
        (tidy_foldl _ (fun t a => tidy_tail ir _ a t) l _).size
      rw [List.foldl_cons] at hS ⊢
      rw [ih _ (fun c hc => hb c (List.mem_cons_of_mem _ hc)) hS (by rw [L.targets]; exact hs) (Nat.lt_of_lt_of_le his L.size)]
      exact L.keep (Nat.lt_of_le_of_lt z hS) hs i his (hb b List.mem_cons_self)
  have e1 : (sDeopt ir (drvInp plan)).targetOffs[i]! = S.targetOffs[i]! := by
    rw [eD, k1 l _ hl (by rw [← eD]; exact hSm.1) hsk hi]
  have hskS : (sDeopt ir (drvInp plan)).targets.skip = 0 := by rw [w2.targets]; exact hsk
  have iS : i < (sDeopt ir (drvInp plan)).targetOffs.size := Nat.lt_of_lt_of_le hi w2.size
  -- the descriptors
  have k2 : ∀ j, j ≤ plan.coldOocDescs.size → (sOoc ir (drvInp plan) j).targetOffs[i]! = S.targetOffs[i]! ∧
      i < (sOoc ir (drvInp plan) j).targetOffs.size ∧ (sOoc ir (drvInp plan) j).targets.skip = 0 := by
    intro j; induction j with
    | zero => exact fun _ => ⟨e1, iS, hskS⟩
    | succ j ih =>
      intro hj
      obtain ⟨x1, x2, x3⟩ := ih (by omega)
      have L := leaves_desc ir (drvInp plan).info (sOoc ir (drvInp plan) j) (drvInp plan).info.coldOocDescs[j]! (oocId ir (drvInp plan) j)
      have hSj := small_ooc h (i := j + 1) hj
      refine ⟨?_, Nat.lt_of_lt_of_le x2 L.size, by have := L.targets; exact (congrArg (·.skip) this).trans x3⟩
      rw [← x1]
      refine L.keep hSj.1 x3 i x2 fun hx => ?_
      rw [List.mem_singleton, oocId_toNat ir _ (fixedIds_lt h) hj] at hx
      have hj' : j < plan.coldOocDescs.size := hj
      have eB : fixedIds ir (drvInp plan) = ir.numSlots + 20 + plan.coldOocDescs.size := rfl
      omega
  obtain ⟨x1, x2, x3⟩ := k2 _ (Nat.le_refl _)
  obtain ⟨m1, m2⟩ := mid_tasks ir (drvInp plan) (sOoc ir (drvInp plan) plan.coldOocDescs.size)
  have m1' : (sMid ir (drvInp plan)).1.targetOffs = (sOoc ir (drvInp plan) plan.coldOocDescs.size).targetOffs := m1
  have iM : i < (sMid ir (drvInp plan)).1.targetOffs.size := by rw [m1']; exact x2
  -- no stub waits for it
  have hno : ¬ StubId (sMid ir (drvInp plan)).1 i := fun hx => by
    have hx := (m2 i).mp hx
    have t2 := w2.trans (tidy_ooc ir (drvInp plan) (sDeopt ir (drvInp plan)) plan.coldOocDescs.size)
    rcases t2.stubs (small_ooc h (Nat.le_refl _)).1 hsk i hx with hy | hy
    · exact hp hy
    · omega
  have hF : (sMid ir (drvInp plan)).1.targetOffs.size ≤ (sFault ir (drvInp plan)).targetOffs.size := by
    have w := restW ir (drvInp plan)
    rw [m1']; exact w.size
  exact ⟨Nat.lt_of_lt_of_le iM hF, by rw [stubs_keep h hB iM hno, m1', x1]⟩

/-- **The code of a deopt slice in the image.** `d` is any task of an ordinary slice; `l1` are the tasks in front of it. -/
theorem compiled_deopt {l1 l2 : List ColdDeoptTask} {d : ColdDeoptTask}
    (hl : (sHot ir (drvInp plan)).coldDeopts.toList = l1 ++ d :: l2) (ho : d.loopOoc = none) :
    LabelAt ir plan d.targetId.toNat (deoptHead d (deoptAt ir plan l1)).cb (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)).cb ∧
      (∀ e, d.external = some e → LabelAt ir plan e.1.toNat (deoptAt ir plan l1).cb
        (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)).cb) ∧
      ColdOp.PoolLe (sHot ir (drvInp plan)).coldRawPool (deoptAt ir plan l1).coldRawPool ∧
      Walk 0 (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)) (sDeopt ir (drvInp plan)) ∧
      (deoptAt ir plan l1).targets = drvTargets ir (drvInp plan) ∧
      (∃ B, Good B (deoptAt ir plan l1) ∧ Small (deoptNext ir (drvInp plan) d (deoptAt ir plan l1))) := by
  have hSm := small_ooc h (Nat.zero_le _)
  have hSm : Small (sDeopt ir (drvInp plan)) := hSm
  have gH : Good (fixedIds ir (drvInp plan)) (sHot ir (drvInp plan)) := good_hot h (Nat.le_refl _)
  have hsH : Small (sHot ir (drvInp plan)) := small_hot h (Nat.le_refl _)
  have T : Tame (sHot ir (drvInp plan)) := tame_hot ir (drvInp plan) _ hsH.1
  have hmem : ∀ b ∈ l1 ++ d :: l2, b ∈ (sHot ir (drvInp plan)).coldDeopts := fun b hb => Array.mem_toList_iff.mp (by rw [hl]; exact hb)
  have hd := hmem d (List.mem_append_right _ List.mem_cons_self)
  have eD : sDeopt ir (drvInp plan) = l2.foldl (fun s t => deoptNext ir (drvInp plan) t s)
      (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)) := by
    unfold sDeopt deoptPhase; rw [← Array.foldl_toList, hl, List.foldl_append, List.foldl_cons]
  -- walks around the task
  have step : ∀ b ∈ l1 ++ d :: l2, ∀ s, Walk (fixedIds ir (drvInp plan)) (sHot ir (drvInp plan)) s →
      Walk (fixedIds ir (drvInp plan)) (sHot ir (drvInp plan)) (deoptNext ir (drvInp plan) b s) := fun b hb s hs => by
    have hb := hmem b hb
    haveI := hs
    exact walk_deoptNext ir _ b s ⟨fun _ hg => (hg.ids.deopt b hb).1⟩ ⟨fun _ hg => (hg.ids.deopt b hb).2.1⟩
      fun x hx => ⟨fun _ hg => (hg.ids.deopt b hb).2.2 x hx⟩
  have w1 : Walk (fixedIds ir (drvInp plan)) (sHot ir (drvInp plan)) (deoptAt ir plan l1) :=
    walk_list_foldl_mem _ _ (fun s b hb hs => step b (List.mem_append_left _ hb) s hs) _ (Walk.refl _ _)
  have hu : (deoptAt ir plan l1).targetOffs.size ≥ (sHot ir (drvInp plan)).targetOffs.size := w1.size
  have hskH : (sHot ir (drvInp plan)).targets.skip = 0 := gH.skip
  have hskU : (deoptAt ir plan l1).targets.skip = 0 := by rw [w1.targets]; exact hskH
  -- a single step from any later state
  have one : ∀ b ∈ l1 ++ d :: l2, ∀ s : EmitState, (sHot ir (drvInp plan)).targetOffs.size ≤ s.targetOffs.size →
      Walk 0 s (deoptNext ir (drvInp plan) b s) := fun b hb s hs => by
    obtain ⟨a1, a2, a3⟩ := gH.ids.deopt b (hmem b hb)
    haveI : Walk 0 s s := .refl _ _
    exact walk_deoptNext ir _ b s ⟨fun _ _ => ⟨Nat.zero_le _, Nat.lt_of_lt_of_le a1.2 hs⟩⟩
      ⟨fun _ _ => ⟨Nat.zero_le _, Nat.lt_of_lt_of_le a2.2 hs⟩⟩
      fun x hx => ⟨fun _ _ => ⟨Nat.zero_le _, Nat.lt_of_lt_of_le (a3 x hx).2 hs⟩⟩
  have wd := one d (List.mem_append_right _ List.mem_cons_self) _ hu
  generalize hU : deoptAt ir plan l1 = u at *
  have w2 : Walk 0 (deoptNext ir (drvInp plan) d u) (sDeopt ir (drvInp plan)) := by
    rw [eD]
    have key : ∀ (l : List ColdDeoptTask) (s : EmitState), (∀ b ∈ l, b ∈ l1 ++ d :: l2) →
        (sHot ir (drvInp plan)).targetOffs.size ≤ s.targetOffs.size →
        Walk 0 s (l.foldl (fun s t => deoptNext ir (drvInp plan) t s) s) := by
      intro l; induction l with
      | nil => exact fun s _ _ => .refl _ _
      | cons b l ih =>
        intro s hb hs
        exact (one b (hb b List.mem_cons_self) s hs).trans (ih _ (fun c hc => hb c (List.mem_cons_of_mem _ hc)) (Nat.le_trans hs (one b (hb b List.mem_cons_self) s hs).size))
    exact key l2 _ (fun b hb => List.mem_append_right _ (List.mem_cons_of_mem _ hb)) (Nat.le_trans hu wd.size)
  have hSd : Small (deoptNext ir (drvInp plan) d u) := w2.small hSm
  have hSu : Small u := wd.small hSd
  have gU : Good (fixedIds ir (drvInp plan)) u := w1.good hSu gH
  -- a label of the task, from behind its code to the end
  have fin : ∀ i ∈ taskIds d, ∀ v, (deoptNext ir (drvInp plan) d u).targetOffs[i]! = v →
      fixedIds ir (drvInp plan) ≤ i ∧ i < (sFault ir (drvInp plan)).targetOffs.size ∧ (sFault ir (drvInp plan)).targetOffs[i]! = v := by
    intro i hi v hv
    have iH : i < (sHot ir (drvInp plan)).targetOffs.size := T.lt i (.inr ⟨d, hd, hi⟩)
    have hB : fixedIds ir (drvInp plan) ≤ i := by
      obtain ⟨a1, a2, a3⟩ := gH.ids.deopt d hd
      unfold taskIds at hi
      rw [ho, List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact a1.1
      · cases hx : d.external with
        | none => rw [hx] at hi; simp at hi
        | some e => rw [hx] at hi; simp at hi; rw [hi]; exact (a3 e hx).1
    have hskD : (deoptNext ir (drvInp plan) d u).targets.skip = 0 := by rw [wd.targets]; exact hskU
    have iD : i < (deoptNext ir (drvInp plan) d u).targetOffs.size := Nat.lt_of_lt_of_le iH (Nat.le_trans hu wd.size)
    have pr := T.pair
    rw [hl] at pr
    have pr2 := (List.pairwise_cons.mp (List.pairwise_append.mp pr).2.1).1
    obtain ⟨x1, x2⟩ := late_label h eD hskD hB iD (fun b hb hx => pr2 b hb i hi hx) (fun hx => by
      have t1 : Tidy (sHot ir (drvInp plan)) (deoptNext ir (drvInp plan) d u) := by
        rw [← hU]
        exact (tidy_foldl _ (fun t a => tidy_tail ir _ a t) _ _).trans (tidy_tail ir _ d _)
      rcases t1.stubs hSd.1 hskH i hx with hy | hy
      · exact T.stub d hd i hi hy
      · omega)
    exact ⟨hB, x1, x2.trans hv⟩
  -- what the task binds
  have L0 := leaves_tail [] ir (drvInp plan) d ((deoptHead d u).markTargetHere d.targetId)
  have eN := deoptNext_split ir (drvInp plan) d u ho
  rw [← eN] at L0
  have hskHd : (deoptHead d u).targets.skip = 0 ∧ u.targetOffs.size ≤ (deoptHead d u).targetOffs.size ∧ Grew u.cb (deoptHead d u).cb := by
    unfold deoptHead
    cases d.external with
    | none => exact ⟨hskU, Nat.le_refl _, .refl _⟩
    | some e => exact ⟨by dsimp only; rw [withCb_tasks, markTargetHere_targets]; exact hskU, by dsimp only; rw [withCb_tasks, mark_size]; exact Nat.le_refl _,
        by dsimp only; infer_instance⟩
  obtain ⟨s1, s2, s3⟩ := hskHd
  have hidT : d.targetId.toNat < u.targetOffs.size := Nat.lt_of_lt_of_le (gH.ids.deopt d hd).1.2 hu
  have gT : Grew (deoptHead d u).cb (deoptNext ir (drvInp plan) d u).cb := by
    rw [eN]
    have := grew_tail ir (drvInp plan) d ((deoptHead d u).markTargetHere d.targetId)
    rwa [markTargetHere_cb] at this
  have hwH : CodeBufFixupsWf (deoptHead d u).cb := (s3.ext (Nat.lt_of_le_of_lt gT.le hSd.2) gU.wf).2
  have gF : Grew (deoptNext ir (drvInp plan) d u).cb (sFault ir (drvInp plan)).cb :=
    w2.cb.trans ((oocW ir (drvInp plan) 0 plan.coldOocDescs.size).cb |> fun g => by
      rw [Nat.zero_add] at g; exact g.trans (restW ir (drvInp plan)).cb)
  have mk : ∀ i ∈ taskIds d, ∀ b : CodeBuf, CodeBufFixupsWf b → Grew b (deoptNext ir (drvInp plan) d u).cb →
      (deoptNext ir (drvInp plan) d u).targetOffs[i]! = b.bytes.size.toUInt32 →
      LabelAt ir plan i b (deoptNext ir (drvInp plan) d u).cb := fun i hi b hw hg hb => by
    obtain ⟨f1, f2, f3⟩ := fin i hi _ hb
    exact label_front h hw hg gF f2 (by unfold fixedIds at f1; omega) (dyn_not_tail f1) f3
  have hSn := hSd.1
  refine ⟨mk _ List.mem_cons_self _ hwH gT ?_, fun e he => mk _ ?_ _ gU.wf (s3.trans gT) ?_, w1.tasks.pool, w2,
    w1.targets.trans ((hotW ir (drvInp plan) 0 (drvInp plan).headers.size).targets |> fun g => by rw [Nat.zero_add] at g; exact g),
    _, gU, hSd⟩
  · rw [L0.keep hSn (by rw [markTargetHere_targets]; exact s1) _ (by rw [mark_size]; omega) List.not_mem_nil,
      mark_get s1 (by omega)]
  · unfold taskIds; rw [he]; simp
  · have hne : d.targetId.toNat ≠ e.1.toNat := by
      have := T.nodup d hd
      unfold taskIds at this
      rw [he, ho] at this
      simpa using this
    have hie : e.1.toNat < u.targetOffs.size := Nat.lt_of_lt_of_le ((gH.ids.deopt d hd).2.2 e he).2 hu
    rw [L0.keep hSn (by rw [markTargetHere_targets]; exact s1) _ (by rw [mark_size]; omega) List.not_mem_nil,
      mark_offs _ _ s1, set!_get!_ne _ hne]
    unfold deoptHead
    rw [he]
    dsimp only
    rw [withCb_tasks, mark_get hskU hie]

omit h in
/-- The tasks in front of one bind no reserved label. -/
theorem deopt_walk {l1 l2 : List ColdDeoptTask} (hl : (sHot ir (drvInp plan)).coldDeopts.toList = l1 ++ l2) :
    Walk (fixedIds ir (drvInp plan)) (sHot ir (drvInp plan)) (deoptAt ir plan l1) := by
  refine walk_list_foldl_mem _ _ (fun s b hb hs => ?_) _ (Walk.refl _ _)
  have hb : b ∈ (sHot ir (drvInp plan)).coldDeopts := Array.mem_toList_iff.mp (by rw [hl]; exact List.mem_append_left _ hb)
  haveI := hs
  exact walk_deoptNext ir _ b s ⟨fun _ hg => (hg.ids.deopt b hb).1⟩ ⟨fun _ hg => (hg.ids.deopt b hb).2.1⟩
    fun x hx => ⟨fun _ hg => (hg.ids.deopt b hb).2.2 x hx⟩

theorem deopt_walk_small {l1 l2 : List ColdDeoptTask} (hl : (sHot ir (drvInp plan)).coldDeopts.toList = l1 ++ l2) :
    Small (deoptAt ir plan l1) := by
  have hSm : Small (sDeopt ir (drvInp plan)) := small_ooc h (Nat.zero_le _)
  have e : sDeopt ir (drvInp plan) = l2.foldl (fun s t => deoptNext ir (drvInp plan) t s) (deoptAt ir plan l1) := by
    unfold sDeopt deoptPhase; rw [← Array.foldl_toList, hl, List.foldl_append]
  rw [e] at hSm
  refine ⟨Nat.lt_of_le_of_lt (tidy_foldl _ (fun t a => tidy_tail ir _ a t) l2 _).size hSm.1, ?_⟩
  have g : ∀ (l : List ColdDeoptTask) (s : EmitState), Grew s.cb (l.foldl (fun s t => deoptNext ir (drvInp plan) t s) s).cb := by
    intro l; induction l with
    | nil => exact fun s => .refl _
    | cons b l ih =>
      intro s
      exact (grew_deoptNext ir _ b s).trans (ih _)
  exact Nat.lt_of_le_of_lt (g l2 _).le hSm.2

/-- **A label a task allocates for itself** lands where the task binds it: `x` is the state it is bound in. -/
theorem task_label {l1 l2 : List ColdDeoptTask} {d : ColdDeoptTask} (hl : (sHot ir (drvInp plan)).coldDeopts.toList = l1 ++ d :: l2)
    (ho : d.loopOoc = none) {x : EmitState} {id : UInt32} (L : Leaves [] (x.markTargetHere id) (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)))
    (W : Grew x.cb (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)).cb) (hnew : (deoptAt ir plan l1).targetOffs.size ≤ id.toNat)
    (hid : id.toNat < x.targetOffs.size) (hsk : x.targets.skip = 0) (hw : CodeBufFixupsWf x.cb)
    (hp : ¬ StubId (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)) id.toNat) :
    LabelAt ir plan id.toNat x.cb (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)).cb := by
  obtain ⟨-, -, -, w2, -, -, -, hSd⟩ := compiled_deopt h hl ho
  have gH : Good (fixedIds ir (drvInp plan)) (sHot ir (drvInp plan)) := good_hot h (Nat.le_refl _)
  have T : Tame (sHot ir (drvInp plan)) := tame_hot ir (drvInp plan) _ (small_hot h (Nat.le_refl _)).1
  have hu : (sHot ir (drvInp plan)).targetOffs.size ≤ (deoptAt ir plan l1).targetOffs.size :=
    (tidy_foldl _ (fun t a => tidy_tail ir _ a t) l1 _).size
  have hB : fixedIds ir (drvInp plan) ≤ id.toNat := Nat.le_trans gH.base (Nat.le_trans hu hnew)
  have eD : sDeopt ir (drvInp plan) = l2.foldl (fun s t => deoptNext ir (drvInp plan) t s)
      (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)) := by
    unfold sDeopt deoptPhase; rw [← Array.foldl_toList, hl, List.foldl_append, List.foldl_cons]
  have hskm : (x.markTargetHere id).targets.skip = 0 := by rw [markTargetHere_targets]; exact hsk
  obtain ⟨x1, x2⟩ := late_label h eD (by rw [L.targets]; exact hskm) hB (by have := L.size; rw [mark_size] at this; omega) (fun b hb hx => by
    have := T.lt _ (.inr ⟨b, Array.mem_toList_iff.mp (by rw [hl]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)), hx⟩)
    omega) hp
  have gF : Grew (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)).cb (sFault ir (drvInp plan)).cb :=
    w2.cb.trans ((oocW ir (drvInp plan) 0 plan.coldOocDescs.size).cb |> fun g => by
      rw [Nat.zero_add] at g; exact g.trans (restW ir (drvInp plan)).cb)
  exact label_front h hw W gF x1 (by unfold fixedIds at hB; omega) (dyn_not_tail hB)
    (by rw [x2, L.keep hSd.1 hskm _ (by rw [mark_size]; exact hid) List.not_mem_nil, mark_get hsk hid])

#trjitt_verify_axioms late_label
#trjitt_verify_axioms task_label
#trjitt_verify_axioms compiled_deopt

end Compiled

end Trjitt.Backend.X64DriverTotal
