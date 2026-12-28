import Trjitt.Backend.X64GuardParts
import Trjitt.Backend.X64WinStubs
import Trjitt.Backend.X64WindowLone

/-!
# The labels and stubs of a guarded slice in a compiled program

`Placed3`: the replay of a guarded slice is queued, its labels land where the slice bound them, and its probe stubs and their
resolver are in the image.
-/

namespace Trjitt.Backend.X64BlockRun
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ReturnSites
open Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.Reach

theorem mark_tasksLe (t : EmitState) (id : UInt32) : TasksLe t (t.markTargetHere id) := by
  rcases t with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
  simp only [EmitState.markTargetHere, EmitState.setTargetOff]
  split <;> exact .of_eq rfl rfl rfl rfl

section Place
variable {ir : PackedIrProg} {plan : MachPlan} {i : Nat} {fast : Bool}

theorem push_mem (s : EmitState) (d : ColdDeoptTask) : d ∈ (s.pushColdDeopt d).coldDeopts := by
  rcases s with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact Array.mem_push_self

theorem pending_push (s : EmitState) (d : ColdDeoptTask) {i : Nat} (h : Pending (s.pushColdDeopt d) i) : Pending s i ∨ i ∈ taskIds d := by
  rcases s with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
  rcases h with h | ⟨e, he, hi⟩
  · exact .inl (.inl h)
  · rcases Array.mem_push.mp he with he | rfl
    · exact .inl (.inr ⟨e, he, hi⟩)
    · exact .inr hi

/-- An id of the image, bound inside it. -/
structure InImage (ir : PackedIrProg) (plan : MachPlan) (id : UInt32) : Prop where
  lt     : id.toNat < (compileX64CodeBuf ir plan).2.size
  le     : (compileX64CodeBuf ir plan).2[id.toNat]!.toNat ≤ (compileX64CodeBuf ir plan).1.bytes.size
  inside : finalAt ir plan id.toNat < (compileX64 ir plan).code.size

/-- **Where a guarded slice's labels, stubs and replay are.** -/
structure GuardPlace (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (s : EmitState) (sl : MachSlice) (g0 : WindowGuardPlan)
    (g1 : Option WindowGuardPlan) : Prop where
  queued : replayOf ir plan i s sl g1 ∈ (sHot ir (drvInp plan)).coldDeopts
  dt     : InImage ir plan s.allocTarget.2
  rejoin : finalAt ir plan s.allocTarget.1.allocTarget.2.toNat = offAt ir plan (edgePart ir plan i s sl g0 g1)
  first  : (hintAt ir plan sl.startPc.toNat).first.xmm = 0 →
    (sMid ir (drvInp plan)).1.sharedStubs[SharedStub.window g0.winSlot g0.writable g0.span]? =
      some ((armed s).stubFor (.window g0.winSlot g0.writable g0.span)).2 ∧
    flagOf (sSyscall ir (drvInp plan)) g0.writable = true
  second : ∀ g, g1 = some g → (hintAt ir plan sl.startPc.toNat).second.xmm = 0 →
    (sMid ir (drvInp plan)).1.sharedStubs[SharedStub.window g.winSlot g.writable g.span]? =
      some ((firstPart ir plan i s sl g0 g1).stubFor (.window g.winSlot g.writable g.span)).2 ∧
    flagOf (sSyscall ir (drvInp plan)) g.writable = true

theorem guard_place (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) (hi : i < (drvInp plan).headers.size)
    {s : EmitState} {sl : MachSlice} {g0 : WindowGuardPlan} {g1 : Option WindowGuardPlan}
    (hw : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s) (G : Good (fixedIds ir (drvInp plan)) s)
    (A : After ir plan i (guardOut ir plan i s sl g0 g1)) : GuardPlace ir plan i s sl g0 g1 := by
  have hS1 : Small (hot ir (drvInp plan) (i + 1)).1 := small_hot h hi
  have hdyn := (hot_to_fault ir plan (i := i + 1) hi).2
  obtain ⟨I1, -, I3⟩ := compiled_dynIds h
  -- the states
  have TF : Tidy (armed s) (firstPart ir plan i s sl g0 g1) := by unfold firstPart firstOut; split <;> infer_instance
  have TB : Tidy (firstPart ir plan i s sl g0 g1) (edgePart ir plan i s sl g0 g1) := by
    unfold edgePart bodyPart guardsPart secondOut bodyMark
    cases slBody ir plan i sl <;> cases g1 <;> dsimp only <;> (try split) <;> infer_instance
  have LB : ∀ L : List Nat, (∀ x ∈ bodyIds ir plan i, x ∈ L) → Leaves L (firstPart ir plan i s sl g0 g1) (edgePart ir plan i s sl g0 g1) := fun L hL => by
    unfold edgePart bodyPart guardsPart secondOut bodyMark
    cases e : slBody ir plan i sl with
    | none => cases g1 <;> dsimp only <;> (try split) <;> infer_instance
    | some id =>
      haveI : ∀ t, Binds L (firstPart ir plan i s sl g0 g1) t id := fun _ => ⟨fun _ _ => .inl (hL _ (slBody_mem ir plan i e))⟩
      cases g1 <;> dsimp only <;> (try split) <;> infer_instance
  have WG : ∀ B, Walk B (firstPart ir plan i s sl g0 g1) (guardsPart ir plan i s sl g0 g1) := fun B => by unfold guardsPart; infer_instance
  have WB : Walk (fixedIds ir (drvInp plan)) (firstPart ir plan i s sl g0 g1) (edgePart ir plan i s sl g0 g1) :=
    ((WG _).trans (walk_bodyPart hw sl g0 g1)).trans (walk_edgePart s sl g0 g1)
  have WF : ∀ B, Walk B s (firstPart ir plan i s sl g0 g1) := fun B => by unfold firstPart; infer_instance
  have first : (hintAt ir plan sl.startPc.toNat).first.xmm = 0 →
      TasksLe ((armed s).stubFor (.window g0.winSlot g0.writable g0.span)).1 (edgePart ir plan i s sl g0 g1) := fun hx => by
    refine TasksLe.trans ?_ WB.tasks
    refine (?_ : Walk 0 _ _).tasks
    unfold firstPart firstOut
    rw [ite_eq_left (beq_iff_eq.mpr hx)]
    unfold emitProbeSite
    dsimp only
    infer_instance
  have second : ∀ g, g1 = some g → (hintAt ir plan sl.startPc.toNat).second.xmm = 0 →
      TasksLe ((firstPart ir plan i s sl g0 g1).stubFor (.window g.winSlot g.writable g.span)).1 (edgePart ir plan i s sl g0 g1) :=
    fun g hg hx => by
      subst hg
      refine TasksLe.trans ?_ ((walk_bodyPart hw sl g0 (some g)).trans (walk_edgePart s sl g0 (some g))).tasks
      refine (?_ : Walk 0 _ _).tasks
      unfold guardsPart secondOut
      dsimp only
      rw [ite_eq_left (beq_iff_eq.mpr hx)]
      unfold emitProbeSite
      dsimp only
      infer_instance
  unfold guardOut at A
  generalize hB : edgePart ir plan i s sl g0 g1 = B at A TB LB WB first second ⊢
  generalize hD : replayOf ir plan i s sl g1 = d at A ⊢
  -- sizes and numbers
  have hsk : s.targets.skip = 0 := G.skip
  obtain ⟨a1, a2, a3, -⟩ := allocTarget_facts s
  obtain ⟨b1, b2, b3, -⟩ := allocTarget_facts s.allocTarget.1
  have z1 : s.allocTarget.1.targetOffs.size = s.targetOffs.size + 1 := by rw [a1, Array.size_push]
  have z2 : (armed s).targetOffs.size = s.targetOffs.size + 2 := by rw [b1, Array.size_push, z1]
  have k1 : s.allocTarget.1.targets.skip = 0 := by rw [a2]; exact hsk
  have k2 : (armed s).targets.skip = 0 := by rw [b2]; exact k1
  have sB : B.targetOffs.size ≤ (hot ir (drvInp plan) (i + 1)).1.targetOffs.size := by
    have := A.tidy.size
    have e : ((B.markTargetHere s.allocTarget.1.allocTarget.2).pushColdDeopt d).targetOffs.size = B.targetOffs.size := by
      rcases hq : B.markTargetHere s.allocTarget.1.allocTarget.2 with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
      have := mark_size B s.allocTarget.1.allocTarget.2
      rw [hq] at this
      exact this
    omega
  have sE := TF.size
  have sE' := TB.size
  have small := hS1.1
  have n1 : s.allocTarget.2.toNat = s.targetOffs.size := by rw [a3, hsk, alloc_id (by omega)]
  have n2 : s.allocTarget.1.allocTarget.2.toNat = s.targetOffs.size + 1 := by rw [b3, k1, alloc_id (by omega), z1]
  have hbase := G.base
  have eS0 : (est ir (drvInp plan) i).targetOffs.size ≤ s.targetOffs.size := by
    have w1 : Walk (fixedIds ir (drvInp plan)) (est ir (drvInp plan) i) (labelSt ir (drvInp plan) i) := walk_labelSt ir _ i
    have := hw.size; rw [mark_size] at this; exact Nat.le_trans w1.size this
  have bodyLt : ∀ x ∈ bodyIds ir plan i, x < s.targetOffs.size := fun x hx => by
    unfold bodyIds at hx
    cases hb : (hot ir (drvInp plan) i).2 with
    | none => rw [hb] at hx; simp at hx
    | some r =>
      rw [hb] at hx; simp at hx
      have z1 := ((hot_ok ir (drvInp plan) i).body r hb (small_hot h (Nat.le_of_lt hi))).2
      have w : Walk (fixedIds ir (drvInp plan)) (hot ir (drvInp plan) i).1 (est ir (drvInp plan) i) := walk_blockIn ir _ _ i _
      have z2 := w.size
      omega
  have inI : ∀ id : UInt32, s.targetOffs.size ≤ id.toNat → id.toNat < B.targetOffs.size → InImage ir plan id := fun id l1 l2 => by
    obtain ⟨q1, q2⟩ := I3 id.toNat (by omega) (by omega)
    exact ⟨by omega, q1, q2⟩
  have noS : ∀ id, s.targetOffs.size ≤ id → ¬ Pending (armed s) id := fun id l hp => by
    have := pending_lt G ((pending_alloc _ _).mp ((pending_alloc _ _).mp hp)); omega
  have gB' : Grew B.cb ((B.markTargetHere s.allocTarget.1.allocTarget.2).pushColdDeopt d).cb := by
    rw [pushColdDeopt_cb, markTargetHere_cb]; exact .refl _
  have hSB : Small B := ⟨by omega, by
    have := (gB'.trans A.walk.cb).le; have := hS1.2; omega⟩
  have wSB : Walk (fixedIds ir (drvInp plan)) s B := (WF _).trans WB
  have GB := wSB.good hSB G
  -- what the queued replay waits for
  have ids : ∀ x ∈ taskIds d, x = s.targetOffs.size := by
    intro x hx
    rw [← hD] at hx
    exact (List.mem_singleton.mp hx).trans n1
  have tB2 : Tidy (armed s) (B.markTargetHere s.allocTarget.1.allocTarget.2) := by
    haveI := TF.trans TB; infer_instance
  have hz2 : 2 ≤ B.targetOffs.size - s.targetOffs.size := by omega
  -- the rejoin label
  have LR := label_lands h hs hi (x := B) (id := s.allocTarget.1.allocTarget.2) (L := []) (by rw [n2]; omega) (by rw [n2]; omega)
    GB.skip GB.wf List.not_mem_nil inferInstance gB' (fun hp => by
      rcases pending_push _ _ hp with hp | hp
      · rcases tB2.pend (by rw [mark_size]; omega) k2 _ hp with hp | hp
        · exact noS _ (by omega) hp
        · omega
      · have := ids _ hp; omega) A
  -- the stubs
  have tB : TasksLe B (hot ir (drvInp plan) (i + 1)).1 := by
    refine TasksLe.trans ?_ A.walk.tasks
    refine (mark_tasksLe B s.allocTarget.1.allocTarget.2).trans ?_
    rcases B.markTargetHere s.allocTarget.1.allocTarget.2 with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    exact .of_eq rfl rfl rfl rfl
  have known : ∀ {t : EmitState} {k : SharedStub} {v : UInt32}, TasksLe t B → t.sharedStubs[k]? = some v →
      (sMid ir (drvInp plan)).1.sharedStubs[k]? = some v ∧ ∀ wr, asks wr k = true → flagOf (sSyscall ir (drvInp plan)) wr = true :=
    fun ht hk => by
      have h1 := (ht.trans tB).shared _ _ hk
      exact ⟨(hot_tasks_mid ir plan hi).shared _ _ h1, fun wr ha => resolver_flag ir (drvInp plan) (i := i + 1) hi h1 ha⟩
  refine ⟨?_, inI _ (by omega) (by omega), by rw [hB]; exact LR.2.1, fun hx0 => ?_, fun g hg hx => ?_⟩
  · rw [hD]; exact (A.flags.trans (steps_hot .refl (fun h h' => h.trans h') ir (drvInp plan) (flags_next ir (drvInp plan)) hi)).tasks _ (push_mem _ _)
  · have := known (first hx0) (X64ProgramSim.stub_known _ _)
    exact ⟨this.1, this.2 _ (by simp [asks])⟩
  · have := known (second g hg hx) (X64ProgramSim.stub_known _ _)
    exact ⟨this.1, this.2 _ (by simp [asks])⟩

end Place

#trjitt_verify_axioms guard_place

end Trjitt.Backend.X64BlockRun
