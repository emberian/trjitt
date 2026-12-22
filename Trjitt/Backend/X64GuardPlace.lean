import Trjitt.Backend.X64GuardParts
import Trjitt.Backend.X64WinStubs
import Trjitt.Backend.X64WindowLone

/-!
# The labels and stubs of a guarded slice in a compiled program

`Placed3`: the replay of a guarded slice is queued, its labels land where the slice bound them, and its probe stubs and their
resolver are in the image.
-/

namespace Trjitt.Backend.X64BlockRun

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ReturnSites
open Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.Reach

/-! ## The first probe in pieces -/

section Pieces
variable (s : EmitState) (g : WindowGuardPlan)

/-- The label in the cold code a first probe goes to when its inline check fails. -/
abbrev fpMiss : UInt32 := s.allocTarget.2
/-- The label behind the inline check. -/
abbrev fpAfter : UInt32 := s.allocTarget.1.allocTarget.2
/-- The external stub of the probe. -/
abbrev fpStub : EmitState × UInt32 := s.allocTarget.1.allocTarget.1.stubFor (.external g.winSlot g.writable g.span)

/-- The state behind the inline check. -/
def fpMark : EmitState := (fpStub s g).1.withCb fun b =>
  emitX64DeadSiblingGuard b g (if g.writable then frameOffWrWinTbl else frameOffRoWinTbl) (fpMiss s)

/-- The state behind the whole probe. -/
def fpEnd (spill : Bool) : EmitState :=
  if spill then ((fpMark s g).markTargetHere (fpAfter s)).withCb fun b =>
    emitMovqXmmFromGpr b (winSpillXmm g.winSlot) (winHostReg g.winSlot)
  else (fpMark s g).markTargetHere (fpAfter s)

theorem firstProbe_parts (spill : Bool) (dt : UInt32) (h0 : 0 < g.span.toNat) (h1 : g.span.toNat < 2 ^ 31) :
    firstProbe s g spill dt = (fpEnd s g spill, some (fpMiss s, fpAfter s, (fpStub s g).2)) := by
  have hc : (g.span == 0 || g.span ≥ 0x80000000) = false := by
    have e1 : (g.span == 0) = false := by
      rw [beq_eq_false_iff_ne]; rintro e; rw [e] at h0; exact absurd h0 (by decide)
    have e2 : ¬ g.span ≥ 0x80000000 := by
      intro h; have := UInt32.le_iff_toNat_le.mp h
      rw [show (0x80000000 : UInt32).toNat = 2 ^ 31 from by decide] at this; omega
    rw [e1, Bool.false_or]; exact decide_eq_false e2
  unfold firstProbe
  rw [ite_eq_right (by rw [hc]; decide)]
  rfl

instance walk_fpMark {B : Nat} {s0 : EmitState} [Walk B s0 s] : Walk B s0 (fpMark s g) := by unfold fpMark; infer_instance
instance tidy_fpMark {s0 : EmitState} [Tidy s0 s.allocTarget.1.allocTarget.1] : Tidy s0 (fpMark s g) := by unfold fpMark; infer_instance
instance walk_fpEnd {B : Nat} {s0 : EmitState} (spill : Bool) [Walk B s0 s] : Walk B s0 (fpEnd s g spill) := by
  unfold fpEnd fpMark; split <;> infer_instance
instance tidy_fpEnd {s0 : EmitState} (spill : Bool) [Tidy s0 s.allocTarget.1.allocTarget.1] : Tidy s0 (fpEnd s g spill) := by
  unfold fpEnd; split <;> infer_instance

end Pieces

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

/-- What a first guard that probes needs of the image: the labels of its inline check, and its stub with the resolver behind. -/
structure FirstPlace (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (s : EmitState) (sl : MachSlice) (g0 : WindowGuardPlan)
    (g1 : Option WindowGuardPlan) (w : Bool) : Prop where
  parts  : firstPart ir plan i s sl g0 g1 = (fpEnd (armed s) g0 w, some (fpMiss (armed s), fpAfter (armed s), (fpStub (armed s) g0).2))
  miss   : InImage ir plan (fpMiss (armed s))
  after  : InImage ir plan (fpAfter (armed s)) ∧ finalAt ir plan (fpAfter (armed s)).toNat = offAt ir plan (fpMark (armed s) g0)
  stub   : (sMid ir (drvInp plan)).1.sharedStubs[SharedStub.external g0.winSlot g0.writable g0.span]? = some (fpStub (armed s) g0).2
  flag   : flagOf (sSyscall ir (drvInp plan)) g0.writable = true

/-- **Where a guarded slice's labels, stubs and replay are.** -/
structure GuardPlace (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (s : EmitState) (sl : MachSlice) (g0 : WindowGuardPlan)
    (g1 : Option WindowGuardPlan) : Prop where
  queued : replayOf ir plan i s sl g0 g1 ∈ (sHot ir (drvInp plan)).coldDeopts
  dt     : InImage ir plan s.allocTarget.2
  rejoin : finalAt ir plan s.allocTarget.1.allocTarget.2.toNat = offAt ir plan (edgePart ir plan i s sl g0 g1)
  first  : (hintAt ir plan sl.startPc.toNat).first.xmm = 0 →
    FirstPlace ir plan i s sl g0 g1 (spillOf (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 g0)
  second : ∀ g, g1 = some g → (hintAt ir plan sl.startPc.toNat).second.xmm = 0 →
    (sMid ir (drvInp plan)).1.sharedStubs[SharedStub.window g.winSlot g.writable g.span]? =
      some ((firstPart ir plan i s sl g0 g1).1.stubFor (.window g.winSlot g.writable g.span)).2 ∧
    flagOf (sSyscall ir (drvInp plan)) g.writable = true

theorem guard_place (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) (hi : i < (drvInp plan).headers.size)
    {s : EmitState} {sl : MachSlice} {g0 : WindowGuardPlan} {g1 : Option WindowGuardPlan}
    (h0 : 0 < g0.span.toNat) (h31 : g0.span.toNat < 2 ^ 31)
    (hw : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s) (G : Good (fixedIds ir (drvInp plan)) s)
    (A : After ir plan i (guardOut ir plan i s sl g0 g1)) : GuardPlace ir plan i s sl g0 g1 := by
  have hS1 : Small (hot ir (drvInp plan) (i + 1)).1 := small_hot h hi
  have hdyn := (hot_to_fault ir plan (i := i + 1) hi).2
  obtain ⟨I1, -, I3⟩ := compiled_dynIds h
  -- the states
  have TF : Tidy (armed s) (firstPart ir plan i s sl g0 g1).1 := by unfold firstPart firstOut; split <;> infer_instance
  have LF : ∀ L : List Nat, Leaves L (armed s) (firstPart ir plan i s sl g0 g1).1 := fun L => by
    unfold firstPart firstOut; split <;> infer_instance
  have TB : Tidy (firstPart ir plan i s sl g0 g1).1 (edgePart ir plan i s sl g0 g1) := by
    unfold edgePart bodyPart guardsPart secondOut bodyMark
    cases slBody ir plan i sl <;> cases g1 <;> dsimp only <;> (try split) <;> infer_instance
  have LB : ∀ L : List Nat, (∀ x ∈ bodyIds ir plan i, x ∈ L) → Leaves L (firstPart ir plan i s sl g0 g1).1 (edgePart ir plan i s sl g0 g1) := fun L hL => by
    unfold edgePart bodyPart guardsPart secondOut bodyMark
    cases e : slBody ir plan i sl with
    | none => cases g1 <;> dsimp only <;> (try split) <;> infer_instance
    | some id =>
      haveI : ∀ t, Binds L (firstPart ir plan i s sl g0 g1).1 t id := fun _ => ⟨fun _ _ => .inl (hL _ (slBody_mem ir plan i e))⟩
      cases g1 <;> dsimp only <;> (try split) <;> infer_instance
  have WG : ∀ B, Walk B (firstPart ir plan i s sl g0 g1).1 (guardsPart ir plan i s sl g0 g1) := fun B => by unfold guardsPart; infer_instance
  have WB : Walk (fixedIds ir (drvInp plan)) (firstPart ir plan i s sl g0 g1).1 (edgePart ir plan i s sl g0 g1) :=
    ((WG _).trans (walk_bodyPart hw sl g0 g1)).trans (walk_edgePart s sl g0 g1)
  have WF : ∀ B, Walk B s (firstPart ir plan i s sl g0 g1).1 := fun B => by unfold firstPart; infer_instance
  have eF := firstProbe_parts (armed s) g0 (spillOf (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 g0) s.allocTarget.2 h0 h31
  have eP : (hintAt ir plan sl.startPc.toNat).first.xmm = 0 → firstPart ir plan i s sl g0 g1 =
      (fpEnd (armed s) g0 (spillOf (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 g0),
        some (fpMiss (armed s), fpAfter (armed s), (fpStub (armed s) g0).2)) := fun hx => by
    unfold firstPart firstOut; rw [ite_eq_left (beq_iff_eq.mpr hx)]; exact eF
  have eN : (hintAt ir plan sl.startPc.toNat).first.xmm ≠ 0 → (firstPart ir plan i s sl g0 g1).2 = none := fun hx => by
    unfold firstPart firstOut; rw [ite_eq_right (by simpa using hx)]
  have second : ∀ g, g1 = some g → (hintAt ir plan sl.startPc.toNat).second.xmm = 0 →
      TasksLe ((firstPart ir plan i s sl g0 g1).1.stubFor (.window g.winSlot g.writable g.span)).1 (edgePart ir plan i s sl g0 g1) :=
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
  generalize hB : edgePart ir plan i s sl g0 g1 = B at A TB LB WB second ⊢
  generalize hD : replayOf ir plan i s sl g0 g1 = d at A ⊢
  generalize hwe : spillOf (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 g0 = w at eP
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
    have w1 : Walk (fixedIds ir (drvInp plan)) (est ir (drvInp plan) i) (labelSt ir (drvInp plan) i) := walk_blockHead _ _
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
  have ids : ∀ x ∈ taskIds d, x = s.targetOffs.size ∨ ((hintAt ir plan sl.startPc.toNat).first.xmm = 0 ∧ x = (fpMiss (armed s)).toNat) := by
    intro x hx
    rw [← hD] at hx
    unfold taskIds replayOf at hx
    by_cases hx0 : (hintAt ir plan sl.startPc.toNat).first.xmm = 0
    · rw [eP hx0] at hx
      simp only [Option.map_some, Option.toList_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact .inl n1
      · exact .inr ⟨hx0, rfl⟩
    · rw [eN hx0] at hx
      simp only [Option.map_none, Option.toList_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      subst hx; exact .inl n1
  have tB2 : Tidy (armed s) (B.markTargetHere s.allocTarget.1.allocTarget.2) := by
    haveI := TF.trans TB; infer_instance
  have hz2 : 2 ≤ B.targetOffs.size - s.targetOffs.size := by omega
  have missNe : (hintAt ir plan sl.startPc.toNat).first.xmm = 0 → (fpMiss (armed s)).toNat = s.targetOffs.size + 2 ∧
      (fpAfter (armed s)).toNat = s.targetOffs.size + 3 ∧ s.targetOffs.size + 4 ≤ (fpMark (armed s) g0).targetOffs.size ∧
      (fpMark (armed s) g0).targetOffs.size ≤ B.targetOffs.size := fun hx0 => by
    obtain ⟨c1, c2, c3, -⟩ := allocTarget_facts (armed s)
    obtain ⟨d1, d2, d3, -⟩ := allocTarget_facts (armed s).allocTarget.1
    have z3 : (armed s).allocTarget.1.targetOffs.size = s.targetOffs.size + 3 := by rw [c1, Array.size_push, z2]
    have z4 : (armed s).allocTarget.1.allocTarget.1.targetOffs.size = s.targetOffs.size + 4 := by rw [d1, Array.size_push, z3]
    have k3 : (armed s).allocTarget.1.targets.skip = 0 := by rw [c2]; exact k2
    have sM : (fpMark (armed s) g0).targetOffs.size ≤ (fpEnd (armed s) g0 w).targetOffs.size := by
      unfold fpEnd
      split
      · rw [withCb_tasks, mark_size]; exact Nat.le_refl _
      · rw [mark_size]; exact Nat.le_refl _
    have sM' := (inferInstance : Tidy (armed s).allocTarget.1.allocTarget.1 (fpMark (armed s) g0)).size
    rw [eP hx0] at sE'
    have sE' : (fpEnd (armed s) g0 w).targetOffs.size ≤ B.targetOffs.size := sE'
    refine ⟨?_, ?_, by omega, by omega⟩
    · show (armed s).allocTarget.2.toNat = _; rw [c3, k2, alloc_id (by omega), z2]
    · show (armed s).allocTarget.1.allocTarget.2.toNat = _; rw [d3, k3, alloc_id (by omega), z3]
  -- the rejoin label
  have LR := label_lands h hs hi (x := B) (id := s.allocTarget.1.allocTarget.2) (L := []) (by rw [n2]; omega) (by rw [n2]; omega)
    GB.skip GB.wf List.not_mem_nil inferInstance gB' (fun hp => by
      rcases pending_push _ _ hp with hp | hp
      · rcases tB2.pend (by rw [mark_size]; omega) k2 _ hp with hp | hp
        · exact noS _ (by omega) hp
        · omega
      · rcases ids _ hp with e | ⟨hx0, e⟩
        · omega
        · have := (missNe hx0).1; omega) A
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
  · -- the inline check
    have e := eP hx0
    obtain ⟨n3, n4, sM', sMB⟩ := missNe hx0
    have wM : Walk (fixedIds ir (drvInp plan)) s (fpMark (armed s) g0) := inferInstance
    have gME : Grew (fpMark (armed s) g0).cb (fpEnd (armed s) g0 w).cb := by
      unfold fpEnd
      split
      · rw [X64LayoutProofs.withCb_cb, markTargetHere_cb]; infer_instance
      · rw [markTargetHere_cb]; exact .refl _
    have WB1 := WB
    have LB1 := LB (s.allocTarget.1.allocTarget.2.toNat :: bodyIds ir plan i) fun _ h => List.mem_cons_of_mem _ h
    rw [e] at WB1 LB1
    have gMB := gME.trans WB1.cb
    have hSM : Small (fpMark (armed s) g0) := ⟨by omega, by have := gMB.le; have := hSB.2; omega⟩
    have GM := wM.good hSM G
    have LA := label_lands h hs hi (x := fpMark (armed s) g0) (id := fpAfter (armed s)) (L := s.allocTarget.1.allocTarget.2.toNat :: bodyIds ir plan i)
      (by rw [n4]; omega) (by rw [n4]; omega) GM.skip GM.wf (fun hx => by
        rcases List.mem_cons.mp hx with hx | hx
        · rw [n4, n2] at hx; omega
        · have := bodyLt _ hx; omega) (by
        have lE : Leaves (s.allocTarget.1.allocTarget.2.toNat :: bodyIds ir plan i) ((fpMark (armed s) g0).markTargetHere (fpAfter (armed s)))
            (fpEnd (armed s) g0 w) := by unfold fpEnd; split <;> infer_instance
        haveI hr : ∀ t, Binds (s.allocTarget.1.allocTarget.2.toNat :: bodyIds ir plan i) ((fpMark (armed s) g0).markTargetHere (fpAfter (armed s))) t
            s.allocTarget.1.allocTarget.2 := fun _ => ⟨fun _ _ => .inl List.mem_cons_self⟩
        haveI := lE.trans LB1
        infer_instance) (gMB.trans gB') (fun hp => by
          have t4 : Tidy (armed s).allocTarget.1.allocTarget.1 (B.markTargetHere s.allocTarget.1.allocTarget.2) := by
            have t : Tidy (armed s).allocTarget.1.allocTarget.1 (fpEnd (armed s) g0 w) := inferInstance
            have TB' := TB
            rw [e] at TB'
            haveI := t.trans TB'; infer_instance
          have k4 : (armed s).allocTarget.1.allocTarget.1.targets.skip = 0 := by
            rw [(allocTarget_facts _).2.1, (allocTarget_facts _).2.1]; exact k2
          have z4 : (armed s).allocTarget.1.allocTarget.1.targetOffs.size = s.targetOffs.size + 4 := by
            rw [(allocTarget_facts _).1, Array.size_push, (allocTarget_facts _).1, Array.size_push, z2]
          rcases pending_push _ _ hp with hp | hp
          · rcases t4.pend (by rw [mark_size]; omega) k4 _ hp with hp | hp
            · exact noS _ (by omega) ((pending_alloc _ _).mp ((pending_alloc _ _).mp hp))
            · omega
          · rcases ids _ hp with e | ⟨-, e⟩ <;> omega) A
    have tM : TasksLe (fpStub (armed s) g0).1 (fpMark (armed s) g0) := (by unfold fpMark; infer_instance : Walk 0 _ _).tasks
    have tE : TasksLe (fpMark (armed s) g0) (fpEnd (armed s) g0 w) := by
      unfold fpEnd
      split
      · refine (mark_tasksLe _ (fpAfter (armed s))).trans ?_
        generalize (fpMark (armed s) g0).markTargetHere (fpAfter (armed s)) = z
        exact (inferInstance : Walk 0 z (z.withCb _)).tasks
      · exact mark_tasksLe _ _
    have sX := known ((tM.trans tE).trans WB1.tasks) (X64ProgramSim.stub_known _ _)
    rw [hwe]
    exact ⟨e, inI _ (by omega) (by omega), ⟨inI _ (by omega) (by omega), LA.2.1⟩, sX.1, sX.2 _ (by simp [asks])⟩
  · have := known (second g hg hx) (X64ProgramSim.stub_known _ _)
    exact ⟨this.1, this.2 _ (by simp [asks])⟩

end Place

#trjitt_verify_axioms guard_place

end Trjitt.Backend.X64BlockRun
