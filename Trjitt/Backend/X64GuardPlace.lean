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

/-- The second probe, if there is one. -/
def secondOut (s : EmitState) (g1 : Option WindowGuardPlan) (w0 w1 : Bool) (dt : UInt32) : EmitState :=
  match g1 with
  | none => s
  | some g => emitProbeSite s g (spillOf w0 w1 g) dt

theorem probesOut_eq {s : EmitState} {g0 : WindowGuardPlan} {g1 : Option WindowGuardPlan} {w0 w1 : Bool} {dt : UInt32}
    (h0 : 0 < g0.span.toNat) (h1 : g0.span.toNat < 2 ^ 31) :
    probesOut s g0 g1 w0 w1 dt = secondOut (fpEnd s g0 (spillOf w0 w1 g0)) g1 w0 w1 dt := by
  unfold probesOut secondOut
  rw [firstProbe_parts s g0 _ dt h0 h1]
  cases g1 <;> rfl

instance walk_second {B : Nat} {s0 : EmitState} (s : EmitState) (g1 : Option WindowGuardPlan) (w0 w1 : Bool) (dt : UInt32) [Walk B s0 s] :
    Walk B s0 (secondOut s g1 w0 w1 dt) := by unfold secondOut; split <;> infer_instance
instance tidy_second {s0 : EmitState} (s : EmitState) (g1 : Option WindowGuardPlan) (w0 w1 : Bool) (dt : UInt32) [Tidy s0 s] :
    Tidy s0 (secondOut s g1 w0 w1 dt) := by unfold secondOut; split <;> infer_instance
instance leaves_second {L : List Nat} {s0 : EmitState} (s : EmitState) (g1 : Option WindowGuardPlan) (w0 w1 : Bool) (dt : UInt32)
    [Leaves L s0 s] : Leaves L s0 (secondOut s g1 w0 w1 dt) := by unfold secondOut; split <;> infer_instance

theorem mark_tasksLe (t : EmitState) (id : UInt32) : TasksLe t (t.markTargetHere id) := by
  rcases t with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
  simp only [EmitState.markTargetHere, EmitState.setTargetOff]
  split <;> exact .of_eq rfl rfl rfl rfl

section Place
variable {ir : PackedIrProg} {plan : MachPlan} {i : Nat} {fast : Bool}

/-- Binding the private label is a step of the emission. -/
theorem walk_bodyMark {s : EmitState} (w : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s) (sl : MachSlice) :
    Walk (fixedIds ir (drvInp plan)) s (bodyMark s (slBody ir plan i sl)) := by
  have hb := body_at ir plan i w sl
  cases e : slBody ir plan i sl with
  | none => exact .refl _ _
  | some id =>
    haveI := (⟨hb id e⟩ : DynAt (fixedIds ir (drvInp plan)) s id).all
    exact (inferInstance : Walk (fixedIds ir (drvInp plan)) s (s.markTargetHere id))

theorem leaves_bodyMark (s : EmitState) (sl : MachSlice) :
    Leaves (bodyIds ir plan i) s (bodyMark s (slBody ir plan i sl)) := by
  cases e : slBody ir plan i sl with
  | none => exact .refl _ _
  | some id =>
    haveI : ∀ t, Binds (bodyIds ir plan i) s t id := fun _ => ⟨fun _ _ => .inl (slBody_mem ir plan i e)⟩
    exact (inferInstance : Leaves (bodyIds ir plan i) s (s.markTargetHere id))

instance tidy_bodyMark {s0 : EmitState} (s : EmitState) (b : Option UInt32) [Tidy s0 s] : Tidy s0 (bodyMark s b) := by
  unfold bodyMark; split <;> infer_instance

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
    (g1 : Option WindowGuardPlan) (w0 w1 : Bool) : Prop where
  first  : firstProbe (armed s) g0 (spillOf w0 w1 g0) s.allocTarget.2 =
             (fpEnd (armed s) g0 (spillOf w0 w1 g0), some (fpMiss (armed s), fpAfter (armed s), (fpStub (armed s) g0).2))
  queued : replayOf ir plan i s sl g0 w0 w1 ∈ (sHot ir (drvInp plan)).coldDeopts
  dt     : InImage ir plan s.allocTarget.2
  miss   : InImage ir plan (fpMiss (armed s))
  after  : InImage ir plan (fpAfter (armed s)) ∧ finalAt ir plan (fpAfter (armed s)).toNat = offAt ir plan (fpMark (armed s) g0)
  rejoin : finalAt ir plan s.allocTarget.1.allocTarget.2.toNat = offAt ir plan (edgeOut ir plan i s sl g0 g1 w0 w1)
  stub   : (sMid ir (drvInp plan)).1.sharedStubs[SharedStub.external g0.winSlot g0.writable g0.span]? = some (fpStub (armed s) g0).2
  flag   : flagOf (sSyscall ir (drvInp plan)) g0.writable = true
  probe  : ∀ g, g1 = some g → (sMid ir (drvInp plan)).1.sharedStubs[SharedStub.window g.winSlot g.writable g.span]? =
             some ((fpEnd (armed s) g0 (spillOf w0 w1 g0)).stubFor (.window g.winSlot g.writable g.span)).2 ∧
             flagOf (sSyscall ir (drvInp plan)) g.writable = true

theorem guard_place (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) (hi : i < (drvInp plan).headers.size)
    {s : EmitState} {sl : MachSlice} {g0 : WindowGuardPlan} {g1 : Option WindowGuardPlan} {w0 w1 : Bool}
    (h0 : 0 < g0.span.toNat) (h31 : g0.span.toNat < 2 ^ 31)
    (hw : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s) (G : Good (fixedIds ir (drvInp plan)) s)
    (A : After ir plan i (((edgeOut ir plan i s sl g0 g1 w0 w1).markTargetHere s.allocTarget.1.allocTarget.2).pushColdDeopt
      (replayOf ir plan i s sl g0 w0 w1))) : GuardPlace ir plan i s sl g0 g1 w0 w1 := by
  have eF := firstProbe_parts (armed s) g0 (spillOf w0 w1 g0) s.allocTarget.2 h0 h31
  have hS1 : Small (hot ir (drvInp plan) (i + 1)).1 := small_hot h hi
  have hdyn := (hot_to_fault ir plan (i := i + 1) hi).2
  obtain ⟨I1, -, I3⟩ := compiled_dynIds h
  -- the states
  generalize hB : edgeOut ir plan i s sl g0 g1 w0 w1 = B at A ⊢
  generalize hD : replayOf ir plan i s sl g0 w0 w1 = d at A ⊢
  let q0 := secondOut (fpEnd (armed s) g0 (spillOf w0 w1 g0)) g1 w0 w1 s.allocTarget.2
  have eB : B = emitCoveredEdge ir (hotPlan (drvInp plan)) (emitX64SliceBody ir (hotPlan (drvInp plan)) (bodyMark q0 (slBody ir plan i sl))
      sl.startPc.toNat sl.endPc.toNat ((drvInp plan).block i).blockMaxCu.toNat sl.cuConsumedBefore.toNat w0 w1 false
      (drvXmm ir (drvInp plan))) sl.endPc.toNat (slRoute ir plan i sl) := by
    rw [← hB]; unfold edgeOut bodyOut; rw [probesOut_eq h0 h31]
  -- sizes and numbers
  have hsk : s.targets.skip = 0 := G.skip
  obtain ⟨a1, a2, a3, -⟩ := allocTarget_facts s
  obtain ⟨b1, b2, b3, -⟩ := allocTarget_facts s.allocTarget.1
  obtain ⟨c1, c2, c3, -⟩ := allocTarget_facts (armed s)
  obtain ⟨d1, d2, d3, -⟩ := allocTarget_facts (armed s).allocTarget.1
  have z1 : s.allocTarget.1.targetOffs.size = s.targetOffs.size + 1 := by rw [a1, Array.size_push]
  have z2 : (armed s).targetOffs.size = s.targetOffs.size + 2 := by rw [b1, Array.size_push, z1]
  have z3 : (armed s).allocTarget.1.targetOffs.size = s.targetOffs.size + 3 := by rw [c1, Array.size_push, z2]
  have z4 : (armed s).allocTarget.1.allocTarget.1.targetOffs.size = s.targetOffs.size + 4 := by rw [d1, Array.size_push, z3]
  have k1 : s.allocTarget.1.targets.skip = 0 := by rw [a2]; exact hsk
  have k2 : (armed s).targets.skip = 0 := by rw [b2]; exact k1
  have k3 : (armed s).allocTarget.1.targets.skip = 0 := by rw [c2]; exact k2
  have k4 : (armed s).allocTarget.1.allocTarget.1.targets.skip = 0 := by rw [d2]; exact k3
  have T4 : Tidy (armed s).allocTarget.1.allocTarget.1 (fpEnd (armed s) g0 (spillOf w0 w1 g0)) := inferInstance
  have TB : Tidy (fpEnd (armed s) g0 (spillOf w0 w1 g0)) B := by rw [eB]; infer_instance
  have wE : Walk (fixedIds ir (drvInp plan)) s (fpEnd (armed s) g0 (spillOf w0 w1 g0)) := inferInstance
  have wEq : Walk (fixedIds ir (drvInp plan)) (fpEnd (armed s) g0 (spillOf w0 w1 g0)) q0 := inferInstance
  have WB : Walk (fixedIds ir (drvInp plan)) (fpEnd (armed s) g0 (spillOf w0 w1 g0)) B := by
    haveI := wEq.trans (walk_bodyMark ((hw.trans wE).trans wEq) sl)
    rw [eB]; infer_instance
  have sB : B.targetOffs.size ≤ (hot ir (drvInp plan) (i + 1)).1.targetOffs.size := by
    have := A.tidy.size
    have e : ((B.markTargetHere s.allocTarget.1.allocTarget.2).pushColdDeopt d).targetOffs.size = B.targetOffs.size := by
      rcases hq : B.markTargetHere s.allocTarget.1.allocTarget.2 with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
      have := mark_size B s.allocTarget.1.allocTarget.2
      rw [hq] at this
      exact this
    omega
  have sE := T4.size
  have sE' := TB.size
  have small := hS1.1
  have n1 : s.allocTarget.2.toNat = s.targetOffs.size := by rw [a3, hsk, alloc_id (by omega)]
  have n2 : s.allocTarget.1.allocTarget.2.toNat = s.targetOffs.size + 1 := by rw [b3, k1, alloc_id (by omega), z1]
  have n3 : (fpMiss (armed s)).toNat = s.targetOffs.size + 2 := by show (armed s).allocTarget.2.toNat = _; rw [c3, k2, alloc_id (by omega), z2]
  have n4 : (fpAfter (armed s)).toNat = s.targetOffs.size + 3 := by show (armed s).allocTarget.1.allocTarget.2.toNat = _; rw [d3, k3, alloc_id (by omega), z3]
  have hbase := G.base
  have inI : ∀ id : UInt32, s.targetOffs.size ≤ id.toNat → id.toNat < s.targetOffs.size + 4 → InImage ir plan id := fun id l1 l2 => by
    obtain ⟨q1, q2⟩ := I3 id.toNat (by omega) (by omega)
    exact ⟨by omega, q1, q2⟩
  -- nothing waits for the two labels bound here
  have free : ∀ id, s.targetOffs.size ≤ id → id < s.targetOffs.size + 4 → ¬ Pending (B.markTargetHere s.allocTarget.1.allocTarget.2) id := by
    intro id l1 l2 hp
    have t : Tidy (armed s).allocTarget.1.allocTarget.1 (B.markTargetHere s.allocTarget.1.allocTarget.2) := by
      haveI := T4.trans TB; infer_instance
    rcases t.pend (by rw [mark_size]; omega) k4 id hp with hp | hp
    · have := pending_lt G ((pending_alloc _ _).mp ((pending_alloc _ _).mp ((pending_alloc _ _).mp ((pending_alloc _ _).mp hp))))
      omega
    · omega
  have ids : ∀ x ∈ taskIds d, x = s.targetOffs.size ∨ x = s.targetOffs.size + 2 := by
    intro x hx
    rw [← hD] at hx
    unfold taskIds replayOf at hx
    rw [eF] at hx
    simp only [Option.map_some, Option.toList_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl n1
    · exact .inr n3
  have free' : ∀ id, s.targetOffs.size ≤ id → id < s.targetOffs.size + 4 → id ≠ s.targetOffs.size → id ≠ s.targetOffs.size + 2 →
      ¬ Pending ((B.markTargetHere s.allocTarget.1.allocTarget.2).pushColdDeopt d) id := fun id l1 l2 l3 l4 hp => by
    rcases pending_push _ _ hp with hp | hp
    · exact free id l1 l2 hp
    · rcases ids _ hp with e | e
      · exact l3 e
      · exact l4 e
  -- walks
  have wSB := wE.trans WB
  have gB' : Grew B.cb ((B.markTargetHere s.allocTarget.1.allocTarget.2).pushColdDeopt d).cb := by
    rw [pushColdDeopt_cb, markTargetHere_cb]; exact .refl _
  have hSB : Small B := ⟨by omega, by
    have := (gB'.trans A.walk.cb).le; have := hS1.2; omega⟩
  have GB := wSB.good hSB G
  have wM : Walk (fixedIds ir (drvInp plan)) s (fpMark (armed s) g0) := inferInstance
  have gME : Grew (fpMark (armed s) g0).cb (fpEnd (armed s) g0 (spillOf w0 w1 g0)).cb := by
    unfold fpEnd
    split
    · rw [X64LayoutProofs.withCb_cb, markTargetHere_cb]; infer_instance
    · rw [markTargetHere_cb]; exact .refl _
  have gMB := gME.trans WB.cb
  have sM : (fpMark (armed s) g0).targetOffs.size ≤ (fpEnd (armed s) g0 (spillOf w0 w1 g0)).targetOffs.size := by
    unfold fpEnd
    split
    · rw [withCb_tasks, mark_size]; exact Nat.le_refl _
    · rw [mark_size]; exact Nat.le_refl _
  have sM' : s.targetOffs.size + 4 ≤ (fpMark (armed s) g0).targetOffs.size := by
    have := (inferInstance : Tidy (armed s).allocTarget.1.allocTarget.1 (fpMark (armed s) g0)).size
    omega
  have hSM : Small (fpMark (armed s) g0) := ⟨by have := hSB.1; omega, by have := gMB.le; have := hSB.2; omega⟩
  have GM := wM.good hSM G
  -- the labels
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
  have LA := label_lands h hs hi (x := fpMark (armed s) g0) (id := fpAfter (armed s))
    (L := s.allocTarget.1.allocTarget.2.toNat :: bodyIds ir plan i)
    (by rw [n4]; omega) (by rw [n4]; omega) GM.skip GM.wf (fun hx => by
      rcases List.mem_cons.mp hx with hx | hx
      · rw [n4, n2] at hx; omega
      · have := bodyLt _ hx; omega) (by
      haveI hr : ∀ t, Binds (s.allocTarget.1.allocTarget.2.toNat :: bodyIds ir plan i) ((fpMark (armed s) g0).markTargetHere (fpAfter (armed s))) t
          s.allocTarget.1.allocTarget.2 := fun _ => ⟨fun _ _ => .inl List.mem_cons_self⟩
      have lE : Leaves (s.allocTarget.1.allocTarget.2.toNat :: bodyIds ir plan i) ((fpMark (armed s) g0).markTargetHere (fpAfter (armed s)))
          (fpEnd (armed s) g0 (spillOf w0 w1 g0)) := by unfold fpEnd; split <;> infer_instance
      haveI := lE
      haveI : Leaves (s.allocTarget.1.allocTarget.2.toNat :: bodyIds ir plan i) ((fpMark (armed s) g0).markTargetHere (fpAfter (armed s)))
          (bodyMark q0 (slBody ir plan i sl)) :=
        (inferInstance : Leaves _ _ q0).trans ((leaves_bodyMark q0 sl).mono fun _ h => List.mem_cons_of_mem _ h)
      rw [eB]; infer_instance) (gMB.trans gB') (free' _ (by omega) (by omega) (by omega) (by omega)) A
  have LR := label_lands h hs hi (x := B) (id := s.allocTarget.1.allocTarget.2) (L := []) (by rw [n2]; omega) (by rw [n2]; omega)
    GB.skip GB.wf List.not_mem_nil inferInstance gB' (free' _ (by omega) (by omega) (by omega) (by omega)) A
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
  have tM : TasksLe (fpStub (armed s) g0).1 (fpMark (armed s) g0) := (by unfold fpMark; infer_instance : Walk 0 _ _).tasks
  have tE : TasksLe (fpMark (armed s) g0) (fpEnd (armed s) g0 (spillOf w0 w1 g0)) := by
    unfold fpEnd
    split
    · refine (mark_tasksLe _ (fpAfter (armed s))).trans ?_
      generalize (fpMark (armed s) g0).markTargetHere (fpAfter (armed s)) = z
      exact (inferInstance : Walk 0 z (z.withCb _)).tasks
    · exact mark_tasksLe _ _
  have sX := known ((tM.trans tE).trans WB.tasks) (X64ProgramSim.stub_known _ _)
  refine ⟨eF, ?_, inI _ (by omega) (by omega), inI _ (by omega) (by omega), ⟨inI _ (by omega) (by omega), LA.2.1⟩, by rw [hB]; exact LR.2.1, sX.1,
    sX.2 _ (by simp [asks]), fun g hg => ?_⟩
  · rw [hD]; exact (A.flags.trans (steps_hot .refl (fun h h' => h.trans h') ir (drvInp plan) (flags_next ir (drvInp plan)) hi)).tasks _ (push_mem _ _)
  · subst hg
    have := known (t := ((fpEnd (armed s) g0 (spillOf w0 w1 g0)).stubFor (.window g.winSlot g.writable g.span)).1)
      (by have t1 : TasksLe ((fpEnd (armed s) g0 (spillOf w0 w1 g0)).stubFor (.window g.winSlot g.writable g.span)).1 q0 :=
            (by unfold q0 secondOut emitProbeSite; dsimp only; infer_instance : Walk 0 _ q0).tasks
          have t2 : TasksLe q0 B := by
            haveI := walk_bodyMark ((hw.trans wE).trans wEq) sl
            exact (by rw [eB]; infer_instance : Walk (fixedIds ir (drvInp plan)) q0 B).tasks
          exact t1.trans t2) (X64ProgramSim.stub_known _ _)
    exact ⟨this.1, this.2 _ (by simp [asks])⟩

end Place

#trjitt_verify_axioms guard_place

end Trjitt.Backend.X64BlockRun
