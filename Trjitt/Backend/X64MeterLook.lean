import Trjitt.Backend.X64HotLabels
import Trjitt.Backend.X64BlockCompiled

/-!
# The second look of a block's head

A test at a head that can fail while the guest still has a fault in front of it goes to a second look out of line, and that goes back into
the block. `looksBack_in`: in the image of a compiled program both labels stand where `sim_meter_emit` wants them, for a head anywhere
in a block. `door_looksBack` is the head of the block itself; the head a covered edge writes for the next block is another.
-/

namespace Trjitt.Backend.X64DriverTotal

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64BlockRun

/-- The two labels of a head with a second look are where `sim_meter_emit` wants them. -/
def LooksBack (ir : PackedIrProg) (plan : MachPlan) (es : EmitState) (m : Meter.At) : Prop :=
  m.test = true → ¬ m.paid ≤ (m.sure : Int) →
    let es1 := if m.charge == 0 then es else es.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)
    let es2 := if m.charge == 0 then es1.withCb fun b => emitTest64rr b x64Cu x64Cu else es1
    let lookId := es2.allocTarget.2
    let backId := es2.allocTarget.1.allocTarget.2
    let cb := (compileX64CodeBuf ir plan).1
    let offs := (compileX64CodeBuf ir plan).2
    let ptid := (mkFixedTargets ir.numSlots).pcTable
    lookId.toNat < offs.size ∧ ValidX64TargetOff cb offs[lookId.toNat]!.toNat ∧
    x64RemapOff cb offs offs[lookId.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size ∧
    backId.toNat < offs.size ∧ ValidX64TargetOff cb offs[backId.toNat]!.toNat ∧
    x64RemapOff cb offs offs[backId.toNat]!.toNat = x64RemapOff cb offs (Meter.emit es m).cb.bytes.size ∧
    x64RemapOff cb offs offs[backId.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size ∧
    ∃ bLook : CodeBuf, CodeBufFixupsWf bLook ∧ bLook.bytes.size = offs[lookId.toNat]!.toNat ∧
      X64Ext (emitJmpRelaxFixup (emitJccRelaxFixup
        (emitAlu64ri32 bLook .cmp x64Cu (Int32.ofInt ((m.sure : Int) - m.paid))) .l es.targets.oocPureShared) backId) cb

section Compiled
variable {ir : PackedIrProg} {plan : MachPlan}

/-- What `Meter.emit` leaves with a second look: the task in the queue, and the label behind it bound to the cursor. -/
theorem meter_queue {es : EmitState} {m : Meter.At} (ht : m.test = true) (hs : ¬ m.paid ≤ (m.sure : Int)) (hsk : es.targets.skip = 0) :
    let es1 := if m.charge == 0 then es else es.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)
    let es2 := if m.charge == 0 then es1.withCb fun b => emitTest64rr b x64Cu x64Cu else es1
    let E := Meter.emit es m
    E.targetOffs.size < 2 ^ 32 →
    es2.allocTarget.2.toNat = es.targetOffs.size ∧ es2.allocTarget.1.allocTarget.2.toNat = es.targetOffs.size + 1 ∧
    E.targetOffs.size = es.targetOffs.size + 2 ∧ E.targetOffs[es.targetOffs.size + 1]! = E.cb.bytes.size.toUInt32 ∧
    (∀ i, Pending E i → Pending es i ∨ i = es.targetOffs.size) ∧
    ∃ d ∈ E.coldDeopts, d.targetId = es2.allocTarget.2 ∧ d.rejoinTgt = es2.allocTarget.1.allocTarget.2 ∧
      d.look = some (Int32.ofInt ((m.sure : Int) - m.paid)) := by
  dsimp only
  unfold Meter.emit
  dsimp only
  rw [ht, ite_eq_right (by decide), ite_eq_right hs]
  have k2 : (if m.charge == 0 then (if m.charge == 0 then es else es.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)).withCb
      fun b => emitTest64rr b x64Cu x64Cu else (if m.charge == 0 then es else es.withCb fun b => emitAlu64ri32 b .sub x64Cu
        (Int32.ofInt m.charge))).toEmitTasks = es.toEmitTasks := by
    split
    · rw [withCb_tasks]
    · rw [withCb_tasks]
  generalize (if m.charge == 0 then (if m.charge == 0 then es else es.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)).withCb
    fun b => emitTest64rr b x64Cu x64Cu else (if m.charge == 0 then es else es.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge))) = y at k2 ⊢
  have y1 : y.targetOffs = es.targetOffs := by rw [k2]
  have y2 : y.targets = es.targets := by rw [k2]
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, _⟩ := allocTarget_facts y
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, _⟩ := allocTarget_facts y.allocTarget.1
  generalize hz : y.allocTarget.1.allocTarget.1 = z at q1 q2 q4 q5 q6 q7 ⊢
  have zs : z.targetOffs.size = es.targetOffs.size + 2 := by rw [q1, Array.size_push, p1, Array.size_push, y1]
  have psh : ∀ (t : EmitState) (d : ColdDeoptTask), (t.pushColdDeopt d).targetOffs = t.targetOffs ∧ (t.pushColdDeopt d).targets = t.targets ∧
      (t.pushColdDeopt d).cb = t.cb ∧ d ∈ (t.pushColdDeopt d).coldDeopts ∧ ∀ i, Pending (t.pushColdDeopt d) i → Pending t i ∨ i = d.targetId.toNat :=
      fun t d => by
    rcases t with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    refine ⟨rfl, rfl, rfl, Array.mem_push_self, fun i hi => ?_⟩
    rcases hi with hi | ⟨g, hg, hi⟩
    · exact .inl (.inl hi)
    · rcases Array.mem_push.mp hg with hg | rfl
      · exact .inl (.inr ⟨g, hg, hi⟩)
      · exact .inr (List.mem_singleton.mp hi)
  intro hS
  rw [(psh _ _).1, mark_size, withCb_tasks, zs] at hS
  have e1 : y.allocTarget.2.toNat = es.targetOffs.size := by
    rw [p3, y2, hsk, y1, alloc_id (by omega)]
  have e2 : y.allocTarget.1.allocTarget.2.toNat = es.targetOffs.size + 1 := by
    rw [q3, p2, y2, hsk, p1, Array.size_push, y1, alloc_id (by omega)]
  refine ⟨e1, e2, ?_, ?_, fun i hi => ?_, _, (psh _ _).2.2.2.1, rfl, rfl, rfl⟩
  · rw [(psh _ _).1, mark_size, withCb_tasks, zs]
  · rw [(psh _ _).1, (psh _ _).2.2.1, markTargetHere_cb, ← e2]
    exact mark_get (by rw [withCb_tasks, q2, p2, y2]; exact hsk) (by rw [withCb_tasks, zs, e2]; omega)
  · rcases (psh _ _).2.2.2.2 i hi with hi | hi
    · left
      obtain ⟨m1, m2, m3, m4, _⟩ := mark_tasks (z.withCb fun b => emitJccRelaxFixup b .l y.allocTarget.2) y.allocTarget.1.allocTarget.2
      unfold Pending StubId at hi ⊢
      rw [m1, m2, m3, m4, withCb_tasks, q4, q5, q6, q7, p4, p5, p6, p7, k2] at hi
      exact hi
    · exact .inr (hi.trans e1)

/-- The states of block `i` up to its label. -/
theorem S0_facts (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : (est ir (drvInp plan) i).targetOffs.size ≤ (blockS0 ir plan i).targetOffs.size ∧
    (hot ir (drvInp plan) i).1.targetOffs.size ≤ (est ir (drvInp plan) i).targetOffs.size ∧ Tidy (hot ir (drvInp plan) i).1 (blockS0 ir plan i) := by
  have w1 : Walk 0 (hot ir (drvInp plan) i).1 (est ir (drvInp plan) i) := walk_blockIn ir _ _ i _
  have w2 : Tidy (est ir (drvInp plan) i) (blockS0 ir plan i) := by
    unfold blockS0 labelSt blockHead
    dsimp only
    cases proIdAt ir (drvInp plan) i <;> dsimp only <;> (split <;> infer_instance)
  exact ⟨w2.size, w1.size, (tidy_in ir (drvInp plan) i).trans w2⟩

/-- **A head inside block `i` of a compiled program finds its second look, and that finds its way back.** `L`: older labels the block still binds. -/
theorem looksBack_in (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) {i : Nat} (hi : i < (drvInp plan).headers.size)
    {es : EmitState} {m : Meter.At} {L : List Nat} (hL : ∀ x ∈ L, x < es.targetOffs.size)
    (w0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) es)
    (w1 : Walk (fixedIds ir (drvInp plan)) (Meter.emit es m) (hot ir (drvInp plan) (i + 1)).1)
    (t1 : ∀ n, Pending (hot ir (drvInp plan) (i + 1)).1 n → Pending (Meter.emit es m) n ∨ n < es.targetOffs.size ∨ (Meter.emit es m).targetOffs.size ≤ n)
    (l1 : Leaves L (Meter.emit es m) (hot ir (drvInp plan) (i + 1)).1)
    (f1 : Flags (Meter.emit es m) (hot ir (drvInp plan) (i + 1)).1) : LooksBack ir plan es m := by
  intro htest hsure
  have P := placed_block h hs hi
  have wE : Walk (fixedIds ir (drvInp plan)) es (Meter.emit es m) := inferInstance
  have gE := P.good_at (w0.trans wE) w1
  have ges := P.good_at w0 (wE.trans w1)
  have hS1 := small_hot h (i := i + 1) hi
  have hSE := w1.small hS1
  obtain ⟨a1, a2, a3, a4, a5, d, hd, b1, b2, b3⟩ := meter_queue htest hsure ges.skip hSE.1
  dsimp only
  generalize ((if m.charge == 0 then (if m.charge == 0 then es else es.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)).withCb
    fun b => emitTest64rr b x64Cu x64Cu else (if m.charge == 0 then es else es.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)))) = es2
    at a1 a2 b1 b2 ⊢
  have hsH : Small (sHot ir (drvInp plan)) := small_hot h (Nat.le_refl _)
  have T := tame_hot ir (drvInp plan) (drvInp plan).headers.size hsH.1
  -- to the end of the hot code
  have wH := hotW ir (drvInp plan) (i + 1) ((drvInp plan).headers.size - (i + 1))
  rw [Nat.add_sub_cancel' hi] at wH
  have fH : Flags (hot ir (drvInp plan) (i + 1)).1 (sHot ir (drvInp plan)) := by
    have key : ∀ n, Flags (hot ir (drvInp plan) (i + 1)).1 (hot ir (drvInp plan) (i + 1 + n)).1 := fun n => by
      induction n with
      | zero => exact .refl _
      | succ n ih => exact ih.trans (flags_next ir (drvInp plan) (i + 1 + n))
    have := key ((drvInp plan).headers.size - (i + 1)); rwa [Nat.add_sub_cancel' hi] at this
  have tH : Tidy (hot ir (drvInp plan) (i + 1)).1 (sHot ir (drvInp plan)) := by
    have key : ∀ n, Tidy (hot ir (drvInp plan) (i + 1)).1 (hot ir (drvInp plan) (i + 1 + n)).1 := fun n => by
      induction n with
      | zero => exact .refl _
      | succ n ih => exact ih.trans (tidy_next ir (drvInp plan) (i + 1 + n))
    have := key ((drvInp plan).headers.size - (i + 1)); rwa [Nat.add_sub_cancel' hi] at this
  have hdH : d ∈ (sHot ir (drvInp plan)).coldDeopts := fH.tasks d (f1.tasks d hd)
  -- the second look
  obtain ⟨l, r, hl⟩ := List.append_of_mem (Array.mem_toList_iff.mpr hdH)
  obtain ⟨L, -, w2, hT, -, -, hSd⟩ := compiled_deopt h hl
  rw [deoptNext_split] at L
  simp only [deoptTail, b3] at L
  rw [X64LayoutProofs.withCb_cb, markTargetHere_cb, b1, b2] at L
  -- the way back: nothing waits for the label, so it stays where it is
  obtain ⟨z1, z2, -⟩ := S0_facts ir plan i
  have z3 := w0.size
  have hbD : doorBound ir (drvInp plan) ≤ es.targetOffs.size + 1 := by
    have h1 := (hot_ok ir (drvInp plan) i).doorBase
    omega
  have hbB : proBound ir (drvInp plan) ≤ es.targetOffs.size + 1 := by unfold doorBound at hbD; omega
  have hbF : fixedIds ir (drvInp plan) ≤ es.targetOffs.size + 1 := by unfold proBound at hbB; omega
  have hskE : (Meter.emit es m).targets.skip = 0 := gE.skip
  have hsk1 : (hot ir (drvInp plan) (i + 1)).1.targets.skip = 0 := by rw [w1.targets]; exact hskE
  have n1 : ¬ Pending (Meter.emit es m) (es.targetOffs.size + 1) := fun hp => by
    rcases a5 _ hp with hp | hp
    · have := pending_lt ges hp; omega
    · omega
  have s1 := w1.size
  have bB : es.targetOffs.size + 1 < (Meter.emit es m).targetOffs.size := by omega
  have n2 : ¬ Pending (hot ir (drvInp plan) (i + 1)).1 (es.targetOffs.size + 1) := fun hp => by
    rcases t1 _ hp with hp | hp | hp
    · exact n1 hp
    · omega
    · omega
  have n3 : ¬ Pending (sHot ir (drvInp plan)) (es.targetOffs.size + 1) := fun hp =>
    (tH.pend hsH.1 hsk1 _ hp).elim n2 (by omega)
  have s2 := wH.size
  obtain ⟨x1, x2⟩ := free_keep h hbD (Nat.lt_of_lt_of_le bB (Nat.le_trans s1 s2)) n3
  have x3 := leaves_hot (i := i + 1) hs hi hsH.1 hsk1 (es.targetOffs.size + 1) hbB (Nat.lt_of_lt_of_le bB s1) fun id he => by
    change (routeAt ir (drvInp plan) i (hot ir (drvInp plan) i).1).map Prod.fst = some id at he
    unfold routeAt at he
    split at he
    · rename_i hr
      cases he
      have hs0 := (small_hot h (Nat.le_of_lt hi)).1
      have z4 : (est ir (drvInp plan) i).targetOffs.size = (hot ir (drvInp plan) i).1.targetOffs.size + 1 := by
        unfold est blockIn; rw [ite_eq_left hr, alloc_size]
      have en : (hot ir (drvInp plan) i).1.allocTarget.2.toNat = (hot ir (drvInp plan) i).1.targetOffs.size := by
        rw [(allocTarget_facts _).2.2.1, (good_hot h (Nat.le_of_lt hi)).skip, alloc_id (by have := hSE.1; omega)]
      rw [en]; omega
    · cases he
  have x4 := l1.keep hS1.1 hskE (es.targetOffs.size + 1) (by omega) fun hm => by
    have := hL _ hm; omega
  have B : LabelAt ir plan (es.targetOffs.size + 1) (Meter.emit es m).cb (hot ir (drvInp plan) (i + 1)).1.cb :=
    label_front h gE.wf w1.cb (wH.cb.trans ((deoptW ir (drvInp plan)).cb.trans (restW ir (drvInp plan)).cb)) x1
      (by unfold fixedIds at hbF; omega) (dyn_not_tail hbF) (by rw [x2, x3, x4, a4])
  rw [a1] at L ⊢
  rw [a2]
  have eT : es.targets.oocPureShared = (drvTargets ir (drvInp plan)).oocPureShared := by rw [w0.targets, P.targets]
  rw [eT]
  exact ⟨L.lt, L.valid, L.inside, B.lt, B.valid, by rw [B.offset], B.inside, _, L.wf, L.offset.symm, L.ext⟩

/-- A block is its head, and the same block with nothing to do at its head. -/
theorem blockRest_behind (p : MachPlan) (st : EmitState) (blk : MachBlock) (next? : Option Nat) (m : Meter.At) (kind : SliceKind)
    (body : Option UInt32) (route : Option (UInt32 × Meter.At)) (xmm : X64Xmm.Plan) :
    blockRest ir p st blk next? m kind body route xmm =
      blockRest ir p (Meter.emit st m) blk next? { phi := -m.paid } kind body route xmm := by
  have e1 : Meter.emit (Meter.emit st m) { phi := -m.paid } = Meter.emit st m := rfl
  have e2 : ({ phi := -m.paid } : Meter.At).paid = m.paid := by show (0 : Int) - -m.paid = _; omega
  unfold blockRest emitOrdinaryBlock
  rw [e1, e2]

/-- A block is its head and what is behind it. -/
theorem hot_behind (ir : PackedIrProg) (plan : MachPlan) (i : Nat) :
    (hot ir (drvInp plan) (i + 1)).1 = blockRest ir (hotPlan (drvInp plan)) (Meter.emit (doorSt ir (drvInp plan) i) (meterAt ir plan i))
      ((drvInp plan).block i) (nextPcAt ir (drvInp plan) i) { phi := -(meterAt ir plan i).paid } (kindAt ir (drvInp plan) i)
      (hot ir (drvInp plan) i).2 (routeAt ir (drvInp plan) i (hot ir (drvInp plan) i).1) (drvXmm ir (drvInp plan)) := by
  change (hotNext ir (drvInp plan) i (hot ir (drvInp plan) i)).1 = _
  unfold hotNext
  dsimp only
  rw [emitX64Block_split, ← blockRest_behind]
  rfl

/-- What is behind the head of block `i` extends the emission. -/
theorem walk_behind (h : DriverFits ir plan) {i : Nat} (hi : i < (drvInp plan).headers.size) :
    Walk (fixedIds ir (drvInp plan)) (Meter.emit (doorSt ir (drvInp plan) i) (meterAt ir plan i)) (hot ir (drvInp plan) (i + 1)).1 := by
  obtain ⟨z1, z2, -⟩ := S0_facts ir plan i
  have hw : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) (Meter.emit (doorSt ir (drvInp plan) i) (meterAt ir plan i)) := by
    haveI := walk_door ir (drvInp plan) i; infer_instance
  rw [hot_behind]
  refine walk_blockRest (h := .refl _ _) ir _ _ _ _ _ _ _ _ _ fun id hid hS _ => ?_
  have hz := hw.size
  exact ((hot_ok ir (drvInp plan) i).body id hid (small_hot h (Nat.le_of_lt hi))).mono (by omega)

/-- **The head of block `i`.** -/
theorem door_looksBack (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) {i : Nat} (hi : i < (drvInp plan).headers.size) :
    LooksBack ir plan (doorSt ir (drvInp plan) i) (meterAt ir plan i) := by
  have e := hot_behind ir plan i
  have w0 := walk_door ir (drvInp plan) i
  obtain ⟨z1, z2, -⟩ := S0_facts ir plan i
  have hw : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) (Meter.emit (doorSt ir (drvInp plan) i) (meterAt ir plan i)) := by
    haveI := w0; infer_instance
  have hL : ∀ x ∈ ((hot ir (drvInp plan) i).2.map UInt32.toNat).toList, x < (doorSt ir (drvInp plan) i).targetOffs.size := fun x hm => by
    have hz : (blockS0 ir plan i).targetOffs.size ≤ (doorSt ir (drvInp plan) i).targetOffs.size := w0.size
    cases hb : (hot ir (drvInp plan) i).2 with
    | none => rw [hb] at hm; simp at hm
    | some id =>
      rw [hb] at hm; simp at hm
      have := ((hot_ok ir (drvInp plan) i).body id hb (small_hot h (Nat.le_of_lt hi))).2
      omega
  refine looksBack_in h hs hi hL w0 ?_ ?_ ?_ ?_
  · exact walk_behind h hi
  · have T : Tidy (Meter.emit (doorSt ir (drvInp plan) i) (meterAt ir plan i)) (hot ir (drvInp plan) (i + 1)).1 := by
      rw [e]
      have ord := tidy_ordinary ir (hotPlan (drvInp plan)) (Meter.emit (doorSt ir (drvInp plan) i) (meterAt ir plan i)) ((drvInp plan).block i)
        { phi := -(meterAt ir plan i).paid } (kindAt ir (drvInp plan) i) (hot ir (drvInp plan) i).2
        (routeAt ir (drvInp plan) i (hot ir (drvInp plan) i).1) (drvXmm ir (drvInp plan))
      unfold blockRest; dsimp only
      haveI := ord
      infer_instance
    refine fun n hp => (T.pend (small_hot h hi).1 ?_ n hp).imp_right .inr
    have := (hot_ok ir (drvInp plan) (i + 1)).targets
    rw [← T.targets, this]; rfl
  · rw [e]
    have ord := leaves_ordinary (L := ((hot ir (drvInp plan) i).2.map UInt32.toNat).toList) ir (hotPlan (drvInp plan))
      (Meter.emit (doorSt ir (drvInp plan) i) (meterAt ir plan i)) ((drvInp plan).block i)
      { phi := -(meterAt ir plan i).paid } (kindAt ir (drvInp plan) i) (hot ir (drvInp plan) i).2
      (routeAt ir (drvInp plan) i (hot ir (drvInp plan) i).1) (drvXmm ir (drvInp plan)) fun id he => by rw [he]; simp
    unfold blockRest; dsimp only
    haveI := ord
    infer_instance
  · rw [e]
    have ord := flags_ordinary ir (hotPlan (drvInp plan)) (Meter.emit (doorSt ir (drvInp plan) i) (meterAt ir plan i)) ((drvInp plan).block i)
      { phi := -(meterAt ir plan i).paid } (kindAt ir (drvInp plan) i) (hot ir (drvInp plan) i).2
      (routeAt ir (drvInp plan) i (hot ir (drvInp plan) i).1) (drvXmm ir (drvInp plan))
    unfold blockRest; dsimp only
    haveI := ord
    infer_instance

end Compiled

#trjitt_verify_axioms looksBack_in
#trjitt_verify_axioms door_looksBack

end Trjitt.Backend.X64DriverTotal
