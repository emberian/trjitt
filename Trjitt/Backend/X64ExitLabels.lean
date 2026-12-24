import Trjitt.Backend.X64StubBind

/-!
# The labels of the exit stubs, the direct-call thunks, the depth pad and the pc table

In the image of a compiled program each pending exit stub's id is bound to that stub's code
(`compiled_exitStub`), each shared stub's id to its code (`compiled_shared`, with the items of a
direct-call thunk in `compiled_directThunk`), the depth fault to its pad (`compiled_depthPad`), and the
pc table's id to the table (`compiled_pcTable`). `exitAt_of_alloc` and `thunkAt_of_stubFor` give the first
two for an `allocExitStub` and a `stubFor` anywhere in the emission.
-/

namespace Trjitt.Backend.X64DriverTotal

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk
open Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64CallKit Trjitt.Backend.X64Rel

variable {ir : PackedIrProg} {plan : MachPlan}

/-! ## The states between the cold descriptors and the trap stubs -/

/-- The state behind the shared stubs, in front of the depth pad. -/
def sStubs (ir : PackedIrProg) (inp : X64Stream.Input) : EmitState :=
  (stubList (sMid ir inp).1).foldl (fun s kt => sharedNext ir inp kt.1 kt.2 s) (sMid ir inp).1

theorem shared_eq (ir : PackedIrProg) (inp : X64Stream.Input) : sShared ir inp =
    ((sStubs ir inp).markTargetHere (drvTargets ir inp).directDepthFault).withCb fun b =>
      emitJmpFixup (emitMov32ri (emitAlu64ri32 b .add rsp 8) rax ExitCode.callDepthExceeded.toUInt32)
        (drvTargets ir inp).epilogueCommon := rfl

theorem pad_walk (ir : PackedIrProg) (inp : X64Stream.Input) (B : Nat) :
    Walk B ((sStubs ir inp).markTargetHere (drvTargets ir inp).directDepthFault) (sShared ir inp) := by
  rw [shared_eq]; infer_instance

/-- Sizes and laws of the states up to the trap stubs. -/
structure StubStages (ir : PackedIrProg) (plan : MachPlan) : Prop where
  mid    : Good (fixedIds ir (drvInp plan)) (sMid ir (drvInp plan)).1
  stubs  : Good (fixedIds ir (drvInp plan)) (sStubs ir (drvInp plan))
  shared : Good (fixedIds ir (drvInp plan)) (sShared ir (drvInp plan))
  exit   : Good (fixedIds ir (drvInp plan)) (sExit ir (drvInp plan))
  fault  : Small (sFault ir (drvInp plan))
  sExit  : Small (sExit ir (drvInp plan))
  sShared : Small (sShared ir (drvInp plan))
  sStubs : Small (sStubs ir (drvInp plan))
  sMid   : Small (sMid ir (drvInp plan)).1

theorem stub_stages (h : DriverFits ir plan) : StubStages ir plan := by
  have hF : Small (sFault ir (drvInp plan)) := small_of_reach (tail_all h).reach h.small
  have w6 : Walk (fixedIds ir (drvInp plan)) (sExit ir (drvInp plan)) (sFault ir (drvInp plan)) :=
    walk_faultPhase _ ir _ _
  have w5 : Walk (fixedIds ir (drvInp plan)) (sShared ir (drvInp plan)) (sExit ir (drvInp plan)) :=
    walk_exitPhase _ ir _ _
  have w4 := pad_walk ir (drvInp plan) (fixedIds ir (drvInp plan))
  have w2 : Walk (fixedIds ir (drvInp plan)) (sMid ir (drvInp plan)).1 (sStubs ir (drvInp plan)) :=
    walk_sharedStubs _ ir _ _
  have w1 : Walk (fixedIds ir (drvInp plan)) (sOoc ir (drvInp plan) (drvInp plan).info.coldOocDescs.size)
      (sMid ir (drvInp plan)).1 := walk_midPhase _ ir _ _
  have hE := w6.small hF
  have hS := w5.small hE
  have hP := small_mark (w4.small hS)
  have hM := w2.small hP
  have g1 := w1.good hM (good_ooc h (Nat.le_refl _))
  have g2 := w2.good hP g1
  have g3 := w4.good hS (g2.mark hP.2 _)
  exact ⟨g1, g2, g3, w5.good hE g3, hF, hE, hS, hP, hM⟩

/-- A label bound when the trap stubs are out, and not by a later phase. -/
theorem label_front (h : DriverFits ir plan) {i : Nat} {b b' : CodeBuf} (hw : CodeBufFixupsWf b)
    (g : Grew b b') (gF : Grew b' (sFault ir (drvInp plan)).cb)
    (hi : i < (sFault ir (drvInp plan)).targetOffs.size) (hn : ir.numSlots ≤ i)
    (hks : ¬ At ir [9, 0, 3, 5, 6, 18, 1, 2, 8, 10, 11, 12, 13, 14, 19, 16, 4, 17, 7] i)
    (hb : (sFault ir (drvInp plan)).targetOffs[i]! = b.bytes.size.toUInt32) :
    LabelAt ir plan i b b' := by
  have T := tail_all h
  have hfi := fixedIds_lt h
  have hk := skip_fault ir (drvInp plan)
  refine label_mk h hw g (gF.trans T.reach.tab.cb) (Nat.lt_of_lt_of_le hi T.reach.tab.size) ?_ (Or.inl hn) fun e => ?_
  · rw [tail_keep T hi hks, hb]
  · rw [e]
    exact inside_before h hw ((g.trans gF).trans ((r_overrun ir _ hfi hk).tab.cb.trans
      ((r_epilogue ir _ hfi hk).tab.cb.trans ((r_faultShared ir _ hfi hk).tab.cb.trans
        (r_oocPure ir _ hfi hk).tab.cb))))

theorem dyn_not_tail {i : Nat} (h : fixedIds ir (drvInp plan) ≤ i) :
    ¬ At ir [9, 0, 3, 5, 6, 18, 1, 2, 8, 10, 11, 12, 13, 14, 19, 16, 4, 17, 7] i :=
  not_at_ge (by decide) (by unfold fixedIds at h; omega)

/-- The trap stubs leave every id alone that is none of theirs. -/
theorem fault_keep (h : DriverFits ir plan) {i : Nat} (hi : i < (sExit ir (drvInp plan)).targetOffs.size)
    (hne : ∀ f ∈ (sExit ir (drvInp plan)).faultStubs, f.targetId.toNat ≠ i) :
    (sFault ir (drvInp plan)).targetOffs[i]! = (sExit ir (drvInp plan)).targetOffs[i]! := by
  have S := stub_stages h
  have e : sFault ir (drvInp plan) = (sExit ir (drvInp plan)).faultStubs.toList.foldl
      (fun s f => faultNext ir (drvInp plan) f s) (sExit ir (drvInp plan)) := by
    unfold sFault faultPhase; rw [Array.foldl_toList]
  have hS := S.fault.1
  rw [e] at hS ⊢
  exact (fault_step ir _).fold_keep _ _ hS S.exit.skip hi fun f hf => hne f (Array.mem_toList_iff.mp hf)

theorem exit_fold (ir : PackedIrProg) (inp : X64Stream.Input) : sExit ir inp =
    (sShared ir inp).exitStubs.toList.foldl (fun s e => exitNext ir inp e s) (sShared ir inp) := by
  unfold sExit exitPhase; rw [Array.foldl_toList]

/-! ## Exit stubs -/

/-- **An exit stub in the compiled image.** The id of every pending stub is bound to that stub's code. -/
theorem compiled_exitStub (h : DriverFits ir plan) {e : ExitStubTask}
    (he : e ∈ (sShared ir (drvInp plan)).exitStubs) :
    ∃ b b', LabelAt ir plan e.targetId.toNat b b' ∧
      Emits b b' (exitTopItems e.haltPc e.cuRefund.toNat (drvTargets ir (drvInp plan)).epilogueCommon) := by
  have S := stub_stages h
  have H := exit_step ir (drvInp plan)
  have hE := exit_fold ir (drvInp plan)
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem (Array.mem_toList_iff.mpr he)
  have hne := S.shared.ids.exitNe
  rw [hl] at hne hE
  obtain ⟨_, hne2, _⟩ := List.pairwise_append.mp hne
  have hl2 : ∀ b ∈ l2, b.targetId.toNat ≠ e.targetId.toNat := fun b hb x =>
    (List.pairwise_cons.mp hne2).1 b hb (UInt32.toNat_inj.mp x.symm)
  have hid := S.shared.ids.exit e he
  have hsz := S.sExit.1
  rw [hE] at hsz
  obtain ⟨b1, g1, g2⟩ := H.stubs_bind _ hsz S.shared.skip hid.2 hl2
  rw [← hE] at b1 g2
  have hEf : (sExit ir (drvInp plan)).exitStubs = (sShared ir (drvInp plan)).exitStubs := by
    rw [exit_fold]; exact (H.fold_facts _ _).2.2.2.1
  have hzE : e.targetId.toNat < (sExit ir (drvInp plan)).targetOffs.size := by
    rw [hE]; exact Nat.lt_of_lt_of_le hid.2 (H.fold_facts _ _).2.1
  have wF : Walk (fixedIds ir (drvInp plan)) (sExit ir (drvInp plan)) (sFault ir (drvInp plan)) :=
    walk_faultPhase _ ir _ _
  generalize hu : l1.foldl (fun s e => exitNext ir (drvInp plan) e s) (sShared ir (drvInp plan)) = u at b1 g1 g2
  have gs := H.grew u e
  have hwu := (g1.ext (Nat.lt_of_le_of_lt (gs.trans g2).le S.sExit.2) S.shared.wf).2
  refine ⟨u.cb, _, label_front h hwu gs (g2.trans wF.cb) (Nat.lt_of_lt_of_le hzE wF.size)
    (by have := hid.1; unfold fixedIds at this; omega) (dyn_not_tail hid.1) ?_, ?_⟩
  · rw [fault_keep h hzE fun f hf x => S.exit.ids.crossNe e (by rw [hEf]; exact he) f hf (UInt32.toNat_inj.mp x.symm), b1]
  · have E := exitTop_emits u.cb e.haltPc (drvTargets ir (drvInp plan)).epilogueCommon e.cuRefund.toNat
      e.cuRefund.toNat_lt
    have er : e.cuRefund.toNat.toUInt32 = e.cuRefund := UInt32.ofNat_toNat
    rw [er] at E
    unfold exitNext
    rw [X64LayoutProofs.withCb_cb, markTargetHere_cb]
    exact E

/-- The same as items in the image, as `exit_top_haltRel` reads them. -/
theorem compiled_exitStub_items (h : DriverFits ir plan) {e : ExitStubTask}
    (he : e ∈ (sShared ir (drvInp plan)).exitStubs) :
    ItemsAt (compileX64 ir plan).code (land ir plan) (land ir plan e.targetId)
      (exitTopItems e.haltPc e.cuRefund.toNat (ir.numSlots + 0).toUInt32) ∧
    land ir plan e.targetId < (compileX64 ir plan).code.size := by
  obtain ⟨b, b', L, E⟩ := compiled_exitStub h he
  refine ⟨Emits.at_label h L E fun opc t ht => ?_, L.inside⟩
  have e' : t = (ir.numSlots + 0).toUInt32 := by
    unfold exitTopItems optIns at ht
    split at ht <;>
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
        false_or, Item.rel.injEq] at ht <;> exact ht.2
  rw [e']; exact (fixedId_lt h (by decide)).2

/-- **Every exit stub of a compiled program.** `st` is any state of the emission at which the stub was
    allocated. -/
theorem exitAt_of_alloc (h : DriverFits ir plan) (st : EmitState) (haltPc : UInt32) (refund : Nat)
    (hr : refund < 2 ^ 32) (hle : TasksLe (st.allocExitStub haltPc refund).1 (sShared ir (drvInp plan))) :
    ItemsAt (compileX64 ir plan).code (land ir plan) (land ir plan (st.allocExitStub haltPc refund).2)
      (exitTopItems haltPc refund (ir.numSlots + 0).toUInt32) ∧
    land ir plan (st.allocExitStub haltPc refund).2 < (compileX64 ir plan).code.size := by
  have key : ∃ e, e ∈ (st.allocExitStub haltPc refund).1.exitStubs ∧ e.targetId = (st.allocExitStub haltPc refund).2 ∧
      e.haltPc = haltPc ∧ e.cuRefund = refund.toUInt32 := by
    rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    exact ⟨_, Array.mem_push_self, rfl, rfl, rfl⟩
  obtain ⟨e, h1, h2, h3, h4⟩ := key
  have := compiled_exitStub_items h (e := e) (Array.mem_toList_iff.mp (hle.exits.subset (Array.mem_toList_iff.mpr h1)))
  rwa [h2, h3, h4, toUInt32_toNat_of_lt hr] at this

/-! ## Shared stubs -/

/-- The state `u` in which the driver emits the shared stub `key`, whose id is `tid`. -/
structure SharedAt (ir : PackedIrProg) (plan : MachPlan) (key : SharedStub) (tid : UInt32) (u : EmitState) :
    Prop where
  /-- The id is bound to the code `sharedNext` writes for its key. -/
  label   : LabelAt ir plan tid.toNat u.cb (sharedNext ir (drvInp plan) key tid u).cb
  targets : u.targets = drvTargets ir (drvInp plan)
  skip    : u.targets.skip = 0
  tidLt   : tid.toNat < u.targetOffs.size
  base    : fixedIds ir (drvInp plan) ≤ u.targetOffs.size
  small   : (sharedNext ir (drvInp plan) key tid u).targetOffs.size < 2 ^ 32
  size    : (sharedNext ir (drvInp plan) key tid u).targetOffs.size ≤ (sFault ir (drvInp plan)).targetOffs.size
  grew    : Grew (sharedNext ir (drvInp plan) key tid u).cb (sFault ir (drvInp plan)).cb
  front   : Grew (sMid ir (drvInp plan)).1.cb u.cb
  /-- No later phase in front of the tail binds the ids the stub allocates. -/
  keep    : ∀ i, u.targetOffs.size ≤ i → i < (sharedNext ir (drvInp plan) key tid u).targetOffs.size →
    (sFault ir (drvInp plan)).targetOffs[i]! = (sharedNext ir (drvInp plan) key tid u).targetOffs[i]!

/-- **A shared stub in the compiled image**, with the state it was emitted in. -/
theorem compiled_sharedAt (h : DriverFits ir plan) {key : SharedStub} {tid : UInt32}
    (hk : (sMid ir (drvInp plan)).1.sharedStubs[key]? = some tid) : ∃ u, SharedAt ir plan key tid u := by
  have S := stub_stages h
  have H := shared_step ir (drvInp plan)
  have hm : (key, tid) ∈ stubList (sMid ir (drvInp plan)).1 := mem_stubList.mpr hk
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hm
  have hd := stubList_distinct (sMid ir (drvInp plan)).1
  rw [hl] at hd
  obtain ⟨_, hd2, _⟩ := List.pairwise_append.mp hd
  have hl2 : ∀ b ∈ l2, b.2.toNat ≠ tid.toNat := fun b hb x => by
    have hb' : (sMid ir (drvInp plan)).1.sharedStubs[b.1]? = some b.2 :=
      mem_stubList.mp (by
        rw [hl]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hb))
    rw [UInt32.toNat_inj.mp x] at hb'
    have := (List.pairwise_cons.mp hd2).1 b hb
    rw [S.mid.ids.sharedNe key b.1 tid hk hb'] at this
    simp at this
  have hid := S.mid.ids.shared key tid hk
  have hP := S.sStubs.1
  have eP : sStubs ir (drvInp plan) = (l1 ++ (key, tid) :: l2).foldl
      (fun s kt => sharedNext ir (drvInp plan) kt.1 kt.2 s) (sMid ir (drvInp plan)).1 := by
    unfold sStubs; rw [hl]
  rw [eP] at hP
  obtain ⟨b1, g1, g2⟩ := H.stubs_bind (a := (key, tid)) _ hP S.mid.skip hid.2 hl2
  have hP0 := hP
  rw [← eP] at b1 g2
  obtain ⟨_, zP, _, exP, faP, _⟩ := H.fold_facts (l1 ++ (key, tid) :: l2) (sMid ir (drvInp plan)).1
  rw [← eP] at zP exP faP
  obtain ⟨_, zu, tu, _⟩ := H.fold_facts l1 (sMid ir (drvInp plan)).1
  have hP1 := hP0
  rw [List.foldl_append, List.foldl_cons] at hP1 eP
  have eT : (sMid ir (drvInp plan)).1.targets = drvTargets ir (drvInp plan) := 
    (walk_midPhase 0 ir (drvInp plan) _ : Walk 0 _ (sMid ir (drvInp plan)).1).targets.trans (sOoc_targets ir _ _)
  generalize hu : l1.foldl (fun s kt => sharedNext ir (drvInp plan) kt.1 kt.2 s) (sMid ir (drvInp plan)).1 = u
    at b1 g1 g2 zu tu hP1 eP
  have zv := H.size u (key, tid)
  obtain ⟨_, zv2, tv, _⟩ := H.fold_facts l2 (sharedNext ir (drvInp plan) key tid u)
  rw [← eP] at zv2
  -- the pad, the exit stubs and the trap stubs leave the id alone
  have hfi := fixedIds_lt h
  have wS := pad_walk ir (drvInp plan) 0
  have hsh : (sShared ir (drvInp plan)).targetOffs = ((sStubs ir (drvInp plan)).markTargetHere
      (drvTargets ir (drvInp plan)).directDepthFault).targetOffs := by rw [shared_eq, withCb_tasks]
  obtain ⟨_, m2, m3, _⟩ := mark_tasks (sStubs ir (drvInp plan)) (drvTargets ir (drvInp plan)).directDepthFault
  have hexS : (sShared ir (drvInp plan)).exitStubs = (sMid ir (drvInp plan)).1.exitStubs := by
    rw [shared_eq, withCb_tasks, m3, exP]
  have hfaS : (sShared ir (drvInp plan)).faultStubs = (sMid ir (drvInp plan)).1.faultStubs := by
    rw [shared_eq, withCb_tasks, m2, faP]
  have hzP : tid.toNat < (sStubs ir (drvInp plan)).targetOffs.size := Nat.lt_of_lt_of_le hid.2 zP
  have hzS : tid.toNat < (sShared ir (drvInp plan)).targetOffs.size := by rw [hsh, mark_size]; exact hzP
  have hdf : (drvTargets ir (drvInp plan)).directDepthFault.toNat = ir.numSlots + 15 :=
    fixed_toNat ir (drvInp plan) hfi (k := 15) (by decide)
  have o1 : (sShared ir (drvInp plan)).targetOffs[tid.toNat]! = u.cb.bytes.size.toUInt32 := by
    rw [hsh, mark_offs _ _ S.stubs.skip, set!_get!_ne _ (by rw [hdf]; have := hid.1; unfold fixedIds at this; omega), b1]
  have X := exit_step ir (drvInp plan)
  obtain ⟨gE, zE, _, _, faE, _⟩ := X.fold_facts (sShared ir (drvInp plan)).exitStubs.toList (sShared ir (drvInp plan))
  have hEsz := S.sExit.1
  have hEf := exit_fold ir (drvInp plan)
  rw [hEf] at hEsz
  have o2 := X.fold_keep _ _ hEsz S.shared.skip hzS fun x hx y =>
    S.mid.ids.sharedExit key tid hk x (by rw [← hexS]; exact Array.mem_toList_iff.mp hx) (UInt32.toNat_inj.mp y.symm)
  rw [← hEf] at gE zE faE o2
  have hzE := Nat.lt_of_lt_of_le hzS zE
  have wF : Walk (fixedIds ir (drvInp plan)) (sExit ir (drvInp plan)) (sFault ir (drvInp plan)) :=
    walk_faultPhase _ ir _ _
  have gP : Grew (sStubs ir (drvInp plan)).cb (sShared ir (drvInp plan)).cb := by
    have := wS.cb; rwa [markTargetHere_cb] at this
  have gs : Grew u.cb (sharedNext ir (drvInp plan) key tid u).cb := H.grew u (key, tid)
  have hwu := (g1.ext (Nat.lt_of_le_of_lt (gs.trans g2).le S.sStubs.2) S.mid.wf).2
  have gv := ((g2.trans gP).trans gE).trans wF.cb
  have hsu : u.targets.skip = 0 := by rw [tu]; exact S.mid.skip
  refine ⟨u, ⟨label_front h hwu gs gv (Nat.lt_of_lt_of_le hzE wF.size)
    (by have := hid.1; unfold fixedIds at this; omega) (dyn_not_tail hid.1) ?_, tu.trans eT, hsu,
    Nat.lt_of_lt_of_le hid.2 zu, Nat.le_trans S.mid.base zu, Nat.lt_of_le_of_lt zv2 S.sStubs.1, ?_, gv, g1, fun i h1 h2 => ?_⟩⟩
  · rw [fault_keep h hzE fun f hf y => S.mid.ids.sharedFault key tid hk f (by rw [← hfaS, ← faE]; exact hf)
      (UInt32.toNat_inj.mp y.symm), o2, o1]
  · refine Nat.le_trans zv2 (Nat.le_trans ?_ (Nat.le_trans zE wF.size))
    rw [hsh, mark_size]; exact Nat.le_refl _
  · -- a label of the stub's own: every id bound later is older
    have i0 : (sMid ir (drvInp plan)).1.targetOffs.size ≤ i := Nat.le_trans zu h1
    have iP : i < (sStubs ir (drvInp plan)).targetOffs.size := Nat.lt_of_lt_of_le h2 zv2
    have iS : i < (sShared ir (drvInp plan)).targetOffs.size := by rw [hsh, mark_size]; exact iP
    have k1 : (sStubs ir (drvInp plan)).targetOffs[i]! =
        (sharedNext ir (drvInp plan) key tid u).targetOffs[i]! := by
      rw [eP]
      refine H.fold_keep l2 _ (by rw [← eP]; exact S.sStubs.1) ?_ h2 fun b hb x => ?_
      · rw [(H.keeps u (key, tid)).targets, markTargetHere_targets]; exact hsu
      · have hb' : (sMid ir (drvInp plan)).1.sharedStubs[b.1]? = some b.2 :=
          mem_stubList.mp (by
            rw [hl]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hb))
        have := (S.mid.ids.shared b.1 b.2 hb').2
        omega
    have k2 : (sShared ir (drvInp plan)).targetOffs[i]! = (sStubs ir (drvInp plan)).targetOffs[i]! := by
      rw [hsh, mark_offs _ _ S.stubs.skip, set!_get!_ne _ (by
        rw [hdf]; have := S.mid.base; unfold fixedIds at this; omega)]
    have k3 := X.fold_keep _ _ hEsz S.shared.skip iS fun x hx y => by
      have := (S.mid.ids.exit x (by rw [← hexS]; exact Array.mem_toList_iff.mp hx)).2
      omega
    rw [← hEf] at k3
    rw [fault_keep h (Nat.lt_of_lt_of_le iS zE) fun f hf y => by
      have := (S.mid.ids.fault f (by rw [← hfaS, ← faE]; exact hf)).2
      omega, k3, k2, k1]

/-- **A shared stub in the compiled image**: its id is bound to the code `sharedNext` writes for its key. -/
theorem compiled_shared (h : DriverFits ir plan) {key : SharedStub} {tid : UInt32}
    (hk : (sMid ir (drvInp plan)).1.sharedStubs[key]? = some tid) :
    ∃ s, LabelAt ir plan tid.toNat s.cb (sharedNext ir (drvInp plan) key tid s).cb :=
  let ⟨u, U⟩ := compiled_sharedAt h hk; ⟨u, U.label⟩

/-- **The thunk of a direct callee**, as `callImm_called` and `callImm_depth_haltRel` read it: the call,
    then the pop tail the callee returns to. -/
theorem compiled_directThunk (h : DriverFits ir plan) {callee tid : UInt32} (back : Nat)
    (hk : (sMid ir (drvInp plan)).1.sharedStubs[SharedStub.direct callee]? = some tid)
    (hc : callee.toNat < (compileX64CodeBuf ir plan).2.size) :
    ItemsAt (compileX64 ir plan).code (land ir plan) (land ir plan tid)
      (thunkItems ((CalleeSaves.calleeSaves ir).saved ir callee.toNat) (Int32.ofInt ((plan.cfg.maxCallDepth - 1 : Nat) : Int)) (X64ColdStepper.x64CallFrameStep ir.version plan.cfg)
        (ir.numSlots + 15).toUInt32 callee ++ popItems (.direct ((CalleeSaves.calleeSaves ir).saved ir callee.toNat) back)) ∧
    land ir plan tid < (compileX64 ir plan).code.size := by
  obtain ⟨s, L⟩ := compiled_shared h hk
  have E := directThunk_emits s.cb ir.version plan.cfg ((CalleeSaves.calleeSaves ir).saved ir callee.toNat) back (ir.numSlots + 15).toUInt32 callee
  have hcb : (sharedNext ir (drvInp plan) (.direct callee) tid s).cb =
      directThunkCode ir.version plan.cfg ((CalleeSaves.calleeSaves ir).saved ir callee.toNat) (ir.numSlots + 15).toUInt32 callee s.cb := by
    unfold sharedNext
    dsimp only
    rw [X64LayoutProofs.withCb_cb, markTargetHere_cb]
    rfl
  rw [hcb] at L
  refine ⟨Emits.at_label h L E fun opc t ht => ?_, L.inside⟩
  have e : t = (ir.numSlots + 15).toUInt32 ∨ t = callee := by
    unfold thunkItems thunkGuard pushItems thunkHead popItems popTail optIns at ht
    split at ht <;>
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false, reduceCtorEq,
        and_false, exists_false, false_or, Item.rel.injEq, List.map_cons, List.map_nil] at ht <;>
      (rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp)
  rcases e with rfl | rfl
  · exact (fixedId_lt h (by decide)).2
  · exact hc

/-- A call site anywhere in the emission: the id `stubFor` gave it is the one the thunk is bound to. -/
theorem thunk_of_stubFor (st : EmitState) (key : SharedStub)
    (hle : TasksLe (st.stubFor key).1 (sMid ir (drvInp plan)).1) :
    (sMid ir (drvInp plan)).1.sharedStubs[key]? = some (st.stubFor key).2 := by
  refine hle.shared key _ ?_
  unfold EmitState.stubFor
  split
  · rename_i tid ht; exact ht
  · rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    exact Std.HashMap.getElem?_insert_self

/-! ## The depth pad -/

/-- **The pad a thunk goes to when the call depth is used up** (`numSlots + 15`). -/
theorem compiled_depthPad (h : DriverFits ir plan) :
    ItemsAt (compileX64 ir plan).code (land ir plan) (land ir plan (ir.numSlots + 15).toUInt32)
      (depthFaultItems (ir.numSlots + 0).toUInt32) ∧
    land ir plan (ir.numSlots + 15).toUInt32 < (compileX64 ir plan).code.size := by
  have S := stub_stages h
  have hfi := fixedIds_lt h
  have hdf : (drvTargets ir (drvInp plan)).directDepthFault.toNat = ir.numSlots + 15 :=
    fixed_toNat ir (drvInp plan) hfi (k := 15) (by decide)
  have h15 : ir.numSlots + 15 < fixedIds ir (drvInp plan) := by unfold fixedIds; omega
  have w5 : Walk (fixedIds ir (drvInp plan)) (sShared ir (drvInp plan)) (sFault ir (drvInp plan)) :=
    (walk_exitPhase _ ir _ _ : Walk _ _ (sExit ir (drvInp plan))).trans (walk_faultPhase _ ir _ _)
  have hoff : (sFault ir (drvInp plan)).targetOffs[ir.numSlots + 15]! =
      (sStubs ir (drvInp plan)).cb.bytes.size.toUInt32 := by
    rw [w5.keep S.fault S.shared _ h15, shared_eq, withCb_tasks, ← hdf]
    exact mark_get S.stubs.skip (by rw [hdf]; exact Nat.lt_of_lt_of_le h15 S.stubs.base)
  have hcb : (sShared ir (drvInp plan)).cb = emitJmpFixup (emitMov32ri (emitAlu64ri32 (sStubs ir (drvInp plan)).cb
      .add rsp 8) rax ExitCode.callDepthExceeded.toUInt32) (drvTargets ir (drvInp plan)).epilogueCommon := by
    rw [shared_eq, X64LayoutProofs.withCb_cb, markTargetHere_cb]
  have gP : Grew (sStubs ir (drvInp plan)).cb (sShared ir (drvInp plan)).cb := by
    have := (pad_walk ir (drvInp plan) 0).cb; rwa [markTargetHere_cb] at this
  have L := label_front h S.stubs.wf gP w5.cb
    (Nat.lt_of_lt_of_le h15 (Nat.le_trans S.shared.base w5.size)) (by omega) (not_at_ne (by decide)) hoff
  have E := depthPad_emits (sStubs ir (drvInp plan)).cb (drvTargets ir (drvInp plan)).epilogueCommon
  rw [← hcb] at E
  rw [land_fixed h (by decide)]
  refine ⟨Emits.at_label h L E fun opc t ht => ?_, L.inside⟩
  have e : t = (ir.numSlots + 0).toUInt32 := by
    simp only [depthFaultItems, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      Item.rel.injEq] at ht
    exact ht.2
  rw [e]; exact (fixedId_lt h (by decide)).2

#trjitt_verify_axioms compiled_exitStub_items
#trjitt_verify_axioms exitAt_of_alloc
#trjitt_verify_axioms compiled_sharedAt
#trjitt_verify_axioms compiled_shared
#trjitt_verify_axioms compiled_directThunk
#trjitt_verify_axioms thunk_of_stubFor
#trjitt_verify_axioms compiled_depthPad

end Trjitt.Backend.X64DriverTotal
