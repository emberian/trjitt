import Trjitt.Backend.X64CallImage

/-!
# Every trap stub at its own label, with its descriptor

`compiled_faultStub`: in the image of a compiled program, the id of a pending trap stub is bound to
that stub's code. Ids of pending stubs are distinct (`TaskIds.faultNe`), so the loop that binds them
binds each one once, and nothing behind it binds one again. `compiled_faultDesc` places the
descriptors. `trapAt_of_alloc_exact` ties the auxiliary byte to the two low nibbles supplied
to `allocFaultStub`. `trapAt_of_alloc` hides that byte for callers that only need `TrapAt`.
`trap_haltRel` then takes any slot that traps to such a stub back to the C caller.
-/

namespace Trjitt.Backend.X64DriverTotal
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk
open Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64Adequacy

section Stubs
variable (ir : PackedIrProg) (inp : X64Stream.Input)

/-- The code of one trap stub. -/
theorem faultNext_emits (f : FaultStubTask) (s : EmitState) :
    Emits s.cb (faultNext ir inp f s).cb
      (faultStubItems f.refundHigh f.faultIdx (drvTargets ir inp).faultShared) := by
  unfold faultNext
  rw [X64LayoutProofs.withCb_cb, markTargetHere_cb]
  exact faultStub_emits _ _ _ _

theorem faultNext_grew (f : FaultStubTask) (s : EmitState) : Grew s.cb (faultNext ir inp f s).cb := by
  unfold faultNext
  rw [X64LayoutProofs.withCb_cb, markTargetHere_cb]
  infer_instance

theorem faultNext_offs (f : FaultStubTask) (s : EmitState) (hs : s.targets.skip = 0) :
    (faultNext ir inp f s).targetOffs = s.targetOffs.set! f.targetId.toNat s.cb.bytes.size.toUInt32 ∧
      (faultNext ir inp f s).targets = s.targets := by
  unfold faultNext
  rw [withCb_tasks]
  exact ⟨mark_offs s f.targetId hs, markTargetHere_targets _ _⟩

/-- Stubs with other ids leave an entry alone. -/
theorem faultFold_keep {i : Nat} (l : List FaultStubTask) : ∀ s : EmitState, s.targets.skip = 0 →
    (∀ f ∈ l, f.targetId.toNat ≠ i) →
    (l.foldl (fun s f => faultNext ir inp f s) s).targetOffs[i]! = s.targetOffs[i]! := by
  induction l with
  | nil => intro s _ _; rfl
  | cons f l ih =>
    intro s hs hn
    obtain ⟨h1, h2⟩ := faultNext_offs ir inp f s hs
    refine (ih (faultNext ir inp f s) (by rw [h2]; exact hs) fun g hg => hn g (List.mem_cons_of_mem _ hg)).trans ?_
    rw [h1, set!_get!_ne _ (hn f List.mem_cons_self)]

theorem faultFold_grew (l : List FaultStubTask) : ∀ s : EmitState,
    Grew s.cb (l.foldl (fun s f => faultNext ir inp f s) s).cb := by
  induction l with
  | nil => exact fun s => Grew.refl _
  | cons f l ih =>
    intro s
    exact (faultNext_grew ir inp f s).trans (ih (faultNext ir inp f s))

theorem faultFold_size (l : List FaultStubTask) : ∀ s : EmitState, s.targets.skip = 0 →
    (l.foldl (fun s f => faultNext ir inp f s) s).targetOffs.size = s.targetOffs.size ∧
      (l.foldl (fun s f => faultNext ir inp f s) s).targets = s.targets := by
  induction l with
  | nil => exact fun s _ => ⟨rfl, rfl⟩
  | cons f l ih =>
    intro s hs
    obtain ⟨h1, h2⟩ := faultNext_offs ir inp f s hs
    obtain ⟨e1, e2⟩ := ih (faultNext ir inp f s) (by rw [h2]; exact hs)
    exact ⟨e1.trans (by rw [h1, set!_size]), e2.trans h2⟩

/-- Any run of stubs whose ids were pending in `s`. -/
theorem walk_faultList {B : Nat} (s : EmitState) (l : List FaultStubTask) (hl : ∀ f ∈ l, f ∈ s.faultStubs) :
    Walk B s (l.foldl (fun s f => faultNext ir inp f s) s) := by
  refine walk_list_foldl_mem _ _ (fun u f hf hu => ?_) _ (Walk.refl B s)
  haveI := hu
  haveI := (⟨fun _ hg => hg.ids.fault f (hl f hf)⟩ : DynAt B s f.targetId).all
  unfold faultNext; dsimp only; infer_instance

end Stubs

variable {ir : PackedIrProg} {plan : MachPlan}

theorem good_exit (h : DriverFits ir plan) :
    Small (sExit ir (drvInp plan)) ∧ Good (fixedIds ir (drvInp plan)) (sExit ir (drvInp plan)) := by
  have hS := small_of_reach (tail_all h).reach h.small
  have hE : Small (sExit ir (drvInp plan)) := (walk_faultPhase (fixedIds ir (drvInp plan)) ir (drvInp plan) _).small hS
  exact ⟨hE, (exitW ir (drvInp plan)).good hE (good_deopt h)⟩

/-- **A trap stub in the compiled image.** The id of every pending stub is bound to that stub's code. -/
theorem compiled_faultStub (h : DriverFits ir plan) {f : FaultStubTask}
    (hf : f ∈ (sExit ir (drvInp plan)).faultStubs) :
    ∃ b b', LabelAt ir plan f.targetId.toNat b b' ∧
      Emits b b' (faultStubItems f.refundHigh f.faultIdx (drvTargets ir (drvInp plan)).faultShared) := by
  obtain ⟨hSe, hG⟩ := good_exit h
  generalize hs0 : sExit ir (drvInp plan) = s0 at hf hSe hG
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem (Array.mem_toList_iff.mpr hf)
  have hmem : ∀ g, g ∈ l1 ++ f :: l2 → g ∈ s0.faultStubs := fun g hg => Array.mem_toList_iff.mp (by rw [hl]; exact hg)
  have hne := hG.ids.faultNe
  rw [hl] at hne
  obtain ⟨_, hne2, _⟩ := List.pairwise_append.mp hne
  have hl2 : ∀ g ∈ l2, g.targetId.toNat ≠ f.targetId.toNat := fun g hg e =>
    (List.pairwise_cons.mp hne2).1 g hg (UInt32.toNat_inj.mp e.symm)
  -- the state the stub is emitted in
  generalize hs1 : l1.foldl (fun s f => faultNext ir (drvInp plan) f s) s0 = s1
  have w1 : Walk (fixedIds ir (drvInp plan)) s0 s1 := hs1 ▸ walk_faultList ir (drvInp plan) s0 l1
    (fun g hg => hmem g (List.mem_append_left _ hg))
  have hend : sFault ir (drvInp plan) = l2.foldl (fun s f => faultNext ir (drvInp plan) f s)
      (faultNext ir (drvInp plan) f s1) := by
    unfold sFault faultPhase
    rw [hs0, ← Array.foldl_toList, hl, List.foldl_append, hs1, List.foldl_cons]
  have hS : Small (sFault ir (drvInp plan)) := small_of_reach (tail_all h).reach h.small
  have hs := hG.skip
  obtain ⟨z1, t1⟩ := faultFold_size ir (drvInp plan) l1 s0 hs
  rw [hs1] at z1 t1
  have hs1k : s1.targets.skip = 0 := by rw [t1]; exact hs
  obtain ⟨o2, t2⟩ := faultNext_offs ir (drvInp plan) f s1 hs1k
  have hs2k : (faultNext ir (drvInp plan) f s1).targets.skip = 0 := by rw [t2]; exact hs1k
  obtain ⟨z3, _⟩ := faultFold_size ir (drvInp plan) l2 _ hs2k
  have g12 := faultNext_grew ir (drvInp plan) f s1
  have g2F : Grew (faultNext ir (drvInp plan) f s1).cb (sFault ir (drvInp plan)).cb :=
    hend ▸ faultFold_grew ir (drvInp plan) l2 _
  have hS1 : Small s1 := ⟨by rw [z1]; exact hSe.1, Nat.lt_of_le_of_lt (g12.trans g2F).le hS.2⟩
  have hw1 : CodeBufFixupsWf s1.cb := (w1.good hS1 hG).wf
  have hid := hG.ids.fault f hf
  have hfx : ir.numSlots + 21 ≤ f.targetId.toNat := by have := hid.1; unfold fixedIds at this; omega
  have hlt1 : f.targetId.toNat < s1.targetOffs.size := by rw [z1]; exact hid.2
  have hzF : (sFault ir (drvInp plan)).targetOffs.size = s1.targetOffs.size := by
    rw [hend, z3, o2, set!_size]
  have hoF : (sFault ir (drvInp plan)).targetOffs[f.targetId.toNat]! = s1.cb.bytes.size.toUInt32 := by
    rw [hend, faultFold_keep ir (drvInp plan) l2 _ hs2k hl2, o2, set!_get!_eq _ hlt1]
  have T := tail_all h
  have hfi := fixedIds_lt h
  have hk := skip_fault ir (drvInp plan)
  refine ⟨s1.cb, _, ?_, faultNext_emits ir (drvInp plan) f s1⟩
  refine label_mk h hw1 g12 (g2F.trans T.reach.tab.cb) ?_ ?_ (Or.inl (by omega)) fun e => ?_
  · exact Nat.lt_of_lt_of_le (by rw [hzF]; exact hlt1) T.reach.tab.size
  · rw [tail_keep T (by rw [hzF]; exact hlt1) (not_at_ge (by decide) hfx), hoF]
  · rw [e]
    exact inside_before h hw1 ((g12.trans g2F).trans (((((r_overrun ir _ hfi hk).tab.cb.trans
      (r_tested ir _ hfi hk).tab.cb).trans (r_oocPure ir _ hfi hk).tab.cb).trans
      (r_epilogue ir _ hfi hk).tab.cb).trans (r_faultShared ir _ hfi hk).tab.cb))

/-- The same as items in the image, ready for `faultStub_haltRel`. -/
theorem compiled_faultStub_items (h : DriverFits ir plan) {f : FaultStubTask}
    (hf : f ∈ (sExit ir (drvInp plan)).faultStubs) :
    ItemsAt (compileX64 ir plan).code (land ir plan) (land ir plan f.targetId)
      (faultStubItems f.refundHigh f.faultIdx (ir.numSlots + 3).toUInt32) ∧
    land ir plan f.targetId < (compileX64 ir plan).code.size := by
  obtain ⟨b, b', L, E⟩ := compiled_faultStub h hf
  refine ⟨Emits.at_label h L E fun opc t ht => ?_, L.inside⟩
  have e : t = (ir.numSlots + 3).toUInt32 := by
    unfold faultStubItems optIns at ht
    split at ht <;>
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
        false_or, Item.rel.injEq] at ht <;> exact ht.2
  rw [e]; exact (fixedId_lt h (by decide)).2

/-! ## The descriptors -/

section Descs
variable (ir : PackedIrProg) (inp : X64Stream.Input)

theorem descs_withCb (st : EmitState) (f : CodeBuf → CodeBuf) : (st.withCb f).faultDescs = st.faultDescs := by
  rw [withCb_tasks]

theorem descs_mark (st : EmitState) (tid : UInt32) : (st.markTargetHere tid).faultDescs = st.faultDescs :=
  (mark_tasks st tid).2.2.2.2.1


theorem descs_faultPhase (st : EmitState) : (faultPhase ir inp st).faultDescs = st.faultDescs := by
  unfold faultPhase
  rw [← Array.foldl_toList]
  generalize st.faultStubs.toList = l
  induction l generalizing st with
  | nil => rfl
  | cons f l ih =>
    rw [List.foldl_cons, ih]
    unfold faultNext
    rw [descs_withCb, descs_mark]

theorem descs_corePhase (runs : Bool) (st : EmitState) :
    (corePhase ir inp runs st).faultDescs = st.faultDescs := by
  unfold corePhase
  split
  · have h := descs_mark st (drvTargets ir inp).coldStepCore
    generalize st.markTargetHere (drvTargets ir inp).coldStepCore = u at h ⊢
    rcases u with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    exact h
  · rfl

/-- No phase behind the trap stubs adds a descriptor. -/
theorem descs_core : (sCore ir inp).faultDescs = (sExit ir inp).faultDescs := by
  have ite : ∀ (c : Prop) [Decidable c] (x y : EmitState), x.faultDescs = y.faultDescs →
      (if c then x else y).faultDescs = y.faultDescs := fun c _ x y h => by split <;> first | exact h | rfl
  have h1 : (sOverrun ir inp).faultDescs = (sExit ir inp).faultDescs := by
    unfold sOverrun overrunPhase sFault; rw [descs_withCb, descs_mark, descs_faultPhase]
  have h2 : (sFaultShared ir inp).faultDescs = (sExit ir inp).faultDescs := by
    unfold sFaultShared faultSharedPhase sEpilogue epiloguePhase sOocPure oocPurePhase sTested testedPhase
    rw [descs_withCb, descs_mark, descs_withCb, descs_mark, descs_withCb, descs_mark, descs_withCb, descs_mark, h1]
  have h3 : (sStore ir inp).faultDescs = (sExit ir inp).faultDescs := by
    unfold sStore storePhase sLoad loadPhase sRefresh refreshPhase
    rw [descs_withCb, descs_mark, descs_withCb, descs_mark, descs_withCb, descs_mark, h2]
  have h4 : (sExtStore ir inp).faultDescs = (sExit ir inp).faultDescs := by
    unfold sExtStore extStorePhase
    rw [ite _ _ _ (by rw [descs_withCb, descs_mark])]
    unfold sExtLoad extLoadPhase
    rw [ite _ _ _ (by rw [descs_withCb, descs_mark])]
    unfold sSyscall syscallPhase
    rw [ite _ _ _ (by rw [descs_withCb, descs_mark, descs_withCb]), h3]
  unfold sCore
  rw [descs_corePhase]
  unfold sMidEntry midEntryPhase
  rw [ite _ _ _ (by rw [descs_withCb, descs_mark])]
  unfold sRunEntry runEntryPhase
  rw [ite _ _ _ (by rw [descs_withCb, descs_mark]), h4]

end Descs

/-- The bytes of one table entry. -/
def descOf (d : FaultDesc) : List UInt8 := (descBytes d.haltPc d.cuRefund d.exitCode d.auxInfo).map byteToU8

theorem descOf_length (d : FaultDesc) : (descOf d).length = 8 := by
  simp only [descOf, descBytes, List.length_map, List.length_append, Trjitt.Emit.MemAndCallSim.zellicX86_toBytesLE_length,
    List.length_cons, List.length_nil]

theorem table_bytes (fds : List FaultDesc) : ∀ b : CodeBuf,
    (fds.foldl (fun acc fd => ((acc.emitU32LE fd.haltPc).emitU16LE fd.cuRefund).emitU8 fd.exitCode
      |>.emitU8 fd.auxInfo) b).bytes = CodeBuf.pushBytes b.bytes (fds.flatMap descOf) ∧
    (fds.foldl (fun acc fd => ((acc.emitU32LE fd.haltPc).emitU16LE fd.cuRefund).emitU8 fd.exitCode
      |>.emitU8 fd.auxInfo) b).fixups = b.fixups := by
  induction fds with
  | nil => exact fun b => ⟨rfl, rfl⟩
  | cons d fds ih =>
    intro b
    obtain ⟨h1, h2⟩ := ih (((b.emitU32LE d.haltPc).emitU16LE d.cuRefund).emitU8 d.exitCode |>.emitU8 d.auxInfo)
    rw [List.foldl_cons, List.flatMap_cons, CodeBuf.pushBytes_append]
    exact ⟨h1.trans (by rw [faultDesc_bytes]; rfl), h2.trans (by rcases b with ⟨_, _, _⟩; rfl)⟩

theorem flatMap_descOf_length (l : List FaultDesc) : (l.flatMap descOf).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons d l ih => rw [List.flatMap_cons, List.length_append, descOf_length, ih, List.length_cons]; omega

/-- The table behind the cursor. -/
def tableCode (fds : Array FaultDesc) (b : CodeBuf) : CodeBuf :=
  fds.foldl (fun acc fd => ((acc.emitU32LE fd.haltPc).emitU16LE fd.cuRefund).emitU8 fd.exitCode
    |>.emitU8 fd.auxInfo) b

theorem tableCode_bytes (fds : Array FaultDesc) (b : CodeBuf) :
    (tableCode fds b).bytes = CodeBuf.pushBytes b.bytes (fds.toList.flatMap descOf) ∧
      (tableCode fds b).fixups = b.fixups := by
  unfold tableCode
  rw [← Array.foldl_toList]
  exact table_bytes _ b

theorem faultTable_eq (ir : PackedIrProg) (inp : X64Stream.Input) : sFaultTable ir inp =
    ((sCore ir inp).markTargetHere (drvTargets ir inp).faultTable).withCb (tableCode (sExit ir inp).faultDescs) := by
  unfold sFaultTable faultTablePhase
  dsimp only
  rw [descs_mark, descs_core]
  rfl

section Table
attribute [local irreducible] sFault sOverrun sEpilogue sFaultShared sOocPure sRefresh sLoad sStore sSyscall
  sExtLoad sExtStore sRunEntry sMidEntry sCore sFaultTable sPool sEnd sExit tableCode

/-- **The fault table in the compiled image**: every descriptor of the emission at its index, and a
    count that fits the stub's 32-bit index. -/
theorem compiled_faultDesc (h : DriverFits ir plan) {l1 l2 : List FaultDesc} {d : FaultDesc}
    (hl : (sExit ir (drvInp plan)).faultDescs.toList = l1 ++ d :: l2) :
    CodeBuf.SliceAt (compileX64 ir plan).code
      (land ir plan (ir.numSlots + 4).toUInt32 + 8 * l1.length) (descOf d) ∧
    land ir plan (ir.numSlots + 4).toUInt32 < (compileX64 ir plan).code.size ∧ l1.length < 2 ^ 32 := by
  have hfi := fixedIds_lt h
  have hk := skip_fault ir (drvInp plan)
  have hS := h.small
  have T := t_faultTable ir (drvInp plan) hfi hk
  have hst : Stage ir (drvInp plan) (sCore ir (drvInp plan)) :=
    (st_midEntry h).next ir _ (r_core ir _ hfi hk hS) (small_of_reach (t_core ir _ hfi hk).reach hS).2
  generalize hb : (sCore ir (drvInp plan)).cb = b
  have ht := faultTable_eq ir (drvInp plan)
  generalize hf : tableCode (sExit ir (drvInp plan)).faultDescs = f at ht
  obtain ⟨tb, tf⟩ := tableCode_bytes (sExit ir (drvInp plan)).faultDescs b
  rw [hf, hl] at tb
  rw [hf] at tf
  have hg := (r_faultTable ir (drvInp plan) hfi hk).tab.cb
  have hcb : (sFaultTable ir (drvInp plan)).cb = f b := by rw [ht, X64LayoutProofs.withCb_cb, markTargetHere_cb, hb]
  have hsz : (f b).bytes.size = b.bytes.size + 8 * (l1 ++ d :: l2).length := by
    rw [tb, CodeBuf.pushBytes_size, flatMap_descOf_length]
  have hlen : (l1 ++ d :: l2).length = l1.length + (l2.length + 1) := by simp
  have L := label_code h (k := 4) (tid := (drvTargets ir (drvInp plan)).faultTable) (f := f) ht rfl (by decide)
    (by decide) hst T hg (inside_first h hst.tab.wf (b₁ := (sFaultTable ir (drvInp plan)).cb) (by rw [hcb, hb]; exact tf)
      (by rw [hcb, hb, hsz]; omega) T.reach.tab.cb)
  rw [hb] at L
  obtain ⟨e1, _⟩ := emittedAt_final (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable L.wf
    (b' := f b) tf (by omega) L.ext (wf_compiled h)
  have em : (l1 ++ d :: l2).flatMap descOf =
      ((l1 ++ d :: l2).flatMap fun d => descBytes d.haltPc d.cuRefund d.exitCode d.auxInfo).map byteToU8 := by
    rw [List.map_flatMap]; rfl
  have hs := (e1.to_sliceAt (tb.trans (congrArg _ em))).1
  rw [← em] at hs
  rw [List.flatMap_append, List.flatMap_cons] at hs
  have hs := (hs.append_right).append_left
  rw [flatMap_descOf_length] at hs
  have e : land ir plan (ir.numSlots + 4).toUInt32 =
      x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 b.bytes.size := by
    rw [land_fixed h (by decide)]; unfold finalAt; rw [L.offset]
  refine ⟨by rw [e]; exact hs, by rw [land_fixed h (by decide)]; exact L.inside, ?_⟩
  have h1 := L.ext.bytes.1
  have h2 := h.bytes
  omega

end Table

/-! ## A trap allocated anywhere in the emission -/

/-- What `faultStub_haltRel` needs of the stub at id `id`: its code, its descriptor, and the refund
    `refund` split between the two. -/
structure TrapAt (ir : PackedIrProg) (plan : MachPlan) (id haltPc : UInt32) (refund : Int) (code : ExitCode)
    (hi idx : UInt32) (lo : UInt16) (aux : UInt8) : Prop where
  sum    : RefundSplit lo hi refund
  stub   : ItemsAt (compileX64 ir plan).code (land ir plan) (land ir plan id)
             (faultStubItems hi idx (ir.numSlots + 3).toUInt32)
  inside : land ir plan id < (compileX64 ir plan).code.size
  desc   : CodeBuf.SliceAt (compileX64 ir plan).code (land ir plan (ir.numSlots + 4).toUInt32 + 8 * idx.toNat)
             ((descBytes haltPc lo code.toUInt32.toUInt8 aux).map byteToU8)
  table  : land ir plan (ir.numSlots + 4).toUInt32 < (compileX64 ir plan).code.size

/-- What `allocFaultStub` appends. -/
theorem alloc_lists (st : EmitState) (haltPc : UInt32) (refund : Int) (code : ExitCode) (len kind : UInt8) :
    ∃ f d, (st.allocFaultStub haltPc refund code len kind).1.faultStubs = st.faultStubs.push f ∧
      (st.allocFaultStub haltPc refund code len kind).1.faultDescs = st.faultDescs.push d ∧
      f.targetId = (st.allocFaultStub haltPc refund code len kind).2 ∧
      f.faultIdx = st.faultDescs.size.toUInt32 ∧ d.haltPc = haltPc ∧ d.exitCode = code.toUInt32.toUInt8 := by
  rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The compiled stub and descriptor retain the allocated PC, refund and exit code.
    The low nibble holds the low four length bits and the high nibble the low four kind bits. -/
theorem trapAt_of_alloc_exact (h : DriverFits ir plan) (st : EmitState) (haltPc : UInt32) (refund : Int) (code : ExitCode)
    (len kind : UInt8) (hr : refund.natAbs < 2 ^ 30)
    (hle : TasksLe (st.allocFaultStub haltPc refund code len kind).1 (sExit ir (drvInp plan))) :
    ∃ hi idx lo, TrapAt ir plan (st.allocFaultStub haltPc refund code len kind).2 haltPc refund code hi idx lo
      ((len &&& (0x0F : UInt8)) ||| ((kind &&& (0x0F : UInt8)) <<< 4)) := by
  have hsum := allocFaultStub_refundSplit st haltPc refund code len kind hr
  obtain ⟨f, d, e1, e2, e3, e4, e5, e6⟩ := alloc_lists st haltPc refund code len kind
  have aux : d.auxInfo = ((len &&& (0x0F : UInt8)) ||| ((kind &&& (0x0F : UInt8)) <<< 4)) := by
    have last := congrArg (fun ds : Array FaultDesc => ds.back!.auxInfo) e2
    simp only [Array.back!_push] at last
    rw [← last]
    rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    simp only [EmitState.allocFaultStub, Array.back!_push]
  obtain ⟨p1, p2, _⟩ := hle
  rw [e1, e2, Array.back!_push, Array.back!_push] at hsum
  rw [e1, Array.toList_push] at p1
  rw [e2, Array.toList_push] at p2
  obtain ⟨r2, p2⟩ := p2
  obtain ⟨d1, d2, d3⟩ := compiled_faultDesc h (l1 := st.faultDescs.toList) (d := d) (l2 := r2)
    (by rw [← p2, List.append_assoc]; rfl)
  obtain ⟨s1, s2⟩ := compiled_faultStub_items h (f := f) (Array.mem_toList_iff.mp (p1.subset (by simp)))
  rw [e3] at s1 s2
  refine ⟨f.refundHigh, f.faultIdx, d.cuRefund, hsum, s1, s2, ?_, d2⟩
  rw [e4, show st.faultDescs.size.toUInt32.toNat = st.faultDescs.toList.length from toUInt32_toNat_of_lt d3]
  unfold descOf at d1
  rwa [e5, e6, aux] at d1

/-- The same placement guarantee with the auxiliary byte left existential. -/
theorem trapAt_of_alloc (h : DriverFits ir plan) (st : EmitState) (haltPc : UInt32) (refund : Int) (code : ExitCode)
    (len kind : UInt8) (hr : refund.natAbs < 2 ^ 30)
    (hle : TasksLe (st.allocFaultStub haltPc refund code len kind).1 (sExit ir (drvInp plan))) :
    ∃ hi idx lo aux, TrapAt ir plan (st.allocFaultStub haltPc refund code len kind).2 haltPc refund code hi idx lo aux := by
  obtain ⟨hi, idx, lo, atStub⟩ := trapAt_of_alloc_exact h st haltPc refund code len kind hr hle
  exact ⟨hi, idx, lo, _, atStub⟩

/-! ## From the trap to the C caller -/

section Halt
variable {a : X64Abi} {ver : Version} {cfg : AgaveConfig} {vmE : VmState} {bias : Nat}
  {ret : Nat → ZellicX86.Addr → Prop} {thunk : X64Rel.CallKind → ZellicX86.Addr → Prop} {k : Nat} {refund : Int} {st : PackedIrState}
  {id haltPc hi idx : UInt32} {lo : UInt16} {aux : UInt8} {code : ExitCode}

/-- Given `DriverFits`, stub and descriptor placement (`TrapAt`), the slot execution
    to that stub (`TrapStep`), and the ABI, image, `Between` and guest conditions below,
    the guest halts and a positive native run returns to the C caller with `HaltRel`. -/
theorem trap_haltRel (h : DriverFits ir plan) {arch : X64Arch} {sys : SyscallHandler}
    {ms : X64Arch.MachineState} {vm' : VmState}
    (T : TrapAt ir plan id haltPc refund code hi idx lo aux) (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen)
    (hb : Between arch.profile a (compileX64 ir plan).code ver cfg vmE bias ret thunk k st (refund + 1) ms.1)
    (ht : X64OpSimTrap.TrapStep arch a.codeBase (compileX64 ir plan).code ir sys st ms code vm' refund (land ir plan id))
    (h10 : vm'.getReg 10 = st.vm.getReg 10) (hcu0 : 0 ≤ vm'.cu.toInt) (hcu1 : vm'.cu.toInt < 2 ^ 62) (hec : code ≠ .syscallAbort)
    (hpc : vm'.pc = haltPc.toNat) :
    stepPackedIr ir sys st = .halt code vm' ∧
    ∃ j t, 1 ≤ j ∧ StepN arch.machine j ms t ∧ HaltRel a code vm' t.1 := by
  have h3 := (compiled_faultShared h).inside
  exact trapStep_haltRel hwf hroom himg hb ht h10 T.sum hcu0 hcu1 hec hpc T.stub (compiled_faultShared_items h) T.desc
    (by rw [land_fixed h (by decide)]; exact h3) T.table (testedEpi_compiled h)

end Halt

#trjitt_verify_axioms compiled_faultStub
#trjitt_verify_axioms compiled_faultStub_items
#trjitt_verify_axioms compiled_faultDesc
#trjitt_verify_axioms trapAt_of_alloc_exact
#trjitt_verify_axioms trapAt_of_alloc
#trjitt_verify_axioms trap_haltRel

end Trjitt.Backend.X64DriverTotal
