import Trjitt.Backend.X64ColdDeoptAt
import Trjitt.Backend.X64ColdRepair
import Trjitt.Backend.X64BlockCompiled
import Trjitt.Backend.X64ColdSliceWords

/-!
# The code of a slice's cold replay in the image

`task_placed`: the code of a task, whichever way it replays the slice, lies in the image from the label the guards branch to up to its
end. `task_laid`: for every task of an ordinary slice whose words the pool takes, the call of the shared stepper, the terminal branch
of a pubkey comparison, the repair of the vector registers and the jump to the rejoin label follow one another behind the label
the guards branch to, all of them inside the image.
-/

namespace Trjitt.Backend.X64ColdSlice

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64HostOracle (HostCallContract HostLayout)
open Trjitt.Backend.X64OpSimCall (oracleEnv)
open Trjitt.Backend.X64StoreFault (ServesFaults)
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64MemBetween
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimTrap
open Trjitt.Backend.X64ColdSim hiding sOoc
open Trjitt.Backend.X64ColdOoc (land land_fixed as_list l_mov32ri emitItems_append)
open Trjitt.Backend.X64BlockRun
open Trjitt.Backend.X64ColdCompiled Trjitt.Backend.X64ColdBroke Trjitt.Backend.X64ColdRepair

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-! ## The call -/

theorem call_as_list (b : CodeBuf) (t : UInt32) : emitCallFixup b t = emitItem b (.rel [0xE8#8] t) := by
  change (b.emitU8 0xE8).emitRel32Fixup t fixupKindRel32 = _
  change _ = (emitX64List b [0xE8#8]).emitRel32Fixup t fixupKindRel32
  congr 1

theorem call_items (b : CodeBuf) (x pc cost short wide : UInt32) :
    emitColdTransfer (emitMov32ri b rax x) pc cost short wide true = emitItems b (deoptSite x pc cost short wide) := by
  unfold emitColdTransfer deoptSite argItems
  simp only [↓reduceIte]
  split
  · rw [l_mov32ri, l_mov32ri, call_as_list]; rfl
  · rw [l_mov32ri, l_mov32ri, l_mov32ri, call_as_list]; rfl

/-- The outstanding debit of a slice. -/
def owed (t : ColdDeoptTask) : UInt32 := if t.blockMaxCu.toNat ≥ t.cuConsumedBefore.toNat then
  UInt32.ofNat (t.blockMaxCu.toNat - t.cuConsumedBefore.toNat) else 0

theorem owed_toNat {t : ColdDeoptTask} (h : t.cuConsumedBefore.toNat ≤ t.blockMaxCu.toNat) :
    (owed t).toNat = t.blockMaxCu.toNat - t.cuConsumedBefore.toNat := by
  unfold owed
  rw [ite_eq_left h]
  exact Nat.mod_eq_of_lt (by have := t.blockMaxCu.toNat_lt; omega)

abbrev stopOf (ir : PackedIrProg) (t : ColdDeoptTask) : Nat := linearDeoptEnd ir t.startPc.toNat t.endPc.toNat

/-- The state behind the call. -/
def afterCall (ir : PackedIrProg) (inp : X64Stream.Input) (t : ColdDeoptTask) (s : EmitState) : EmitState :=
  (s.appendColdRun ir t.startPc.toNat (stopOf ir t) 0).1.withCb fun b =>
    emitItems b (deoptSite s.coldRawPool.refs.size.toUInt32 t.startPc (owed t) (drvTargets ir inp).coldDeoptStepShared (drvTargets ir inp).coldStepCore)

/-- The state behind the terminal branch of a pubkey comparison. -/
def afterStop (ir : PackedIrProg) (inp : X64Stream.Input) (t : ColdDeoptTask) (s : EmitState) : EmitState :=
  if stopOf ir t < t.endPc.toNat then emitX64Op ir inp.info s (stopOf ir t) (ir.getSlot (stopOf ir t)) t.blockMaxCu.toNat
    (t.cuConsumedBefore.toNat + (stopOf ir t - t.startPc.toNat)) false false true else s

theorem tail_split (ir : PackedIrProg) (inp : X64Stream.Input) (t : ColdDeoptTask) (s : EmitState)
    (hok : (s.coldRawPool.appendRun ir t.startPc.toNat (stopOf ir t) 0).2 = true) :
    deoptTail ir inp t s = (repairReplay (afterStop ir inp t (afterCall ir inp t s)) (X64Xmm.hint (drvXmm ir inp) t.startPc.toNat)).withCb
      fun b => emitJmpRelaxFixup b t.rejoinTgt := by
  have e : s.appendColdRun ir t.startPc.toNat (stopOf ir t) 0 =
      ((s.appendColdRun ir t.startPc.toNat (stopOf ir t) 0).1, s.coldRawPool.refs.size.toUInt32, true) := by
    rcases s with ⟨⟨_, _, _, _, _, _, _, crp, _, _⟩, cb⟩
    have hok : (crp.appendRun ir t.startPc.toNat (stopOf ir t) 0).2 = true := hok
    simp only [EmitState.appendColdRun, appendAt_eq, hok]
  unfold deoptTail
  dsimp only
  rw [e]
  simp only [↓reduceIte, call_items]
  rfl

theorem afterCall_facts (ir : PackedIrProg) (inp : X64Stream.Input) (t : ColdDeoptTask) (s : EmitState) :
    (afterCall ir inp t s).cb = emitItems s.cb (deoptSite s.coldRawPool.refs.size.toUInt32 t.startPc (owed t)
      (drvTargets ir inp).coldDeoptStepShared (drvTargets ir inp).coldStepCore) ∧
    (afterCall ir inp t s).coldRawPool = (s.coldRawPool.appendRun ir t.startPc.toNat (stopOf ir t) 0).1 := by
  rcases s with ⟨⟨_, _, _, _, _, _, _, crp, _, _⟩, cb⟩
  exact ⟨rfl, by show (crp.appendAt ir _ _ 0).1 = _; rw [appendAt_eq]⟩

/-! ## Where the code of a task lies -/

section Compiled
variable {ir : PackedIrProg} {plan : MachPlan} {l1 l2 : List ColdDeoptTask} {d : ColdDeoptTask}

/-- The state at the label the guards of a task branch to. -/
abbrev entrySt (ir : PackedIrProg) (plan : MachPlan) (l1 : List ColdDeoptTask) (d : ColdDeoptTask) : EmitState :=
  (deoptHead d (deoptAt ir plan l1)).markTargetHere d.targetId

abbrev callSt (ir : PackedIrProg) (plan : MachPlan) (l1 : List ColdDeoptTask) (d : ColdDeoptTask) : EmitState :=
  afterCall ir (drvInp plan) d (entrySt ir plan l1 d)

abbrev stopSt (ir : PackedIrProg) (plan : MachPlan) (l1 : List ColdDeoptTask) (d : ColdDeoptTask) : EmitState :=
  afterStop ir (drvInp plan) d (callSt ir plan l1 d)

abbrev hintOf (ir : PackedIrProg) (plan : MachPlan) (d : ColdDeoptTask) : X64Xmm.Hint :=
  X64Xmm.hint (drvXmm ir (drvInp plan)) d.startPc.toNat

abbrev repairSt (ir : PackedIrProg) (plan : MachPlan) (l1 : List ColdDeoptTask) (d : ColdDeoptTask) : EmitState :=
  repairReplay (stopSt ir plan l1 d) (hintOf ir plan d)

/-- A cursor of the final buffer. -/
structure Cur (ir : PackedIrProg) (plan : MachPlan) (b : CodeBuf) : Prop where
  wf  : CodeBufFixupsWf b
  ext : X64Ext b (compileX64CodeBuf ir plan).1
  ins : x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 b.bytes.size < (compileX64 ir plan).code.size

/-- Everything the image says about one replay. -/
structure Laid (ir : PackedIrProg) (plan : MachPlan) (l1 : List ColdDeoptTask) (d : ColdDeoptTask) : Prop where
  entry  : Cur ir plan (entrySt ir plan l1 d).cb
  call   : Cur ir plan (callSt ir plan l1 d).cb
  stop   : Cur ir plan (stopSt ir plan l1 d).cb
  repair : Cur ir plan (repairSt ir plan l1 d).cb
  jump   : X64Ext (emitJmpRelaxFixup (repairSt ir plan l1 d).cb d.rejoinTgt) (compileX64CodeBuf ir plan).1
  label  : finalAt ir plan d.targetId.toNat = x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
             (entrySt ir plan l1 d).cb.bytes.size
  rejoin : d.rejoinTgt.toNat < (compileX64CodeBuf ir plan).2.size ∧ land ir plan d.rejoinTgt < (compileX64 ir plan).code.size
  targets : (callSt ir plan l1 d).targets = drvTargets ir (drvInp plan)
  /-- An offset the emission already knows for a guest pc is the final one. -/
  bound  : ∀ tgt, (callSt ir plan l1 d).targetOffs[jumpId ir tgt]! ≠ 0 →
             (compileX64CodeBuf ir plan).2[jumpId ir tgt]! = (callSt ir plan l1 d).targetOffs[jumpId ir tgt]!
  /-- The pool in front of the run, and what is behind it. -/
  front  : PoolLe (ColdPool.init ir.numSlots) (entrySt ir plan l1 d).coldRawPool
  back   : PoolLe (callSt ir plan l1 d).coldRawPool (endPool ir plan)

variable (h : DriverFits ir plan)
include h

/-- A pc bound in the hot code keeps its offset. -/
theorem hot_bound (hs : StartsWf ir (drvInp plan)) (tgt : Nat)
    (hne : (sHot ir (drvInp plan)).targetOffs[jumpId ir tgt]! ≠ 0) :
    (compileX64CodeBuf ir plan).2[jumpId ir tgt]! = (sHot ir (drvInp plan)).targetOffs[jumpId ir tgt]! := by
  have hj : jumpId ir tgt < fixedIds ir (drvInp plan) := by unfold jumpId fixedIds; split <;> omega
  by_cases ht : tgt < ir.numSlots
  · have e : jumpId ir tgt = tgt := by unfold jumpId; exact ite_eq_left ht
    have hend := hot_keep h (i := (drvInp plan).headers.size) (Nat.le_refl _) hj (fun k h1 h2 _ => by omega)
      (by omega) (by omega) (not_at_lt (by omega))
    have hend' : (sEnd ir (drvInp plan)).targetOffs[jumpId ir tgt]! = (sHot ir (drvInp plan)).targetOffs[jumpId ir tgt]! := hend
    rw [final_get (Or.inr (by rw [hend']; exact hne)), hend']
  · have e : jumpId ir tgt = ir.numSlots + 9 := by unfold jumpId; exact ite_eq_right ht
    refine absurd ?_ hne
    have h0 := hotW ir (drvInp plan) 0 (drvInp plan).headers.size
    rw [Nat.zero_add] at h0
    have hS0 := small_hot h (Nat.le_refl (drvInp plan).headers.size)
    refine (h0.keep hS0 (hotStart_good ir _ (h0.small hS0)) _ hj ?_).trans (hotStart_get ir _ _)
    rintro ⟨k, -, hk, ek⟩
    have := hs.lt k (by omega)
    omega

omit h in
theorem walk_entry {B : Nat} {s : EmitState} (t : ColdDeoptTask) (st : EmitState) [hw : Walk B s st] (ht : DynAt B s t.targetId)
    (hext : ∀ x, t.external = some x → DynAt B s x.1) : Walk B s ((deoptHead t st).markTargetHere t.targetId) := by
  haveI := ht.all
  unfold deoptHead
  cases hx : t.external with
  | none => dsimp only; infer_instance
  | some x =>
    haveI := (hext _ hx).all
    dsimp only; infer_instance

omit h in
theorem walk_tail (B : Nat) (inp : X64Stream.Input) (t : ColdDeoptTask) (s : EmitState) : Walk B s (deoptTail ir inp t s) := by
  unfold deoptTail; dsimp only; infer_instance

omit h in
/-- A guest label keeps what the hot code bound it to. -/
theorem entry_low (g : Good (fixedIds ir (drvInp plan)) (sHot ir (drvInp plan))) (hd : d ∈ (sHot ir (drvInp plan)).coldDeopts) {u : EmitState}
    (hsk : u.targets.skip = 0) {i : Nat} (hi : i < fixedIds ir (drvInp plan)) :
    ((deoptHead d u).markTargetHere d.targetId).targetOffs[i]! = u.targetOffs[i]! := by
  obtain ⟨a1, -, a3⟩ := g.ids.deopt d hd
  unfold deoptHead
  cases hx : d.external with
  | none => dsimp only; rw [mark_offs _ _ hsk, set!_get!_ne _ (by have := a1.1; omega)]
  | some e =>
    have := (a3 e hx).1
    dsimp only
    rw [mark_offs _ _ (by rw [withCb_tasks, markTargetHere_targets]; exact hsk), set!_get!_ne _ (by have := a1.1; omega), withCb_tasks,
      mark_offs _ _ hsk, set!_get!_ne _ (by omega)]

omit h in
theorem entry_pool {u : EmitState} : ((deoptHead d u).markTargetHere d.targetId).coldRawPool = u.coldRawPool := by
  unfold deoptHead
  cases d.external <;> dsimp only
  · exact pool_mark _ _
  · rw [pool_mark, pool_withCb, pool_mark]

/-- The rejoin label of a task is final and in the image. -/
theorem task_rejoin (hd : d ∈ (sHot ir (drvInp plan)).coldDeopts) :
    d.rejoinTgt.toNat < (compileX64CodeBuf ir plan).2.size ∧ land ir plan d.rejoinTgt < (compileX64 ir plan).code.size := by
  have gH : Good (fixedIds ir (drvInp plan)) (sHot ir (drvInp plan)) := good_hot h (Nat.le_refl _)
  obtain ⟨-, a2, -⟩ := gH.ids.deopt d hd
  have z1 := (deoptW ir (drvInp plan)).size
  have z2 := (oocW ir (drvInp plan) 0 plan.coldOocDescs.size).size
  rw [Nat.zero_add] at z2
  have z3 := (restW ir (drvInp plan)).size
  have hf := fixedIds_lt h
  have hk := skip_fault ir (drvInp plan)
  have z4 := Nat.le_trans (Nat.le_trans (Nat.le_trans (r_overrun ir _ hf hk).tab.size (r_epilogue ir _ hf hk).tab.size)
    (r_faultShared ir _ hf hk).tab.size) (r_oocPure ir _ hf hk).tab.size
  have z5 := (tail_all h).reach.tab.size
  have hz : d.rejoinTgt.toNat < (sFault ir (drvInp plan)).targetOffs.size := Nat.lt_of_lt_of_le a2.2 (Nat.le_trans z1 (Nat.le_trans z2 z3))
  exact ⟨by rw [final_size]; exact Nat.lt_of_lt_of_le hz z5,
    inside_early h (Nat.lt_of_lt_of_le hz z4) (not_at_ge (by decide) (by have := a2.1; unfold fixedIds at this; omega))⟩

/-- **The code of a task lies in the final buffer**, from the label its guards branch to up to its end. -/
theorem task_placed (hs : StartsWf ir (drvInp plan)) (hl : (sHot ir (drvInp plan)).coldDeopts.toList = l1 ++ d :: l2) (ho : d.loopOoc = none) :
    Placed (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      (drvTargets ir (drvInp plan)) (fixedIds ir (drvInp plan)) (dynEnd ir plan) (entrySt ir plan l1 d) (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)) ∧
    finalAt ir plan d.targetId.toNat = x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (entrySt ir plan l1 d).cb.bytes.size ∧
    TasksLe (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)) (sExit ir (drvInp plan)) := by
  obtain ⟨L, -, -, wD, hT, -, -, hSd⟩ := compiled_deopt h hl ho
  have hd : d ∈ (sHot ir (drvInp plan)).coldDeopts := Array.mem_toList_iff.mp (by rw [hl]; exact List.mem_append_right _ List.mem_cons_self)
  have gH : Good (fixedIds ir (drvInp plan)) (sHot ir (drvInp plan)) := good_hot h (Nat.le_refl _)
  have eN : deoptNext ir (drvInp plan) d (deoptAt ir plan l1) = deoptTail ir (drvInp plan) d (entrySt ir plan l1 d) := deoptNext_split ir (drvInp plan) d (deoptAt ir plan l1) ho
  have wU : Walk (fixedIds ir (drvInp plan)) (sHot ir (drvInp plan)) (deoptAt ir plan l1) := deopt_walk hl
  have wT : ∀ B, Walk B (entrySt ir plan l1 d) (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)) := fun B => by rw [eN]; exact walk_tail B _ d _
  have hSu : Small (deoptAt ir plan l1) := deopt_walk_small h hl
  have wE : Walk (fixedIds ir (drvInp plan)) (sHot ir (drvInp plan)) (entrySt ir plan l1 d) := by
    haveI := wU
    exact walk_entry d _ ⟨fun _ hg => (hg.ids.deopt d hd).1⟩ fun x hx => ⟨fun _ hg => (hg.ids.deopt d hd).2.2 x hx⟩
  have gE := wE.good ((wT 0).small hSd) gH
  have gN := (wT _).good hSd gE
  have ec : (entrySt ir plan l1 d).cb = (deoptHead d (deoptAt ir plan l1)).cb := markTargetHere_cb _ _
  have wO := oocW ir (drvInp plan) 0 plan.coldOocDescs.size
  rw [Nat.zero_add] at wO
  have wR := restW ir (drvInp plan)
  have jump : ∀ tgt, JumpOk (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable (fixedIds ir (drvInp plan))
      (entrySt ir plan l1 d) (resolveJumpTarget (drvTargets ir (drvInp plan)) tgt) := fun tgt => by
    have e := jumpId_eq h (T := drvTargets ir (drvInp plan)) rfl tgt
    obtain ⟨j1, j2, j3⟩ := compiled_jump h tgt
    have hj : jumpId ir tgt < fixedIds ir (drvInp plan) := by unfold jumpId fixedIds; split <;> omega
    have hb := hot_bound h hs tgt
    rw [← wU.keep hSu gH _ hj, ← entry_low gH hd (by rw [hT]; rfl) hj] at hb
    exact ⟨by rw [e]; exact hj, by rw [e]; exact j1, by rw [e]; exact j2, by rw [e]; exact j3, by rw [e]; exact hb⟩
  have lab : finalAt ir plan d.targetId.toNat = x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      (entrySt ir plan l1 d).cb.bytes.size := by unfold finalAt; rw [L.offset, ec]
  have hTe : (entrySt ir plan l1 d).targets = drvTargets ir (drvInp plan) := (wE.targets.trans wU.targets.symm).trans hT
  have gO := wO.cb.trans wR.cb
  have ids : (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)).targetOffs.size ≤ dynEnd ir plan := Nat.le_trans wD.size (Nat.le_trans wO.size wR.size)
  have tk := (wD.tasks.trans wO.tasks).trans (exitW ir (drvInp plan)).tasks
  have wDcb := wD.cb
  have gX := wDcb.trans (show Grew (sDeopt ir (drvInp plan)).cb _ from grew_ooc h (i := 0) (Nat.zero_le _))
  clear L wE wU wD wO wR gH hSu eN ec
  generalize deoptNext ir (drvInp plan) d (deoptAt ir plan l1) = S1 at *
  generalize entrySt ir plan l1 d = S0 at *
  exact ⟨⟨gE, hTe, hSd, ext_compiled h gN.wf gX, ids, h.bytes, jump, fun s h0 h1 =>
    inside_before h (h0.good (h1.small hSd) gE).wf ((h1.cb.trans (wDcb.trans gO)).trans (fault_to_ooc h))⟩, lab, tk⟩

/-- **At the label the guards of a task branch to.** -/
theorem task_entry (hs : StartsWf ir (drvInp plan)) (hl : (sHot ir (drvInp plan)).coldDeopts.toList = l1 ++ d :: l2) (ho : d.loopOoc = none) :
    X64Ext (entrySt ir plan l1 d).cb (compileX64CodeBuf ir plan).1 ∧
      finalAt ir plan d.targetId.toNat = x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (entrySt ir plan l1 d).cb.bytes.size := by
  obtain ⟨P, lab, -⟩ := task_placed h hs hl ho
  exact ⟨P.ext_at (.refl _ _) (by rw [deoptNext_split ir (drvInp plan) d (deoptAt ir plan l1) ho]; exact walk_tail _ _ d _), lab⟩

omit h in
/-- A state on the way through a task is a cursor of the image. -/
theorem _root_.Trjitt.Backend.X64BlockRun.Placed.cur {S0 S1 s : EmitState} (P : Placed (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      (mkFixedTargets ir.numSlots).pcTable (drvTargets ir (drvInp plan)) (fixedIds ir (drvInp plan)) (dynEnd ir plan) S0 S1)
    (a : Walk (fixedIds ir (drvInp plan)) S0 s) (b : Walk (fixedIds ir (drvInp plan)) s S1) : Cur ir plan s.cb :=
  ⟨(P.good_at a b).wf, P.ext_at a b, by have := P.inside _ a b; rwa [← compileX64_code ir plan] at this⟩

theorem task_laid (hs : StartsWf ir (drvInp plan)) (hl : (sHot ir (drvInp plan)).coldDeopts.toList = l1 ++ d :: l2)
    (ho : d.loopOoc = none) (hok : coldTakes ir d.startPc.toNat (stopOf ir d) 0 = true) : Laid ir plan l1 d := by
  obtain ⟨P, lab, -⟩ := task_placed h hs hl ho
  have hd : d ∈ (sHot ir (drvInp plan)).coldDeopts := Array.mem_toList_iff.mp (by rw [hl]; exact List.mem_append_right _ List.mem_cons_self)
  obtain ⟨-, -, p1, wD, -, -, -, hSd⟩ := compiled_deopt h hl ho
  have eN := deoptNext_split ir (drvInp plan) d (deoptAt ir plan l1) ho
  rw [tail_split ir (drvInp plan) d (entrySt ir plan l1 d) (takes_any _ hok)] at eN
  have eN : deoptNext ir (drvInp plan) d (deoptAt ir plan l1) = (repairSt ir plan l1 d).withCb
      fun b => emitJmpRelaxFixup b d.rejoinTgt := eN
  -- the four pieces
  have w01 : ∀ B, Walk B (entrySt ir plan l1 d) (callSt ir plan l1 d) := fun B => by
    haveI : ∀ (b0 b : CodeBuf) (l : List Item) [Grew b0 b], Grew b0 (emitItems b l) := fun _ _ _ _ => Grew.trans ‹_› (grew_emitItems _ _)
    show Walk B _ (afterCall _ _ _ _)
    unfold afterCall; infer_instance
  have w12 : ∀ B, Walk B (callSt ir plan l1 d) (stopSt ir plan l1 d) := fun B => by
    show Walk B _ (afterStop _ _ _ _)
    unfold afterStop; infer_instance
  have w23 : ∀ B, Walk B (stopSt ir plan l1 d) (repairSt ir plan l1 d) := fun _ => inferInstance
  have w34 : ∀ B, Walk B (repairSt ir plan l1 d) (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)) := fun B => by rw [eN]; infer_instance
  have cur : ∀ {s : EmitState}, Walk (fixedIds ir (drvInp plan)) (entrySt ir plan l1 d) s →
      Walk (fixedIds ir (drvInp plan)) s (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)) → Cur ir plan s.cb := fun a b =>
    P.cur a b
  have hx : X64Ext (emitJmpRelaxFixup (repairSt ir plan l1 d).cb d.rejoinTgt) (compileX64CodeBuf ir plan).1 := by
    have := P.ext; rwa [eN, withCb_cb] at this
  have hcall : (callSt ir plan l1 d).targetOffs = (entrySt ir plan l1 d).targetOffs := by
    show (afterCall _ _ _ _).targetOffs = _
    unfold afterCall
    generalize entrySt ir plan l1 d = s
    rcases s with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl
  refine ⟨cur (.refl _ _) ((((w01 _).trans (w12 _)).trans (w23 _)).trans (w34 _)), cur (w01 _) (((w12 _).trans (w23 _)).trans (w34 _)),
    cur ((w01 _).trans (w12 _)) ((w23 _).trans (w34 _)), cur (((w01 _).trans (w12 _)).trans (w23 _)) (w34 _), hx, lab, task_rejoin h hd,
    (w01 0).targets.trans P.targets, fun tgt hne => ?_, ?_, ?_⟩
  · have e := jumpId_eq h (T := drvTargets ir (drvInp plan)) rfl tgt
    rw [hcall] at hne ⊢
    have := (P.jump tgt).bound
    rw [e] at this
    exact this hne
  · rw [entry_pool, ← pool_start (plan := plan)]
    have h1 := (hotW ir (drvInp plan) 0 (drvInp plan).headers.size).tasks.pool
    rw [Nat.zero_add] at h1
    exact h1.trans p1
  · exact ((((w12 0).trans (w23 0)).trans (w34 0)).tasks.pool.trans wD.tasks.pool).trans (pool_ooc (ir := ir) (plan := plan) (j := 0) (Nat.zero_le _))

#trjitt_verify_axioms task_placed
#trjitt_verify_axioms task_laid

end Compiled

end Trjitt.Backend.X64ColdSlice
