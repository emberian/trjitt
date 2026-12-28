import Trjitt.Backend.X64GuardHead
import Trjitt.Backend.X64ColdSliceSlow
import Trjitt.Backend.X64WindowEdgeSim
import Trjitt.Backend.X64PubkeySlow

/-!
# A block that ends in a pubkey comparison

The comparison can use the checked windows or replay the loads. `ride_pubkey`
summarizes the outcome through `Rode`. The outcome records neither the access
trace nor which guard sent execution to replay.
-/

namespace Trjitt.Backend.X64ProgramSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk
open Trjitt.Backend.X64HostOracle (HostLayout HostCallContract HostSide)
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64OpSimMem (MemInv FramePos WinAt)
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64RunSlots
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64EntryLive Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64ReturnSites Trjitt.Backend.PlanFlow Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.X64OpSimWinGuard Trjitt.Backend.X64WinProbeSite
open Trjitt.Backend.X64ColdSlice Trjitt.Backend.X64ColdBroke Trjitt.Backend.X64OpSimWinMacro
open Trjitt.Backend.X64OpSimMacro (sliceOp_macro)
open Trjitt.Backend.X64CondBranch (TargetOk)

set_option maxHeartbeats 1000000

variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}

/-! ## Behind the branch -/

/-- **On to a label behind the comparison.** -/
theorem pubkey_goes {E : Nat → VmState → Int → PackedIrState → State → Prop} {i : Nat} {vm0 vmE : VmState} {β : Int} {st st' : PackedIrState}
    {m : X64Arch.MachineState × HostSide} {mt : X64Arch.MachineState} (hd : Strides ir ((drvInp plan).block i).startPc.toNat st.vm.pc)
    (hq : ((drvInp plan).block i).endPc.toNat = st.vm.pc + 16) {ws ws' r2 r3 : UInt8} {a0 a1 : UInt32}
    (hop : ir.getSlot st.vm.pc = .macroOp .pubkeyEqBranch 16 0 0 ws ws' r2 r3 a0 a1) (hle : st.vm.pc + 16 ≤ ir.numSlots) {k tgt : Nat}
    (ht : tgt = pkTarget st.vm.pc 16 a1 ∨ tgt = st.vm.pc + 16) (hc0 : st.coldMidBlock = false) (T : Took ir sys 16 st st')
    (run : StepN (arch.oracleMachine H) k m (mt, m.2))
    (G : Guest ir plan fast sys vm0 vmE st' m.2) (hpc : st'.vm.pc = tgt) (hcold : st'.coldMidBlock = false)
    (hL : LiveIn arch a ir plan vmE (finalAt ir plan (jumpId ir tgt)) st' ((meterAt ir plan i).paid - ((drvInp plan).block i).blockMaxCu.toNat + β) mt.1) :
    Out arch a ir plan fast E H i vm0 vmE β st m := by
  have l : Local (ir.getSlot st.vm.pc) := by rw [hop]; exact ⟨by simp, by simp, by simp, by simp⟩
  have e : Meter.endOf (ir.getSlot st.vm.pc) st.vm.pc ((drvInp plan).block i).endPc.toNat = .cond (pkTarget st.vm.pc 16 a1) ((drvInp plan).block i).endPc.toNat := by
    rw [hop]; rfl
  refine .goes tgt _ k st' (mt, m.2) (by omega : 1 ≤ 0 + 16) (.step ⟨by omega, hc0, l.2.1⟩ l T (.refl _)) run G hpc hcold
    ⟨st.vm.pc, hd, by omega, by rw [hop]; exact hq, ?_⟩ hL
  rcases ht with rfl | rfl
  · exact .inr (.inl ⟨⟨_, e⟩, fun _ _ _ _ _ _ _ _ _ _ e => by rw [hop] at e; cases e; decide⟩)
  · exact .inr (.inr ⟨_, by rw [e, hq]⟩)

theorem pubkey_local {ws ws' r2 r3 : UInt8} {a0 a1 : UInt32} : Local (.macroOp .pubkeyEqBranch 16 0 0 ws ws' r2 r3 a0 a1) :=
  ⟨by simp, by simp, by simp, by simp⟩

/-! ## The replay -/

/-- A label just allocated belongs to no stub. -/
theorem fresh_stub {B : Nat} {u t : EmitState} (g : Good B u) (w : Tidy u.allocTarget.1 t) (hS : t.targetOffs.size < 2 ^ 32) :
    u.allocTarget.2.toNat = u.targetOffs.size ∧ ¬ StubId t u.allocTarget.2.toNat := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := allocTarget_facts u
  have z := w.size
  rw [h1, Array.size_push] at z
  have e : u.allocTarget.2.toNat = u.targetOffs.size := by rw [h3, g.skip, alloc_id (by omega)]
  refine ⟨e, fun hp => ?_⟩
  rcases w.stubs hS (by rw [h2]; exact g.skip) _ hp with hp | hp
  · have hq : StubId u u.allocTarget.2.toNat := by unfold StubId at hp ⊢; rwa [h5, h6, h7] at hp
    have := stubId_dyn g hq
    omega
  · rw [h1, Array.size_push] at hp; omega

/-- The id of a trap stub. -/
theorem fault_id (s : EmitState) (pc : UInt32) (r : Int) (e : ExitCode) (l k : UInt8) (hk : s.targets.skip = 0)
    (hS : (s.allocFaultStub pc r e l k).1.targetOffs.size < 2 ^ 32) :
    (s.allocFaultStub pc r e l k).2.toNat = s.targetOffs.size ∧ (s.allocFaultStub pc r e l k).1.targetOffs.size = s.targetOffs.size + 1 := by
  rcases s with ⟨⟨T, o, a1, a2, a3, a4, a5, a6, a7, a8⟩, b⟩
  have h1 : ((EmitState.mk ⟨T, o, a1, a2, a3, a4, a5, a6, a7, a8⟩ b).allocFaultStub pc r e l k).1.targetOffs = o.push 0 := rfl
  rw [h1, Array.size_push] at hS ⊢
  have hk : T.skip = 0 := hk
  refine ⟨?_, rfl⟩
  show (o.size + T.skip).toUInt32.toNat = o.size
  rw [hk]; exact alloc_id hS


/-- The stubs of a comparison, from the state its label was allocated in. -/
theorem walk_pkTasks {B : Nat} (s : EmitState) (pc : Nat) (paid : Int) (cu : Nat) : ∀ j k, j ≤ k → Walk B (pkTasks s pc paid cu j) (pkTasks s pc paid cu k)
  | j, 0, h => by rw [Nat.le_zero.mp h]; exact .refl _ _
  | j, k + 1, h => by
    by_cases e : j = k + 1
    · rw [e]; exact .refl _ _
    · refine (walk_pkTasks s pc paid cu j k (by omega)).trans ?_
      show Walk B (pkTasks s pc paid cu k) ((pkTasks s pc paid cu k).allocFaultStub _ _ _ _ _).1
      infer_instance

instance grew_slowHead {b : CodeBuf} {bA bB : Sbpf.Reg} {oA oB : Nat → Int32} {tl : UInt32} {av : Nat → UInt32} {diff : UInt32} {isNe : Bool}
    {alt taken : Nat} {cont tgt target : UInt32} : Grew b (slowPubkeyHead b bA bB oA oB tl av diff isNe alt taken cont tgt target) := by
  unfold slowPubkeyHead pkEqArm addMeter
  have := grew_pkRounds (b := b) (bA := bA) (bB := bB) (oA := oA) (oB := oB) (tl := tl) (av := av) 4
  infer_instance

instance grew_diffArm {b c : CodeBuf} {isNe : Bool} {alt taken : Nat} {tgt target : UInt32} [Grew b c] :
    Grew b (pkDiffArm c isNe alt taken tgt target) := by
  unfold pkDiffArm addMeter; infer_instance

theorem walk_pkHead {B : Nat} (s : EmitState) {bA bB : Sbpf.Reg} {oA oB : Int16} {pc : Nat} {paid : Int} {cu : Nat} {isNe : Bool} {alt taken : Nat}
    {cont tgt target : UInt32} {j : Nat} (hj : j ≤ 8) :
    Walk B (pkTasks s.allocTarget.1 pc paid cu j) (pkHeadSt s bA bB oA oB pc paid cu isNe alt taken cont tgt target) := by
  haveI := walk_pkTasks (B := B) s.allocTarget.1 pc paid cu j 8 hj
  unfold pkHeadSt; infer_instance

theorem tidy_pkTasks (s : EmitState) (pc : Nat) (paid : Int) (cu : Nat) : ∀ k, Tidy s (pkTasks s pc paid cu k)
  | 0 => .refl _
  | k + 1 => by haveI := tidy_pkTasks s pc paid cu k; unfold pkTasks pkStub; infer_instance

/-- **The comparison again, with a check at each load.** The host stands at the label the slice's guards branch to. The guest takes the branch
    or not, and the host is at the label of the place it goes to or at the rejoin label; or a load faults and the host is back in the C caller. -/
theorem pubkey_slow (X : Setting arch a ir plan fast H) {E : Nat → VmState → Int → PackedIrState → State → Prop} {i : Nat} {vm0 vmE : VmState}
    {l1 l2 : List ColdDeoptTask} {d : ColdDeoptTask} (hl : (sHot ir (drvInp plan)).coldDeopts.toList = l1 ++ d :: l2)
    (hend : d.endPc.toNat = d.startPc.toNat + 16) {g0 g1 : WindowGuardPlan} {r2 r3 : UInt8} {a0 a1 : UInt32}
    (hop : ir.getSlot d.startPc.toNat = .macroOp .pubkeyEqBranch 16 0 0 g0.winSlot g1.winSlot r2 r3 a0 a1)
    {ws ws' t t' : UInt8} {oA oB : Int16} {dA dB : UInt16} (hA : ir.getSlot (d.startPc.toNat + 3) = .fastWinLoad ws .b8 t g0.baseReg oA dA)
    (hB : ir.getSlot (d.startPc.toNat + 1) = .fastWinLoad ws' .b8 t' g1.baseReg oB dB)
    (eA : g0.minOff.toInt + ((a0 &&& 0xFFFF).toNat : Int) + 8 = oA.toInt) (eB : g1.minOff.toInt + ((a0 >>> 16).toNat : Int) = oB.toInt)
    (sA : (a0 &&& 0xFFFF).toNat + 32 ≤ g0.span.toNat) (sB : (a0 >>> 16).toNat + 32 ≤ g1.span.toNat)
    (bA : g0.baseReg.toNat < 11) (bB : g1.baseReg.toNat < 11) (hn : X64ColdMacro.Windowless ir)
    (hk : d.look = none) (hcu : d.cuConsumedBefore.toNat ≤ 2 ^ 27) (hb : d.paid.natAbs < 2 ^ 29)
    (hc : d.paid - d.cuConsumedBefore.toNat - 16 = (meterAt ir plan i).paid - ((drvInp plan).block i).blockMaxCu.toNat)
    (hfit : ∀ f ∈ (hintOf ir plan d).repair, fast = true ∧ f.xmm.toNat < 16 ∧ FrameGuest.frameFits ir.cfg.stackFrameSize .b8 f.off = true)
    {st : PackedIrState} {m : X64Arch.MachineState × HostSide} (hpc : st.vm.pc = d.startPc.toNat) (hcold : st.coldMidBlock = false)
    (hd : Strides ir ((drvInp plan).block i).startPc.toNat st.vm.pc) (hq : ((drvInp plan).block i).endPc.toNat = st.vm.pc + 16)
    (hle : st.vm.pc + 16 ≤ ir.numSlots) (G : Guest ir plan fast sys vm0 vmE st m.2)
    {β : Int} (hfund : 16 ≤ st.vm.cu.toInt) (hr : -2 ^ 62 < st.vm.cu.toInt - 16 - β ∧ st.vm.cu.toInt - β < 2 ^ 62)
    (hL : LiveIn arch a ir plan vmE (finalAt ir plan d.targetId.toNat) st (owed d + β) m.1.1) :
    (∃ (st' : PackedIrState) (mt : X64Arch.MachineState × HostSide) (k : Nat), Took ir sys 16 st st' ∧ StepN (arch.oracleMachine H) k m mt ∧ mt.2 = m.2 ∧
      Guest ir plan fast sys vm0 vmE st' m.2 ∧ st'.vm.pc = st.vm.pc + 16 ∧ st'.coldMidBlock = false ∧ 0 ≤ st'.vm.cu.toInt ∧
      LiveIn arch a ir plan vmE (finalAt ir plan d.rejoinTgt.toNat) st' (owed d + β - 16) mt.1.1) ∨
    Out arch a ir plan fast E H i vm0 vmE β st m := by
  have h := X.cov.fits
  obtain ⟨P, lab, hT⟩ := task_placed h X.starts hl
  have hdm : d ∈ (sHot ir (drvInp plan)).coldDeopts := Array.mem_toList_iff.mp (by rw [hl]; exact List.mem_append_right _ List.mem_cons_self)
  have rej := task_rejoin h hdm
  have I := X.image
  have eimg := image_eq ir plan
  have hL0 := hL
  obtain ⟨hR, hAt, HL, hI⟩ := hL
  -- the emission
  obtain ⟨x, ecb, wx, eN⟩ := copy_split (ir := ir) (plan := plan) (l1 := l1) (d := d) hk fun he => by
    unfold linearDeoptEnd at he
    rw [hop] at he
    have he : d.endPc.toNat - 1 = d.endPc.toNat := he
    omega
  obtain ⟨y, hy⟩ : ∃ y, y = emitX64Op ir (drvInp plan).info x st.vm.pc (.macroOp .pubkeyEqBranch 16 0 0 g0.winSlot g1.winSlot r2 r3 a0 a1)
    d.paid d.cuConsumedBefore.toNat false false true := ⟨_, rfl⟩
  have ego : goE ir (slowEnv ir plan d.endPc.toNat d.paid) d.startPc.toNat d.cuConsumedBefore.toNat
      (d.endPc.toNat - d.startPc.toNat + 1) x.toEmitTasks x.cb = y := by
    rw [go_succ ir _ _ _ _ _ _ (show d.startPc.toNat < d.endPc.toNat by omega), go_done ir _ _ _ _ _ _ (by
      show d.endPc.toNat ≤ _
      rw [opSlotAdvance_eq_slotSpan, hop, hend]; exact Nat.le_refl _)]
    show sliceOp ir (slowEnv ir plan d.endPc.toNat d.paid) _ _ _ _ = _
    rw [sliceOp_macro (show d.startPc.toNat < d.endPc.toNat by omega) hop, hy, hpc]
  rw [ego] at eN
  have wy : Walk (fixedIds ir (drvInp plan)) x y := by rw [hy]; infer_instance
  have wr : Walk (fixedIds ir (drvInp plan)) y (repairReplay y (hintOf ir plan d)) := inferInstance
  have wj : Walk (fixedIds ir (drvInp plan)) (repairReplay y (hintOf ir plan d)) (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)) := by
    rw [eN]; infer_instance
  have wyE := wr.trans wj
  have hx' : X64Ext (emitJmpRelaxFixup (repairReplay y (hintOf ir plan d)).cb d.rejoinTgt) (compileX64CodeBuf ir plan).1 := by
    have := P.ext; rwa [eN, X64LayoutProofs.withCb_cb] at this
  have hTx : x.targets = drvTargets ir (drvInp plan) := wx.targets.trans P.targets
  have Gx := P.good_at wx (wy.trans wyE)
  -- the comparison as a state
  have hA' := hA
  have hB' := hB
  have hop' := hop
  rw [← hpc] at hA' hB' hop'
  have est := emit_slowPubkey_state (ir := ir) (plan := (drvInp plan).info) (tk := x.toEmitTasks) (b := x.cb) (pc := st.vm.pc)
    (paid := d.paid) (cuB := d.cuConsumedBefore.toNat) (w0 := false) (w1 := false) (redirect := none) (cuT := 0) (cuA := 0) (span := 16)
    (wsA := g0.winSlot) (wsB := g1.winSlot) (r2 := r2) (r3 := r3) (a0 := a0) (a1 := a1) (by decide) hA' hB'
  have ecbS := emit_slowPubkey (ir := ir) (plan := (drvInp plan).info) (tk := x.toEmitTasks) (b := x.cb) (pc := st.vm.pc)
    (paid := d.paid) (cuB := d.cuConsumedBefore.toNat) (w0 := false) (w1 := false) (redirect := none) (cuT := 0) (cuA := 0) (span := 16)
    (wsA := g0.winSlot) (wsB := g1.winSlot) (r2 := r2) (r3 := r3) (a0 := a0) (a1 := a1) (by decide) hA' hB'
  rw [show (⟨x.toEmitTasks, x.cb⟩ : EmitState) = x from rfl] at est ecbS
  dsimp only at est ecbS
  rw [← hy] at est ecbS
  obtain ⟨Hd, hHd⟩ : ∃ Hd, Hd = pkHeadSt x g0.baseReg g1.baseReg oA oB st.vm.pc d.paid d.cuConsumedBefore.toNat (r2 != 0)
      (max (Ir.decodeMacroCu 0) (Ir.decodeMacroCu 0) - Ir.decodeMacroCu 0)
      (max (Ir.decodeMacroCu 0) (Ir.decodeMacroCu 0) - Ir.decodeMacroCu 0)
      (resolveJumpTarget x.targets (st.vm.pc + (16 : UInt8).toNat)) (resolveJumpTarget x.targets (pkTarget st.vm.pc 16 a1))
      (boundOffset x (resolveJumpTarget x.targets (pkTarget st.vm.pc 16 a1))) := ⟨_, rfl⟩
  rw [← hHd] at est
  -- the label of the path of different keys
  have hdcb : Hd.cb = slowPubkeyHead x.cb g0.baseReg g1.baseReg (pkOffA oA) (pkOffB oB) x.targets.translateLoad
      (pkAv x.allocTarget.1 st.vm.pc d.paid d.cuConsumedBefore.toNat) x.allocTarget.2 (r2 != 0)
      (max (Ir.decodeMacroCu 0) (Ir.decodeMacroCu 0) - Ir.decodeMacroCu 0)
      (max (Ir.decodeMacroCu 0) (Ir.decodeMacroCu 0) - Ir.decodeMacroCu 0)
      (resolveJumpTarget x.targets (st.vm.pc + (16 : UInt8).toNat)) (resolveJumpTarget x.targets (pkTarget st.vm.pc 16 a1))
      (boundOffset x (resolveJumpTarget x.targets (pkTarget st.vm.pc 16 a1))) := by
    rw [hHd]; unfold pkHeadSt; rw [X64LayoutProofs.withCb_cb, pkTasks_cb, X64DriverWalk.allocTarget_cb]
  have tH : Tidy x.allocTarget.1 Hd := by
    rw [hHd]; unfold pkHeadSt
    haveI := tidy_pkTasks x.allocTarget.1 st.vm.pc d.paid d.cuConsumedBefore.toNat 8
    infer_instance
  have tN : Tidy x.allocTarget.1 (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)) := by rw [eN, est]; haveI := tH; infer_instance
  have LN : Leaves [] (Hd.markTargetHere x.allocTarget.2) (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)) := by rw [eN, est]; infer_instance
  have WN : Walk 0 (Hd.markTargetHere x.allocTarget.2) (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)) := by
    rw [eN, est]; infer_instance
  have WN : Grew Hd.cb (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)).cb := by have := WN.cb; rwa [markTargetHere_cb] at this
  have WH : Walk 0 x Hd := by
    rw [hHd]; exact (inferInstance : Walk 0 x x.allocTarget.1).trans (walk_pkHead x (j := 0) (by decide))
  obtain ⟨id1, id2⟩ := fresh_stub Gx tN P.small.1
  have zH := tH.size
  rw [alloc_size] at zH
  have lbl := task_label h hl LN WN (by
      rw [id1]
      have z1 := wx.size
      have z2 : (deoptAt ir plan l1).targetOffs.size ≤ (entrySt ir plan l1 d).targetOffs.size := by
        rw [mark_size]; exact Nat.le_refl _
      omega) (by omega) (by rw [WH.targets]; exact Gx.skip) (WH.cb.ext (Nat.lt_of_le_of_lt WN.le P.small.2) Gx.wf).2 id2
  -- the stubs of the loads
  have tS : ∀ j, j ≤ 8 → TasksLe (pkTasks x.allocTarget.1 st.vm.pc d.paid d.cuConsumedBefore.toNat j) (sExit ir (drvInp plan)) := fun j hj => by
    have w1 : Walk 0 (pkTasks x.allocTarget.1 st.vm.pc d.paid d.cuConsumedBefore.toNat j) Hd := by rw [hHd]; exact walk_pkHead x hj
    have w2 : Walk 0 (Hd.markTargetHere x.allocTarget.2) (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)) := by rw [eN, est]; infer_instance
    exact ((w1.tasks.trans (mark_tasksLe _ _)).trans w2.tasks).trans hT
  have zT : ∀ j, j ≤ 8 → (pkTasks x.allocTarget.1 st.vm.pc d.paid d.cuConsumedBefore.toNat j).targetOffs.size ≤
      (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)).targetOffs.size := fun j hj => by
    have w1 : Walk 0 (pkTasks x.allocTarget.1 st.vm.pc d.paid d.cuConsumedBefore.toNat j) Hd := by rw [hHd]; exact walk_pkHead x hj
    have z := LN.size
    rw [mark_size] at z
    exact Nat.le_trans w1.size z
  have av : ∀ j, j < 8 → Trjitt.Backend.X64OpSimRaw.Targets (oracleEnv a) (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      (mkFixedTargets ir.numSlots).pcTable x.targets.translateLoad (pkAv x.allocTarget.1 st.vm.pc d.paid d.cuConsumedBefore.toNat j) := fun j hj => by
    have z0 := (tidy_pkTasks x.allocTarget.1 st.vm.pc d.paid d.cuConsumedBefore.toNat j).size
    have z1 := zT (j + 1) hj
    have k0 : (pkTasks x.allocTarget.1 st.vm.pc d.paid d.cuConsumedBefore.toNat j).targets.skip = 0 := by
      rw [(tidy_pkTasks x.allocTarget.1 st.vm.pc d.paid d.cuConsumedBefore.toNat j).targets, (allocTarget_facts x).2.1]; exact Gx.skip
    obtain ⟨f1, f2⟩ := fault_id _ (st.vm.pc + pkIdx j).toUInt32 (pkRefund d.paid d.cuConsumedBefore.toNat j) .accessViolation 8
      faultKindLoadAv k0 (Nat.lt_of_le_of_lt z1 P.small.1)
    have f1 : (pkAv x.allocTarget.1 st.vm.pc d.paid d.cuConsumedBefore.toNat j).toNat = _ := f1
    have f2 : (pkTasks x.allocTarget.1 st.vm.pc d.paid d.cuConsumedBefore.toNat (j + 1)).targetOffs.size = _ := f2
    have hB := Gx.base
    have hN := P.ids
    rw [alloc_size] at z0
    obtain ⟨b1, b2⟩ := I.bound _ (show fixedIds ir (drvInp plan) ≤ (pkTasks x.allocTarget.1 st.vm.pc d.paid
      d.cuConsumedBefore.toNat j).targetOffs.size by omega) (by omega)
    rw [← f1] at b1 b2
    rw [hTx]
    exact ⟨I.loadId.1, I.loadId.2.1, by rw [f1]; exact Nat.lt_of_lt_of_le (by omega) I.ids, b1, I.len, I.size, I.loadId.2.2, b2⟩
  have hlt : st.vm.pc < ir.numSlots := by omega
  have hcu0 : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
  have none_ : ∀ {ws : UInt8} {wf : WinFact}, WinExpectHolds st ws (.exact wf) := fun lw hw => by rw [G.cacheless.getWin hn] at hw; cases hw
  have J := P.target wx (wy.trans wyE) (st.vm.pc + (16 : UInt8).toNat)
  have R := sim_slowPubkey (a := arch) (H := H) (g := m.2) (env := oracleEnv a)
    (L := a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase)
    (ThunkAt ir plan a.codeBase)) (top := entryTop a) (sys := sys) (ms := m.1) (tid := (mkFixedTargets ir.numSlots).pcTable)
    (wfA := ⟨g0.baseReg, g0.minOff, g0.span, g0.writable⟩) (wfB := ⟨g1.baseReg, g1.minOff, g1.span, g1.writable⟩) (by decide) hop' hA' hB'
    X.cov.wf.noGaps G.valid none_ none_ eA eB sA sB bA bB hI hcu0 hlt hcold (by show ((16 : Nat) : Int) ≤ _; omega) (by decide)
    (n := owed d + β - 16) (by show X64Boundary _ _ (owed d + β - 16 + ((16 : Nat) : Int)); rw [show owed d + β - 16 + ((16 : Nat) : Int) = owed d + β by omega]; exact hR) Gx.wf I.wf I.buf (by rw [← ecbS]; exact P.ext_at (wx.trans wy) wyE) av
    (P.target wx (wy.trans wyE) _) ⟨J.lt, J.valid, fun start hs => absurd rfl ((shortBackEdge_range _ _).mp hs).1, J.inImg⟩ lbl.lt
    (by rw [← hdcb]; exact lbl.offset) (by rw [eimg]; exact lbl.inside) (by rw [eimg, ecb, ← lab]; exact hAt) (by rw [hTx]; exact I.loads)
  rcases R with ⟨tkn, st', mt, k, q1, q2, q3, -, q5, q6, q7, q8, ⟨HL', -, q9m⟩, -⟩ | ⟨j, hj, hst, mt, k, HL', q1, -, q2, q3, -⟩
  · have T : Took ir sys 16 st st' := by cases tkn <;> exact q1
    have G' : Guest ir plan fast sys vm0 vmE st' m.2 := G.step hcu0 hlt hcold (by rw [hop']; exact pubkey_local) T
    have run := q6
    have goes : ∀ {tgt : Nat}, tgt = pkTarget st.vm.pc 16 a1 ∨ tgt = st.vm.pc + 16 → st'.vm.pc = tgt → X64Boundary mt.1 st' (owed d + β - 16) →
        X64At arch.profile.feat (oracleEnv a).code.base (compileX64 ir plan).code (x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
          (compileX64CodeBuf ir plan).2[(resolveJumpTarget x.targets tgt).toNat]!.toNat) mt.1 → Out arch a ir plan fast E H i vm0 vmE β st m := fun ht hp h0 ha => by
      rw [hTx, jumpId_eq h rfl] at ha
      exact pubkey_goes hd hq hop' hle ht hcold T run G' hp q5 ⟨by rw [← hc, show d.paid - (d.cuConsumedBefore.toNat : Int) - 16 + β = owed d + β - 16 by unfold owed; omega]; exact h0, ha, HL', q9m⟩
    rw [eimg] at q8
    cases tkn with
    | true => exact .inr (goes (.inl rfl) q2 q7 q8)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at q8
      cases hne : (r2 != 0) with
      | true =>
        rw [hne, ite_eq_left rfl] at q8
        exact .inr (goes (.inr rfl) q2 q7 q8)
      | false =>
        rw [hne, ite_eq_right (by decide), ← hne, ← ecbS] at q8
        have L1 : LiveIn arch a ir plan vmE (offAt ir plan y) st' (owed d + β - 16) mt.1 := ⟨q7, q8, HL', q9m⟩
        obtain ⟨k', mu, r1, r2, r3⟩ := repair_run (H := H) (vmE := vmE) (ret := RetAt ir plan a.codeBase) (thunk := ThunkAt ir plan a.codeBase)
          (F := ir.cfg.stackFrameSize) h (((wx.trans wy).targets).trans P.targets) (P.cur (wx.trans wy) wyE) (P.cur ((wx.trans wy).trans wr) wj) hx' rej
          X.cov.wf.noGaps (fun hne => by
            obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ hne
            exact G'.framePos X L1 (hfit f hf).1) (fun f hf => (hfit f hf).2) L1 m.2 mt.2
        exact .inl ⟨st', mu, _, T, run.trans r1, r3, G', q2, q5, by
          rw [show st'.vm.cu = st.vm.cu - Int64.ofInt ((16 : Nat) : Int) from q3, int64_sub_nat_toInt_exact _ 16 (by omega)]; omega, r2.1⟩
  · -- a load faults
    have hi12 := pkIdx_lt hj
    let st1 : PackedIrState := { st with vm := { st.vm with pc := st.vm.pc + pkIdx j, cu := st.vm.cu - Int64.ofInt ((pkIdx j : Nat) : Int) } }
    have v3 : st.vm.cu - Int64.ofInt ((pkIdx j + 1 : Nat) : Int) = st.vm.cu - Int64.ofInt ((pkIdx j : Nat) : Int) - 1 := by
      apply Int64.toBitVec_inj.mp
      show st.vm.cu.toBitVec - BitVec.ofInt 64 ((pkIdx j + 1 : Nat) : Int) = st.vm.cu.toBitVec - BitVec.ofInt 64 ((pkIdx j : Nat) : Int) - 1#64
      rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have hb1 := boundary_of_stub (st := st1) q2 rfl v3
    rw [show owed d + β - 16 + ((max (Ir.decodeMacroCu 0) (Ir.decodeMacroCu 0) : Nat) : Int) - ((pkIdx j + 1 : Nat) : Int) + 1 =
      pkRefund d.paid d.cuConsumedBefore.toNat j + 1 + β by
        rw [show max (Ir.decodeMacroCu 0) (Ir.decodeMacroCu 0) = 16 from rfl]; unfold owed pkRefund; omega] at hb1
    have hp := q3.inv.proc
    have hI1 : MemInv ir.version ir.cfg arch.profile.feat (oracleEnv a) HL' (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase)
        (ThunkAt ir plan a.codeBase)) (entryTop a) st1 mt.1 := q3.sameMem rfl rfl rfl rfl hp.ac q3.df hp.shstk rfl rfl rfl
    have ecu := int64_sub_nat_toInt_exact st.vm.cu (pkIdx j + 1) (by omega)
    obtain ⟨mu, k', r1, r2⟩ := X64MemBetween.trap_haltRel (β := β) (ir := ir) (plan := plan) (st := st1) (ms := mt) (id := pkAv x.allocTarget.1 st.vm.pc d.paid d.cuConsumedBefore.toNat j)
      (pc := st.vm.pc + pkIdx j)
      (vm' := loadFaultVm ir.cfg { st.vm with cu := st.vm.cu - Int64.ofInt (pkIdx j + 1 : Nat), pc := st.vm.pc + pkIdx j } .b8
        (pkAddr (st.vm.getReg g0.baseReg + sextInt64 (oA.toInt - 8)) (st.vm.getReg g1.baseReg + sextInt64 oB.toInt) j)) h X.abi X.room X.img (tS (j + 1) hj) ⟨_, 8, faultKindLoadAv, rfl, (Walk.refl 0 _).tasks⟩ (by unfold pkRefund; omega) (by decide)
      (by omega) rfl rfl v3 (by show _ < (st.vm.cu - Int64.ofInt ((pkIdx j + 1 : Nat) : Int)).toInt - β ∧ (st.vm.cu - Int64.ofInt ((pkIdx j + 1 : Nat) : Int)).toInt - β < _; rw [ecu]; exact ⟨by omega, by omega⟩) hb1 (by have := q2.host; rw [eimg] at this; exact this) hI1
    have run := q1.trans (X64Arch.stepN_oracle_of_machine arch H m.2 r1)
    have l : Local (ir.getSlot st.vm.pc) := by rw [hop']; exact pubkey_local
    have told := r2
    have hk1 : 1 ≤ k + k' := by split at r2 <;> exact live_steps X.abi X.room hL0 run r2
    refine .inr (.halts 0 _ st .accessViolation (loadFaultVm ir.cfg { st.vm with cu := st.vm.cu - Int64.ofInt (pkIdx j + 1 : Nat), pc := st.vm.pc + pkIdx j } .b8
        (pkAddr (st.vm.getReg g0.baseReg + sextInt64 (oA.toInt - 8)) (st.vm.getReg g1.baseReg + sextInt64 oB.toInt) j)) _ (mu, m.2) (.refl _)
      ⟨hlt, hcold, l.2.1⟩ ?_ (.refl _ _) (by decide) (by decide) hk1 run rfl ?_)
    rotate_left 1
    · unfold X64ColdSim.Told
      split at told <;> rename_i hs
      · rw [ite_eq_left hs]; exact told
      · rw [ite_eq_right hs]; exact haltRel_of_regs told rfl rfl rfl
    · rcases hst with ⟨hst, -⟩ | ⟨short, hst⟩
      · exact .now hst
      · exact .span _ _ hst

/-! ## The slice -/

/-- A positive guest path and a native run can continue at the slice end
    with the certificates restored. The alternative is a general block exit
    through `Out`. Neither case promises equality of the full guest register file. -/
theorem ride_pubkey (X : Setting arch a ir plan fast H) {E : Nat → VmState → Int → PackedIrState → State → Prop} {i : Nat} (hi : i < plan.blocks.size)
    {vm0 vmE : VmState} {β : Int}
    {st : PackedIrState} {m : X64Arch.MachineState × HostSide} {s e : EmitState} {sl : MachSlice} {g0 g1 : WindowGuardPlan}
    (h : PubkeyOk ir plan i fast sl g0 g1) (hw0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s)
    (hr : Rest ir plan fast i (guardOut ir plan i s sl g0 (some g1)) sl.endPc.toNat
      (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat) e)
    (ht : (hot ir (drvInp plan) (i + 1)).1 = blockFinish ir plan i e)
    (hd : Strides ir ((drvInp plan).block i).startPc.toNat sl.startPc.toNat) (G : Guest ir plan fast sys vm0 vmE st m.2)
    (hm : Roomy β (((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat) st)
    (C : Cur arch a ir plan fast vmE (offAt ir plan s) ((meterAt ir plan i).paid - sl.cuConsumedBefore.toNat + β)
      (((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat) sl.startPc.toNat st m.1.1) (hK : Certified arch a ir plan vmE st m.1.1) :
    Rode arch a ir plan fast E H i vm0 vmE β (guardOut ir plan i s sl g0 (some g1)) sl.startPc.toNat sl.endPc.toNat
      (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat) st m := by
  have hF := X.cov.fits
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  obtain ⟨u1, u2, -⟩ := hm
  obtain ⟨-, -, hc27⟩ := X.cost_eq hi
  obtain ⟨hs1, hs2, -⟩ := X.small hi
  have hp29 : (meterAt ir plan i).paid.natAbs < 2 ^ 29 := by
    show ((meterAt ir plan i).charge - (meterAt ir plan i).phi).natAbs < 2 ^ 29; omega
  have hend := X.block_end hi
  have hstop := h.stop
  have hlast := h.last
  obtain ⟨r2, r3, a0, a1, hop, ⟨ws, t, oA, dA, hA, eA⟩, ⟨ws', t', oB, dB, hB, eB⟩, sA, sB⟩ := h.op
  have hsum : blockCuSum ir sl.startPc.toNat sl.endPc.toNat = 16 := by
    rw [blockCuSum_of_lt ir (by omega), hop, blockCuSum_of_ge ir (by rw [hstop]; exact Nat.le_refl _)]; rfl
  have hall := (hr.done (Nat.le_of_eq hlast.symm)).2.2
  rw [hsum] at hall hr ⊢
  have A := after_of_rest hr (hw0.trans (walk_guardOut hw0 sl g0 (some g1))) ht
  have P := placed_edge X hi hw0 A
  have I := X.image
  have eimg := image_eq ir plan
  have m0 : g0 ∈ guardPair g0 (some g1) := List.mem_cons_self
  have m1 : g1 ∈ guardPair g0 (some g1) := List.mem_cons_of_mem _ List.mem_cons_self
  have GS := (placed_block hF X.starts hi').good_at hw0 ((walk_guardOut hw0 sl g0 (some g1)).trans A.walk)
  have GP := guard_place hF X.starts hi' hw0 GS A
  have eO : offAt ir plan (guardOut ir plan i s sl g0 (some g1)) = offAt ir plan (edgePart ir plan i s sl g0 (some g1)) := by
    unfold offAt guardOut; rw [pushColdDeopt_cb, markTargetHere_cb]
  unfold Rode
  rw [eO]
  have hpc := C.pc
  have hop' := hop
  have hA' := hA
  have hB' := hB
  have hd' := hd
  rw [← hpc] at hop' hA' hB' hd'
  have hq : ((drvInp plan).block i).endPc.toNat = st.vm.pc + 16 := by omega
  have hfund := C.fund
  have hle : st.vm.pc + 16 ≤ ir.numSlots := by omega
  have n0 : ((drvInp plan).block i).blockMaxCu.toNat - (sl.cuConsumedBefore.toNat + 16) = 0 := by omega
  -- behind the comparison, not taken
  have falls : ∀ {st' : PackedIrState} {mt : X64Arch.MachineState × HostSide} {k : Nat}, Took ir sys 16 st st' → StepN (arch.oracleMachine H) k m mt →
      mt.2 = m.2 → Guest ir plan fast sys vm0 vmE st' m.2 → st'.vm.pc = st.vm.pc + 16 → st'.coldMidBlock = false → 0 ≤ st'.vm.cu.toInt →
      LiveIn arch a ir plan vmE (offAt ir plan (edgePart ir plan i s sl g0 (some g1))) st' ((meterAt ir plan i).paid - (sl.cuConsumedBefore.toNat + 16 : Nat) + β) mt.1.1 →
      Rode arch a ir plan fast E H i vm0 vmE β (edgePart ir plan i s sl g0 (some g1)) sl.startPc.toNat sl.endPc.toNat (sl.cuConsumedBefore.toNat + 16) st m :=
      fun {st' mt k} T run hg G' hp hc h0 hL => by
    have hp' : st'.vm.pc = sl.endPc.toNat := by omega
    have l : Local (ir.getSlot st.vm.pc) := by rw [hop']; exact pubkey_local
    refine .inl ⟨0 + 16, st', k, mt, by omega, .step ⟨by omega, C.cold, l.2.1⟩ l T (.refl _), run, by rw [hg]; exact G', ?_, .none hL (by rw [hp']; exact h.certs), fun hV => ?_⟩
    · rw [n0]
      exact ⟨hp', hc, h0, hL.1, hL.2.1, hL.2.2, fun hq => G'.framePos X hL hq⟩
    · have hV' := X64MemCall.valsHold_step hd' C.cold C.rel.1.2.1 (hpc.symm ▸ hV) T (by rw [hp, hop']; rfl)
      rwa [hp'] at hV'
  refine ride_head X hi h.toHeadOk hw0 hr ht C hK (fun {k mt HL} run hin => ?_) fun {k mt HL} run hin hH _ => ?_
  · -- a check failed for good
    obtain ⟨l1, l2, hl⟩ := List.append_of_mem (Array.mem_toList_iff.mpr GP.queued)
    have estop : (replayOf ir plan i s sl (some g1)).endPc.toNat = sl.startPc.toNat + 16 := by
      rw [← hstop]; exact toUInt32_toNat_of_lt (by show sl.endPc.toNat < _; have := X.cov.wf.numSlots_lt; omega)
    obtain ⟨hI, hR, hA0⟩ := hin
    rcases pubkey_slow X (i := i) (vm0 := vm0) (d := replayOf ir plan i s sl (some g1)) (m := (mt, m.2)) hl estop hop hA hB eA eB sA sB (h.base g0 m0) (h.base g1 m1)
      h.bare rfl (by show sl.cuConsumedBefore.toNat ≤ _; omega) hp29 (by show (meterAt ir plan i).paid - (sl.cuConsumedBefore.toNat : Int) - 16 = _; omega)
      h.repair hpc C.cold hd' hq hle G (β := β) (by omega) ⟨by omega, u2⟩ ⟨hR, hA0, HL, hI⟩ with ⟨st', mu, k', T, run', hg, G', hp, hc, h0, hL⟩ | hm
    · exact falls T (run.trans run') hg G' hp hc h0 (by
        rw [← GP.rejoin, show (meterAt ir plan i).paid - ((sl.cuConsumedBefore.toNat + 16 : Nat) : Int) + β = owed (replayOf ir plan i s sl (some g1)) + β - 16 by
          show _ = (meterAt ir plan i).paid - (sl.cuConsumedBefore.toNat : Int) + β - 16; omega]
        exact hL)
    · exact .inr (Out.before (.refl _) run rfl hm)
  · -- both windows are good
    obtain ⟨hI, hR, hA0⟩ := hin
    have eB0 : edgePart ir plan i s sl g0 (some g1) = emitX64Op ir (hotPlan (drvInp plan)) (guardsPart ir plan i s sl g0 (some g1)) st.vm.pc
        (.macroOp .pubkeyEqBranch 16 0 0 g0.winSlot g1.winSlot r2 r3 a0 a1) (meterAt ir plan i).paid sl.cuConsumedBefore.toNat
        (spillsOf ir plan i sl g0 (some g1)).1 (spillsOf ir plan i sl g0 (some g1)).2 false := by
      unfold edgePart bodyPart
      rw [h.route, h.body]
      show emitX64SliceBody ir _ (guardsPart ir plan i s sl g0 (some g1)) sl.startPc.toNat sl.endPc.toNat _ _ _ _ _ _ = _
      rw [emitX64SliceBody_eq, go_succ ir _ _ _ _ _ _ (show sl.startPc.toNat < sl.endPc.toNat by omega), go_done ir _ _ _ _ _ _ (by
        show sl.endPc.toNat ≤ _
        rw [opSlotAdvance_eq_slotSpan, hop, hstop]; exact Nat.le_refl _)]
      show sliceOp ir ⟨_, sl.endPc.toNat, _, _, _, _, _, none⟩ _ _ _ _ = _
      rw [sliceOp_macro (show sl.startPc.toNat < sl.endPc.toNat by omega) hop, hpc]
    have wq : Walk (fixedIds ir (drvInp plan)) s (guardsPart ir plan i s sl g0 (some g1)) := inferInstance
    have wE : Walk (fixedIds ir (drvInp plan)) (guardsPart ir plan i s sl g0 (some g1)) (edgePart ir plan i s sl g0 (some g1)) :=
      (walk_bodyPart hw0 sl g0 (some g1)).trans (walk_edgePart s sl g0 (some g1))
    have hlt : st.vm.pc < ir.numSlots := by omega
    have hcu0 : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
    have none_ : ∀ {ws : UInt8} {wf : WinFact}, WinExpectHolds st ws (.exact wf) := fun lw hw => by rw [G.cacheless.getWin h.bare] at hw; cases hw
    have hTq : (guardsPart ir plan i s sl g0 (some g1)).toEmitTasks.targets = drvTargets ir (drvInp plan) := (hw0.trans wq).targets.trans P.targets
    have ext := P.ext_at ((hw0.trans wq).trans wE) (.refl _ _)
    have ins := P.inside _ ((hw0.trans wq).trans wE) (.refl _ _)
    have tg := P.target (hw0.trans wq) wE (pkTarget st.vm.pc 16 a1)
    rw [eB0] at ext ins falls ⊢
    obtain ⟨tkn, st', mu, k', q1, q2, q3, -, q5, q6, q7, q8, q9⟩ := sim_pubkey (a := arch) (env := oracleEnv a) (L := a.site vmE (x64FrameBias ir plan.cfg)
      (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (top := entryTop a) (sys := sys) (ms := mt) (tid := (mkFixedTargets ir.numSlots).pcTable)
      (plan := hotPlan (drvInp plan)) (tk := (guardsPart ir plan i s sl g0 (some g1)).toEmitTasks) (b := (guardsPart ir plan i s sl g0 (some g1)).cb)
      (wfA := ⟨g0.baseReg, g0.minOff, g0.span, g0.writable⟩) (wfB := ⟨g1.baseReg, g1.minOff, g1.span, g1.writable⟩) (by decide) hop' hA' hB'
      X.cov.wf.noGaps G.valid ⟨none_, (hH g0 m0).ptr⟩ ⟨none_, (hH g1 m1).ptr⟩ eA eB sA sB hI hcu0 hlt C.cold (by show ((16 : Nat) : Int) ≤ _; omega)
      (d := (meterAt ir plan i).paid - (sl.cuConsumedBefore.toNat + 16 : Nat) + β) (by
        show X64Boundary _ _ (_ + ((16 : Nat) : Int))
        rw [show (meterAt ir plan i).paid - ((sl.cuConsumedBefore.toNat + 16 : Nat) : Int) + β + ((16 : Nat) : Int) = (meterAt ir plan i).paid - (sl.cuConsumedBefore.toNat : Int) + β by omega]
        exact hR) (P.good_at (hw0.trans wq) wE).wf I.wf I.buf ext tg ins (by rw [eimg]; exact hA0)
    have T : Took ir sys 16 st st' := by cases tkn <;> exact q1
    have G' : Guest ir plan fast sys vm0 vmE st' m.2 := G.step hcu0 hlt C.cold (by rw [hop']; exact pubkey_local) T
    have run' := run.trans (X64Arch.stepN_oracle_of_machine arch H m.2 q6)
    rw [eimg] at q8
    cases tkn with
    | true =>
      simp only [↓reduceIte] at q2 q7 q8
      rw [hTq, jumpId_eq hF rfl] at q8
      exact .inr (pubkey_goes hd' hq hop' hle (.inl rfl) C.cold T run' G' q2 q5 ⟨by
        rw [show (meterAt ir plan i).paid - (((drvInp plan).block i).blockMaxCu.toNat : Int) + β = (meterAt ir plan i).paid - ((sl.cuConsumedBefore.toNat + 16 : Nat) : Int) + β by omega]
        exact q7, q8, HL, q9.1⟩)
    | false =>
      exact falls (mt := (mu, m.2)) T run' rfl G' q2 q5 (by
        rw [show st'.vm.cu = st.vm.cu - Int64.ofInt ((16 : Nat) : Int) from q3, int64_sub_nat_toInt_exact _ 16 (by omega)]; omega) ⟨q7, q8, HL, q9.1⟩

#trjitt_verify_axioms ride_pubkey
#trjitt_verify_axioms pubkey_slow

end Trjitt.Backend.X64ProgramSim
