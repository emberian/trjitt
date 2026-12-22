import Trjitt.Backend.X64WindowEdgeSim
import Trjitt.Backend.X64ColdSliceGuest

/-!
# A guarded slice inside a block

`ride_guarded`: in front of a guarded slice the host checks the windows. If they are good it runs the slice on their host pointers.
If the inline check of the first window fails, the resolver is asked; if a check fails for good, the shared stepper replays the
slice. Either way the host is behind the slice with the guest behind the slice's operations, or the guest halts in the slice and
the host reports it. `rides`: every window item of a covered program.
-/

namespace Trjitt.Backend.X64ProgramSim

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
open Trjitt.Backend.X64ColdSlice Trjitt.Backend.X64ColdBroke

variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}

/-! ## The guest over a slice -/

/-! ## The first window -/

section First
variable {vmE : VmState} {st : PackedIrState} {n : Nat} {HL : HostLayout}

/-- **The resolver is asked for the first window.** The host is behind the inline check with the window's pointer, or at the label
    of the replay. -/
theorem external_live (X : Setting arch a ir plan fast H) {l1 l2 : List ColdDeoptTask} {d : ColdDeoptTask}
    (hl : (sHot ir (drvInp plan)).coldDeopts.toList = l1 ++ d :: l2) (ho : d.loopOoc = none)
    (hk : coldTakes ir d.startPc.toNat (stopOf ir d) 0 = true) {miss after helper res : UInt32}
    (hx : d.external = some (miss, after, helper)) {g : WindowGuardPlan} {bs : CodeBuf}
    (hP : ExternalBound arch.profile ir.version (oracleEnv a) (compileX64CodeBuf ir plan).1 bs (compileX64CodeBuf ir plan).2
      (mkFixedTargets ir.numSlots).pcTable helper res g)
    (hslot : g.winSlot = 0 ∨ g.winSlot = 1) (h0 : 0 < g.span.toNat) (hafter : InImage ir plan after) {t : PackedIrState}
    {ms : X64Arch.MachineState}
    (hva : ms.1.cpu.gpr.get (winHostReg g.winSlot) = (t.vm.getReg g.baseReg + sextInt64 g.minOff.toInt).toBitVec)
    (hL : Inside arch a ir plan vmE HL t n (finalAt ir plan miss.toNat) ms.1) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN arch.machine k ms mt ∧
      ((Inside arch a ir plan vmE HL t n (finalAt ir plan after.toNat) mt.1 ∧
          WinAt HL t mt.1 (winHostReg g.winSlot) g.baseReg g.minOff.toInt g.span.toNat g.writable) ∨
        Inside arch a ir plan vmE HL t n (finalAt ir plan d.targetId.toNat) mt.1) := by
  have h := X.cov.fits
  have Y := task_laid h X.starts hl ho hk
  obtain ⟨-, L, -, -, -, B, gU, hSd⟩ := compiled_deopt h hl ho
  have L := L _ hx
  have eH : (entrySt ir plan l1 d).cb = externalSite (deoptAt ir plan l1).cb helper after := by
    unfold entrySt deoptHead
    rw [markTargetHere_cb, hx]
    dsimp only
    rw [X64LayoutProofs.withCb_cb, markTargetHere_cb]
    rfl
  have eimg := image_eq ir plan
  have em : finalAt ir plan miss.toNat = x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      (deoptAt ir plan l1).cb.bytes.size := by unfold finalAt; rw [L.offset]
  obtain ⟨hI, h1, h2⟩ := hL
  obtain ⟨k, mt, r1, r2, r3, -, -, r6⟩ := sim_externalMiss (a := arch) (cfg := ir.cfg) (after := after) hslot h0 hI h1
    gU.wf (wf_compiled h) h.bytes (by rw [eimg]; exact X.img) (by rw [← eH]; exact Y.entry.ext) hP hafter.lt (compiled_valid h _ hafter.lt)
    (by rw [eimg]; exact hafter.inside) (by rw [eimg, ← em]; exact h2) hva
  rw [eimg, ← eH, ← Y.label] at r6
  exact ⟨k, mt, r1, r6.imp (fun h => ⟨⟨r2, r3, h.1⟩, h.2⟩) fun h => ⟨r2, r3, h⟩⟩

/-- **Behind the inline check** the window's pointer is copied to its vector register, if the slice asks for it. -/
theorem spill_live (X : Setting arch a ir plan fast H) {s : EmitState} {g : WindowGuardPlan} {w0 w1 : Bool}
    (hslot : g.winSlot = 0 ∨ g.winSlot = 1) (hw : CodeBufFixupsWf (fpMark s g).cb)
    (ext : X64Ext (fpEnd s g (spillOf w0 w1 g)).cb (compileX64CodeBuf ir plan).1) {ms : X64Arch.MachineState}
    (hL : Inside arch a ir plan vmE HL st n (offAt ir plan (fpMark s g)) ms.1)
    (hW : WinAt HL st ms.1 (winHostReg g.winSlot) g.baseReg g.minOff.toInt g.span.toNat g.writable) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN arch.machine k ms mt ∧
      Inside arch a ir plan vmE HL st n (offAt ir plan (fpEnd s g (spillOf w0 w1 g))) mt.1 ∧ Holds HL w0 w1 g st mt.1 := by
  cases hsp : spillOf w0 w1 g with
  | false =>
    refine ⟨0, ms, .zero _, ?_, hW, fun h => by rw [hsp] at h; cases h⟩
    have e : (fpEnd s g false).cb = (fpMark s g).cb := by unfold fpEnd; exact markTargetHere_cb _ _
    unfold offAt; rw [e]; exact hL
  | true =>
    rw [hsp] at ext
    have e : (fpEnd s g true).cb = emitMovqXmmFromGpr (fpMark s g).cb (winSpillXmm g.winSlot) (winHostReg g.winSlot) := by
      unfold fpEnd; simp only [↓reduceIte]; rw [X64LayoutProofs.withCb_cb, markTargetHere_cb]
    rw [e] at ext
    have hm : (winSpillXmm g.winSlot).toNat < 16 := by rcases hslot with h | h <;> rw [h] <;> decide
    have hme : (⟨(winSpillXmm g.winSlot).toNat, hm⟩ : Fin 16) = mirror g.winSlot := by
      apply Fin.ext; rcases hslot with h | h <;> simp only [h] <;> rfl
    have hbs : (emitMovqXmmFromGpr (fpMark s g).cb (winSpillXmm g.winSlot) (winHostReg g.winSlot)).bytes =
        CodeBuf.pushBytes (fpMark s g).cb.bytes ((movqXmmFromGprBytes (mirror g.winSlot) (winHostReg g.winSlot)).map byteToU8) := by
      rw [← hme]; exact emitMovqXmmFromGpr_bytes _ _ _ hm
    obtain ⟨hI, hR, hA⟩ := hL
    obtain ⟨hb, ho⟩ := X64RunKit.lay_bytes (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable hw
      (wf_compiled X.cov.fits) hbs rfl ext
    rw [image_eq] at hb
    have hp := hI.inv.proc
    have his := X64StoreFault.Is.of_state hR.1.1 hp.ac hp.shstk
    rw [hA.1] at his
    obtain ⟨m2, s2, h2⟩ := arch.of_execSteps (X64StoreFault.K.movqXmmFromGpr his _ _ _
      (zellic_bytesAt_of_x64BytesAt_enc hA.2 hb) rfl) ms.2
    refine ⟨1, m2, s2, ⟨hI.sameMem h2.mem h2.pkru (by rw [h2.gpr]) (by rw [h2.gpr]) h2.ac (h2.df.trans hI.df) h2.shstk rfl rfl rfl,
      ⟨⟨h2.tf, hR.1.2.1, fun i => by rw [h2.gpr]; exact hR.1.2.2 i⟩, by rw [h2.gpr]; exact hR.2⟩, ⟨?_, ?_⟩⟩,
      hW.keep (by rw [h2.gpr]) rfl (extMemLayoutEq_refl _), fun _ => ?_⟩
    · unfold offAt; rw [h2.rip, e, ho]; rfl
    · exact loadedX64_of_same_mem_pkru hA.2 h2.mem h2.pkru
    · rw [h2.gpr]; unfold xmmLo; rw [h2.vec]; exact (X64StoreFault.vecSetXmmLo_self _ _ _).symm

end First

/-! ## The slice -/

theorem fpEnd_cb (s : EmitState) (g : WindowGuardPlan) (spill : Bool) : (fpEnd s g spill).cb = probeBuf s.cb g spill (fpMiss s) := by
  have e : (fpStub s g).1.cb = s.cb := by
    rw [X64DriverWalk.stubFor_cb, X64DriverWalk.allocTarget_cb, X64DriverWalk.allocTarget_cb]
  unfold fpEnd fpMark probeBuf
  cases spill <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    simp only [X64LayoutProofs.withCb_cb, markTargetHere_cb, e]

theorem known_of_unit {op : IrOpView} (h : ColdOp.unitSlot op = true) : X64ColdSlice.Known op = true := by
  unfold X64ColdSlice.Known; split
  · rfl
  · exact h

/-- The guest halts some steps on, and the host reports it. -/
theorem ends_of_run (X : Setting arch a ir plan fast H) {vmE vm : VmState} {off n k : Nat} {st : PackedIrState}
    {code : ExitCode} {m m' : X64Arch.MachineState × HostSide} (hf : Fated ir sys code vm st)
    (hL : LiveIn arch a ir plan vmE off st n m.1.1) (run : StepN (arch.oracleMachine H) k m m')
    (hh : HaltRel a code vm m'.1.1) : Ends arch a ir H st m := by
  refine ⟨code, vm, hf, k, m', ?_, run, .of_haltRel hh⟩
  cases run with
  | zero => exact absurd hh (live_not_halted X.abi X.room hL)
  | succ _ _ => omega

/-- **A guarded slice.** -/
theorem ride_guarded (X : Setting arch a ir plan fast H) (hbroke : ∀ i, i < plan.blocks.size → Broke arch a ir plan fast H i) {i : Nat}
    (hi : i < plan.blocks.size) (hh : HeldMoves arch a ir plan fast H (i + 1)) {vm0 vmE : VmState}
    {st : PackedIrState} {m : X64Arch.MachineState × HostSide} {s e : EmitState} {sl : MachSlice} {gs : List WindowGuardPlan}
    (h : GuardOk ir plan i fast sl gs) (hE : sl.endPc.toNat ≤ ((drvInp plan).block i).endPc.toNat)
    (hw0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s)
    (hr : Rest ir plan fast i (emitSl ir plan i s sl) sl.endPc.toNat
      (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat) e)
    (ht : (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e)
    (hd : Strides ir ((drvInp plan).block i).startPc.toNat sl.startPc.toNat) (G : Guest ir plan fast sys vm0 vmE st m.2)
    (C : Cur arch a ir plan fast vmE (offAt ir plan s) (((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat)
      sl.startPc.toNat st m.1.1) :
    (∃ (c : Nat) (st' : PackedIrState) (k : Nat) (m' : X64Arch.MachineState × HostSide), Goes ir sys c st st' ∧
      StepN (arch.oracleMachine H) k m m' ∧ Guest ir plan fast sys vm0 vmE st' m'.2 ∧
      Cur arch a ir plan fast vmE (offAt ir plan (emitSl ir plan i s sl)) (((drvInp plan).block i).blockMaxCu.toNat -
        (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat)) sl.endPc.toNat st' m'.1.1) ∨
    Moves arch a ir plan fast H vm0 st m := by
  have hF := X.cov.fits
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  obtain ⟨-, -, -, -, -, -, hb⟩ := X.layout hi
  have hend := X.block_end hi
  have hcle := hr.cu_le
  obtain ⟨g0, g1, w0, w1, hgs, hne, hscan, -, hem⟩ := guard_parts h
  have m0 : g0 ∈ gs := by rw [hgs]; exact List.mem_cons_self
  have hs0 := h.slot g0 m0
  obtain ⟨sp0, sp1⟩ := h.span g0 m0
  have wsT : Walk (fixedIds ir (drvInp plan)) s (emitSl ir plan i s sl) := walk_emitSl ir plan i hw0 sl
  have A := after_of_rest hr (hw0.trans wsT) ht
  have P := placed_block hF X.starts hi'
  have GS := P.good_at hw0 (wsT.trans A.walk)
  have gT := A.walk.cb
  rw [hem s] at A gT hr ⊢
  have GP := guard_place hF X.starts hi' sp0 sp1 hw0 GS A
  have I := X.image
  rw [pushColdDeopt_cb, markTargetHere_cb] at gT
  -- the emission in front of the body, and the body
  have wA : Walk (fixedIds ir (drvInp plan)) s (armed s) := inferInstance
  have wE : Walk (fixedIds ir (drvInp plan)) s (fpEnd (armed s) g0 (spillOf w0 w1 g0)) := inferInstance
  have wM : Walk (fixedIds ir (drvInp plan)) s (fpMark (armed s) g0) := inferInstance
  let q := secondOut (fpEnd (armed s) g0 (spillOf w0 w1 g0)) g1 w0 w1 s.allocTarget.2
  have wEq : Walk (fixedIds ir (drvInp plan)) (fpEnd (armed s) g0 (spillOf w0 w1 g0)) q := inferInstance
  have wqB : Walk (fixedIds ir (drvInp plan)) q (edgeOut ir plan i s sl g0 g1 w0 w1) := by
    have wr : Walk (fixedIds ir (drvInp plan)) q (bodyMark q (slBody ir plan i sl)) := walk_bodyMark (hw0.trans (wE.trans wEq)) sl
    refine wr.trans ?_
    unfold edgeOut bodyOut; rw [probesOut_eq sp0 sp1]; infer_instance
  have hSh : Small (hot ir (drvInp plan) (i + 1)).1 := small_hot hF hi'
  have hSB : Small (edgeOut ir plan i s sl g0 g1 w0 w1) := by
    refine ⟨?_, Nat.lt_of_le_of_lt gT.le hSh.2⟩
    have z := A.tidy.size
    have e1 : (((edgeOut ir plan i s sl g0 g1 w0 w1).markTargetHere s.allocTarget.1.allocTarget.2).pushColdDeopt
        (replayOf ir plan i s sl g0 w0 w1)).targetOffs.size = (edgeOut ir plan i s sl g0 g1 w0 w1).targetOffs.size := by
      have := mark_size (edgeOut ir plan i s sl g0 g1 w0 w1) s.allocTarget.1.allocTarget.2
      rcases hq : (edgeOut ir plan i s sl g0 g1 w0 w1).markTargetHere s.allocTarget.1.allocTarget.2 with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
      rw [hq] at this; exact this
    rw [e1] at z
    exact Nat.lt_of_le_of_lt z hSh.1
  have idB : (edgeOut ir plan i s sl g0 g1 w0 w1).targetOffs.size ≤ (hot ir (drvInp plan) (i + 1)).1.targetOffs.size := by
    have z := A.tidy.size
    have := mark_size (edgeOut ir plan i s sl g0 g1 w0 w1) s.allocTarget.1.allocTarget.2
    rcases hq : (edgeOut ir plan i s sl g0 g1 w0 w1).markTargetHere s.allocTarget.1.allocTarget.2 with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    rw [hq] at this z
    rw [← this]; exact z
  have exts : ∀ {b : EmitState}, Walk (fixedIds ir (drvInp plan)) s b → Grew b.cb (edgeOut ir plan i s sl g0 g1 w0 w1).cb →
      Small b → CodeBufFixupsWf b.cb ∧ X64Ext b.cb (compileX64CodeBuf ir plan).1 := fun w g hS =>
    ⟨(w.good hS GS).wf, ext_compiled hF (w.good hS GS).wf ((g.trans gT).trans (grew_hot hF hi'))⟩
  have hSq : Small q := wqB.small hSB
  have hSE := wEq.small hSq
  have hSM : Small (fpMark (armed s) g0) := by
    have t := (inferInstance : Tidy ((fpMark (armed s) g0).markTargetHere (fpAfter (armed s)))
      (((fpMark (armed s) g0).markTargetHere (fpAfter (armed s))).withCb fun b =>
        emitMovqXmmFromGpr b (winSpillXmm g0.winSlot) (winHostReg g0.winSlot)))
    have g : Grew (fpMark (armed s) g0).cb (fpEnd (armed s) g0 (spillOf w0 w1 g0)).cb ∧
        (fpMark (armed s) g0).targetOffs.size ≤ (fpEnd (armed s) g0 (spillOf w0 w1 g0)).targetOffs.size := by
      unfold fpEnd
      split
      · exact ⟨by rw [X64LayoutProofs.withCb_cb, markTargetHere_cb]; infer_instance, by rw [withCb_tasks, mark_size]; exact Nat.le_refl _⟩
      · exact ⟨by rw [markTargetHere_cb]; exact .refl _, by rw [mark_size]; exact Nat.le_refl _⟩
    exact ⟨Nat.lt_of_le_of_lt g.2 hSE.1, Nat.lt_of_le_of_lt g.1.le hSE.2⟩
  have gME : Grew (fpMark (armed s) g0).cb (fpEnd (armed s) g0 (spillOf w0 w1 g0)).cb := by
    unfold fpEnd
    split
    · rw [X64LayoutProofs.withCb_cb, markTargetHere_cb]; infer_instance
    · rw [markTargetHere_cb]; exact .refl _
  obtain ⟨wfE, xE⟩ := exts wE (wEq.cb.trans wqB.cb) hSE
  obtain ⟨wfM, -⟩ := exts wM (gME.trans (wEq.cb.trans wqB.cb)) hSM
  obtain ⟨wfq, xq⟩ := exts (wE.trans wEq) wqB.cb hSq
  obtain ⟨wfB, xB⟩ := exts ((wE.trans wEq).trans wqB) (.refl _) hSB
  have eimg := image_eq ir plan
  have eA : (armed s).cb = s.cb := by rw [X64DriverWalk.allocTarget_cb, X64DriverWalk.allocTarget_cb]
  -- the replay
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem (Array.mem_toList_iff.mpr GP.queued)
  have hstop : stopOf ir (replayOf ir plan i s sl g0 w0 w1) = sl.endPc.toNat := h.linear
  have hk : coldTakes ir sl.startPc.toNat (stopOf ir (replayOf ir plan i s sl g0 w0 w1)) 0 = true := by rw [hstop]; exact h.takesP
  have hpos : 0 < blockCuSum ir sl.startPc.toNat sl.endPc.toNat := by
    rw [blockCuSum_of_lt ir h.lt]; have := maxCu_pos (ir.getSlot sl.startPc.toNat); omega
  have R : Replays ir plan ir.cfg.stackFrameSize (replayOf ir plan i s sl g0 w0 w1) :=
    { ordinary := rfl
      takes := hk
      known := fun q h1 h2 => known_of_unit (h.unit q h1 (by rw [hstop] at h2; exact h2))
      before := by show sl.cuConsumedBefore.toNat ≤ ((drvInp plan).block i).blockMaxCu.toNat; omega
      small := hb
      paid := fun toks hrun => by
        rw [hstop] at hrun
        rw [run_sum hrun h.unit]
        show _ ≤ ((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat
        have : blockCuSum ir (replayOf ir plan i s sl g0 w0 w1).startPc.toNat sl.endPc.toNat =
          blockCuSum ir sl.startPc.toNat sl.endPc.toNat := rfl
        omega
      branch := fun hlt => absurd hlt (by rw [hstop]; exact Nat.lt_irrefl _)
      slots := fun f hf => by
        have e1 : (hintOf ir plan (replayOf ir plan i s sl g0 w0 w1)).repair = [] := h.repair
        rw [e1] at hf; cases hf }
  have hn : ((drvInp plan).block i).blockMaxCu.toNat - (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat) =
      ((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat - blockCuSum ir sl.startPc.toNat sl.endPc.toNat := by omega
  have eO : offAt ir plan (((edgeOut ir plan i s sl g0 g1 w0 w1).markTargetHere s.allocTarget.1.allocTarget.2).pushColdDeopt
      (replayOf ir plan i s sl g0 w0 w1)) = offAt ir plan (edgeOut ir plan i s sl g0 g1 w0 w1) := by
    unfold offAt; rw [pushColdDeopt_cb, markTargetHere_cb]
  rw [eO]
  have hL0 : LiveIn arch a ir plan vmE (offAt ir plan s) st _ m.1.1 := ⟨C.rel, C.at_, C.inv.mem⟩
  -- the guest over the whole slice
  have over : ∀ {st1 : PackedIrState}, GPath ir sys (blockCuSum ir sl.startPc.toNat sl.endPc.toNat) st st1 →
      (∃ c, Goes ir sys c st st1) ∧ Guest ir plan fast sys vm0 vmE st1 m.2 ∧
      st1.vm.cu.toInt = st.vm.cu.toInt - blockCuSum ir sl.startPc.toNat sl.endPc.toNat := fun p => by
    have hfund := C.fund
    refine ⟨?_, Guest.slice X (by omega) h.lands h.ops p _ C.pc (.refl _) (Nat.le_of_lt h.lt) rfl C.cold (by omega) G⟩
    generalize blockCuSum ir sl.startPc.toNat sl.endPc.toNat = N at p hpos
    cases p with
    | refl => omega
    | step t p => exact ⟨_, _, _, t, p⟩
  -- once a check has failed
  have replayed : ∀ {k : Nat} {mt : X64Arch.MachineState} {HL : HostLayout}, StepN (arch.oracleMachine H) k m (mt, m.2) →
      Inside arch a ir plan vmE HL st (((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat)
        (finalAt ir plan s.allocTarget.2.toNat) mt.1 →
      (∃ (c : Nat) (st' : PackedIrState) (k : Nat) (m' : X64Arch.MachineState × HostSide), Goes ir sys c st st' ∧
        StepN (arch.oracleMachine H) k m m' ∧ Guest ir plan fast sys vm0 vmE st' m'.2 ∧
        Cur arch a ir plan fast vmE (offAt ir plan (edgeOut ir plan i s sl g0 g1 w0 w1)) (((drvInp plan).block i).blockMaxCu.toNat -
          (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat)) sl.endPc.toNat st' m'.1.1) ∨
      Moves arch a ir plan fast H vm0 st m := fun {k mt HL} run hin => by
    obtain ⟨hI, hR, hA⟩ := hin
    have r := slice_steps (H := H) hF X.serves X.cfg_eq X.cov.wf.noGaps X.cov.wf.toPackedIrWf X.cov.wf.operands X.starts X.abi X.img hl R
      hstop h.unit (t := st) C.pc C.cold (.inr G.valid) C.fund (fun hne => absurd h.repair hne) ⟨hR, hA, HL, hI⟩
    obtain ⟨k', mt', run', r, eg⟩ := r m.2 mt.2
    have run2 := run.trans run'
    rcases r with ⟨t1, p, p1, p2, -, ⟨q1, -⟩⟩ | ⟨code, vm, hf, hh⟩
    · left
      obtain ⟨⟨c, go⟩, G', hcu⟩ := over p
      have q1 : LiveIn arch a ir plan vmE (offAt ir plan (edgeOut ir plan i s sl g0 g1 w0 w1)) t1
          (((drvInp plan).block i).blockMaxCu.toNat - (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat)) mt'.1.1 := by
        rw [hn, ← GP.rejoin]; exact q1
      refine ⟨c, t1, _, mt', go, run2, by rw [eg]; exact G', p1, p2, ?_, q1.1, q1.2.1, q1.2.2, fun hq => G'.framePos X q1 (.inl hq)⟩
      have := C.fund; rw [hcu]; omega
    · exact .inr (.inr (ends_of_run X hf hL0 run2 hh))
  -- once the windows are held
  have ran : ∀ {k : Nat} {mt : X64Arch.MachineState} {HL : HostLayout}, StepN (arch.oracleMachine H) k m (mt, m.2) →
      Inside arch a ir plan vmE HL st (((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat) (offAt ir plan q) mt.1 →
      (∀ g ∈ gs, Holds HL w0 w1 g st mt.1) →
      (∃ (c : Nat) (st' : PackedIrState) (k : Nat) (m' : X64Arch.MachineState × HostSide), Goes ir sys c st st' ∧
        StepN (arch.oracleMachine H) k m m' ∧ Guest ir plan fast sys vm0 vmE st' m'.2 ∧
        Cur arch a ir plan fast vmE (offAt ir plan (edgeOut ir plan i s sl g0 g1 w0 w1)) (((drvInp plan).block i).blockMaxCu.toNat -
          (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat)) sl.endPc.toNat st' m'.1.1) ∨
      Moves arch a ir plan fast H vm0 st m := fun {k mt HL} run hin hH => by
    rcases guarded_tail X hbroke hi hh (m := (mt, m.2)) h hE hw0 (by rw [hem s]; exact hr) ht hd hgs hscan (hem s) G C.pc C.cold C.fund hin hH with
      ⟨c, st', k', m', t1, t2, r⟩ | hm
    · exact .inl ⟨c, st', _, m', t1, run.trans t2, r⟩
    · exact .inr (hm.trans run)
  -- the first window
  obtain ⟨HL, hM⟩ := C.inv.mem
  obtain ⟨k1, mt1, r1, r2, r3, -, -, -, r7⟩ := sim_firstProbe (a := arch) (miss := fpMiss (armed s)) (spill := spillOf w0 w1 g0) (b := s.cb)
    hs0 (h.base g0 m0) sp0 sp1 hM C.rel GS.wf I.wf (by rw [← eA, ← fpEnd_cb]; exact xE) GP.miss.lt GP.miss.le I.buf
    (by rw [eimg]; exact GP.miss.inside) (by rw [eimg]; exact C.at_)
  rw [eimg, ← eA, ← fpEnd_cb] at r7
  have run1 := X64Arch.stepN_oracle_of_machine arch H m.2 r1
  -- behind the first window: the second one, or the body
  have next : ∀ {k : Nat} {mt : X64Arch.MachineState}, StepN (arch.oracleMachine H) k m (mt, m.2) →
      Inside arch a ir plan vmE HL st (((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat)
        (offAt ir plan (fpEnd (armed s) g0 (spillOf w0 w1 g0))) mt.1 → Holds HL w0 w1 g0 st mt.1 →
      (∃ (c : Nat) (st' : PackedIrState) (k : Nat) (m' : X64Arch.MachineState × HostSide), Goes ir sys c st st' ∧
        StepN (arch.oracleMachine H) k m m' ∧ Guest ir plan fast sys vm0 vmE st' m'.2 ∧
        Cur arch a ir plan fast vmE (offAt ir plan (edgeOut ir plan i s sl g0 g1 w0 w1)) (((drvInp plan).block i).blockMaxCu.toNat -
          (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat)) sl.endPc.toNat st' m'.1.1) ∨
      Moves arch a ir plan fast H vm0 st m := fun {k mt} run hin hH => by
    cases hg1 : g1 with
    | none =>
      subst hg1
      exact ran run hin (fun g hg => by rw [hgs] at hg; rw [List.mem_singleton.mp hg]; exact hH)
    | some g =>
      subst hg1
      have mg : g ∈ gs := by rw [hgs]; exact List.mem_cons_of_mem _ List.mem_cons_self
      have hsg := h.slot g mg
      have hdiff := hne g rfl
      obtain ⟨f1, f2⟩ := GP.probe g rfl
      obtain ⟨bs, ms', hbs, hB⟩ := compiled_probe hF arch.profile (env := oracleEnv a)
        (resolver_ok hF arch.profile (env := oracleEnv a) X.img f2) f1
      obtain ⟨hI, hR, hA⟩ := hin
      have eq' : q.cb = probeSiteBuf (fpEnd (armed s) g0 (spillOf w0 w1 g0)).cb g (spillOf w0 w1 g)
          ((fpEnd (armed s) g0 (spillOf w0 w1 g0)).stubFor (.window g.winSlot g.writable g.span)).2 s.allocTarget.2 := emitProbeSite_cb _ _ _ _
      obtain ⟨k2, mt2, u1, u2, u3, u4, u5, u6⟩ := sim_probeSite (a := arch) (cfg := ir.cfg) hsg (h.base g mg) (h.span g mg).1 hI hR wfE I.wf
        I.buf I.len (by rw [← eq']; exact xq) hB GP.dt.lt GP.dt.le (by rw [eimg]; exact GP.dt.inside) (by rw [eimg]; exact hA)
      rw [eimg, ← eq'] at u6
      have run2 := run.trans (X64Arch.stepN_oracle_of_machine arch H m.2 u1)
      rcases u6 with ⟨v1, v2, v3⟩ | v1
      · refine ran run2 ⟨u2, u3, v1⟩ (fun x hx => ?_)
        rw [hgs] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · have kr : mt2.1.cpu.gpr.get (winHostReg x.winSlot) = mt.1.cpu.gpr.get (winHostReg x.winSlot) := u4 _ (by
            rcases hs0 with e1 | e1 <;> rcases hsg with e2 | e2 <;> (try exact absurd (e1.trans e2.symm) hdiff) <;> rw [e1, e2] <;> decide)
          have kx : xmmLo mt2.1 (mirror x.winSlot) = xmmLo mt.1 (mirror x.winSlot) := u5 _ (fun _ => by
            rcases hs0 with e1 | e1 <;> rcases hsg with e2 | e2 <;> (try exact absurd (e1.trans e2.symm) hdiff) <;> rw [e1, e2] <;> decide)
          exact ⟨hH.ptr.keep kr rfl (extMemLayoutEq_refl _), fun hq => by rw [kr, kx]; exact hH.home hq⟩
        · rw [Option.toList_some, List.mem_singleton] at hx
          subst hx
          exact ⟨v2, v3⟩
      · exact replayed run2 ⟨u2, u3, v1⟩
  rcases r7 with ⟨v1, v2, v3⟩ | ⟨v1, v2⟩
  · exact next run1 ⟨r2, r3, v1⟩ ⟨v2, v3⟩
  · obtain ⟨bs, hbs, hB⟩ := compiled_external hF arch.profile (env := oracleEnv a)
      (resolver_ok hF arch.profile (env := oracleEnv a) X.img GP.flag) GP.stub
    have hx : (replayOf ir plan i s sl g0 w0 w1).external = some (fpMiss (armed s), fpAfter (armed s), (fpStub (armed s) g0).2) := by
      unfold replayOf; rw [GP.first]
    obtain ⟨k2, mt2, u1, u2⟩ := external_live X hl rfl hk hx hB hs0 sp0 GP.after.1 v2 ⟨r2, r3, v1⟩
    have run2 := run1.trans (X64Arch.stepN_oracle_of_machine arch H m.2 u1)
    rcases u2 with ⟨u2, u3⟩ | u2
    · rw [GP.after.2] at u2
      obtain ⟨k3, mt3, x1, x2, x3⟩ := spill_live X hs0 wfM xE u2 u3
      exact next (run2.trans (X64Arch.stepN_oracle_of_machine arch H m.2 x1)) x2 x3
    · exact replayed run2 u2

/-- **A block entered behind its checks**, given the blocks behind it. -/
theorem held_step (X : Setting arch a ir plan fast H) (hbroke : ∀ i, i < plan.blocks.size → Broke arch a ir plan fast H i) {i : Nat}
    (hh : HeldMoves arch a ir plan fast H (i + 1)) : HeldMoves arch a ir plan fast H i := by
  intro vm0 vmE HL st m id hi hid hne hkind hlight G hpc hcold hfund hin hW
  have hF := X.cov.fits
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  obtain ⟨eS, eE, eC⟩ := X.start_eq hi
  obtain ⟨c0, -, j, -, hoj⟩ := X.cost_pos hi
  rw [eC] at c0
  have hn := X.block_end hi
  rcases (X.cov.blocks i hi).body with ⟨hp, -⟩ | ⟨-, hl⟩
  · rw [hne] at hp; cases hp
  generalize hL : ((drvInp plan).block i).slices.toList = l at hl
  generalize hP : ((drvInp plan).block i).startPc.toNat = p at hl
  generalize hC : 0 = cu at hl
  cases hl with
  | nil => have := (X.bounds hi).lt; rw [eS, eE, hP] at this; exact absurd this (Nat.lt_irrefl _)
  | cons sl l hs hlt hE hstr hr =>
    have hsl : sl.startPc = ((drvInp plan).block i).startPc := UInt32.toNat_inj.mp hP.symm
    have hk : slKind ir plan i sl = kindAt ir (drvInp plan) i := by unfold slKind; rw [hsl, beq_self_eq_true, ite_eq_left rfl]
    have hb : slBody ir plan i sl = some id := by unfold slBody; rw [hsl, beq_self_eq_true, ite_eq_left rfl]; exact hid
    have h0 : ((drvInp plan).block i).slices[0]! = sl := by
      have : ((drvInp plan).block i).slices.toList[0]? = some sl := by rw [hL]; rfl
      rw [Array.getElem?_toList] at this
      rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, this]; rfl
    rw [h0] at hlight
    cases hs with
    | plain hk' => exact absurd (hk.symm.trans hk') hkind
    | lone g h => rw [h.body] at hb; cases hb
    | guarded gs h =>
      have hgs' : guardsOf (kindAt ir (drvInp plan) i) = gs := by
        rcases h.kind with ⟨g, e, rfl⟩ | ⟨g, g', e, rfl, -⟩ <;> (rw [← hk, e]; rfl)
      rw [hgs'] at hW hlight
      -- the emission of the block
      have wD : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) (blockDebit ir plan i (oocId ir (drvInp plan) j)) := inferInstance
      have hall : SlicesOk ir plan i fast (SlotOk fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)))
          ((drvInp plan).block i).slices.toList ((drvInp plan).block i).startPc.toNat 0 := by
        rw [hL, hP, hC]; exact .cons sl l (.guarded gs h) hlt hE hstr hr
      obtain ⟨-, ht⟩ := block_chain hn (fun _ => slotFrag_emitted (fast := fast) (F := ir.cfg.stackFrameSize) rfl)
        (fun _ _ h => SlotOk.meta h) hoj (X.cov.blocks i hi).loop hne c0 hall
      rw [hL, List.foldl_cons] at ht
      have hrest := slices_chain hn (fun _ => slotFrag_emitted (fast := fast) (F := ir.cfg.stackFrameSize) rfl) (fun _ _ h => SlotOk.meta h) hr
        (emitSl ir plan i (blockDebit ir plan i (oocId ir (drvInp plan) j)) sl)
      obtain ⟨g0, g1, w0, w1, hgs, -, hscan, hspill, hem⟩ := guard_parts h
      obtain ⟨sp0, sp1⟩ := h.span g0 (by rw [hgs]; exact List.mem_cons_self)
      have LB := body_lands hF X.starts hi' hid hsl hrest (by rw [hP]; exact hlt) ht sp0 sp1 (hem _)
      rw [LB, show ((drvInp plan).block i).blockMaxCu.toNat = ((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat by omega] at hin
      have hd : Strides ir ((drvInp plan).block i).startPc.toNat sl.startPc.toNat := by rw [hP]; exact .refl _
      rcases guarded_tail X hbroke hi hh h hE wD hrest ht hd hgs hscan (hem _) G (hpc.trans hP) hcold (by omega) hin
        (fun g hg => ⟨hW g hg, fun hq => by rw [hspill g hg, hlight g hg] at hq; cases hq⟩) with ⟨c, st', k, m', t1, t2, G', C'⟩ | hm
      · refine item_moves X hi (.guarded _ sl gs h) wD hE hrest ht hd t1 t2 G' ?_
        rw [hem]; unfold offAt at C' ⊢; rw [pushColdDeopt_cb, markTargetHere_cb]; exact C'
      · exact hm

/-- **Every block a window check is handed to.** -/
theorem held_all (X : Setting arch a ir plan fast H) (hbroke : ∀ i, i < plan.blocks.size → Broke arch a ir plan fast H i) :
    ∀ i, HeldMoves arch a ir plan fast H i := by
  have key : ∀ d i, plan.blocks.size ≤ i + d → HeldMoves arch a ir plan fast H i := by
    intro d
    induction d with
    | zero => intro i hd vm0 vmE HL st m id hi; omega
    | succ d ih => intro i hd; exact held_step X hbroke (ih (i + 1) (by omega))
  exact fun i => key plan.blocks.size i (by omega)

/-- **Every window item of a covered program is simulated.** -/
theorem rides (X : Setting arch a ir plan fast H) (hbroke : ∀ i, i < plan.blocks.size → Broke arch a ir plan fast H i) {i : Nat}
    (hi : i < plan.blocks.size) : Rides arch a ir plan fast H i := by
  intro vm0 vmE st m s s' e pc cu pc' cu' hit hE w0 hr ht hd G C
  cases hit with
  | lone sl g h => exact ride_lone X hi h hE w0 hr ht G C
  | guarded sl gs h => exact ride_guarded X hbroke hi (held_all X hbroke (i + 1)) h hE w0 hr ht hd G C

/-- The same in every placement a syscall can leave. -/
theorem ridesAll (X : Setting arch a ir plan fast H) (hbroke : Brokes arch a ir plan fast H) : RidesAll arch a ir plan fast H :=
  ⟨fun _ hi => rides X hbroke.1 hi, fun L hL _ hi => rides (X.moved L hL) (hbroke.2 L hL) hi⟩

#trjitt_verify_axioms held_all
#trjitt_verify_axioms ride_guarded
#trjitt_verify_axioms ridesAll

#trjitt_verify_axioms external_live
#trjitt_verify_axioms spill_live

end Trjitt.Backend.X64ProgramSim
