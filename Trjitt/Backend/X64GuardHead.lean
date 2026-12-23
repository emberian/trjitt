import Trjitt.Backend.X64WindowEdgeSim

/-!
# The guards of a slice on the host

`ride_head`: in front of a guarded slice the host checks the windows, or takes their pointers back from vector registers. If the inline check
of the first window fails, the resolver is asked. What follows, behind the guards or at the label of the replay, is up to the slice.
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
open Trjitt.Backend.X64OpSimMem (MemInv FramePos WinAt frame_access)
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64RunSlots
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64EntryLive Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64ReturnSites Trjitt.Backend.PlanFlow Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.X64OpSimWinGuard Trjitt.Backend.X64WinProbeSite
open Trjitt.Backend.X64ColdSlice Trjitt.Backend.X64ColdBroke

variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}

/-- **The guards of a slice.** The host checks the windows, or takes their pointers back from vector registers, and copies what the slice
    keeps. It is behind the guards with every window held, or a check has failed for good and it is at the label of the replay. -/
theorem ride_head (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) {vmE : VmState}
    {st : PackedIrState} {m : X64Arch.MachineState × HostSide} {s e : EmitState} {sl : MachSlice} {g0 : WindowGuardPlan} {g1 : Option WindowGuardPlan}
    (h : HeadOk ir plan i sl g0 g1) (hw0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s) {pcE cuE : Nat}
    (hr : Rest ir plan fast i (guardOut ir plan i s sl g0 g1) pcE cuE e) (ht : (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e)
    (C : Cur arch a ir plan fast vmE (offAt ir plan s) (((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat)
      sl.startPc.toNat st m.1.1) (hK : Certified arch a ir plan vmE st m.1.1) {Goal : Prop}
    (miss : ∀ {k : Nat} {mt : X64Arch.MachineState} {HL : HostLayout}, StepN (arch.oracleMachine H) k m (mt, m.2) →
      Inside arch a ir plan vmE HL st (((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat)
        (finalAt ir plan s.allocTarget.2.toNat) mt.1 → Goal)
    (hit : ∀ {k : Nat} {mt : X64Arch.MachineState} {HL : HostLayout}, StepN (arch.oracleMachine H) k m (mt, m.2) →
      Inside arch a ir plan vmE HL st (((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat)
        (offAt ir plan (guardsPart ir plan i s sl g0 g1)) mt.1 →
      (∀ g ∈ guardPair g0 g1, Holds HL (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 g st mt.1) →
      AllHold ir.cfg HL (innerCerts ir plan sl (guardPair g0 g1) sl.startPc.toNat) st mt.1 → Goal) : Goal := by
  have hF := X.cov.fits
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  have hb := X.debit_lt hi
  have hend := X.block_end hi
  have hcle := hr.cu_le
  have m0 : g0 ∈ guardPair g0 g1 := List.mem_cons_self
  have hs0 := h.slot g0 m0
  obtain ⟨sp0, sp1⟩ := h.span g0 m0
  have wT : Walk (fixedIds ir (drvInp plan)) s (guardOut ir plan i s sl g0 g1) := walk_guardOut hw0 sl g0 g1
  have A := after_of_rest hr (hw0.trans wT) ht
  have P := placed_block hF X.starts hi'
  have GS := P.good_at hw0 (wT.trans A.walk)
  have GP := guard_place hF X.starts hi' sp0 sp1 hw0 GS A
  have I := X.image
  have eimg := image_eq ir plan
  -- the states, and that each is in the final buffer
  have wF : Walk (fixedIds ir (drvInp plan)) s (firstPart ir plan i s sl g0 g1).1 := by unfold firstPart; infer_instance
  have gT : Grew (edgePart ir plan i s sl g0 g1).cb (hot ir (drvInp plan) (i + 1)).1.cb := by
    have g := A.walk.cb; unfold guardOut at g; rw [pushColdDeopt_cb, markTargetHere_cb] at g; exact g
  have idB : (edgePart ir plan i s sl g0 g1).targetOffs.size ≤ (hot ir (drvInp plan) (i + 1)).1.targetOffs.size := by
    have z := A.tidy.size
    have := mark_size (edgePart ir plan i s sl g0 g1) s.allocTarget.1.allocTarget.2
    unfold guardOut at z
    rcases hq : (edgePart ir plan i s sl g0 g1).markTargetHere s.allocTarget.1.allocTarget.2 with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    rw [hq] at this z
    rw [← this]; exact z
  have hSB : Small (edgePart ir plan i s sl g0 g1) :=
    ⟨Nat.lt_of_le_of_lt idB (small_hot hF hi').1, Nat.lt_of_le_of_lt gT.le (small_hot hF hi').2⟩
  have exts : ∀ {b : EmitState}, Walk (fixedIds ir (drvInp plan)) s b → Walk (fixedIds ir (drvInp plan)) b (edgePart ir plan i s sl g0 g1) →
      CodeBufFixupsWf b.cb ∧ X64Ext b.cb (compileX64CodeBuf ir plan).1 := fun w w' =>
    ⟨(w.good (w'.small hSB) GS).wf, ext_compiled hF (w.good (w'.small hSB) GS).wf ((w'.cb.trans gT).trans (grew_hot hF hi'))⟩
  have wGE : Walk (fixedIds ir (drvInp plan)) (guardsPart ir plan i s sl g0 g1) (edgePart ir plan i s sl g0 g1) :=
    (walk_bodyPart hw0 sl g0 g1).trans (walk_edgePart s sl g0 g1)
  have eA : (armed s).cb = s.cb := by rw [X64DriverWalk.allocTarget_cb, X64DriverWalk.allocTarget_cb]
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem (Array.mem_toList_iff.mpr GP.queued)
  -- behind the guards: the copies, and the body
  have rest : ∀ {k : Nat} {mt : X64Arch.MachineState} {HL : HostLayout} {x : EmitState}, StepN (arch.oracleMachine H) k m (mt, m.2) →
      guardsPart ir plan i s sl g0 g1 = saveWindows x (hintAt ir plan sl.startPc.toNat) → Walk (fixedIds ir (drvInp plan)) s x →
      Inside arch a ir plan vmE HL st (((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat) (offAt ir plan x) mt.1 →
      (∀ g ∈ guardPair g0 g1, Holds HL (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 g st mt.1) →
      AllHold ir.cfg HL (certsAt ir plan sl.startPc.toNat) st mt.1 →
      Goal := fun {k mt HL x} run ex wx hin hH hC => by
    have wq : Walk (fixedIds ir (drvInp plan)) x (guardsPart ir plan i s sl g0 g1) := by rw [ex]; infer_instance
    have wb : Walk (fixedIds ir (drvInp plan)) (guardsPart ir plan i s sl g0 g1) (edgePart ir plan i s sl g0 g1) := wGE
    have r0 : (hintAt ir plan sl.startPc.toNat).save0.toNat < 16 := h.save0.elim (fun e => by rw [e]; decide) fun e => e.1.2
    have r1 : (hintAt ir plan sl.startPc.toNat).save1.toNat < 16 := h.save1.elim (fun e => by rw [e]; decide) fun e => e.1.2
    have xq := (exts (wx.trans wq) wb).2
    rw [ex] at xq
    obtain ⟨k2, mt2, s1, s2, s3, s4⟩ := saves_live X r0 r1 (exts wx (wq.trans wb)).1 xq hin
    rw [← ex] at s2
    have run2 := run.trans (X64Arch.stepN_oracle_of_machine arch H m.2 s1)
    suffices hW : (∀ g ∈ guardPair g0 g1, Holds HL (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 g st mt2.1) ∧
        AllHold ir.cfg HL (innerCerts ir plan sl (guardPair g0 g1) sl.startPc.toNat) st mt2.1 by
      exact hit run2 s2 hW.1 hW.2
    refine ⟨fun g hg => ?_, ?_⟩
    · have hs := h.slot g hg
      refine ⟨(hH g hg).ptr.keep (by rw [s3]) rfl (extMemLayoutEq_refl _), fun e => ?_⟩
      have key : ∀ x : UInt8, x = 0 ∨ (7 ≤ x.toNat ∧ x.toNat < 16) ∧ (∃ g ∈ guardPair g0 g1, g.winSlot = 0 ∨ g.winSlot = 1) → x ≠ 0 →
          mirror g.winSlot ≠ xreg x := fun x hx h0 e => by
        have r := (hx.resolve_left h0).1
        have e1 := congrArg Fin.val e
        rw [show (xreg x).val = x.toNat from Nat.mod_eq_of_lt r.2] at e1
        have : (mirror g.winSlot).val < 7 := by rcases hs with h | h <;> rw [h] <;> decide
        omega
      rw [s3, s4, ite_eq_right, ite_eq_right]
      · exact (hH g hg).home e
      · rintro ⟨e1, e2⟩; exact key _ (h.save0.imp id fun ⟨a, g, b, c⟩ => ⟨a, g, b, .inl c⟩) e1 e2
      · rintro ⟨e1, e2⟩; exact key _ (h.save1.imp id fun ⟨a, g, b, c⟩ => ⟨a, g, b, .inr c⟩) e1 e2
    · unfold innerCerts; rw [ite_eq_left rfl]
      exact behind_hold h hC hH s4
  -- behind the first guard: the second, if there is one
  have next : ∀ {k : Nat} {mt : X64Arch.MachineState} {HL : HostLayout}, StepN (arch.oracleMachine H) k m (mt, m.2) →
      Inside arch a ir plan vmE HL st (((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat)
        (offAt ir plan (firstPart ir plan i s sl g0 g1).1) mt.1 →
      Holds HL (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 g0 st mt.1 →
      AllHold ir.cfg HL (certsAt ir plan sl.startPc.toNat) st mt.1 →
      Goal := fun {k mt HL} run hin hH hC => by
    rcases Option.eq_none_or_eq_some g1 with hg1 | ⟨g, hg1⟩
    · subst hg1
      exact rest run rfl wF hin (fun g hg => by rw [List.mem_singleton.mp hg]; exact hH) hC
    · have mg : g ∈ guardPair g0 g1 := by rw [hg1]; exact List.mem_cons_of_mem _ List.mem_cons_self
      have hsg := h.slot g mg
      have hdiff := h.differ g hg1
      have hother : 1 - g.winSlot = g0.winSlot := by
        rcases hs0 with e1 | e1 <;> rcases hsg with e2 | e2 <;> (try exact absurd (e1.trans e2.symm) hdiff) <;> rw [e1, e2] <;> decide
      -- either way the first window stays held
      have both : ∀ {t : State}, t.cpu.gpr.get (winHostReg g0.winSlot) = mt.1.cpu.gpr.get (winHostReg g0.winSlot) →
          xmmLo t (mirror g0.winSlot) = xmmLo mt.1 (mirror g0.winSlot) →
          Holds HL (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 g st t →
          ∀ x ∈ guardPair g0 g1, Holds HL (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 x st t := fun kr kx hg x hx => by
        rw [hg1] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hH.ptr.keep kr rfl (extMemLayoutEq_refl _), fun hq => by rw [kr, kx]; exact hH.home hq⟩
        · rw [Option.toList_some, List.mem_singleton] at hx; rw [hx]; exact hg
      obtain ⟨x2, ex2⟩ : ∃ x2, x2 = secondOut (firstPart ir plan i s sl g0 g1).1 g1 (hintAt ir plan sl.startPc.toNat).second
        (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 s.allocTarget.2 := ⟨_, rfl⟩
      have eg : guardsPart ir plan i s sl g0 g1 = saveWindows x2 (hintAt ir plan sl.startPc.toNat) := by rw [ex2]; rfl
      have wx1 : Walk (fixedIds ir (drvInp plan)) (firstPart ir plan i s sl g0 g1).1 x2 := by rw [ex2]; infer_instance
      have wx2 : Walk (fixedIds ir (drvInp plan)) x2 (edgePart ir plan i s sl g0 g1) :=
        (by rw [eg]; infer_instance : Walk _ x2 (guardsPart ir plan i s sl g0 g1)).trans wGE
      obtain ⟨wfF, -⟩ := exts wF (wx1.trans wx2)
      obtain ⟨-, xx⟩ := exts (wF.trans wx1) wx2
      by_cases hx : (hintAt ir plan sl.startPc.toNat).second.xmm = 0
      · obtain ⟨f1, f2⟩ := GP.second g hg1 hx
        obtain ⟨bs, ms', hbs, hB⟩ := compiled_probe hF arch.profile (env := oracleEnv a)
          (resolver_ok hF arch.profile (env := oracleEnv a) X.img f2) f1
        have ep : x2 = emitProbeSite (firstPart ir plan i s sl g0 g1).1 g (spillOf (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 g)
            s.allocTarget.2 := by
          rw [ex2]
          generalize firstPart ir plan i s sl g0 g1 = f
          generalize spillsOf ir plan i sl g0 g1 = w
          rw [hg1]; unfold secondOut; dsimp only; rw [ite_eq_left (beq_iff_eq.mpr hx)]
        have eq' := congrArg EmitState.cb ep
        rw [emitProbeSite_cb] at eq'
        obtain ⟨hI, hR, hA⟩ := hin
        obtain ⟨k2, mt2, u1, u2, u3, u4, u5, u6⟩ := sim_probeSite (a := arch) (cfg := ir.cfg) hsg (h.base g mg) (h.span g mg).1 hI hR wfF I.wf
          I.buf I.len (by rw [← eq']; exact xx) hB GP.dt.lt GP.dt.le (by rw [eimg]; exact GP.dt.inside) (by rw [eimg]; exact hA)
        rw [eimg, ← eq'] at u6
        have run2 := run.trans (X64Arch.stepN_oracle_of_machine arch H m.2 u1)
        rcases u6 with ⟨v1, v2, v3⟩ | v1
        · refine rest run2 eg (wF.trans wx1) ⟨u2, u3, v1⟩ (both (u4 _ ?_) (u5 _ fun _ => ?_) ⟨v2, v3⟩) (hold_past hC hsg u5) <;>
            rcases hs0 with e1 | e1 <;> rcases hsg with e2 | e2 <;> (try exact absurd (e1.trans e2.symm) hdiff) <;> rw [e1, e2] <;> decide
        · exact miss run2 ⟨u2, u3, v1⟩
      · have ep : x2 = restoreWindow (firstPart ir plan i s sl g0 g1).1 g (hintAt ir plan sl.startPc.toNat).second
            (spillOf (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 g) s.allocTarget.2 := by
          rw [ex2]
          generalize firstPart ir plan i s sl g0 g1 = f
          generalize spillsOf ir plan i sl g0 g1 = w
          rw [hg1]; unfold secondOut; dsimp only; rw [ite_eq_right (by simpa using hx)]
        obtain ⟨k2, mt2, u1, u2, u3, u4, u5⟩ := restore_live X hsg (h.span g mg).1 ((h.second g hg1).resolve_left hx) hC wfF
          (by rw [← ep]; exact xx) GP.dt hin
        rw [hother] at u3 u4
        have run2 := run.trans (X64Arch.stepN_oracle_of_machine arch H m.2 u1)
        rcases u5 with ⟨v1, v2⟩ | v1
        · rw [← ep] at v1
          exact rest run2 eg (wF.trans wx1) v1 (both u3 u4 v2) u2
        · exact miss run2 v1
  -- the first guard
  obtain ⟨HL, hM, hC⟩ := hK
  rw [C.pc] at hC
  have wFB : Walk (fixedIds ir (drvInp plan)) (firstPart ir plan i s sl g0 g1).1 (edgePart ir plan i s sl g0 g1) := by
    exact (by unfold guardsPart; infer_instance : Walk _ _ (guardsPart ir plan i s sl g0 g1)).trans wGE
  obtain ⟨-, xF⟩ := exts wF wFB
  by_cases hx0 : (hintAt ir plan sl.startPc.toNat).first.xmm = 0
  · have FP := GP.first hx0
    have eF := congrArg Prod.fst FP.parts
    dsimp only at eF
    rw [eF] at xF next
    obtain ⟨k1, mt1, r1, r2, r3, -, r5, -, r7⟩ := sim_firstProbe (a := arch) (miss := fpMiss (armed s))
      (spill := spillOf (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 g0) (b := s.cb)
      hs0 (h.base g0 m0) sp0 sp1 hM C.rel GS.wf I.wf (by rw [← eA, ← fpEnd_cb]; exact xF) FP.miss.lt FP.miss.le I.buf
      (by rw [eimg]; exact FP.miss.inside) (by rw [eimg]; exact C.at_)
    rw [eimg, ← eA, ← fpEnd_cb] at r7
    have run1 := X64Arch.stepN_oracle_of_machine arch H m.2 r1
    have hC1 := hold_past hC hs0 r5
    rcases r7 with ⟨v1, v2, v3⟩ | ⟨v1, v2⟩
    · exact next run1 ⟨r2, r3, v1⟩ ⟨v2, v3⟩ hC1
    · obtain ⟨bs, hbs, hB⟩ := compiled_external hF arch.profile (env := oracleEnv a)
        (resolver_ok hF arch.profile (env := oracleEnv a) X.img FP.flag) FP.stub
      have hx : (replayOf ir plan i s sl g0 g1).external = some (fpMiss (armed s), fpAfter (armed s), (fpStub (armed s) g0).2) := by
        show (firstPart ir plan i s sl g0 g1).2 = _; rw [FP.parts]
      obtain ⟨k2, mt2, u1, ux, u2⟩ := external_live X hl rfl hx hB hs0 sp0 FP.after.1 v2 ⟨r2, r3, v1⟩
      have run2 := run1.trans (X64Arch.stepN_oracle_of_machine arch H m.2 u1)
      rcases u2 with ⟨u2, u3⟩ | u2
      · rw [FP.after.2] at u2
        have wM : Walk (fixedIds ir (drvInp plan)) s (fpMark (armed s) g0) := inferInstance
        have hSE := wFB.small hSB
        rw [eF] at hSE
        have gM : Grew (fpMark (armed s) g0).cb (fpEnd (armed s) g0 (spillOf (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 g0)).cb ∧
            (fpMark (armed s) g0).targetOffs.size ≤
              (fpEnd (armed s) g0 (spillOf (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 g0)).targetOffs.size := by
          unfold fpEnd
          split
          · exact ⟨by rw [X64LayoutProofs.withCb_cb, markTargetHere_cb]; infer_instance, by rw [withCb_tasks, mark_size]; exact Nat.le_refl _⟩
          · exact ⟨by rw [markTargetHere_cb]; exact .refl _, by rw [mark_size]; exact Nat.le_refl _⟩
        have wfM := (wM.good ⟨Nat.lt_of_le_of_lt gM.2 hSE.1, Nat.lt_of_le_of_lt gM.1.le hSE.2⟩ GS).wf
        obtain ⟨k3, mt3, x1, x2, x3, x4⟩ := spill_live X hs0 wfM xF u2 u3
        exact next (run2.trans (X64Arch.stepN_oracle_of_machine arch H m.2 x1)) x2 x3
          (hold_past (hold_past (spill := false) hC1 hs0 fun y _ => ux y) hs0 x4)
      · exact miss run2 u2
  · have eF : (firstPart ir plan i s sl g0 g1).1 = restoreWindow (armed s) g0 (hintAt ir plan sl.startPc.toNat).first
        (spillOf (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 g0) s.allocTarget.2 := by
      unfold firstPart firstOut; rw [ite_eq_right (by simpa using hx0)]
    rw [eF] at xF next
    obtain ⟨k1, mt1, u1, u2, -, -, u5⟩ := restore_live X hs0 sp0 (h.first.resolve_left hx0) hC (by rw [eA]; exact GS.wf) xF GP.dt
      ⟨hM, C.rel, by unfold offAt; rw [eA]; exact C.at_⟩
    have run1 := X64Arch.stepN_oracle_of_machine arch H m.2 u1
    rcases u5 with ⟨v1, v2⟩ | v1
    · exact next run1 v1 v2 u2
    · exact miss run1 v1


#trjitt_verify_axioms ride_head

end Trjitt.Backend.X64ProgramSim
