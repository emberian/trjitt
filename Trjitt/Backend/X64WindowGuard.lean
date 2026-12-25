import Trjitt.Backend.X64GuardHead
import Trjitt.Backend.X64PubkeySlice

/-!
# A guarded slice inside a block

`ride_guarded`: in front of a guarded slice the host checks the windows, or takes their pointers back from vector registers. If they are
good it runs the slice on their host pointers. If a check fails, the shared stepper or an unguarded copy replays the slice and the repair behind it makes the certificates good again. Either way the host is behind the slice with the guest behind the slice's operations, or the guest halts in the slice and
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
open Trjitt.Backend.X64OpSimMem (MemInv FramePos WinAt frame_access)
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64RunSlots
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64EntryLive Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64ReturnSites Trjitt.Backend.PlanFlow Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.X64OpSimWinGuard Trjitt.Backend.X64WinProbeSite
open Trjitt.Backend.X64ColdSlice Trjitt.Backend.X64ColdBroke
open Trjitt.Backend.X64Native (ends_of_run)

variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}

/-! ## The slice -/

/-- **A guarded slice.** -/
theorem ride_guarded (X : Setting arch a ir plan fast H) (hbroke : ∀ i, i < plan.blocks.size → Broke arch a ir plan fast H i) {i : Nat}
    (hi : i < plan.blocks.size) (hh : HeldMoves arch a ir plan fast H (i + 1)) {vm0 vmE : VmState}
    {st : PackedIrState} {m : X64Arch.MachineState × HostSide} {s e : EmitState} {sl : MachSlice} {g0 : WindowGuardPlan} {g1 : Option WindowGuardPlan}
    (h : GuardOk ir plan i fast sl g0 g1) (hE : guardStop ir plan i g1 sl ≤ ((drvInp plan).block i).endPc.toNat)
    (hw0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s)
    (hr : Rest ir plan fast i (guardOut ir plan i s sl g0 g1) (guardStop ir plan i g1 sl)
      (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat (guardStop ir plan i g1 sl)) e)
    (ht : (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e)
    (hd : Strides ir ((drvInp plan).block i).startPc.toNat sl.startPc.toNat) (G : Guest ir plan fast sys vm0 vmE st m.2)
    (C : Cur arch a ir plan fast vmE (offAt ir plan s) (((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat)
      sl.startPc.toNat st m.1.1) (hK : Certified arch a ir plan vmE st m.1.1) :
    (∃ (c : Nat) (st' : PackedIrState) (k : Nat) (m' : X64Arch.MachineState × HostSide), Goes ir sys c st st' ∧
      StepN (arch.oracleMachine H) k m m' ∧ Guest ir plan fast sys vm0 vmE st' m'.2 ∧
      Cur arch a ir plan fast vmE (offAt ir plan (guardOut ir plan i s sl g0 g1)) (((drvInp plan).block i).blockMaxCu.toNat -
        (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat (guardStop ir plan i g1 sl))) (guardStop ir plan i g1 sl) st' m'.1.1 ∧
      Certified arch a ir plan vmE st' m'.1.1 ∧
      (X64MemCall.ValsHold ir ((drvInp plan).block i).startPc.toNat sl.startPc.toNat st.vm →
        X64MemCall.ValsHold ir ((drvInp plan).block i).startPc.toNat (guardStop ir plan i g1 sl) st'.vm)) ∨
    Moves arch a ir plan fast H vm0 st m := by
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
  have GP := guard_place hF X.starts hi' hw0 GS A
  have I := X.image
  have eimg := image_eq ir plan
  have eO : offAt ir plan (guardOut ir plan i s sl g0 g1) = offAt ir plan (edgePart ir plan i s sl g0 g1) := by
    unfold offAt guardOut; rw [pushColdDeopt_cb, markTargetHere_cb]
  rw [eO]
  -- the replay
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem (Array.mem_toList_iff.mpr GP.queued)
  have estop : (replayOf ir plan i s sl g1).endPc.toNat = guardStop ir plan i g1 sl :=
    toUInt32_toNat_of_lt (by have := X.cov.wf.numSlots_lt; omega)
  have hlin : linearDeoptEnd ir (replayOf ir plan i s sl g1).startPc.toNat (replayOf ir plan i s sl g1).endPc.toNat =
      (replayOf ir plan i s sl g1).endPc.toNat := by
    show linearDeoptEnd ir sl.startPc.toNat _ = _; rw [estop]; exact h.linear
  have hpos : 0 < blockCuSum ir sl.startPc.toNat (guardStop ir plan i g1 sl) := by
    rw [blockCuSum_of_lt ir h.lt]; have := maxCu_pos (ir.getSlot sl.startPc.toNat); omega
  -- either replay, from the label
  have again : ∀ {z : State}, (∀ t1, Within ir sys (guardStop ir plan i g1 sl) st t1 → (hintAt ir plan sl.startPc.toNat).repair ≠ [] → FramePos ir.cfg.stackFrameSize t1) →
      LiveIn arch a ir plan vmE (finalAt ir plan s.allocTarget.2.toNat) st (((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat) z →
      X64Arch.OReach arch H z (SliceEnd arch a ir plan sys vmE (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase) (replayOf ir plan i s sl g1) st) :=
      fun {z} hfr hL => by
    have hsl : ∀ f ∈ (hintOf ir plan (replayOf ir plan i s sl g1)).repair, f.xmm.toNat < 16 ∧ FrameGuest.frameFits ir.cfg.stackFrameSize .b8 f.off = true :=
      fun f hf => ⟨(h.repair f hf).2.1, (h.repair f hf).2.2⟩
    have hcle' : (replayOf ir plan i s sl g1).cuConsumedBefore.toNat + blockCuSum ir (replayOf ir plan i s sl g1).startPc.toNat
        (replayOf ir plan i s sl g1).endPc.toNat ≤ (replayOf ir plan i s sl g1).blockMaxCu.toNat := by rw [estop]; exact hcle
    rcases h.replay with ⟨htk, whole⟩ | ⟨hno, slots⟩
    · have R : Replays ir plan ir.cfg.stackFrameSize (replayOf ir plan i s sl g1) :=
        { linear := hlin
          takes := by rw [estop]; exact htk
          known := fun q h1 h2 => X64ColdSlice.Whole.known (whole q h1 (by rw [estop] at h2; exact h2))
          before := by omega
          paid := fun toks hrun => by
            rw [estop] at hrun
            rw [run_sum _ (Nat.le_refl _) hrun whole]
            rw [estop] at hcle'
            omega
          slots := hsl }
      exact slice_steps (H := H) hF X.serves X.cfg_eq X.cov.wf.noGaps X.cov.wf.toPackedIrWf X.cov.wf.operands X.starts X.abi X.img hl R
        (fun q h1 h2 => by rw [estop] at h2 ⊢; exact whole q h1 h2) (t := st) C.pc C.cold G.valid G.cacheless C.fund
        (fun hne t1 p => hfr t1 (by rw [estop] at p; exact p) hne) hL
    · exact slice_slow X hl (by rw [estop]; exact hno) hcle' hb hsl (gs := guardPair g0 g1) h.base (by rw [estop]; omega)
        (by rw [estop]; exact h.lands) (fun q h1 h2 => by rw [estop] at h2; exact ⟨slice_plain (h.ops q h1 h2), slots q h1 h2⟩)
        C.pc C.cold G.valid G.cacheless C.fund C.inv.frame (fun hne t1 p => hfr t1 (by rw [estop] at p; exact p) hne) hL
  generalize hcost : blockCuSum ir sl.startPc.toNat (guardStop ir plan i g1 sl) = cost at *
  have hn : ((drvInp plan).block i).blockMaxCu.toNat - (sl.cuConsumedBefore.toNat + cost) =
      ((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat - cost := by omega
  have hL0 : LiveIn arch a ir plan vmE (offAt ir plan s) st _ m.1.1 := ⟨C.rel, C.at_, C.inv.mem⟩
  -- the guest over the whole slice
  have over : ∀ {st1 : PackedIrState}, Within ir sys (guardStop ir plan i g1 sl) st st1 →
      (∃ c, Goes ir sys c st st1) ∧ Guest ir plan fast sys vm0 vmE st1 m.2 ∧ (∀ F', FramePos F' st → FramePos F' st1) ∧
      ∀ blkStart, Strides ir blkStart sl.startPc.toNat → X64MemCall.ValsHold ir blkStart st.vm.pc st.vm →
        X64MemCall.ValsHold ir blkStart st1.vm.pc st1.vm := fun p =>
    ⟨p.goes (by rw [C.pc]; exact h.lt), Guest.slice X (by omega) (fun q h1 h2 => slice_plain (h.ops q h1 h2)) p (by rw [C.pc]; exact .refl _) C.cold C.rel.1.2.1 G⟩
  -- once a check has failed
  have replayed : ∀ {k : Nat} {mt : X64Arch.MachineState} {HL : HostLayout}, StepN (arch.oracleMachine H) k m (mt, m.2) →
      Inside arch a ir plan vmE HL st (((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat)
        (finalAt ir plan s.allocTarget.2.toNat) mt.1 →
      (∃ (c : Nat) (st' : PackedIrState) (k : Nat) (m' : X64Arch.MachineState × HostSide), Goes ir sys c st st' ∧
        StepN (arch.oracleMachine H) k m m' ∧ Guest ir plan fast sys vm0 vmE st' m'.2 ∧
        Cur arch a ir plan fast vmE (offAt ir plan (edgePart ir plan i s sl g0 g1)) (((drvInp plan).block i).blockMaxCu.toNat -
          (sl.cuConsumedBefore.toNat + cost)) (guardStop ir plan i g1 sl) st' m'.1.1 ∧ Certified arch a ir plan vmE st' m'.1.1 ∧
        (X64MemCall.ValsHold ir ((drvInp plan).block i).startPc.toNat sl.startPc.toNat st.vm →
          X64MemCall.ValsHold ir ((drvInp plan).block i).startPc.toNat (guardStop ir plan i g1 sl) st'.vm)) ∨
      Moves arch a ir plan fast H vm0 st m := fun {k mt HL} run hin => by
    obtain ⟨hI, hR, hA⟩ := hin
    have hfast : ∀ f ∈ (hintAt ir plan sl.startPc.toNat).repair, fast = true := fun f hf => (h.repair f hf).1
    have r := again (fun t1 p hne => by
        obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ hne
        exact (over p).2.2.1 _ (C.inv.frame (hfast f hf))) ⟨hR, hA, HL, hI⟩
    obtain ⟨k', mt', run', r, eg⟩ := r m.2 mt.2
    have run2 := run.trans run'
    unfold SliceEnd at r
    rw [estop] at r
    rcases r with ⟨t1, p, p2, pf, ⟨q1, v, qv⟩⟩ | ⟨code, vm, vm', hf, al, hc, hh⟩
    · left
      have p1 := p.pc
      rw [show blockCuSum ir (replayOf ir plan i s sl g1).startPc.toNat (guardStop ir plan i g1 sl) = cost from hcost] at pf q1
      obtain ⟨⟨c, go⟩, G', -, hV_over⟩ := over p
      have q1 : LiveIn arch a ir plan vmE (offAt ir plan (edgePart ir plan i s sl g0 g1)) t1
          (((drvInp plan).block i).blockMaxCu.toNat - (sl.cuConsumedBefore.toNat + cost)) mt'.1.1 := by
        rw [hn, ← GP.rejoin]; exact q1
      refine ⟨c, t1, _, mt', go, run2, by rw [eg]; exact G', ⟨p1, p2, ?_, q1.1, q1.2.1, q1.2.2, fun hq => G'.framePos X q1 hq⟩, ?_, fun hV => ?_⟩
      · rw [hn]; exact pf
      · obtain ⟨r1, r2, HL', hI'⟩ := q1
        refine ⟨HL', hI', fun c hc => ?_⟩
        rw [p1] at hc
        obtain ⟨c1, c2⟩ := h.mend c hc
        refine mended_holds qv c1 c2 fun f hf => ?_
        obtain ⟨o, ho, -, -⟩ := frame_access (a := arch) (ms := mt'.1) hI' (G'.framePos X ⟨r1, r2, HL', hI'⟩ (hfast f hf))
          (x64FrameBias_bound _ _) (h.repair f hf).2.2
        exact ⟨_, FrameGuest.load_stack (cfg := ir.cfg) X.cov.wf.noGaps ho⟩
      · have := hV_over ((drvInp plan).block i).startPc.toNat hd (C.pc.symm ▸ hV)
        rwa [p1] at this
    · exact .inr (.inr (ends_of_run X hf al hc hL0 run2 hh))
  exact ride_head X hi h.toHeadOk hw0 (by rw [hcost] at *; exact hr) ht C hK replayed fun {k mt HL} run hin hH hC => by
    have T := guarded_tail X hbroke hi hh (m := (mt, m.2)) h hE hw0 (by rw [hcost]; exact hr) ht hd G C.pc C.cold C.fund hin hH hC
    rw [hcost] at T
    rcases T with ⟨c, st', k', m', t1, t2, r⟩ | hm
    · exact .inl ⟨c, st', _, m', t1, run.trans t2, r⟩
    · exact .inr (hm.trans run)

/-- **A frame access with a vector register.** -/
theorem ride_mirror (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) {vm0 vmE : VmState}
    {st : PackedIrState} {m : X64Arch.MachineState × HostSide} {s e : EmitState} {pc cu : Nat}
    (h : MirrorOp fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) (certsAt ir plan pc) pc (ir.getSlot pc))
    (hp : Passes (drvXmm ir (drvInp plan)) pc (ir.getSlot pc) (certsAt ir plan pc) (certsAt ir plan (pc + 1)))
    (hE : pc + 1 ≤ ((drvInp plan).block i).endPc.toNat) (hw0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s)
    (hr : Rest ir plan fast i (mirrorOut (drvXmm ir (drvInp plan)) pc (ir.getSlot pc) s) (pc + 1) (cu + 1) e)
    (ht : (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e)
    (hd : Strides ir ((drvInp plan).block i).startPc.toNat pc) (G : Guest ir plan fast sys vm0 vmE st m.2)
    (C : Cur arch a ir plan fast vmE (offAt ir plan s) (((drvInp plan).block i).blockMaxCu.toNat - cu) pc st m.1.1)
    (hK : Certified arch a ir plan vmE st m.1.1) :
    (∃ (c : Nat) (st' : PackedIrState) (k : Nat) (m' : X64Arch.MachineState × HostSide), Goes ir sys c st st' ∧
      StepN (arch.oracleMachine H) k m m' ∧ Guest ir plan fast sys vm0 vmE st' m'.2 ∧
      Cur arch a ir plan fast vmE (offAt ir plan (mirrorOut (drvXmm ir (drvInp plan)) pc (ir.getSlot pc) s))
        (((drvInp plan).block i).blockMaxCu.toNat - (cu + 1)) (pc + 1) st' m'.1.1 ∧ Certified arch a ir plan vmE st' m'.1.1 ∧
      (X64MemCall.ValsHold ir ((drvInp plan).block i).startPc.toNat pc st.vm →
        X64MemCall.ValsHold ir ((drvInp plan).block i).startPc.toNat (pc + 1) st'.vm)) ∨
    Moves arch a ir plan fast H vm0 st m := by
  have hF := X.cov.fits
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  have hend := X.block_end hi
  have hcle := hr.cu_le
  have ws : Walk (fixedIds ir (drvInp plan)) s (mirrorOut (drvXmm ir (drvInp plan)) pc (ir.getSlot pc) s) := inferInstance
  have A := after_of_rest hr (hw0.trans ws) ht
  have P := placed_block hF X.starts hi'
  have hw := (P.good_at hw0 (ws.trans A.walk)).wf
  have ext := P.ext_at (hw0.trans ws) A.walk
  have eimg := image_eq ir plan
  obtain ⟨HL, hI, hA⟩ := hK
  have hpc := C.pc
  have hlt : pc < ir.numSlots := by omega
  subst hpc
  have hfund := C.fund
  have hrel := C.rel
  rw [show ((drvInp plan).block i).blockMaxCu.toNat - cu = ((drvInp plan).block i).blockMaxCu.toNat - (cu + 1) + 1 by omega] at hfund hrel
  obtain ⟨st', mt, k, t1, t2, t3, t4, t5, t6, t7, t8, -, t11, t12⟩ := mirror_host (sys := sys) (a := arch) (env := oracleEnv a)
    (offs := (compileX64CodeBuf ir plan).2) (tid := (mkFixedTargets ir.numSlots).pcTable) h X.cov.wf.noGaps
    (by rw [hw0.targets, P.targets]; rfl) (x64FrameBias_bound _ _) X.image.len C.cold hlt hfund hrel hI C.inv.frame hA hw (wf_compiled hF) ext
    (by rw [eimg]; exact C.at_)
  rw [eimg] at t7
  have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
  have T : Took ir sys 1 st st' := .inl ⟨t1, rfl⟩
  have hop := h.plain (ir := ir) []
  have hl := leaves_took (sys := sys) hop X.cov.wf.noGaps G.valid hcu hlt C.cold T
  have G' := G.step hcu hlt C.cold (guarded_local hop) T
  have L' : LiveIn arch a ir plan vmE (offAt ir plan (mirrorOut (drvXmm ir (drvInp plan)) st.vm.pc (ir.getSlot st.vm.pc) s)) st' _ mt.1 := ⟨t6, t7, HL, t8⟩
  refine .inl ⟨1, st', k, (mt, m.2), T.goes, X64Arch.stepN_oracle_of_machine arch H m.2 t2, G', ⟨t3, t4, by rw [t5]; omega, t6, t7, ⟨HL, t8⟩,
    fun hq => G'.framePos X L' hq⟩, ⟨HL, t8, fun c hc => ?_⟩, fun hV => ?_⟩
  · rw [show st'.vm.pc = st.vm.pc + 1 from t3] at hc
    rcases hp c hc with ⟨p1, p2, p3⟩ | p
    · refine (hA c p1).step p2 (t11 _ fun d hd e => p3 d hd ?_) hl
      exact xreg_inj (hA c p1).range.2 (t12 d hd).range.2 e
    · exact t12 c p
  · have hV' := X64MemCall.valsHold_step hd C.cold C.rel.1.2.1 hV T (by rw [t3, h.meta.1])
    rwa [t3] at hV'

/-- **Every window item of a covered program is simulated.** -/
theorem rides (X : Setting arch a ir plan fast H) (hbroke : ∀ i, i < plan.blocks.size → Broke arch a ir plan fast H i) {i : Nat}
    (hi : i < plan.blocks.size) : Rides arch a ir plan fast H i := by
  intro vm0 vmE st m s s' e pc cu pc' cu' hit hE w0 hr ht hd G C hK
  cases hit with
  | lone sl g h => exact ride_lone X hi h hE w0 hr ht hd G C hK
  | guarded sl g0 g1 h => exact ride_guarded X hbroke hi (held_all X hbroke (i + 1)) h hE w0 hr ht hd G C hK
  | pubkey sl g0 g1 h => exact ride_pubkey X hi h w0 hr ht hd G C hK
  | mirror => rename_i h hp; exact ride_mirror X hi h hp hE w0 hr ht hd G C hK

/-- The same in every placement a syscall can leave. -/
theorem ridesAll (X : Setting arch a ir plan fast H) (hbroke : Brokes arch a ir plan fast H) : RidesAll arch a ir plan fast H :=
  ⟨fun _ hi => rides X hbroke.1 hi, fun L hL _ hi => rides (X.moved L hL) (hbroke.2 L hL) hi⟩

#trjitt_verify_axioms ride_guarded
#trjitt_verify_axioms ridesAll

#trjitt_verify_axioms ride_mirror

end Trjitt.Backend.X64ProgramSim
