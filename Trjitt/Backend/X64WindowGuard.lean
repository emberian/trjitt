import Trjitt.Backend.X64GuardHead
import Trjitt.Backend.X64WindowEdgeSim
import Trjitt.Backend.X64PubkeySlice

/-!
# A guarded slice inside a block

A guarded slice can reuse certified pointers, check its windows or replay
the guest operations. `ride_guarded` summarizes the outcomes of these paths.
`rides` covers every window item of a covered program.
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
open Trjitt.Backend.X64OpSimMem (MemInv FramePos WinAt frame_access)
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64RunSlots
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64EntryLive Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64ReturnSites Trjitt.Backend.PlanFlow Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.X64OpSimWinGuard Trjitt.Backend.X64WinProbeSite
open Trjitt.Backend.X64ColdSlice Trjitt.Backend.X64ColdBroke

variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}

/-! ## The slice -/

/-- A positive guest path can continue at `guardStop` with a corresponding
    native state and certificates. The alternative `Out` includes transfers
    to other blocks. The result identifies neither a failed guard nor a replay,
    and does not force a halt inside the slice. -/
theorem ride_guarded (X : Setting arch a ir plan fast H) {i : Nat}
    (hi : i < plan.blocks.size) {vm0 vmE : VmState} {β : Int}
    {st : PackedIrState} {m : X64Arch.MachineState × HostSide} {s e : EmitState} {sl : MachSlice} {g0 : WindowGuardPlan} {g1 : Option WindowGuardPlan}
    (h : GuardOk ir plan i fast sl g0 g1) (hE : guardStop ir plan i g1 sl ≤ ((drvInp plan).block i).endPc.toNat)
    (hw0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s)
    (hr : Rest ir plan fast i (guardOut ir plan i s sl g0 g1) (guardStop ir plan i g1 sl)
      (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat (guardStop ir plan i g1 sl)) e)
    (ht : (hot ir (drvInp plan) (i + 1)).1 = blockFinish ir plan i e)
    (hd : Strides ir ((drvInp plan).block i).startPc.toNat sl.startPc.toNat) (G : Guest ir plan fast sys vm0 vmE st m.2)
    (hm : Roomy β (((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat) st)
    (C : Cur arch a ir plan fast vmE (offAt ir plan s) ((meterAt ir plan i).paid - sl.cuConsumedBefore.toNat + β)
      (((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat) sl.startPc.toNat st m.1.1) (hK : Certified arch a ir plan vmE st m.1.1) :
    Rode arch a ir plan fast (Edged arch a ir plan) H i vm0 vmE β (guardOut ir plan i s sl g0 g1) sl.startPc.toNat (guardStop ir plan i g1 sl)
      (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat (guardStop ir plan i g1 sl)) st m := by
  have hF := X.cov.fits
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  obtain ⟨u1, u2, -⟩ := id hm
  obtain ⟨-, -, hc27⟩ := X.cost_eq hi
  obtain ⟨hs1, hs2, -⟩ := X.small hi
  have hp29 : (meterAt ir plan i).paid.natAbs < 2 ^ 29 := by
    show ((meterAt ir plan i).charge - (meterAt ir plan i).phi).natAbs < 2 ^ 29; omega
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
  unfold Rode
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
      LiveIn arch a ir plan vmE (finalAt ir plan s.allocTarget.2.toNat) st ((meterAt ir plan i).paid - sl.cuConsumedBefore.toNat + β) z →
      X64Arch.OReach arch H z (SliceEnd arch a ir plan sys vmE (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase) (replayOf ir plan i s sl g1) β st) :=
      fun {z} hfr hL => by
    have hsl : ∀ f ∈ (hintOf ir plan (replayOf ir plan i s sl g1)).repair, f.xmm.toNat < 16 ∧ FrameGuest.frameFits ir.cfg.stackFrameSize .b8 f.off = true :=
      fun f hf => ⟨(h.repair f hf).2.1, (h.repair f hf).2.2⟩
    have hcle' : (replayOf ir plan i s sl g1).cuConsumedBefore.toNat + blockCuSum ir (replayOf ir plan i s sl g1).startPc.toNat
        (replayOf ir plan i s sl g1).endPc.toNat ≤ 2 ^ 27 := by rw [estop]; exact Nat.le_trans hcle hc27
    have hfund := C.fund
    have hsum : blockCuSum ir (replayOf ir plan i s sl g1).startPc.toNat (replayOf ir plan i s sl g1).endPc.toNat =
        blockCuSum ir sl.startPc.toNat (guardStop ir plan i g1 sl) := by rw [estop]; rfl
    have hf2 : (blockCuSum ir (replayOf ir plan i s sl g1).startPc.toNat (replayOf ir plan i s sl g1).endPc.toNat : Int) ≤ st.vm.cu.toInt := by rw [hsum]; omega
    rcases h.replay with ⟨htk, whole⟩ | ⟨hno, slots⟩
    · have R : Replays ir plan ir.cfg.stackFrameSize (replayOf ir plan i s sl g1) :=
        { linear := hlin
          takes := by rw [estop]; exact htk
          known := fun q h1 h2 => X64ColdSlice.Whole.known (whole q h1 (by rw [estop] at h2; exact h2))
          look := rfl
          small := by
            show ((meterAt ir plan i).paid - (sl.cuConsumedBefore.toNat : Int)).natAbs < 2 ^ 31; omega
          slots := hsl }
      exact slice_steps (H := H) hF X.serves X.cfg_eq X.cov.wf.noGaps X.cov.wf.operands X.starts X.abi X.img hl R
        (fun q h1 h2 => by rw [estop] at h2 ⊢; exact whole q h1 h2) (t := st) C.pc C.cold G.valid G.cacheless (β := β) hf2 ⟨by rw [hsum]; omega, u2⟩
        (fun hne t1 p => hfr t1 (by rw [estop] at p; exact p) hne) hL
    · exact slice_slow X hl (by rw [estop]; exact hno) rfl hcle' hp29 (β := β) hsl (gs := guardPair g0 g1) h.base (by rw [estop]; omega)
        (by rw [estop]; exact h.lands) (fun q h1 h2 => by rw [estop] at h2; exact ⟨slice_plain (h.ops q h1 h2), slots q h1 h2⟩)
        C.pc C.cold G.valid G.cacheless hf2 (by rw [hsum]; exact ⟨by omega, u2⟩) C.inv.frame (fun hne t1 p => hfr t1 (by rw [estop] at p; exact p) hne) hL
  generalize hcost : blockCuSum ir sl.startPc.toNat (guardStop ir plan i g1 sl) = cost at *
  have hL0 : LiveIn arch a ir plan vmE (offAt ir plan s) st _ m.1.1 := ⟨C.rel, C.at_, C.inv.mem⟩
  -- the guest over the whole slice
  have over : ∀ {st1 : PackedIrState}, Within ir sys (guardStop ir plan i g1 sl) st st1 →
      (∃ n, PPath ir sys n st st1 ∧ (st.vm.pc < guardStop ir plan i g1 sl → 1 ≤ n)) ∧ Guest ir plan fast sys vm0 vmE st1 m.2 ∧ (∀ F', FramePos F' st → FramePos F' st1) ∧
      ∀ blkStart, Strides ir blkStart sl.startPc.toNat → X64MemCall.ValsHold ir blkStart st.vm.pc st.vm →
        X64MemCall.ValsHold ir blkStart st1.vm.pc st1.vm := fun p =>
    Guest.slice X (by omega) (fun q h1 h2 => slice_plain (h.ops q h1 h2)) p (by rw [C.pc]; exact .refl _) C.cold C.rel.1.2.1 G
  -- once a check has failed
  have replayed : ∀ {k : Nat} {mt : X64Arch.MachineState} {HL : HostLayout}, StepN (arch.oracleMachine H) k m (mt, m.2) →
      AtGuard arch a ir plan vmE HL st ((meterAt ir plan i).paid - sl.cuConsumedBefore.toNat + β)
        (finalAt ir plan s.allocTarget.2.toNat) mt.1 →
      Rode arch a ir plan fast (Edged arch a ir plan) H i vm0 vmE β (edgePart ir plan i s sl g0 g1) sl.startPc.toNat (guardStop ir plan i g1 sl)
        (sl.cuConsumedBefore.toNat + cost) st m := fun {k mt HL} run hin => by
    obtain ⟨hI, hR, hA⟩ := hin
    have hfast : ∀ f ∈ (hintAt ir plan sl.startPc.toNat).repair, fast = true := fun f hf => (h.repair f hf).1
    have r := again (fun t1 p hne => by
        obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ hne
        exact (over p).2.2.1 _ (C.inv.frame (hfast f hf))) ⟨hR, hA, HL, hI⟩
    obtain ⟨k', mt', run', r, eg⟩ := r m.2 mt.2
    have run2 := run.trans run'
    unfold SliceEnd at r
    rw [estop] at r
    rcases r with ⟨n, t1, pn, pp, p, p2, ⟨q1, v, qv⟩⟩ | ⟨n, t1, code, vm, vm', pp, P1, r1, r2, r3, r4, r5⟩ | ⟨n, t1, pp, P1, r1, r2⟩
    · left
      have p1 := p.pc
      rw [show blockCuSum ir (replayOf ir plan i s sl g1).startPc.toNat (guardStop ir plan i g1 sl) = cost from hcost] at pn q1
      obtain ⟨⟨n', p', hn'⟩, G', -, hV_over⟩ := over p
      have hu := p'.exact.1
      have hu2 := pp.exact.1
      have hfund := C.fund
      have q1 : LiveIn arch a ir plan vmE (offAt ir plan (edgePart ir plan i s sl g0 g1)) t1
          ((meterAt ir plan i).paid - (sl.cuConsumedBefore.toNat + cost : Nat) + β) mt'.1.1 := by
        rw [← GP.rejoin, show (meterAt ir plan i).paid - ((sl.cuConsumedBefore.toNat + cost : Nat) : Int) + β =
          (meterAt ir plan i).paid - (sl.cuConsumedBefore.toNat : Int) + β - cost by omega]
        exact q1
      refine ⟨n', t1, _, mt', hn' (by rw [C.pc]; exact h.lt), p', run2, by rw [eg]; exact G', ⟨p1, p2, by omega, q1.1, q1.2.1, q1.2.2, fun hq => G'.framePos X q1 hq⟩, ?_, fun hV => ?_⟩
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
    · have hk : 1 ≤ k + k' := by
        unfold X64ColdSim.Told at r5
        split at r5 <;> exact live_steps X.abi X.room hL0 run2 r5
      exact .inr (.halts n _ t1 code vm vm' mt' pp P1 r1 r2 r3 r4 hk run2 eg r5)
    · obtain ⟨vm, r2⟩ := r2
      exact .inr (.lost n _ t1 mt' pp P1 r1 (live_steps X.abi X.room hL0 run2 r2) run2 eg ⟨vm, r2⟩)
  exact ride_head X hi h.toHeadOk hw0 (by rw [hcost] at *; exact hr) ht C hK replayed fun {k mt HL} run hin hH hC => by
    have T := guarded_tail X hi (m := (mt, m.2)) h hE hw0 (by rw [hcost]; exact hr) ht hd G C.pc C.cold hm C.fund hin hH hC
    rw [hcost] at T
    rcases T with ⟨n, st', k', m', hn, t1, t2, r⟩ | o
    · exact .inl ⟨n, st', _, m', hn, t1, run.trans t2, r⟩
    · exact .inr (Out.before (.refl _) run rfl o)

/-- **A frame access with a vector register.** -/
theorem ride_mirror (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) {vm0 vmE : VmState} {β : Int}
    {st : PackedIrState} {m : X64Arch.MachineState × HostSide} {s e : EmitState} {pc cu : Nat}
    (h : MirrorOp fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) (certsAt ir plan pc) pc (ir.getSlot pc))
    (hp : Passes (drvXmm ir (drvInp plan)) pc (ir.getSlot pc) (certsAt ir plan pc) (certsAt ir plan (pc + 1)))
    (hE : pc + 1 ≤ ((drvInp plan).block i).endPc.toNat) (hw0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s)
    (hr : Rest ir plan fast i (mirrorOut (drvXmm ir (drvInp plan)) pc (ir.getSlot pc) s) (pc + 1) (cu + 1) e)
    (ht : (hot ir (drvInp plan) (i + 1)).1 = blockFinish ir plan i e)
    (hd : Strides ir ((drvInp plan).block i).startPc.toNat pc) (G : Guest ir plan fast sys vm0 vmE st m.2)
    (C : Cur arch a ir plan fast vmE (offAt ir plan s) ((meterAt ir plan i).paid - cu + β) (((drvInp plan).block i).blockMaxCu.toNat - cu) pc st m.1.1)
    (hK : Certified arch a ir plan vmE st m.1.1) :
    Rode arch a ir plan fast (Edged arch a ir plan) H i vm0 vmE β (mirrorOut (drvXmm ir (drvInp plan)) pc (ir.getSlot pc) s) pc (pc + 1) (cu + 1) st m := by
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
  rw [show (meterAt ir plan i).paid - (cu : Int) + β = (meterAt ir plan i).paid - ((cu + 1 : Nat) : Int) + β + 1 by omega] at hrel
  obtain ⟨st', mt, k, t1, t2, t3, t4, t5, t6, t7, t8, -, t11, t12⟩ := mirror_host (sys := sys) (a := arch) (env := oracleEnv a)
    (offs := (compileX64CodeBuf ir plan).2) (tid := (mkFixedTargets ir.numSlots).pcTable) h X.cov.wf.noGaps
    (by rw [hw0.targets, P.targets]; rfl) (x64FrameBias_bound _ _) X.image.len C.cold hlt (by omega) hrel hI C.inv.frame hA hw (wf_compiled hF) ext
    (by rw [eimg]; exact C.at_)
  rw [eimg] at t7
  have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
  have T : Took ir sys 1 st st' := .inl ⟨t1, rfl⟩
  have hop := h.plain (ir := ir) []
  have hl := leaves_took (sys := sys) hop X.cov.wf.noGaps G.valid hcu hlt C.cold T
  have G' := G.step hcu hlt C.cold (guarded_local hop) T
  have L' : LiveIn arch a ir plan vmE (offAt ir plan (mirrorOut (drvXmm ir (drvInp plan)) st.vm.pc (ir.getSlot st.vm.pc) s)) st' ((meterAt ir plan i).paid - ((cu + 1 : Nat) : Int) + β) mt.1 := ⟨t6, t7, HL, t8⟩
  refine .inl ⟨1, st', k, (mt, m.2), Nat.le_refl 1, .step ⟨hlt, C.cold, (guarded_local hop).2.1⟩ (guarded_local hop) T (.refl _), X64Arch.stepN_oracle_of_machine arch H m.2 t2, G', ⟨t3, t4, by rw [t5]; omega, t6, t7, ⟨HL, t8⟩,
    fun hq => G'.framePos X L' hq⟩, ⟨HL, t8, fun c hc => ?_⟩, fun hV => ?_⟩
  · rw [show st'.vm.pc = st.vm.pc + 1 from t3] at hc
    rcases hp c hc with ⟨p1, p2, p3⟩ | p
    · refine (hA c p1).step p2 (t11 _ fun d hd e => p3 d hd ?_) hl
      exact xreg_inj (hA c p1).range.2 (t12 d hd).range.2 e
    · exact t12 c p
  · have hV' := X64MemCall.valsHold_step hd C.cold C.rel.1.2.1 hV T (by rw [t3, h.meta.1])
    rwa [t3] at hV'

/-- **Every window item of a covered program is simulated.** -/
theorem rides (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) :
    Rides arch a ir plan fast (Edged arch a ir plan) H i := by
  intro vm0 vmE st m s s' e pc cu pc' cu' β hit hE w0 hr ht hd G hm C hK
  cases hit with
  | lone sl g h => exact ride_lone X hi h hE w0 hr ht hd G hm C hK
  | guarded sl g0 g1 h => exact ride_guarded X hi h hE w0 hr ht hd G hm C hK
  | pubkey sl g0 g1 h => exact ride_pubkey X hi h w0 hr ht hd G hm C hK
  | mirror => rename_i h hp; exact ride_mirror X hi h hp hE w0 hr ht hd G C hK

#trjitt_verify_axioms ride_guarded
#trjitt_verify_axioms rides

#trjitt_verify_axioms ride_mirror

end Trjitt.Backend.X64ProgramSim
