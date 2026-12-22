import Trjitt.Backend.X64ProgramSim

/-!
# A lone window access inside a block

`ride_lone`: in front of a lone-access item the host calls the stub, saves the pointer if the vector plan asks for it, and
makes the access. It is behind the access with the guest one step on, or the access is refused and the host is back in the C
caller with the guest's access violation.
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
open Trjitt.Backend.X64OpSimMem (MemInv FramePos)
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64RunSlots
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64EntryLive Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64ReturnSites Trjitt.Backend.PlanFlow
open Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.X64SingletonSim Trjitt.Backend.X64SingletonExit

variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}

/-- The hot code lies in front of the shared stubs. -/
theorem hot_grew_mid (ir : PackedIrProg) (p : MachPlan) {i : Nat} (hi : i < (drvInp p).headers.size) :
    Grew (hot ir (drvInp p) (i + 1)).1.cb (sMid ir (drvInp p)).1.cb := by
  have h1 := (hotW ir (drvInp p) (i + 1) ((drvInp p).headers.size - (i + 1))).cb
  rw [Nat.add_sub_cancel' hi] at h1
  have h3 := (oocW ir (drvInp p) 0 (drvInp p).info.coldOocDescs.size).cb
  rw [Nat.zero_add] at h3
  exact ((h1.trans (deoptW ir (drvInp p)).cb).trans h3).trans (walk_midPhase 0 ir (drvInp p) _).cb

/-- The stub a slice asks for is among the shared ones. -/
theorem stub_known (s : EmitState) (key : SharedStub) :
    (s.stubFor key).1.sharedStubs[key]? = some (s.stubFor key).2 := by
  unfold EmitState.stubFor
  split
  · rename_i h; exact h
  · exact Std.HashMap.getElem?_insert_self

theorem lone_local {gd : WindowGuardPlan} {op : IrOpView} {out : CodeBuf → CodeBuf} (h : LoneOp gd op out) : Local op := by
  cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩

/-- **A lone access.** -/
theorem ride_lone (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) {vm0 vmE : VmState}
    {st : PackedIrState} {m : X64Arch.MachineState × HostSide} {s e : EmitState} {sl : MachSlice} {g : WindowGuardPlan}
    (h : LoneOk ir plan i sl g) (hE : sl.startPc.toNat + 1 ≤ ((drvInp plan).block i).endPc.toNat) (w0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s)
    (hr : Rest ir plan fast i (slotOut ir (hotPlan (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat false false
      sl.startPc.toNat sl.cuConsumedBefore.toNat (loneIn ir plan i s sl g)) (sl.startPc.toNat + 1)
      (sl.cuConsumedBefore.toNat + 1) e)
    (ht : (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e) (G : Guest ir plan fast sys vm0 vmE st m.2)
    (C : Cur arch a ir plan fast vmE (offAt ir plan s) (((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat)
      sl.startPc.toNat st m.1.1) :
    (∃ (c : Nat) (st' : PackedIrState) (k : Nat) (m' : X64Arch.MachineState × HostSide), Goes ir sys c st st' ∧
      StepN (arch.oracleMachine H) k m m' ∧ Guest ir plan fast sys vm0 vmE st' m'.2 ∧
      Cur arch a ir plan fast vmE (offAt ir plan (slotOut ir (hotPlan (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat
        false false sl.startPc.toNat sl.cuConsumedBefore.toNat (loneIn ir plan i s sl g)))
        (((drvInp plan).block i).blockMaxCu.toNat - (sl.cuConsumedBefore.toNat + 1)) (sl.startPc.toNat + 1) st' m'.1.1) ∨
    Moves arch a ir plan fast H vm0 st m := by
  obtain ⟨out, ho⟩ := h.op
  have hF := X.cov.fits
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  obtain ⟨-, -, -, -, -, -, hb⟩ := X.layout hi
  have hcle := hr.cu_le
  generalize hbm : ((drvInp plan).block i).blockMaxCu.toNat = bmax at *
  generalize hcu0 : sl.cuConsumedBefore.toNat = cu at *
  have wt : Walk (fixedIds ir (drvInp plan)) e (hot ir (drvInp plan) (i + 1)).1 := by rw [ht]; unfold blockTail; infer_instance
  have w1 := hr.walk.trans wt
  have wL : Walk (fixedIds ir (drvInp plan)) s (loneIn ir plan i s sl g) := inferInstance
  have wO : Walk (fixedIds ir (drvInp plan)) (loneIn ir plan i s sl g) (slotOut ir (hotPlan (drvInp plan)) bmax false false
      sl.startPc.toNat cu (loneIn ir plan i s sl g)) := inferInstance
  have P := placed_block hF X.starts hi'
  have ext := P.ext_at (w0.trans (wL.trans wO)) w1
  have hwb := (P.good_at w0 ((wL.trans wO).trans w1)).wf
  -- the bytes
  have hf := h.fits
  unfold X64Xmm.singletonHeadFits at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨hp, hc⟩, -⟩ := hf
  rw [hbm, hcu0] at hc
  have href : (bmax - (cu + 1)).toUInt32.toNat = bmax - (cu + 1) := toUInt32_toNat_of_lt (by omega)
  have eL : (loneIn ir plan i s sl g).cb = saveBuf (loneSite s.cb g sl.startPc (bmax - (cu + 1)).toUInt32
      (s.stubFor (.singleton g.writable g.span)).2) (X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).save0 := by
    unfold loneIn
    rw [saveWindows_one _ _ h.save1, X64LayoutProofs.withCb_cb, X64DriverWalk.stubFor_cb, hbm, hcu0]
  have eO : (slotOut ir (hotPlan (drvInp plan)) bmax false false sl.startPc.toNat cu (loneIn ir plan i s sl g)).cb =
      out (loneIn ir plan i s sl g).cb := by
    unfold slotOut
    generalize loneIn ir plan i s sl g = z
    revert ho
    generalize ir.getSlot sl.startPc.toNat = op
    intro ho
    rcases z with ⟨tk, b⟩
    cases ho <;> rfl
  rw [eO, eL] at ext
  have hfront := w1.cb.trans (hot_grew_mid ir plan hi')
  rw [eO, eL] at hfront
  -- the stub
  have hk : (sMid ir (drvInp plan)).1.sharedStubs[SharedStub.singleton g.writable g.span]? =
      some (s.stubFor (.singleton g.writable g.span)).2 := by
    have t1 : TasksLe (s.stubFor (.singleton g.writable g.span)).1 (loneIn ir plan i s sl g) :=
      (by unfold loneIn loneSite; infer_instance : Walk 0 (s.stubFor (.singleton g.writable g.span)).1 (loneIn ir plan i s sl g)).tasks
    exact ((t1.trans (wO.trans w1).tasks).trans (hot_tasks_mid ir plan hi')).shared _ _ (stub_known s _)
  have hpc := C.pc
  have hfund := C.fund
  have hlt : sl.startPc.toNat < ir.numSlots := by have := X.block_end hi; omega
  have hcuS : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
  have hL : LiveIn arch a ir plan vmE (offAt ir plan s) st ((bmax - (cu + 1)).toUInt32.toNat + 1) m.1.1 := by
    rw [href, show bmax - (cu + 1) + 1 = bmax - cu by omega]
    exact ⟨C.rel, C.at_, C.inv.mem⟩
  rcases compiled_lone_live (H := H) (ms := m.1) (g := m.2) hF X.serves X.cfg_eq X.cov.wf.noGaps X.abi X.room X.img ho hp
    (by rw [UInt32.lt_iff_toNat_lt, href]; exact hc)
    h.save0 hwb hk ext hfront hpc (by rw [hpc]) G.valid hcuS (by rw [hpc]; exact hlt) C.cold hL with
    ⟨st', mt, k, g1, g2, g3, g4, g5, g6⟩ | ⟨vm', mt, k, g1, g2, g3⟩
  · have T : Took ir sys 1 st st' := .inl ⟨g1, rfl⟩
    have G' : Guest ir plan fast sys vm0 vmE st' m.2 :=
      G.step hcuS (by rw [hpc]; exact hlt) C.cold (by rw [hpc]; exact lone_local ho) T
    refine .inl ⟨1, st', k, (mt, m.2), T.goes, g5, G', ?_⟩
    rw [href] at g6
    have eoff : offAt ir plan (slotOut ir (hotPlan (drvInp plan)) bmax false false sl.startPc.toNat cu (loneIn ir plan i s sl g)) =
        x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (out (saveBuf (loneSite s.cb g sl.startPc
          (bmax - (cu + 1)).toUInt32 (s.stubFor (.singleton g.writable g.span)).2)
          (X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).save0)).bytes.size := by
      unfold offAt; rw [eO, eL]
    rw [eoff]
    refine ⟨by rw [g2, hpc], g4, ?_, g6.1, g6.2.1, ⟨g6.2.2, fun hq => G'.framePos X g6 (.inl hq)⟩⟩
    rw [g3, Arm64SliceSim.cu_pred_toInt (by omega)]; omega
  · exact .inr (halts_of_run X g1 hL g2 g3)

/-- **Every window item of a covered program is simulated.** -/
theorem rides (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) : Rides arch a ir plan fast H i := by
  intro vm0 vmE st m s s' e pc cu pc' cu' hit hE w0 hr ht _ G C
  cases hit with
  | lone sl g h => exact ride_lone X hi h hE w0 hr ht G C

/-- The same in every placement a syscall can leave. -/
theorem ridesAll (X : Setting arch a ir plan fast H) : RidesAll arch a ir plan fast H :=
  ⟨fun _ hi => rides X hi, fun L hL _ hi => rides (X.moved L hL) hi⟩

#trjitt_verify_axioms ride_lone
#trjitt_verify_axioms ridesAll

end Trjitt.Backend.X64ProgramSim
