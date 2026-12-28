import Trjitt.Backend.X64ProgramDefs

/-!
# A lone window access inside a block

`ride_lone` gives a positive guest path to the following PC with a corresponding
host state, or a general block exit (`Out`), which can itself continue execution.
The result specifies neither an exact guest step count nor a particular stub call.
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
open Trjitt.Backend.X64OpSimMem (MemInv FramePos)
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64RunSlots
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64EntryLive Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64ReturnSites Trjitt.Backend.PlanFlow Trjitt.Backend.X64ColdMacro
open Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.X64SingletonSim Trjitt.Backend.X64SingletonExit Trjitt.Backend.X64XmmProofs

variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}

/-- **What the host does at an item of block `i`** that ends at `pc'`, with `cu'` units used, behind which the emitter is in `s'`: it is there with
    the guest behind the item's operations, or the block is left. -/
def Rode (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (E : Nat → VmState → Int → PackedIrState → State → Prop)
    {sys : SyscallHandler} (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) (i : Nat) (vm0 vmE : VmState) (β : Int) (s' : EmitState)
    (pc pc' cu' : Nat) (st : PackedIrState) (m : X64Arch.MachineState × HostSide) : Prop :=
  (∃ (n : Nat) (st' : PackedIrState) (k : Nat) (m' : X64Arch.MachineState × HostSide), 1 ≤ n ∧ PPath ir sys n st st' ∧
    StepN (arch.oracleMachine H) k m m' ∧ Guest ir plan fast sys vm0 vmE st' m'.2 ∧
    Cur arch a ir plan fast vmE (offAt ir plan s') ((meterAt ir plan i).paid - cu' + β) (((drvInp plan).block i).blockMaxCu.toNat - cu') pc' st' m'.1.1 ∧
    Certified arch a ir plan vmE st' m'.1.1 ∧
    (X64MemCall.ValsHold ir ((drvInp plan).block i).startPc.toNat pc st.vm →
      X64MemCall.ValsHold ir ((drvInp plan).block i).startPc.toNat pc' st'.vm)) ∨
  Out arch a ir plan fast E H i vm0 vmE β st m

/-- The hot code lies in front of the shared stubs. -/
theorem hot_grew_mid (ir : PackedIrProg) (p : MachPlan) {i : Nat} (hi : i < (drvInp p).headers.size) :
    Grew (hot ir (drvInp p) (i + 1)).1.cb (sMid ir (drvInp p)).1.cb := by
  have h1 := (hotW ir (drvInp p) (i + 1) ((drvInp p).headers.size - (i + 1))).cb
  rw [Nat.add_sub_cancel' hi] at h1
  exact (h1.trans (deoptW ir (drvInp p)).cb).trans (walk_midPhase 0 ir (drvInp p) _).cb

/-- The stub a slice asks for is among the shared ones. -/
theorem stub_known (s : EmitState) (key : SharedStub) :
    (s.stubFor key).1.sharedStubs[key]? = some (s.stubFor key).2 := by
  unfold EmitState.stubFor
  split
  · rename_i h; exact h
  · exact Std.HashMap.getElem?_insert_self

theorem lone_local {gd : WindowGuardPlan} {op : IrOpView} {out : CodeBuf → CodeBuf} (h : LoneOp gd op out) : Local op := by
  cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩

/-- A fault within the first unit costs that unit. -/
theorem halt_cu {st : PackedIrState} {code : ExitCode} {vm : VmState} (P : Plain ir st) (hv : 0 < st.vm.cu.toInt) (hc : code ≠ .outOfCompute)
    (h : stepPackedIr ir sys st = .halt code vm) : vm.cu = st.vm.cu - 1 := by
  have key := step_poorer (sys := sys) (b := 1024) P.lt P.cold P.quiet hv (by decide)
  rw [h] at key
  have dry : ¬ Dry st.vm (.halt code vm) := fun ⟨v, h, _⟩ => by
    rcases h with h | ⟨_, _, h⟩ <;> cases h
    exact hc rfl
  revert key
  cases stepPackedIr ir sys (st.atCu 1024) with
  | cont t => rintro ⟨-, h⟩; cases h
  | halt c t => rintro ⟨-, h⟩; cases h; rfl
  | contSpan d t sv =>
    rintro ⟨-, -, -, h2, h3⟩
    by_cases hd : ((d + 1 : Nat) : Int) ≤ st.vm.cu.toInt
    · obtain ⟨_, h⟩ := h2 hd; cases h
    · exact absurd (h3 (by omega)) dry
  | haltSpan d c t sv =>
    rintro ⟨-, -, h2, h3⟩
    by_cases hd : ((d + 1 : Nat) : Int) ≤ st.vm.cu.toInt
    · obtain ⟨_, h⟩ := h2 hd; cases h
    · exact absurd (h3 (by omega)) dry

/-- A lone access is an operation behind its own guard. -/
theorem lone_guarded {gd : WindowGuardPlan} {op : IrOpView} {out : CodeBuf → CodeBuf} (h : LoneOp gd op out)
    (hs : gd.winSlot = 0) {F pc : Nat} : GuardedOp ir fast F #[] [gd] pc op := by
  have e : (0 : UInt8) = gd.winSlot := hs.symm
  have lo : ∀ off : Int16, gd.minOff = Int32.ofInt off.toInt → gd.minOff.toInt + ((0 : UInt16).toNat : Int) = off.toInt := fun off h => by
    rw [h]
    have h1 := off.toInt_lt
    have h2 := off.le_toInt
    rw [Int32.toInt_ofInt_of_le (by simp; omega) (by simp; omega)]; simp
  cases h with
  | load w d base off hbase G =>
    rw [e, ← G.base]
    exact .load gd (List.mem_singleton_self _) w d off 0 (lo off G.min) (by rw [G.span, width32]; simp)
  | storeReg w base src off _ hsrc G =>
    rw [e, ← G.base]
    exact .storeReg gd (List.mem_singleton_self _) w src hsrc off 0 (lo off G.min) (by rw [G.span, width32]; simp) G.wr
  | storeImm w base off imm _ G =>
    rw [e, ← G.base]
    exact .storeImm gd (List.mem_singleton_self _) w off 0 imm (lo off G.min) (by rw [G.span, width32]; simp) G.wr

/-- **A lone access.** -/
theorem ride_lone (X : Setting arch a ir plan fast H) {E : Nat → VmState → Int → PackedIrState → State → Prop} {i : Nat} (hi : i < plan.blocks.size)
    {vm0 vmE : VmState} {β : Int} {st : PackedIrState} {m : X64Arch.MachineState × HostSide} {s e : EmitState} {sl : MachSlice} {g : WindowGuardPlan}
    (h : LoneOk ir plan i sl g) (hE : sl.startPc.toNat + 1 ≤ ((drvInp plan).block i).endPc.toNat) (w0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s)
    (hr : Rest ir plan fast i (slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false
      sl.startPc.toNat sl.cuConsumedBefore.toNat (loneIn ir plan i s sl g)) (sl.startPc.toNat + 1)
      (sl.cuConsumedBefore.toNat + 1) e)
    (ht : (hot ir (drvInp plan) (i + 1)).1 = blockFinish ir plan i e)
    (hd : Strides ir ((drvInp plan).block i).startPc.toNat sl.startPc.toNat) (G : Guest ir plan fast sys vm0 vmE st m.2)
    (hm : Roomy β (((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat) st)
    (C : Cur arch a ir plan fast vmE (offAt ir plan s) ((meterAt ir plan i).paid - sl.cuConsumedBefore.toNat + β)
      (((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat) sl.startPc.toNat st m.1.1) (hK : Certified arch a ir plan vmE st m.1.1) :
    Rode arch a ir plan fast E H i vm0 vmE β (slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid
      false false sl.startPc.toNat sl.cuConsumedBefore.toNat (loneIn ir plan i s sl g)) sl.startPc.toNat (sl.startPc.toNat + 1)
      (sl.cuConsumedBefore.toNat + 1) st m := by
  obtain ⟨out, ho⟩ := h.op
  have hF := X.cov.fits
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  obtain ⟨-, -, hc27⟩ := X.cost_eq hi
  obtain ⟨hs1, hs2, -⟩ := X.small hi
  have hcle := hr.cu_le
  have hp29 : (meterAt ir plan i).paid.natAbs < 2 ^ 29 := by
    show ((meterAt ir plan i).charge - (meterAt ir plan i).phi).natAbs < 2 ^ 29; omega
  unfold Rode
  generalize hbm : ((drvInp plan).block i).blockMaxCu.toNat = cost at *
  generalize hpd : (meterAt ir plan i).paid = paid at *
  generalize hcu0 : sl.cuConsumedBefore.toNat = cu at *
  have wt : Walk (fixedIds ir (drvInp plan)) e (hot ir (drvInp plan) (i + 1)).1 := by rw [ht]; unfold blockFinish blockTail; infer_instance
  have wL : Walk (fixedIds ir (drvInp plan)) s (loneIn ir plan i s sl g) := inferInstance
  have wO : Walk (fixedIds ir (drvInp plan)) (loneIn ir plan i s sl g) (slotOut ir (hotPlan (drvInp plan)) paid false false
      sl.startPc.toNat cu (loneIn ir plan i s sl g)) := inferInstance
  have w1 := (hr.walk (w0.trans (wL.trans wO))).trans wt
  have P := placed_block hF X.starts hi'
  have ext := P.ext_at (w0.trans (wL.trans wO)) w1
  have hwb := (P.good_at w0 ((wL.trans wO).trans w1)).wf
  -- the bytes
  have hf := h.fits
  unfold X64Xmm.singletonHeadFits at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨hp, hc⟩, hf0⟩ := hf
  have hslot : g.winSlot = 0 := by
    revert hf0
    cases ir.getSlot sl.startPc.toNat <;> simp <;> intros <;> assumption
  have eL : (loneIn ir plan i s sl g).cb = saveBuf (loneSite s.cb g sl.startPc (paid - ((cu : Int) + 1))
      (s.stubFor (.singleton g.writable g.span)).2) (X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).save0 := by
    unfold loneIn
    rw [saveWindows_one _ _ h.save1, X64LayoutProofs.withCb_cb, X64DriverWalk.stubFor_cb, hpd, hcu0]
  have eO : (slotOut ir (hotPlan (drvInp plan)) paid false false sl.startPc.toNat cu (loneIn ir plan i s sl g)).cb =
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
  obtain ⟨HL, hI, hA⟩ := hK
  obtain ⟨m1, m2, -⟩ := hm
  have hL : LiveIn arch a ir plan vmE (offAt ir plan s) st (paid - ((cu : Int) + 1) + β + 1) m.1.1 := by
    rw [show paid - ((cu : Int) + 1) + β + 1 = paid - cu + β by omega]
    exact ⟨C.rel, C.at_, HL, hI⟩
  have P1 : Plain ir st := ⟨by rw [hpc]; exact hlt, C.cold, by rw [hpc]; exact (lone_local ho).2.1⟩
  rcases compiled_lone_live (H := H) (ms := m.1) (g := m.2) hF X.serves X.cfg_eq X.cov.wf.noGaps X.abi X.room X.img ho hp
    (show (paid - ((cu : Int) + 1)).natAbs < 2 ^ 30 by omega) (β := β) ⟨by omega, by omega⟩
    h.save0 hwb hk ext hfront hpc (by rw [hpc]) G.valid hcuS (by rw [hpc]; exact hlt) C.cold hL.1 hL.2.1 hI with
    ⟨st', mt, k, g1, g2, g3, g4, g5, g6a, g6b, HL', gM, gK⟩ | ⟨vm', mt, k, g1, g2⟩
  · have T : Took ir sys 1 st st' := .inl ⟨g1, rfl⟩
    have G' : Guest ir plan fast sys vm0 vmE st' m.2 :=
      G.step hcuS (by rw [hpc]; exact hlt) C.cold (by rw [hpc]; exact lone_local ho) T
    have g6 : LiveIn arch a ir plan vmE _ st' (paid - ((cu : Int) + 1) + β) mt.1 := ⟨g6a, g6b, HL', gM⟩
    refine .inl ⟨1, st', k, (mt, m.2), Nat.le_refl 1, .step P1 (by rw [hpc]; exact lone_local ho) T (.refl _), g5, G', ?_, ⟨HL', gM, fun c hc => ?_⟩, fun hV => by
      have hst1 : (ir.getSlot st.vm.pc).slotStride = 1 := by rw [hpc]; exact (lone_meta ho).1
      have hV' := X64MemCall.valsHold_step (hpc.symm ▸ hd) C.cold C.rel.1.2.1 (hpc.symm ▸ hV) T (by rw [g2, hst1])
      rwa [g2, hpc] at hV'⟩
    rotate_left
    · -- the saved pointer is the window's; a load kept the layout and the registers
      rw [show st'.vm.pc = sl.startPc.toNat + 1 by rw [g2, hpc]] at hc
      obtain ⟨c2, c4, c3⟩ := h.certs c hc
      obtain ⟨v2, gK⟩ := gK
      have hl := leaves_took (fast := fast) (F := ir.cfg.stackFrameSize) (gs := [g]) (sys := sys)
        (by rw [hpc]; exact lone_guarded ho hslot) X.cov.wf.noGaps G.valid hcuS (by rw [hpc]; exact hlt) C.cold T
      rw [hpc] at hl
      rcases List.mem_append.mp c3 with c3 | c3
      · obtain ⟨c3, c5⟩ := List.mem_filter.mp c3
        cases hwr : g.writable with
        | true => rw [hwr, ite_eq_left rfl] at c3; cases c3
        | false =>
          rw [hwr, ite_eq_right (by decide)] at c3
          obtain ⟨hwid, v1⟩ := gK hwr
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at c5
          have r := (hA c (by rw [hpc]; exact c3)).range
          refine ((hA c (by rw [hpc]; exact c3)).wider hwid).step c2 (v1 _ (fun e => ?_) fun _ e => c5.1 (xreg_inj r.2 h.save0 e)) hl
          have := congrArg Fin.val e
          rw [show (xreg c.reg).val = c.reg.toNat from Nat.mod_eq_of_lt r.2] at this
          have : c.reg.toNat = 6 := this
          omega
      · rw [List.flatMap_singleton] at c3
        unfold savedCert saveOf at c3
        rw [hslot] at c3
        simp only [beq_self_eq_true, ↓reduceIte] at c3
        split at c3
        · cases c3
        · rename_i hx
          rw [List.mem_singleton] at c3
          subst c3
          have hw := v2 (by simpa using hx)
          have hh : (Cert.win (hintAt ir plan sl.startPc.toNat).save0 g.baseReg g.minOff g.span g.writable).Holds ir.cfg HL' st mt.1 :=
            ⟨⟨c4, h.save0⟩, .inr ⟨X64WinProbeSite.winPtr_nowrap gM.mapped (hw.layout hl.1.1), hw⟩⟩
          exact hh.step c2 rfl hl
    have eoff : offAt ir plan (slotOut ir (hotPlan (drvInp plan)) paid false false sl.startPc.toNat cu (loneIn ir plan i s sl g)) =
        x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (out (saveBuf (loneSite s.cb g sl.startPc
          (paid - ((cu : Int) + 1)) (s.stubFor (.singleton g.writable g.span)).2)
          (X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).save0)).bytes.size := by
      unfold offAt; rw [eO, eL]
    rw [eoff]
    refine ⟨by rw [g2, hpc], g4, ?_, g6.1, g6.2.1, ⟨g6.2.2, fun hq => G'.framePos X g6 hq⟩⟩
    rw [g3, Arm64SliceSim.cu_pred_toInt (by omega)]; omega
  · right
    have hl := lone_local ho
    rcases g2 with ⟨g2, g3, g4⟩ | ⟨g3, g4⟩
    · have e : vm'.cu.toInt = st.vm.cu.toInt - 1 := by
        rw [halt_cu P1 (by omega) (by decide) g2, Arm64SliceSim.cu_pred_toInt (by omega)]
      refine .halts 0 k st _ vm' vm' (mt, m.2) (.refl _) P1 (.now g2) (.refl _ _) (by decide) (by decide) (live_steps X.abi X.room hL g1 g4) g1 rfl ?_
      unfold X64ColdSim.Told
      rw [e, ite_eq_left g3]; exact g4
    · exact .lost 0 k st (mt, m.2) (.refl _) P1 (.inl g3) (live_steps X.abi X.room hL g1 g4) g1 rfl ⟨_, g4⟩

#trjitt_verify_axioms ride_lone

end Trjitt.Backend.X64ProgramSim
