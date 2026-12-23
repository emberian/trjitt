import Trjitt.Backend.X64ColdSliceGuest
import Trjitt.Backend.X64PairSlots

/-!
# The replay of a slice the shared stepper has no words for

A macro priced by a comparison has no word, so `deoptNext` writes such a slice out again without its guards: every access goes through
the translating helper, a pair as its two accesses, and the units stay the ones the block paid for. `slow_body` runs that copy slot by slot, `slice_slow` from the
label the guards branch to up to the rejoin label. The end is the one of `slice_steps`.
-/

namespace Trjitt.Backend.X64ColdSlice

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
open Trjitt.Backend.X64ReturnSites Trjitt.Backend.PlanFlow Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64ColdBroke Trjitt.Backend.X64ColdMacro Trjitt.Backend.ColdOp
open Trjitt.Backend.X64ProgramSim hiding Cur
open Trjitt.Backend.X64Native (farOp nearOp Host CopyOp op_end_at pair_end_at)
open Trjitt.Backend.FrameGuest (frameFits)

/-! ## The slots -/

section Slots
variable {ir : PackedIrProg} {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} {gs : List WindowGuardPlan} {pc : Nat}

/-- An operation of a guarded slice, in the copy without the guards: an access that goes to the helper, or the operation as it was. -/
theorem slow_kind {op : IrOpView} (h : Behind ir fast F xmm gs pc op) (hb : ∀ g ∈ gs, g.baseReg.toNat < 11) (hp : Pairless op) :
    CopyOp op ∧ (∀ pc tgt, ¬ BranchTo pc tgt op) ∨ GuardedOp ir fast F xmm [] pc op ∧
      ∀ (p : MachPlan) (s : EmitState) (bmax cu : Nat), emitX64Op ir p s pc op bmax cu false false true = emitX64Op ir p s pc op bmax cu false false false none := by
  rcases h with h | h
  case inr => exact .inl ⟨.run (h.run (fast := false) (F := 0)), fun _ _ => by cases h with | div h _ => cases h <;> exact id | load => exact id⟩
  cases h with
  | alu h hs => exact .inr ⟨.alu h hs, fun p s b c => X64Native.run_emit s pc b c (.inl (.alu h hs))⟩
  | nop c => exact .inr ⟨.nop c, fun _ _ _ _ => rfl⟩
  | window ws wr base mo span hws => exact .inr ⟨.window ws wr base mo span hws, fun _ _ _ _ => rfl⟩
  | fusedOp h => exact .inr ⟨.fusedOp h, fun _ _ _ _ => by cases h <;> rfl⟩
  | fork h => exact .inr ⟨.fork h, fun _ _ _ _ => by cases h <;> rfl⟩
  | quot h => exact .inr ⟨.quot h, fun _ _ _ _ => by cases h <;> rfl⟩
  | frameLoad w d off => exact .inl ⟨.far rfl (.ldx w d 10 off (by decide)), fun _ _ => id⟩
  | frameStoreReg w r off hr => exact .inl ⟨.far rfl (.stx w 10 r off (by decide) hr), fun _ _ => id⟩
  | frameStoreImm w off imm => exact .inl ⟨.far rfl (.stImm w 10 off imm (by decide)), fun _ _ => id⟩
  | load g hg w d off delta => exact .inl ⟨.far rfl (.ldx w d g.baseReg off (hb g hg)), fun _ _ => id⟩
  | storeReg g hg w r hr off delta => exact .inl ⟨.far rfl (.stx w g.baseReg r off (hb g hg) hr), fun _ _ => id⟩
  | storeImm g hg w off delta imm => exact .inl ⟨.far rfl (.stImm w g.baseReg off imm (hb g hg)), fun _ _ => id⟩
  | pair | storePair => exact hp.elim

/-- The loop writes such an operation with `emitX64Op`. -/
theorem sliceOp_slow {env : SliceEnv} {cu : Nat} (s : EmitState) (hlt : pc < env.endPc) (h0 : env.win0Spilled = false) (h1 : env.win1Spilled = false)
    (hslow : env.forceSlowWin = true) (h : Behind ir fast F xmm gs pc (ir.getSlot pc)) :
    sliceOp ir env pc cu s.toEmitTasks s.cb = emitX64Op ir env.plan s pc (ir.getSlot pc) env.blockMaxCu cu false false true := by
  rcases h with h | h
  case inr => rw [sliceOp_trap s hlt h, h0, h1, hslow]
  rcases s with ⟨tk, b⟩
  generalize hop : ir.getSlot pc = op at h
  have mac : ∀ {k : MacroKind} {sp ct ca r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32}, ir.getSlot pc = .macroOp k sp ct ca r0 r1 r2 r3 a0 a1 →
      sliceOp ir env pc cu tk b = emitX64Op ir env.plan ⟨tk, b⟩ pc (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) env.blockMaxCu cu false false true := fun e => by
    rw [X64OpSimMacro.sliceOp_macro hlt e, h0, h1, hslow]
  cases h with
  | fusedOp h => cases h <;> exact mac hop
  | fork h | quot h => cases h <;> exact mac hop
  | pair | storePair => exact mac hop
  | alu h _ =>
    clear mac
    unfold sliceOp
    rw [emitX64SliceBody.go]
    simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte, hslow, hop, h0, h1]
    cases h with
    | reg64 op d src hp => cases op <;> first | exact hp.elim | rfl
    | reg32 op d src hp => cases op <;> first | exact hp.elim | rfl
    | imm64 op d imm hp => cases op <;> first | exact hp.elim | rfl
    | imm32 op d imm hp => cases op <;> first | exact hp.elim | rfl
    | udiv64 q | udiv32 q => cases q <;> rfl
    | _ => rfl
  | frameLoad w | frameStoreReg w =>
    clear mac
    unfold sliceOp
    rw [emitX64SliceBody.go]
    simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte, hslow, hop, h0, h1]
    cases w <;> rfl
  | _ =>
    clear mac
    unfold sliceOp
    rw [emitX64SliceBody.go]
    simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte, hslow, hop, h0, h1]
    rfl

end Slots

/-! ## The copy -/

section Sim
variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys} {vmE : VmState}

/-- What the emitter's loop is told for the copy. -/
abbrev slowEnv (ir : PackedIrProg) (plan : MachPlan) (e bmax : Nat) : SliceEnv := ⟨(drvInp plan).info, e, bmax, false, false, true, #[]⟩

/-- **The copy, slot by slot.** The host is behind the last slot with the guest behind the slice, or the guest halts at an access and the
    host is back in the C caller. -/
theorem slow_body (X : Setting arch a ir plan fast H) {S0 S1 : EmitState}
    (P : Placed (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      (drvTargets ir (drvInp plan)) (fixedIds ir (drvInp plan)) (dynEnd ir plan) S0 S1)
    (hT : TasksLe S1 (sExit ir (drvInp plan))) {bmax e s0 : Nat} (hb : bmax < 2 ^ 31) (he : e ≤ ir.numSlots) {gs : List WindowGuardPlan}
    (base : ∀ g ∈ gs, g.baseReg.toNat < 11)
    (ops : ∀ q, Strides ir s0 q → q < e → (∃ xm, Behind ir fast ir.cfg.stackFrameSize xm gs q (ir.getSlot q)) ∧ (Pairless (ir.getSlot q) ∨ ∃ i t, PairAt ir q i t)) :
    ∀ (f : Nat) (s : EmitState) (st : PackedIrState) (m : X64Arch.MachineState × HostSide) (cu : Nat),
    Walk (fixedIds ir (drvInp plan)) S0 s →
    Walk (fixedIds ir (drvInp plan)) (goE ir (slowEnv ir plan e bmax) st.vm.pc cu f s.toEmitTasks s.cb) S1 →
    Strides ir s0 st.vm.pc → Strides ir st.vm.pc e → e - st.vm.pc < f → cu + blockCuSum ir st.vm.pc e ≤ bmax →
    PackedIrStateValid st → Cacheless ir st → st.coldMidBlock = false → ((bmax - cu : Nat) : Int) ≤ st.vm.cu.toInt →
    Host arch a ir plan fast vmE (offAt ir plan s) (bmax - cu) st m.1.1 →
    (∃ (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), Within ir sys e st st' ∧ StepN (arch.oracleMachine H) k m (mt, m.2) ∧
      X64ProgramSim.Cur arch a ir plan fast vmE (offAt ir plan (goE ir (slowEnv ir plan e bmax) st.vm.pc cu f s.toEmitTasks s.cb))
        (bmax - (cu + blockCuSum ir st.vm.pc e)) e st' mt.1) ∨
    ∃ (code : ExitCode) (vm vm' : VmState) (mt : X64Arch.MachineState) (k : Nat), Fated ir sys code vm' st ∧ Alike code vm vm' ∧
      StepN (arch.oracleMachine H) k m (mt, m.2) ∧ code ≠ .ok ∧ HaltRel a code vm mt.1 := by
  have hF := X.cov.fits
  intro f
  induction f with
  | zero => intro _ _ _ _ _ _ _ _ h; omega
  | succ f ih =>
    intro s st m cu w wE hd hl hf hc hv hca hcold hfund C
    by_cases hlt : st.vm.pc < e
    case neg =>
      have hpc : st.vm.pc = e := by have := hl.le; omega
      rw [go_done ir _ _ _ _ _ _ (Nat.le_of_not_lt hlt), blockCuSum_of_ge ir (Nat.le_of_not_lt hlt)]
      exact .inl ⟨st, m.1, 0, .stop hpc, .zero _, ⟨hpc, hcold, hfund, C.rel, C.at_, C.inv⟩⟩
    obtain ⟨⟨xm, hg⟩, hp⟩ := ops _ hd hlt
    have hst := (behind_meta hg).1
    have hc1 : 1 ≤ opCuMax (ir.getSlot st.vm.pc) := (behind_meta hg).2.1
    have hn : st.vm.pc < ir.numSlots := by omega
    have hcu0 : ¬ st.vm.cu ≤ 0 := by
      rw [blockCuSum_of_lt ir hlt] at hc
      have ec : opCuMax (ir.getSlot st.vm.pc) = (ir.getSlot st.vm.pc).maxCu := rfl
      rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
    rw [go_succ ir _ _ _ _ _ _ hlt, opSlotAdvance_eq_slotSpan, sliceOp_slow s hlt rfl rfl rfl hg] at wE ⊢
    rw [blockCuSum_of_lt ir hlt] at hc ⊢
    rw [hst] at hc ⊢
    have ec : opCuMax (ir.getSlot st.vm.pc) = (ir.getSlot st.vm.pc).maxCu := rfl
    rw [← ec, ← Nat.add_assoc] at hc ⊢
    obtain ⟨y, hy⟩ : ∃ y, y = emitX64Op ir (drvInp plan).info s st.vm.pc (ir.getSlot st.vm.pc) bmax cu false false true := ⟨_, rfl⟩
    rw [show emitX64Op ir (slowEnv ir plan e bmax).plan s st.vm.pc (ir.getSlot st.vm.pc) (slowEnv ir plan e bmax).blockMaxCu cu false false true = y from hy.symm] at wE ⊢
    have wy : Walk (fixedIds ir (drvInp plan)) s y := by rw [hy]; infer_instance
    have wY : Walk (fixedIds ir (drvInp plan)) y S1 := (walk_goE ir _ _ _ _ _ _ (.refl _ _)).trans wE
    -- one slot
    have one : (∃ (c : Nat) (st1 : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), Took ir sys c st st1 ∧ StepN (arch.oracleMachine H) k m (mt, m.2) ∧
          X64ProgramSim.Cur arch a ir plan fast vmE (offAt ir plan y) (bmax - (cu + opCuMax (ir.getSlot st.vm.pc))) (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) st1 mt.1) ∨
        ∃ (code : ExitCode) (vm vm' : VmState) (mt : X64Arch.MachineState) (k : Nat), Fated ir sys code vm' st ∧ Alike code vm vm' ∧
          StepN (arch.oracleMachine H) k m (mt, m.2) ∧ code ≠ .ok ∧ HaltRel a code vm mt.1 := by
      rcases hp with hp | ⟨i, t, hp⟩
      rotate_left
      · have h2 := hp.halves X.cov.wf.toPackedIrWf X.cov.wf.operands hn
        rw [h2.span.2.2] at hc ⊢
        rw [h2.span.1]
        rcases pair_end_at (m := m) X hv hca P hT w hb (by omega) hp hy wY hn hcold hfund C with ⟨st1, mt, k, t1, t2, C1⟩ | ⟨code, vm, vm', mt, k, r1, r2, r3, r4, r5⟩
        · exact .inl ⟨2, st1, mt, k, t1, t2, C1⟩
        · exact .inr ⟨code, vm, vm', mt, k, .now r1, r2, r4, r3, r5⟩
      rcases slow_kind hg base hp with ⟨hq, hfar⟩ | ⟨hq, hem⟩
      · have h1 := (X64Native.copyOp_unit hq).1
        rcases op_end_at (m := m) (op := ir.getSlot st.vm.pc) X hv P w hb (by omega) rfl hy wY hq hn hcold hfund C with
          ⟨c, st1, mt, k, t1, t2, -, C1, -⟩ | ⟨_, tgt, _, _, _, _, _, t3, _⟩ | hh
        · exact .inl ⟨c, st1, mt, k, t1, t2, by rw [h1]; exact C1⟩
        · exact absurd t3 (hfar _ _)
        · obtain ⟨code, vm', mt, k, r1, r2, r3⟩ := runHalt_haltRel hF X.abi X.room X.img hT hh
          exact .inr ⟨code, vm', vm', mt, k, .now (.now r1), .refl _ _, r2, stepPackedIr_slot_not_ok hcold (X64Native.copyOp_local hq).2.2.2 (X64Native.copyOp_local hq).2.1 r1, r3⟩
      · have he' := hy.trans (hem (drvInp plan).info s bmax cu)
        have en : bmax - cu = bmax - (cu + opCuMax (ir.getSlot st.vm.pc)) + opCuMax (ir.getSlot st.vm.pc) := by omega
        have ext := P.ext_at (w.trans wy) wY
        rw [he'] at ext ⊢
        obtain ⟨HL, hI⟩ := C.inv.mem
        have hrel := C.rel
        rw [en] at hrel hfund
        obtain ⟨c, st1, mt, k, t1, t2, t3, t4, t5, t6, t7, t8, -⟩ := guarded_host (sys := sys) (plan := (drvInp plan).info) (gs := [])
          (bmax := bmax) (cuB := cu) (tk := s.toEmitTasks) (b := s.cb) (w0 := false) (w1 := false) hq X.cov.wf.noGaps rfl (by
            have : s.targets = drvTargets ir (drvInp plan) := w.targets.trans P.targets
            show s.targets.frameBias = _; rw [this]; rfl) (x64FrameBias_bound _ _) X.image.len hv hca hcold hn hfund hrel hI C.inv.frame
          (fun _ h => absurd h List.not_mem_nil) (P.good_at w (wy.trans wY)).wf X.image.wf ext C.at_
        exact .inl ⟨c, st1, mt, k, t1, X64Arch.stepN_oracle_of_machine arch H m.2 t2, ⟨t3, t4, by omega, t6, t7, ⟨HL, t8⟩,
          fun hq' => framePos_of hI t8 (stepPackedIr_r10 X.cov.wf.operands hcold (guarded_r10 hq) (cont_of_took t1)) (C.inv.frame hq')⟩⟩
    rcases one with ⟨c, st1, mt, k, t1, t2, C1⟩ | h
    case inr => exact .inr h
    have hp1 := C1.pc
    have hd1 : Strides ir s0 st1.vm.pc := by rw [hp1, ← hst]; exact hd.snoc
    have hl1 : Strides ir st1.vm.pc e := by rw [hp1, ← hst]; exact X64Native.strides_next hl hlt
    have hsp := slotSpan_pos (ir.getSlot st.vm.pc)
    rw [← hp1] at wE hc ⊢
    rcases ih y st1 (mt, m.2) _ (w.trans wy) wE hd1 hl1 (by omega) hc (valid_took hv t1) (hca.took t1) C1.cold C1.fund (Cursor.host C1) with
      ⟨st', mu, k', u1, u2, u3⟩ | ⟨code, vm, vm', mu, k', u1, u0, u2, u3⟩
    · exact .inl ⟨st', mu, _, .step hlt t1 u1, t2.trans u2, u3⟩
    · exact .inr ⟨code, vm, vm', mu, _, .later t1 u1, u0, t2.trans u2, u3⟩

/-- **The code of a replay the stepper does not take**: the slice again without its guards, the repair and the jump back. -/
theorem copy_split {l1 : List ColdDeoptTask} {d : ColdDeoptTask} (ho : d.loopOoc = none)
    (hno : linearDeoptEnd ir d.startPc.toNat d.endPc.toNat = d.endPc.toNat → runTakes ir d.startPc.toNat d.endPc.toNat 0 = false) :
    ∃ x : EmitState, x.cb = (entrySt ir plan l1 d).cb ∧ Walk (fixedIds ir (drvInp plan)) (entrySt ir plan l1 d) x ∧
      deoptNext ir (drvInp plan) d (deoptAt ir plan l1) = (repairReplay (goE ir (slowEnv ir plan d.endPc.toNat d.blockMaxCu.toNat) d.startPc.toNat
        d.cuConsumedBefore.toNat (d.endPc.toNat - d.startPc.toNat + 1) x.toEmitTasks x.cb) (hintOf ir plan d)).withCb fun b => emitJmpRelaxFixup b d.rejoinTgt := by
  rw [deoptNext_split ir (drvInp plan) d (deoptAt ir plan l1) ho]
  show ∃ x : EmitState, _ ∧ _ ∧ deoptTail ir (drvInp plan) d (entrySt ir plan l1 d) = _
  by_cases he : linearDeoptEnd ir d.startPc.toNat d.endPc.toNat = d.endPc.toNat
  · have hc : ((entrySt ir plan l1 d).appendColdRun ir d.startPc.toNat d.endPc.toNat 0).2.2 = false := by
      rcases entrySt ir plan l1 d with ⟨⟨_, _, _, _, _, _, _, crp, _, _⟩, _⟩
      unfold EmitState.appendColdRun
      split
      case isFalse => rfl
      rename_i hr
      simp only [EmitState.offerColdRun, ColdOp.appendAt_eq]
      exact (go_takes ir _ _ _ crp (ColdOp.ColdPool.init 0) _ 0).trans (runTakes_no hr (hno he))
    refine ⟨((entrySt ir plan l1 d).appendColdRun ir d.startPc.toNat d.endPc.toNat 0).1, ?_, inferInstance, ?_⟩
    · exact X64DriverWalk.appendColdRun_cb _ _ _ _ _
    · unfold deoptTail
      dsimp only
      rw [ite_eq_left (beq_iff_eq.mpr he), ite_eq_right (by rw [hc]; decide), emitX64SliceBody_eq]
  · refine ⟨entrySt ir plan l1 d, rfl, .refl _ _, ?_⟩
    unfold deoptTail
    dsimp only
    simp only [beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, ↓reduceIte, emitX64SliceBody_eq]

/-- **The unguarded copy of a slice**, from the label its guards branch to. -/
theorem slice_slow (X : Setting arch a ir plan fast H) {l1 l2 : List ColdDeoptTask} {d : ColdDeoptTask}
    (hl : (sHot ir (drvInp plan)).coldDeopts.toList = l1 ++ d :: l2) (ho : d.loopOoc = none)
    (hno : runTakes ir d.startPc.toNat d.endPc.toNat 0 = false)
    (hc : d.cuConsumedBefore.toNat + blockCuSum ir d.startPc.toNat d.endPc.toNat ≤ d.blockMaxCu.toNat) (hb : d.blockMaxCu.toNat < 2 ^ 31) {F : Nat}
    (hfit : ∀ f ∈ (hintOf ir plan d).repair, f.xmm.toNat < 16 ∧ frameFits F .b8 f.off = true) {gs : List WindowGuardPlan}
    (base : ∀ g ∈ gs, g.baseReg.toNat < 11) (hend : d.endPc.toNat ≤ ir.numSlots) (lands : Strides ir d.startPc.toNat d.endPc.toNat)
    (ops : ∀ q, Strides ir d.startPc.toNat q → q < d.endPc.toNat → (∃ xm, Behind ir fast ir.cfg.stackFrameSize xm gs q (ir.getSlot q)) ∧ (Pairless (ir.getSlot q) ∨ ∃ i t, PairAt ir q i t))
    {t : PackedIrState} {s : State} (hpc : t.vm.pc = d.startPc.toNat) (hcold : t.coldMidBlock = false) (hv : PackedIrStateValid t) (hca : Cacheless ir t)
    (hfund : ((d.blockMaxCu.toNat - d.cuConsumedBefore.toNat : Nat) : Int) ≤ t.vm.cu.toInt)
    (hfr : fast = true → FramePos ir.cfg.stackFrameSize t) (hF : (hintOf ir plan d).repair ≠ [] → ∀ t1, Within ir sys d.endPc.toNat t t1 → FramePos F t1)
    (hL : LiveIn arch a ir plan vmE (finalAt ir plan d.targetId.toNat) t (d.blockMaxCu.toNat - d.cuConsumedBefore.toNat) s) :
    X64Arch.OReach arch H s (SliceEnd arch a ir plan sys vmE (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase) d t) := by
  have h := X.cov.fits
  obtain ⟨P, lab, hT⟩ := task_placed h X.starts hl ho
  have rej := task_rejoin h (d := d) (Array.mem_toList_iff.mp (by rw [hl]; exact List.mem_append_right _ List.mem_cons_self))
  -- the emission
  obtain ⟨x, ecb, wx, eN⟩ := copy_split (ir := ir) (plan := plan) (l1 := l1) (d := d) ho fun _ => hno
  obtain ⟨y, hy⟩ : ∃ y, y = goE ir (slowEnv ir plan d.endPc.toNat d.blockMaxCu.toNat) d.startPc.toNat d.cuConsumedBefore.toNat
    (d.endPc.toNat - d.startPc.toNat + 1) x.toEmitTasks x.cb := ⟨_, rfl⟩
  rw [← hy] at eN
  have wy : Walk (fixedIds ir (drvInp plan)) x y := by rw [hy]; exact walk_goE ir _ _ _ _ _ _ (.refl _ _)
  have wr : Walk (fixedIds ir (drvInp plan)) y (repairReplay y (hintOf ir plan d)) := inferInstance
  have wj : Walk (fixedIds ir (drvInp plan)) (repairReplay y (hintOf ir plan d)) (deoptNext ir (drvInp plan) d (deoptAt ir plan l1)) := by
    rw [eN]; infer_instance
  have hx' : X64Ext (emitJmpRelaxFixup (repairReplay y (hintOf ir plan d)).cb d.rejoinTgt) (compileX64CodeBuf ir plan).1 := by
    have := P.ext; rwa [eN, X64LayoutProofs.withCb_cb] at this
  obtain ⟨h1, h2, h3⟩ := hL
  intro g pos
  have B := slow_body X P hT hb hend base ops (d.endPc.toNat - d.startPc.toNat + 1) x t ((s, pos), g) d.cuConsumedBefore.toNat wx
    (by rw [hpc, ← hy]; exact wr.trans wj) (by rw [hpc]; exact .refl _) (by rw [hpc]; exact lands) (by rw [hpc]; exact Nat.lt_succ_self _)
    (by rw [hpc]; exact hc) hv hca hcold hfund ⟨h1, by unfold offAt; rw [ecb, ← lab]; exact h2, h3, hfr⟩
  rw [hpc, ← hy] at B
  rcases B with ⟨t1, mt, k, u1, u2, C1⟩ | ⟨code, vm, vm', mt, k, u1, u0, u2, u3⟩
  · rw [← Nat.sub_sub] at C1
    obtain ⟨k', mu, r1, r2, r3⟩ := repair_run (H := H) (vmE := vmE) (ret := RetAt ir plan a.codeBase) (thunk := ThunkAt ir plan a.codeBase) h
      (((wx.trans wy).targets).trans P.targets) (P.cur (wx.trans wy) (wr.trans wj)) (P.cur ((wx.trans wy).trans wr) wj) hx' rej X.cfg_eq
      X.cov.wf.noGaps (fun hne => hF hne t1 u1) hfit ⟨C1.rel, C1.at_, C1.inv.mem⟩ g mt.2
    exact ⟨_, mu, u2.trans r1, .inl ⟨t1, u1, C1.cold, C1.fund, r2⟩, r3⟩
  · exact ⟨k, (mt, g), u2, .inr ⟨code, vm, vm', u1, u0, u3.1, u3.2⟩, rfl⟩

end Sim

#trjitt_verify_axioms slow_body
#trjitt_verify_axioms copy_split
#trjitt_verify_axioms slice_slow

end Trjitt.Backend.X64ColdSlice
