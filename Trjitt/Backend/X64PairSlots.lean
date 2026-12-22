import Trjitt.Backend.X64NativeSlots

/-!
# Paired accesses in a copy without window guards

A copy without guards takes a pair apart: the first access, then the one in the slot behind the macro, each through the translating helper
and with a fault stub of its own. `pair_first` and `pair_join` run them one after the other, `pair_end_at` both. The first is simulated in the program that has it in the macro's slot; the second
is the program's own slot (`op_end_at`). What the two did to the guest is the macro's one step, because the pair is its two words
(`MacroAt.sem`). A fault of the second access leaves the first one done.
-/

namespace Trjitt.Backend.X64Native

open Trjitt.Backend.X64ColdMacro (HaltsAt Alike Cacheless MacroAt Matches PairAt pairInsns storePairInsns pairToks storePairToks pair_sound storePair_sound slot_ne_lt)
open Trjitt.Backend.X64ColdSim (runToks runToks_not_ok)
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
open Trjitt.Backend.X64ReturnSites Trjitt.Backend.PlanFlow Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64OpSimLatch Trjitt.Backend.ColdOp

theorem _root_.Trjitt.Backend.X64ColdMacro.PairAt.macro {ir : PackedIrProg} {pc : Nat} {i : Insn} {t : Token × Token} (h : PairAt ir pc i t) (hw : PackedIrWf ir) (hop : OperandWf ir)
    (lt : pc < ir.numSlots) : MacroAt ir pc [t.1, t.2] := by
  obtain ⟨j, h, e1, e2⟩ := h
  have e : ([i, j] : List Insn).mapM (encodeColdInsn ir.version) = some [t.1, t.2] := by simp [List.mapM_cons, e1, e2]
  rcases h with h | h
  · exact pair_sound hw hop lt (by unfold pairToks; rw [h]; exact e)
  · exact storePair_sound hw hop lt (by unfold storePairToks; rw [h]; exact e)

theorem alloc_withCb (s : EmitState) (f : CodeBuf → CodeBuf) (pc : UInt32) (n : Nat) (c : ExitCode) (len kind : UInt8) :
    (s.withCb f).allocFaultStub pc n c len kind = ((s.allocFaultStub pc n c len kind).1.withCb f, (s.allocFaultStub pc n c len kind).2) := rfl

theorem withCb_withCb (s : EmitState) (f g : CodeBuf → CodeBuf) : (s.withCb f).withCb g = s.withCb fun b => g (f b) := rfl

section Emit
variable {ir : PackedIrProg} {p : MachPlan} {s : EmitState} {pc bmax cu : Nat}

/-- A load behind the helper. -/
def farLoad (T : FixedTargets) (id : UInt32) (d b : Sbpf.Reg) (off : Int16) (cb : CodeBuf) : CodeBuf := emitX64SlowLoad cb .b8 d b off T.translateLoad id

/-- A store behind the helper, with `n` units given back around it. -/
def farStore (T : FixedTargets) (n : Nat) (id : UInt32) (b r : Sbpf.Reg) (off : Int16) (cb : CodeBuf) : CodeBuf :=
  let cb := if n == 0 then cb else emitAlu64ri32 cb .add x64Cu (Int32.ofInt n)
  let cb := emitX64SlowStoreReg cb .b8 b r off T.translateStore id
  if n == 0 then cb else emitAlu64ri32 cb .sub x64Cu (Int32.ofInt n)

theorem emit_ldx {d b : Sbpf.Reg} {off : Int16} : emitX64Op ir p s pc (.ldx .b8 d b off) bmax cu false false false none =
    (s.allocFaultStub pc.toUInt32 (bmax - min bmax (cu + 1)) .accessViolation 8 faultKindLoadAv).1.withCb
      (farLoad s.targets (s.allocFaultStub pc.toUInt32 (bmax - min bmax (cu + 1)) .accessViolation 8 faultKindLoadAv).2 d b off) := rfl

theorem emit_winLoad {ws : UInt8} {d b : Sbpf.Reg} {off : Int16} {dt : UInt16} : emitX64Op ir p s pc (.fastWinLoad ws .b8 d b off dt) bmax cu false false true =
    (s.allocFaultStub pc.toUInt32 (bmax - min bmax (cu + 1)) .accessViolation 8 faultKindLoadAv).1.withCb
      (farLoad s.targets (s.allocFaultStub pc.toUInt32 (bmax - min bmax (cu + 1)) .accessViolation 8 faultKindLoadAv).2 d b off) := rfl

theorem emit_stx {b r : Sbpf.Reg} {off : Int16} : emitX64Op ir p s pc (.stx .b8 b r off) bmax cu false false false none =
    (s.allocFaultStub pc.toUInt32 0 .accessViolation 8 faultKindStoreAv).1.withCb
      (farStore s.targets (bmax - min bmax (cu + 1)) (s.allocFaultStub pc.toUInt32 0 .accessViolation 8 faultKindStoreAv).2 b r off) := rfl

theorem emit_winStore {ws : UInt8} {b r : Sbpf.Reg} {off : Int16} {dt : UInt16} : emitX64Op ir p s pc (.fastWinStoreReg ws .b8 b r off dt) bmax cu false false true =
    (s.allocFaultStub pc.toUInt32 0 .accessViolation 8 faultKindStoreAv).1.withCb
      (farStore s.targets (bmax - min bmax (cu + 1)) (s.allocFaultStub pc.toUInt32 0 .accessViolation 8 faultKindStoreAv).2 b r off) := rfl

theorem emit_loadPair {ws r1 r2 r3 ws' t b : UInt8} {a0 a1 : UInt32} {off : Int16} {dt : UInt16} (ht : ir.getSlot (pc + 1) = .fastWinLoad ws' .b8 t b off dt) :
    emitX64Op ir p s pc (.macroOp .winLoadPair64 2 2 2 ws r1 r2 r3 a0 a1) bmax cu false false true =
      let x := s.allocFaultStub pc.toUInt32 (bmax - min bmax (cu + 1)) .accessViolation 8 faultKindLoadAv
      let y := x.1.allocFaultStub (pc + 1).toUInt32 (bmax - min bmax (cu + 2)) .accessViolation 8 faultKindLoadAv
      y.1.withCb fun cb => farLoad s.targets y.2 r2 b off (farLoad s.targets x.2 r1 b (Int16.ofInt (off.toInt - 8)) cb) := by
  unfold emitX64Op
  simp only [ht]
  rfl

theorem emit_storePair {ws r1 r2 r3 ws' t b : UInt8} {a0 a1 : UInt32} {off : Int16} {dt : UInt16} (ht : ir.getSlot (pc + 1) = .fastWinStoreReg ws' .b8 b t off dt) :
    emitX64Op ir p s pc (.macroOp .winStorePair64 2 2 2 ws r1 r2 r3 a0 a1) bmax cu false false true =
      let x := s.allocFaultStub pc.toUInt32 0 .accessViolation 8 faultKindStoreAv
      let y := x.1.allocFaultStub (pc + 1).toUInt32 0 .accessViolation 8 faultKindStoreAv
      y.1.withCb fun cb => farStore s.targets (bmax - min bmax (cu + 2)) y.2 b r2 off
        (farStore s.targets (bmax - min bmax (cu + 1)) x.2 b r1 (Int16.ofInt (off.toInt - 8)) cb) := by
  unfold emitX64Op
  simp only [ht]
  rfl

end Emit

/-- What the emitter makes of it without guards: the first access, then the slot behind. -/
theorem _root_.Trjitt.Backend.X64ColdMacro.PairAt.emit {ir : PackedIrProg} {pc : Nat} {i : Insn} {t : Token × Token} (h : PairAt ir pc i t) (p : MachPlan) (s : EmitState) (bmax cu : Nat) :
    emitX64Op ir p s pc (ir.getSlot pc) bmax cu false false true =
      emitX64Op ir p (emitX64Op ir p s pc (IrOpView.ofInsn i) bmax cu false false false none) (pc + 1) (ir.getSlot (pc + 1)) bmax (cu + 1) false false true := by
  obtain ⟨j, h, -, -⟩ := h
  rcases h with h | h
  · unfold pairInsns at h
    split at h
    case h_2 => cases h
    rename_i hs
    split at h
    case h_2 => cases h
    rename_i ht
    split at h
    case isFalse => cases h
    rename_i hq
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    obtain ⟨rfl, -⟩ := hq
    cases h
    rw [hs, emit_loadPair ht, ht, emit_winLoad, show IrOpView.ofInsn (.ldx _ _ _ _) = .ldx _ _ _ _ from rfl, emit_ldx, alloc_withCb]
    dsimp only
    rw [withCb_withCb]
    rfl
  · unfold storePairInsns at h
    split at h
    case h_2 => cases h
    rename_i hs
    split at h
    case h_2 => cases h
    rename_i ht
    split at h
    case isFalse => cases h
    rename_i hq
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    obtain ⟨rfl, -⟩ := hq
    cases h
    rw [hs, emit_storePair ht, ht, emit_winStore, show IrOpView.ofInsn (.stx _ _ _ _) = .stx _ _ _ _ from rfl, emit_stx, alloc_withCb]
    dsimp only
    rw [withCb_withCb]
    rfl

/-- The two accesses as operations of a copy. -/
structure Halves (ir : PackedIrProg) (pc : Nat) (i : Insn) (op1 : IrOpView) : Prop where
  is1   : IrOpView.ofInsn i = op1
  fits1 : ∀ {tok : Token}, encodeColdInsn ir.version i = some tok → FitsNibbles i
  run1  : RunOp false 0 op1
  cost1 : opCuMax op1 = 1 ∧ op1.slotSpan = 1
  wf1   : op1.WellFormed
  ok1   : op1.operandOk ir.version ir.numSlots pc = true
  home1 : ∀ xmm, FrameHome xmm pc op1
  /-- It needs nothing of the program but version and configuration. -/
  same1 : ∀ (ir' : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState), ir'.version = ir.version → ir'.cfg = ir.cfg →
    stepOpView ir' sys op1 st false = stepOpView ir sys op1 st false
  emit1 : ∀ (ir' : PackedIrProg) (p : MachPlan) (s : EmitState) (bmax cu : Nat),
    emitX64Op ir' p s pc op1 bmax cu false false false none = emitX64Op ir p s pc op1 bmax cu false false false none
  goes1 : ∀ t, ¬ BranchTo pc t op1
  far2  : farOp (ir.getSlot (pc + 1)) = true
  copy2 : CopyOp (ir.getSlot (pc + 1))
  loc   : Local (ir.getSlot pc)
  span  : (ir.getSlot pc).slotSpan = 2 ∧ (ir.getSlot pc).slotStride = 2 ∧ opCuMax (ir.getSlot pc) = 2

theorem fin10 {r : UInt8} (h : r.toNat < 10) : ∃ f : Fin 10, r = f.val.toUInt8 := ⟨⟨r.toNat, h⟩, UInt8.toNat_inj.mp (by simp)⟩

theorem _root_.Trjitt.Backend.X64ColdMacro.PairAt.halves {ir : PackedIrProg} {pc : Nat} {i : Insn} {t : Token × Token} (h : PairAt ir pc i t) (hw : PackedIrWf ir) (hop : OperandWf ir)
    (lt : pc < ir.numSlots) : Halves ir pc i (IrOpView.ofInsn i) := by
  obtain ⟨j, h, -, -⟩ := h
  have ho := hop pc lt
  rcases h with h | h
  · unfold pairInsns at h
    split at h
    case h_2 => cases h
    rename_i ws r1 r2 r3 a0 a1 hs
    split at h
    case h_2 => cases h
    rename_i ws' t base off dt ht
    split at h
    case isFalse => cases h
    rename_i hq
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    obtain ⟨rfl, -⟩ := hq
    cases h
    have ho2 := hop _ (slot_ne_lt hw (k := pc + 1) (by rw [ht]; simp))
    rw [hs] at ho; rw [ht] at ho2
    have rg : r1.toNat < 10 ∧ t.toNat < 10 ∧ base.toNat < 11 := by
      simp only [IrOpView.operandOk, macroOperandOk, wregOk, rregOk, winSlotOk, Bool.and_eq_true, decide_eq_true_eq] at ho ho2
      omega
    obtain ⟨g1, g2, g3⟩ := rg
    obtain ⟨f1, rfl⟩ := fin10 g1
    obtain ⟨f2, rfl⟩ := fin10 g2
    exact
      { is1 := rfl, fits1 := X64ColdSim.RegsIn.fits (i := .ldx _ _ _ _) ⟨by omega, g3⟩, run1 := .ldx .b8 f1 base _ g3, cost1 := ⟨rfl, rfl⟩, wf1 := trivial
        ok1 := by simp only [IrOpView.ofInsn, IrOpView.operandOk, wregOk, rregOk, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨g1, g3⟩
        home1 := fun _ => trivial, same1 := fun ir' sys st e1 e2 => by simp only [IrOpView.ofInsn, stepOpView, e2, Bool.false_and]
        emit1 := fun _ _ _ _ _ => rfl, goes1 := fun _ h => h, far2 := by rw [ht]; rfl
        copy2 := by rw [ht]; exact .far rfl (.ldx .b8 f2 base off g3), loc := by rw [hs]; exact ⟨by simp, by simp, by simp, by simp⟩
        span := by rw [hs]; exact ⟨rfl, rfl, rfl⟩ }
  · unfold storePairInsns at h
    split at h
    case h_2 => cases h
    rename_i ws r1 r2 r3 a0 a1 hs
    split at h
    case h_2 => cases h
    rename_i ws' base t off dt ht
    split at h
    case isFalse => cases h
    rename_i hq
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    obtain ⟨rfl, -⟩ := hq
    cases h
    have ho2 := hop _ (slot_ne_lt hw (k := pc + 1) (by rw [ht]; simp))
    rw [hs] at ho; rw [ht] at ho2
    have rg : r1.toNat < 11 ∧ t.toNat < 11 ∧ base.toNat < 11 := by
      simp only [IrOpView.operandOk, macroOperandOk, wregOk, rregOk, winSlotOk, Bool.and_eq_true, decide_eq_true_eq] at ho ho2
      omega
    obtain ⟨g1, g2, g3⟩ := rg
    exact
      { is1 := rfl, fits1 := X64ColdSim.RegsIn.fits (i := .stx _ _ _ _) ⟨g3, g1⟩, run1 := .stx .b8 base r1 _ g3 g1, cost1 := ⟨rfl, rfl⟩, wf1 := trivial
        ok1 := by simp only [IrOpView.ofInsn, IrOpView.operandOk, rregOk, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨g3, g1⟩
        home1 := fun _ => trivial, same1 := fun ir' sys st e1 e2 => by simp only [IrOpView.ofInsn, stepOpView, e2, Bool.false_and]
        emit1 := fun _ _ _ _ _ => rfl, goes1 := fun _ h => h, far2 := by rw [ht]; rfl
        copy2 := by rw [ht]; exact .far rfl (.stx .b8 base t off g3 g2), loc := by rw [hs]; exact ⟨by simp, by simp, by simp, by simp⟩
        span := by rw [hs]; exact ⟨rfl, rfl, rfl⟩ }

section Sim
variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys} {vmE : VmState}
  {st : PackedIrState} {m : X64Arch.MachineState × HostSide} {s : EmitState}

/-- **The first access**, in the program that has it in the macro's slot. -/
theorem first_end (X : Setting arch a ir plan fast H) {S0 S1 : EmitState}
    (P : Placed (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      (drvTargets ir (drvInp plan)) (fixedIds ir (drvInp plan)) (dynEnd ir plan) S0 S1)
    (w : Walk (fixedIds ir (drvInp plan)) S0 s) {bmax cu : Nat} (hb : bmax < 2 ^ 31) (hcost : cu + 1 ≤ bmax) {i : Insn} {op1 : IrOpView} (h : Halves ir st.vm.pc i op1)
    {e : EmitState} (he : e = emitX64Op ir (drvInp plan).info s st.vm.pc op1 bmax cu false false false none) (wU : Walk (fixedIds ir (drvInp plan)) e S1)
    (hlt : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (hfund : ((bmax - cu : Nat) : Int) ≤ st.vm.cu.toInt)
    (C : Host arch a ir plan fast vmE (offAt ir plan s) (bmax - cu) st m.1.1) :
    ∃ ir1 : PackedIrProg, ir1.numSlots = ir.numSlots ∧ stepPackedIr ir1 sys st = stepOpView ir sys op1 st false ∧
      ((∃ (c : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), Took ir1 sys c st st' ∧ StepN (arch.oracleMachine H) k m (mt, m.2) ∧
          Cur arch a ir plan fast vmE (offAt ir plan e) (bmax - (cu + 1)) (st.vm.pc + 1) st' mt.1) ∨
        RunHalt arch H ir.cfg (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a) S1
          (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable ir1 st m.1 m.2) := by
  have hir := X.cov.wf.toPackedIrWf
  have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
  obtain ⟨ir1, e1, e2, e3, hn, hw1⟩ : ∃ ir1 : PackedIrProg, ir1.version = ir.version ∧ ir1.cfg = ir.cfg ∧ ir1.numSlots = ir.numSlots ∧
      ir1.getSlot st.vm.pc = op1 ∧ OperandWf ir1 :=
    ⟨withSlot ir st.vm.pc op1, rfl, rfl, rfl, withSlot_self hir hlt h.wf1, withSlot_wf hir X.cov.wf.operands hlt h.wf1 h.ok1⟩
  have ctx : BlockCtx ir.version ir1 (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase))
      (drvTargets ir (drvInp plan)) bmax := ⟨hw1, by rw [e2]; exact X.cov.wf.noGaps, e1, rfl, x64FrameBias_bound _ _, hb⟩
  have he : e = slotOut ir1 (drvInp plan).info bmax false false st.vm.pc cu s := by
    unfold slotOut; rw [hn]; exact he.trans (h.emit1 _ _ _ _ _).symm
  have R := slot_step (g := m.2) (ms := m.1) (H := H) (cu := cu) (xmm := #[]) (ir := ir1) (top := entryTop a) (F := ir.cfg.stackFrameSize) (fast := fast)
    (st := st) (pc := st.vm.pc) ctx (by rw [e2]; exact X.image) P w (by rw [← he]; exact wU)
    (by rw [hn]; exact .run (RunOp.any h.run1) (h.home1 _)) (by rw [e3]; exact hlt)
    (by rw [hn, h.cost1.1]; exact hcost) (by rw [e2]; exact ⟨rfl, hcold, hfund, C.rel, C.at_, C.inv⟩)
  refine ⟨ir1, e3, ?_, ?_⟩
  · rw [packed_step ir1 sys hcold hcu (by rw [e3]; exact hlt), hn]; exact h.same1 _ _ _ e1 e2
  unfold SlotEnd at R
  rw [hn, h.cost1.1, h.cost1.2, ← he, e2] at R
  rcases R with ⟨c, st1, mt, k, r1, r2, -, r4, -⟩ | ⟨_, tgt, _, _, _, _, _, r3, _⟩ | R
  · exact .inl ⟨c, st1, mt, k, r1, r2, r4⟩
  · exact absurd r3 (h.goes1 _)
  · exact .inr R

/-- **The second access**, behind a first one that is done: the program's own slot, simulated by `E`. With the first it is the macro's step. -/
theorem pair_join (X : Setting arch a ir plan fast H) (hca : Cacheless ir st) {i : Insn} {t : Token × Token} (h : PairAt ir st.vm.pc i t)
    (hlt : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (hsz : 11 ≤ st.vm.regs.size) {S1 : EmitState} (hT : TasksLe S1 (sExit ir (drvInp plan)))
    {st1 : PackedIrState} (hs1 : stepToken ir sys t.1 st false = .cont st1) (hp1 : st1.vm.pc = st.vm.pc + 1) (hc1 : st1.coldMidBlock = false)
    (hv1 : PackedIrStateValid st1) {off n : Nat}
    (E : SlotEnd H (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a)
      fast ir.cfg.stackFrameSize S1 (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      (drvTargets ir (drvInp plan)) ir off n (st1.vm.pc + (ir.getSlot st1.vm.pc).slotSpan) st1.vm.pc st1 m.1 m.2) :
    (∃ (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), Took ir sys 2 st st' ∧ StepN (arch.oracleMachine H) k m (mt, m.2) ∧
      Cur arch a ir plan fast vmE off n (st.vm.pc + 2) st' mt.1) ∨
    ∃ (code : ExitCode) (vm vm' : VmState) (mt : X64Arch.MachineState) (k : Nat), HaltsAt ir sys code vm' st ∧ Alike code vm vm' ∧ code ≠ .ok ∧
      StepN (arch.oracleMachine H) k m (mt, m.2) ∧ HaltRel a code vm mt.1 := by
  have hir := X.cov.wf.toPackedIrWf
  have hops := X.cov.wf.operands
  have M := h.macro hir hops hlt
  have h2 := h.halves hir hops hlt
  obtain ⟨-, -, lt2, d2, -⟩ := M.words
  have sem := M.sem sys (s := st) ⟨rfl, hcold, hcold⟩ rfl hsz hca
  have never : ∀ {code : ExitCode} {vm : VmState}, runToks ir sys [t.1, t.2] st = .halt code vm → code ≠ .ok := fun h => runToks_not_ok sys M.valid h
  rw [runToks, hs1] at sem never
  dsimp only at sem never
  rw [runToks] at sem never
  have hu : unitSlot (ir.getSlot (st.vm.pc + 1)) = true := by
    have := h2.far2
    revert this; cases ir.getSlot (st.vm.pc + 1) <;> first | exact fun _ => rfl | exact fun h => nomatch h
  have S := slot_same sys hops X.cov.wf.noGaps lt2 hu d2 (s := st1) (t := st1) ⟨rfl, hc1, hc1⟩ hp1 fun _ => hv1
  have sp : (ir.getSlot (st.vm.pc + 1)).slotSpan = 1 := by
    have := h2.far2
    revert this; cases ir.getSlot (st.vm.pc + 1) <;> first | exact fun _ => rfl | exact fun h => nomatch h
  rw [hp1] at E
  rcases E with ⟨c2, st2, mt2, k2, q1, q2, -, C2, -⟩ | ⟨_, tgt, _, _, _, _, _, r3, _⟩ | hh
  · left
    have hs2 : stepPackedIr ir sys st1 = .cont st2 := by
      rcases q1 with ⟨q1, -⟩ | ⟨_, q1, -⟩
      · exact q1
      · rw [q1] at S; revert S; cases stepToken ir sys t.2 st1 false <;> exact fun h => h.elim
    rw [hs2] at S
    cases ht : stepToken ir sys t.2 st1 false with
    | cont s2 =>
      rw [ht] at S sem
      obtain ⟨v2, -, -⟩ : SameVm s2 st2 := S
      obtain ⟨st', T, ⟨v3, -, cold'⟩, -⟩ : ∃ t1, Took ir sys 2 st t1 ∧ SameVm s2 t1 ∧ s2.vm.pc = st.vm.pc + 2 := sem
      have ev : st'.vm = st2.vm := v3.symm.trans v2
      have H1 := recount (st' := st') (n' := n) (C := (⟨C2.rel, C2.at_, C2.inv⟩ : Host arch a ir plan fast vmE _ n st2 mt2.1))
        (by rw [ev]) (by rw [ev]) (by rw [ev]) (by rw [ev])
      exact ⟨st', mt2, _, T, q2, ⟨by rw [ev, C2.pc, sp], cold', by rw [ev]; exact C2.fund, H1.rel, H1.at_, H1.inv⟩⟩
    | halt => rw [ht] at S; exact S.elim
    | contSpan => rw [ht] at S; exact S.elim
    | haltSpan => rw [ht] at S; exact S.elim
  · exfalso
    have := h2.far2
    revert this r3; cases ir.getSlot (st.vm.pc + 1) <;> first | exact fun h _ => h.elim | exact fun _ h => nomatch h
  · right
    obtain ⟨code, vm, mt2, k2, q1, q2, q3⟩ := runHalt_haltRel X.cov.fits X.abi X.room X.img hT hh
    rw [q1] at S
    cases ht : stepToken ir sys t.2 st1 false with
    | halt c v =>
      rw [ht] at S sem never
      obtain ⟨rfl, rfl⟩ : c = code ∧ v = vm := S
      obtain ⟨vm', g1, g2⟩ : ∃ vm', HaltsAt ir sys c vm' st ∧ Alike c v vm' := sem
      exact ⟨c, v, vm', mt2, _, g1, g2, never rfl, q2, q3⟩
    | cont => rw [ht] at S; exact S.elim
    | contSpan => rw [ht] at S; exact S.elim
    | haltSpan => rw [ht] at S; exact S.elim

/-- **The first access** at `cu` of `bmax` units: done, or it faults and so does the macro. -/
theorem pair_first (X : Setting arch a ir plan fast H) (hv : PackedIrStateValid st) (hca : Cacheless ir st) {S0 S1 : EmitState}
    (P : Placed (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      (drvTargets ir (drvInp plan)) (fixedIds ir (drvInp plan)) (dynEnd ir plan) S0 S1) (hT : TasksLe S1 (sExit ir (drvInp plan)))
    (w : Walk (fixedIds ir (drvInp plan)) S0 s) {bmax cu : Nat} (hb : bmax < 2 ^ 31) (hcost : cu + 1 ≤ bmax) {i : Insn} {t : Token × Token}
    (h : PairAt ir st.vm.pc i t) {x : EmitState} (hx : x = emitX64Op ir (drvInp plan).info s st.vm.pc (IrOpView.ofInsn i) bmax cu false false false none)
    (wU : Walk (fixedIds ir (drvInp plan)) x S1) (hlt : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hfund : ((bmax - cu : Nat) : Int) ≤ st.vm.cu.toInt) (C : Host arch a ir plan fast vmE (offAt ir plan s) (bmax - cu) st m.1.1) :
    (∃ (st1 : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), stepToken ir sys t.1 st false = .cont st1 ∧ PackedIrStateValid st1 ∧
      StepN (arch.oracleMachine H) k m (mt, m.2) ∧ Cur arch a ir plan fast vmE (offAt ir plan x) (bmax - (cu + 1)) (st.vm.pc + 1) st1 mt.1) ∨
    ∃ (code : ExitCode) (vm vm' : VmState) (mt : X64Arch.MachineState) (k : Nat), HaltsAt ir sys code vm' st ∧ Alike code vm vm' ∧ code ≠ .ok ∧
      StepN (arch.oracleMachine H) k m (mt, m.2) ∧ HaltRel a code vm mt.1 := by
  have hir := X.cov.wf.toPackedIrWf
  have hops := X.cov.wf.operands
  have M := h.macro hir hops hlt
  have h2 := h.halves hir hops hlt
  have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
  obtain ⟨ir1, n1, hs1, R⟩ := first_end (m := m) X P w hb hcost h2 hx wU hlt hcold hfund C
  have tok1 : stepToken ir sys t.1 st false = stepPackedIr ir1 sys st := by
    obtain ⟨j, -, e1, -⟩ := h
    rw [hs1, token_step ir sys t.1 hcold hcu, decode_encodeColdInsn _ _ (h2.fits1 e1) e1]
  rcases R with ⟨c, st1, mt, k, r1, r2, C1⟩ | R
  · left
    have r1 : stepPackedIr ir1 sys st = .cont st1 := by
      rcases r1 with ⟨r1, -⟩ | ⟨_, r1, -⟩
      · exact r1
      · have word := (M.valid t.1 List.mem_cons_self).step sys st
        rw [tok1, r1] at word; exact word.elim
    exact ⟨st1, mt, k, tok1.trans r1, (stepPackedIr_preserves_valid ir1 sys hv).1 r1, r2, C1⟩
  · right
    obtain ⟨code, vm, mt, k, q1, q2, q3⟩ := runHalt_haltRel X.cov.fits X.abi X.room X.img hT R (hn := n1)
    have sem := M.sem sys (s := st) ⟨rfl, hcold, hcold⟩ rfl C.rel.1.2.1 hca
    have never : ∀ {code : ExitCode} {vm : VmState}, runToks ir sys [t.1, t.2] st = .halt code vm → code ≠ .ok := fun h => runToks_not_ok sys M.valid h
    rw [runToks, tok1, q1] at sem never
    obtain ⟨vm', g1, g2⟩ : ∃ vm', HaltsAt ir sys code vm' st ∧ Alike code vm vm' := sem
    exact ⟨code, vm, vm', mt, k, g1, g2, never rfl, q2, q3⟩

/-- **Out of compute between the two accesses**: the macro ends there, with the first one done. -/
theorem pair_dry (X : Setting arch a ir plan fast H) (hca : Cacheless ir st) {i : Insn} {t : Token × Token} (h : PairAt ir st.vm.pc i t)
    (hlt : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (hsz : 11 ≤ st.vm.regs.size) {st1 : PackedIrState}
    (hs1 : stepToken ir sys t.1 st false = .cont st1) (h0 : st1.vm.cu ≤ 0) : ∃ vm', HaltsAt ir sys .outOfCompute vm' st ∧ Alike .outOfCompute st1.vm vm' := by
  have sem := (h.macro X.cov.wf.toPackedIrWf X.cov.wf.operands hlt).sem sys (s := st) ⟨rfl, hcold, hcold⟩ rfl hsz hca
  rw [runToks, hs1] at sem
  dsimp only at sem
  rw [runToks] at sem
  unfold stepToken at sem
  rw [ite_eq_left h0] at sem
  exact sem

/-- **A pair without window guards**, at `cu` of the `bmax` units its code was debited, wherever the copy lies: both accesses, or a fault of
    one of them and the host back in the C caller. -/
theorem pair_end_at (X : Setting arch a ir plan fast H) (hv : PackedIrStateValid st) (hca : Cacheless ir st) {S0 S1 : EmitState}
    (P : Placed (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      (drvTargets ir (drvInp plan)) (fixedIds ir (drvInp plan)) (dynEnd ir plan) S0 S1) (hT : TasksLe S1 (sExit ir (drvInp plan)))
    (w : Walk (fixedIds ir (drvInp plan)) S0 s) {bmax cu : Nat} (hb : bmax < 2 ^ 31) (hcost : cu + 2 ≤ bmax) {i : Insn} {t : Token × Token}
    (h : PairAt ir st.vm.pc i t) {e : EmitState} (he : e = emitX64Op ir (drvInp plan).info s st.vm.pc (ir.getSlot st.vm.pc) bmax cu false false true)
    (wU : Walk (fixedIds ir (drvInp plan)) e S1) (hlt : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hfund : ((bmax - cu : Nat) : Int) ≤ st.vm.cu.toInt) (C : Host arch a ir plan fast vmE (offAt ir plan s) (bmax - cu) st m.1.1) :
    (∃ (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), Took ir sys 2 st st' ∧ StepN (arch.oracleMachine H) k m (mt, m.2) ∧
      Cur arch a ir plan fast vmE (offAt ir plan e) (bmax - (cu + 2)) (st.vm.pc + 2) st' mt.1) ∨
    ∃ (code : ExitCode) (vm vm' : VmState) (mt : X64Arch.MachineState) (k : Nat), HaltsAt ir sys code vm' st ∧ Alike code vm vm' ∧ code ≠ .ok ∧
      StepN (arch.oracleMachine H) k m (mt, m.2) ∧ HaltRel a code vm mt.1 := by
  have h2 := h.halves X.cov.wf.toPackedIrWf X.cov.wf.operands hlt
  obtain ⟨-, -, lt2, -, -⟩ := (h.macro X.cov.wf.toPackedIrWf X.cov.wf.operands hlt).words
  obtain ⟨x, hx⟩ : ∃ x, x = emitX64Op ir (drvInp plan).info s st.vm.pc (IrOpView.ofInsn i) bmax cu false false false none := ⟨_, rfl⟩
  have he2 : e = emitX64Op ir (drvInp plan).info x (st.vm.pc + 1) (ir.getSlot (st.vm.pc + 1)) bmax (cu + 1) false false true := by
    rw [he, hx]; exact h.emit _ _ _ _
  have w1 : Walk (fixedIds ir (drvInp plan)) s x := by rw [hx]; infer_instance
  have w2 : Walk (fixedIds ir (drvInp plan)) x e := by rw [he2]; infer_instance
  rcases pair_first (m := m) X hv hca P hT w hb (by omega) h hx (w2.trans wU) hlt hcold hfund C with ⟨st1, mt, k, r1, hv1, r2, C1⟩ | R
  · have hp1 := C1.pc
    have E := op_end_at (m := (mt, m.2)) (s := x) (cu := cu + 1) X hv1 P (w.trans w1) hb (by omega) rfl (e := e) (by rw [hp1]; exact he2) wU
      (by rw [hp1]; exact h2.copy2) (by rw [hp1]; exact lt2) C1.cold C1.fund (Cursor.host C1)
    rcases pair_join (m := (mt, m.2)) X hca h hlt hcold C.rel.1.2.1 hT r1 hp1 C1.cold hv1 E with ⟨st', mu, k', q1, q2, q3⟩ | ⟨code, vm, vm', mu, k', q1, q2, q3, q4, q5⟩
    · exact .inl ⟨st', mu, _, q1, r2.trans q2, q3⟩
    · exact .inr ⟨code, vm, vm', mu, _, q1, q2, q3, r2.trans q4, q5⟩
  · exact .inr R

end Sim

#trjitt_verify_axioms Trjitt.Backend.X64ColdMacro.PairAt.emit
#trjitt_verify_axioms first_end
#trjitt_verify_axioms pair_first
#trjitt_verify_axioms pair_join
#trjitt_verify_axioms pair_dry
#trjitt_verify_axioms pair_end_at

end Trjitt.Backend.X64Native
