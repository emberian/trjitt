import Trjitt.Backend.X64ProgramDefs

/-!
# The operations of an unguarded copy

`op_end_at`: one operation of a slice that is written out again without its guards. Accesses through the frame pointer or a window go to
memory like ordinary ones: they are simulated as the access they stand for, in a program that has it in the slot (`withSlot`).
-/

namespace Trjitt.Backend.X64Native
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Backend.X64OpSimRegMacro
open Trjitt.Backend.X64OpSimMacro (udiv64Clob sliceOp_macro sim_emitX64Op_constUdiv64)
open Trjitt.Emit.ConstDiv (Udiv64Magic chooseUdiv64Magic)
open Trjitt.Backend.X64ColdMacro (HaltsAt Alike Cacheless)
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
open Trjitt.Backend.X64ColdRepair (cleared)
open Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64OpSimLatch Trjitt.Backend.ColdOp

/-! ## The program with the plain access -/

/-- `ir` with `op` in slot `pc`. -/
def withSlot (ir : PackedIrProg) (pc : Nat) (op : IrOpView) : PackedIrProg := { ir with slots := (ir.setSlot pc op).slots }

theorem withSlot_self {ir : PackedIrProg} (hw : PackedIrWf ir) {pc : Nat} (hpc : pc < ir.numSlots) {op : IrOpView} (h : op.WellFormed) :
    (withSlot ir pc op).getSlot pc = op :=
  PackedIrProg.getSlot_setSlot_self ir pc op (by rw [hw.slotsSize]; omega) h

theorem withSlot_ne {ir : PackedIrProg} {pc q : Nat} {op : IrOpView} (h : pc ≠ q) : (withSlot ir pc op).getSlot q = ir.getSlot q :=
  PackedIrProg.getSlot_setSlot_ne ir pc q op h

/-- The accesses the copy sends to memory: through the frame pointer or a window. -/
def farOp : IrOpView → Bool
  | .fastFrameLoad .. | .fastFrameStoreReg .. | .fastFrameStoreImm .. | .fastWinLoad .. | .fastWinStoreReg .. | .fastWinStoreImm .. => true
  | _ => false

/-- The load or store such an access stands for. -/
def nearOp (op : IrOpView) : IrOpView := match slotInsn op with
  | some i => IrOpView.ofInsn i
  | none => op

theorem far_emit {ir ir' : PackedIrProg} {p : MachPlan} (s : EmitState) (pc : Nat) (paid : Int) (cu : Nat) {op : IrOpView} (h : farOp op = true) :
    emitX64Op ir p s pc op paid cu false false true = emitX64Op ir' p s pc (nearOp op) paid cu false false false none := by
  cases op <;> first
    | (cases h; done)
    | rfl

/-- The access and what it stands for do the same to the guest. -/
theorem far_same {ir : PackedIrProg} (sys : SyscallHandler) (hw : PackedIrWf ir) (hop : OperandWf ir) (hgap : ir.cfg.enableStackFrameGaps = false)
    {st : PackedIrState} (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (hv : PackedIrStateValid st)
    (h : farOp (ir.getSlot st.vm.pc) = true) :
    OutSame (stepPackedIr (withSlot ir st.vm.pc (nearOp (ir.getSlot st.vm.pc))) sys st) (stepPackedIr ir sys st) := by
  by_cases hz : st.vm.cu ≤ 0
  · rw [stepPackedIr_cu_le_zero _ _ _ hz, stepPackedIr_cu_le_zero _ _ _ hz]; exact outSame_halt
  obtain ⟨i, hi, he⟩ : ∃ i, slotInsn (ir.getSlot st.vm.pc) = some i ∧ ∃ tok, encodeColdInsn ir.version i = some tok := by
    revert h
    generalize ir.getSlot st.vm.pc = op
    intro h
    cases op <;> first
      | (cases h; done)
      | exact ⟨_, rfl, _, rfl⟩
  obtain ⟨tok, he⟩ := he
  have hu : unitSlot (ir.getSlot st.vm.pc) = true := by
    revert h; cases ir.getSlot st.vm.pc <;> first | exact fun _ => rfl | exact fun h => nomatch h
  have dec : decodeColdIrSlot ir st.vm.pc false = .ok ((ir.getSlot st.vm.pc).slotStride, some tok) := by
    unfold decodeColdIrSlot
    rw [ite_eq_right (Nat.not_le.mpr hpc)]
    revert h hi
    generalize ir.getSlot st.vm.pc = op
    intro h hi
    cases op <;> first
      | (cases h; done)
      | (cases hi; simp only [int16_round, beq_self_eq_true, ↓reduceIte, he])
  have S := slot_same sys hop hgap hpc hu dec (s := st) ⟨rfl, hcold, hcold⟩ rfl fun _ => hv
  rw [token_step ir sys tok hcold hz, decode_encodeColdInsn _ _ ((slot_regs (hop _ hpc) hi).fits he) he] at S
  have en : nearOp (ir.getSlot st.vm.pc) = IrOpView.ofInsn i := by unfold nearOp; rw [hi]
  have wfn : (IrOpView.ofInsn i).WellFormed := by
    revert h hi
    cases ir.getSlot st.vm.pc <;> intro h hi <;> first | (cases h; done) | (cases hi; trivial)
  rw [packed_step _ sys hcold hz (show st.vm.pc < (withSlot ir _ _).numSlots from hpc), en, withSlot_self hw hpc wfn]
  have e : stepOpView (withSlot ir st.vm.pc (IrOpView.ofInsn i)) sys (IrOpView.ofInsn i) st false = stepOpView ir sys (IrOpView.ofInsn i) st false := by
    revert h hi
    cases ir.getSlot st.vm.pc <;> intro h hi <;> first | (cases h; done) | (cases hi; rfl)
  rw [e]; exact S

/-! ## One operation -/

/-- The operations of the copy that end where a hot slot can end. -/
inductive CopyOp : IrOpView → Prop
  | run {op : IrOpView} (h : RunOp false 0 op) : CopyOp op
  | far {op : IrOpView} (hf : farOp op = true) (h : RunOp false 0 (nearOp op)) : CopyOp op
  | jcc {op : IrOpView} {off : Int16} (h : JccOp op off) : CopyOp op
  | ja (off : Int16) : CopyOp (.ja off)

theorem RunOp.any {op : IrOpView} {fast : Bool} {F G : Nat} (h : RunOp false F op) : RunOp fast G op := by
  cases h with
  | alu h hs => exact .alu h hs
  | div h hs => exact .div h hs
  | ldx w d src off hs => exact .ldx w d src off hs
  | stx w d src off hd hs => exact .stx w d src off hd hs
  | stImm w d off imm hd => exact .stImm w d off imm hd
  | frameLoad _ _ _ hf | frameStoreReg _ _ _ _ hf | frameStoreImm _ _ _ hf => cases hf

theorem run_emit {ir : PackedIrProg} {p : MachPlan} (s : EmitState) (pc : Nat) (paid : Int) (cu : Nat) {op : IrOpView} (h : RunOp false 0 op ∨ ∃ off, JccOp op off ∨ op = .ja off) :
    emitX64Op ir p s pc op paid cu false false true = emitX64Op ir p s pc op paid cu false false false none := by
  rcases h with h | ⟨off, h | rfl⟩
  · cases h with
    | alu h _ => cases h <;> rfl
    | div h _ => cases h <;> rfl
    | ldx | stx | stImm => rfl
    | frameLoad _ _ _ hf | frameStoreReg _ _ _ _ hf | frameStoreImm _ _ _ hf => cases hf
  · cases h <;> rfl
  · rfl

theorem copyOp_unit {op : IrOpView} (h : CopyOp op) : opCuMax op = 1 ∧ op ≠ .empty ∧ op.slotStride = op.slotSpan := by
  cases h with
  | run h => exact ⟨X64BlockRun.RunOp.cost h, (by rintro rfl; cases h <;> rename_i h _ <;> cases h), (by
      cases h with
      | alu h _ => cases h <;> rfl
      | div h _ => cases h <;> rfl
      | _ => rfl)⟩
  | far hf => cases op <;> first | (cases hf; done) | exact ⟨rfl, by simp, rfl⟩
  | jcc h => cases h <;> exact ⟨rfl, by simp, rfl⟩
  | ja => exact ⟨rfl, by simp, rfl⟩

theorem copyOp_local {op : IrOpView} (h : CopyOp op) : Local op := by
  cases h with
  | run h => cases h with
    | alu h _ => cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩
    | div h _ => cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩
    | _ => exact ⟨by simp, by simp, by simp, by simp⟩
  | far hf => cases op <;> first | (cases hf; done) | exact ⟨by simp, by simp, by simp, by simp⟩
  | jcc h => cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩
  | ja => exact ⟨by simp, by simp, by simp, by simp⟩

theorem strides_next {ir : PackedIrProg} {x y : Nat} (h : Strides ir x y) (hlt : x < y) : Strides ir (x + (ir.getSlot x).slotStride) y := by
  cases h with
  | refl => omega
  | step h => exact h

section Sim
variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys} {vmE : VmState}
  {st : PackedIrState} {m : X64Arch.MachineState × HostSide} {s : EmitState}

/-- The host at offset `off` for the guest state `st` with `n` units outstanding. -/
abbrev Host (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (vmE : VmState) (off : Nat) (n : Int)
    (st : PackedIrState) (s : State)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  HostAt ir.version ir.cfg arch.profile.feat (oracleEnv a)
    (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a) fast
    ir.cfg.stackFrameSize (compileX64 ir plan).code off n st s

/-- Only registers, memory, frames and the meter balance of the guest count. -/
theorem recount {off : Nat} {n n' : Int} {st st' : PackedIrState} {t : State} (C : Host arch a ir plan fast vmE off n st t)
    (h1 : st'.vm.regs = st.vm.regs) (h2 : st'.vm.mem = st.vm.mem) (h3 : st'.vm.frames = st.vm.frames)
    (h4 : st'.vm.cu.toBitVec - BitVec.ofInt 64 n' = st.vm.cu.toBitVec - BitVec.ofInt 64 n) : Host arch a ir plan fast vmE off n' st' t := by
  obtain ⟨HL, hI⟩ := C.inv.mem
  have hp := hI.inv.proc
  have h10 : st'.vm.getReg 10 = st.vm.getReg 10 := by unfold VmState.getReg; rw [h1]
  have hM := hI.sameMem (st' := st') rfl rfl rfl rfl hp.ac hI.df hp.shstk h2 h3 h10
  exact ⟨⟨x64SimRel_of_regs C.rel.1 h1, by rw [C.rel.2, h4]⟩, C.at_, ⟨HL, hM⟩, fun hf => framePos_of hI hM h10 (C.inv.frame hf)⟩

/-- **The guest halts at this slot, or the meter ends at it, and the host is back in the C caller**, for a guest with `β` units more than the meter. -/
def Fails (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) {sys : SyscallHandler} (H : HostCallContract ir.version arch.profile (oracleEnv a) sys)
    (β : Int) (st : PackedIrState) (m : X64Arch.MachineState × HostSide) : Prop :=
  ∃ (mt : X64Arch.MachineState) (k : Nat), StepN (arch.oracleMachine H) k m (mt, m.2) ∧
    ((∃ code vm vm', HaltsAt ir sys code vm' st ∧ Alike code vm vm' ∧ code ≠ .ok ∧ code ≠ .syscallAbort ∧ X64ColdSim.Told a β code vm mt.1) ∨
      (Short ir sys β st ∧ ∃ vm : VmState, HaltRel a .outOfCompute { vm with cu := 0, pc := 0 } mt.1))

/-- From a slot's trap stub to the C caller, in any program that has the image's numbers. -/
theorem told_of_halt (X : Setting arch a ir plan fast H) {β : Int} {T : EmitState} (hT : TasksLe T (sExit ir (drvInp plan))) {ir1 : PackedIrProg}
    (hn : ir1.numSlots = ir.numSlots) (hcu : 1 ≤ st.vm.cu.toInt) (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62)
    (hh : RunHalt arch H ir.cfg (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a) T
      (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable ir1 β st m.1 m.2) :
    ∃ (code : ExitCode) (vm' : VmState) (mt : X64Arch.MachineState) (k : Nat), stepPackedIr ir1 sys st = .halt code vm' ∧
      StepN (arch.oracleMachine H) k m (mt, m.2) ∧ code ≠ .syscallAbort ∧ X64ColdSim.Told a β code vm' mt.1 := by
  obtain ⟨code, vm', mt, k, h1, h2, h3⟩ := runHalt_haltRel X.cov.fits X.abi X.room X.img hT hcu hv hh hn
  obtain ⟨code1, vm1, -, -, -, -, h4, -, ⟨-, -, hab⟩, -, ⟨r1, -, r3⟩, -⟩ := hh
  rw [h1] at h4
  cases h4
  have e : vm'.cu.toInt = st.vm.cu.toInt - 1 := by rw [r3, pred_toInt hcu]
  refine ⟨code, vm', mt, k, h1, h2, hab, ?_⟩
  unfold X64ColdSim.Told
  rw [e]
  split at h3 <;> rename_i hs
  · rw [ite_eq_left hs]; exact h3
  · rw [ite_eq_right hs]; exact haltRel_of_regs h3 r1 rfl rfl

theorem near_ok {ver : Version} {n pc : Nat} {op : IrOpView} (hf : farOp op = true) (hw : op.operandOk ver n pc = true) :
    (nearOp op).operandOk ver n pc = true := by
  cases op <;> first
    | (cases hf; done)
    | (simp only [nearOp, slotInsn, IrOpView.ofInsn, IrOpView.operandOk, Bool.and_eq_true] at hw ⊢
       first
         | exact hw
         | exact ⟨hw, by decide⟩
         | exact ⟨by decide, hw⟩
         | decide
         | (obtain ⟨h1, h2⟩ := hw; first | exact ⟨h1.2, h2⟩ | exact ⟨h1.2, h1.1⟩ | exact h1.2 | exact h2)
         | simp_all)

theorem withSlot_wf {ir : PackedIrProg} (hw : PackedIrWf ir) (hop : OperandWf ir) {pc : Nat} (hpc : pc < ir.numSlots) {op : IrOpView} (h : op.WellFormed)
    (ho : op.operandOk ir.version ir.numSlots pc = true) : OperandWf (withSlot ir pc op) := fun q hq => by
  by_cases e : pc = q
  · subst e; rw [withSlot_self hw hpc h]; exact ho
  · rw [withSlot_ne e]; exact hop q hq

/-- **An operation of a copy**, for a guest with `β` units more than the meter, wherever the copy lies: `paid` is
    the debit of its block and `cu` what the slots in front of it cost. -/
theorem op_end_at (X : Setting arch a ir plan fast H) (hv : PackedIrStateValid st) {S0 S1 : EmitState}
    (P : Placed (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      (drvTargets ir (drvInp plan)) (fixedIds ir (drvInp plan)) (dynEnd ir plan) S0 S1)
    (w : Walk (fixedIds ir (drvInp plan)) S0 s) {paid : Int} {cu : Nat} {c : Nat} {β : Int} (hb : paid.natAbs < 2 ^ 29) (hcuB : cu < 2 ^ 28) (hcost : 1 ≤ c) {op : IrOpView} (hop : ir.getSlot st.vm.pc = op)
    {e : EmitState} (he : e = emitX64Op ir (drvInp plan).info s st.vm.pc op paid cu false false true) (wU : Walk (fixedIds ir (drvInp plan)) e S1)
    (h : CopyOp op) (hlt : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (hfund : (c : Int) ≤ st.vm.cu.toInt)
    (C : Host arch a ir plan fast vmE (offAt ir plan s) (paid - cu + β) st m.1.1) :
    SlotEnd H (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a)
      fast ir.cfg.stackFrameSize S1 (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      (drvTargets ir (drvInp plan)) ir (offAt ir plan e) (paid - (cu + 1) + β) (c - 1) (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) st.vm.pc β st m.1 m.2 := by
  have ctx : ∀ {ir' : PackedIrProg}, ir'.version = ir.version → ir'.cfg = ir.cfg → OperandWf ir' →
      BlockCtx ir.version ir' (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase))
        (drvTargets ir (drvInp plan)) paid := fun e1 e2 e3 => ⟨e3, by rw [e2]; exact X.cov.wf.noGaps, e1, rfl, x64FrameBias_bound _ _, hb⟩
  have plain : BlockOp fast ir.cfg.stackFrameSize #[] st.vm.pc op → opCuMax op = 1 →
      emitX64Op ir (drvInp plan).info s st.vm.pc op paid cu false false true = emitX64Op ir (drvInp plan).info s st.vm.pc op paid cu false false false none →
      SlotEnd H (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a)
        fast ir.cfg.stackFrameSize S1 (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
        (drvTargets ir (drvInp plan)) ir (offAt ir plan e) (paid - (cu + 1) + β) (c - 1) (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) st.vm.pc β st m.1 m.2 :=
      fun hbo h1 he' => by
    have he : e = slotOut ir (drvInp plan).info paid false false st.vm.pc cu s := by
      unfold slotOut; rw [hop]; exact he.trans he'
    rw [he] at wU ⊢
    have := slot_step (g := m.2) (ms := m.1) (cu := cu) (xmm := #[]) (ctx rfl rfl X.cov.wf.operands) X.image P w wU (by rw [hop]; exact hbo) hlt
      (by rw [hop, h1]; exact hcost) (by rw [hop, h1]; omega) ⟨rfl, hcold, hfund, C.rel, C.at_, C.inv⟩
    rw [show opCuMax (ir.getSlot st.vm.pc) = 1 by rw [hop, h1]] at this
    exact this
  cases h with
  | run h =>
    exact plain (.run (RunOp.any h) (by
      cases h with
      | frameLoad _ _ _ hf | frameStoreReg _ _ _ _ hf | frameStoreImm _ _ _ hf => cases hf
      | alu h _ => cases h <;> trivial
      | div h _ => cases h <;> trivial
      | _ => trivial)) (X64BlockRun.RunOp.cost h) (run_emit s _ _ _ (.inl h))
  | jcc hq => exact plain (.jcc hq) (by cases hq <;> rfl) (run_emit s _ _ _ (.inr ⟨_, .inl hq⟩))
  | ja off => exact plain (.ja off) rfl (run_emit s _ _ _ (.inr ⟨off, .inr rfl⟩))
  | far hf h =>
    -- the access it stands for, in the program that has it
    have hir := X.cov.wf.toPackedIrWf
    have S := far_same sys hir X.cov.wf.operands X.cov.wf.noGaps hlt hcold hv (by rw [hop]; exact hf)
    rw [hop] at S
    have wfn : (nearOp op).WellFormed := by cases op <;> first | (cases hf; done) | trivial
    have hn : (withSlot ir st.vm.pc (nearOp op)).getSlot st.vm.pc = nearOp op := withSlot_self hir hlt wfn
    have hw1 := withSlot_wf hir X.cov.wf.operands hlt wfn (near_ok hf (by have := X.cov.wf.operands _ hlt; rwa [hop] at this))
    have hspan : (nearOp op).slotSpan = op.slotSpan ∧ opCuMax (nearOp op) = 1 := by cases op <;> first | (cases hf; done) | exact ⟨rfl, rfl⟩
    obtain ⟨ir1, e1, e2, e3, hn, hw1, S⟩ : ∃ ir1 : PackedIrProg, ir1.version = ir.version ∧ ir1.cfg = ir.cfg ∧ ir1.numSlots = ir.numSlots ∧
        ir1.getSlot st.vm.pc = nearOp op ∧ OperandWf ir1 ∧ OutSame (stepPackedIr ir1 sys st) (stepPackedIr ir sys st) :=
      ⟨withSlot ir st.vm.pc (nearOp op), rfl, rfl, rfl, hn, hw1, S⟩
    have he : e = slotOut ir1 (drvInp plan).info paid false false st.vm.pc cu s := by
      unfold slotOut; rw [hn]; exact he.trans (far_emit s _ _ _ hf)
    have R := slot_step (g := m.2) (ms := m.1) (H := H) (cu := cu) (xmm := #[]) (ir := ir1) (top := entryTop a) (F := ir.cfg.stackFrameSize) (fast := fast)
      (st := st) (pc := st.vm.pc) (ctx e1 e2 hw1) (by rw [e2]; exact X.image) P w (by rw [← he]; exact wU)
      (by rw [hn]; exact .run (RunOp.any h) (by cases op <;> first | (cases hf; done) | trivial)) (by rw [e3]; exact hlt)
      (by rw [hn, hspan.2]; exact hcost) (by rw [hn, hspan.2]; omega) (by rw [e2]; exact ⟨rfl, hcold, hfund, C.rel, C.at_, C.inv⟩)
    unfold SlotEnd at R ⊢
    rw [hn, hspan.2, hspan.1, ← he, e2] at R
    rw [hop]
    rcases R with ⟨c, st1, mt, k, r1, r2, -, r4, -⟩ | ⟨_, tgt, _, _, _, _, _, r3, _⟩ | ⟨code, vm', refund, id, mt, k, r1, r2⟩ | hl
    · rcases r1 with ⟨r1, rfl⟩ | ⟨_, r1, _⟩ <;> rw [r1] at S
      · cases ht : stepPackedIr ir sys st with
        | cont st' =>
          rw [ht] at S
          obtain ⟨e, -, c2⟩ : SameVm st1 st' := S
          have H1 := recount (st' := st') (n' := paid - (cu + 1) + β) (C := (⟨r4.rel, r4.at_, r4.inv⟩ : Host arch a ir plan fast vmE _ (paid - (cu + 1) + β) st1 mt.1))
            (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e])
          refine .inl ⟨1, st', mt, k, .inl ⟨ht, rfl⟩, r2, by cases op <;> first | (cases hf; done) | trivial,
            ⟨by rw [← e]; exact r4.pc, c2, by rw [← e]; exact r4.fund, H1.rel, H1.at_, H1.inv⟩, fun hb => ?_⟩
          cases hb with
          | jcc hj => cases hj <;> cases hf
          | fused => cases hf
        | halt => rw [ht] at S; exact S.elim
        | contSpan => rw [ht] at S; exact S.elim
        | haltSpan => rw [ht] at S; exact S.elim
      · exact S.elim
    · cases op <;> first | (cases hf; done) | exact r3.elim
    · rw [e3] at r2
      refine .inr (.inr (.inl ⟨code, vm', refund, id, mt, k, ?_, r2⟩))
      rw [r1] at S
      cases ht : stepPackedIr ir sys st with
      | halt c v => rw [ht] at S; obtain ⟨rfl, rfl⟩ : code = c ∧ vm' = v := S; rfl
      | cont => rw [ht] at S; exact S.elim
      | contSpan => rw [ht] at S; exact S.elim
      | haltSpan => rw [ht] at S; exact S.elim
    · exact .inr (.inr (.inr hl))

end Sim

#trjitt_verify_axioms far_same
#trjitt_verify_axioms op_end_at

end Trjitt.Backend.X64Native
