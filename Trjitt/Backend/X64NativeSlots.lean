import Trjitt.Backend.X64NativeLadder

/-!
# The operations of the copy

Behind its debit an operation of the copy is what the hot code emits for it in a block of its own price (`slot_step`). Accesses through the
frame pointer or a window go to memory like ordinary ones: `mem_end` simulates them as the access they stand for, in a program that has it
in the slot.
-/

namespace Trjitt.Backend.X64Native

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

theorem far_emit {ir ir' : PackedIrProg} {p : MachPlan} (s : EmitState) (pc bmax cu : Nat) {op : IrOpView} (h : farOp op = true) :
    emitX64Op ir p s pc op bmax cu false false true = emitX64Op ir' p s pc (nearOp op) bmax cu false false false none := by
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

theorem run_emit {ir : PackedIrProg} {p : MachPlan} (s : EmitState) (pc bmax cu : Nat) {op : IrOpView} (h : RunOp false 0 op ∨ ∃ off, JccOp op off ∨ op = .ja off) :
    emitX64Op ir p s pc op bmax cu false false true = emitX64Op ir p s pc op bmax cu false false false none := by
  rcases h with h | ⟨off, h | rfl⟩
  · cases h with
    | alu h _ => cases h <;> rfl
    | div h _ => cases h <;> rfl
    | ldx | stx | stImm => rfl
    | frameLoad _ _ _ hf | frameStoreReg _ _ _ _ hf | frameStoreImm _ _ _ hf => cases hf
  · cases h <;> rfl
  · rfl

/-- The block's copy names no debit. For one unit that is the emission behind a debit of one. -/
theorem copy_meter {ir : PackedIrProg} {p : MachPlan} (s : EmitState) (pc : Nat) {op : IrOpView} (h : CopyOp op) :
    emitX64Op ir p s pc op 0 0 false false true = emitX64Op ir p s pc op 1 0 false false true := by
  cases h with
  | run h => cases h with
    | alu h _ => cases h <;> rfl
    | div h _ => cases h <;> rfl
    | ldx | stx | stImm => rfl
    | frameLoad _ _ _ hf | frameStoreReg _ _ _ _ hf | frameStoreImm _ _ _ hf => cases hf
  | far hf => cases op <;> first | (cases hf; done) | rfl
  | jcc h => cases h <;> rfl
  | ja => rfl

section Sim
variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys} {vm0 vmE : VmState} {j : Nat} {L : List Nat}
  {st : PackedIrState} {m : X64Arch.MachineState × HostSide} {s : EmitState}

/-- `SlotEnd` for a slot of the copy. -/
abbrev CopyEnd (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) (plan : MachPlan) (fast : Bool) (vmE : VmState) (j : Nat)
    (e : EmitState) (n pcN pc : Nat) (st : PackedIrState) (m : X64Arch.MachineState × HostSide) : Prop :=
  SlotEnd H (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a)
    fast ir.cfg.stackFrameSize (copyS1 ir plan j) (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
    (drvTargets ir (drvInp plan)) ir (offAt ir plan e) n pcN pc st m.1 m.2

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

/-- **An operation of a copy**, at `cu` of the `bmax` units its code was debited, wherever the copy lies. -/
theorem op_end_at (X : Setting arch a ir plan fast H) (hv : PackedIrStateValid st) {S0 S1 : EmitState}
    (P : Placed (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      (drvTargets ir (drvInp plan)) (fixedIds ir (drvInp plan)) (dynEnd ir plan) S0 S1)
    (w : Walk (fixedIds ir (drvInp plan)) S0 s) {bmax cu : Nat} (hb : bmax < 2 ^ 31) (hcost : cu + 1 ≤ bmax) {op : IrOpView} (hop : ir.getSlot st.vm.pc = op)
    {e : EmitState} (he : e = emitX64Op ir (drvInp plan).info s st.vm.pc op bmax cu false false true) (wU : Walk (fixedIds ir (drvInp plan)) e S1)
    (h : CopyOp op) (hlt : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (hfund : ((bmax - cu : Nat) : Int) ≤ st.vm.cu.toInt)
    (C : Host arch a ir plan fast vmE (offAt ir plan s) (bmax - cu) st m.1.1) :
    SlotEnd H (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a)
      fast ir.cfg.stackFrameSize S1 (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      (drvTargets ir (drvInp plan)) ir (offAt ir plan e) (bmax - (cu + 1)) (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) st.vm.pc st m.1 m.2 := by
  have ctx : ∀ {ir' : PackedIrProg}, ir'.version = ir.version → ir'.cfg = ir.cfg → OperandWf ir' →
      BlockCtx ir.version ir' (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase))
        (drvTargets ir (drvInp plan)) bmax := fun e1 e2 e3 => ⟨e3, by rw [e2]; exact X.cov.wf.noGaps, e1, rfl, x64FrameBias_bound _ _, hb⟩
  have plain : BlockOp fast ir.cfg.stackFrameSize #[] st.vm.pc op → opCuMax op = 1 →
      emitX64Op ir (drvInp plan).info s st.vm.pc op bmax cu false false true = emitX64Op ir (drvInp plan).info s st.vm.pc op bmax cu false false false none →
      SlotEnd H (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a)
        fast ir.cfg.stackFrameSize S1 (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
        (drvTargets ir (drvInp plan)) ir (offAt ir plan e) (bmax - (cu + 1)) (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) st.vm.pc st m.1 m.2 :=
      fun hbo h1 he' => by
    have he : e = slotOut ir (drvInp plan).info bmax false false st.vm.pc cu s := by
      unfold slotOut; rw [hop]; exact he.trans he'
    rw [he] at wU ⊢
    have := slot_step (g := m.2) (ms := m.1) (cu := cu) (xmm := #[]) (ctx rfl rfl X.cov.wf.operands) X.image P w wU (by rw [hop]; exact hbo) hlt
      (by rw [hop, h1]; exact hcost) ⟨rfl, hcold, hfund, C.rel, C.at_, C.inv⟩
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
    have he : e = slotOut ir1 (drvInp plan).info bmax false false st.vm.pc cu s := by
      unfold slotOut; rw [hn]; exact he.trans (far_emit s _ _ _ hf)
    have R := slot_step (g := m.2) (ms := m.1) (H := H) (cu := cu) (xmm := #[]) (ir := ir1) (top := entryTop a) (F := ir.cfg.stackFrameSize) (fast := fast)
      (st := st) (pc := st.vm.pc) (ctx e1 e2 hw1) (by rw [e2]; exact X.image) P w (by rw [← he]; exact wU)
      (by rw [hn]; exact .run (RunOp.any h) (by cases op <;> first | (cases hf; done) | trivial)) (by rw [e3]; exact hlt)
      (by rw [hn, hspan.2]; exact hcost) (by rw [e2]; exact ⟨rfl, hcold, hfund, C.rel, C.at_, C.inv⟩)
    unfold SlotEnd at R ⊢
    rw [hn, hspan.2, hspan.1, ← he, e2] at R
    rw [hop]
    rcases R with ⟨c, st1, mt, k, r1, r2, -, r4, -⟩ | ⟨_, tgt, _, _, _, _, _, r3, _⟩ | ⟨code, vm', refund, id, mt, k, r1, r2⟩
    · rcases r1 with ⟨r1, rfl⟩ | ⟨_, r1, _⟩ <;> rw [r1] at S
      · cases ht : stepPackedIr ir sys st with
        | cont st' =>
          rw [ht] at S
          obtain ⟨e, -, c2⟩ : SameVm st1 st' := S
          have H1 := recount (st' := st') (n' := bmax - (cu + 1)) (C := (⟨r4.rel, r4.at_, r4.inv⟩ : Host arch a ir plan fast vmE _ (bmax - (cu + 1)) st1 mt.1))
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
      refine .inr (.inr ⟨code, vm', refund, id, mt, k, ?_, r2⟩)
      rw [r1] at S
      cases ht : stepPackedIr ir sys st with
      | halt c v => rw [ht] at S; obtain ⟨rfl, rfl⟩ : code = c ∧ vm' = v := S; rfl
      | cont => rw [ht] at S; exact S.elim
      | contSpan => rw [ht] at S; exact S.elim
      | haltSpan => rw [ht] at S; exact S.elim

/-- **An operation behind its debit.** -/
theorem op_end (X : Setting arch a ir plan fast H) (hj : j < plan.coldOocDescs.size) (hv : PackedIrStateValid st)
    (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s) (U : Upto ir plan j L (slowOp ir (drvInp plan).info s st.vm.pc))
    {op : IrOpView} (hop : ir.getSlot st.vm.pc = op) (h : CopyOp op) (hlt : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (hcu : ¬ st.vm.cu ≤ 0)
    (C : Host arch a ir plan fast vmE (offAt ir plan s) 1 st m.1.1) :
    CopyEnd H plan fast vmE j (slowOp ir (drvInp plan).info s st.vm.pc) 0 (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) st.vm.pc st m :=
  op_end_at (bmax := 1) (cu := 0) X hv (placed_ooc X.cov.fits X.starts hj) w (by decide) (Nat.le_refl 1) hop
    (by unfold slowOp; rw [hop]; exact copy_meter s _ h) U.walk h hlt hcold
    (by rw [Int64.le_iff_toInt_le] at hcu; have : ¬ st.vm.cu.toInt ≤ 0 := hcu; omega) C

end Sim

#trjitt_verify_axioms far_same
#trjitt_verify_axioms op_end_at
#trjitt_verify_axioms op_end

end Trjitt.Backend.X64Native
