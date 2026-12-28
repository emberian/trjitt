import Trjitt.Backend.X64SpentRun

/-!
# A guest that the head of a block sends away

The plan counts, for every block, the units up to its first operation that may trap (`Meter.At.sure`). `head_spent`: a guest with fewer runs out in the block and meets no
trap before.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64ProgramSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Backend.X64ProgramMem (HostReads)

open Trjitt.Backend.X64OpSimRegMacro
open Trjitt.Backend.X64OpSimMacro (sliceOp_macro)
open Trjitt.Backend.X64ColdMacro (HaltsAt Alike Cacheless)
open Trjitt.Backend.X64MeterCheck Trjitt.Backend.X64Emit.Meter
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

/-! ## 1. Operations that go on -/

/-- `t` lies behind `op`, and the stack region is where it was. -/
structure Next (op : IrOpView) (st t : PackedIrState) : Prop where
  pc    : t.vm.pc = st.vm.pc + op.slotSpan
  cold  : t.coldMidBlock = false
  stack : t.vm.mem.stack.vaddr = st.vm.mem.stack.vaddr ∧ t.vm.mem.stack.data.size = st.vm.mem.stack.data.size ∧ t.vm.mem.stack.writable = st.vm.mem.stack.writable

/-- The step goes on to the next operation and takes `n` units at least. -/
def GoesOn (op : IrOpView) (n : Nat) (st : PackedIrState) : PackedStepOutcome → Prop
  | .cont t => n ≤ 1 ∧ Next op st t
  | .contSpan d t _ => n ≤ d + 1 ∧ 1 ≤ d ∧ Next op st t
  | _ => False

theorem cond_goes {op : IrOpView} {st next : PackedIrState} {cost n : Nat} {oocPc : Nat → Nat} (hb : 256 ≤ st.vm.cu.toInt) (h1 : 1 ≤ cost) (h2 : cost ≤ 255) (hn : n ≤ cost)
    (h : Next op st next) : GoesOn op n st (stepMacroCond st cost oocPc next) := by
  have e : Nat.max 1 cost = cost := Nat.max_eq_right h1
  unfold stepMacroCond
  dsimp only
  rw [e, ite_eq_right (show ¬ st.vm.cu.toInt < (cost : Int) by omega)]
  split
  · exact ⟨by omega, h⟩
  · exact ⟨by omega, by omega, h⟩

/-- An access to the frame that the program was checked for finds the stack. -/
def FrameHit (cfg : AgaveConfig) (st : PackedIrState) : IrOpView → Prop
  | .fastFrameLoad w _ off | .fastFrameStoreReg w _ off | .fastFrameStoreImm w off _ =>
    st.vm.mem.stack.writable = true ∧ ∃ o, st.vm.mem.stack.offsetOf (st.vm.getReg 10 + sextInt64 off.toInt) w.bytes = some o
  | _ => True

theorem alu64_some {ver : Version} {op : AluOp} {i : Bool} {x y : UInt64} (h : (op == .div || op == .mod || op == .sdiv || op == .smod) = false) :
    ∃ v, evalAlu64 ver op i x y = some v := by
  cases op <;> first | (cases h; done) | exact ⟨_, rfl⟩ | (unfold evalAlu64; dsimp only; split <;> exact ⟨_, rfl⟩)

theorem alu32_some {ver : Version} {op : AluOp} {i : Bool} {x y : UInt64} (hok : alu32OpOk op = true) (h : (op == .div || op == .mod || op == .sdiv || op == .smod) = false) :
    ∃ v, evalAlu32 ver op i x y = some v := by
  cases op <;> first | (cases h; done) | (cases hok; done) | exact ⟨_, rfl⟩ | (unfold evalAlu32; dsimp only; split <;> exact ⟨_, rfl⟩)

theorem writeBytesLE_len (d : ByteArray) (o : Nat) (w : MemWidth) (x : UInt64) : (writeBytesLE d o w x).size = d.size := by
  simp [writeBytesLE_size]

theorem div_nonzero {a0 a1 : UInt32} (h : a1 ≠ 0) :
    ¬ (((if ((a0 >>> 1) &&& 1) == 1 then a1.toUInt64 else sext32To64 (Int32.ofUInt32 a1)) == 0) = true) := by
  have h1 : a1.toBitVec ≠ 0#32 := fun e => h (UInt32.toBitVec_inj.mp e)
  split
  · intro e
    refine h1 ?_
    have := congrArg UInt64.toBitVec (beq_iff_eq.mp e)
    have k : a1.toBitVec.setWidth 64 = 0#64 := this
    have := congrArg BitVec.toNat k
    apply BitVec.eq_of_toNat_eq
    simpa using this
  · intro e
    refine h1 ?_
    have := congrArg UInt64.toBitVec (beq_iff_eq.mp e)
    have k : a1.toBitVec.signExtend 64 = 0#64 := this
    have := congrArg BitVec.toInt k
    rw [BitVec.toInt_signExtend_of_le (by decide)] at this
    apply BitVec.eq_of_toInt_eq
    simpa using this

/-- **An operation in the middle of a block that cannot trap goes on.** -/
theorem op_goes {p : PackedIrProg} {sys : SyscallHandler} {op : IrOpView} {st : PackedIrState} {ver : Version} {n pc : Nat} (hcold : st.coldMidBlock = false)
    (hb : 256 ≤ st.vm.cu.toInt) (hf : mayFault op = false) (ht : op.isBlockTerminator = false) (hop : op.operandOk ver n pc = true)
    (hg : p.cfg.enableStackFrameGaps = false) (hs : FrameHit p.cfg st op) : GoesOn op (minCuOf op) st (stepOpView p sys op st false) := by
  cases op with
  | empty => cases hf
  | ldx | stx | stImm | fastWinLoad | fastWinStoreReg | fastWinStoreImm => cases hf
  | ja | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg | callImm | callSyscall | callReg | exit | fusedCmpBranch => cases ht
  | alu64Imm a d i =>
    obtain ⟨v, hv⟩ := alu64_some (ver := p.version) (i := true) (x := st.vm.getReg d) (y := sext32To64 i) hf
    simp only [stepOpView, VmState.getReg] at hv ⊢
    rw [hv]; exact ⟨Nat.le_refl 1, rfl, rfl, rfl, rfl, rfl⟩
  | alu64Reg a d s =>
    obtain ⟨v, hv⟩ := alu64_some (ver := p.version) (i := false) (x := st.vm.getReg d) (y := st.vm.getReg s) hf
    simp only [stepOpView, VmState.getReg] at hv ⊢
    rw [hv]; exact ⟨Nat.le_refl 1, rfl, rfl, rfl, rfl, rfl⟩
  | alu32Imm a d i =>
    obtain ⟨v, hv⟩ := alu32_some (ver := p.version) (i := true) (x := st.vm.getReg d) (y := sext32To64 i) (op := a) (Bool.and_eq_true_iff.mp hop).2 hf
    simp only [stepOpView, VmState.getReg] at hv ⊢
    rw [hv]; exact ⟨Nat.le_refl 1, rfl, rfl, rfl, rfl, rfl⟩
  | alu32Reg a d s =>
    obtain ⟨v, hv⟩ := alu32_some (ver := p.version) (i := false) (x := st.vm.getReg d) (y := st.vm.getReg s) (op := a) (Bool.and_eq_true_iff.mp hop).2 hf
    simp only [stepOpView, VmState.getReg] at hv ⊢
    rw [hv]; exact ⟨Nat.le_refl 1, rfl, rfl, rfl, rfl, rfl⟩
  | endian | lddw | frameBump => exact ⟨Nat.le_refl 1, rfl, rfl, rfl, rfl, rfl⟩
  | checkedWindow ws wr base mo span =>
    simp only [stepOpView]
    exact ⟨Nat.le_refl 1, by unfold PackedIrState.setWin; split <;> rfl, by unfold PackedIrState.setWin; split <;> rfl,
      by unfold PackedIrState.setWin; split <;> exact ⟨rfl, rfl, rfl⟩⟩
  | fastFrameLoad w d off =>
    obtain ⟨-, o, ho⟩ := hs
    have h := FrameGuest.load_stack (cfg := p.cfg) (m := st.vm.mem) hg ho
    simp only [stepOpView, VmState.getReg] at h ⊢
    rw [h]; exact ⟨Nat.le_refl 1, rfl, rfl, rfl, rfl, rfl⟩
  | fastFrameStoreReg w s off =>
    obtain ⟨hw, o, ho⟩ := hs
    have h := FrameGuest.store_stack (cfg := p.cfg) (m := st.vm.mem) (x := st.vm.getReg s) hg hw ho
    simp only [stepOpView, VmState.getReg] at h ⊢
    rw [h]; exact ⟨Nat.le_refl 1, rfl, rfl, rfl, writeBytesLE_len _ _ _ _, rfl⟩
  | fastFrameStoreImm w off i =>
    obtain ⟨hw, o, ho⟩ := hs
    have h := FrameGuest.store_stack (cfg := p.cfg) (m := st.vm.mem) (x := sext32To64 i) hg hw ho
    simp only [stepOpView, VmState.getReg] at h ⊢
    rw [h]; exact ⟨Nat.le_refl 1, rfl, rfl, rfl, writeBytesLE_len _ _ _ _, rfl⟩
  | nop c =>
    have := c.toNat_lt
    simp only [stepOpView, stepMacroFixed]
    refine cond_goes hb (Nat.le_max_left _ _) (Nat.max_le.mpr ⟨by decide, by omega⟩) ?_ ⟨rfl, rfl, rfl, rfl, rfl⟩
    show (if c == 0 then 1 else c.toNat) ≤ _
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _
  | macroOp k sp ct ca r0 r1 r2 r3 a0 a1 =>
    obtain ⟨t1, t2⟩ := decodeMacroCu_range ct
    obtain ⟨c1, c2⟩ := decodeMacroCu_range ca
    have m1 : minCuOf (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) ≤ IrOpView.decodeMacroCu ct := Nat.min_le_left _ _
    have m2 : minCuOf (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) ≤ IrOpView.decodeMacroCu ca := Nat.min_le_right _ _
    have pick : ∀ b : Bool, 1 ≤ (if b then IrOpView.decodeMacroCu ct else IrOpView.decodeMacroCu ca) ∧
        (if b then IrOpView.decodeMacroCu ct else IrOpView.decodeMacroCu ca) ≤ 255 ∧
        minCuOf (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) ≤ (if b then IrOpView.decodeMacroCu ct else IrOpView.decodeMacroCu ca) := fun b => by
      cases b
      · exact ⟨c1, c2, m2⟩
      · exact ⟨t1, t2, m1⟩
    have pickP : ∀ (P : Prop) [Decidable P], 1 ≤ (if P then IrOpView.decodeMacroCu ct else IrOpView.decodeMacroCu ca) ∧
        (if P then IrOpView.decodeMacroCu ct else IrOpView.decodeMacroCu ca) ≤ 255 ∧
        minCuOf (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) ≤ (if P then IrOpView.decodeMacroCu ct else IrOpView.decodeMacroCu ca) := fun P _ => by
      split
      · exact ⟨t1, t2, m1⟩
      · exact ⟨c1, c2, m2⟩
    have hop2 : macroArgsOk k ct ca r2 a0 a1 = true ∨ k = .pubkeyEqBranch := by
      cases k <;> first | exact .inr rfl | (simp only [IrOpView.operandOk, Bool.and_eq_true] at hop; exact .inl hop.2)
    cases k with
    | winLoadPair64 | winStorePair64 | pubkeyEqBranch => cases hf
    | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64 =>
      simp only [stepOpView, stepMacroOp, stepMacroFixed]
      exact cond_goes hb t1 t2 m1 ⟨rfl, hcold, rfl, rfl, rfl⟩
    | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 | u128Add | u128Sub =>
      simp only [stepOpView, stepMacroOp]
      exact cond_goes hb (pickP _).1 (pickP _).2.1 (pickP _).2.2 ⟨rfl, hcold, rfl, rfl, rfl⟩
    | constUdiv64 =>
      have h1 : a1 ≠ 0 := by simpa [macroArgsOk] using hop2
      simp only [stepOpView, stepMacroOp, stepMacroFixed]
      rw [ite_eq_right (div_nonzero h1)]
      exact cond_goes hb t1 t2 m1 ⟨rfl, hcold, rfl, rfl, rfl⟩
    | constUdiv32 =>
      have h1 : a1 ≠ 0 := by simpa [macroArgsOk] using hop2
      simp only [stepOpView, stepMacroOp, stepMacroFixed]
      rw [ite_eq_right (by simpa using h1)]
      exact cond_goes hb t1 t2 m1 ⟨rfl, hcold, rfl, rfl, rfl⟩

/-- **The last operation of a block** that cannot trap takes `minCuOf` units too. -/
theorem fused_goes {p : PackedIrProg} {sys : SyscallHandler} {w32 isImm : Bool} {a : AluOp} {cond : JmpCond} {d s : Sbpf.Reg} {off : Int16} {i c : Int32} {st : PackedIrState}
    (hb : 256 ≤ st.vm.cu.toInt) (hf : mayFault (.fusedCmpBranch w32 isImm a cond d s off i c) = false)
    (hok : w32 = true → alu32OpOk a = true) :
    ∃ t sv, stepOpView p sys (.fusedCmpBranch w32 isImm a cond d s off i c) st false = .contSpan 1 t sv := by
  have h0 : ¬ st.vm.cu - 1 ≤ 0 := fun h => by
    have := int64_sub_nat_toInt_exact st.vm.cu 1 (by omega)
    have e : (st.vm.cu - 1).toInt = st.vm.cu.toInt - (1 : Nat) := this
    rw [Int64.le_iff_toInt_le, e, Int64.toInt_zero] at h; omega
  simp only [stepOpView]
  split
  · rename_i h
    exfalso
    revert h
    cases w32 with
    | true =>
      cases isImm
      · obtain ⟨v, hv⟩ := alu32_some (ver := p.version) (i := false) (x := st.vm.getReg d) (y := st.vm.getReg s) (hok rfl) hf
        simp only [VmState.getReg] at hv ⊢; simp [hv]
      · obtain ⟨v, hv⟩ := alu32_some (ver := p.version) (i := true) (x := st.vm.getReg d) (y := sext32To64 i) (hok rfl) hf
        simp only [VmState.getReg] at hv ⊢; simp [hv]
    | false =>
      cases isImm
      · obtain ⟨v, hv⟩ := alu64_some (ver := p.version) (i := false) (x := st.vm.getReg d) (y := st.vm.getReg s) hf
        simp only [VmState.getReg] at hv ⊢; simp [hv]
      · obtain ⟨v, hv⟩ := alu64_some (ver := p.version) (i := true) (x := st.vm.getReg d) (y := sext32To64 i) hf
        simp only [VmState.getReg] at hv ⊢; simp [hv]
  · rw [ite_eq_right h0]
    exact ⟨_, _, rfl⟩

/-! ## 2. The head of a block -/

section Sim

variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}

theorem warm_eq {st : PackedIrState} (h : st.coldMidBlock = false) : ({ st with coldMidBlock := false } : PackedIrState) = st := by
  cases st; cases h; rfl

/-- What stays true of a guest on its way through a block. -/
structure InBlockOf (ir : PackedIrProg) (sys : SyscallHandler) (vm0 : VmState) (start : Nat) (st : PackedIrState) : Prop where
  cold  : st.coldMidBlock = false
  way   : Strides ir start st.vm.pc
  reach : PackedReach ir sys { vm := vm0 } st
  stack : st.vm.mem.stack.vaddr = FrameGuest.stackBase ∧ st.vm.mem.stack.data.size = vm0.mem.stack.data.size ∧ st.vm.mem.stack.writable = vm0.mem.stack.writable

/-- A step of the guest with more units that goes on, as `Took`. -/
theorem goes_took {op : IrOpView} {n : Nat} {st : PackedIrState} (h : GoesOn op n st (stepPackedIr ir sys st)) : ∃ c t, Took ir sys c st t ∧ n ≤ c ∧ Next op st t := by
  generalize ho : stepPackedIr ir sys st = o at h
  cases o with
  | cont t => exact ⟨1, t, .inl ⟨ho, rfl⟩, h.1, h.2⟩
  | contSpan d t sv => exact ⟨d + 1, t, .inr ⟨sv, ho, by have := h.2.1; omega⟩, h.1, h.2.2⟩
  | _ => exact h.elim

/-- **A guest with fewer units than the plan counts up to a block's first trap runs out in the block**, and makes no system call before. -/
theorem head_spent (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) {vm0 vmE : VmState} {st : PackedIrState} {g : HostSide}
    (G : Guest ir plan fast sys vm0 vmE st g) (hpc : st.vm.pc = ((drvInp plan).block i).startPc.toNat) (hcold : st.coldMidBlock = false)
    (hstk : st.vm.mem.stack.vaddr = FrameGuest.stackBase ∧ st.vm.mem.stack.data.size = vm0.mem.stack.data.size ∧ st.vm.mem.stack.writable = vm0.mem.stack.writable)
    (h0 : 0 ≤ st.vm.cu.toInt) (hs : st.vm.cu.toInt < ((meterAt ir plan i).sure : Int)) : Spent ir sys st := by
  obtain ⟨eS, eE, -⟩ := X.start_eq hi
  have hBd := X.bounds hi
  rw [eS, eE] at hBd
  obtain ⟨-, hall⟩ := X.strides hi
  obtain ⟨h1, h2, h3⟩ := header_eq (plan := plan) hi
  have e : (meterAt ir plan i).sure = (scan ir ((drvInp plan).block i).endPc.toNat (((drvInp plan).block i).endPc.toNat - ((drvInp plan).block i).startPc.toNat + 1)
      ((drvInp plan).block i).startPc.toNat 0 none).2 := by
    have := (X.meter.block i (by rw [ofPlan_headers_size]; exact hi)).sure_eq
    unfold scanOf at this; rw [h1, h2] at this; exact this
  -- an operation the plan takes for one that cannot trap goes on, unless it ends the block
  have goes : ∀ {s : PackedIrState} {b : Int64}, InBlockOf ir sys vm0 ((drvInp plan).block i).startPc.toNat s → s.vm.pc < ((drvInp plan).block i).endPc.toNat →
      mayFault (ir.getSlot s.vm.pc) = false → 256 ≤ b.toInt → (ir.getSlot s.vm.pc).isBlockTerminator = false →
      ∃ c t, Took ir sys c (s.atCu b) t ∧ minCuOf (ir.getSlot s.vm.pc) ≤ c ∧ Next (ir.getSlot s.vm.pc) (s.atCu b) t := fun {s b} P hlt hf hb ht => by
    have hn : s.vm.pc < ir.numSlots := Nat.lt_of_lt_of_le hlt hBd.le
    refine goes_took ?_
    rw [Arm64SliceSim.stepPackedIr_hot (st := s.atCu b) (not_nonpos (by show 0 < b.toInt; omega)) hn P.cold rfl]
    rw [warm_eq (st := s.atCu b) P.cold]
    refine op_goes (sys := sys) (st := s.atCu b) P.cold hb hf ht (X.cov.wf.operands _ hn) X.cov.wf.noGaps ?_
    have hfr := X.cov.wf.frames _ hn
    have hit : ∀ {w : MemWidth} {off : Int16}, ir.version.manualStackFrameBump = false ∧ -(ir.cfg.stackFrameSize : Int) ≤ off.toInt ∧ off.toInt + (w.bytes.toNat : Int) ≤ 0 →
        s.vm.mem.stack.writable = true ∧ ∃ o, s.vm.mem.stack.offsetOf (s.vm.getReg 10 + sextInt64 off.toInt) w.bytes = some o := fun {w off} ⟨hv, k1, k2⟩ => by
      have hfast := X.cov.memFast hv
      have K := G.cover hfast
      have F := X64ColdOoc.framePos_of_reach (X.cov.fixed hfast) X.sysWf.pcWf (fun _ _ _ h => X.sysWf.fp h) G.entry.regsWf G.entry.frames rfl
        (by rw [P.stack.2.1]; exact K.covers) P.reach (P.stack.2.2.trans K.writable)
      exact ⟨F.writable, FrameGuest.offsetOf_frame (F := ir.cfg.stackFrameSize) (by
        simp only [FrameGuest.frameFits, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨k1, k2⟩) P.stack.1 F.lo F.hi⟩
    generalize ir.getSlot s.vm.pc = op at hfr
    cases op <;> first | trivial | exact hit hfr
  have term : ∀ {s : PackedIrState}, InBlockOf ir sys vm0 ((drvInp plan).block i).startPc.toNat s → s.vm.pc < ((drvInp plan).block i).endPc.toNat →
      (ir.getSlot s.vm.pc).isBlockTerminator = true → s.vm.pc + (ir.getSlot s.vm.pc).slotSpan = ((drvInp plan).block i).endPc.toNat := fun P hlt ht => by
    have := hBd.ends X.heads X.cov.wf.operands P.way hlt ht
    rwa [hall _ P.way hlt] at this
  refine scan_spent (P := InBlockOf ir sys vm0 ((drvInp plan).block i).startPc.toNat) (endPc := ((drvInp plan).block i).endPc.toNat) ?_ ?_
    _ _ 0 st ⟨hcold, by rw [hpc]; exact .refl _, G.reach, hstk⟩ hpc hBd.lt h0 (by rw [← e]; omega)
  · intro s b P hlt hf hb hn
    have ht : (ir.getSlot s.vm.pc).isBlockTerminator = false := by
      cases ht : (ir.getSlot s.vm.pc).isBlockTerminator with
      | false => rfl
      | true => have := term P hlt ht; omega
    obtain ⟨c, t, h1, h2, h3⟩ := goes P hlt hf hb ht
    refine ⟨⟨Nat.lt_of_lt_of_le hlt hBd.le, P.cold, fun x hx => by rw [hx] at ht; cases ht⟩, c, t, h1, h2, h3.pc, fun v => ⟨h3.cold, ?_, .units v ?_, ?_⟩⟩
    · show Strides ir _ t.vm.pc
      rw [h3.pc]
      show Strides ir _ (s.vm.pc + _)
      rw [← hall _ P.way hlt]
      exact P.way.trans (.step (.refl _))
    · exact PackedReach.took (.units b P.reach) h1
    · exact ⟨h3.stack.1.trans P.stack.1, h3.stack.2.1.trans P.stack.2.1, h3.stack.2.2.trans P.stack.2.2⟩
  · intro s P hlt hf hn hc0 hc1
    have hlt' : s.vm.pc < ir.numSlots := Nat.lt_of_lt_of_le hlt hBd.le
    have quiet : ∀ x, ir.getSlot s.vm.pc ≠ .callSyscall x := fun x hx => by
      rw [hx] at hc1
      have : s.vm.cu.toInt < ((1 : Nat) : Int) := hc1
      omega
    have Pl : Plain ir s := ⟨hlt', P.cold, quiet⟩
    have done : ∀ {c : Nat} {t : PackedIrState}, Took ir sys c (s.atCu 1024) t → minCuOf (ir.getSlot s.vm.pc) ≤ c → Spent ir sys s := fun h1 h2 => by
      rcases Took.poorer_any Pl hc0 h1 with ⟨k, -⟩ | ⟨-, k⟩
      · omega
      · exact .of_dry k
    cases ht : (ir.getSlot s.vm.pc).isBlockTerminator with
    | false =>
      obtain ⟨c, t, h1, h2, -⟩ := goes P hlt hf (b := 1024) (by decide) ht
      exact done h1 h2
    | true =>
      have hw := X.cov.wf.operands _ hlt'
      have hstep := Arm64SliceSim.stepPackedIr_hot (ir := ir) (sys := sys) (st := s.atCu 1024) (not_nonpos (by show 0 < (1024 : Int64).toInt; decide)) hlt' P.cold rfl
      generalize hop : ir.getSlot s.vm.pc = op at hf ht hc1 hw hstep
      cases op with
      | fusedCmpBranch w32 isImm aop cond d src off i1 c1 =>
        obtain ⟨t, sv, k⟩ := fused_goes (p := ir) (sys := sys) (st := { s.atCu 1024 with coldMidBlock := false }) (show 256 ≤ (1024 : Int64).toInt by decide) hf (fun h => by
          simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
          have := hw.1.1.2; rw [h] at this; exact this)
        refine done (c := 2) (t := t) (.inr ⟨sv, ?_, by decide⟩) (by rw [hop]; exact Nat.le_refl 2)
        rw [hstep]; show stepOpView ir sys (ir.getSlot s.vm.pc) _ false = _; rw [hop]; exact k
      | macroOp k => cases k <;> first | (cases ht; done) | (cases hf; done)
      | _ =>
        first
          | (cases ht; done)
          | (have : s.vm.cu.toInt < ((1 : Nat) : Int) := hc1
             omega)

end Sim

#trjitt_verify_axioms op_goes
#trjitt_verify_axioms head_spent

end Trjitt.Backend.X64ProgramSim
