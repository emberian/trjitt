import Trjitt.Backend.X64OpSimRaw
import Trjitt.Backend.X64OpSimAluAll
import Trjitt.Backend.X64OpSimDivMacro
import Trjitt.Ir.R10Frozen
import Trjitt.Backend.X64DriverTable

/-!
# Straight-line x86-64 slots of every kind, under one invariant

`run_slot` dispatches over the op families that stay inside a block outside a window slice: every ALU
op, division, general loads and stores with the copy-on-write callback, and frame accesses. All of
them keep `RunInv`. `run_slots` chains them along the bytes `emitX64Op` appends: the guest takes the
whole run and the host is behind it, or the guest halts at one slot and the host stands at that
slot's trap stub with the invariant intact (`RunHalt`). The invariant holds the C caller's saved
registers, so a halt goes on to the caller (`X64MemBetween.runHalt_haltRel`).
-/

namespace Trjitt.Backend.X64RunSlots
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64OpSimTrap (divOverflowId FaultStubEntry TrapStep)
open Trjitt.Backend.X64OpSimAluAll Trjitt.Backend.X64OpSimDivMacro Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64SlowSite Trjitt.Backend.X64OpSimMem
open Trjitt.Backend.X64SlowExec Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64OpSimRaw
open Trjitt.Backend.FrameGuest (stackBase frameFits)
open Trjitt.Backend.Arm64SliceSim (ContPath cu_pos_of_funded cu_pred_toInt)
open Trjitt.Backend.X64DriverTotal (TasksLe)

/-! ## The invariant -/

/-- What every straight-line slot keeps: the memory invariant under some layout, and, in a program
    with unchecked frame accesses, `r10` at least one frame of size `F` inside a writable stack. -/
structure RunInv (ver : Version) (cfg : AgaveConfig) (feat : Features) (env : HostEnv) (L : X64Site)
    (top : Nat) (fast : Bool) (F : Nat) (st : PackedIrState) (s : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  mem   : ∃ HL, MemInv ver cfg feat env HL L top st s
  frame : fast = true → FramePos F st

variable {ver : Version} {cfg : AgaveConfig} {feat : Features} {env : HostEnv} {HL : HostLayout} {L : X64Site}
  {top F : Nat} {fast : Bool} {st st' : PackedIrState} {s t : State}

/-- A slot that only computes in registers keeps the memory invariant. -/
theorem memInv_quiet (hq : Quiet feat st s st' t) (h : MemInv ver cfg feat env HL L top st s) :
    MemInv ver cfg feat env HL L top st' t := by
  obtain ⟨hf, hm, hfr, h10⟩ := id hq
  have hp := h.inv.proc
  exact h.sameMem (by rw [hq.proc]) hf.pkru (hf.gpr _ hotMask_spares_rsp) (hf.gpr _ hotMask_spares_rbp)
    (hf.ac.trans hp.ac) (hf.df.trans h.df) ((congrArg _ hf.thread).trans hp.shstk) hm hfr h10

/-- The stack region is the arena's, so the frame position moves with `r10` only. -/
theorem framePos_of (h : MemInv ver cfg feat env HL L top st s) {HL' : HostLayout}
    (h' : MemInv ver cfg feat env HL' L top st' t) (h10 : st'.vm.getReg 10 = st.vm.getReg 10)
    (hF : FramePos F st) : FramePos F st' := by
  obtain ⟨_, _, _, g4, g5, _⟩ := h.inv.gmem
  obtain ⟨_, _, _, k4, k5, _⟩ := h'.inv.gmem
  exact ⟨by rw [k5, ← g5]; exact hF.writable, by rw [h10]; exact hF.lo, by rw [h10, k4, ← g4]; exact hF.hi⟩

/-- `r10` is readable at `[rsp + 32]`. -/
theorem srcOk_of (h : MemInv ver cfg feat env HL L top st s) {src : Sbpf.Reg} (hs : src.toNat < 11) :
    SrcOk feat s st.vm src := by
  by_cases h10 : src.toNat < 10
  · exact .inl h10
  · refine .inr ⟨UInt8.toNat_inj.mp (by show src.toNat = 10; omega), ?_⟩
    obtain ⟨o, h1, h2, h3, _⟩ := h.rsp
    have ht := h.topIn
    have hst : L.arena.hostSpSpan = env.stack := h.stack.symm
    have e1 : L.arena.spSize = env.stack.len := congrArg HostSpan.len hst
    have e2 : L.arena.spBase = env.stack.base := congrArg HostSpan.base hst
    exact GuestR10.of_inv h.inv (o := o) (by rw [e1]; omega) (by rw [e2]; exact h1)

/-! ## The slots -/

/-- The slot kinds, with the operand ranges the decoder guarantees. `fast` is the program's use of
    unchecked frame accesses of frame size `F`. -/
inductive RunOp (fast : Bool) (F : Nat) : IrOpView → Prop
  | alu {op} (h : AluSlot op) (hs : ∀ src, aluSrc op = some src → src.toNat < 11) : RunOp fast F op
  | div {op} (h : DivSlot op) (hs : ∀ src, aluSrc op = some src → src.toNat < 11) : RunOp fast F op
  | ldx (w : MemWidth) (d : Fin 10) (src : Sbpf.Reg) (off : Int16) (hs : src.toNat < 11) :
      RunOp fast F (.ldx w d.val.toUInt8 src off)
  | stx (w : MemWidth) (dst src : Sbpf.Reg) (off : Int16) (hd : dst.toNat < 11) (hs : src.toNat < 11) :
      RunOp fast F (.stx w dst src off)
  | stImm (w : MemWidth) (dst : Sbpf.Reg) (off : Int16) (imm : Int32) (hd : dst.toNat < 11) :
      RunOp fast F (.stImm w dst off imm)
  | frameLoad (w : MemWidth) (d : Fin 10) (off : Int16) (hf : fast = true) (hfit : frameFits F w off = true) :
      RunOp fast F (.fastFrameLoad w d.val.toUInt8 off)
  | frameStoreReg (w : MemWidth) (r : Sbpf.Reg) (off : Int16) (hr : r.toNat < 11) (hf : fast = true)
      (hfit : frameFits F w off = true) : RunOp fast F (.fastFrameStoreReg w r off)
  | frameStoreImm (w : MemWidth) (off : Int16) (imm : Int32) (hf : fast = true) (hfit : frameFits F w off = true) :
      RunOp fast F (.fastFrameStoreImm w off imm)

theorem movesR10_imm (op : AluOp) (d : Fin 10) (imm : Int32) :
    movesR10 (.alu64Imm op d.val.toUInt8 imm) = false := by
  have h : (d.val.toUInt8 == 10) = false := by revert d; decide
  cases op <;> simp [movesR10, h]

/-- None of them writes `r10`. -/
theorem RunOp.r10 {op : IrOpView} (h : RunOp fast F op) : movesR10 op = false := by
  cases h with
  | alu h _ => cases h <;> first | rfl | exact movesR10_imm _ _ _
  | div h _ => cases h <;> first | rfl | exact movesR10_imm _ _ _
  | ldx => rfl
  | stx => rfl
  | stImm => rfl
  | frameLoad => rfl
  | frameStoreReg => rfl
  | frameStoreImm => rfl

/-- What the slots need of the final image: the ids in `[B, N)`, which the blocks allocate for their
    stubs, are bound inside it, it is within the code span and `rel32` reach, and the two translation
    helpers are at their ids. (Not every id is bound inside: an empty table's label is the end.) -/
structure ImageOk (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver a.profile env sys) (cfg : AgaveConfig) (cb : CodeBuf) (offs : Array UInt32)
    (tid : UInt32) (T : FixedTargets) (B N : Nat) : Prop where
  wf     : X64RelaxFixupsWf cb
  ids    : N ≤ offs.size
  id32   : N ≤ 2 ^ 32
  bound  : ∀ i, B ≤ i → i < N → offs[i]!.toNat ≤ cb.bytes.size ∧
             x64RemapOff cb offs offs[i]!.toNat < (finalizeX64CodeBuf cb offs tid).1.size
  buf    : cb.bytes.size < 2 ^ 31
  len    : (finalizeX64CodeBuf cb offs tid).1.size ≤ env.code.len
  size   : (finalizeX64CodeBuf cb offs tid).1.size < 2 ^ 31
  loadId : T.translateLoad.toNat < offs.size ∧ offs[T.translateLoad.toNat]!.toNat ≤ cb.bytes.size ∧
             x64RemapOff cb offs offs[T.translateLoad.toNat]!.toNat < (finalizeX64CodeBuf cb offs tid).1.size
  storeId : T.translateStore.toNat < offs.size ∧ offs[T.translateStore.toNat]!.toNat ≤ cb.bytes.size ∧
             x64RemapOff cb offs offs[T.translateStore.toNat]!.toNat < (finalizeX64CodeBuf cb offs tid).1.size
  loads  : LoadsAt a H cfg (finalizeX64CodeBuf cb offs tid).1
             (x64RemapOff cb offs offs[T.translateLoad.toNat]!.toNat)
  stores : StoresAt a H cfg (finalizeX64CodeBuf cb offs tid).1
             (x64RemapOff cb offs offs[T.translateStore.toNat]!.toNat)

/-- Trap stub `id`, for a halt at `haltPc` with `code` and `refund` units of the block debit to
    return, was allocated by an emission whose task lists `E` extends. -/
def TrapOf (E : EmitState) (id haltPc : UInt32) (refund : Int) (code : ExitCode) : Prop :=
  ∃ (st : EmitState) (len kind : UInt8), id = (st.allocFaultStub haltPc refund code len kind).2 ∧
    TasksLe (st.allocFaultStub haltPc refund code len kind).1 E

/-- An allocation only appends to the task lists. -/
theorem tasksLe_alloc (st : EmitState) (haltPc : UInt32) (refund : Int) (code : ExitCode) (len kind : UInt8) :
    TasksLe st (st.allocFaultStub haltPc refund code len kind).1 := by
  rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
  exact ⟨by simp [EmitState.allocFaultStub], by simp [EmitState.allocFaultStub], List.prefix_refl _, fun _ _ h => h, .refl _⟩

/-- **The guest halts at this slot, and the host stands at the slot's trap stub.** The registers and the
    memory invariant there are those of the state before the slot. The meter lacks the unit of this slot, what the
    stub gives back, and `β`: the units that `st` has beyond those of the guest that runs natively. -/
def RunHalt (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver a.profile env sys) (cfg : AgaveConfig) (L : X64Site) (top : Nat) (E : EmitState)
    (cb : CodeBuf) (offs : Array UInt32) (tid : UInt32) (ir : PackedIrProg) (β : Int) (st : PackedIrState)
    (ms : X64Arch.MachineState) (g : HostSide) : Prop :=
  ∃ (code : ExitCode) (vm' : VmState) (refund : Int) (id : UInt32) (mt : X64Arch.MachineState) (k : Nat),
    stepPackedIr ir sys st = .halt code vm' ∧ StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
    (TrapOf E id st.vm.pc.toUInt32 refund code ∧ refund.natAbs < 2 ^ 30 ∧ code ≠ .syscallAbort) ∧
    st.vm.pc < ir.numSlots ∧ (vm'.regs = st.vm.regs ∧ vm'.pc = st.vm.pc ∧ vm'.cu = st.vm.cu - 1) ∧
    X64Boundary mt.1 st (refund + 1 + β) ∧
    X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs offs[id.toNat]!.toNat)
      mt.1 ∧
    ∃ HL', MemInv ver cfg a.profile.feat env HL' L top st mt.1

/-- **The host refused a store because the meter was below 0**, and native code stands at the slot's trap stub, whatever
    the guest does there. The guest that runs natively has no unit left for this slot. -/
def RunLost (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver a.profile env sys) (cfg : AgaveConfig) (L : X64Site) (top : Nat) (E : EmitState)
    (cb : CodeBuf) (offs : Array UInt32) (tid : UInt32) (ir : PackedIrProg) (β : Int) (st : PackedIrState)
    (ms : X64Arch.MachineState) (g : HostSide) : Prop :=
  ∃ (code : ExitCode) (haltPc : UInt32) (refund : Int) (id : UInt32) (mt : X64Arch.MachineState) (k : Nat),
    StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
    (TrapOf E id haltPc refund code ∧ refund.natAbs < 2 ^ 30 ∧ code ≠ .syscallAbort) ∧
    X64Boundary mt.1 st (refund + 1 + β) ∧ 1 ≤ st.vm.cu.toInt ∧
    (mt.1.cpu.gpr.get x64Cu + BitVec.ofInt 64 refund).toInt < 0 ∧
    X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs offs[id.toNat]!.toNat)
      mt.1 ∧
    ∃ HL', MemInv ver cfg a.profile.feat env HL' L top st mt.1

/-- Later states of an emission know the same stubs. -/
theorem TrapOf.mono {E E' : EmitState} {id haltPc : UInt32} {refund : Int} {code : ExitCode} (hE : TasksLe E E')
    (h : TrapOf E id haltPc refund code) : TrapOf E' id haltPc refund code := by
  obtain ⟨st, len, kind, h1, h2⟩ := h
  exact ⟨st, len, kind, h1, h2.trans hE⟩

theorem RunHalt.mono {a : X64Arch} {env : HostEnv} {sys : SyscallHandler} {H : HostCallContract ver a.profile env sys}
    {L : X64Site} {E E' : EmitState} {cb : CodeBuf} {offs : Array UInt32} {tid : UInt32} {ir : PackedIrProg}
    {ms : X64Arch.MachineState} {g : HostSide} (hE : TasksLe E E')
    {β : Int} (h : RunHalt a H cfg L top E cb offs tid ir β st ms g) : RunHalt a H cfg L top E' cb offs tid ir β st ms g := by
  obtain ⟨code, vm', refund, id, mt, k, h1, h2, ⟨h3, h4⟩, h5⟩ := h
  exact ⟨code, vm', refund, id, mt, k, h1, h2, ⟨h3.mono hE, h4⟩, h5⟩

theorem RunLost.mono {a : X64Arch} {env : HostEnv} {sys : SyscallHandler} {H : HostCallContract ver a.profile env sys}
    {L : X64Site} {E E' : EmitState} {cb : CodeBuf} {offs : Array UInt32} {tid : UInt32} {ir : PackedIrProg}
    {ms : X64Arch.MachineState} {g : HostSide} (hE : TasksLe E E') {β : Int}
    (h : RunLost a H cfg L top E cb offs tid ir β st ms g) : RunLost a H cfg L top E' cb offs tid ir β st ms g := by
  obtain ⟨code, pc, refund, id, mt, k, h1, ⟨h2, h3⟩, h4⟩ := h
  exact ⟨code, pc, refund, id, mt, k, h1, ⟨h2.mono hE, h3⟩, h4⟩

section Slot

variable {a : X64Arch} {sys : SyscallHandler} {H : HostCallContract ver a.profile env sys}
  {ir : PackedIrProg} {plan : MachPlan} {ms : X64Arch.MachineState} {g : HostSide} {b cb : CodeBuf}
  {tk : EmitTasks} {offs : Array UInt32} {tid : UInt32} {n β : Int} {paid : Int} {cuB B N : Nat} {w0 w1 : Bool} {E : EmitState}

/-- The effect of a run on the invariant. -/
def Keeps (ver : Version) (cfg : AgaveConfig) (feat : Features) (env : HostEnv) (L : X64Site) (top : Nat)
    (fast : Bool) (F : Nat) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Effect := fun _ _ st' t => RunInv ver cfg feat env L top fast F st' t

/-- `RunInv` from the memory invariant after the step and `r10` unchanged. -/
theorem keeps_of {E : Effect} {next off' : Nat} {img : ByteArray} (hwf : OperandWf ir)
    (hcold : st.coldMidBlock = false) (hm : movesR10 (ir.getSlot st.vm.pc) = false)
    (hI : RunInv ver cfg a.profile.feat env L top fast F st ms.1)
    (hE : ∀ st' t, E st ms.1 st' t → ∃ HL', MemInv ver cfg a.profile.feat env HL' L top st' t)
    (h : OSlotStep a H E img ir st ms g n next off') :
    OSlotStep a H (Keeps ver cfg a.profile.feat env L top fast F) img ir st ms g n next off' := by
  obtain ⟨st', mt, k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨HL', hM'⟩ := hE _ _ h9
  obtain ⟨HL0, hM⟩ := hI.mem
  exact ⟨st', mt, k, h1, h2, h3, h4, h5, h6, h7, h8, ⟨HL', hM'⟩, fun hf =>
    framePos_of hM hM' (stepPackedIr_r10 hwf hcold hm (.inl h1)) (hI.frame hf)⟩

/-- The meter and the registers at a trap stub are those before the slot. -/
theorem boundary_of_stub {base : ZellicX86.Addr} {img : ByteArray} {off : Nat} {refund : Int} {vm' : VmState}
    (h : FaultStubEntry a.profile.feat base img off refund vm' s) (hr : vm'.regs = st.vm.regs)
    (hcu : vm'.cu = st.vm.cu - 1) : X64Boundary s st (refund + 1) :=
  ⟨x64SimRel_of_regs h.regs hr.symm, by
    rw [h.meter, hcu]; exact (X64Rel.cu_debit_step st.vm.cu refund).symm⟩

theorem halt_of_trap {code : ExitCode} {vm' : VmState} {refund β : Int} {id : UInt32}
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1)
    (T : TrapOf E id st.vm.pc.toUInt32 refund code) (hrf : refund.natAbs < 2 ^ 30) (hec : code ≠ .syscallAbort)
    (h : TrapStep a env.code.base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms code vm' (refund + β)
      (x64RemapOff cb offs offs[id.toNat]!.toNat))
    (hpc : st.vm.pc < ir.numSlots) (hvm : vm'.regs = st.vm.regs ∧ vm'.pc = st.vm.pc ∧ vm'.cu = st.vm.cu - 1) :
    RunHalt a H cfg L top E cb offs tid ir β st ms g := by
  obtain ⟨mt, k, h1, h2, h3, h4⟩ := h
  have hbd := boundary_of_stub h3 hvm.1 hvm.2.2
  rw [show refund + β + 1 = refund + 1 + β by omega] at hbd
  exact ⟨code, vm', refund, id, mt, k + 1, h1, X64Arch.stepN_oracle_of_machine a H g h2, ⟨T, hrf, hec⟩, hpc, hvm,
    hbd, h3.host, HL, memInv_quiet (st' := st) ⟨h4, rfl, rfl, rfl⟩ hI⟩

theorem halt_of_mem {vm' : VmState} {addr : UInt64} {refund β : Int} {id : UInt32}
    (T : TrapOf E id st.vm.pc.toUInt32 refund .accessViolation) (hrf : refund.natAbs < 2 ^ 30)
    (h : MemTrap a H cfg L top (finalizeX64CodeBuf cb offs tid).1 ir st ms g vm' addr (refund + β)
      (x64RemapOff cb offs offs[id.toNat]!.toNat))
    (hpc : st.vm.pc < ir.numSlots) (hvm : vm'.regs = st.vm.regs ∧ vm'.pc = st.vm.pc ∧ vm'.cu = st.vm.cu - 1) :
    RunHalt a H cfg L top E cb offs tid ir β st ms g := by
  obtain ⟨mt, k, h1, h2, h3, h4, _⟩ := h
  have hbd := boundary_of_stub h3 hvm.1 hvm.2.2
  rw [show refund + β + 1 = refund + 1 + β by omega] at hbd
  exact ⟨_, vm', refund, id, mt, k, h1, h2, ⟨T, hrf, by decide⟩, hpc, hvm, hbd, h3.host, h4⟩

theorem lost_of_mem {β : Int} {id : UInt32}
    (T : TrapOf E id st.vm.pc.toUInt32 0 .accessViolation) (hcu : ¬ st.vm.cu ≤ 0)
    (h : MemLost a H cfg L top (finalizeX64CodeBuf cb offs tid).1 st ms g (β + 1)
      (x64RemapOff cb offs offs[id.toNat]!.toNat)) :
    RunLost a H cfg L top E cb offs tid ir β st ms g := by
  obtain ⟨mt, k, hrun, hbd, hlow, hat, hinv⟩ := h
  have h1 : 1 ≤ st.vm.cu.toInt := by
    have : ¬ st.vm.cu.toInt ≤ 0 := fun hle => hcu (Int64.le_iff_toInt_le.mpr hle)
    omega
  refine ⟨.accessViolation, st.vm.pc.toUInt32, 0, id, mt, k, hrun, ⟨T, by decide, by decide⟩,
    ?_, h1, ?_, hat, hinv⟩
  · rwa [show (0 : Int) + 1 + β = β + 1 by omega]
  · simpa using hlow

/-- Both fault arguments name allocated stubs, including when they coincide. -/
theorem traps_of_div {pc : UInt32} {refund : Int} {is32 isImm : Bool} {op : AluOp} {d src : Sbpf.Reg} {imm : Int32}
    (ht : trapsOnDiv op = true)
    (hE : TasksLe (emitAluAt ⟨tk, b⟩ ir.version pc refund w0 w1 is32 isImm op d src imm) E) :
    TrapOf E (stubZero tk) pc refund .divByZeroOrOverflow ∧ TrapOf E (divOverflowId tk op) pc refund .divByZeroOrOverflow := by
  let z := (EmitState.mk tk b).allocFaultStub pc refund .divByZeroOrOverflow 0 faultKindDivZero
  have hz : TasksLe z.1 E := by
    refine TasksLe.trans ?_ hE
    cases op <;> first
      | exact absurd ht (by decide)
      | exact .of_eq rfl rfl rfl rfl
      | exact (tasksLe_alloc z.1 pc refund .divByZeroOrOverflow 0 faultKindDivOverflow).trans (.of_eq rfl rfl rfl rfl)
  have H : TrapOf E (stubZero tk) pc refund .divByZeroOrOverflow := ⟨_, _, _, rfl, hz⟩
  refine ⟨H, ?_⟩
  cases op <;> first
    | exact H
    | refine ⟨z.1, 0, faultKindDivOverflow, rfl, TasksLe.trans ?_ hE⟩; exact .of_eq rfl rfl rfl rfl

def divIds : AluOp → Nat
  | .sdiv | .smod => 2
  | .div | .mod => 1
  | _ => 0

/-- The ids a slot allocates for its trap stubs. -/
def slotIds : IrOpView → Nat
  | .alu64Imm op .. | .alu64Reg op .. | .alu32Imm op .. | .alu32Reg op .. => divIds op
  | .ldx .. | .stx .. | .stImm .. => 1
  | _ => 0

/-- The two arguments passed to the division simulation are inside the
    allocation for this slot. Unsigned division needs exactly one id. -/
theorem divIndices (tk : EmitTasks) {op : AluOp} (ht : trapsOnDiv op = true) :
    0 < divIds op ∧ ∃ j, j < divIds op ∧
      divOverflowId tk op = (tk.targetOffs.size + j + tk.targets.skip).toUInt32 := by
  cases op <;> first
    | exact absurd ht (by decide)
    | exact ⟨by decide, 0, by decide, rfl⟩
    | exact ⟨by decide, 1, by decide, by simp only [divOverflowId, Array.size_push]⟩

/-- **One straight-line slot**, at the bytes `emitX64Op` appends to `b`. -/
theorem run_slot (P : ImageOk a H ir.cfg cb offs tid tk.targets B N) (hwf : OperandWf ir)
    (hop : RunOp fast F (ir.getSlot st.vm.pc)) (hg : ir.cfg.enableStackFrameGaps = false)
    (hver : ir.version = ver) (hbias : tk.targets.frameBias = L.bias) (hb : L.bias ≤ 3968)
    (hB : B ≤ tk.targetOffs.size)
    (hid : tk.targetOffs.size + slotIds (ir.getSlot st.vm.pc) + tk.targets.skip ≤ N) 
    (hE : TasksLe (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 false none) E)
    (hn : n = restCu paid cuB) (hn30 : n.natAbs < 2 ^ 30)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hI : RunInv ver ir.cfg a.profile.feat env L top fast F st ms.1) (hrel : X64Boundary ms.1 st (n + 1 + β))
    (hw : CodeBufFixupsWf b)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 false none).cb cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    OSlotStep a H (Keeps ver ir.cfg a.profile.feat env L top fast F) (finalizeX64CodeBuf cb offs tid).1 ir st ms g (n + β)
        (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan)
        (x64RemapOff cb offs
          (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 false none).cb.bytes.size) ∨
      RunHalt a H ir.cfg L top E cb offs tid ir β st ms g ∨
      RunLost a H ir.cfg L top E cb offs tid ir β st ms g := by
  subst hver
  obtain ⟨HL, hM⟩ := hI.mem
  have wf := P.wf
  have hm := hop.r10
  have hrel' : X64Boundary ms.1 st ((n + β) + 1) := by
    rwa [show n + β + 1 = n + 1 + β by omega]
  have fresh : ∀ i, B ≤ i → i < N → i.toUInt32.toNat < offs.size ∧
      offs[i.toUInt32.toNat]!.toNat ≤ cb.bytes.size ∧
      x64RemapOff cb offs offs[i.toUInt32.toNat]!.toNat < (finalizeX64CodeBuf cb offs tid).1.size := fun i h1 h2 => by
    rw [toUInt32_toNat_of_lt (Nat.lt_of_lt_of_le h2 P.id32)]
    exact ⟨Nat.lt_of_lt_of_le h2 P.ids, P.bound i h1 h2⟩
  have T : ∀ {tl : UInt32}, slotIds (ir.getSlot st.vm.pc) = 1 → (tl.toNat < offs.size ∧
      offs[tl.toNat]!.toNat ≤ cb.bytes.size ∧
      x64RemapOff cb offs offs[tl.toNat]!.toNat < (finalizeX64CodeBuf cb offs tid).1.size) →
      Targets env cb offs tid tl (tk.targetOffs.size + tk.targets.skip).toUInt32 := fun h1 h =>
    have i0 := fresh (tk.targetOffs.size + tk.targets.skip) (by omega) (by omega)
    ⟨h.1, h.2.1, i0.1, i0.2.1, P.len, P.size, h.2.2, i0.2.2⟩
  generalize hopv : ir.getSlot st.vm.pc = op at hop ext hm hid T hE ⊢
  have hm' : movesR10 (ir.getSlot st.vm.pc) = false := by rw [hopv]; exact hm
  cases hop with
  | alu h hs =>
    exact .inl (keeps_of hwf hcold hm' hI (fun st' t e => ⟨HL, memInv_quiet e.quiet hM⟩)
      (.of_slotStep (alu_emitX64Op a env.code.base h hcu hpc hcold hopv (fun src he => srcOk_of hM (hs src he))
        hrel' hw wf ext hat)))
  | div h hs =>
    have hspan : op.slotSpan = 1 := by cases h <;> rfl
    rw [hspan]
    have S : StubsOk cb offs tid (stubZero tk) (divOverflowId tk (divAlu op)) := by
      have ht : trapsOnDiv (divAlu op) = true := by cases h <;> rename_i sg q _ _ <;> cases sg <;> cases q <;> rfl
      have h2 : slotIds op = divIds (divAlu op) := by cases h <;> rfl
      obtain ⟨hp, j, hj, e⟩ := divIndices tk ht
      have i0 := fresh (tk.targetOffs.size + tk.targets.skip) (by omega) (by omega)
      have i1 := fresh (tk.targetOffs.size + j + tk.targets.skip) (by omega) (by omega)
      rw [e]
      exact ⟨i0.1, i0.2.1, i0.2.2, i1.1, i1.2.1, i1.2.2, P.buf⟩
    have tr : TrapOf E (stubZero tk) st.vm.pc.toUInt32 n .divByZeroOrOverflow ∧
        TrapOf E (divOverflowId tk (divAlu op)) st.vm.pc.toUInt32 n .divByZeroOrOverflow := by
      rw [hn]
      cases h <;> rename_i sg q _ _ <;> exact traps_of_div (by cases sg <;> cases q <;> rfl) hE
    rcases div_emitX64Op a env.code.base (sys := sys) h hcu hpc hcold hopv (fun src he => srcOk_of hM (hs src he)) hrel' hw wf
      ext S hat with h | h | h
    · exact .inl (keeps_of hwf hcold hm' hI (fun st' t e => ⟨HL, memInv_quiet e.quiet hM⟩) (.of_slotStep h))
    · exact .inr (.inl (halt_of_trap hM tr.1 hn30 (by decide) h hpc ⟨rfl, rfl, rfl⟩))
    · exact .inr (.inl (halt_of_trap hM tr.2 hn30 (by decide) h hpc ⟨rfl, rfl, rfl⟩))
  | ldx w d src off hs =>
    have tr : TrapOf E (tk.targetOffs.size + tk.targets.skip).toUInt32 st.vm.pc.toUInt32 (restCu paid cuB)
        .accessViolation := ⟨⟨tk, b⟩, w.bytes.toUInt8, faultKindLoadAv, rfl, by
          refine TasksLe.trans ?_ hE; exact .of_eq rfl rfl rfl rfl⟩
    rw [emitX64Op_ldx] at ext ⊢
    rcases sim_ldx (H := H) (g := g) (w0 := w0) (w1 := w1) hopv hs hcu hpc hcold hM hrel' hw wf ext (T rfl P.loadId) hat P.loads with h | h
    · exact .inl (keeps_of hwf hcold hm' hI (fun _ _ e => let ⟨HL', _, hI'⟩ := e.1.1; ⟨HL', hI'⟩) h)
    · exact .inr (.inl (halt_of_mem (hn ▸ tr) hn30 h hpc ⟨rfl, rfl, rfl⟩))
  | stx w dst src off hd hs =>
    subst hn
    have tr : TrapOf E (tk.targetOffs.size + tk.targets.skip).toUInt32 st.vm.pc.toUInt32 0
        .accessViolation := ⟨⟨tk, b⟩, w.bytes.toUInt8, faultKindStoreAv, rfl, by
          refine TasksLe.trans ?_ hE; exact .of_eq rfl rfl rfl rfl⟩
    rw [emitX64Op_stx] at ext ⊢
    rcases sim_stx (H := H) (g := g) (w0 := w0) (w1 := w1) hopv hd hs (by omega) hcu hpc hcold hM hrel hw wf ext (T rfl P.storeId) hat P.stores with h | h | h
    · exact .inl (keeps_of hwf hcold hm' hI (fun _ _ e => e.1.1) h)
    · rw [← Int.zero_add β] at h
      exact .inr (.inl (halt_of_mem tr (by decide) h hpc ⟨rfl, rfl, rfl⟩))
    · exact .inr (.inr (lost_of_mem tr hcu h))
  | stImm w dst off imm hd =>
    subst hn
    have tr : TrapOf E (tk.targetOffs.size + tk.targets.skip).toUInt32 st.vm.pc.toUInt32 0
        .accessViolation := ⟨⟨tk, b⟩, w.bytes.toUInt8, faultKindStoreAv, rfl, by
          refine TasksLe.trans ?_ hE; exact .of_eq rfl rfl rfl rfl⟩
    rw [emitX64Op_stImm] at ext ⊢
    rcases sim_stImm (H := H) (g := g) (w0 := w0) (w1 := w1) hopv hd (by omega) hcu hpc hcold hM hrel hw wf ext (T rfl P.storeId) hat P.stores with h | h | h
    · exact .inl (keeps_of hwf hcold hm' hI (fun _ _ e => e.1.1) h)
    · rw [← Int.zero_add β] at h
      exact .inr (.inl (halt_of_mem tr (by decide) h hpc ⟨rfl, rfl, rfl⟩))
    · exact .inr (.inr (lost_of_mem tr hcu h))
  | frameLoad w d off hf hfit =>
    have e : (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.fastFrameLoad w d.val.toUInt8 off) paid cuB w0 w1 false none).cb =
        emitX64FastFrameLoad b w d.val.toUInt8 (x64FrameDisp L.bias off) := by rw [← hbias]; rfl
    rw [e] at ext ⊢
    exact .inl (keeps_of hwf hcold hm' hI (fun _ _ e => ⟨HL, e.1⟩)
      (.of_slotStep (sim_fastFrameLoad hopv hg hfit hb (hI.frame hf) hM hcu hpc hcold hrel' hw wf ext hat)))
  | frameStoreReg w r off hr hf hfit =>
    have e : (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.fastFrameStoreReg w r off) paid cuB w0 w1 false none).cb =
        emitX64FastFrameStoreReg b w r (x64FrameDisp L.bias off) := by rw [← hbias]; rfl
    rw [e] at ext ⊢
    exact .inl (keeps_of hwf hcold hm' hI (fun _ _ e => ⟨HL, e.1⟩)
      (.of_slotStep (sim_fastFrameStoreReg hr hopv hg hfit hb (hI.frame hf) hM hcu hpc hcold hrel' hw wf P.len ext hat)))
  | frameStoreImm w off imm hf hfit =>
    have e : (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.fastFrameStoreImm w off imm) paid cuB w0 w1 false none).cb =
        emitX64FastFrameStoreImm b w (x64FrameDisp L.bias off) imm := by rw [← hbias]; rfl
    rw [e] at ext ⊢
    exact .inl (keeps_of hwf hcold hm' hI (fun _ _ e => ⟨HL, e.1⟩)
      (.of_slotStep (sim_fastFrameStoreImm hopv hg hfit hb (hI.frame hf) hM hcu hpc hcold hrel' hw wf P.len ext hat)))

/-! ## A run of slots -/

/-- `len` slots from `pc` to `pcEnd`, each a `RunOp`, each emitted by `emitX64Op` where the previous
    one ended. `cuB` counts the units of the block debit `paid` consumed before the slot. The helper
    ids `T` are the same along the run, the slots allocate their ids in `[B, N)`,
    and `E` is a later state of the emission. -/
inductive Straight (fast : Bool) (F : Nat) (ir : PackedIrProg) (plan : MachPlan) (cb : CodeBuf) (offs : Array UInt32)
    (T : FixedTargets) (B N : Nat) (E : EmitState) (paid : Int) (w0 w1 : Bool) : Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | nil (pc cuB off : Nat) : Straight fast F ir plan cb offs T B N E paid w0 w1 pc cuB off pc off 0
  | cons {b : CodeBuf} {tk : EmitTasks} {pc cuB pcEnd offEnd len : Nat} :
      RunOp fast F (ir.getSlot pc) → pc < ir.numSlots → CodeBufFixupsWf b →
      tk.targets = T → B ≤ tk.targetOffs.size →
      tk.targetOffs.size + slotIds (ir.getSlot pc) + tk.targets.skip ≤ N →
      TasksLe (emitX64Op ir plan ⟨tk, b⟩ pc (ir.getSlot pc) paid cuB w0 w1 false none) E →
      X64Ext (emitX64Op ir plan ⟨tk, b⟩ pc (ir.getSlot pc) paid cuB w0 w1 false none).cb cb →
      Straight fast F ir plan cb offs T B N E paid w0 w1 (pc + (ir.getSlot pc).slotSpan) (cuB + 1)
        (emitX64Op ir plan ⟨tk, b⟩ pc (ir.getSlot pc) paid cuB w0 w1 false none).cb.bytes.size pcEnd offEnd len →
      Straight fast F ir plan cb offs T B N E paid w0 w1 pc cuB b.bytes.size pcEnd offEnd (len + 1)

/-- **A straight run.** From a funded boundary with `n + len + β` units of debit, either the guest takes
    all `len` slots and the host stands behind them, or after fewer slots the guest halts at a trap stub
    or a store is refused because the meter is below 0. -/
theorem run_slots {T : FixedTargets} (P : ImageOk a H ir.cfg cb offs tid T B N) (hwf : OperandWf ir)
    (hg : ir.cfg.enableStackFrameGaps = false) (hver : ir.version = ver) (hbias : T.frameBias = L.bias)
    (hb : L.bias ≤ 3968) {pc cuB off pcEnd offEnd len : Nat}
    (lay : Straight fast F ir plan cb offs T B N E paid w0 w1 pc cuB off pcEnd offEnd len) :
    ∀ (n β : Int) (st : PackedIrState) (ms : X64Arch.MachineState),
      paid.natAbs + cuB + len < 2 ^ 30 → (cuB : Int) + len + n = paid →
      st.vm.pc = pc → st.coldMidBlock = false → (len : Int) ≤ st.vm.cu.toInt →
      X64Boundary ms.1 st (n + len + β) →
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs off) ms.1 →
      RunInv ver ir.cfg a.profile.feat env L top fast F st ms.1 →
      ∃ (j : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat),
        ContPath ir sys (fun q => RunOp fast F (ir.getSlot q)) j st st' ∧ StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
        ((j = len ∧ st'.vm.pc = pcEnd ∧ st'.coldMidBlock = false ∧ st'.vm.cu.toInt = st.vm.cu.toInt - len ∧
            X64Boundary mt.1 st' (n + β) ∧
            X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs offEnd) mt.1 ∧
            RunInv ver ir.cfg a.profile.feat env L top fast F st' mt.1) ∨
          (j < len ∧ st'.vm.cu.toInt = st.vm.cu.toInt - j ∧ (RunHalt a H ir.cfg L top E cb offs tid ir β st' mt g ∨
            RunLost a H ir.cfg L top E cb offs tid ir β st' mt g))) := by
  induction lay with
  | nil pc cuB off =>
    intro n β st ms _ _ hpc hcold _ hrel hat hI
    exact ⟨0, st, ms, 0, .refl st, .zero _, .inl ⟨rfl, hpc, hcold, by simp, by simpa using hrel, hat, hI⟩⟩
  | @cons b tk pc cuB pcEnd offEnd len hop hlt hw hT hB hid hE ext _ ih =>
    intro n β st ms hbd hsum hpc hcold hfund hrel hat hI
    subst hpc hT
    have hcu : ¬ st.vm.cu ≤ 0 := cu_pos_of_funded (m := len) (by omega)
    have hrel' : X64Boundary ms.1 st ((n + len) + 1 + β) := by
      rwa [show n + (len : Int) + 1 + β = n + ((len + 1 : Nat) : Int) + β by omega]
    rcases run_slot (g := g) P hwf hop hg hver hbias hb hB hid hE (n := n + len) (β := β)
      (by unfold restCu; omega) (by omega) hcu hlt hcold hI hrel' hw ext hat with h | h | h
    · obtain ⟨st1, m1, k1, hstep, hpc1, hcu1, _, hcold1, hrun1, hrel1, hat1, hI1⟩ := h
      have hcuInt : st1.vm.cu.toInt = st.vm.cu.toInt - 1 := by
        rw [hcu1]; exact cu_pred_toInt (by omega)
      obtain ⟨j, st', mt, k, hpath, hrun, hend⟩ := ih n β st1 m1 (by omega) (by omega) hpc1 hcold1 (by omega) hrel1 hat1 hI1
      refine ⟨j + 1, st', mt, k1 + k, .step hop hstep hpath, hrun1.trans hrun, ?_⟩
      rcases hend with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨by omega, h2, h3, by omega, h5⟩
      · exact .inr ⟨by omega, by omega, h3⟩
    · exact ⟨0, st, ms, 0, .refl st, .zero _, .inr ⟨by omega, by simp, .inl h⟩⟩
    · exact ⟨0, st, ms, 0, .refl st, .zero _, .inr ⟨by omega, by simp, .inr h⟩⟩

end Slot

#trjitt_verify_axioms run_slots
#trjitt_verify_axioms RunHalt.mono
#trjitt_verify_axioms RunLost.mono
#trjitt_verify_axioms halt_of_trap
#trjitt_verify_axioms halt_of_mem
#trjitt_verify_axioms lost_of_mem
#trjitt_verify_axioms divIndices
#trjitt_verify_axioms traps_of_div
#trjitt_verify_axioms memInv_quiet
#trjitt_verify_axioms run_slot

end Trjitt.Backend.X64RunSlots
