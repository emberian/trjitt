import Trjitt.Backend.X64PlanDefs
import Trjitt.Backend.X64Overrun
import Trjitt.Backend.X64CallRegSim
import Trjitt.Backend.PlanFlow
import Trjitt.Backend.X64WholeSim
import Trjitt.Ir.OkHalt
import Trjitt.Backend.X64ClearWindowsSim
import Trjitt.Backend.X64LoopSuperblockSim
import Trjitt.Backend.X64ColdPath
import Trjitt.Backend.X64RegMacro
import Trjitt.Backend.X64NativeSteps

/-!
# Whole programs on x86-64

`programSim`: a `PackedSegmentSimSpec` for the image `compileX64` writes, over the host machine with its
syscall and store-fault callbacks, from the C call to the return to the C caller. It holds for `Covered`
programs: arithmetic, memory, branches, direct and indirect calls at any depth, syscalls and `exit`. An indirect call may go to
any slot: away from block starts the host runs the program's own text on the shared stepper (`Here.mid`). A block may be one plain slice
or a chain of plain slices, slices that begin with their only window access, and slices behind window guards. A short loop of plain slots
onto itself may be emitted unrolled (`spin_moves`). Loops behind window guards are left out.

The shape of the blocks is not assumed. That a block is a whole number of operations, that a transfer of
control ends it, and that control goes to block starts all come from `HeadsWf` (`PlanFlow`).

What a block does when the guest cannot pay for it is the parameter `Broke`. `broke_pure` supplies it for
blocks without memory accesses, `broke_unit` for blocks of cost one; a proof of the shared cold stepper
supplies it for every block. What the host does at a window item of a block is the parameter `Rides`.

A match covers one or more guest steps: afterwards the host stands at a block's door or in front of a slot. While the
guest catches up the host waits there, and so it does once the guest cannot pay, until the guest halts (`At`). A syscall may move guest memory, so the placement
`a` of a state may differ from the one the program was entered with, in the region pointers only (`Moved`).
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64ProgramSim

open Trjitt.Backend.X64ProgramMem (HostReads)

open Trjitt.Backend.X64OpSimRegMacro
open Trjitt.Backend.X64OpSimMacro (sliceOp_macro)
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

/-! ## 1. Covered programs -/

/-- A slot this file simulates. -/
inductive SlotOk (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (pc : Nat) : IrOpView → Prop
  | op {op : IrOpView} (h : BlockOp fast F xmm pc op) : SlotOk fast F xmm pc op
  | nop (c : UInt8) : SlotOk fast F xmm pc (.nop c)
  | window (ws : UInt8) (wr : Bool) (base : Sbpf.Reg) (mo : Int32) (span : UInt32) (hws : ws = 0 ∨ ws = 1) :
      SlotOk fast F xmm pc (.checkedWindow ws wr base mo span)
  /-- Only programs without unchecked frame accesses move the frame pointer themselves. -/
  | bump (delta : Int32) (hf : fast = false) : SlotOk fast F xmm pc (.frameBump delta)
  /-- The same as the program wrote it. -/
  | addFrame (delta : Int32) (hf : fast = false) : SlotOk fast F xmm pc (.alu64Imm .add 10 delta)
  /-- A macro that computes in registers. -/
  | regs {op : IrOpView} (h : RegMacro.Ok op) : SlotOk fast F xmm pc op
  | empty : SlotOk fast F xmm pc .empty
  | call (t : UInt32) : SlotOk fast F xmm pc (.callImm t)
  | syscall (hash : UInt32) : SlotOk fast F xmm pc (.callSyscall hash)
  | exit : SlotOk fast F xmm pc .exit
  | callReg (r : Sbpf.Reg) : SlotOk fast F xmm pc (.callReg r)

abbrev slotFrag (fast : Bool) (F : Nat) : Frag := fun _ env pc op => SlotOk fast F env.xmm pc op

theorem slotFrag_emitted {fast : Bool} {F : Nat} {ir : PackedIrProg} {env : SliceEnv} (hslow : env.forceSlowWin = false) :
    EmittedByOp (slotFrag fast F) ir env := by
  intro s pc cu hlt h
  generalize hop : ir.getSlot pc = op at h
  cases h with
  | op h => rw [← hop] at h ⊢; exact sliceOp_block s hlt hslow h
  | regs h => rcases s with ⟨tk, b⟩; cases h; rw [sliceOp_macro hlt hop, hslow]
  | _ =>
    rcases s with ⟨tk, b⟩
    unfold sliceOp
    rw [emitX64SliceBody.go]
    simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte, hslow, hop]
    rfl

theorem SlotOk.meta {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} {pc : Nat} {op : IrOpView}
    (h : SlotOk fast F xmm pc op) : op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu := by
  cases h with
  | op h => exact ⟨h.meta.1, h.meta.2.1⟩
  | regs h => exact ⟨h.meta.1, h.meta.2.1⟩
  | nop c =>
    refine ⟨rfl, ?_⟩
    show 1 ≤ if c == 0 then 1 else c.toNat
    split
    · exact Nat.le_refl _
    · rename_i h
      have : c.toNat ≠ 0 := fun e => h (beq_iff_eq.mpr (UInt8.toNat_inj.mp e))
      omega
  | _ => exact ⟨rfl, Nat.le_refl 1⟩

/-- **An ordinary slot of a covered block**: one the simulation knows, that passes the certificates on. -/
abbrev SlotQ (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (q : Nat) (op : IrOpView) : Prop :=
  SlotOk fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) q op ∧ SlotCert ir plan fast q op

theorem slotQ_emitted {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {env : SliceEnv} (hslow : env.forceSlowWin = false)
    (hx : env.xmm = drvXmm ir (drvInp plan)) : EmittedByOp (fun _ _ q op => SlotQ ir plan fast q op) ir env := fun s pc cu hlt h =>
  slotFrag_emitted (fast := fast) (F := ir.cfg.stackFrameSize) hslow s pc cu hlt (by show SlotOk _ _ env.xmm _ _; rw [hx]; exact h.1)

/-- Some block starts at `pc`. -/
def IsStart (plan : MachPlan) (pc : Nat) : Prop :=
  ∃ i, i < plan.blocks.size ∧ plan.blocks[i]!.startPc.toNat = pc

/-- **A block that may be emitted unrolled**: it starts with a plain slice and shares no window check, and no vector register is
    claimed at its start or behind it. -/
structure SpinOk (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (i : Nat) : Prop where
  kind  : kindAt ir (drvInp plan) i = .plain
  body  : (hot ir (drvInp plan) i).2 = none
  route : routedAt ir (drvInp plan) i = false
  slots : ∀ q, Strides ir plan.blocks[i]!.startPc.toNat q → q < plan.blocks[i]!.endPc.toNat →
    SlotOk fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) q (ir.getSlot q)
  head  : certsAt ir plan plan.blocks[i]!.startPc.toNat = []
  tail  : certsAt ir plan plan.blocks[i]!.endPc.toNat = []

/-- **A covered block.** -/
structure BlockOk (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (i : Nat) : Prop where
  /-- It is emitted slot by slot, or it is an unrolled loop of plain slots. -/
  loop    : loopOf ir plan i = none ∨ SpinOk ir plan fast i
  /-- It is one plain slice, or a chain of plain, lone-access and guarded ones. -/
  body    : (((drvInp plan).block i).slices.isEmpty = true ∧
      ∀ q, Strides ir plan.blocks[i]!.startPc.toNat q → q < plan.blocks[i]!.endPc.toNat →
        Simple ir plan fast (SlotQ ir plan fast) q) ∨
    (((drvInp plan).block i).slices.isEmpty = false ∧
      SlicesOk ir plan i fast (SlotQ ir plan fast)
        ((drvInp plan).block i).slices.toList ((drvInp plan).block i).startPc.toNat 0)
  /-- At its door nothing is claimed but windows its entry clears. -/
  certs   : EntryCert ir plan i
  /-- The emitter and the planner walk it alike, and only programs with fixed frames read the frame unchecked. -/
  ops     : ∀ q, Strides ir plan.blocks[i]!.startPc.toNat q → q < plan.blocks[i]!.endPc.toNat →
    (ir.getSlot q).slotStride = (ir.getSlot q).slotSpan ∧
    (fast = false → ∀ w dst off, ir.getSlot q ≠ .fastFrameLoad w dst off)

/-- **A covered program**, compiled for its canonical plan. -/
structure Covered (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) : Prop where
  wf     : TargetIrWf ir
  canon  : LaidPlanWf packedSemantics ir plan
  /-- The program is entered at an instruction. Otherwise it traps at once. -/
  entry  : (ir.getSlot ir.entryPc == .empty) = false
  fits   : DriverFits ir plan
  /-- Nothing comes in front of the first block, so it clears nothing. -/
  front  : clearAt ir (drvInp plan) 0 = 0
  /-- Unchecked frame accesses count on fixed frames. -/
  fixed  : fast = true → Trjitt.Ir.FrameSafe ir
  blocks : ∀ i, i < plan.blocks.size → BlockOk ir plan fast i
  /-- What indirect calls ask of the program's text and of the call targets, unless they are all dead code. -/
  mid    : CallxLive ir plan → MidOk ir plan

/-- The guest stack a program with unchecked frame accesses is entered with. -/
structure StackOk (ver : Version) (cfg : AgaveConfig) (vm : VmState) : Prop where
  writable : vm.mem.stack.writable = true
  small    : vm.mem.stack.data.size < 2 ^ 32
  covers   : StackCovers ver cfg FrameGuest.stackBase.toNat vm.mem.stack.data.size (vm.getReg 10)

/-! ## 2. Where the host stands -/

section Sim

variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}

/-- The joint state with the guest at `pc` and the outstanding debit funded, as the slot theorems take it. -/
abbrev Cur (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (vmE : VmState)
    (off n pc : Nat) (st : PackedIrState) (s : State) : Prop :=
  Cursor ir.version ir.cfg arch.profile.feat (oracleEnv a)
    (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a) fast
    ir.cfg.stackFrameSize (compileX64 ir plan).code off n pc st s

/-- **At the cold descriptor of block `i`**, with the debit of the block taken. Every way into the block that debits it comes here when
    the guest cannot pay. -/
structure AtCold (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (vmE : VmState)
    (i : Nat) (st : PackedIrState) (s : State) : Prop where
  lt     : i < plan.blocks.size
  pc     : st.vm.pc = plan.blocks[i]!.startPc.toNat
  cold   : st.coldMidBlock = false
  valid  : PackedIrStateValid st
  cache  : Cacheless ir st
  frame  : fast = true → FramePos ir.cfg.stackFrameSize st
  live   : ∃ j, j < plan.coldOocDescs.size ∧ plan.coldOocDescs[j]! = X64Stream.header plan.blocks[i]! ∧
    LiveIn arch a ir plan vmE (finalAt ir plan (oocId ir (drvInp plan) j).toNat) st plan.blocks[i]!.blockMaxCu.toNat s

/-- The guest halts with `code` in `vm`, some steps from here. -/
inductive Fated (ir : PackedIrProg) (sys : SyscallHandler) (code : ExitCode) (vm : VmState) : PackedIrState → Prop
  | now {st : PackedIrState} (h : HaltsAt ir sys code vm st) : Fated ir sys code vm st
  | later {st st' : PackedIrState} {c : Nat} (h : Took ir sys c st st') (h' : Fated ir sys code vm st') :
      Fated ir sys code vm st

theorem Fated.of_doomed {st : PackedIrState} {vm : VmState} (h : Doomed ir sys st vm) :
    Fated ir sys .outOfCompute vm st := by
  induction h with
  | now h => exact .now (.now h)
  | later h _ ih => exact .later (.inl ⟨h, rfl⟩) ih

/-- What is known of the guest: it was entered on `vm0`, and the callback side `g` holds what only a syscall
    touches. `vmE` is the state the placement of guest memory speaks of. -/
structure Guest (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (sys : SyscallHandler) (vm0 vmE : VmState)
    (st : PackedIrState) (g : HostSide) : Prop where
  entry : EntryState ir vm0
  cover : fast = true → StackOk ir.version ir.cfg vm0
  reach : PackedReach ir sys { vm := vm0 } st
  side  : g = .of st.vm
  leaf  : plan.hasInternalCalls = false → st.vm.frames = #[]
  stack : vmE.mem.stack.data.size = vm0.mem.stack.data.size ∧ vmE.mem.stack.writable = vm0.mem.stack.writable
  back  : CallxLive ir plan → ∀ f ∈ st.vm.frames, BackOk ir plan f
  /-- No certificate waits for a callee to return. -/
  rets  : ∀ f ∈ st.vm.frames, certsAt ir plan f.returnPc = []

theorem Guest.cacheless {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler} {vm0 vmE : VmState} {st : PackedIrState}
    {g : HostSide} (G : Guest ir plan fast sys vm0 vmE st g) : Cacheless ir st := .reach G.reach

/-- The placement `a'` differs from `a` in where guest memory lies, if at all. -/
def Moved (a a' : X64Abi) : Prop := a' = a ∨ ∃ L, a' = movedAbi a L

theorem Moved.trans {a b c : X64Abi} (h1 : Moved a b) (h2 : Moved b c) : Moved a c := by
  rcases h1 with rfl | ⟨L, rfl⟩ <;> rcases h2 with rfl | ⟨L', rfl⟩
  · exact .inl rfl
  · exact .inr ⟨L', rfl⟩
  · exact .inr ⟨L, rfl⟩
  · exact .inr ⟨L', rfl⟩

/-- What block `i` emits from state `s` in front of slot `pc`, with `cu` units used, to its end. -/
abbrev Rest (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (i : Nat) (s : EmitState) (pc cu : Nat) (e : EmitState) : Prop :=
  Chain ir plan i fast (SlotQ ir plan fast) s pc cu e
    ((drvInp plan).block i).endPc.toNat ((drvInp plan).block i).blockMaxCu.toNat

/-- **The certificates in front of the guest's slot hold**, under the layout of guest memory the invariant is about. -/
def Certified (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (vmE : VmState) (st : PackedIrState) (s : State) : Prop :=
  ∃ HL, MemInv ir.version ir.cfg arch.profile.feat (oracleEnv a) HL (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase)
    (ThunkAt ir plan a.codeBase)) (entryTop a) st s ∧ AllHold ir.cfg HL (certsAt ir plan st.vm.pc) st s

/-- Where none are claimed. -/
theorem Certified.none {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {vmE : VmState} {st : PackedIrState} {s : State}
    {off n : Nat} (hL : LiveIn arch a ir plan vmE off st n s) (h : certsAt ir plan st.vm.pc = []) : Certified arch a ir plan vmE st s := by
  obtain ⟨-, -, HL, hI⟩ := hL
  exact ⟨HL, hI, by rw [h]; exact fun _ hc => absurd hc List.not_mem_nil⟩

/-- Over a host step that moves neither the guest nor a vector register. -/
theorem Certified.calm {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {vmE : VmState} {st : PackedIrState} {s t : State}
    (h : Certified arch a ir plan vmE st s) (hc : Calmly ir.version ir.cfg arch.profile.feat (oracleEnv a) (a.site vmE (x64FrameBias ir plan.cfg)
      (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a) st s st t) : Certified arch a ir plan vmE st t := by
  obtain ⟨HL, hI, hA⟩ := h
  exact ⟨HL, hc.2.2 HL hI, fun c hx => (hA c hx).same (by unfold xmmLo; rw [hc.2.1])⟩

/-- **Inside the program**, in placement `a`: at a block's door, or in front of a slot with `cu` units of the
    block's debit used. -/
inductive Here (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (vmE : VmState)
    (st : PackedIrState) (s : State) : Prop
  | block (i : Nat) (lt : i < plan.blocks.size) (pc : st.vm.pc = plan.blocks[i]!.startPc.toNat)
      (cold : st.coldMidBlock = false)
      (live : LiveIn arch a ir plan vmE (doorAt ir plan i) st 0 s) (certs : Certified arch a ir plan vmE st s)
  | slot (i : Nat) (hi : i < plan.blocks.size) (s0 e : EmitState) (pc cu : Nat)
      (w0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s0)
      (hs : Rest ir plan fast i s0 pc cu e) (hlt : pc < ((drvInp plan).block i).endPc.toNat)
      (ht : (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e)
      (hd : Strides ir ((drvInp plan).block i).startPc.toNat pc)
      (C : Cur arch a ir plan fast vmE (offAt ir plan s0) (((drvInp plan).block i).blockMaxCu.toNat - cu) pc st s)
      (certs : Certified arch a ir plan vmE st s)
  /-- An indirect call went to a slot in the middle of a block, and the guest runs the program's text. -/
  | mid (hcr : CallxLive ir plan) (cold : st.coldMidBlock = true) (at_ : AtMid arch a ir plan vmE st s)

/-- What the C caller reads after a run: exit code, meter, halt pc, and after `ok` the result and the guest's memory, the mapped
    accounts included. -/
def ObservedMem (a : X64Abi) (code : ExitCode) (vm : VmState) (s : State) : Prop :=
  Observed a code vm s ∧ (code = .ok → HostReads a vm.mem s)

theorem ObservedMem.failed {code : ExitCode} {vm : VmState} {s : State} (h : code ≠ .ok) (o : Observed a code vm s) : ObservedMem a code vm s :=
  ⟨o, fun e => absurd e h⟩

/-- The guest halts some steps from here, and the host reports that halt to the C caller. -/
def Ends (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) {sys : SyscallHandler}
    (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) (st : PackedIrState)
    (m : X64Arch.MachineState × HostSide) : Prop :=
  ∃ code vm, Fated ir sys code vm st ∧ ∃ k t, 1 ≤ k ∧ StepN (arch.oracleMachine H) k m t ∧ ObservedMem a code vm t.1.1

/-- **The simulation relation**, for a program entered in placement `a`. -/
inductive At (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) {sys : SyscallHandler}
    (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) (st : PackedIrState)
    (m : X64Arch.MachineState × HostSide) : Prop
  /-- The C caller has just called the image. -/
  | start (vm : VmState) (hst : st = { vm := vm }) (he : EntryState ir vm)
      (hF : fast = true → StackOk ir.version ir.cfg vm) (hg : m.2 = .of vm)
      (C : AbiCall arch.profile a (compileX64 ir plan).code ir.version ir.cfg vm m.1.1)
  /-- The guest is `n` units short of a state `st'` the host stands for. -/
  | run (a' : X64Abi) (vm0 vmE : VmState) (n : Nat) (st' : PackedIrState) (mv : Moved a a') (hwf : AbiWf a')
      (p : GPath ir sys n st st') (G : Guest ir plan fast sys vm0 vmE st' m.2) (h : Here arch a' ir plan fast vmE st' m.1.1)
  | ends (h : Ends arch a ir H st m)

/-- At least one guest step, the first of which charges `c`. -/
def Goes (ir : PackedIrProg) (sys : SyscallHandler) (c : Nat) (st st' : PackedIrState) : Prop :=
  ∃ st1 n, Took ir sys c st st1 ∧ GPath ir sys n st1 st'

theorem _root_.Trjitt.Backend.X64BlockRun.Took.goes {c : Nat} {st st' : PackedIrState} (h : Took ir sys c st st') :
    Goes ir sys c st st' := ⟨st', 0, h, .refl _⟩

theorem Goes.fated {code : ExitCode} {vm : VmState} {c : Nat} {st st' : PackedIrState} (h : Goes ir sys c st st')
    (h' : Fated ir sys code vm st') : Fated ir sys code vm st := by
  obtain ⟨st1, n, t, p⟩ := h
  refine .later t ?_
  clear t
  induction p with
  | refl => exact h'
  | step t _ ih => exact .later t (ih h')

theorem _root_.Trjitt.Backend.X64BlockRun.GPath.trans {n n' : Nat} {st st' st'' : PackedIrState} (h : GPath ir sys n st st')
    (h' : GPath ir sys n' st' st'') : GPath ir sys (n' + n) st st'' := by
  induction h with
  | refl => exact h'
  | step t _ ih => rw [← Nat.add_assoc]; exact .step t (ih h')

theorem Goes.trans {c c' : Nat} {st st' st'' : PackedIrState} (h : Goes ir sys c st st') (h' : Goes ir sys c' st' st'') :
    Goes ir sys c st st'' := by
  obtain ⟨s1, n, t, p⟩ := h
  obtain ⟨s2, n', t', p'⟩ := h'
  exact ⟨s1, _, t, p.trans (.step t' p')⟩

/-- Guest steps matched by the host. -/
def Moves (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) {sys : SyscallHandler}
    (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) (vm0 : VmState) (st : PackedIrState)
    (m : X64Arch.MachineState × HostSide) : Prop :=
  (∃ (c : Nat) (st' : PackedIrState) (k : Nat) (m' : X64Arch.MachineState × HostSide) (a' : X64Abi) (vmE : VmState),
    Goes ir sys c st st' ∧ StepN (arch.oracleMachine H) k m m' ∧ Moved a a' ∧ AbiWf a' ∧
    Guest ir plan fast sys vm0 vmE st' m'.2 ∧ Here arch a' ir plan fast vmE st' m'.1.1) ∨
  Ends arch a ir H st m

theorem Ends.trans {st : PackedIrState} {m m1 : X64Arch.MachineState × HostSide} {k : Nat}
    (h : StepN (arch.oracleMachine H) k m m1) (h1 : Ends arch a ir H st m1) : Ends arch a ir H st m := by
  obtain ⟨code, vm, hd, k', t, h2, h3, h4⟩ := h1
  exact ⟨code, vm, hd, _, t, by omega, h.trans h3, h4⟩

theorem ObservedMem.unmoved {L : HostLayout} {code : ExitCode} {vm : VmState} {s : State}
    (h : ObservedMem (movedAbi a L) code vm s) : ObservedMem a code vm s :=
  ⟨⟨h.1.clean, h.1.exit, h.1.abort, h.1.cu, h.1.haltPc, h.1.r0⟩, fun e => ⟨(h.2 e).size, (h.2 e).bytes, (h.2 e).count, (h.2 e).account⟩⟩

theorem Ends.unmoved {L : HostLayout} {st : PackedIrState} {m : X64Arch.MachineState × HostSide}
    (h : Ends arch (movedAbi a L) ir (sys := sys) H st m) : Ends arch a ir H st m := by
  obtain ⟨code, vm, hd, k', t, h2, h3, h4⟩ := h
  exact ⟨code, vm, hd, k', t, h2, h3, h4.unmoved⟩

theorem Moves.trans {vm0 : VmState} {st : PackedIrState} {m m1 : X64Arch.MachineState × HostSide} {k : Nat}
    (h : StepN (arch.oracleMachine H) k m m1) (h1 : Moves arch a ir plan fast H vm0 st m1) :
    Moves arch a ir plan fast H vm0 st m := by
  rcases h1 with ⟨c, st', k', m', a', vmE, h2, h3, h4⟩ | h1
  · exact .inl ⟨c, st', _, m', a', vmE, h2, h.trans h3, h4⟩
  · exact .inr (h1.trans h)

/-- A state between slots is not back in the C caller. -/
theorem live_not_halted (hwf : AbiWf a) (hroom : StackRoom a ir.cfg) {vmE vm : VmState} {off n : Nat} {st : PackedIrState}
    {code : ExitCode} {s : State} (h : LiveIn arch a ir plan vmE off st n s) : ¬ HaltRel a code vm s := by
  intro hh
  obtain ⟨p, h1, h2, -⟩ := (h.between hwf).sp hwf hroom
  have h3 := hh.rsp
  rw [h1] at h3
  have hs := hwf.stack_lt
  have e := congrArg BitVec.toNat h3
  unfold X64Abi.callerRsp at e
  rw [addr_add_toNat _ _ (by omega), addr_add_add, addr_add_toNat _ _ (by omega)] at e
  omega

theorem Moves.before {vm0 : VmState} {st st' : PackedIrState} {m m1 : X64Arch.MachineState × HostSide} {k c : Nat}
    (hg : Goes ir sys c st st') (h : StepN (arch.oracleMachine H) k m m1) (h1 : Moves arch a ir plan fast H vm0 st' m1) :
    Moves arch a ir plan fast H vm0 st m := by
  rcases h1 with ⟨c', st'', k', m', a', vmE, h2, h3, h4⟩ | ⟨code, vm, hd, h1⟩
  · exact .inl ⟨c, st'', _, m', a', vmE, hg.trans h2, h.trans h3, h4⟩
  · exact .inr (Ends.trans h ⟨code, vm, hg.fated hd, h1⟩)

/-- The same with guest steps in front, or none. -/
theorem Moves.path {vm0 : VmState} {st st' : PackedIrState} {m m1 : X64Arch.MachineState × HostSide} {k n : Nat} (p : GPath ir sys n st st')
    (h : StepN (arch.oracleMachine H) k m m1) (h1 : Moves arch a ir plan fast H vm0 st' m1) : Moves arch a ir plan fast H vm0 st m := by
  cases p with
  | refl => exact Moves.trans h h1
  | step t p => exact Moves.before ⟨_, _, t, p⟩ h h1

/-- **What an underfunded entry into block `i` does**, behind at least one host step: it is matched. The guest halts somewhere in the block,
    out of compute or at a trap in front of that, or a cheap outcome of a macro leaves it enough to go on. -/
def Broke (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) {sys : SyscallHandler}
    (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) (i : Nat) : Prop :=
  ∀ (vm0 vmE : VmState) (st : PackedIrState) (m0 m : X64Arch.MachineState × HostSide) (k : Nat), 1 ≤ k →
    StepN (arch.oracleMachine H) k m0 m → Guest ir plan fast sys vm0 vmE st m.2 → AtCold arch a ir plan fast vmE i st m.1.1 →
    st.vm.cu.toInt < plan.blocks[i]!.blockMaxCu.toNat → Moves arch a ir plan fast H vm0 st m0

/-- A block in which such a guest always halts. -/
theorem Broke.of_halts {i : Nat} (h : ∀ (vmE : VmState) (st : PackedIrState) (m : X64Arch.MachineState × HostSide),
    AtCold arch a ir plan fast vmE i st m.1.1 → st.vm.cu.toInt < plan.blocks[i]!.blockMaxCu.toNat →
    ∃ code vm, Fated ir sys code vm st ∧ ∃ k t, StepN (arch.oracleMachine H) k m t ∧ ObservedMem a code vm t.1.1) : Broke arch a ir plan fast H i :=
  fun vm0 vmE st m0 m k hk run _ A hu => by
    obtain ⟨code, vm, hf, k', t, run', ho⟩ := h vmE st m A hu
    exact .inr ⟨code, vm, hf, k + k', t, by omega, run.trans run', ho⟩

/-- **What the host does at a window item of block `i`**: it is behind the item with the guest behind the item's
    operations, or already further on, or the guest halts and the host reports it. -/
def Rides (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) {sys : SyscallHandler}
    (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) (i : Nat) : Prop :=
  ∀ (vm0 vmE : VmState) (st : PackedIrState) (m : X64Arch.MachineState × HostSide) (s s' e : EmitState) (pc cu pc' cu' : Nat),
    WinItem ir plan i fast s pc cu s' pc' cu' → pc' ≤ ((drvInp plan).block i).endPc.toNat →
    Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s → Rest ir plan fast i s' pc' cu' e →
    (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e → Strides ir ((drvInp plan).block i).startPc.toNat pc →
    Guest ir plan fast sys vm0 vmE st m.2 →
    Cur arch a ir plan fast vmE (offAt ir plan s) (((drvInp plan).block i).blockMaxCu.toNat - cu) pc st m.1.1 →
    Certified arch a ir plan vmE st m.1.1 →
    (∃ (c : Nat) (st' : PackedIrState) (k : Nat) (m' : X64Arch.MachineState × HostSide), Goes ir sys c st st' ∧
      StepN (arch.oracleMachine H) k m m' ∧ Guest ir plan fast sys vm0 vmE st' m'.2 ∧
      Cur arch a ir plan fast vmE (offAt ir plan s') (((drvInp plan).block i).blockMaxCu.toNat - cu') pc' st' m'.1.1 ∧
      Certified arch a ir plan vmE st' m'.1.1) ∨
    Moves arch a ir plan fast H vm0 st m

/-! ## 3. The program and its blocks -/

/-- What the contract says of a handler is what the syscall sites rely on. -/
theorem _root_.Trjitt.Ir.TargetSyscallWf.keeps {sys : SyscallHandler} (h : TargetSyscallWf sys) : SyscallKeeps sys where
  cont := fun hr hs => ⟨(h.pcWf _ _ _ hr hs).1, (h.pcWf _ _ _ hr hs).2.1, (h.pcWf _ _ _ hr hs).2.2, h.fp hs, h.rodata hr hs⟩
  halt := fun hr hs => h.haltFp hr hs

/-- The program-wide facts of a run. -/
structure Setting (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) {sys : SyscallHandler}
    (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) : Prop where
  cov    : Covered ir plan fast
  serves : X64StoreFault.ServesFaults H
  sysWf  : TargetSyscallWf sys
  abi    : AbiWf a
  room   : StackRoom a ir.cfg
  img    : (compileX64 ir plan).code.size ≤ a.codeLen

/-- The same program in the placement a syscall left. -/
theorem Setting.moved (X : Setting arch a ir plan fast H) (L : HostLayout) (h : AbiWf (movedAbi a L)) :
    Setting arch (movedAbi a L) ir plan fast (H := H) :=
  ⟨X.cov, X.serves, X.sysWf, h, X.room, X.img⟩

theorem Setting.heads (X : Setting arch a ir plan fast H) : HeadsWf ir := X.cov.wf.heads X.cov.entry

theorem Setting.plan_eq (X : Setting arch a ir plan fast H) :
    ∃ cfgS, CallFlagsWf ir { cfgS with rpoOrder := #[] } ∧ plan = buildMachPlan ir cfgS := X.cov.canon.laid_eq

theorem Setting.starts (X : Setting arch a ir plan fast H) : StartsWf ir (drvInp plan) := by
  obtain ⟨cfgS, -, rfl⟩ := X.plan_eq
  exact planned_starts ir cfgS X.cov.wf.toPackedIrWf X.cov.wf.numSlots_lt

theorem Setting.cfg_eq (X : Setting arch a ir plan fast H) : plan.cfg = ir.cfg := X.cov.canon.toMachPlanWf.cfg_eq

/-- A program with a direct call is emitted with depth checks at `exit`. -/
theorem Setting.calls (X : Setting arch a ir plan fast H) {pc : Nat} {t : UInt32} (hpc : pc < ir.numSlots)
    (h : ir.getSlot pc = .callImm t) : plan.hasInternalCalls = true := by
  obtain ⟨cfgS, F, rfl⟩ := X.plan_eq
  exact F.internalCalls_iff.mpr ⟨pc, hpc, .inl ⟨t, h⟩⟩

/-- Indirect calls are calls. -/
theorem Setting.regCalls (X : Setting arch a ir plan fast H) (h : plan.hasCallReg = true) : plan.hasInternalCalls = true := by
  obtain ⟨cfgS, F, rfl⟩ := X.plan_eq
  obtain ⟨pc, hpc, r, hr⟩ := F.callReg_iff.mp h
  exact F.internalCalls_iff.mpr ⟨pc, hpc, .inr ⟨r, hr⟩⟩

theorem Setting.callReg (X : Setting arch a ir plan fast H) {pc : Nat} {r : Sbpf.Reg} (hpc : pc < ir.numSlots)
    (h : ir.getSlot pc = .callReg r) : plan.hasCallReg = true := by
  obtain ⟨cfgS, F, rfl⟩ := X.plan_eq
  exact F.callReg_iff.mpr ⟨pc, hpc, r, h⟩

/-- An indirect call the guest has come to is not dead code. -/
theorem Setting.live (X : Setting arch a ir plan fast H) {st : PackedIrState} (run : Reach.Runs ir sys st) (hpc : st.vm.pc < ir.numSlots)
    {r : Sbpf.Reg} (h : ir.getSlot st.vm.pc = .callReg r) : CallxLive ir plan :=
  ⟨X.callReg hpc h, Reach.runs_callReg X.sysWf.pcWf run hpc h _⟩

/-- The shared stepper, in a program with indirect calls. -/
theorem Setting.stepper (X : Setting arch a ir plan fast H) (h : CallxLive ir plan) : Stepper arch ir plan H :=
  stepper_of X.cov.fits h.1 (X.cov.mid h) X.starts X.serves X.cfg_eq X.cov.wf X.abi X.img

theorem Setting.syscalls (X : Setting arch a ir plan fast H) {pc : Nat} {t : UInt32} (hpc : pc < ir.numSlots)
    (h : ir.getSlot pc = .callSyscall t) : plan.hasSyscalls = true := by
  obtain ⟨cfgS, F, rfl⟩ := X.plan_eq
  exact F.syscalls_iff.mpr ⟨pc, hpc, t, h⟩

theorem Setting.image (X : Setting arch a ir plan fast H) :
    ImageOk arch H ir.cfg (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      (mkFixedTargets ir.numSlots).pcTable (drvTargets ir (drvInp plan))
      (fixedIds ir (drvInp plan)) (dynEnd ir plan) :=
  X64CompiledHelpers.compiled_imageOk (env := oracleEnv a) X.cov.fits X.serves X.cfg_eq X.cov.wf.noGaps X.img
    (dynEnd_le X.cov.fits)

theorem Setting.ctx (X : Setting arch a ir plan fast H) (vmE : VmState) {i : Nat}
    (hb : ((drvInp plan).block i).blockMaxCu.toNat < 2 ^ 31) :
    BlockCtx ir.version ir (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase))
      (drvTargets ir (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat where
  wf := X.cov.wf.operands
  gaps := X.cov.wf.noGaps
  ver := rfl
  bias := rfl
  le := x64FrameBias_bound _ _
  bmax := hb

/-- Block `i` in both numberings. -/
theorem Setting.start_eq (_ : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) :
    plan.blocks[i]!.startPc = ((drvInp plan).block i).startPc ∧ plan.blocks[i]!.endPc = ((drvInp plan).block i).endPc ∧
    plan.blocks[i]!.blockMaxCu = ((drvInp plan).block i).blockMaxCu := by
  rw [ofPlan_block plan i hi]; exact ⟨rfl, rfl, rfl⟩

/-- A block runs from one leader to the next. -/
theorem Setting.bounds (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) :
    Bounds ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat := by
  have h := Array.getElem_mem_toList hi
  rw [← getElem!_pos _ i hi] at h
  generalize plan.blocks[i]! = b at h ⊢
  obtain ⟨cfgS, -, rfl⟩ := X.plan_eq
  exact planned_bounds ir cfgS X.cov.wf.numSlots_lt _ h

theorem Setting.block_end (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) :
    ((drvInp plan).block i).endPc.toNat ≤ ir.numSlots := by
  have hc := X.cov.canon.toMachPlanWf.blocks_cov _ (Array.getElem_mem_toList hi)
  rw [← getElem!_pos _ i hi] at hc
  rw [← (X.start_eq hi).2.1]; exact hc.2.1

/-- Every operation costs something. -/
theorem maxCu_pos (op : IrOpView) : 1 ≤ op.maxCu := by
  cases op with
  | nop c =>
    show 1 ≤ if c == 0 then 1 else c.toNat
    split
    · exact Nat.le_refl _
    · rename_i h
      have : c.toNat ≠ 0 := fun e => h (beq_iff_eq.mpr (UInt8.toNat_inj.mp e))
      omega
  | macroOp k n c1 c2 =>
    refine Nat.le_trans ?_ (Nat.le_max_left _ _)
    show 1 ≤ if c1 == 0 then 16 else c1.toNat
    split
    · decide
    · rename_i h
      have : c1.toNat ≠ 0 := fun e => h (beq_iff_eq.mpr (UInt8.toNat_inj.mp e))
      omega
  | _ => exact Nat.le_of_ble_eq_true rfl

/-- A block costs something. -/
theorem Setting.cost_pos (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) :
    0 < plan.blocks[i]!.blockMaxCu.toNat ∧ plan.blocks[i]!.blockMaxCu.toNat < 2 ^ 31 ∧
    ∃ j, (j < plan.coldOocDescs.size ∧ plan.coldOocDescs[j]! = X64Stream.header plan.blocks[i]!) ∧
      oocTgtAt ir (drvInp plan) i = some (oocId ir (drvInp plan) j) := by
  have hc := X.cov.canon.toMachPlanWf.blocks_cov _ (Array.getElem_mem_toList hi)
  rw [← getElem!_pos _ i hi] at hc
  have hn := X.cov.wf.slots_lt
  have hir := X.cov.wf.toPackedIrWf
  have h := X.cov.fits
  obtain ⟨cfgS, -, rfl⟩ := X.plan_eq
  obtain ⟨c1, c2⟩ := buildMachPlan_blockMaxCu_eq ir cfgS _ (Array.getElem_mem_toList hi)
  rw [← getElem!_pos _ i hi] at c1 c2
  rw [c2] at c1
  have hle := blockCuSum_le_255 ir (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat
  have hcost : (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat = blockCuSum ir
      (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat := by
    rw [c1]; exact toUInt32_toNat_of_lt (by omega)
  have hp : 0 < (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat := by
    rw [hcost, blockCuSum_of_lt ir hc.1]
    have := maxCu_pos (ir.getSlot (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat)
    omega
  obtain ⟨j, hj, hoj, hd⟩ := planned_ooc ir cfgS hir h hi hp
  exact ⟨hp, by omega, j, ⟨hj, hd⟩, hoj⟩

/-- The descriptor map is indexed by the block's position. -/
theorem Setting.oocRaw (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) :
    oocRawAt ir (drvInp plan) i = (oocMap ir (drvInp plan))[i]! := by
  have hw := X.cov.canon.toMachPlanWf.blocks_cov _ (Array.getElem_mem_toList hi)
  rw [← getElem!_pos _ i hi] at hw
  have hn := X.cov.wf.numSlots_lt
  obtain ⟨cfgS, -, rfl⟩ := X.plan_eq
  have hle := planned_index_le ir cfgS X.cov.wf.toPackedIrWf hn
  unfold oocRawAt
  rw [ofPlan_block _ i hi, show (X64Stream.localBlock (buildMachPlan ir cfgS).blocks[i]!).blockId.toNat = i by
      show (buildMachPlan ir cfgS).blocks[i]!.blockId.toNat = i
      rw [(planned_descs ir cfgS).id i hi]; exact toUInt32_toNat_of_lt (by omega),
    ite_eq_left (by rw [(oocMap_spec ir _).1, ofPlan_headers_size]; exact hi)]

/-- The debit of a block fits an immediate. -/
theorem Setting.debit_lt (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) :
    ((drvInp plan).block i).blockMaxCu.toNat < 2 ^ 31 := by
  rw [← (X.start_eq hi).2.2]; exact (X.cost_pos hi).2.1

/-- What block `i` emits behind its debit, if it is not unrolled. -/
theorem Setting.layout (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) (hloop : loopOf ir plan i = none) :
    ∃ (j : Nat) (e : EmitState), (j < plan.coldOocDescs.size ∧ plan.coldOocDescs[j]! = X64Stream.header plan.blocks[i]!) ∧
      Rest ir plan fast i (blockDebit ir plan i (oocId ir (drvInp plan) j)) ((drvInp plan).block i).startPc.toNat 0 e ∧
      (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e ∧
      ((drvInp plan).block i).startPc.toNat < ((drvInp plan).block i).endPc.toNat ∧
      ((drvInp plan).block i).blockMaxCu.toNat < 2 ^ 31 := by
  have B := X.cov.blocks i hi
  have hcv := X.cov.canon.toMachPlanWf.blocks_cov _ (Array.getElem_mem_toList hi)
  rw [← getElem!_pos _ i hi] at hcv
  obtain ⟨eS, eE, eC⟩ := X.start_eq hi
  obtain ⟨c0, c31, j', hj', hoj⟩ := X.cost_pos hi
  rcases B.body with ⟨hp, hslots⟩ | ⟨hp, hl⟩
  · have S := (X.bounds hi).strides X.heads X.cov.wf.operands
    rw [eC] at c0 c31
    have cost : blockCuSum ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat = plan.blocks[i]!.blockMaxCu.toNat := by
      obtain ⟨cfgS, -, rfl⟩ := X.plan_eq
      obtain ⟨c1, c2⟩ := buildMachPlan_blockMaxCu_eq ir cfgS _ (Array.getElem_mem_toList hi)
      rw [← getElem!_pos _ i hi] at c1 c2
      rw [c1, c2]
      exact (toUInt32_toNat_of_lt (by have := blockCuSum_le_255 ir (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat
                                      have := hcv.2.1; have := X.cov.wf.slots_lt; omega)).symm
    rw [eS, eE] at S hslots cost
    rw [eC] at cost
    obtain ⟨e, h1, h2⟩ := plain_chain (by rw [← eE]; exact hcv.2.1) (fun _ => slotQ_emitted rfl rfl) (fun _ _ h => SlotOk.meta h.1) hoj hloop hp c0 S cost hslots
    exact ⟨j', e, hj', h1, h2, by rw [← eS, ← eE]; exact hcv.1, c31⟩
  · rw [eC] at c0 c31
    obtain ⟨h1, h2⟩ := block_chain (by rw [← eE]; exact hcv.2.1)
      (fun _ => slotQ_emitted rfl rfl) (fun _ _ h => SlotOk.meta h.1) hoj hloop hp c0 hl
    exact ⟨j', _, hj', h1, h2, by rw [← eS, ← eE]; exact hcv.1, c31⟩

/-- An unrolled loop's slots, as its copies take them. -/
theorem SlotOk.loop {xmm : X64Xmm.Plan} {F q : Nat} {op : IrOpView} (h : SlotOk fast F xmm q op)
    (hl : LoopSuperblock.supported false op = true ∨ ∃ d, LoopSuperblock.dest? q op = some d) : LoopSlot fast F #[] q op := by
  cases h with
  | op h => exact .inl h.bare
  | nop c => exact .inr ⟨c, rfl⟩
  | regs h => cases h; rcases hl with h | ⟨_, h⟩ <;> cases h
  | _ => rcases hl with h | ⟨_, h⟩ <;> cases h

/-- What the emitter selects of a block that starts with a plain slice. -/
theorem select_plain_spec {b : MachBlock} {c : Option MachBlock} {p : LoopSuperblock.Plan} (h : LoopSuperblock.select? ir b .plain c = some p) :
    p = ⟨p.first, none, true⟩ ∧ LoopSuperblock.Selected ir b .plain p ∧ p.first.target = b.startPc.toNat := by
  obtain ⟨h1, h2, h3, -⟩ := LoopSuperblock.select_spec h
  have e2 : p.second = none := by
    cases hs : p.second with
    | none => rfl
    | some u => obtain ⟨_, hp⟩ := h3 u hs; exact absurd hp.guarded (by decide)
  have e3 : p.unroll = true := by
    simp [LoopSuperblock.select?, LoopSuperblock.guarded] at h
    obtain ⟨-, h⟩ := LoopSuperblock.guard_bind h
    obtain ⟨-, h⟩ := LoopSuperblock.guard_bind h
    obtain ⟨hl, h⟩ := LoopSuperblock.guard_bind h
    obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h; exact decide_eq_true (by omega)
    · obtain ⟨f, -⟩ := LoopSuperblock.guard_bind h; exact f.elim
  refine ⟨?_, h1, h2 e2⟩
  obtain ⟨t, u, v⟩ := p
  cases e2; cases e3; rfl

/-- **A selected loop**, with its cold descriptor. -/
theorem Setting.spin (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) (hloop : loopOf ir plan i ≠ none) :
    SpinOk ir plan fast i ∧ ∃ (t : LoopSuperblock.Tail) (j : Nat), (j < plan.coldOocDescs.size ∧ plan.coldOocDescs[j]! = X64Stream.header plan.blocks[i]!) ∧
      SpinBlock ir plan fast i t (oocId ir (drvInp plan) j) := by
  have S := (X.cov.blocks i hi).loop.resolve_left hloop
  obtain ⟨eS, eE, eC⟩ := X.start_eq hi
  obtain ⟨c0, -, j, hj, hoj⟩ := X.cost_pos hi
  refine ⟨S, ?_⟩
  cases hsel : loopOf ir plan i with
  | none => exact absurd hsel hloop
  | some p =>
    have hsel' := hsel
    unfold loopOf at hsel'
    rw [S.kind] at hsel'
    obtain ⟨e, h1, h2⟩ := select_plain_spec hsel'
    have hsel : loopOf ir plan i = some ⟨p.first, none, true⟩ := hsel.trans (congrArg some e)
    exact ⟨p.first, j, hj, h1.inside, h1.small, by rw [← eC]; exact c0, h1.chain, h2,
      fun q hq hlt => (S.slots q (by rw [eS]; exact hq) (by rw [eE]; exact hlt)).loop (chain_ops h1.chain hq hlt),
      hot_loop hsel S.kind hoj S.body S.route⟩

/-- What follows the door of a block. -/
theorem Setting.behind_door (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) :
    After ir plan i (doorSt ir (drvInp plan) i) := by
  by_cases hloop : loopOf ir plan i = none
  case neg =>
    obtain ⟨-, t, j, -, S⟩ := X.spin hi hloop
    exact after_loop S.tail
  obtain ⟨j, e, -, h1, h2, -, -⟩ := X.layout hi hloop
  have A := after_of_rest h1 inferInstance h2
  exact ⟨(inferInstance : Leaves (bodyIds ir plan i) _ (blockDebit ir plan i _)).trans A.leaves, (inferInstance : Tidy _ (blockDebit ir plan i _)).trans A.tidy,
    (inferInstance : Flags _ (blockDebit ir plan i _)).trans A.flags, (inferInstance : Walk _ _ (blockDebit ir plan i _)).trans A.walk⟩

/-- **From a block's label to its door.** -/
theorem Setting.to_door (X : Setting arch a ir plan fast H) {vmE : VmState} {i n : Nat} {st : PackedIrState} {ms : X64Arch.MachineState}
    (hi : i < plan.blocks.size) (hpc : st.vm.pc = plan.blocks[i]!.startPc.toNat)
    (hL : LiveIn arch a ir plan vmE (finalAt ir plan plan.blocks[i]!.startPc.toNat) st n ms.1) :
    ∃ k mt, StepN arch.machine k ms mt ∧ LiveIn arch a ir plan vmE (doorAt ir plan i) st n mt.1 ∧ Certified arch a ir plan vmE st mt.1 := by
  obtain ⟨h1, h2, HL, hI⟩ := hL
  rw [(X.start_eq hi).1] at h2
  obtain ⟨k, mt, r1, ⟨q1, q2, q3⟩, hx⟩ := door_of_label (env := oracleEnv a) (cfg := ir.cfg) X.cov.fits X.starts
    (by rw [ofPlan_headers_size]; exact hi) X.cov.wf.noGaps (x64FrameBias_bound _ _) rfl (X.behind_door hi).walk ⟨hI, h1, h2⟩
  refine ⟨k, mt, r1, ⟨q2, q3, HL, q1⟩, HL, q1, fun c hc => ?_⟩
  rw [hpc, (X.start_eq hi).1] at hc
  obtain ⟨x, base, mo, span, wr, rfl, hr, hcl⟩ := (X.cov.blocks i hi).certs c hc
  exact ⟨hr, .inl (by rw [hx, ite_eq_left hcl])⟩

/-- **From the block in front**, over the clear. -/
theorem Setting.front_door (X : Setting arch a ir plan fast H) {vmE : VmState} {i n : Nat} {st : PackedIrState} {ms : X64Arch.MachineState}
    (hi : i < plan.blocks.size) (hL : LiveIn arch a ir plan vmE (offAt ir plan (est ir (drvInp plan) i)) st n ms.1)
    (hK : Certified arch a ir plan vmE st ms.1) :
    ∃ k mt, StepN arch.machine k ms mt ∧ LiveIn arch a ir plan vmE (doorAt ir plan i) st n mt.1 ∧ Certified arch a ir plan vmE st mt.1 := by
  obtain ⟨h1, h2, -⟩ := hL
  obtain ⟨HL, hI, hA⟩ := hK
  obtain ⟨k, mt, r1, ⟨q1, q2, q3⟩, hx⟩ := door_of_front (env := oracleEnv a) (cfg := ir.cfg) X.cov.fits X.starts
    (by rw [ofPlan_headers_size]; exact hi) (X.behind_door hi) ⟨hI, h1, h2⟩
  exact ⟨k, mt, r1, ⟨q2, q3, HL, q1⟩, HL, q1, fun c hc => (hA c hc).same (hx _)⟩

/-! ## 4. The guest's side of a step -/

/-- Operations that stay in their activation and call no host. -/
def Local (op : IrOpView) : Prop :=
  (∀ tgt, op ≠ .callImm tgt) ∧ (∀ h, op ≠ .callSyscall h) ∧ (∀ r, op ≠ .callReg r) ∧ op ≠ .exit

theorem block_local {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} {pc : Nat} {op : IrOpView}
    (h : BlockOp fast F xmm pc op) : Local op := by
  cases h with
  | run h _ =>
    cases h with
    | alu h _ => cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩
    | div h _ => cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩
    | _ => exact ⟨by simp, by simp, by simp, by simp⟩
  | jcc h => cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩
  | fused => exact ⟨by simp, by simp, by simp, by simp⟩
  | ja => exact ⟨by simp, by simp, by simp, by simp⟩

theorem PackedReach.took {st0 st st' : PackedIrState} {c : Nat} (h : PackedReach ir sys st0 st) (t : Took ir sys c st st') :
    PackedReach ir sys st0 st' := by
  rcases t with ⟨t, -⟩ | ⟨_, t, -⟩
  · exact .cont h t
  · exact .contSpan h t

theorem runs_of_reach {vm : VmState} {st : PackedIrState} (he : EntryState ir vm)
    (h : PackedReach ir sys { vm := vm } st) : Reach.Runs ir sys st := by
  induction h with
  | refl => exact .entry he
  | cont _ hs ih => exact .next ih hs
  | contSpan _ hs ih => exact .span ih hs

/-- The window cache of a reached state is right. -/
theorem Guest.valid {vm0 vmE : VmState} {st : PackedIrState} {g : HostSide} (G : Guest ir plan fast sys vm0 vmE st g) :
    PackedIrStateValid st := by
  have h := G.reach
  clear G
  induction h with
  | refl => exact packedIrStateValid_init vm0
  | cont _ hs ih => exact (stepPackedIr_preserves_valid ir sys ih).1 hs
  | contSpan _ hs ih => exact ((stepPackedIr_preserves_valid ir sys ih).2.1 _ _ hs).1

/-- A local operation keeps everything known of the guest. -/
theorem Guest.step {vm0 vmE : VmState} {st st' : PackedIrState} {g : HostSide} {c : Nat} (G : Guest ir plan fast sys vm0 vmE st g)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hl : Local (ir.getSlot st.vm.pc)) (h : Took ir sys c st st') : Guest ir plan fast sys vm0 vmE st' g := by
  have k1 := stepOpView_nonCall_preserves_frames_and_cold ir sys (ir.getSlot st.vm.pc)
    (st := { st with coldMidBlock := false }) (st' := st') rfl hl.1 hl.2.1 hl.2.2.1 hl.2.2.2
  have k2 := stepOpView_side ir sys (ir.getSlot st.vm.pc)
    (st := { st with coldMidBlock := false }) (st' := st') hl.2.1
  have hs := Arm64SliceSim.stepPackedIr_hot (sys := sys) hcu hpc hcold rfl
  have key : st'.vm.frames = st.vm.frames ∧ HostSide.of st'.vm = .of st.vm := by
    rcases h with ⟨h, -⟩ | ⟨short, h, -⟩
    · rw [hs] at h; exact ⟨(k1.1 h).2, k2.1 h⟩
    · rw [hs] at h; exact ⟨(k1.2 _ _ h).2, k2.2 _ _ h⟩
  exact ⟨G.entry, G.cover, PackedReach.took G.reach h, G.side.trans key.2.symm, fun hc => key.1.trans (G.leaf hc), G.stack,
    fun hc => by rw [key.1]; exact G.back hc, by rw [key.1]; exact G.rets⟩

/-- Where `r10` stands, when the program counts on it. -/
theorem Guest.framePos (X : Setting arch a ir plan fast H) {vm0 vmE : VmState} {st : PackedIrState} {g : HostSide}
    {off n : Nat} {s : State} (G : Guest ir plan fast sys vm0 vmE st g) (hL : LiveIn arch a ir plan vmE off st n s)
    (hq : fast = true) : FramePos ir.cfg.stackFrameSize st :=
  framePos_of_live (X.cov.fixed hq) X.sysWf G.entry (G.cover hq).writable (G.cover hq).covers G.reach G.stack hL

/-- The stack region is where the placement has it. -/
theorem stack_of_live {vmE : VmState} {st : PackedIrState} {off n : Nat} {s : State}
    (hL : LiveIn arch a ir plan vmE off st n s) :
    st.vm.mem.stack.data.size = vmE.mem.stack.data.size ∧ st.vm.mem.stack.writable = vmE.mem.stack.writable := by
  obtain ⟨-, -, HL, hI⟩ := hL
  obtain ⟨_, _, _, g4, g5, _⟩ := hI.inv.gmem
  exact ⟨g4, g5⟩

/-! ## 5. Arriving at a label -/

/-- **At the label of a place control goes to**: a block starts there, or it is the end of the program. -/
theorem arrive (X : Setting arch a ir plan fast H) {vm0 vmE : VmState} {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} {tgt : Nat} (G : Guest ir plan fast sys vm0 vmE st m.2)
    (hpc : st.vm.pc = tgt) (hcold : tgt < ir.numSlots → st.coldMidBlock = false) (hl : tgt = ir.numSlots ∨ tgt < ir.numSlots ∧ hotLeader ir tgt)
    (hL : LiveIn arch a ir plan vmE (finalAt ir plan (jumpId ir tgt)) st 0 m.1.1) :
    (∃ k mt, StepN arch.machine k m.1 mt ∧ Here arch a ir plan fast vmE st mt.1) ∨ Ends arch a ir H st m := by
  rcases hl with rfl | ⟨hlt, hl⟩
  · right
    have e : jumpId ir ir.numSlots = ir.numSlots + 9 := by unfold jumpId; exact ite_eq_right (Nat.lt_irrefl _)
    rw [e] at hL
    obtain ⟨code, vm, h1, h2⟩ := overrun_run (sys := sys) X.cov.fits X.cov.wf.numSlots_lt X.abi X.room X.img hpc hL
    obtain ⟨k, t, ht, hh⟩ := of_execReach arch h2 m.1.2
    refine ⟨code, vm, .now (.now h1), k, (t, m.2), ?_, X64Arch.stepN_oracle_of_machine arch H m.2 ht,
      .failed (stepPackedIr_past_not_ok (Nat.le_of_eq hpc.symm) h1) (.of_haltRel hh)⟩
    cases ht with
    | zero => exact absurd hh (live_not_halted X.abi X.room hL)
    | succ _ _ => omega
  · left
    have e : jumpId ir tgt = tgt := by unfold jumpId; exact ite_eq_left hlt
    rw [e] at hL
    obtain ⟨i, hi, hs⟩ := reached_block X.cov.canon X.sysWf.pcWf (runs_of_reach G.entry G.reach) (hpc ▸ hlt) (hpc ▸ hl)
    obtain ⟨k, mt, r, hD, hK⟩ := X.to_door hi hs.symm (by rw [hs, hpc]; exact hL)
    exact ⟨k, mt, r, .block i hi hs.symm (hcold hlt) hD hK⟩

/-- `arrive` as the end of a guest step. -/
theorem Moves.arrive (X : Setting arch a ir plan fast H) {vm0 vmE : VmState} {st st' : PackedIrState} {c k : Nat}
    {m m' : X64Arch.MachineState × HostSide} {tgt : Nat} (ht : Goes ir sys c st st')
    (hr : StepN (arch.oracleMachine H) k m m') (G : Guest ir plan fast sys vm0 vmE st' m'.2)
    (hpc : st'.vm.pc = tgt) (hcold : tgt < ir.numSlots → st'.coldMidBlock = false)
    (hl : tgt = ir.numSlots ∨ tgt < ir.numSlots ∧ hotLeader ir tgt)
    (hL : LiveIn arch a ir plan vmE (finalAt ir plan (jumpId ir tgt)) st' 0 m'.1.1) :
    Moves arch a ir plan fast H vm0 st m := by
  rcases X64ProgramSim.arrive X G hpc hcold hl hL with ⟨k', mt, r', h⟩ | ⟨code, vm, hd, h⟩
  · exact .inl ⟨c, st', _, (mt, m'.2), a, vmE, ht, hr.trans (X64Arch.stepN_oracle_of_machine arch H m'.2 r'), .inl rfl, X.abi, G, h⟩
  · exact Or.inr (Ends.trans hr ⟨code, vm, ht.fated hd, h⟩)

/-- The host halts from a live state in at least one step. -/
theorem halts_of_run (X : Setting arch a ir plan fast H) {vm0 vmE vm : VmState} {off n k : Nat} {st : PackedIrState}
    {code : ExitCode} {m m' : X64Arch.MachineState × HostSide} (hstep : stepPackedIr ir sys st = .halt code vm)
    (hmem : code = .ok → HostReads a vm.mem m'.1.1)
    (hL : LiveIn arch a ir plan vmE off st n m.1.1) (run : StepN (arch.oracleMachine H) k m m')
    (hh : HaltRel a code vm m'.1.1) : Moves arch a ir plan fast H vm0 st m := by
  refine .inr ⟨code, vm, .now (.now hstep), k, m', ?_, run, .of_haltRel hh, hmem⟩
  cases run with
  | zero => exact absurd hh (live_not_halted X.abi X.room hL)
  | succ _ _ => omega

/-- The same for a run without host calls. -/
theorem halts_of_exec (X : Setting arch a ir plan fast H) {vm0 vmE vm : VmState} {off n : Nat} {st : PackedIrState}
    {code : ExitCode} {m : X64Arch.MachineState × HostSide} (hstep : stepPackedIr ir sys st = .halt code vm)
    (hL : LiveIn arch a ir plan vmE off st n m.1.1) (h : ExecReach arch.profile m.1.1 (fun t => HaltRel a code vm t ∧ (code = .ok → HostReads a vm.mem t))) :
    Moves arch a ir plan fast H vm0 st m := by
  obtain ⟨k, t, ht, hh⟩ := of_execReach arch h m.1.2
  exact halts_of_run X hstep hh.2 hL (X64Arch.stepN_oracle_of_machine arch H m.2 ht) hh.1

/-- The same for a halt that is not `ok`. -/
theorem fails_of_exec (X : Setting arch a ir plan fast H) {vm0 vmE vm : VmState} {off n : Nat} {st : PackedIrState}
    {code : ExitCode} {m : X64Arch.MachineState × HostSide} (hstep : stepPackedIr ir sys st = .halt code vm) (hc : code ≠ .ok)
    (hL : LiveIn arch a ir plan vmE off st n m.1.1) (h : ExecReach arch.profile m.1.1 (HaltRel a code vm)) :
    Moves arch a ir plan fast H vm0 st m :=
  halts_of_exec X hstep hL (h.mono fun _ ht => ⟨ht, fun e => absurd e hc⟩)

/-- **Behind the last slot of a block**, on to the label of the block's end. -/
theorem behind_moves (X : Setting arch a ir plan fast H) {vm0 vmE : VmState} {i : Nat} {st st' : PackedIrState} {c k : Nat}
    {m m' : X64Arch.MachineState × HostSide} {e : EmitState} (B : Behind ir plan i e) (ht : Goes ir sys c st st')
    (hr : StepN (arch.oracleMachine H) k m m') (G : Guest ir plan fast sys vm0 vmE st' m'.2)
    (hpc : st'.vm.pc = ((drvInp plan).block i).endPc.toNat) (hcold : st'.vm.pc < ir.numSlots → st'.coldMidBlock = false)
    (hL : LiveIn arch a ir plan vmE (offAt ir plan e) st' 0 m'.1.1) (hK : Certified arch a ir plan vmE st' m'.1.1) :
    Moves arch a ir plan fast H vm0 st m := by
  have hi : i < plan.blocks.size := by have := B.lt; rwa [ofPlan_headers_size] at this
  obtain ⟨eS, eE, eC⟩ := X.start_eq hi
  obtain ⟨mu, k', s1, hT⟩ := tail_front (fast := fast) (F := ir.cfg.stackFrameSize) X.cov.fits X.starts B.lt B.ends B.walk B.tail
    ⟨hL.1, hL.2.1, hL.2.2, fun hq => G.framePos X hL hq⟩
  rcases hT with C2 | ⟨rfl, ⟨hk, hs⟩, C2⟩
  case inr =>
    have hk' : i + 1 < plan.blocks.size := by rwa [ofPlan_headers_size] at hk
    obtain ⟨k2, mt, s2, hD, hK'⟩ := X.front_door hk' ⟨C2.rel, C2.at_, C2.inv.mem⟩ hK
    exact .inl ⟨c, st', _, (mt, m'.2), a, vmE, ht, (hr.trans (X64Arch.stepN_oracle_of_machine arch H m'.2 s1)).trans
      (X64Arch.stepN_oracle_of_machine arch H m'.2 s2), .inl rfl, X.abi, G, .block (i + 1) hk' (by
        rw [(X.start_eq hk').1, hs]; exact hpc) (hcold (by rw [hpc, ← hs]; exact X.starts.lt (i + 1) hk)) hD hK'⟩
  have hB := X.bounds hi
  rw [eE] at hB
  refine Moves.arrive X (m' := (mu, m'.2)) ht (hr.trans (X64Arch.stepN_oracle_of_machine arch H m'.2 s1)) G hpc (fun hlt => hcold (hpc ▸ hlt)) ?_
    ⟨C2.rel, C2.at_, C2.inv.mem⟩
  rcases hB.stop with h | h
  · exact .inl h
  · have := hB.le
    by_cases he : ((drvInp plan).block i).endPc.toNat = ir.numSlots
    · exact .inl he
    · exact .inr ⟨by omega, h⟩

/-- **Behind the last slot of the copy** an underfunded guest runs, on to the same label. -/
theorem copy_behind (X : Setting arch a ir plan fast H) {vm0 vmE : VmState} {i j : Nat} (hi : i < plan.blocks.size) (hj : j < plan.coldOocDescs.size)
    {st st' : PackedIrState} {c k : Nat} {m m' : X64Arch.MachineState × HostSide} {e : EmitState}
    (w : Walk (fixedIds ir (drvInp plan)) (X64Native.copyS0 ir plan j) e)
    (hS : X64Native.copyS1 ir plan j = e.withCb fun b => emitJmpFixup b (resolveJumpTarget e.targets st'.vm.pc))
    (ht : Goes ir sys c st st') (hr : StepN (arch.oracleMachine H) k m m') (G : Guest ir plan fast sys vm0 vmE st' m'.2)
    (hpc : st'.vm.pc = plan.blocks[i]!.endPc.toNat) (hcold : st'.vm.pc < ir.numSlots → st'.coldMidBlock = false)
    (hL : LiveIn arch a ir plan vmE (offAt ir plan e) st' 0 m'.1.1) : Moves arch a ir plan fast H vm0 st m := by
  have hF := X.cov.fits
  have P := X64Native.placed_ooc hF X.starts hj
  have wJ : Walk (fixedIds ir (drvInp plan)) e (X64Native.copyS1 ir plan j) := by rw [hS]; infer_instance
  have Gs := P.good_at w wJ
  have ext := P.ext
  rw [hS, X64LayoutProofs.withCb_cb, w.targets, P.targets] at ext
  obtain ⟨j1, j2, j3⟩ := compiled_jump hF st'.vm.pc
  have eid := jumpId_eq hF (T := drvTargets ir (drvInp plan)) rfl st'.vm.pc
  obtain ⟨mu, r1, r2⟩ := X64Native.jump_host (a := arch) (fast := fast) (F := ir.cfg.stackFrameSize) (offs := (compileX64CodeBuf ir plan).2)
    (tid := (mkFixedTargets ir.numSlots).pcTable) (wf_compiled hF) hF.bytes Gs.wf ⟨by rw [eid]; exact j1, by rw [eid]; exact j2.1, by rw [eid]; exact j3⟩ ext
    ⟨hL.1, hL.2.1, hL.2.2, fun hq => G.framePos X hL hq⟩
  rw [eid] at r2
  refine Moves.arrive X (m' := (mu, m'.2)) ht (hr.trans (X64Arch.stepN_oracle_of_machine arch H m'.2 r1)) G rfl hcold ?_ ⟨r2.rel, r2.at_, r2.inv.mem⟩
  have hB := X.bounds hi
  rw [← hpc] at hB
  rcases hB.stop with h | h
  · exact .inl h
  · have := hB.le
    by_cases he : st'.vm.pc = ir.numSlots
    · exact .inl he
    · exact .inr ⟨by omega, h⟩

/-- **From where a callee may return to**, on to the door of the return slot. -/
theorem return_moves (X : Setting arch a ir plan fast H) {vm0 vmE : VmState} {st st' : PackedIrState} {c k : Nat}
    {m m' : X64Arch.MachineState × HostSide} {e : EmitState} (R : ReturnsTo ir plan st'.vm.pc e) (ht : Goes ir sys c st st')
    (hr : StepN (arch.oracleMachine H) k m m') (G : Guest ir plan fast sys vm0 vmE st' m'.2) (hcold : st'.vm.pc < ir.numSlots → st'.coldMidBlock = false)
    (hL : LiveIn arch a ir plan vmE (offAt ir plan e) st' 0 m'.1.1) (hK : Certified arch a ir plan vmE st' m'.1.1) :
    Moves arch a ir plan fast H vm0 st m := by
  cases R with
  | hot i B hpc => exact behind_moves X B ht hr G hpc hcold hL hK
  | copy i j hi hj w hS hpc => exact copy_behind X hi hj w hS ht hr G hpc hcold hL

/-- Between slots the host is not back in the C caller. -/
theorem live_rsp (hwf : AbiWf a) (hroom : StackRoom a ir.cfg) {vmE : VmState} {off n : Nat} {st : PackedIrState} {s : State}
    (h : LiveIn arch a ir plan vmE off st n s) : s.cpu.gpr.get rsp ≠ a.callerRsp.add 8 := by
  intro h3
  obtain ⟨p, h1, h2, -⟩ := (h.between hwf).sp hwf hroom
  rw [h1] at h3
  have hs := hwf.stack_lt
  have e := congrArg BitVec.toNat h3
  unfold X64Abi.callerRsp at e
  rw [addr_add_toNat _ _ (by omega), addr_add_add, addr_add_toNat _ _ (by omega)] at e
  omega

/-- The stack region is where the placement has it, in the middle of a block too. -/
theorem mid_stack {vmE : VmState} {st : PackedIrState} {s : State} (h : AtMid arch a ir plan vmE st s) :
    st.vm.mem.stack.data.size = vmE.mem.stack.data.size ∧ st.vm.mem.stack.writable = vmE.mem.stack.writable := by
  obtain ⟨-, _, -, -, -, ⟨E, HL, HL', q, st0, rd, S, -, K, -, -⟩, -⟩ := h
  obtain ⟨_, _, _, g4, g5, _⟩ := S.inv.inv.gmem
  obtain ⟨-, l2, l3, -⟩ := K.layout.1
  exact ⟨l2.symm.trans g4, l3.symm.trans g5⟩

/-- **Out of the middle of a block**: on to the label of a block, past the last slot, or back in the C caller out of compute. -/
theorem left_moves (X : Setting arch a ir plan fast H) {vm0 vmE : VmState} {st st' : PackedIrState} {c k : Nat}
    {m m' : X64Arch.MachineState × HostSide} (ht : Goes ir sys c st st') (hr : StepN (arch.oracleMachine H) k m m')
    (G : Guest ir plan fast sys vm0 vmE st' m'.2) (hcold : ir.isLeader st'.vm.pc = true → st'.coldMidBlock = false) (hle : st'.vm.pc ≤ ir.numSlots)
    (hne : m.1.1.cpu.gpr.get rsp ≠ a.callerRsp.add 8) (hL : LeftMid arch a ir plan vmE st' m'.1.1) : Moves arch a ir plan fast H vm0 st m := by
  have h := X.cov.fits
  rcases hL with ⟨h1, h2, h3⟩ | ⟨h1, -, h3⟩ | ⟨h1, h2, h3⟩
  · refine Moves.arrive X ht hr G rfl (fun _ => hcold h2) (.inr ⟨h1, Reach.directView_keeps ir _ h2⟩) ?_
    rw [jumpId, ite_eq_left h1]; exact h3
  · have e : st'.vm.pc = ir.numSlots := Nat.le_antisymm hle h1
    refine Moves.arrive X ht hr G e (fun hx => absurd hx (Nat.lt_irrefl _)) (.inl rfl) ?_
    rw [jumpId, ite_eq_right (Nat.lt_irrefl _)]
    have e9 : land ir plan (ir.numSlots + 9).toUInt32 = finalAt ir plan (ir.numSlots + 9) := land_fixed h (by decide)
    rw [← e9]; exact h3
  · refine .inr ⟨_, _, ht.fated (.now (.now (stepPackedIr_cu_le_zero ir sys st' h2))), k, m', ?_, hr, .failed (by decide) (.of_haltRel h3)⟩
    cases hr with
    | zero => exact absurd h3.rsp hne
    | succ _ _ => omega

/-- The last slot of a block, met by the walk that decides whether the block ends in a transfer. -/
theorem go_last {ir : PackedIrProg} {e q : Nat} {fuel : Nat} :
    ∀ {s : Nat} (l : Nat), Strides ir s q → q < e → e ≤ q + (ir.getSlot q).slotSpan →
      (∀ p, Strides ir s p → p ≤ q → (ir.getSlot p).slotStride = (ir.getSlot p).slotSpan) → e - s < fuel →
      blockEndsUnconditional.go ir e s l fuel = q := by
  induction fuel with
  | zero => intro s l _ _ _ _ h; omega
  | succ f ih =>
    intro s l hs hq he hm hf
    have hle := hs.le
    have hp := slotSpan_pos (ir.getSlot s)
    rw [blockEndsUnconditional.go]
    simp only [ge_iff_le, Nat.not_le.mpr (show s < e by omega), ↓reduceIte, opSlotAdvance_eq_slotSpan]
    cases hs with
    | refl =>
      cases f with
      | zero => omega
      | succ f =>
        rw [blockEndsUnconditional.go]
        simp only [ge_iff_le, he, ↓reduceIte]
    | step hr =>
      rw [hm s (.refl _) hle] at hr
      refine ih _ hr hq he (fun p hp' hpq => hm p (.step (by rw [hm s (.refl _) hle]; exact hp')) hpq) (by omega)

/-! ## 6. A slot -/

/-- The slots that stay in the block or branch. -/
theorem slot_plain (X : Setting arch a ir plan fast H) {vmE : VmState} {i : Nat} {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} (hi' : i < (drvInp plan).headers.size) {s : EmitState} {pc cu : Nat}
    (w0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s)
    (hw1 : Walk (fixedIds ir (drvInp plan)) (slotOut ir (hotPlan (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat
      false false pc cu s) (hot ir (drvInp plan) (i + 1)).1)
    (hok : SlotOk fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) pc (ir.getSlot pc)) (hloc : Local (ir.getSlot pc))
    (hne : ir.getSlot pc ≠ .empty) (hlt : pc < ir.numSlots) (hb : ((drvInp plan).block i).blockMaxCu.toNat < 2 ^ 31)
    (hcost : cu + opCuMax (ir.getSlot pc) ≤ ((drvInp plan).block i).blockMaxCu.toNat)
    (C : Cur arch a ir plan fast vmE (offAt ir plan s) (((drvInp plan).block i).blockMaxCu.toNat - cu) pc st m.1.1) :
    SlotEnd H (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a)
      fast ir.cfg.stackFrameSize (hot ir (drvInp plan) (i + 1)).1 (compileX64CodeBuf ir plan).1
      (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable (drvTargets ir (drvInp plan)) ir
      (offAt ir plan (slotOut ir (hotPlan (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat false false pc cu s))
      (((drvInp plan).block i).blockMaxCu.toNat - (cu + opCuMax (ir.getSlot pc))) (pc + (ir.getSlot pc).slotSpan) pc st
      m.1 m.2 := by
  have hpc := C.pc
  have hfund := C.fund
  generalize hop : ir.getSlot pc = op at hok hloc hne hcost
  cases hok with
  | op hok =>
    rw [← hop] at hok hcost
    have := slot_step (g := m.2) (ms := m.1) (X.ctx vmE hb) X.image (placed_block X.cov.fits X.starts hi') w0 hw1 hok hlt hcost C
    rwa [hop] at this
  | regs hm =>
    have hcost' := hcost
    have nb : ∀ {P : Prop}, Branchy (ir.getSlot pc) → P := fun hb => by
      rw [hop] at hb; cases hm; cases hb with | jcc hj => cases hj
    have h1 := hm.meta.2.1
    have hn : ((drvInp plan).block i).blockMaxCu.toNat - cu = (((drvInp plan).block i).blockMaxCu.toNat - (cu + opCuMax op)) + opCuMax op := by omega
    have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
    have hrel := C.rel
    rw [hn] at hrel
    obtain ⟨HL, hM⟩ := C.inv.mem
    have P := placed_block X.cov.fits X.starts hi'
    have ws : Walk (fixedIds ir (drvInp plan)) s (slotOut ir (hotPlan (drvInp plan))
      ((drvInp plan).block i).blockMaxCu.toNat false false pc cu s) := inferInstance
    have hext := P.ext_at (w0.trans ws) hw1
    subst hpc
    cases hm with
    | mk k sp ct ca r0 r1 r2 r3 a0 a1 o1 o2 =>
      have hle : RegMacro.price ct ca (RegMacro.verdict st.vm k r0 r1 r2 a0 a1) ≤ opCuMax (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) := RegMacro.price_le _ _ _
      have hs := RegMacro.macro_span arch a.codeBase o1 o2 (sys := sys) (tk := s.toEmitTasks) (b := s.cb) (ir := ir) (st := st) hop hcu hlt C.cold
        (srcOk_of hM (by decide)) (by omega) (by rw [hop]; exact hrel) (P.good_at w0 (ws.trans hw1)).wf (wf_compiled X.cov.fits) hext C.at_
      rw [hop] at hs
      obtain ⟨st', mt, k', r⟩ := cursor_of_span (H := H) (g := m.2) (by omega) C hs
      refine .inl ⟨_, st', mt, k', r.1, r.2.1, by rw [hop]; trivial, ?_, nb⟩
      unfold offAt slotOut; rw [hop]; exact r.2.2.1
  | nop c =>
    have nb : ∀ {P : Prop}, Branchy (ir.getSlot pc) → P := fun hb => by
      rw [hop] at hb; cases hb with | jcc hj => cases hj
    have hc : opCuMax (.nop c) = Nat.max 1 c.toNat := by
      show (if c == 0 then 1 else c.toNat) = _
      by_cases h0 : c = 0
      · subst h0; rfl
      · have : c.toNat ≠ 0 := fun e => h0 (UInt8.toNat_inj.mp e)
        simp only [beq_iff_eq, h0, ↓reduceIte]
        exact (Nat.max_eq_right (by omega)).symm
    rw [hc] at hcost ⊢
    have hm1 : 1 ≤ Nat.max 1 c.toNat := Nat.le_max_left _ _
    have hn : ((drvInp plan).block i).blockMaxCu.toNat - cu =
        (((drvInp plan).block i).blockMaxCu.toNat - (cu + Nat.max 1 c.toNat)) + Nat.max 1 c.toNat := by omega
    have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
    have hrel := C.rel
    rw [hn] at hrel
    have h := X64OpSim.sim_nop arch a.codeBase (sys := sys) hcu (by rw [hpc]; exact hlt) C.cold (by rw [hpc]; exact hop)
      (by omega) hrel C.at_
    obtain ⟨st', mt, k, r⟩ := cursor_of_span (H := H) (g := m.2) (by omega) C h
    have eO : slotOut ir (hotPlan (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat false false pc cu s = s := by
      unfold slotOut; rw [hop]; rfl
    rw [eO]
    exact .inl ⟨_, st', mt, k, r.1, r.2.1, by rw [hop]; trivial, by rw [hpc] at r; exact r.2.2.1, nb⟩
  | window ws wr base mo span hws =>
    have nb : ∀ {P : Prop}, Branchy (ir.getSlot pc) → P := fun hb => by
      rw [hop] at hb; cases hb with | jcc hj => cases hj
    have hc : opCuMax (.checkedWindow ws wr base mo span) = 1 := rfl
    rw [hc] at hcost ⊢
    have hn : ((drvInp plan).block i).blockMaxCu.toNat - cu = (((drvInp plan).block i).blockMaxCu.toNat - (cu + 1)) + 1 := by omega
    have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
    have hrel := C.rel
    rw [hn] at hrel
    obtain ⟨HL, hM⟩ := C.inv.mem
    obtain ⟨st', mt, k, g1, g2, g3, -, g4, g5, g6, g7, ⟨gM, -, -, gR, -⟩, -⟩ := X64OpSimWinGuard.sim_checkedWindow (sys := sys) hws
      (by rw [hpc]; exact hop) hcu (by rw [hpc]; exact hlt) C.cold hM hrel C.at_
    have eO : slotOut ir (hotPlan (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat false false pc cu s = s := by
      unfold slotOut; rw [hop]; rfl
    rw [eO]
    have e10 : st'.vm.getReg 10 = st.vm.getReg 10 := by simp only [VmState.getReg, gR]
    refine .inl ⟨1, st', mt, k, .inl ⟨g1, rfl⟩, X64Arch.stepN_oracle_of_machine arch H m.2 g5, by rw [hop]; trivial,
      ⟨by rw [g2, hpc]; rfl, g4, ?_, g6, g7, ⟨HL, gM⟩, fun hq => framePos_of hM gM e10 (C.inv.frame hq)⟩, nb⟩
    rw [g3, Arm64SliceSim.cu_pred_toInt (by omega)]; omega
  | bump delta hf =>
    have nb : ∀ {P : Prop}, Branchy (ir.getSlot pc) → P := fun hb => by
      rw [hop] at hb; cases hb with | jcc hj => cases hj
    have hc : opCuMax (.frameBump delta) = 1 := rfl
    rw [hc] at hcost ⊢
    have hn : ((drvInp plan).block i).blockMaxCu.toNat - cu = (((drvInp plan).block i).blockMaxCu.toNat - (cu + 1)) + 1 := by omega
    have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
    have hrel := C.rel
    rw [hn] at hrel
    obtain ⟨HL, hM⟩ := C.inv.mem
    have P := placed_block X.cov.fits X.starts hi'
    have ws : Walk (fixedIds ir (drvInp plan)) s (slotOut ir (hotPlan (drvInp plan))
      ((drvInp plan).block i).blockMaxCu.toNat false false pc cu s) := inferInstance
    have eO : (slotOut ir (hotPlan (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat false false pc cu s).cb =
        X64OpSimMem.emitBump s.cb delta := by
      unfold slotOut; rw [hop]; unfold emitX64Op; dsimp only; rw [X64LayoutProofs.withCb_cb]; rfl
    have hext := P.ext_at (w0.trans ws) hw1
    rw [eO] at hext
    obtain ⟨st', mt, k, g1, g2, g3, -, g4, g5, g6, g7, gM, -⟩ := X64OpSimMem.sim_bump (sys := sys)
      (FrameGuest.guest_frameBump hcu (by rw [hpc]; exact hlt) C.cold (by rw [hpc]; exact hop)) hM hrel (P.good_at w0 (ws.trans hw1)).wf
      (wf_compiled X.cov.fits) X.img hext C.at_
    refine .inl ⟨1, st', mt, k, .inl ⟨g1, rfl⟩, X64Arch.stepN_oracle_of_machine arch H m.2 g5, by rw [hop]; trivial,
      ⟨by rw [g2, hpc]; rfl, g4, ?_, g6, by unfold offAt; rw [eO]; exact g7, ⟨HL, gM⟩, fun hq => by rw [hf] at hq; cases hq⟩, nb⟩
    rw [g3, Arm64SliceSim.cu_pred_toInt (by omega)]; omega
  | addFrame delta hf =>
    have nb : ∀ {P : Prop}, Branchy (ir.getSlot pc) → P := fun hb => by
      rw [hop] at hb; cases hb with | jcc hj => cases hj
    have hc : opCuMax (.alu64Imm .add 10 delta) = 1 := rfl
    rw [hc] at hcost ⊢
    have hn : ((drvInp plan).block i).blockMaxCu.toNat - cu = (((drvInp plan).block i).blockMaxCu.toNat - (cu + 1)) + 1 := by omega
    have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
    have hrel := C.rel
    rw [hn] at hrel
    obtain ⟨HL, hM⟩ := C.inv.mem
    have P := placed_block X.cov.fits X.starts hi'
    have ws : Walk (fixedIds ir (drvInp plan)) s (slotOut ir (hotPlan (drvInp plan))
      ((drvInp plan).block i).blockMaxCu.toNat false false pc cu s) := inferInstance
    have eO : (slotOut ir (hotPlan (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat false false pc cu s).cb =
        X64OpSimMem.emitBump s.cb delta := by
      have hv : ir.version.manualStackFrameBump = true := by
        have := X.cov.wf.operands pc hlt
        rw [hop] at this
        exact (by simpa [IrOpView.operandOk, wregOk] using this : _ ∧ _).2
      unfold slotOut; rw [hop]; unfold emitX64Op emitAluAt; dsimp only; rw [X64LayoutProofs.withCb_cb]
      simp only [Bool.false_eq_true, ↓reduceIte, emitX64Alu64ImmToBuf, emitX64Alu64Imm, hv]
      rfl
    have hext := P.ext_at (w0.trans ws) hw1
    rw [eO] at hext
    obtain ⟨st', mt, k, g1, g2, g3, -, g4, g5, g6, g7, gM, -⟩ := X64OpSimMem.sim_bump (sys := sys)
      (FrameGuest.guest_addFrame hcu (by rw [hpc]; exact hlt) C.cold (by rw [hpc]; exact hop)) hM hrel (P.good_at w0 (ws.trans hw1)).wf
      (wf_compiled X.cov.fits) X.img hext C.at_
    refine .inl ⟨1, st', mt, k, .inl ⟨g1, rfl⟩, X64Arch.stepN_oracle_of_machine arch H m.2 g5, by rw [hop]; trivial,
      ⟨by rw [g2, hpc]; rfl, g4, ?_, g6, by unfold offAt; rw [eO]; exact g7, ⟨HL, gM⟩, fun hq => by rw [hf] at hq; cases hq⟩, nb⟩
    rw [g3, Arm64SliceSim.cu_pred_toInt (by omega)]; omega
  | empty => exact absurd rfl hne
  | call t => exact absurd rfl (hloc.1 t)
  | syscall h => exact absurd rfl (hloc.2.1 h)
  | exit => exact absurd rfl hloc.2.2.2
  | callReg r => exact absurd rfl (hloc.2.2.1 r)

/-- What a conditional branch leaves alone. -/
theorem branchy_leaves {c : Nat} {st st' : PackedIrState} (hop : Branchy (ir.getSlot st.vm.pc)) (hcu : ¬ st.vm.cu ≤ 0)
    (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (h : Took ir sys c st st') (hm : st'.vm.mem = st.vm.mem) :
    Leaves1 ir.cfg (ir.getSlot st.vm.pc) st st' := by
  refine ⟨⟨by rw [hm]; exact extMemLayoutEq_refl _, fun r hr => ?_⟩, fun _ hk => frame_kept hcu hpc hcold h hk⟩
  unfold Took at h
  rw [Arm64SliceSim.stepPackedIr_hot hcu hpc hcold rfl] at h
  generalize ir.getSlot st.vm.pc = op at hop h hr
  cases hop with
  | jcc hj => cases hj <;> rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> simp only [stepOpView] at h <;> cases h <;> rfl
  | fused w32 isImm op cond d src off a b =>
    cases hf : fusedWritesDst op with
    | false =>
      rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> simp only [stepOpView, hf, Bool.false_eq_true, ↓reduceIte] at h <;> (repeat' split at h) <;>
        first
          | (cases h; done)
          | (injection h with _ e2 _; subst e2; simp only [hf, Bool.false_eq_true, ↓reduceIte]; rfl)
    | true =>
      simp only [IrOpView.defRegMask, hf, ↓reduceIte] at hr
      have hne := Ne.symm (regBit_ne ((by decide : ∀ d : Fin 10, (d.val.toUInt8 : Sbpf.Reg).toNat < 11) d) hr)
      rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> simp only [stepOpView, hf, ↓reduceIte] at h <;> (repeat' split at h) <;>
        first
          | (cases h; done)
          | (injection h with _ e2 _; subst e2; simp only [hf, ↓reduceIte]
             exact vmState_getReg_setReg_ne { st.vm with cu := st.vm.cu - 1 } _ _ _ hne)

theorem branchy_made {xmm : X64Xmm.Plan} {pc : Nat} {op : IrOpView} (h : Branchy op) : madeAt xmm pc op = none := by
  cases h with
  | jcc hj => cases hj <;> rfl
  | fused => rfl

/-- **The slots that stay in the block or branch**, with the certificates. -/
theorem local_step (X : Setting arch a ir plan fast H) {vmE : VmState} {i : Nat} {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} (hi' : i < (drvInp plan).headers.size) {s : EmitState} {pc cu : Nat}
    (w0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s)
    (h1 : Walk (fixedIds ir (drvInp plan)) (slotOut ir (hotPlan (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat
      false false pc cu s) (hot ir (drvInp plan) (i + 1)).1)
    (hok : SlotQ ir plan fast pc (ir.getSlot pc)) (hloc : Local (ir.getSlot pc))
    (hne : ir.getSlot pc ≠ .empty) (hlt : pc < ir.numSlots) (hb : ((drvInp plan).block i).blockMaxCu.toNat < 2 ^ 31)
    (hcost : cu + opCuMax (ir.getSlot pc) ≤ ((drvInp plan).block i).blockMaxCu.toNat) (hv : PackedIrStateValid st)
    (hca : Cacheless ir st)
    (C : Cur arch a ir plan fast vmE (offAt ir plan s) (((drvInp plan).block i).blockMaxCu.toNat - cu) pc st m.1.1)
    (hK : Certified arch a ir plan vmE st m.1.1) :
    (∃ (c : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), Took ir sys c st st' ∧
      StepN (arch.oracleMachine H) k m (mt, m.2) ∧ Falls (ir.getSlot pc) ∧
      Cur arch a ir plan fast vmE (offAt ir plan (slotOut ir (hotPlan (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat false false pc cu s))
        (((drvInp plan).block i).blockMaxCu.toNat - (cu + opCuMax (ir.getSlot pc))) (pc + (ir.getSlot pc).slotSpan) st' mt.1 ∧
      Certified arch a ir plan vmE st' mt.1) ∨
    (∃ (c tgt : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), Took ir sys c st st' ∧
      StepN (arch.oracleMachine H) k m (mt, m.2) ∧ BranchTo pc tgt (ir.getSlot pc) ∧
      Cur arch a ir plan fast vmE (x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
        (compileX64CodeBuf ir plan).2[(resolveJumpTarget (drvTargets ir (drvInp plan)) tgt).toNat]!.toNat) 0 tgt st' mt.1) ∨
    RunHalt arch H ir.cfg (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a)
      (hot ir (drvInp plan) (i + 1)).1 (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      ir st m.1 m.2 := by
  have hm1 := (SlotOk.meta hok.1).1
  have hm2 : 1 ≤ opCuMax (ir.getSlot pc) := (SlotOk.meta hok.1).2
  have hpc := C.pc
  have hfund := C.fund
  have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
  have S := slot_plain X hi' w0 h1 hok.1 hloc hne hlt hb hcost C
  rcases hok.2 with h0 | ⟨hg | hbr | ht, hp⟩
  · refine S.imp (fun ⟨c, st', mt, k, t1, t2, t3, C', _⟩ => ⟨c, st', mt, k, t1, t2, t3, C', ?_⟩) id
    exact .none ⟨C'.rel, C'.at_, C'.inv.mem⟩ (by rw [C'.pc, ← hm1]; exact h0)
  · -- an operation of the kind that also stands behind window guards
    left
    have P := placed_block X.cov.fits X.starts hi'
    have ws : Walk (fixedIds ir (drvInp plan)) s (slotOut ir (hotPlan (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat
      false false pc cu s) := inferInstance
    have G := P.good_at w0 (ws.trans h1)
    have hext := P.ext_at (w0.trans ws) h1
    obtain ⟨HL, hI, hA⟩ := hK
    have hrel := C.rel
    rw [show ((drvInp plan).block i).blockMaxCu.toNat - cu = ((drvInp plan).block i).blockMaxCu.toNat - (cu + opCuMax (ir.getSlot pc)) +
      opCuMax (ir.getSlot pc) by omega] at hrel hfund
    subst hpc
    obtain ⟨c, st', mt, k, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := guarded_host (sys := sys) (plan := hotPlan (drvInp plan)) (gs := [])
      (bmax := ((drvInp plan).block i).blockMaxCu.toNat) (cuB := cu) (tk := s.toEmitTasks) (b := s.cb) (w0 := false) (w1 := false) hg
      X.cov.wf.noGaps rfl (by
        have : s.targets = drvTargets ir (drvInp plan) := w0.targets.trans P.targets
        show s.targets.frameBias = _; rw [this]; rfl) (x64FrameBias_bound _ _) X.image.len hv hca C.cold hlt hfund hrel hI C.inv.frame
      (fun _ h => absurd h List.not_mem_nil) G.wf X.image.wf hext C.at_
    have hl := leaves_took (sys := sys) hg X.cov.wf.noGaps hv hcu hlt C.cold t1
    refine ⟨c, st', mt, k, t1, X64Arch.stepN_oracle_of_machine arch H m.2 t2, hg.meta.2.2, ⟨t3, t4, by omega, t6, t7, ⟨HL, t8⟩,
      fun hq => framePos_of hI t8 (stepPackedIr_r10 X.cov.wf.operands C.cold (guarded_r10 hg) (cont_of_took t1)) (C.inv.frame hq)⟩, HL, t8, ?_⟩
    rw [t3, ← hm1]
    exact hp.over (guarded_made hg) hA (fun c _ => by unfold xmmLo; rw [t9.1]) hl
  · refine S.imp (fun ⟨c, st', mt, k, t1, t2, t3, C', hc⟩ => ⟨c, st', mt, k, t1, t2, t3, C', ?_⟩) id
    obtain ⟨q1, q2, q3⟩ := hc hbr
    obtain ⟨HL, hI, hA⟩ := hK
    refine ⟨HL, q3 HL hI, ?_⟩
    rw [C'.pc, ← hm1]
    subst hpc
    exact hp.over (branchy_made hbr) hA (fun c _ => by unfold xmmLo; rw [q2]) (branchy_leaves hbr hcu hlt C.cold t1 q1)
  · -- an operation that can halt
    obtain ⟨HL, hI, hA⟩ := hK
    obtain ⟨m1, m2, m3, m4⟩ := ht.meta
    subst hpc
    have m3' : opCuMax (ir.getSlot st.vm.pc) = 1 := m3
    rw [m3'] at hcost
    rw [m2, m3']
    rcases trap_step (H := H) (g := m.2) (ms := m.1) (sys := sys) (X.ctx vmE hb) X.image (placed_block X.cov.fits X.starts hi') w0 h1 ht hlt hcost
      C.cold hfund C.rel hI C.at_ with ⟨st', mt, k, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ | h
    · have hl := trap_leaves (sys := sys) ht hcu hlt C.cold t1
      refine .inl ⟨1, st', mt, k, t1, t2, m4, ⟨t3, t4, by omega, t6, t7, ⟨HL, t8⟩,
        fun hq => framePos_of hI t8 (stepPackedIr_r10 X.cov.wf.operands C.cold (ht.run (fast := fast) (F := 0)).r10 (cont_of_took t1)) (C.inv.frame hq)⟩, HL, t8, ?_⟩
      rw [t3, ← m1]
      exact hp.over (trap_made ht) hA (fun c _ => by unfold xmmLo; rw [t9.1]) hl
    · exact .inr (.inr h)

/-- Nothing is claimed behind a slot that is no operation of a slice and no conditional branch. -/
theorem SlotCert.last {pc : Nat} {op : IrOpView} (h : SlotCert ir plan fast pc op) (h1 : op.slotStride = 1)
    (hn : ∀ gs xm, ¬ GuardedOp ir fast ir.cfg.stackFrameSize xm gs pc op) (hb : ¬ Branchy op) (ht : ¬ TrapOp op) : certsAt ir plan (pc + 1) = [] := by
  rcases h with h | ⟨h | h | h, -⟩
  · rw [h1] at h; exact h
  · exact absurd h (hn _ _)
  · exact absurd h hb
  · exact absurd h ht

/-- An operation that ends its block and hands on to its end, there or out of a callee. -/
def Transfers (ir : PackedIrProg) : IrOpView → Prop
  | .callImm t => (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty) = false
  | .callSyscall _ | .callReg _ => True
  | _ => False

theorem Transfers.stride {op : IrOpView} (h : Transfers ir op) : op.slotStride = 1 ∧ op.isBlockTerminator = true ∧ op ≠ .empty ∧ opCuMax op = 1 ∧ op.slotSpan = 1 := by
  cases op <;> first | exact h.elim | exact ⟨rfl, rfl, by simp, rfl, rfl⟩

theorem Transfers.not_guarded {op : IrOpView} (h : Transfers ir op) {gs : List WindowGuardPlan} {xm : X64Xmm.Plan} {pc : Nat} :
    ¬ GuardedOp ir fast ir.cfg.stackFrameSize xm gs pc op := by
  intro g
  cases g with
  | alu h' _ => cases h' <;> exact h
  | fusedOp h' => cases h' <;> exact h
  | fork h' | quot h' => cases h' <;> exact h
  | _ => exact h

theorem Transfers.not_trap {op : IrOpView} (h : Transfers ir op) : ¬ TrapOp op := by
  intro g
  cases g with
  | div h' _ => cases h' <;> exact h
  | load => exact h

/-- **No certificate waits behind a call or a syscall** of a covered block. -/
theorem simple_bare {q : Nat} (ht : Transfers ir (ir.getSlot q)) (hs : Simple ir plan fast (SlotQ ir plan fast) q) : certsAt ir plan (q + 1) = [] := by
  rcases hs with ⟨-, h⟩ | ⟨h, -⟩
  · exact SlotCert.last h ht.stride.1 (fun _ _ => ht.not_guarded) (fun hb => by revert ht hb; cases ir.getSlot q <;> first | exact fun h => h.elim | (intro _ hb; cases hb with | jcc h => cases h)) ht.not_trap
  · generalize ir.getSlot q = op at h ht
    cases h <;> exact ht.elim

theorem slices_bare {l : List MachSlice} {i pc cu : Nat} (h : SlicesOk ir plan i fast (SlotQ ir plan fast) l pc cu) :
    ∀ q, Strides ir pc q → q < ((drvInp plan).block i).endPc.toNat → Transfers ir (ir.getSlot q) → certsAt ir plan (q + 1) = [] := by
  have simple : ∀ {q : Nat}, Transfers ir (ir.getSlot q) → Simple ir plan fast (SlotQ ir plan fast) q → certsAt ir plan (q + 1) = [] := simple_bare
  induction h with
  | nil => exact fun q hq hlt _ => by have := hq.le; omega
  | cons sl l h hlt hE hs hr ih =>
    intro q hq hqE ht
    by_cases hin : q < sl.endPc.toNat
    case neg => exact ih q (hs.tail hq (by omega)) hqE ht
    cases h with
    | plain _ hall => exact simple ht (hall q hq hin)
    | lone g hl hall =>
      cases hq with
      | refl =>
        obtain ⟨out, ho⟩ := hl.op
        generalize ir.getSlot sl.startPc.toNat = op at ho ht
        cases ho <;> exact ht.elim
      | step hq =>
        have h1 : (ir.getSlot sl.startPc.toNat).slotStride = 1 := by
          obtain ⟨out, ho⟩ := hl.op
          generalize ir.getSlot sl.startPc.toNat = op at ho
          cases ho <;> rfl
        rw [h1] at hq
        exact simple ht (hall q hq hin)
    | guarded g0 g1 hg hall =>
      by_cases hst : q < guardStop ir plan i g1 sl
      · rcases hg.ops q hq hst with (h | h) | h
        · exact absurd h ht.not_guarded
        · exact absurd h ht.not_trap
        · generalize ir.getSlot q = op at h ht
          cases h <;> exact ht.elim
      · exact simple ht (hall q (hg.lands.tail hq (by omega)) hin)
    | pubkey g0 g1 hp =>
      obtain ⟨r2, r3, a0, a1, hop, -⟩ := hp.op
      cases hq with
      | refl => rw [hop] at ht; exact ht.elim
      | step hq =>
        have := hq.le
        have hst := hp.stop
        rw [hop] at this
        have : sl.startPc.toNat + 16 ≤ q := this
        omega

theorem Setting.bare (X : Setting arch a ir plan fast H) {i q : Nat} (hi : i < plan.blocks.size) (hq : Strides ir plan.blocks[i]!.startPc.toNat q)
    (hE : q < plan.blocks[i]!.endPc.toNat) (ht : Transfers ir (ir.getSlot q)) : certsAt ir plan (q + 1) = [] := by
  obtain ⟨eS, eE, -⟩ := X.start_eq hi
  rcases (X.cov.blocks i hi).body with ⟨-, h⟩ | ⟨-, h⟩
  · exact simple_bare ht (h q hq hE)
  · exact slices_bare h q (by rw [← eS]; exact hq) (by rw [← eE]; exact hE) ht

/-- **Behind a window item**: in front of the next slot, or behind the block. -/
theorem item_moves (X : Setting arch a ir plan fast H) {vm0 vmE : VmState} {i : Nat} (hi : i < plan.blocks.size)
    {st st' : PackedIrState} {m m' : X64Arch.MachineState × HostSide} {s s' e : EmitState} {pc cu pc' cu' c k : Nat}
    (hit : WinItem ir plan i fast s pc cu s' pc' cu') (w0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s)
    (hE : pc' ≤ ((drvInp plan).block i).endPc.toNat) (hr : Rest ir plan fast i s' pc' cu' e)
    (ht : (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e) (hd : Strides ir ((drvInp plan).block i).startPc.toNat pc)
    (t1 : Goes ir sys c st st') (t2 : StepN (arch.oracleMachine H) k m m') (G' : Guest ir plan fast sys vm0 vmE st' m'.2)
    (C' : Cur arch a ir plan fast vmE (offAt ir plan s') (((drvInp plan).block i).blockMaxCu.toNat - cu') pc' st' m'.1.1)
    (hK : Certified arch a ir plan vmE st' m'.1.1) :
    Moves arch a ir plan fast H vm0 st m := by
  obtain ⟨eS, eE, -⟩ := X.start_eq hi
  have hall : ∀ p, Strides ir ((drvInp plan).block i).startPc.toNat p → p < ((drvInp plan).block i).endPc.toNat →
      (ir.getSlot p).slotStride = (ir.getSlot p).slotSpan := fun p hp hlt =>
    ((X.cov.blocks i hi).ops p (by rw [eS]; exact hp) (by rw [eE]; exact hlt)).1
  obtain ⟨p1, -, p3, ⟨q, q1, q2, q3, q4⟩, -⟩ := hit.span
  have wi := w0.trans (hit.from w0)
  by_cases hend : ((drvInp plan).block i).endPc.toNat ≤ pc'
  · obtain ⟨r1, r2, r3⟩ := hr.done hend
    rw [r1, r2, r3, Nat.sub_self] at C'
    have hq := hd.trans q1
    have hqE : ((drvInp plan).block i).endPc.toNat = q + (ir.getSlot q).slotSpan := by rw [← r2, q3, hall q hq (by omega)]
    have B : Behind ir plan i e := ⟨by rw [ofPlan_headers_size]; exact hi, by rw [← r1]; exact wi, ht, falls_not_unconditional (by
      rw [go_last _ hq (by omega) (Nat.le_of_eq hqE) (fun p hp hle => hall p hp (by omega)) (Nat.lt_succ_self _)]
      exact q4)⟩
    exact behind_moves X B t1 t2 G' C'.pc (fun _ => C'.cold) ⟨C'.rel, C'.at_, C'.inv.mem⟩ hK
  · exact .inl ⟨c, st', k, m', a, vmE, t1, t2, .inl rfl, X.abi, G',
      .slot i hi _ e _ _ wi hr (Nat.lt_of_not_le hend) ht (hd.trans p3) C' hK⟩

/-- **A call or a syscall** at the end of the hot code of block `i`, or of the copy an underfunded guest runs. `e` is the emitter behind it. -/
theorem transfer_moves (X : Setting arch a ir plan fast H) {vm0 vmE : VmState} {i cu bmax : Nat} (hi : i < plan.blocks.size) {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} {s e : EmitState} (hd : Strides ir plan.blocks[i]!.startPc.toNat st.vm.pc) (hqE : st.vm.pc < plan.blocks[i]!.endPc.toNat)
    (hop : Transfers ir (ir.getSlot st.vm.pc)) (hlast : cu + 1 = bmax) (hcu : ¬ st.vm.cu ≤ 0) (hcold : st.coldMidBlock = false)
    (hT : s.targets = drvTargets ir (drvInp plan)) (hwb : CodeBufFixupsWf s.cb)
    (hext : X64Ext (slotOut ir (hotPlan (drvInp plan)) bmax false false st.vm.pc cu s).cb (compileX64CodeBuf ir plan).1)
    (htk : TasksLe (slotOut ir (hotPlan (drvInp plan)) bmax false false st.vm.pc cu s) (sMid ir (drvInp plan)).1)
    (htx : TasksLe (slotOut ir (hotPlan (drvInp plan)) bmax false false st.vm.pc cu s) (sExit ir (drvInp plan)))
    (he : slotOut ir (hotPlan (drvInp plan)) bmax false false st.vm.pc cu s = e) (R : ReturnsTo ir plan (st.vm.pc + 1) e)
    (G : Guest ir plan fast sys vm0 vmE st m.2)
    (hL : LiveIn arch a ir plan vmE (offAt ir plan s) st 1 m.1.1) : Moves arch a ir plan fast H vm0 st m := by
  have h := X.cov.fits
  have hcert := X.bare hi hd hqE hop
  have hBd := X.bounds hi
  have hlt : st.vm.pc < ir.numSlots := Nat.lt_of_lt_of_le hqE hBd.le
  have hret : RetAt ir plan a.codeBase (st.vm.pc + 1) (a.codeBase.add (offAt ir plan (slotOut ir (hotPlan (drvInp plan)) bmax false false st.vm.pc cu s))) :=
    ⟨e, R, by rw [he]⟩
  -- the call record a call leaves
  have pushed : ((∃ t, ir.getSlot st.vm.pc = .callImm t) ∨ ∃ r, ir.getSlot st.vm.pc = .callReg r) → CallxLive ir plan →
      ∀ f ∈ st.vm.frames.push (guestFrame st), BackOk ir plan f := fun hq hcr f hf => by
    rcases Array.mem_push.mp hf with hf | rfl
    · exact G.back hcr f hf
    · obtain ⟨b1, b2⟩ := back_split ((X.cov.mid hcr).calls _ hlt hq)
      exact ⟨(after_le b1 hlt).1, (after_le b1 hlt).2, b2⟩
  have waits : ∀ f ∈ st.vm.frames.push (guestFrame st), certsAt ir plan f.returnPc = [] := fun f hf => by
    rcases Array.mem_push.mp hf with hf | rfl
    · exact G.rets f hf
    · exact hcert
  generalize hop' : ir.getSlot st.vm.pc = op at hop
  cases op with
  | callImm t =>
    have hv' : (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty) = false := hop
    have hcalls := X.calls hlt hop'
    have htl := (Bool.or_eq_false_iff.mp hv').1
    have htn : t.toNat < ir.numSlots := by simpa using htl
    rcases call_run (sys := sys) (b0 := false) (b1 := false) h X.cfg_eq X.cov.wf X.abi X.room X.img hlast hop' hv' hcu hlt hcold hT hwb hext htk
      hret hL with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact fails_of_exec X g1 (by decide) hL g2
    · obtain ⟨k, mt, r1, r2⟩ := of_execReach arch g2 m.1.2
      have G' : Guest ir plan fast sys vm0 vmE { vm := calledVm ir st t.toNat } m.2 :=
        ⟨G.entry, G.cover, .cont G.reach g1, G.side, fun hc => (by rw [hcalls] at hc; cases hc), G.stack, pushed (.inl ⟨t, hop'⟩), waits⟩
      refine Moves.arrive X (m' := (mt, m.2)) (Took.goes (.inl ⟨g1, rfl⟩)) (X64Arch.stepN_oracle_of_machine arch H m.2 r1) G' rfl (fun _ => rfl)
        (.inr ⟨htn, hBd.lands X.heads hd hqE (by rw [hop']; rfl) (by
          rw [hop']; show _ ∈ (if ir.getSlot t.toNat == .empty then _ else _)
          rw [(Bool.or_eq_false_iff.mp hv').2]; exact List.mem_cons_self) htn⟩) ?_
      show LiveIn arch a ir plan vmE (finalAt ir plan (jumpId ir t.toNat)) _ 0 _
      rw [jumpId, ite_eq_left htn]; exact r2
  | callSyscall hash =>
    have hsc := X.syscalls hlt hop'
    obtain ⟨g1, g2⟩ := syscall_run (H := H) h X.cfg_eq X.cov.wf hsc X.abi X.room X.img hlast hop' (X.sysWf.keeps)
      hcu hlt hcold hT hwb hext (by rw [he]; exact R.inside h X.starts) hL
    obtain ⟨k, mt, r1, r2⟩ := g2 m.1.2
    have em : ((m.1.1, m.1.2), HostSide.of st.vm) = m := by rw [← G.side]
    rw [em] at r1
    cases hans : sys hash (syscallVm st) with
    | halt ec vm' =>
      rw [hans] at g1 r2
      exact halts_of_run X g1 (fun e => absurd e r2.1) hL r1 r2.2
    | cont vm' =>
      rw [hans] at g1 r2
      obtain ⟨q1, HL', q2, q3⟩ := r2
      rw [he] at q3
      have hk := (X.sysWf.keeps).cont (vm := syscallVm st) hL.1.1.2.1 hans
      have hst := X.sysWf.stack hans
      have hse := stack_of_live hL
      have hpc' : vm'.pc = st.vm.pc + 1 := hk.2.1
      have G' : Guest ir plan fast sys vm0 vm' { vm := vm' } mt.2 :=
        ⟨G.entry, G.cover, .cont G.reach g1, q1, fun hc => by rw [hk.2.2.1]; exact G.leaf hc,
          ⟨(hst.2.1.trans hse.1).trans G.stack.1, (hst.2.2.trans hse.2).trans G.stack.2⟩, fun hc => by rw [hk.2.2.1]; exact G.back hc,
          by rw [hk.2.2.1]; exact G.rets⟩
      have M := return_moves (X.moved HL' q2) (st := st) (m := m) (m' := mt) (st' := { vm := vm' }) (e := e) (by show ReturnsTo ir plan vm'.pc e; rw [hpc']; exact R)
        (Took.goes (.inl ⟨g1, rfl⟩)) r1 G' (fun _ => rfl) q3 (.none q3 (by show certsAt ir plan vm'.pc = []; rw [hpc']; exact hcert))
      rcases M with ⟨c, st', k', m', a', vmE', w1, w2, w3, w4⟩ | w
      · exact .inl ⟨c, st', k', m', a', vmE', w1, w2, Moved.trans (.inr ⟨HL', rfl⟩) w3, w4⟩
      · exact .inr (Ends.unmoved w)
  | callReg r =>
    have hcr := X.live (runs_of_reach G.entry G.reach) hlt hop'
    rcases callReg_run (sys := sys) (H := H) h hcr.1 X.cfg_eq X.cov.canon.toMachPlanWf.numSlots_eq X.cov.wf (X.stepper hcr) X.abi X.room X.img hlast hop' hcu hlt hcold
      hT hwb hext htx hret hL with ⟨code, vm, g1, g2⟩ | ⟨tgt, htn, g1, g2⟩
    · exact fails_of_exec X g1 (stepPackedIr_slot_not_ok hcold (by rw [hop']; simp) (by rw [hop']; simp) g1) hL g2
    · obtain ⟨k, mt, r1, r2⟩ := of_execReach arch g2 m.1.2
      have G' : Guest ir plan fast sys vm0 vmE (PackedIrState.clearWins (calledVm ir st tgt) (!ir.isLeader tgt)) m.2 :=
        ⟨G.entry, G.cover, .cont G.reach g1, G.side, fun hc => (by rw [X.regCalls hcr.1] at hc; cases hc), G.stack, pushed (.inr ⟨r, hop'⟩), waits⟩
      have run := X64Arch.stepN_oracle_of_machine arch H m.2 r1
      rcases r2 with ⟨hl, r2⟩ | ⟨hl, r2⟩
      · refine Moves.arrive X (m' := (mt, m.2)) (Took.goes (.inl ⟨g1, rfl⟩)) run G' rfl (fun _ => by show (!ir.isLeader tgt) = false; rw [hl]; rfl)
          (.inr ⟨htn, Reach.directView_keeps ir _ hl⟩) ?_
        show LiveIn arch a ir plan vmE (finalAt ir plan (jumpId ir tgt)) _ 0 _
        rw [jumpId, ite_eq_left htn]; exact X64ColdSim.Live.congr (st := { vm := calledVm ir st tgt }) rfl r2
      · refine .inl ⟨1, _, k, (mt, m.2), a, vmE, Took.goes (.inl ⟨g1, rfl⟩), run, .inl rfl, X.abi, G', .mid hcr ?_ ?_⟩
        · show (!ir.isLeader tgt) = true; rw [hl]; rfl
        · rw [hl]; exact r2
  | _ => exact hop.elim

/-- **In front of a slot**, the guest's step is matched: on to the next slot or block, to a branch target, into a
    callee, behind the caller's block, or back to the C caller. -/
theorem slot_moves (X : Setting arch a ir plan fast H) {vm0 vmE : VmState} {i : Nat} {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} (hride : Rides arch a ir plan fast H i) (hi : i < plan.blocks.size)
    {s e : EmitState} {pc cu : Nat} (w0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s)
    (hs : Rest ir plan fast i s pc cu e) (hsE : pc < ((drvInp plan).block i).endPc.toNat)
    (ht : (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e)
    (hd : Strides ir ((drvInp plan).block i).startPc.toNat pc)
    (hb : ((drvInp plan).block i).blockMaxCu.toNat < 2 ^ 31) (G : Guest ir plan fast sys vm0 vmE st m.2)
    (C : Cur arch a ir plan fast vmE (offAt ir plan s) (((drvInp plan).block i).blockMaxCu.toNat - cu) pc st m.1.1)
    (hK : Certified arch a ir plan vmE st m.1.1) :
    Moves arch a ir plan fast H vm0 st m := by
  have h := X.cov.fits
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  obtain ⟨eS, eE, eC⟩ := X.start_eq hi
  have P := placed_block h X.starts hi'
  have wt : Walk (fixedIds ir (drvInp plan)) e
      (hot ir (drvInp plan) (i + 1)).1 := by rw [ht]; unfold blockTail; infer_instance
  have B := X.cov.blocks i hi
  have hBd := X.bounds hi
  rw [eS, eE] at hBd
  have hpc := C.pc
  have hnn : ir.numSlots < 2 ^ 32 := X.cov.wf.numSlots_lt
  have hall : ∀ p, Strides ir ((drvInp plan).block i).startPc.toNat p → p < ((drvInp plan).block i).endPc.toNat →
      (ir.getSlot p).slotStride = (ir.getSlot p).slotSpan := fun p hp hlt =>
    (B.ops p (by rw [eS]; exact hp) (by rw [eE]; exact hlt)).1
  -- behind the block's last operation, when it hands on
  have behind : ∀ {q : Nat}, Strides ir ((drvInp plan).block i).startPc.toNat q → q < ((drvInp plan).block i).endPc.toNat →
      ((drvInp plan).block i).endPc.toNat = q + (ir.getSlot q).slotSpan → Falls (ir.getSlot q) →
      Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) e → Behind ir plan i e := fun hq hqE hend hfalls we => by
    refine ⟨hi', we, ht, falls_not_unconditional ?_⟩
    rw [go_last _ hq hqE (Nat.le_of_eq hend) (fun p hp hle => hall p hp (by omega)) (Nat.lt_succ_self _)]
    exact hfalls
  cases hs with
  | nil => omega
  | @item _ s' _ _ _ pc' cu' _ _ hE hit hr =>
    rcases hride vm0 vmE st m _ _ e _ _ _ _ hit hE w0 hr ht hd G C hK with ⟨c, st', k, m', t1, t2, G', C', hK'⟩ | hm
    · exact item_moves X hi hit w0 hE hr ht hd t1 t2 G' C' hK'
    · exact hm
  | slot hqE hok hlt hr =>
    have hcle := hr.cu_le
    have ws : Walk (fixedIds ir (drvInp plan)) s (slotOut ir (hotPlan (drvInp plan))
      ((drvInp plan).block i).blockMaxCu.toNat false false pc cu s) := inferInstance
    have h1 := (hr.walk (w0.trans ws)).trans wt
    have hmc := SlotOk.meta hok.1
    have hmc1 : 1 ≤ opCuMax (ir.getSlot pc) := hmc.2
    have hfund := C.fund
    have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
    have hL : LiveIn arch a ir plan vmE (offAt ir plan s) st (((drvInp plan).block i).blockMaxCu.toNat - cu) m.1.1 :=
      ⟨C.rel, C.at_, C.inv.mem⟩
    have hT := w0.targets.trans P.targets
    have hwb := (P.good_at w0 (ws.trans h1)).wf
    have hext := P.ext_at (w0.trans ws) h1
    have htk := h1.tasks.trans (hot_tasks_mid ir plan hi')
    have behind : ((drvInp plan).block i).endPc.toNat = pc + (ir.getSlot pc).slotSpan → Falls (ir.getSlot pc) →
        slotOut ir (hotPlan (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat false false pc cu s = e →
        Behind ir plan i e := fun hend hfalls he => behind hd hqE hend hfalls (by rw [← he]; exact w0.trans ws)
    -- a call or a syscall is the last slot of its block
    have last1 : (ir.getSlot pc).isBlockTerminator = true → (ir.getSlot pc).slotStride = 1 → opCuMax (ir.getSlot pc) = 1 →
        slotOut ir (hotPlan (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat false false pc cu s = e ∧
        pc + 1 = ((drvInp plan).block i).endPc.toNat ∧ cu + 1 = ((drvInp plan).block i).blockMaxCu.toNat := fun t1 t2 t3 => by
      have hen := hBd.ends X.heads X.cov.wf.operands hd hqE t1
      have h2 : (ir.getSlot pc).slotSpan = 1 := hmc.1.symm.trans t2
      rw [t2] at hen
      rw [h2, t3] at hr
      obtain ⟨r1, r2, r3⟩ := hr.done (Nat.le_of_eq hen.symm)
      exact ⟨r1, r2, r3⟩
    have trap : ∀ {vm' : VmState}, slotOut ir (hotPlan (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat false false
          st.vm.pc cu s = (s.allocFaultStub st.vm.pc.toUInt32 (refundOf ((drvInp plan).block i).blockMaxCu.toNat cu)
            .invalidCallTarget 0 faultKindUnsupported).1.withCb (fun b => emitJmpFixup b (s.allocFaultStub st.vm.pc.toUInt32
              (refundOf ((drvInp plan).block i).blockMaxCu.toNat cu) .invalidCallTarget 0 faultKindUnsupported).2) →
        stepPackedIr ir sys st = .halt .invalidCallTarget vm' →
        vm'.regs = st.vm.regs ∧ vm'.pc = st.vm.pc ∧ vm'.cu = st.vm.cu - 1 →
        Moves arch a ir plan fast H vm0 st m := fun hout hg hvm => by
      subst hpc
      exact fails_of_exec X hg (by decide) hL (trap_run h hnn X.abi X.room X.img (by omega) hb hout hvm hlt hwb hext
        (h1.tasks.trans (hot_tasks_exit ir plan hi')) hL)
    -- the slots that stay in the activation
    have stays : Local (ir.getSlot pc) → ir.getSlot pc ≠ .empty → Moves arch a ir plan fast H vm0 st m := fun hloc hne => by
      have S := local_step X hi' w0 h1 hok hloc hne hlt hb hcle G.valid G.cacheless C hK
      have G' : ∀ {c : Nat} {st' : PackedIrState}, Took ir sys c st st' → Guest ir plan fast sys vm0 vmE st' m.2 :=
        fun t => G.step hcu (hpc ▸ hlt) C.cold (hpc ▸ hloc) t
      rcases S with ⟨c, st', mt, k, t1, t2, t3, C', hK'⟩ | ⟨c, tgt, st', mt, k, t1, t2, t3, C'⟩ | hh
      · have hd' : Strides ir ((drvInp plan).block i).startPc.toNat (pc + (ir.getSlot pc).slotSpan) := by
          rw [← hmc.1]; exact hd.trans (.step (.refl _))
        by_cases hend : ((drvInp plan).block i).endPc.toNat ≤ pc + (ir.getSlot pc).slotSpan
        · obtain ⟨r1, r2, r3⟩ := hr.done hend
          rw [r1, r2, r3, Nat.sub_self] at C'
          exact behind_moves X (m' := (mt, m.2)) (behind r2.symm t3 r1) t1.goes t2 (G' t1) C'.pc (fun _ => C'.cold)
            ⟨C'.rel, C'.at_, C'.inv.mem⟩ hK'
        · exact .inl ⟨c, st', k, (mt, m.2), a, vmE, t1.goes, t2, .inl rfl, X.abi, G' t1,
            .slot i hi _ e _ _ (w0.trans ws) hr (Nat.lt_of_not_le hend) ht hd' C' hK'⟩
      · rw [jumpId_eq h rfl] at C'
        have hb1 : (ir.getSlot pc).isBlockTerminator = true ∧ tgt ∈ Reach.starts ir pc (ir.getSlot pc) ∧ tgt < ir.numSlots := by
          have hw := X.cov.wf.operands pc hlt
          revert t3 hw
          cases ir.getSlot pc with
          | ja off => intro t3 hw; exact ⟨rfl, by rw [t3]; exact List.mem_cons_self, by rw [t3]; simpa [IrOpView.operandOk, jumpOk] using hw⟩
          | jcc64Imm _ _ off _ => intro t3 hw; exact ⟨rfl, by rw [t3]; exact List.mem_cons_self, by rw [t3]; simp [IrOpView.operandOk, jumpOk] at hw; exact hw.2⟩
          | jcc64Reg _ _ _ off => intro t3 hw; exact ⟨rfl, by rw [t3]; exact List.mem_cons_self, by rw [t3]; simp [IrOpView.operandOk, jumpOk] at hw; exact hw.2⟩
          | jcc32Imm _ _ off _ => intro t3 hw; exact ⟨rfl, by rw [t3]; exact List.mem_cons_self, by rw [t3]; simp [IrOpView.operandOk, jumpOk] at hw; exact hw.2⟩
          | jcc32Reg _ _ _ off => intro t3 hw; exact ⟨rfl, by rw [t3]; exact List.mem_cons_self, by rw [t3]; simp [IrOpView.operandOk, jumpOk] at hw; exact hw.2⟩
          | fusedCmpBranch => intro t3 hw; exact ⟨rfl, by rw [t3]; exact List.mem_cons_self, by rw [t3]; simp [IrOpView.operandOk, jumpOk] at hw; exact hw.1.2⟩
          | _ => intro t3; exact t3.elim
        exact Moves.arrive X (m' := (mt, m.2)) t1.goes t2 (G' t1) C'.pc (fun _ => C'.cold)
          (.inr ⟨hb1.2.2, hBd.lands X.heads hd hqE hb1.1 hb1.2.1 hb1.2.2⟩) ⟨C'.rel, C'.at_, C'.inv.mem⟩
      · obtain ⟨code, vm', mt, k, r1, r2, r3⟩ := runHalt_haltRel h X.abi X.room X.img (hot_tasks_exit ir _ hi') hh
        exact halts_of_run X r1 (fun e => absurd e (stepPackedIr_slot_not_ok C.cold (hpc ▸ hloc.2.2.2) (hpc ▸ hloc.2.1) r1)) hL r2 r3
    -- a call or a syscall
    have hands : Transfers ir (ir.getSlot pc) → Falls (ir.getSlot pc) → Moves arch a ir plan fast H vm0 st m := fun t1 t6 => by
      obtain ⟨t3, t2, -, t4, t5⟩ := t1.stride
      obtain ⟨l1, l2, l3⟩ := last1 t2 t3 t4
      have hL1 := hL
      rw [show ((drvInp plan).block i).blockMaxCu.toNat - cu = 1 by omega] at hL1
      subst hpc
      exact transfer_moves X hi (by rw [eS]; exact hd) (by rw [eE]; exact hqE) t1 l3 hcu C.cold hT hwb hext htk (h1.tasks.trans (hot_tasks_exit ir plan hi')) l1
        (.hot i (behind (by rw [t5]; exact l2.symm) t6 l1) l2) G hL1
    obtain ⟨hok, hcert⟩ := hok
    generalize hop : ir.getSlot pc = op at hok hcert
    cases hok with
    | op hok => exact stays (hop ▸ block_local hok) (by rw [hop]; intro he; rw [he] at hok; cases hok with
        | run h _ => cases h with
          | alu h _ => cases h
          | div h _ => cases h
        | jcc h => cases h)
    | nop c => exact stays (hop ▸ ⟨by simp, by simp, by simp, by simp⟩) (by rw [hop]; simp)
    | window => exact stays (hop ▸ ⟨by simp, by simp, by simp, by simp⟩) (by rw [hop]; simp)
    | bump | addFrame => exact stays (hop ▸ ⟨by simp, by simp, by simp, by simp⟩) (by rw [hop]; simp)
    | regs h => cases h; exact stays (hop ▸ ⟨by simp, by simp, by simp, by simp⟩) (by rw [hop]; simp)
    | empty =>
      refine trap (vm' := { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN })
        (by unfold slotOut; rw [hpc, hop]; rfl) ?_ ⟨rfl, rfl, rfl⟩
      exact (Arm64SliceSim.stepPackedIr_hot hcu (hpc ▸ hlt) C.cold (hpc ▸ hop)).trans rfl
    | call t =>
      by_cases hv : (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty) = true
      · refine trap (vm' := { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN }) ?_ ?_ ⟨rfl, rfl, rfl⟩
        · unfold slotOut; rw [hpc, hop]; unfold emitX64Op; simp only [hv, ↓reduceIte]
        · rw [Arm64SliceSim.stepPackedIr_hot hcu (hpc ▸ hlt) C.cold (hpc ▸ hop)]
          simp only [stepOpView, hv, ↓reduceIte]
      · exact hands (by rw [hop]; exact Bool.eq_false_iff.mpr hv) (by rw [hop]; trivial)
    | syscall hash =>
      exact hands (by rw [hop]; trivial) (by rw [hop]; trivial)
    | exit =>
      subst hpc
      rcases exit_run (sys := sys) (b0 := false) (b1 := false) h X.starts X.cov.wf X.abi X.room X.img (by omega) hb hop G.leaf hcu hlt C.cold hT hwb hext htk
        hL with ⟨g1, g2⟩ | ⟨g0, g1, g2⟩
      · exact halts_of_exec X g1 hL (g2.mono fun _ ht => ⟨ht.1, fun _ => ht.2⟩)
      · obtain ⟨k, mt, r1, r2⟩ := of_execReach arch g2 m.1.2
        have G' : Guest ir plan fast sys vm0 vmE { vm := returnedVm st st.vm.frames.back! } m.2 :=
          ⟨G.entry, G.cover, .cont G.reach g1, G.side, fun hc => by rw [G.leaf hc] at g0; exact absurd g0 (by decide), G.stack,
            fun hc f hf => G.back hc f (pop_mem (show f ∈ st.vm.frames.pop from hf)), fun f hf => G.rets f (pop_mem (show f ∈ st.vm.frames.pop from hf))⟩
        have run := X64Arch.stepN_oracle_of_machine arch H m.2 r1
        rcases r2 with ⟨e', R, r3⟩ | ⟨hcr, r2, r3⟩
        · exact return_moves X (m' := (mt, m.2)) R (Took.goes (.inl ⟨g1, rfl⟩)) run G' (fun _ => rfl) r3 (.none r3 (G.rets _ (back_mem g0)))
        · have hbk := G.back hcr _ (back_mem g0)
          obtain ⟨k', mt', r4, r5⟩ := of_execReach arch (mid_return h (X.stepper hcr) X.abi X.room X.img hcr.1 r2 r3 hbk.1 hbk.2.1) mt.2
          exact left_moves X (m' := (mt', m.2)) (Took.goes (.inl ⟨g1, rfl⟩)) (run.trans (X64Arch.stepN_oracle_of_machine arch H m.2 r4)) G' (fun _ => rfl) hbk.1
            (live_rsp X.abi X.room hL) r5
    | callReg r =>
      exact hands (by rw [hop]; trivial) (by rw [hop]; trivial)

/-! ### In the program's text -/

theorem mid_rsp (hwf : AbiWf a) {vmE : VmState} {st : PackedIrState} {s : State} (h : AtMid arch a ir plan vmE st s) :
    s.cpu.gpr.get rsp ≠ a.callerRsp.add 8 := by
  obtain ⟨-, _, -, -, -, ⟨E, HL, HL', q, st0, rd, S, -, -, -, C⟩, -⟩ := h
  have h1 : s.cpu.gpr.get rsp = a.stackBase.add (q + 16 - 8) := C.regs.rsp
  have h2 := S.place.top
  have hs := hwf.stack_lt
  intro hx
  have e := congrArg BitVec.toNat (h1.symm.trans hx)
  unfold X64Abi.callerRsp at e
  rw [addr_add_toNat _ _ (by omega), addr_add_add, addr_add_toNat _ _ (by omega)] at e
  omega

/-- **One guest step in the program's text**, matched. -/
theorem mid_moves (X : Setting arch a ir plan fast H) (hcr : CallxLive ir plan) {vm0 vmE : VmState} {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} (G : Guest ir plan fast sys vm0 vmE st m.2) (hc : st.coldMidBlock = true)
    (hA : AtMid arch a ir plan vmE st m.1.1) : Moves arch a ir plan fast H vm0 st m := by
  have h := X.cov.fits
  obtain ⟨k, mt, r1, r2⟩ := mid_step_run h hcr X.cfg_eq X.cov.wf (X.cov.mid hcr) X.starts (X.stepper hcr) X.abi X.room X.img (fun _ => X.sysWf.keeps)
    (G.back hcr) hc hA m.1.2
  rw [show ((m.1.1, m.1.2), HostSide.of st.vm) = m by rw [← G.side]] at r1
  have hne := mid_rsp X.abi hA
  -- where the host stands for a guest that went on, in the placement it went on in
  have go : ∀ {b : X64Abi} {H' : HostCallContract ir.version arch.profile (oracleEnv b) sys} (_ : Setting arch b ir plan fast H') {vmE' : VmState}
      {st' : PackedIrState} {m0 : X64Arch.MachineState × HostSide} {k0 : Nat}, stepPackedIr ir sys st = .cont st' → TextStep ir plan st st' →
      Guest ir plan fast sys vm0 vmE' st' mt.2 → StepN (arch.oracleMachine H') k0 m0 mt → m0.1.1.cpu.gpr.get rsp ≠ b.callerRsp.add 8 →
      Lands arch b ir plan vmE' st' mt.1.1 → Moves arch b ir plan fast H' vm0 st m0 := by
    intro b H' X' vmE' st' m0 k0 hs hts G' run hr hl
    rcases hl with hl | hl | ⟨e, R, hld, h0, hl⟩
    · exact .inl ⟨1, st', k0, mt, b, vmE', Took.goes (.inl ⟨hs, rfl⟩), run, .inl rfl, X'.abi, G', .mid hcr (by rw [hts.cold, hl.1.2]; rfl) hl⟩
    · exact left_moves X' (Took.goes (.inl ⟨hs, rfl⟩)) run G' (fun hx => hts.cold.trans (by rw [hx]; rfl)) hts.le hr hl
    · refine return_moves X' R (Took.goes (.inl ⟨hs, rfl⟩)) run G' (fun hlt => by rw [hts.cold, hld hlt]; rfl) hl (.none hl h0)
  revert r2
  cases hs : stepPackedIr ir sys st with
  | halt code vm =>
    intro hh
    refine .inr ⟨code, vm, .now (.now hs), k, mt, ?_, r1, .of_haltRel hh.1, hh.2⟩
    cases r1 with
    | zero => exact absurd hh.1.rsp hne
    | succ _ _ => omega
  | contSpan => exact fun hx => hx.elim
  | haltSpan => exact fun hx => hx.elim
  | cont st' =>
    rintro ⟨hg, hts, hf⟩
    have leaf : plan.hasInternalCalls = false → st'.vm.frames = #[] := fun hx => by rw [X.regCalls hcr.1] at hx; cases hx
    rcases hf with hf | ⟨hash, HL', hans, hwf', hf⟩
    · exact go X hs hts ⟨G.entry, G.cover, .cont G.reach hs, hg, leaf, G.stack, fun _ => hts.back (G.back hcr),
        fun f hf => (hts.back (G.back hcr) f hf).2.2⟩ r1 hne hf
    · have hst := X.sysWf.stack hans
      have hse := mid_stack hA
      have G' : Guest ir plan fast sys vm0 st'.vm st' mt.2 := ⟨G.entry, G.cover, .cont G.reach hs, hg, leaf,
        ⟨(hst.2.1.trans hse.1).trans G.stack.1, (hst.2.2.trans hse.2).trans G.stack.2⟩, fun _ => hts.back (G.back hcr),
        fun f hf => (hts.back (G.back hcr) f hf).2.2⟩
      rcases go (X.moved HL' hwf') hs hts G' r1 hne hf with ⟨c, st'', k', m', a', vmE', w1, w2, w3, w4⟩ | w
      · exact .inl ⟨c, st'', k', m', a', vmE', w1, w2, Moved.trans (.inr ⟨HL', rfl⟩) w3, w4⟩
      · exact .inr (Ends.unmoved w)

/-- Operations of an unrolled loop stay in their activation. -/
theorem loop_local {op : IrOpView} (h : LoopOp op) : Local op := by
  rcases h with h | ⟨_, _, h⟩ <;> cases op <;> first | (cases h; done) | exact ⟨by simp, by simp, by simp, by simp⟩

theorem Guest.path {vm0 vmE : VmState} {st st' : PackedIrState} {g : HostSide} {n : Nat} (G : Guest ir plan fast sys vm0 vmE st g)
    (p : LPath ir sys n st st') : Guest ir plan fast sys vm0 vmE st' g := by
  induction p with
  | refl => exact G
  | step hcu hpc hcold hop t _ _ _ ih => exact ih (G.step hcu hpc hcold (loop_local hop) t)

theorem _root_.Trjitt.Backend.X64BlockRun.LPath.gpath {n : Nat} {st st' : PackedIrState} (p : LPath ir sys n st st') : GPath ir sys n st st' := by
  induction p with
  | refl => exact .refl _
  | step _ _ _ _ t _ _ _ ih => exact .step t ih

theorem _root_.Trjitt.Backend.X64BlockRun.LPath.goes {n : Nat} {st st' : PackedIrState} (p : LPath ir sys n st st') (h0 : 0 < n) :
    ∃ c, Goes ir sys c st st' := by
  cases p with
  | refl => omega
  | step _ _ _ _ t _ _ r => exact ⟨_, _, _, t, r.gpath⟩

theorem _root_.Trjitt.Backend.X64BlockRun.LPath.fated {n : Nat} {st st' : PackedIrState} {code : ExitCode} {vm : VmState}
    (p : LPath ir sys n st st') (h : Fated ir sys code vm st') : Fated ir sys code vm st := by
  induction p with
  | refl => exact h
  | step _ _ _ _ t _ _ _ ih => exact .later t (ih h)

/-- **At the door of an unrolled loop**: up to four rounds later the host is at the door again, or behind the block, or the guest
    halts, out of compute at the start of a round or in the middle of the block it cannot pay for. -/
theorem spin_moves (X : Setting arch a ir plan fast H) (hbroke : ∀ i, i < plan.blocks.size → Broke arch a ir plan fast H i)
    {vm0 vmE : VmState} {i : Nat} {st : PackedIrState} {m : X64Arch.MachineState × HostSide} (G : Guest ir plan fast sys vm0 vmE st m.2)
    (hi : i < plan.blocks.size) (hloop : loopOf ir plan i ≠ none) (hpc : st.vm.pc = plan.blocks[i]!.startPc.toNat) (hcold : st.coldMidBlock = false)
    (hL : LiveIn arch a ir plan vmE (doorAt ir plan i) st 0 m.1.1) : Moves arch a ir plan fast H vm0 st m := by
  have h := X.cov.fits
  obtain ⟨eS, eE, eC⟩ := X.start_eq hi
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  obtain ⟨S, t, j, ⟨hj, hd⟩, B⟩ := X.spin hi hloop
  obtain ⟨n, k, st', mt, p, r, q⟩ := loop_run (H := H) (m := m) h X.starts hi' hj X.image (X.ctx vmE (X.debit_lt hi)) B
    ⟨hpc.trans (congrArg UInt32.toNat eS), hcold, hL.1, hL.2.1, hL.2.2, fun hq => G.framePos X hL hq⟩
  have G' := G.path p
  rcases q with ⟨h0, C⟩ | ⟨h0, C⟩ | ⟨h1, hu, C⟩ | ⟨hop, hc0, hh⟩
  · obtain ⟨c, hg⟩ := p.goes h0
    have hL' : LiveIn arch a ir plan vmE (doorAt ir plan i) st' 0 mt.1 := ⟨C.host.rel, C.host.at_, C.host.inv.mem⟩
    have hp : st'.vm.pc = plan.blocks[i]!.startPc.toNat := C.pc.trans (congrArg UInt32.toNat eS.symm)
    exact .inl ⟨c, st', k, (mt, m.2), a, vmE, hg, r, .inl rfl, X.abi, G', .block i hi hp C.cold hL' (.none hL' (by rw [hp]; exact S.head))⟩
  · obtain ⟨c, hg⟩ := p.goes h0
    have hL' : LiveIn arch a ir plan vmE _ st' 0 mt.1 := ⟨C.host.rel, C.host.at_, C.host.inv.mem⟩
    obtain ⟨w1, -, -⟩ := chain_walk B.chain
    obtain ⟨t1, t2, -⟩ := B.chain.tail_end
    have hp := (ir.getSlot t.pc).slotStride_pos
    have hall : ∀ q, Strides ir ((drvInp plan).block i).startPc.toNat q → q ≤ t.pc → (ir.getSlot q).slotStride = (ir.getSlot q).slotSpan :=
      fun q hq hle => ((X.cov.blocks i hi).ops q (by rw [eS]; exact hq) (by rw [eE]; omega)).1
    refine behind_moves X (m' := (mt, m.2)) ⟨hi', (walk_door ir (drvInp plan) i).trans walk_loopEnd, B.tail, falls_not_unconditional ?_⟩ hg r G' C.pc
      (fun _ => C.cold) hL' (.none hL' (by rw [C.pc, ← eE]; exact S.tail))
    rw [go_last _ w1 (by omega) (by rw [← hall _ w1 (Nat.le_refl _)]; omega) hall (Nat.lt_succ_self _)]
    revert t2
    cases ir.getSlot t.pc <;> first | exact fun _ => trivial | exact fun h => nomatch h
  · rw [← eC] at hu
    exact Moves.path p.gpath (.zero _) (hbroke i hi vm0 vmE st' m (mt, m.2) k (by omega) r G'
      ⟨hi, C.pc.trans (congrArg UInt32.toNat eS.symm), C.cold, G'.valid, G'.cacheless, C.host.inv.frame, j, hj, hd, by rw [eC]; exact C.host.rel, C.host.at_, C.host.inv.mem⟩ hu)
  · obtain ⟨code, vm', mt', k', r1, r2, r3⟩ := runHalt_haltRel h X.abi X.room X.img (hot_tasks_exit ir _ hi') hh
    have hq := loop_local hop
    have run := r.trans r2
    have pos : ∀ {K : Nat} {m' : X64Arch.MachineState × HostSide}, StepN (arch.oracleMachine H) K m m' → HaltRel a code vm' m'.1.1 → 1 ≤ K := by
      intro K m' run hr
      cases run with
      | zero => exact absurd hr (live_not_halted X.abi X.room hL)
      | succ _ _ => omega
    exact .inr ⟨code, vm', p.fated (.now (.now r1)), _, _, pos run r3, run,
      .failed (stepPackedIr_slot_not_ok hc0 hq.2.2.2 hq.2.1 r1) (.of_haltRel r3)⟩

/-- **At a block's door.** -/
theorem block_moves (X : Setting arch a ir plan fast H)
    (hbroke : ∀ i, i < plan.blocks.size → Broke arch a ir plan fast H i)
    (hride : ∀ i, i < plan.blocks.size → Rides arch a ir plan fast H i) {vm0 vmE : VmState} {i : Nat}
    {st : PackedIrState} {m : X64Arch.MachineState × HostSide} (G : Guest ir plan fast sys vm0 vmE st m.2)
    (hi : i < plan.blocks.size) (hpc : st.vm.pc = plan.blocks[i]!.startPc.toNat) (hcold : st.coldMidBlock = false)
    (hL : LiveIn arch a ir plan vmE (doorAt ir plan i) st 0 m.1.1) (hK : Certified arch a ir plan vmE st m.1.1) :
    Moves arch a ir plan fast H vm0 st m := by
  have h := X.cov.fits
  obtain ⟨eS, eE, eC⟩ := X.start_eq hi
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  by_cases hloop : loopOf ir plan i = none
  case neg => exact spin_moves X hbroke G hi hloop hpc hcold hL
  obtain ⟨j, e, ⟨hj, hd⟩, hsl, htail, hse, hb⟩ := X.layout hi hloop
  have wt : Walk (fixedIds ir (drvInp plan)) e
      (hot ir (drvInp plan) (i + 1)).1 := by rw [htail]; unfold blockTail; infer_instance
  obtain ⟨m0, r0, I0, hc, C0⟩ := debit_run (fast := fast) (F := ir.cfg.stackFrameSize) h X.starts hi' hj hb ((hsl.walk inferInstance).trans wt)
    (hpc.trans (congrArg UInt32.toNat eS)) hcold ⟨hL.1, hL.2.1, hL.2.2, fun hq => G.framePos X hL hq⟩
  rcases C0 with ⟨hu, h1, h2⟩ | C0
  · rw [← eC] at hu h1
    exact hbroke i hi vm0 vmE st m (m0, m.2) 2 (by decide) (X64Arch.stepN_oracle_of_machine arch H m.2 r0) G
      ⟨hi, hpc, hcold, G.valid, G.cacheless, fun hq => G.framePos X hL hq, j, hj, hd, h1, h2, I0.mem⟩ hu
  · exact Moves.trans (m1 := (m0, m.2)) (X64Arch.stepN_oracle_of_machine arch H m.2 r0)
      (slot_moves X (hride i hi) hi inferInstance hsl hse htail (.refl _) hb G C0 (hK.calm hc))

/-! ## 7. The C call -/

/-- **From the C caller** to the entry block. -/
theorem start_moves (X : Setting arch a ir plan fast H)
    (hbroke : ∀ i, i < plan.blocks.size → Broke arch a ir plan fast H i)
    (hride : ∀ i, i < plan.blocks.size → Rides arch a ir plan fast H i) {vm : VmState} (he : EntryState ir vm)
    (hF : fast = true → StackOk ir.version ir.cfg vm)
    {m : X64Arch.MachineState × HostSide} (hg : m.2 = .of vm)
    (C : AbiCall arch.profile a (compileX64 ir plan).code ir.version ir.cfg vm m.1.1) :
    Moves arch a ir plan fast H vm { vm := vm } m := by
  have h := X.cov.fits
  have hlt := X.cov.wf.entryLt
  have hl : hotLeader ir ir.entryPc := Reach.directView_keeps ir _ X.cov.wf.entryLead
  obtain ⟨i, hi, hs⟩ := reached_block X.cov.canon X.sysWf.pcWf (.entry he) (by show vm.pc < _; rw [he.pc]; exact hlt)
    (by show hotLeader ir vm.pc; rw [he.pc]; exact hl)
  replace hs : plan.blocks[i]!.startPc.toNat = ir.entryPc := hs.trans he.pc
  have hent : plan.entryPc.toNat = ir.entryPc := X.cov.canon.toMachPlanWf.entryPc_eq
  have hsz : 0 < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; omega
  have eA : entryAt ir plan = finalAt ir plan plan.blocks[i]!.startPc.toNat := by
    rw [entryAt_block h X.starts hsz X.cov.front (by rw [hent]; exact hlt), hent, hs]
  have hin : entryAt ir plan < (compileX64 ir plan).code.size := by
    rw [eA, (X.start_eq hi).1]
    exact (compiled_block h X.starts (by rw [ofPlan_headers_size]; exact hi)).inside
  obtain ⟨k, t, run, hL⟩ := of_execReach arch (compiled_entry_live (ret := RetAt ir plan a.codeBase)
    (thunk := ThunkAt ir plan a.codeBase) h X.cov.entry X.cfg_eq C (fun _ => hin) he.regsWf he.frames) m.1.2
  have G : Guest ir plan fast sys vm vm { vm := vm } m.2 := ⟨he, hF, .refl, hg, fun _ => he.frames, ⟨rfl, rfl⟩,
    fun _ f hf => (by rw [show ({ vm := vm } : PackedIrState).vm.frames = #[] from he.frames] at hf; exact absurd hf (Array.not_mem_empty f)),
    fun f hf => (by rw [show ({ vm := vm } : PackedIrState).vm.frames = #[] from he.frames] at hf; exact absurd hf (Array.not_mem_empty f))⟩
  obtain ⟨k', t', run', hD, hK⟩ := X.to_door (ms := t) hi (he.pc.trans hs.symm) (by rw [← eA]; exact hL)
  exact Moves.trans (m1 := (t', m.2)) ((X64Arch.stepN_oracle_of_machine arch H m.2 run).trans
    (X64Arch.stepN_oracle_of_machine arch H m.2 run')) (block_moves X hbroke hride G hi (he.pc.trans hs.symm) rfl hD hK)

/-- `Broke` in the placement a syscall left. -/
def Brokes (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) {sys : SyscallHandler}
    (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) : Prop :=
  (∀ i, i < plan.blocks.size → Broke arch a ir plan fast H i) ∧
  ∀ L : HostLayout, AbiWf (movedAbi a L) → ∀ i, i < plan.blocks.size → Broke arch (movedAbi a L) ir plan fast (H := H) i

/-- `Rides` in the placement a syscall left. -/
def RidesAll (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) {sys : SyscallHandler}
    (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) : Prop :=
  (∀ i, i < plan.blocks.size → Rides arch a ir plan fast H i) ∧
  ∀ L : HostLayout, AbiWf (movedAbi a L) → ∀ i, i < plan.blocks.size → Rides arch (movedAbi a L) ir plan fast (H := H) i

/-- Every place the host waits at has a match for the guest's next step. -/
theorem here_moves (X : Setting arch a ir plan fast H) (hbroke : Brokes arch a ir plan fast H)
    (hride : RidesAll arch a ir plan fast H) {a' : X64Abi} {vm0 vmE : VmState} {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} (mv : Moved a a') (hwf : AbiWf a') (G : Guest ir plan fast sys vm0 vmE st m.2)
    (h : Here arch a' ir plan fast vmE st m.1.1) : Moves arch a ir plan fast H vm0 st m := by
  have key : ∀ {b : X64Abi} {H' : HostCallContract ir.version arch.profile (oracleEnv b) sys}
      (_ : Setting arch b ir plan fast H') (_ : ∀ i, i < plan.blocks.size → Broke arch b ir plan fast H' i)
      (_ : ∀ i, i < plan.blocks.size → Rides arch b ir plan fast H' i),
      Here arch b ir plan fast vmE st m.1.1 → Moves arch b ir plan fast H' vm0 st m := by
    intro b H' X' hb' hr' h
    cases h with
    | block i lt pc cold live certs => exact block_moves X' hb' hr' G lt pc cold live certs
    | slot i hi s e pc cu w0 hs hlt ht hd C certs =>
      have hb := X'.debit_lt hi
      exact slot_moves X' (hr' i hi) hi w0 hs hlt ht hd hb G C certs
    | mid hcr cold at_ => exact mid_moves X' hcr G cold at_
  rcases mv with rfl | ⟨L, rfl⟩
  · exact key X hbroke.1 hride.1 h
  · rcases key (X.moved L hwf) (hbroke.2 L hwf) (hride.2 L hwf) h with ⟨c, st', k', m', a', vmE', w1, w2, w3, w4⟩ | w
    · exact .inl ⟨c, st', k', m', a', vmE', w1, w2, Moved.trans (.inr ⟨L, rfl⟩) w3, w4⟩
    · exact .inr (Ends.unmoved w)

/-! ## 8. The simulation -/

theorem path_refl {st0 st : PackedIrState} (h : PackedUnitPath packedSemantics ir sys (fun _ => true) st0 st) : st = st0 := by
  cases h with
  | refl => rfl
  | snoc _ h _ => cases h

/-- What a match says about the guest's own step. -/
theorem moves_match (X : Setting arch a ir plan fast H) (hbroke : Brokes arch a ir plan fast H)
    (hride : RidesAll arch a ir plan fast H) {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} (h : At arch a ir plan fast H st m) :
    (∃ c st' k m', Took ir sys c st st' ∧ StepN (arch.oracleMachine H) k m m' ∧ At arch a ir plan fast H st' m') ∨
    ∃ code vm' k m', HaltsAt ir sys code vm' st ∧ 1 ≤ k ∧ StepN (arch.oracleMachine H) k m m' ∧
      ObservedMem a code vm' m'.1.1 := by
  have key : ∀ {vm0 : VmState}, Moves arch a ir plan fast H vm0 st m →
      (∃ c st' k m', Took ir sys c st st' ∧ StepN (arch.oracleMachine H) k m m' ∧ At arch a ir plan fast H st' m') ∨
      ∃ code vm' k m', HaltsAt ir sys code vm' st ∧ 1 ≤ k ∧ StepN (arch.oracleMachine H) k m m' ∧
        ObservedMem a code vm' m'.1.1 := fun {vm0} hm => by
    rcases hm with ⟨c, st', k, m', a', vmE, ⟨st1, n, t, p⟩, w2, w3, w4, w5, w6⟩ | ⟨code, vm, hd, k, t, hk, run, ho⟩
    · exact .inl ⟨c, st1, k, m', t, w2, .run a' vm0 vmE n st' w3 w4 p w5 w6⟩
    · cases hd with
      | now h => exact .inr ⟨_, _, k, t, h, hk, run, ho⟩
      | later h h' => exact .inl ⟨_, _, 0, m, h, .zero _, .ends ⟨code, vm, h', k, t, hk, run, ho⟩⟩
  cases h with
  | start vm hst he hF hg C => subst hst; exact key (start_moves X hbroke.1 hride.1 he hF hg C)
  | ends h => exact key (vm0 := st.vm) (.inr h)
  | run a' vm0 vmE n st' mv hwf p G h =>
    cases p with
    | refl => exact key (here_moves X hbroke hride mv hwf G h)
    | step t p => exact .inl ⟨_, _, 0, m, t, .zero _, .run a' vm0 vmE _ st' mv hwf p G h⟩

/-- **The compiled image simulates a covered program**, from the C call on. `Brokes` is what is left of the
    blocks the guest cannot pay for, `RidesAll` of the window items. -/
def programSim (X : Setting arch a ir plan fast H) (hbroke : Brokes arch a ir plan fast H)
    (hride : RidesAll arch a ir plan fast H) :
    PackedSegmentSimSpec (arch.oracleMachine H) packedSemantics ir sys where
  endsUnit := fun _ => true
  entryRel := At arch a ir plan fast H
  haltRel := fun code vm m => ObservedMem a code vm m.1.1
  step_valid := fun hv => stepPackedIr_preserves_valid ir sys hv
  unit_cont := fun st0 m st st' h _ hp _ hs => by
    have hs : stepPackedIr ir sys st0 = .cont st' := path_refl hp ▸ hs
    rcases moves_match X hbroke hride h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, _, _, hh, -⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩
      · rw [hs] at ht; cases ht; exact ⟨k, m', run, hA⟩
      · rw [hs] at ht; cases ht
    · rcases hh with hh | ⟨_, _, hh⟩ <;> (rw [hs] at hh; cases hh)
  unit_span := fun st0 m st st' d short h _ hp hs => by
    have hs : stepPackedIr ir sys st0 = .contSpan d st' short := path_refl hp ▸ hs
    rcases moves_match X hbroke hride h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, _, _, hh, -⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩
      · rw [hs] at ht; cases ht
      · rw [hs] at ht; cases ht; exact ⟨k, m', run, hA⟩
    · rcases hh with hh | ⟨_, _, hh⟩ <;> (rw [hs] at hh; cases hh)
  unit_halt := fun st0 m st code vm' h _ hp hs => by
    have hs : stepPackedIr ir sys st0 = .halt code vm' := path_refl hp ▸ hs
    rcases moves_match X hbroke hride h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, k, m', hh, hk, run, ho⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩ <;> (rw [hs] at ht; cases ht)
    · rcases hh with hh | ⟨_, _, hh⟩ <;> rw [hs] at hh <;> cases hh; exact ⟨k, m', hk, run, ho⟩
  unit_haltSpan := fun st0 m st d code vm' short h _ hp hs => by
    have hs : stepPackedIr ir sys st0 = .haltSpan d code vm' short := path_refl hp ▸ hs
    rcases moves_match X hbroke hride h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, k, m', hh, hk, run, ho⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩ <;> (rw [hs] at ht; cases ht)
    · rcases hh with hh | ⟨_, _, hh⟩ <;> rw [hs] at hh <;> cases hh; exact ⟨k, m', hk, run, ho⟩

/-- **Whole runs, with the final memory.** A C call of a covered program's image returns with the exit code, meter, halt pc, result and
    final memory of the guest's run, unless the guest's own fuel ran out first. -/
theorem program_run_mem (X : Setting arch a ir plan fast H) (hbroke : Brokes arch a ir plan fast H)
    (hride : RidesAll arch a ir plan fast H) (fuel : Nat)
    {vm vmF : VmState} {code : ExitCode} {m : X64Arch.MachineState × HostSide} (he : EntryState ir vm)
    (hF : fast = true → StackOk ir.version ir.cfg vm) (hg : m.2 = .of vm)
    (C : AbiCall arch.profile a (compileX64 ir plan).code ir.version ir.cfg vm m.1.1)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) :
    (∃ (k : Nat) (m' : X64Arch.MachineState × HostSide), 1 ≤ k ∧ StepN (arch.oracleMachine H) k m m' ∧
      ObservedMem a code vmF m'.1.1) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) :=
  packedSegmentSim_whole_run (programSim X hbroke hride) fuel vm m (At.start vm rfl he hF hg C) hrun

/-- The same without the memory. -/
theorem program_whole_run (X : Setting arch a ir plan fast H) (hbroke : Brokes arch a ir plan fast H)
    (hride : RidesAll arch a ir plan fast H) (fuel : Nat)
    {vm vmF : VmState} {code : ExitCode} {m : X64Arch.MachineState × HostSide} (he : EntryState ir vm)
    (hF : fast = true → StackOk ir.version ir.cfg vm) (hg : m.2 = .of vm)
    (C : AbiCall arch.profile a (compileX64 ir plan).code ir.version ir.cfg vm m.1.1)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) :
    (∃ (k : Nat) (m' : X64Arch.MachineState × HostSide), 1 ≤ k ∧ StepN (arch.oracleMachine H) k m m' ∧
      Observed a code vmF m'.1.1) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) :=
  (program_run_mem X hbroke hride fuel he hF hg C hrun).imp_left fun ⟨k, m', h1, h2, h3⟩ => ⟨k, m', h1, h2, h3.1⟩

/-! ## 9. Blocks the guest cannot pay for -/

/-- **A block of cost one**: the guest is out of compute where it stands. -/
theorem broke_unit (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size)
    (h1 : plan.blocks[i]!.blockMaxCu.toNat = 1) : Broke arch a ir plan fast H i := by
  refine .of_halts fun vmE st m A hu => ?_
  have hle : st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show st.vm.cu.toInt ≤ 0; omega
  obtain ⟨j, hj, eD, hL⟩ := A.live
  obtain ⟨k, t, -, run, hh⟩ := ooc_edge X.cov.fits X.abi X.room X.img hj (by rw [eD]; exact .inl (Nat.le_of_eq h1))
    (by rw [eD]; exact A.pc) (by rw [eD]; show 0 < plan.blocks[i]!.blockMaxCu.toNat; omega) (by rw [eD]; exact hL.between X.abi)
  refine ⟨_, st.vm, .now (.now (stepPackedIr_cu_le_zero ir sys st hle)), k, (t, m.2),
    X64Arch.stepN_oracle_of_machine arch H m.2 run, .failed (by decide) (observed_of_same hh ?_ ?_)⟩ <;> simp [oocVm, hle]

/-- **A pure block**: arithmetic, frame loads and a branch, with no memory access that could trap or be missed.
    `fast` says that frame loads occur; they stay in the frame. -/
theorem broke_pure (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size)
    (hpure : isPureFixedSlotOocBlock ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat = true)
    (hcost : plan.blocks[i]!.blockMaxCu.toNat = plan.blocks[i]!.endPc.toNat - plan.blocks[i]!.startPc.toNat)
    (hinner : ∀ pc, plan.blocks[i]!.startPc.toNat ≤ pc → pc + 1 < plan.blocks[i]!.endPc.toNat → Inner (ir.getSlot pc))
    (hloads : fast = false → ∀ pc, plan.blocks[i]!.startPc.toNat ≤ pc → pc < plan.blocks[i]!.endPc.toNat - 1 →
      ∀ w dst off, ir.getSlot pc ≠ .fastFrameLoad w dst off)
    (hframes : fast = true → Trjitt.Ir.FrameSafe ir) : Broke arch a ir plan fast H i := by
  refine .of_halts fun vmE st m A hu => ?_
  have hpc := A.pc
  have hslots := X.cov.wf.slots_lt
  have hc := X.cov.canon.toMachPlanWf.blocks_cov _ (Array.getElem_mem_toList hi)
  rw [← getElem!_pos _ i hi] at hc
  obtain ⟨j, hj, eD, hL⟩ := A.live
  have hsafe : X64ColdOoc.FrameSafe ir st.vm st.vm.pc (plan.blocks[i]!.endPc.toNat - 1) := by
    cases hq : fast with
    | false => exact .inl (by rw [hpc]; exact hloads hq)
    | true =>
      obtain ⟨-, -, HL, hI⟩ := hL
      exact frameSafe_of_pos (hframes hq) X.cov.wf.noGaps (hI.mapped.flat_vaddr .stack (by decide)) (A.frame hq)
        (by omega)
  obtain ⟨vm, hd, hvp, hvc⟩ := pure_doomed sys hc.2.1 st.vm.cu.toInt.toNat st rfl A.cold (by omega)
    (fun pc h1 h2 => hinner pc (by omega) h2) hsafe
  obtain ⟨k, t, -, run, hh⟩ := ooc_edge X.cov.fits X.abi X.room X.img hj (by rw [eD]; exact .inr hpure) (by rw [eD]; exact hpc)
    (by rw [eD]; show 0 < plan.blocks[i]!.blockMaxCu.toNat; omega) (by rw [eD]; exact hL.between X.abi)
  exact ⟨_, vm, .of_doomed hd, k, (t, m.2), X64Arch.stepN_oracle_of_machine arch H m.2 run, .failed (by decide) (observed_of_same hh hvp hvc)⟩

end Sim

#trjitt_verify_axioms Setting.spin
#trjitt_verify_axioms spin_moves
#trjitt_verify_axioms broke_pure
#trjitt_verify_axioms mid_moves
#trjitt_verify_axioms programSim
#trjitt_verify_axioms program_run_mem
#trjitt_verify_axioms program_whole_run
#trjitt_verify_axioms broke_unit

end Trjitt.Backend.X64ProgramSim
