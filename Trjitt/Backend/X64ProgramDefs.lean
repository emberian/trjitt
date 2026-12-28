import Trjitt.Backend.X64PlanDefs
import Trjitt.Backend.X64ShortRun
import Trjitt.Backend.X64MeterScan
import Trjitt.Backend.X64CallRegSim
import Trjitt.Backend.PlanFlow
import Trjitt.Backend.X64WholeSim
import Trjitt.Backend.X64ClearWindowsSim
import Trjitt.Backend.X64RegMacro

/-!
# What the simulation of whole programs speaks of

`Covered`: the programs it holds for. `Guest`: what is known of the guest. `Setting`: the facts of one run.

The meter `r15` is the guest's units plus a constant of the place, and the native code looks at it only where the plan has a test. So a block is run by a guest
`st` that can pay for it, and `β` says by how many units it is richer than the guest the image was called with: 0 when that one can pay itself.
`Out` lists the ways a block is left, `Rides` what the host does at a window item of a block, `EdgeLaws` what it does at an edge that runs into the
next block behind its window checks.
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
    EmittedByOpMem (slotFrag fast F) ir env := by
  intro s pc cu hlt h
  generalize hop : ir.getSlot pc = op at h
  cases h with
  | op h =>
    have h1 := sliceOp_block (cu := cu) s hlt hslow (hop ▸ h)
    rw [hop] at h1
    have h2 : emitX64Op ir env.plan s pc op env.paid cu env.win0Spilled env.win1Spilled false none =
        emitX64Op ir env.plan s pc op env.paid cu env.win0Spilled env.win1Spilled false none env.memStart := by
      cases h with
      | run h _ =>
        cases h with
        | alu h _ => cases h <;> rfl
        | div h _ => cases h <;> rfl
        | _ => rfl
      | jcc h => cases h <;> rfl
      | fused | ja => rfl
    exact h1.trans h2
  | regs h => rcases s with ⟨tk, b⟩; cases h; rw [sliceOp_macro hlt hop, hslow]; rfl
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
    (hx : env.xmm = drvXmm ir (drvInp plan)) : EmittedByOpMem (fun _ _ q op => SlotQ ir plan fast q op) ir env := fun s pc cu hlt h =>
  slotFrag_emitted (fast := fast) (F := ir.cfg.stackFrameSize) hslow s pc cu hlt (by show SlotOk _ _ env.xmm _ _; rw [hx]; exact h.1)

theorem slotOut_memStart_eq {ir : PackedIrProg} {plan : MachPlan} {paid : Int} {w0 w1 : Bool} {pc cu : Nat}
    {s : EmitState} {ms : Option Nat} (hnc : ∀ t, ir.getSlot pc ≠ .callImm t) :
    slotOut ir plan paid w0 w1 pc cu s ms = slotOut ir plan paid w0 w1 pc cu s := by
  unfold slotOut
  cases hop : ir.getSlot pc <;> first | exact absurd hop (hnc _) | rfl

/-- Some block starts at `pc`. -/
def IsStart (plan : MachPlan) (pc : Nat) : Prop :=
  ∃ i, i < plan.blocks.size ∧ plan.blocks[i]!.startPc.toNat = pc

/-- **A covered block.** -/
structure BlockOk (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (i : Nat) : Prop where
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
  /-- A block with a prologue in front of its label clears nothing at its label. -/
  pro0   : ∀ i, i < plan.blocks.size → proIdAt ir (drvInp plan) i ≠ none → clearAt ir (drvInp plan) i = 0
  /-- Unchecked frame accesses count on fixed frames. -/
  fixed   : fast = true → Trjitt.Ir.FrameSafe ir
  /-- Programs with fixed frames run in fast-frame mode. -/
  memFast : ir.version.manualStackFrameBump = false → fast = true
  blocks  : ∀ i, i < plan.blocks.size → BlockOk ir plan fast i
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

/-- The joint state in front of a slot, as the slot theorems take it: `d` is what the meter lacks of the guest's units, `c` what the guest can surely pay. -/
abbrev Cur (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (vmE : VmState)
    (off : Nat) (d : Int) (c pc : Nat) (st : PackedIrState) (s : State)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  Cursor ir.version ir.cfg arch.profile.feat (oracleEnv a)
    (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a) fast
    ir.cfg.stackFrameSize (compileX64 ir plan).code off d c pc st s

/-- What is known of the guest: it was entered on `vm0`, and the callback side `g` holds what only a syscall
    touches. `vmE` is the state the placement of guest memory speaks of. Its units may be any. -/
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
    ((drvInp plan).block i).endPc.toNat ((drvInp plan).block i).blockMaxCu.toNat (invertedPc ir plan i).isSome

/-- **The certificates in front of the guest's slot hold**, under the layout of guest memory the invariant is about. -/
def Certified (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (vmE : VmState) (st : PackedIrState) (s : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  ∃ HL, MemInv ir.version ir.cfg arch.profile.feat (oracleEnv a) HL (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase)
    (ThunkAt ir plan a.codeBase)) (entryTop a) st s ∧ AllHold ir.cfg HL (certsAt ir plan st.vm.pc) st s

/-- Where none are claimed. -/
theorem Certified.none {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {vmE : VmState} {st : PackedIrState} {s : State}
    {off : Nat} {n : Int} (hL : LiveIn arch a ir plan vmE off st n s) (h : certsAt ir plan st.vm.pc = []) : Certified arch a ir plan vmE st s := by
  obtain ⟨-, -, HL, hI⟩ := hL
  exact ⟨HL, hI, by rw [h]; exact fun _ hc => absurd hc List.not_mem_nil⟩

/-- Over a host step that moves neither the guest nor a vector register. -/
theorem Certified.calm {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {vmE : VmState} {st : PackedIrState} {s t : State}
    (h : Certified arch a ir plan vmE st s) (hc : Calmly ir.version ir.cfg arch.profile.feat (oracleEnv a) (a.site vmE (x64FrameBias ir plan.cfg)
      (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a) st s st t) : Certified arch a ir plan vmE st t := by
  obtain ⟨HL, hI, hA⟩ := h
  exact ⟨HL, hc.2.2 HL hI, fun c hx => (hA c hx).same (by unfold xmmLo; rw [hc.2.1])⟩

/-- A syscall selected by the actual hot or cold dispatch, under the same
    guards as `stepPackedIr`. Its input has paid for the slot, and its reply
    gives the final state with the guest PC restored. -/
def ExhaustingCall (ir : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState) (vm : VmState) : Prop :=
  ¬ st.vm.cu ≤ 0 ∧ st.vm.pc < ir.numSlots ∧ stepPackedIr ir sys st = .halt .outOfCompute vm ∧
  ∃ hash w,
    (if st.coldMidBlock && !ir.isLeader st.vm.pc then
      (ir.getSlot st.vm.pc == .empty) = false ∧
      decodeAtWithMode ir.version ir.rawText st.vm.pc ir.version.staticSyscalls = .ok (.callSyscall hash)
    else ir.getSlot st.vm.pc = .callSyscall hash) ∧
    sys hash (syscallVm st) = .halt .outOfCompute w ∧ vm = { w with pc := st.vm.pc }

/-- Only continuing guest steps may precede the exhausting call. -/
def CallFrom (ir : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState) (vm : VmState) : Prop :=
  ∃ n last, GPath ir sys n st last ∧ ExhaustingCall ir sys last vm

/-- Caller-visible observations, with a specified reason for any missing
    return-data agreement on exhaustion. -/
def ObservedWith (a : X64Abi) (code : ExitCode) (vm : VmState) (m : X64Arch.MachineState × HostSide)
    (exception : Prop)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  Observed a code vm m.1.1 ∧ (code = .ok → HostReads a vm.mem m.1.1 policy ∧ m.2 = .of vm) ∧
    (code = .outOfCompute → m.2 = .of vm ∨ exception)

/-- The state-only observation forgets the prefix. The exhausting reply
    must still give this very final VM. `Ends` keeps the prefix as well. -/
def ObservedMem (a : X64Abi) (sys : SyscallHandler) (code : ExitCode) (vm : VmState) (m : X64Arch.MachineState × HostSide)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  ObservedWith a code vm m (∃ ir st, ExhaustingCall ir sys st vm) policy

theorem ObservedWith.failed {a : X64Abi} {code : ExitCode} {vm : VmState} {m : X64Arch.MachineState × HostSide}
    {P : Prop} (h : code ≠ .ok) (g : code = .outOfCompute → m.2 = .of vm) (o : Observed a code vm m.1.1) :
    ObservedWith a code vm m P :=
  ⟨o, fun e => absurd e h, fun e => .inl (g e)⟩

theorem ObservedWith.map {a : X64Abi} {code : ExitCode} {vm : VmState} {m : X64Arch.MachineState × HostSide}
    {P Q : Prop} (h : ObservedWith a code vm m P) (f : P → Q) : ObservedWith a code vm m Q :=
  ⟨h.1, h.2.1, fun e => (h.2.2 e).imp_right f⟩

theorem ObservedWith.forget {a : X64Abi} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {code : ExitCode} {vm : VmState} {m : X64Arch.MachineState × HostSide}
    (h : ObservedWith a code vm m (CallFrom ir sys st vm)) : ObservedMem a sys code vm m :=
  h.map fun ⟨_, last, _, call⟩ => ⟨ir, last, call⟩

/-- The guest halts some steps from here, and the host reports that halt to the C caller.
    The exceptional syscall, if any, lies on the path from this guest state. -/
def Ends (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) {sys : SyscallHandler}
    (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) (st : PackedIrState)
    (m : X64Arch.MachineState × HostSide) : Prop :=
  ∃ code vm, Fated ir sys code vm st ∧ ∃ k t, 1 ≤ k ∧ StepN (arch.oracleMachine H) k m t ∧
    ObservedWith a code vm t (CallFrom ir sys st vm)

/-- At least one guest step, the first of which charges `c`. -/
def Goes (ir : PackedIrProg) (sys : SyscallHandler) (c : Nat) (st st' : PackedIrState) : Prop :=
  ∃ st1 n, Took ir sys c st st1 ∧ GPath ir sys n st1 st'

/-! ## 3. The ways out of a block -/

/-- Control may go from block `i` to `tgt` without a call. -/
def Exits (ir : PackedIrProg) (plan : MachPlan) (i tgt : Nat) : Prop :=
  ∃ q, Strides ir ((drvInp plan).block i).startPc.toNat q ∧ q < ((drvInp plan).block i).endPc.toNat ∧
    ((drvInp plan).block i).endPc.toNat = q + (ir.getSlot q).slotSpan ∧
    (endOf (ir.getSlot q) q ((drvInp plan).block i).endPc.toNat = .jump tgt ∨
      ((∃ e, endOf (ir.getSlot q) q ((drvInp plan).block i).endPc.toNat = .cond tgt e) ∧
        ∀ k sp ct ca r0 r1 r2 r3 a0 a1, ir.getSlot q = .macroOp k sp ct ca r0 r1 r2 r3 a0 a1 → sp ≠ 0) ∨
      ∃ t, endOf (ir.getSlot q) q ((drvInp plan).block i).endPc.toNat = .cond t tgt)

/-- **Block `i` is left**, by a guest `st` with `β` units more than the meter stands for. -/
inductive Out (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (E : Nat → VmState → Int → PackedIrState → State → Prop)
    {sys : SyscallHandler} (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) (i : Nat) (vm0 vmE : VmState) (β : Int) (st : PackedIrState)
    (m : X64Arch.MachineState × HostSide) : Prop
  /-- To the label of another block, or behind the last slot. -/
  | goes (tgt n k : Nat) (st' : PackedIrState) (m' : X64Arch.MachineState × HostSide) (pos : 1 ≤ n) (path : PPath ir sys n st st')
      (run : StepN (arch.oracleMachine H) k m m') (G : Guest ir plan fast sys vm0 vmE st' m'.2) (pc : st'.vm.pc = tgt) (cold : st'.coldMidBlock = false)
      (way : Exits ir plan i tgt)
      (live : LiveIn arch a ir plan vmE (finalAt ir plan (jumpId ir tgt)) st'
        ((meterAt ir plan i).paid - ((drvInp plan).block i).blockMaxCu.toNat + β) m'.1.1)
  /-- To the door of the next block, whose certificates hold. -/
  | next (n k : Nat) (st' : PackedIrState) (m' : X64Arch.MachineState × HostSide) (lt : i + 1 < plan.blocks.size) (pos : 1 ≤ n) (path : PPath ir sys n st st')
      (run : StepN (arch.oracleMachine H) k m m') (G : Guest ir plan fast sys vm0 vmE st' m'.2) (pc : st'.vm.pc = plan.blocks[i + 1]!.startPc.toNat)
      (cold : st'.coldMidBlock = false) (way : Exits ir plan i plan.blocks[i + 1]!.startPc.toNat)
      (live : LiveIn arch a ir plan vmE (doorAt ir plan (i + 1)) st'
        ((meterAt ir plan i).paid - ((drvInp plan).block i).blockMaxCu.toNat + β) m'.1.1)
      (certs : Certified arch a ir plan vmE st' m'.1.1)
  /-- Over an edge into the next block. -/
  | edge (n k : Nat) (st' : PackedIrState) (m' : X64Arch.MachineState × HostSide) (lt : i + 1 < plan.blocks.size) (pos : 1 ≤ n) (path : PPath ir sys n st st')
      (run : StepN (arch.oracleMachine H) k m m') (G : Guest ir plan fast sys vm0 vmE st' m'.2) (pc : st'.vm.pc = plan.blocks[i + 1]!.startPc.toNat)
      (cold : st'.coldMidBlock = false) (way : Exits ir plan i plan.blocks[i + 1]!.startPc.toNat) (h : E i vmE β st' m'.1.1)
  /-- The guest traps. The C caller is told so if the meter had the units for it, and otherwise that they ran out. -/
  | halts (n k : Nat) (st' : PackedIrState) (code : ExitCode) (vm vm' : VmState) (m' : X64Arch.MachineState × HostSide) (path : PPath ir sys n st st')
      (P : Plain ir st') (h : HaltsAt ir sys code vm' st') (alike : Alike code vm vm') (bad : code ≠ .ok) (abort : code ≠ .syscallAbort)
      (pos : 1 ≤ k) (run : StepN (arch.oracleMachine H) k m m') (side : m'.2 = m.2) (told : X64ColdSim.Told a β code vm m'.1.1)
  /-- The host refused a store because the units had run out. -/
  | lost (n k : Nat) (st' : PackedIrState) (m' : X64Arch.MachineState × HostSide) (path : PPath ir sys n st st') (P : Plain ir st') (short : Short ir sys β st')
      (pos : 1 ≤ k) (run : StepN (arch.oracleMachine H) k m m') (side : m'.2 = m.2)
      (told : ∃ vm : VmState, HaltRel a .outOfCompute { vm with cu := 0, pc := 0 } m'.1.1)

theorem Exits.of_branch {i q tgt : Nat} (hq : Strides ir ((drvInp plan).block i).startPc.toNat q) (hlt : q < ((drvInp plan).block i).endPc.toNat)
    (he : ((drvInp plan).block i).endPc.toNat = q + (ir.getSlot q).slotSpan) (h : BranchTo q tgt (ir.getSlot q)) : Exits ir plan i tgt := by
  refine ⟨q, hq, hlt, he, ?_⟩
  revert h
  cases ir.getSlot q <;> intro h <;> first | exact h.elim | exact .inl (by rw [h]; rfl) | exact .inr (.inl ⟨⟨_, by rw [h]; rfl⟩, by simp⟩)

/-- An operation that does not end in a call hands on to the slot behind it. -/
theorem endOf_falls {op : IrOpView} {q e : Nat} (h : Falls op) (hc : ∀ t, op ≠ .callImm t) (hr : ∀ r, op ≠ .callReg r) (hs : ∀ x, op ≠ .callSyscall x)
    (he : op ≠ .empty) : endOf op q e = .jump e ∨ ∃ t, endOf op q e = .cond t e := by
  unfold endOf
  split <;> first | exact h.elim | exact absurd rfl (hc _) | exact absurd rfl (hr _) | exact absurd rfl (hs _) | exact .inr ⟨_, rfl⟩ | exact .inl rfl | skip
  all_goals first | exact absurd rfl he | (cases h)

theorem Exits.of_end {i q : Nat} (hq : Strides ir ((drvInp plan).block i).startPc.toNat q) (hlt : q < ((drvInp plan).block i).endPc.toNat)
    (he : ((drvInp plan).block i).endPc.toNat = q + (ir.getSlot q).slotSpan)
    (h : endOf (ir.getSlot q) q ((drvInp plan).block i).endPc.toNat = .jump ((drvInp plan).block i).endPc.toNat ∨
      ∃ t, endOf (ir.getSlot q) q ((drvInp plan).block i).endPc.toNat = .cond t ((drvInp plan).block i).endPc.toNat) :
    Exits ir plan i ((drvInp plan).block i).endPc.toNat := ⟨q, hq, hlt, he, h.imp_right .inr⟩

theorem PPath.trans {n n' : Nat} {st st' st'' : PackedIrState} (h : PPath ir sys n st st') (h' : PPath ir sys n' st' st'') : PPath ir sys (n' + n) st st'' := by
  induction h with
  | refl => exact h'
  | step P l t _ ih => rw [← Nat.add_assoc]; exact .step P l t (ih h')

variable {E : Nat → VmState → Int → PackedIrState → State → Prop}

/-- The way out, seen from further in front. -/
theorem Out.before {i n k : Nat} {vm0 vmE : VmState} {β : Int} {st st1 : PackedIrState} {m m1 : X64Arch.MachineState × HostSide}
    (p : PPath ir sys n st st1) (r : StepN (arch.oracleMachine H) k m m1) (hs : m1.2 = m.2) (h : Out arch a ir plan fast E H i vm0 vmE β st1 m1) :
    Out arch a ir plan fast E H i vm0 vmE β st m := by
  cases h with
  | goes tgt n' k' st' m' pos path run G pc cold way live => exact .goes tgt _ _ st' m' (by omega) (p.trans path) (r.trans run) G pc cold way live
  | next n' k' st' m' lt pos path run G pc cold way live certs => exact .next _ _ st' m' lt (by omega) (p.trans path) (r.trans run) G pc cold way live certs
  | edge n' k' st' m' lt pos path run G pc cold way h => exact .edge _ _ st' m' lt (by omega) (p.trans path) (r.trans run) G pc cold way h
  | halts n' k' st' code vm vm' m' path P h alike bad abort pos run side told =>
    exact .halts _ _ st' code vm vm' m' (p.trans path) P h alike bad abort (by omega) (r.trans run) (side.trans hs) told
  | lost n' k' st' m' path P short pos run side told => exact .lost _ _ st' m' (p.trans path) P short (by omega) (r.trans run) (side.trans hs) told

/-- What is known of a guest does not speak of its units. -/
theorem Guest.recu {vm0 vmE : VmState} {st : PackedIrState} {g : HostSide} (G : Guest ir plan fast sys vm0 vmE st g) (c : Int64) :
    Guest ir plan fast sys vm0 vmE (st.atCu c) g :=
  ⟨G.entry, G.cover, .units c G.reach, G.side, G.leaf, G.stack, G.back, G.rets⟩

/-- A state between slots is not back in the C caller. -/
theorem live_not_halted (hwf : AbiWf a) (hroom : StackRoom a ir.cfg) {vmE vm : VmState} {off : Nat} {n : Int} {st : PackedIrState}
    {code : ExitCode} {s : State} (h : LiveIn arch a ir plan vmE off st n s) : ¬ HaltRel a code vm s := by
  intro hh
  obtain ⟨p, h1, h2, -⟩ := (h.between hwf).sp hroom
  have h3 := hh.rsp
  rw [h1] at h3
  have hs := hwf.stack_lt
  have e := congrArg BitVec.toNat h3
  unfold X64Abi.callerRsp at e
  rw [addr_add_toNat _ _ (by omega), addr_add_add, addr_add_toNat _ _ (by omega)] at e
  omega

/-- **A run from between slots to the C caller takes a step.** -/
theorem live_steps (hwf : AbiWf a) (hroom : StackRoom a ir.cfg) {vmE vm : VmState} {off k : Nat} {n : Int} {st : PackedIrState} {code : ExitCode}
    {m m' : X64Arch.MachineState × HostSide} (h : LiveIn arch a ir plan vmE off st n m.1.1) (r : StepN (arch.oracleMachine H) k m m')
    (hh : HaltRel a code vm m'.1.1) : 1 ≤ k := by
  cases r with
  | zero => exact absurd hh (live_not_halted hwf hroom h)
  | succ _ _ => omega

/-- The meter stays far inside 64 bits while the guest pays what is left of its block. -/
abbrev Roomy (β : Int) (left : Nat) (st : PackedIrState) : Prop :=
  -2 ^ 62 < st.vm.cu.toInt - β - left ∧ st.vm.cu.toInt - β < 2 ^ 62 ∧ st.vm.cu.toInt < 2 ^ 62

/-- **What the host does at a window item of block `i`**: it is behind the item with the guest behind the item's operations, or the block is left. -/
def Rides (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (E : Nat → VmState → Int → PackedIrState → State → Prop)
    {sys : SyscallHandler} (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) (i : Nat) : Prop :=
  ∀ (vm0 vmE : VmState) (st : PackedIrState) (m : X64Arch.MachineState × HostSide) (s s' e : EmitState) (pc cu pc' cu' : Nat) (β : Int),
    WinItem ir plan i fast s pc cu s' pc' cu' → pc' ≤ ((drvInp plan).block i).endPc.toNat →
    Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s → Rest ir plan fast i s' pc' cu' e →
    (hot ir (drvInp plan) (i + 1)).1 = blockFinish ir plan i e → Strides ir ((drvInp plan).block i).startPc.toNat pc →
    Guest ir plan fast sys vm0 vmE st m.2 → Roomy β (((drvInp plan).block i).blockMaxCu.toNat - cu) st →
    Cur arch a ir plan fast vmE (offAt ir plan s) ((meterAt ir plan i).paid - cu + β) (((drvInp plan).block i).blockMaxCu.toNat - cu) pc st m.1.1 →
    Certified arch a ir plan vmE st m.1.1 →
    (∃ (n : Nat) (st' : PackedIrState) (k : Nat) (m' : X64Arch.MachineState × HostSide), 1 ≤ n ∧ PPath ir sys n st st' ∧
      StepN (arch.oracleMachine H) k m m' ∧ Guest ir plan fast sys vm0 vmE st' m'.2 ∧
      Cur arch a ir plan fast vmE (offAt ir plan s') ((meterAt ir plan i).paid - cu' + β) (((drvInp plan).block i).blockMaxCu.toNat - cu') pc' st' m'.1.1 ∧
      Certified arch a ir plan vmE st' m'.1.1 ∧
      (X64MemCall.ValsHold ir ((drvInp plan).block i).startPc.toNat pc st.vm →
        X64MemCall.ValsHold ir ((drvInp plan).block i).startPc.toNat pc' st'.vm)) ∨
    Out arch a ir plan fast E H i vm0 vmE β st m

/-- **In front of what is left of block `i`**: a slot, a window item, or the block's end behind an operation that hands on. -/
def Inside (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (i : Nat) (vmE : VmState) (β : Int) (st : PackedIrState)
    (s : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  ∃ (es e : EmitState) (pc cu : Nat), Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) es ∧ Rest ir plan fast i es pc cu e ∧
    pc ≤ ((drvInp plan).block i).endPc.toNat ∧ (hot ir (drvInp plan) (i + 1)).1 = blockFinish ir plan i e ∧
    Strides ir ((drvInp plan).block i).startPc.toNat pc ∧
    Cur arch a ir plan fast vmE (offAt ir plan es) ((meterAt ir plan i).paid - cu + β) (((drvInp plan).block i).blockMaxCu.toNat - cu) pc st s ∧
    Certified arch a ir plan vmE st s ∧ X64MemCall.ValsHold ir ((drvInp plan).block i).startPc.toNat pc st.vm ∧
    (pc = ((drvInp plan).block i).endPc.toNat → ∃ q, Strides ir ((drvInp plan).block i).startPc.toNat q ∧ q < pc ∧
      pc = q + (ir.getSlot q).slotSpan ∧ Falls (ir.getSlot q) ∧ (endOf (ir.getSlot q) q pc = .jump pc ∨ ∃ t, endOf (ir.getSlot q) q pc = .cond t pc))

/-- **What an edge out of block `i` into block `i + 1` has to do.** -/
structure EdgeLaws (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (E : Nat → VmState → Int → PackedIrState → State → Prop)
    {sys : SyscallHandler} (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) : Prop where
  /-- It speaks of the meter alone, not of the units the guest is richer by. -/
  rebase : ∀ {i vmE β st s} (c : Int64) (γ : Int), E i vmE β st s → st.vm.cu.toInt - β = c.toInt - γ → E i vmE γ (st.atCu c) s
  /-- The host stands between two slots there. -/
  live   : ∀ {i vmE β st s}, E i vmE β st s → ∃ off d, LiveIn arch a ir plan vmE off st d s
  /-- The meter's part at the head of block `i + 1` sends a guest away that surely runs out there. Any other goes on inside the block, or is through with it. -/
  opens  : ∀ {i vm0 vmE β st} {m : X64Arch.MachineState × HostSide}, i + 1 < plan.blocks.size → E i vmE β st m.1.1 → st.coldMidBlock = false →
    st.vm.pc = plan.blocks[i + 1]!.startPc.toNat → Guest ir plan fast sys vm0 vmE st m.2 → Roomy β ((drvInp plan).block (i + 1)).blockMaxCu.toNat st →
    (((drvInp plan).block (i + 1)).blockMaxCu.toNat : Int) ≤ st.vm.cu.toInt →
    if (meterAt ir plan (i + 1)).test = true ∧ st.vm.cu.toInt - β < (meterAt ir plan (i + 1)).paid ∧ st.vm.cu.toInt - β < ((meterAt ir plan (i + 1)).sure : Int)
    then ∃ k m', StepN (arch.oracleMachine H) k m m' ∧ m'.2 = m.2 ∧
        LiveIn arch a ir plan vmE (finalAt ir plan (ir.numSlots + 5)) st ((meterAt ir plan (i + 1)).paid + β) m'.1.1
    else (∃ n st' k m', 1 ≤ n ∧ PPath ir sys n st st' ∧ StepN (arch.oracleMachine H) k m m' ∧ Guest ir plan fast sys vm0 vmE st' m'.2 ∧
        Inside arch a ir plan fast (i + 1) vmE β st' m'.1.1) ∨
      Out arch a ir plan fast E H (i + 1) vm0 vmE β st m

/-! ## 4. The program and its blocks -/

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
  mem    : a.answers = true → AnswersMem sys ir.cfg
  /-- A system call that goes on keeps the units in range. -/
  units  : ∀ {hash vm vm'}, sys hash vm = .cont vm' → UnitsOk vm → UnitsOk vm'

/-- The same program in the placement a syscall left. -/
theorem Setting.moved (X : Setting arch a ir plan fast H) (L : HostLayout) (h : AbiWf (movedAbi a L)) :
    Setting arch (movedAbi a L) ir plan fast (H := H) :=
  ⟨X.cov, X.serves, X.sysWf, h, X.room, X.img, X.mem, X.units⟩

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
theorem Setting.live (X : Setting arch a ir plan fast H) {st : PackedIrState} (run : Reach.Nearly ir sys st) (hpc : st.vm.pc < ir.numSlots)
    {r : Sbpf.Reg} (h : ir.getSlot st.vm.pc = .callReg r) : CallxLive ir plan :=
  ⟨X.callReg hpc h, run.callReg X.sysWf.pcWf hpc h _⟩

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
    (by
      have hf := fixedIds_lt X.cov.fits
      have hk := skip_fault ir (drvInp plan)
      exact Nat.le_trans (Nat.le_trans (r_overrun ir _ hf hk).tab.size (r_tested ir _ hf hk).tab.size) (r_oocPure ir _ hf hk).tab.size)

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

/-- What a block costs, in both numberings. -/
theorem Setting.cost_eq (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) :
    blockCuSum ir ((drvInp plan).block i).startPc.toNat ((drvInp plan).block i).endPc.toNat = ((drvInp plan).block i).blockMaxCu.toNat ∧
    0 < ((drvInp plan).block i).blockMaxCu.toNat ∧ ((drvInp plan).block i).blockMaxCu.toNat ≤ 2 ^ 27 := by
  obtain ⟨eS, eE, eC⟩ := X.start_eq hi
  rw [← eS, ← eE, ← eC]
  have hc := X.cov.canon.toMachPlanWf.blocks_cov _ (Array.getElem_mem_toList hi)
  rw [← getElem!_pos _ i hi] at hc
  have hn := X.cov.wf.slots_lt
  have hw := X.cov.wf.operands
  obtain ⟨cfgS, -, rfl⟩ := X.plan_eq
  obtain ⟨c1, c2⟩ := buildMachPlan_blockMaxCu_eq ir cfgS _ (Array.getElem_mem_toList hi)
  rw [← getElem!_pos _ i hi] at c1 c2
  rw [c2] at c1
  have hle := blockCuSum_le_16 ir (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat fun pc c _ h2 h => by
    have h' := hw pc (by omega)
    rw [h] at h'
    have : c.toNat ≤ 1 := by simpa [IrOpView.operandOk] using h'
    omega
  have hcost : (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat = blockCuSum ir
      (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat := by
    rw [c1]; exact toUInt32_toNat_of_lt (by omega)
  refine ⟨hcost.symm, ?_, by omega⟩
  rw [hcost, blockCuSum_of_lt ir hc.1]
  have := maxCu_pos (ir.getSlot (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat)
  omega

/-- What block `i` emits behind its head. -/
theorem Setting.layout (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) :
    ∃ e : EmitState, Rest ir plan fast i (headSt ir plan i) ((drvInp plan).block i).startPc.toNat 0 e ∧
      (hot ir (drvInp plan) (i + 1)).1 = blockFinish ir plan i e ∧
      ((drvInp plan).block i).startPc.toNat < ((drvInp plan).block i).endPc.toNat := by
  have B := X.cov.blocks i hi
  have hcv := X.cov.canon.toMachPlanWf.blocks_cov _ (Array.getElem_mem_toList hi)
  rw [← getElem!_pos _ i hi] at hcv
  obtain ⟨eS, eE, eC⟩ := X.start_eq hi
  rcases B.body with ⟨hp, hslots⟩ | ⟨hp, hl⟩
  · have S := (X.bounds hi).strides X.heads X.cov.wf.operands
    rw [eS, eE] at S hslots
    obtain ⟨e, h1, h2⟩ := plain_chain (by rw [← eE]; exact hcv.2.1) (fun _ => slotQ_emitted rfl rfl) (fun _ _ h => SlotOk.meta h.1) hp S
      (X.cost_eq hi).1 hslots
    exact ⟨e, h1, h2, by rw [← eS, ← eE]; exact hcv.1⟩
  · obtain ⟨h1, h2⟩ := block_chain (by rw [← eE]; exact hcv.2.1)
      (fun _ => slotQ_emitted rfl rfl) (fun _ _ h => SlotOk.meta h.1) hp hl
    exact ⟨_, h1, h2, by rw [← eS, ← eE]; exact hcv.1⟩

#trjitt_verify_axioms Setting.layout

/-- What follows the door of a block. -/
theorem Setting.behind_door (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) :
    After ir plan i (doorSt ir (drvInp plan) i) := by
  obtain ⟨e, h1, h2, -⟩ := X.layout hi
  have A := after_of_rest h1 inferInstance h2
  exact ⟨(inferInstance : Leaves (bodyIds ir plan i) _ (headSt ir plan i)).trans A.leaves, (inferInstance : Tidy _ (headSt ir plan i)).trans A.tidy,
    (inferInstance : Flags _ (headSt ir plan i)).trans A.flags, (inferInstance : Walk _ _ (headSt ir plan i)).trans A.walk⟩

/-- The meter's plan is right. -/
theorem Setting.meter (X : Setting arch a ir plan fast H) :
    MeterOk ir (drvInp plan).headers (drvHasPro ir (drvInp plan)) (drvMeter ir (drvInp plan)) := by
  refine checked_ok ir _ _ fun i hi => ?_
  rw [ofPlan_headers_size] at hi
  have h := (X.cost_eq hi).2.1
  rw [ofPlan_header _ _ hi]
  rw [← (X.start_eq hi).2.2] at h
  exact h

/-- Block `i` in the plan of the meter. -/
theorem header_eq {i : Nat} (hi : i < plan.blocks.size) : ((drvInp plan).headers[i]!).startPc = ((drvInp plan).block i).startPc ∧
    ((drvInp plan).headers[i]!).endPc = ((drvInp plan).block i).endPc ∧ ((drvInp plan).headers[i]!).blockMaxCu = ((drvInp plan).block i).blockMaxCu := by
  rw [ofPlan_header _ _ hi, ofPlan_block _ _ hi]; exact ⟨rfl, rfl, rfl⟩

theorem Setting.strides (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) :
    Strides ir ((drvInp plan).block i).startPc.toNat ((drvInp plan).block i).endPc.toNat ∧
    ∀ q, Strides ir ((drvInp plan).block i).startPc.toNat q → q < ((drvInp plan).block i).endPc.toNat → (ir.getSlot q).slotStride = (ir.getSlot q).slotSpan := by
  obtain ⟨eS, eE, -⟩ := X.start_eq hi
  have S := (X.bounds hi).strides X.heads X.cov.wf.operands
  rw [eS, eE] at S
  exact ⟨S, fun p hp hlt => ((X.cov.blocks i hi).ops p (by rw [eS]; exact hp) (by rw [eE]; exact hlt)).1⟩

/-- The numbers of the meter are small. -/
theorem Setting.small (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) : X64BlockRun.MeterSmall (meterAt ir plan i) := by
  have B := X.meter.block i (by rw [ofPlan_headers_size]; exact hi)
  obtain ⟨h1, h2, h3⟩ := header_eq (plan := plan) hi
  obtain ⟨c1, c2, c3⟩ := X.cost_eq hi
  refine meterSmall_of B (by rw [h3]; exact c3) ?_
  rw [B.sure_eq, h3]
  unfold scanOf
  rw [h1, h2, ← c1]
  have := scan_sure_le (ir := ir) (endPc := ((drvInp plan).block i).endPc.toNat) (((drvInp plan).block i).endPc.toNat - ((drvInp plan).block i).startPc.toNat + 1)
    ((drvInp plan).block i).startPc.toNat 0 (X.strides hi).2
  obtain ⟨-, -, -, h4⟩ := X.layout hi
  omega

theorem Setting.ctx (X : Setting arch a ir plan fast H) (vmE : VmState) {i : Nat} (hi : i < plan.blocks.size) :
    BlockCtx ir.version ir (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase))
      (drvTargets ir (drvInp plan)) (meterAt ir plan i).paid where
  wf := X.cov.wf.operands
  gaps := X.cov.wf.noGaps
  ver := rfl
  bias := rfl
  le := x64FrameBias_bound _ _
  paid := by
    obtain ⟨h1, h2, -⟩ := X.small hi
    show ((meterAt ir plan i).charge - (meterAt ir plan i).phi).natAbs < 2 ^ 29
    omega

/-- **A slot whose operation halts**, as a way out of its block. -/
theorem Setting.out_of_halt (X : Setting arch a ir plan fast H) {i off : Nat} {vm0 vmE : VmState} {β d : Int} {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} {T : EmitState} (hT : TasksLe T (sExit ir (drvInp plan))) (P : Plain ir st) (hx : ir.getSlot st.vm.pc ≠ .exit)
    (hcu : 1 ≤ st.vm.cu.toInt) (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62)
    (hL : LiveIn arch a ir plan vmE off st d m.1.1)
    (hh : RunHalt arch H ir.cfg (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a) T
      (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable ir β st m.1 m.2) :
    Out arch a ir plan fast E H i vm0 vmE β st m := by
  obtain ⟨code, vm', mt, k, h1, h2, h3⟩ := runHalt_haltRel X.cov.fits X.abi X.room X.img hT hcu hv hh
  obtain ⟨code1, vm1, -, -, -, -, h4, -, ⟨-, -, hab⟩, -, ⟨r1, r2, r3⟩, -⟩ := hh
  rw [h1] at h4
  cases h4
  have e : vm'.cu.toInt = st.vm.cu.toInt - 1 := by rw [r3, pred_toInt hcu]
  have t : X64ColdSim.Told a β code vm' mt.1 := by
    unfold X64ColdSim.Told
    rw [e]
    split at h3 <;> rename_i hs
    · rw [ite_eq_left hs]; exact h3
    · rw [ite_eq_right hs]; exact haltRel_of_regs h3 r1 rfl rfl
  refine .halts 0 k st code vm' vm' (mt, m.2) (.refl _) P (.now h1) ⟨rfl, rfl, fun _ => rfl⟩ (stepPackedIr_slot_not_ok P.cold hx (fun x => P.quiet x) h1) hab ?_ h2 rfl t
  split at h3 <;> exact live_steps X.abi X.room hL h2 h3

/-- **A slot whose store the host refused**, as a way out of its block. -/
theorem Setting.out_of_lost (X : Setting arch a ir plan fast H) {i off : Nat} {vm0 vmE : VmState} {β d : Int} {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} {T : EmitState} (hT : TasksLe T (sExit ir (drvInp plan))) (P : Plain ir st)
    (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62) (hL : LiveIn arch a ir plan vmE off st d m.1.1)
    (hh : RunLost arch H ir.cfg (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a) T
      (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable ir β st m.1 m.2) :
    Out arch a ir plan fast E H i vm0 vmE β st m := by
  obtain ⟨h1, mt, k, h2, h3⟩ := runLost_haltRel X.cov.fits X.abi X.room X.img hT hv hh
  exact (.lost 0 k st (mt, m.2) (.refl _) P (.inl h1) (live_steps X.abi X.room hL h2 h3) h2 rfl ⟨_, h3⟩)

/-! ## 5. A local step of the guest -/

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

theorem PackedReach.gpath {st0 st st' : PackedIrState} {n : Nat} (h : PackedReach ir sys st0 st)
    (p : GPath ir sys n st st') : PackedReach ir sys st0 st' := by
  induction p with
  | refl => exact h
  | step t _ ih => exact ih (PackedReach.took h t)

theorem nearly_of_reach {vm : VmState} {st : PackedIrState} (he : EntryState ir vm)
    (h : PackedReach ir sys { vm := vm } st) : Reach.Nearly ir sys st := by
  induction h with
  | refl => exact .entry he
  | cont _ hs ih => exact .next ih hs
  | contSpan _ hs ih => exact .span ih hs
  | units c _ ih => exact .units c ih

/-- The window cache of a reached state is right. -/
theorem Guest.valid {vm0 vmE : VmState} {st : PackedIrState} {g : HostSide} (G : Guest ir plan fast sys vm0 vmE st g) :
    PackedIrStateValid st := by
  have h := G.reach
  clear G
  induction h with
  | refl => exact packedIrStateValid_init vm0
  | cont _ hs ih => exact (stepPackedIr_preserves_valid ir sys ih).1 hs
  | contSpan _ hs ih => exact ((stepPackedIr_preserves_valid ir sys ih).2.1 _ _ hs).1
  | units c _ ih => exact ih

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
    {off : Nat} {n : Int} {s : State} (G : Guest ir plan fast sys vm0 vmE st g) (hL : LiveIn arch a ir plan vmE off st n s)
    (hq : fast = true) : FramePos ir.cfg.stackFrameSize st :=
  framePos_of_live (X.cov.fixed hq) X.sysWf G.entry (G.cover hq).writable (G.cover hq).covers G.reach G.stack hL

/-- The stack region is where the placement has it. -/
theorem stack_of_live {vmE : VmState} {st : PackedIrState} {off : Nat} {n : Int} {s : State}
    (hL : LiveIn arch a ir plan vmE off st n s) :
    st.vm.mem.stack.data.size = vmE.mem.stack.data.size ∧ st.vm.mem.stack.writable = vmE.mem.stack.writable := by
  obtain ⟨-, -, HL, hI⟩ := hL
  obtain ⟨_, _, _, g4, g5, _⟩ := hI.inv.gmem
  exact ⟨g4, g5⟩

end Sim

end Trjitt.Backend.X64ProgramSim
