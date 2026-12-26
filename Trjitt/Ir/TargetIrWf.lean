import Trjitt.AxiomGate
import Trjitt.Ir.FrameOps
import Trjitt.Ir.OperandWf
import Trjitt.Ir.TailsWf
import Trjitt.Backend.OpHeads

/-!
# What a native backend may assume (`Trjitt.Ir.TargetIrWf`)

A backend compiles some guest checks away. `TargetIrWf` states what a program must satisfy for
that to be sound, and `TargetSyscallWf` what a syscall handler must leave alone. Every optimized
verified program satisfies the first and `solanaBuiltinSyscallHandler` the second.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf

/-! ## 1. Programs -/

/-- Slot `q` starts a block or lies behind the last slot. -/
def afterB (ir : PackedIrProg) (q : Nat) : Bool := decide (q = ir.numSlots) || ir.isLeader q

/-- What the instruction `i`, read from the text at slot `pc`, needs of the slots: a call returns to a block start, and a
    branch does not go in front of slot 0. -/
def flowB (ir : PackedIrProg) (pc : Nat) : Insn → Bool
  | .ja d | .jcc64Imm _ _ d _ | .jcc64Reg _ _ _ d | .jcc32Imm _ _ d _ | .jcc32Reg _ _ _ d => decide (0 ≤ (pc : Int) + 1 + d.toInt)
  | .callImm t => decide (t < 2 ^ 32) && afterB ir (pc + 1)
  | .callReg _ | .callSyscall _ => afterB ir (pc + 1)
  | _ => true

/-- Calls and syscalls. They end their block, and control comes back to the slot behind them. -/
def IrOpView.isCall : IrOpView → Bool
  | .callImm _ | .callReg _ | .callSyscall _ => true
  | _ => false

/-- **The text and the block starts fit the slots.** A `callx` may land inside a block. From there the guest runs the
    program's text, and compiled code takes over at the next block start. -/
structure TextWf (ir : PackedIrProg) : Prop where
  /-- Whole operations lead from slot 0 to operations only. -/
  walk  : ∀ pc, pc < ir.numSlots → Backend.Reach.Strides ir 0 pc → ir.getSlot pc ≠ .empty
  /-- A call returns to a block start. -/
  calls : ∀ pc, pc < ir.numSlots → (ir.getSlot pc).isCall = true → afterB ir (pc + 1) = true
  words : ∀ pc, pc < ir.numSlots → (ir.getSlot pc == .empty) = false → ∀ i,
    decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls = .ok i → flowB ir pc i = true
  /-- A program with a syscall in its text has one in its slots. -/
  sys   : ∀ pc, pc < ir.numSlots → (ir.getSlot pc == .empty) = false → ∀ h,
    decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls = .ok (.callSyscall h) →
      ∃ q < ir.numSlots, ∃ h', ir.getSlot q = .callSyscall h'

/-- The programs a backend must compile correctly. -/
structure TargetIrWf (ir : PackedIrProg) : Prop extends PackedIrWf ir where
  /-- Operand shapes are ones the decoder or the optimizer produces. -/
  operands     : OperandWf ir
  /-- A paired access or a pubkey comparison stands in front of the accesses it was fused from. -/
  tails        : TailsWf ir
  /-- No operation caches a window for later ones, and none costs more than one unit a slot. A paired access would read the cached window
      whatever its base. -/
  fits         : ∀ pc, pc < ir.numSlots → (ir.getSlot pc).fits = true
  /-- Unchecked frame accesses stay in the current frame. -/
  frames       : ∀ pc, pc < ir.numSlots → FrameOpOk ir.version ir.cfg (ir.getSlot pc)
  /-- A `callx` may land inside a block, where execution continues from `rawText`. The
      instructions found there have admissible operands too. -/
  rawOps       : (∃ pc r, pc < ir.numSlots ∧ ir.getSlot pc = .callReg r) →
    ∀ q insn, q < ir.numSlots →
      decodeAtWithMode ir.version ir.rawText q ir.version.staticSyscalls = .ok insn →
      (IrOpView.ofInsn insn).operandOk ir.version ir.numSlots q = true
  /-- With a `callx`, the text and the block starts fit the slots. -/
  text         : (∃ pc r, pc < ir.numSlots ∧ ir.getSlot pc = .callReg r) → TextWf ir
  /-- Blocks start at operations: no leader, branch or call leads into the middle of one. A program entered at an
      empty slot, the second one of an `lddw`, is excepted: it traps before anything else runs. -/
  heads        : (ir.getSlot ir.entryPc == .empty) = false → Backend.Reach.HeadsWf ir
  /-- At most 64 MiB of text. Block costs then fit a signed 32-bit immediate. -/
  slots_lt     : ir.numSlots < 2 ^ 23
  /-- Native code addresses the guest stack by plain offset. With frame gaps the semantics packs
      64 frames of a 128-frame address range into the region, so the two lay out the stack
      differently and gapped configurations are outside the contract. -/
  noGaps       : ir.cfg.enableStackFrameGaps = false
  /-- The first frame counts as one, so without it the stack of `maxCallDepth` frames is empty. -/
  callDepth_pos : 0 < ir.cfg.maxCallDepth
  callDepth_lt : ir.cfg.maxCallDepth < 2 ^ 31
  frameSize_lt : ir.cfg.stackFrameSize < 2 ^ 31

theorem TargetIrWf.numSlots_lt {ir : PackedIrProg} (h : TargetIrWf ir) : ir.numSlots < 2 ^ 32 :=
  Nat.lt_trans h.slots_lt (by decide)

/-- The configurations `TargetIrWf` admits. -/
structure TargetConfigWf (cfg : AgaveConfig) : Prop where
  noGaps       : cfg.enableStackFrameGaps = false
  callDepth_pos : 0 < cfg.maxCallDepth
  callDepth_lt : cfg.maxCallDepth < 2 ^ 31
  frameSize_lt : cfg.stackFrameSize < 2 ^ 31

theorem targetConfigWf_forVersion (ver : Version) : TargetConfigWf (.forVersion ver) :=
  ⟨rfl, by simp [AgaveConfig.forVersion], by simp [AgaveConfig.forVersion], by simp [AgaveConfig.forVersion]⟩

/-! ## 2. Syscall handlers -/

/-- Units compiled code can count: never less than none, and far from the end of a signed word. A backend may keep the meter a few units
    off and compare it later than each instruction. -/
abbrev UnitsOk (vm : VmState) : Prop := 0 ≤ vm.cu.toInt ∧ vm.cu.toInt < 2 ^ 62

/-- What compiled code relies on across a syscall. Compiled code caches the frame pointer and the address of the
    rodata region and does not recheck the stack region, so a handler may change none of them. A handler that the units do not
    suffice for halts, and does not go on with fewer than none. -/
structure TargetSyscallWf (sys : SyscallHandler) : Prop where
  pcWf  : SyscallPcWf sys
  fp    : ∀ {hash st st'}, sys hash st = .cont st' → st'.getReg 10 = st.getReg 10
  /-- The host reports the frame pointer of a halt from its own copy. -/
  haltFp : ∀ {hash st code st'}, RegsWf st → sys hash st = .halt code st' → st'.getReg 10 = st.getReg 10
  rodata : ∀ {hash st st'}, RegsWf st → sys hash st = .cont st' → st'.mem.rodata.vaddr = st.mem.rodata.vaddr
  stack : ∀ {hash st st'}, sys hash st = .cont st' →
            st'.mem.stack.vaddr = st.mem.stack.vaddr ∧
            st'.mem.stack.data.size = st.mem.stack.data.size ∧
            st'.mem.stack.writable = st.mem.stack.writable
  units : ∀ {hash st st'}, sys hash st = .cont st' → UnitsOk st → UnitsOk st'

theorem defaultSyscallHandler_targetWf : TargetSyscallWf defaultSyscallHandler :=
  ⟨defaultSyscallHandler_pcWf, (fun h => nomatch h), (fun _ h => by cases h; rfl), (fun _ h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩

/-- The two outcomes agree on kind, exit code, `r0..r10` and the meter. -/
def SameAnswer : StepOutcome → StepOutcome → Prop
  | .cont a, .cont b => (∀ i, i < 11 → a.regs[i]! = b.regs[i]!) ∧ a.cu = b.cu
  | .halt c a, .halt d b => c = d ∧ (∀ i, i < 11 → a.regs[i]! = b.regs[i]!) ∧ a.cu = b.cu
  | _, _ => False

/-- A handler that computes on registers and the meter only: it leaves guest memory and return
    data alone, and its answer depends on nothing but `r0..r10` and the meter. It never halts with
    `.ok`, which the native ABI cannot report from a syscall. Every backend must admit a host for
    each of these, so its host type cannot be empty for handlers that continue. -/
structure RegisterSyscalls (sys : SyscallHandler) : Prop where
  quiet   : ∀ hash vm,
    match sys hash vm with
    | .cont vm' => vm'.mem = vm.mem ∧ vm'.returnData = vm.returnData ∧
        vm'.returnProgramId = vm.returnProgramId
    | .halt code vm' => code ≠ .ok ∧ vm'.mem = vm.mem
  visible : ∀ hash vm1 vm2, (∀ i, i < 11 → vm1.regs[i]! = vm2.regs[i]!) → vm1.cu = vm2.cu →
    SameAnswer (sys hash vm1) (sys hash vm2)

theorem defaultSyscallHandler_registerSyscalls : RegisterSyscalls defaultSyscallHandler :=
  ⟨fun _ _ => ⟨by decide, rfl⟩, fun _ _ _ hr hc => ⟨rfl, hr, hc⟩⟩

#trjitt_verify_axioms targetConfigWf_forVersion
#trjitt_verify_axioms defaultSyscallHandler_targetWf
#trjitt_verify_axioms defaultSyscallHandler_registerSyscalls

end Trjitt.Ir
