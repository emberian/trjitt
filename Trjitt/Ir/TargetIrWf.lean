import Trjitt.AxiomGate
import Trjitt.Ir.FrameOps
import Trjitt.Ir.OperandWf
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

/-- The programs a backend must compile correctly. -/
structure TargetIrWf (ir : PackedIrProg) : Prop extends PackedIrWf ir where
  /-- Operand shapes are ones the decoder or the optimizer produces. -/
  operands     : OperandWf ir
  /-- Unchecked frame accesses stay in the current frame. -/
  frames       : ∀ pc, pc < ir.numSlots → FrameOpOk ir.version ir.cfg (ir.getSlot pc)
  /-- A `callx` may land inside a block, where execution continues from `rawText`. The
      instructions found there have admissible operands too. -/
  rawOps       : (∃ pc r, pc < ir.numSlots ∧ ir.getSlot pc = .callReg r) →
    ∀ q insn, q < ir.numSlots →
      decodeAtWithMode ir.version ir.rawText q ir.version.staticSyscalls = .ok insn →
      (IrOpView.ofInsn insn).operandOk ir.version ir.numSlots q = true
  /-- Blocks start at operations: no leader, branch or call leads into the middle of one. A program entered at an
      empty slot, the second one of an `lddw`, is excepted: it traps before anything else runs. -/
  heads        : (ir.getSlot ir.entryPc == .empty) = false → Backend.Reach.HeadsWf ir
  /-- At most 64 MiB of text. Block costs then fit a signed 32-bit immediate. -/
  slots_lt     : ir.numSlots < 2 ^ 23
  /-- Native code addresses the guest stack by plain offset. With frame gaps the semantics packs
      64 frames of a 128-frame address range into the region, so the two lay out the stack
      differently and gapped configurations are outside the contract. -/
  noGaps       : ir.cfg.enableStackFrameGaps = false
  callDepth_lt : ir.cfg.maxCallDepth < 2 ^ 31
  frameSize_lt : ir.cfg.stackFrameSize < 2 ^ 31

theorem TargetIrWf.numSlots_lt {ir : PackedIrProg} (h : TargetIrWf ir) : ir.numSlots < 2 ^ 32 :=
  Nat.lt_trans h.slots_lt (by decide)

/-- The configurations `TargetIrWf` admits. -/
structure TargetConfigWf (cfg : AgaveConfig) : Prop where
  noGaps       : cfg.enableStackFrameGaps = false
  callDepth_lt : cfg.maxCallDepth < 2 ^ 31
  frameSize_lt : cfg.stackFrameSize < 2 ^ 31

theorem targetConfigWf_forVersion (ver : Version) : TargetConfigWf (.forVersion ver) :=
  ⟨rfl, by simp [AgaveConfig.forVersion], by simp [AgaveConfig.forVersion]⟩

/-! ## 2. Syscall handlers -/

/-- What compiled code relies on across a syscall that continues. Compiled code caches the frame
    pointer and does not recheck the stack region, so a handler may change neither. -/
structure TargetSyscallWf (sys : SyscallHandler) : Prop where
  pcWf  : SyscallPcWf sys
  fp    : ∀ {hash st st'}, sys hash st = .cont st' → st'.getReg 10 = st.getReg 10
  stack : ∀ {hash st st'}, sys hash st = .cont st' →
            st'.mem.stack.vaddr = st.mem.stack.vaddr ∧
            st'.mem.stack.data.size = st.mem.stack.data.size ∧
            st'.mem.stack.writable = st.mem.stack.writable

theorem defaultSyscallHandler_targetWf : TargetSyscallWf defaultSyscallHandler :=
  ⟨defaultSyscallHandler_pcWf, (fun h => nomatch h), (fun h => nomatch h)⟩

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
