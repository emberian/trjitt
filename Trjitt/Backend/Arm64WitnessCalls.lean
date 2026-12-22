import Trjitt.Backend.Arm64WitnessProgram

/-!
# A witness program with calls, compiled

A call of a function that calls another one, a store in the innermost frame, two nested returns, a syscall and
`exit`. Every block costs one unit or touches no memory, so the image has no cold stepper, whose pool is keyed
by a hash map the kernel cannot evaluate. The kernel's check of `reloc` takes about 8 GB.
-/

namespace Trjitt.Backend.Arm64ProgramWitness

open Trjitt.Sbpf Trjitt.Ir Trjitt.CAbiExports
open Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Relocation

namespace Calls

def text : ByteArray := ByteArray.mk #[
  0x85, 0x10, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, -- 0: call 3
  0x85, 0x00, 0x00, 0x00, 0xcd, 0xab, 0x00, 0x00, -- 1: syscall 0xabcd
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 2: exit
  0x85, 0x10, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, -- 3: call 5
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 4: exit
  0xb7, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, -- 5: mov64 r0, 7
  0x0f, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 6: add64 r0, r1
  0x15, 0x02, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, -- 7: jeq r2, 0, +1
  0x7b, 0x0a, 0xf8, 0xff, 0x00, 0x00, 0x00, 0x00, -- 8: stxdw [r10-8], r0
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] -- 9: exit

theorem accepted : (checkedText text).toOption.isSome = true := by decide +kernel

def prog : VerifiedProgram := (checkedText text).toOption.get accepted

theorem verified : checkedText text = .ok prog := of_accepted accepted

def ir : PackedIrProg := liftVerifiedProgramWithRaw prog text
def plan : MachPlan := buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)

/-- Eight blocks; the calls, the store and the syscall are where the comments say. -/
theorem shape : plan.blocks.map (fun b => (b.startPc, b.endPc)) = #[(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 8), (8, 9), (9, 10)] ∧
    ir.getSlot 0 = .callImm 3 ∧ ir.getSlot 1 = .callSyscall 0xabcd ∧ ir.getSlot 3 = .callImm 5 ∧ ir.getSlot 8 = .stx .b8 10 0 (-8) ∧
    plan.hasInternalCalls = true ∧ plan.hasSyscalls = true := by decide +kernel

theorem output_size : (fin ir plan).1.bytes.size < 2 ^ 20 := by decide +kernel

theorem reloc : relocOk (fin ir plan).1 (fin ir plan).2 = true := by decide +kernel

#trjitt_verify_axioms output_size
#trjitt_verify_axioms reloc

end Calls

end Trjitt.Backend.Arm64ProgramWitness
