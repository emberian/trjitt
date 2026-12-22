import Trjitt.Backend.Arm64DriverTables
import Trjitt.CAbiExports
import Trjitt.Ir.TargetIrWfPasses

/-!
# A witness program, compiled

A verified program, its plan, and what the kernel computes about them and about the compiler's output:
`fin ir plan` is the buffer and target table `compileArm64Body` returns, and `reloc` runs the check that no
branch of it was truncated. `Arm64WitnessCalls` has a program with calls.
-/

namespace Trjitt.Backend.Arm64ProgramWitness

open Trjitt.Sbpf Trjitt.Ir Trjitt.CAbiExports
open Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Relocation

/-- What the verifier returns for an accepted text. -/
abbrev checkedText (text : ByteArray) : Except VerifyError VerifiedProgram := verifyProgramWithConfig .v0 text 0 (.forVersion .v0)

theorem of_accepted {x : Except VerifyError VerifiedProgram} (h : x.toOption.isSome = true) : x = .ok (x.toOption.get h) := by
  cases x with
  | ok p => rfl
  | error e => cases h

def text : ByteArray := ByteArray.mk #[
  0xb7, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, -- 0: mov64 r0, 7
  0x0f, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 1: add64 r0, r1
  0x15, 0x02, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, -- 2: jeq r2, 0, +1
  0x79, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 3: ldxdw r0, [r1]
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] -- 4: exit

theorem accepted : (checkedText text).toOption.isSome = true := by decide +kernel

def prog : VerifiedProgram := (checkedText text).toOption.get accepted

theorem verified : checkedText text = .ok prog := of_accepted accepted

/-- The verified program as lifted, and its production plan. Both optimizer presets resolve the load through a
    window, which `Covered` excludes. -/
def ir : PackedIrProg := liftVerifiedProgramWithRaw prog text
def cfg : CfgSummary := FastFrontend.buildBlockBoundsCfg ir
def plan : MachPlan := buildMachPlan ir cfg

theorem ops : ir.numSlots = 5 ∧ ir.getSlot 0 = .alu64Imm .mov 0 7 ∧ ir.getSlot 1 = .alu64Reg .add 0 1 ∧ ir.getSlot 2 = .jcc64Imm .eq 2 1 0 ∧
    ir.getSlot 3 = .ldx .b8 0 1 0 ∧ ir.getSlot 4 = .exit ∧ ir.entryPc = 0 := by decide +kernel

theorem shape : plan.blocks.map (fun b => (b.startPc, b.endPc)) = #[(0, 3), (3, 4), (4, 5)] := by decide +kernel

/-- The compiler's output, checked. -/
theorem output_size : (fin ir plan).1.bytes.size < 2 ^ 20 := by decide +kernel

theorem reloc : relocOk (fin ir plan).1 (fin ir plan).2 = true := by decide +kernel

#trjitt_verify_axioms output_size
#trjitt_verify_axioms reloc

end Trjitt.Backend.Arm64ProgramWitness
