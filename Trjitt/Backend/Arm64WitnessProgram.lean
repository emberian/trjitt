import Trjitt.Backend.Arm64ProgramSim
import Trjitt.CAbiExports
import Trjitt.Ir.TargetIrWfPasses

/-!
# The witness program, compiled

A verified program, its plan, and what the kernel computes about them and about the compiler's output:
`fin ir plan` is the buffer and target table `compileArm64Body` returns, and `reloc` runs the check that no
branch of it was truncated.
-/

namespace Trjitt.Backend.Arm64ProgramWitness

open Trjitt.Sbpf Trjitt.Ir Trjitt.CAbiExports

def text : ByteArray := ByteArray.mk #[
  0xb7, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, -- 0: mov64 r0, 7
  0x0f, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 1: add64 r0, r1
  0x15, 0x02, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, -- 2: jeq r2, 0, +1
  0x79, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 3: ldxdw r0, [r1]
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] -- 4: exit

theorem accepted : (verifyProgramWithConfig .v0 text 0 (.forVersion .v0)).toOption.isSome = true := by decide +kernel

def prog : VerifiedProgram := (verifyProgramWithConfig .v0 text 0 (.forVersion .v0)).toOption.get accepted

theorem verified : verifyProgramWithConfig .v0 text 0 (.forVersion .v0) = .ok prog := by
  have key : ∀ (x : Except VerifyError VerifiedProgram) (h : x.toOption.isSome = true), x = .ok (x.toOption.get h) := by
    intro x h; cases x with
    | ok p => rfl
    | error e => cases h
  exact key _ accepted

/-- The verified program as lifted, and its production plan. Both optimizer presets resolve the load through a
    window, which `Covered` excludes. -/
def ir : PackedIrProg := liftVerifiedProgramWithRaw prog text
def cfg : CfgSummary := FastFrontend.buildBlockBoundsCfg ir
def plan : MachPlan := buildMachPlan ir cfg

open Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Relocation

theorem ops : ir.numSlots = 5 ∧ ir.getSlot 0 = .alu64Imm .mov 0 7 ∧ ir.getSlot 1 = .alu64Reg .add 0 1 ∧ ir.getSlot 2 = .jcc64Imm .eq 2 1 0 ∧
    ir.getSlot 3 = .ldx .b8 0 1 0 ∧ ir.getSlot 4 = .exit ∧ ir.entryPc = 0 := by decide +kernel

theorem shape : plan.blocks.size = 3 ∧ plan.hasCallReg = false ∧
    plan.blocks[0]!.startPc = 0 ∧ plan.blocks[0]!.endPc = 3 ∧ plan.blocks[0]!.blockMaxCu = 3 ∧
    plan.blocks[1]!.startPc = 3 ∧ plan.blocks[1]!.endPc = 4 ∧ plan.blocks[1]!.blockMaxCu = 1 ∧
    plan.blocks[2]!.startPc = 4 ∧ plan.blocks[2]!.endPc = 5 ∧ plan.blocks[2]!.blockMaxCu = 1 := by decide +kernel

/-- Block `i` is one plain slice, and no window crosses its end. -/
def plainAt (i : Nat) : Bool :=
  let b := plan.blocks[i]!
  let s := b.slices[0]!
  let e := (WindowEdges.plan ir plan.blocks)[i]!
  b.slices.size == 1 && s.kind == .plain && s.startPc == b.startPc && s.endPc == b.endPc && s.cuConsumedBefore == 0 && e.kind == .plain && !e.reuseNext

theorem plain012 : plainAt 0 = true ∧ plainAt 1 = true ∧ plainAt 2 = true := by decide +kernel

/-- The compiler's output, checked. -/
theorem output : (fin ir plan).1.bytes.size < 2 ^ 20 ∧ (fin ir plan).2.size < 2 ^ 20 := by decide +kernel

theorem reloc : relocOk (fin ir plan).1 (fin ir plan).2 = true := by decide +kernel

theorem entryAt : entryTgt ir plan = 0 := by decide +kernel

end Trjitt.Backend.Arm64ProgramWitness
