import Trjitt.Backend.X64ColdFitsWitness

/-! Exercise the descriptor theorem with the compiled register division in slot 1. -/
namespace Trjitt.Backend.X64ColdFitsWitness

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend.X64Emit Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64SliceSim

set_option maxRecDepth 16384

private def emitted := sDeopt ir (drvInp plan)

-- Reconstruct just the allocation input for the first trap. The other task
-- lists already agree with the end of the deopt phase.
private def beforeTrap : EmitState :=
  { emitted with
    faultStubs := #[]
    faultDescs := #[]
    targetOffs := #[]
    targets := { emitted.targets with skip := emitted.faultStubs[0]!.targetId.toNat } }

set_option maxHeartbeats 2000000 in
example : ∃ hi idx lo, TrapAt ir plan (beforeTrap.allocFaultStub 1 2 .divByZeroOrOverflow 0 4).2
    1 2 .divByZeroOrOverflow hi idx lo 0x40 := by
  have tasks : TasksLe (beforeTrap.allocFaultStub 1 2 .divByZeroOrOverflow 0 4).1 emitted :=
    TasksLe.of_eq (by kernel_rfl) (by kernel_rfl) rfl rfl
  exact trapAt_of_alloc_exact fits beforeTrap 1 2 .divByZeroOrOverflow 0 4 (by decide)
    (tasks.trans (exitW ir (drvInp plan)).tasks)

-- Bits above either nibble are discarded, including on a nonzero access width.
example : (beforeTrap.allocFaultStub 1 2 .accessViolation 0x38 0xA2).1.faultDescs.back!.auxInfo = 0x28 :=
  by decide +kernel

-- A funded run of the same compiled program takes the zero-divisor trap.
-- The guest spends two units and stops at slot 1 with 7 still in r0.
example (arch : X64Arch) : Runs arch 10 0 .divByZeroOrOverflow 8 1 7 :=
  runs_of arch (by decide +kernel) (by decide) (by decide)

end Trjitt.Backend.X64ColdFitsWitness
