import Trjitt.EndToEndWitness
import Trjitt.Backend.TextImage

/-!
# A two-slot program both backends are run on
-/

namespace Trjitt.Backend.Arm64MemCallProofs

open BitVec Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.FrameSpec
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.BitVecBridges
open Trjitt.EndToEnd

namespace MovExit

/-- The verified bytecode is the same two-slot program used by EndToEnd. -/
def program : VerifiedProgram :=
  (verifyProgramWithConfig .v3 nonVacSbpfV3Text 0 (.forVersion .v3)).toOption.get (by decide +kernel)

def ir := cabiOptPass.run (liftVerifiedProgramWithRaw program nonVacSbpfV3Text)
def plan := buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)
def start : PackedIrState := {vm := nonVacSbpfVm0}
def moved : PackedIrState := {vm := {nonVacSbpfVm0.setReg 0 42 with pc := 1, cu := 99}}
def result : VmState := { moved.vm with cu := 98 }

set_option maxRecDepth 8192

theorem accepted : verifyProgramWithConfig .v3 nonVacSbpfV3Text 0 (.forVersion .v3) = .ok program := by
  rfl'

theorem guest : Trjitt.Sbpf.runFuel program defaultSyscallHandler 8 nonVacSbpfVm0 = .halt .ok result := by
  rfl'

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem packed_steps :
    stepPackedIr ir defaultSyscallHandler start = .cont moved ∧
    stepPackedIr ir defaultSyscallHandler moved = .halt .ok result := by
  have h : ir.getSlot 0 = .alu64Imm .mov 0 42 ∧ ir.getSlot 1 = .exit ∧ ir.numSlots = 2 := by
    decide +kernel
  constructor
  · rw [stepPackedIr, ite_eq_right (by decide), h.2.2, ite_eq_right (by decide), ite_eq_right (by decide),
      show start.vm.pc = 0 from rfl, h.1]
    rfl
  · rw [stepPackedIr, ite_eq_right (by decide), h.2.2, ite_eq_right (by decide), ite_eq_right (by decide),
      show moved.vm.pc = 1 from rfl, h.2.1]
    rfl

end MovExit

end Trjitt.Backend.Arm64MemCallProofs
