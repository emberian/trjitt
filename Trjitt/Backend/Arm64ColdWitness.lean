import Trjitt.Backend.Arm64ProgramWitness

/-!
# Compiled programs that run on the ARM64 cold stepper

Two programs of one block each, whose underfunded entry goes through the shared stepper: a division, and a store. `div_run` and
`store_run`: the image runs as the guest does, for every meter and every register value.

Their one hypothesis is `relocOk` of the image: every recorded branch reaches its target. The function evaluates to `true` on both.
The kernel reads the 175 fixups back from their packed bytes, which takes it more than 20 GB, so the evaluation is left to the caller.
-/

namespace Trjitt.Backend.Arm64ProgramWitness

open Trjitt.Sbpf Trjitt.Ir Trjitt.CAbiExports
open Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Relocation Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64CoverCheck
open Trjitt.Backend.Arm64Cold (servedB coldB)

namespace ColdDiv

def text : ByteArray := ByteArray.mk #[
  0x3f, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 0: div64 r0, r1
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] -- 1: exit

theorem accepted : (checkedText text).toOption.isSome = true := by decide +kernel
def prog : VerifiedProgram := (checkedText text).toOption.get accepted
theorem verified : checkedText text = .ok prog := of_accepted accepted

def ir : PackedIrProg := liftVerifiedProgramWithRaw prog text
def plan : MachPlan := buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)

theorem shape : plan.blocks.map (fun b => (b.startPc, b.endPc, b.blockMaxCu)) = #[(0, 2, 2)] ∧ ir.getSlot 0 = .alu64Reg .div 0 1 ∧ ir.getSlot 1 = .exit := by decide +kernel

theorem output_size : (fin ir plan).1.bytes.size < 2 ^ 20 := by decide +kernel

/-- No stub serves the block: its underfunded entry needs the stepper, and the image holds it. -/
theorem needs_stepper : brokeB ir plan 0 = false ∧ coldB ir plan 0 = true ∧ (cold ir plan).stepN = 1 := by decide +kernel

theorem targetWf : TargetIrWf ir :=
  verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion .v0) _ verified (by decide +kernel)

theorem frameless : ¬ HasFrames ir := framelessB_sound (by decide +kernel)

theorem covered (reloc : relocOk (fin ir plan).1 (fin ir plan).2 = true) : Covered ir plan :=
  covered_of_output targetWf (buildMachPlan_canonicalWf ir targetWf.toPackedIrWf targetWf.numSlots_lt) (fun h => absurd h frameless) (by decide +kernel)
    (by unfold outputOk; rw [reloc]; decide +kernel)

theorem served : ∀ i, i < plan.blocks.size → servedB ir plan i = true := by decide +kernel

/-- **The compiled division runs as the guest does**, for every meter and every value of `r0..r9`. -/
theorem div_run (reloc : relocOk (fin ir plan).1 (fin ir plan).2 = true) {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (hwf : TargetSyscallWf sys) (fuel : Nat) (ra : BitVec 64) {vm vmF : VmState}
    {code : ExitCode} (S : Begins ir vm) (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) : Runs ir plan hsys ra vm code vmF :=
  checked_run (covered reloc) served (by decide +kernel) (image_small (covered reloc).plain output_size) (by decide +kernel) hsys hwf
    (fun h => absurd h (by decide +kernel)) fuel ra S (fun h => absurd h frameless) hrun

end ColdDiv

namespace ColdStore

def text : ByteArray := ByteArray.mk #[
  0x7b, 0x1a, 0xf8, 0xff, 0x00, 0x00, 0x00, 0x00, -- 0: stxdw [r10-8], r1
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] -- 1: exit

theorem accepted : (checkedText text).toOption.isSome = true := by decide +kernel
def prog : VerifiedProgram := (checkedText text).toOption.get accepted
theorem verified : checkedText text = .ok prog := of_accepted accepted

def ir : PackedIrProg := liftVerifiedProgramWithRaw prog text
def plan : MachPlan := buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)

theorem shape : plan.blocks.map (fun b => (b.startPc, b.endPc, b.blockMaxCu)) = #[(0, 2, 2)] ∧ ir.getSlot 0 = .stx .b8 10 1 (-8) ∧ ir.getSlot 1 = .exit := by decide +kernel

theorem output_size : (fin ir plan).1.bytes.size < 2 ^ 20 := by decide +kernel

/-- No stub serves the block: its underfunded entry needs the stepper, and the image holds it. -/
theorem needs_stepper : brokeB ir plan 0 = false ∧ coldB ir plan 0 = true ∧ (cold ir plan).stepN = 1 := by decide +kernel

theorem targetWf : TargetIrWf ir :=
  verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion .v0) _ verified (by decide +kernel)

theorem frameless : ¬ HasFrames ir := framelessB_sound (by decide +kernel)

theorem covered (reloc : relocOk (fin ir plan).1 (fin ir plan).2 = true) : Covered ir plan :=
  covered_of_output targetWf (buildMachPlan_canonicalWf ir targetWf.toPackedIrWf targetWf.numSlots_lt) (fun h => absurd h frameless) (by decide +kernel)
    (by unfold outputOk; rw [reloc]; decide +kernel)

theorem served : ∀ i, i < plan.blocks.size → servedB ir plan i = true := by decide +kernel

/-- **The compiled store runs as the guest does**, for every meter and every value of `r0..r9`. -/
theorem store_run (reloc : relocOk (fin ir plan).1 (fin ir plan).2 = true) {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (hwf : TargetSyscallWf sys) (fuel : Nat) (ra : BitVec 64) {vm vmF : VmState}
    {code : ExitCode} (S : Begins ir vm) (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) : Runs ir plan hsys ra vm code vmF :=
  checked_run (covered reloc) served (by decide +kernel) (image_small (covered reloc).plain output_size) (by decide +kernel) hsys hwf
    (fun h => absurd h (by decide +kernel)) fuel ra S (fun h => absurd h frameless) hrun

end ColdStore

#trjitt_verify_axioms ColdDiv.needs_stepper
#trjitt_verify_axioms ColdStore.needs_stepper
#trjitt_verify_axioms ColdDiv.div_run
#trjitt_verify_axioms ColdStore.store_run

end Trjitt.Backend.Arm64ProgramWitness
