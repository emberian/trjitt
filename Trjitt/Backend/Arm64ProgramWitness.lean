import Trjitt.Backend.Arm64AbiCall
import Trjitt.Backend.Arm64OracleHost
import Trjitt.Backend.Arm64WitnessCalls
import Trjitt.Backend.Arm64ColdCheck

/-!
# Compiled ARM64 programs on an existing host

`checked_run`: any covered program without a `callx` whose underfunded entries `brokeB` accepts runs as the guest does, on a host
that exists (`registerHost`), from a C call that exists (`callState_call`), for every register-only syscall
handler.

* `arm64_witness_run`: `mov64 r0, 7; add64 r0, r1; jeq r2, 0, +1; ldxdw r0, [r1]; exit`. The load may fault.
* `Calls.arm64_calls_run`: a call inside a call, a store in the innermost frame, two nested returns, a syscall
  and `exit`.

Nothing is assumed about the machine or the image, and every meter is allowed, those which run out included.
-/

namespace Trjitt.Backend.Arm64ProgramWitness

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Relocation
open Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64CoverCheck
open Trjitt.Backend.Arm64Cold (servedB broke_all)
open Trjitt.Backend.Arm64MemCallProofs (AtWord)
open Trjitt.Backend.X64HostOracle (HostSide)

/-! ## Any checked program -/

/-- The image of the theorems is the compiler's output. -/
theorem compiled_image {ir : PackedIrProg} {plan : MachPlan} (P : Plain ir plan) : (compileArm64 ir plan).code = image ir plan := by
  have e := body_phases P
  show applyArm64Fixups (compileArm64Full ir plan).1 (compileArm64Full ir plan).2 = _
  unfold compileArm64Full
  rw [e]
  rfl

/-- The start states: a zeroed stack of the configured size, and eleven registers. -/
structure Begins (ir : PackedIrProg) (vm : VmState) : Prop where
  entry : EntryState ir vm
  regs  : vm.regs.size = 11
  mem   : vm.mem = canonicalStackGuestMem ir.version (ir.cfg.maxCallDepth * ir.cfg.stackFrameSize)

/-- **The image runs as the guest does.** `callState` is a C call of the image. It returns to the C caller with the
    exit code, meter, halt pc and result of the guest's run, or the guest's fuel ran out first. -/
def Runs (ir : PackedIrProg) (plan : MachPlan) {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (ra : BitVec 64) (vm : VmState) (code : ExitCode) (vmF : VmState) : Prop :=
  let img := (compileArm64 ir plan).code
  let D := ir.cfg.maxCallDepth
  ∃ hw : EnvWf (callEnv D img), (∃ (k : Nat) (m' : ArmState × HostSide), 1 ≤ k ∧
    StepN (oracleMachine (registerHost ir.version (callEnv D img) hw hsys)) k (callState D img ra vm, .of vm) m' ∧
    Observed ctxAt (frameBase D + 192#64) ra code vmF m'.1) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0)

/-- **Every checked program with a small image.** -/
theorem checked_run {ir : PackedIrProg} {plan : MachPlan} (hC : Covered ir plan) (hB : ∀ i, i < plan.blocks.size → servedB ir plan i = true)
    (hcr : plan.hasCallReg = false)
    (hs : (compileArm64 ir plan).code.size < 2 ^ 31) (hD : ir.cfg.maxCallDepth * ir.cfg.stackFrameSize ≤ 2 ^ 32)
    {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (hwf : TargetSyscallWf sys)
    (hk : plan.hasSyscalls = true → ∀ {hash : UInt32} {vm vm' : VmState}, vm.regs.size = 11 → sys hash vm = .cont vm' → vm'.regs.size = 11)
    (fuel : Nat) (ra : BitVec 64) {vm vmF : VmState} {code : ExitCode} (S : Begins ir vm) (hF : HasFrames ir → StackIn ir vm)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) : Runs ir plan hsys ra vm code vmF := by
  unfold Runs
  intro img D
  have hd : D < 2 ^ 31 := hC.wf.callDepth_lt
  have hw : EnvWf (callEnv D img) := call_wf hd hs
  refine ⟨hw, ?_⟩
  have C := callState_call (ra := ra) hd hs hD S.mem
  have X : Setting ir plan (registerHost ir.version (callEnv D img) hw hsys) codeAt (frameBase D) :=
    { cov := hC, serves := registerHost_serves _ _ _ hsys, img := by rw [← compiled_image hC.plain]; exact call_image hs, wf := hw, room := C.room.2
      deep := fun _ => by rw [call_base hd]; show nativeAt.toNat + 176 + 64 * D ≤ _; omega
      place := fun _ => ⟨by decide, by decide⟩
      sysWf := hwf, sysRegs := hk }
  exact covered_whole_run (sp := frameBase D + 192#64) (ra := ra) X ⟨fun i hi => broke_all X hi (hB i hi), fun h => absurd h (by rw [hcr]; decide)⟩ fuel (m := (callState D img ra vm, .of vm))
    S.entry S.regs rfl hF C.sp (by rw [← compiled_image hC.plain]; exact call_at hs) C hrun

theorem image_small {ir : PackedIrProg} {plan : MachPlan} (P : Plain ir plan) (h : (fin ir plan).1.bytes.size < 2 ^ 20) : (compileArm64 ir plan).code.size < 2 ^ 31 := by
  rw [compiled_image P]
  unfold image
  rw [applyArm64Fixups_size]
  exact Nat.lt_trans h (by decide)

/-! ## A branch and a load -/

theorem targetWf : TargetIrWf ir :=
  verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion .v0) _ verified (by decide +kernel)

theorem frameless : ¬ HasFrames ir := framelessB_sound (by decide +kernel)

/-- **The program is covered.** -/
theorem covered : Covered ir plan :=
  covered_of_output targetWf (buildMachPlan_canonicalWf ir targetWf.toPackedIrWf targetWf.numSlots_lt) (fun h => absurd h frameless) (by decide +kernel)
    (by unfold outputOk; rw [reloc]; decide +kernel)

/-- No block needs the cold stepper. -/
theorem unbroken : ∀ i, i < plan.blocks.size → servedB ir plan i = true := by decide +kernel

/-- **The compiled program runs as the guest does**, for every meter and every value of `r0..r9`. -/
theorem arm64_witness_run {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (hwf : TargetSyscallWf sys) (fuel : Nat) (ra : BitVec 64) {vm vmF : VmState}
    {code : ExitCode} (S : Begins ir vm) (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) : Runs ir plan hsys ra vm code vmF :=
  checked_run covered unbroken (by decide +kernel) (image_small covered.plain output_size) (by decide +kernel) hsys hwf
    (fun h => absurd h (by decide +kernel)) fuel ra S (fun h => absurd h frameless) hrun

/-! ## Calls and a syscall -/

namespace Calls

theorem targetWf : TargetIrWf ir :=
  verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion .v0) _ verified (by decide +kernel)

theorem frameless : ¬ HasFrames ir := framelessB_sound (by decide +kernel)

theorem covered : Covered ir plan :=
  covered_of_output targetWf (buildMachPlan_canonicalWf ir targetWf.toPackedIrWf targetWf.numSlots_lt) (fun h => absurd h frameless) (by decide +kernel)
    (by unfold outputOk; rw [reloc]; decide +kernel)

theorem unbroken : ∀ i, i < plan.blocks.size → servedB ir plan i = true := by decide +kernel

/-- **Nested calls, a store, a syscall and `exit`, compiled and run.** -/
theorem arm64_calls_run {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (hwf : TargetSyscallWf sys)
    (hk : ∀ {hash : UInt32} {vm vm' : VmState}, vm.regs.size = 11 → sys hash vm = .cont vm' → vm'.regs.size = 11)
    (fuel : Nat) (ra : BitVec 64) {vm vmF : VmState} {code : ExitCode} (S : Begins ir vm)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) : Runs ir plan hsys ra vm code vmF :=
  checked_run covered unbroken (by decide +kernel) (image_small covered.plain output_size) (by decide +kernel) hsys hwf (fun _ => hk) fuel ra S (fun h => absurd h frameless) hrun

/-- `arm64_calls_run` with a handler that charges one unit and goes on: no hypothesis is left but the start state
    and the guest's run. -/
theorem arm64_charged_run (fuel : Nat) (ra : BitVec 64) {vm vmF : VmState} {code : ExitCode} (S : Begins ir vm)
    (hrun : packedSemantics.runFuel ir chargeOne fuel vm = .halt code vmF) : Runs ir plan chargeOne_admitted.1 ra vm code vmF :=
  arm64_calls_run chargeOne_admitted.1 chargeOne_admitted.2 (fun h e => by cases e; exact h) fuel ra S hrun

end Calls

#trjitt_verify_axioms checked_run
#trjitt_verify_axioms arm64_witness_run
#trjitt_verify_axioms Calls.arm64_calls_run
#trjitt_verify_axioms Calls.arm64_charged_run

end Trjitt.Backend.Arm64ProgramWitness
