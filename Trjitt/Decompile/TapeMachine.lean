import Trjitt.Decompile.TapeRun
import Trjitt.Backend.Arm64TxRun

/-!
# A kept path as machine code

`x64_tape_run` (`TapeRun.lean`) and `arm64_tape_run`: a C call of the image the proved compiler writes for a tape's code runs to the
end of the guest's run, and when it reports success with `r0 = 1`, the tape evaluates on the accounts' memory, to the results the
caller finds in the frame.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert Trjitt.Ir Trjitt.Backend
open Trjitt.Backend.X64PlannerCover (planOf)
open Trjitt.Backend.X64ProgramWitness (TxBegins)

section
variable {t : FissionTape} {text : ByteArray} {prog : VerifiedProgram} {C : TapeCode} {M : Mem} {sys : SyscallHandler} {fuel : Nat} {vm vmF : VmState} {code : ExitCode}

/-- **A kept path on ARM64**, with the built-in system calls in the handler's place (the code of a tape makes none). -/
theorem arm64_tape_run (Ps : Array Prog) (H : Compiled t text prog C) (hfits : Arm64ProgramWitness.arm64FitsB (liftVerifiedProgramWithRaw prog text) = true)
    (c : SvmSyscalls.SyscallCfg) (ra : BitVec 64) (cow : Nat → Bool) (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm)
    (hF : Arm64ProgramSim.HasFrames (liftVerifiedProgramWithRaw prog text) → Arm64ProgramSim.StackIn (liftVerifiedProgramWithRaw prog text) vm)
    (hl : C.Loaded M vm.mem.stack.data) (hrun : Sbpf.runFuel prog (SvmSyscalls.solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    Arm64ProgramWitness.TxRunsMem (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) (SvmSyscalls.solanaBuiltin_memorySyscalls c) cow ra vm code vmF ∧
      Follows Ps t C M code vmF :=
  ⟨Arm64ProgramWitness.lifted_universal_tx_run_mem H.verified H.small hfits c ra cow fuel ⟨S.entry, S.mem⟩ hF hrun, compiled_follows Ps H S hl hrun⟩

end

#trjitt_verify_axioms arm64_tape_run

/-! ## It is not empty -/

namespace Witness

/-- Load a counter, give up from 200 on, add one, store it; six units. -/
def tape : FissionTape :=
  { consts := #[200, 1, 6], ops := #[.load .b8 8, .bin .ltu 3 0, .guard 4 true, .bin .add 3 1, .store .b8 6 8, .out 2 0], calls := #[], ros := #[] }

/-- `ldxdw r1, [r10-8]; jge r1, 200, fail; add64 r1, 1; stxdw [r10-8], r1; mov64 r0, 1; exit; fail: mov64 r0, 0; exit` -/
def text : ByteArray := ⟨#[
  0x79, 0xa1, 0xf8, 0xff, 0, 0, 0, 0,  0x35, 0x01, 0x04, 0x00, 200, 0, 0, 0,  0x07, 0x01, 0, 0, 1, 0, 0, 0,  0x7b, 0x1a, 0xf8, 0xff, 0, 0, 0, 0,
  0xb7, 0, 0, 0, 1, 0, 0, 0,  0x95, 0, 0, 0, 0, 0, 0, 0,  0xb7, 0, 0, 0, 0, 0, 0, 0,  0x95, 0, 0, 0, 0, 0, 0, 0]⟩

def notes : TapeCode :=
  { inputs := #[(511, 8)], acts := [.step, .bind 1 0, .test 2, .step, .bind 1 3, .step, .stop], fail := 6,
    puts := [{ w := .b8, a := 8, x := .word 511, d := none }], units := .lit 6 }

theorem accepted : (verifyProgramWithConfig .v0 text 0 (.forVersion .v0)).toOption.isSome = true := by decide +kernel
def prog : VerifiedProgram := (verifyProgramWithConfig .v0 text 0 (.forVersion .v0)).toOption.get accepted
theorem verified : verifyProgramWithConfig .v0 text 0 (.forVersion .v0) = .ok prog := by
  have key : ∀ (x : Except VerifyError VerifiedProgram) (h : x.toOption.isSome = true), x = .ok (x.toOption.get h) := by
    intro x h; cases x with
    | ok p => rfl
    | error e => cases h
  exact key _ accepted

theorem compiled : Compiled tape text prog notes := ⟨verified, by decide +kernel, by decide +kernel⟩

/-- Notes that leave the guard out, a result read from a word the code never wrote, and one that is stored elsewhere: refused. -/
theorem untested_refused : codeOk prog tape { notes with acts := [.step, .bind 1 0, .step, .step, .bind 1 3, .step, .stop] } = false := by decide +kernel
theorem unwritten_refused : codeOk prog tape { notes with puts := [{ w := .b8, a := 8, x := .word 510, d := none }] } = false := by decide +kernel
theorem misplaced_refused : codeOk prog tape { notes with puts := [{ w := .b8, a := 16, x := .word 511, d := none }] } = false := by decide +kernel

end Witness
end Trjitt.Decompile.TapeCode
