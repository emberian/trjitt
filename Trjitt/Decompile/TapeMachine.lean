import Trjitt.Decompile.TapeCompiled
import Trjitt.Decompile.FissionTapeSound
import Trjitt.Backend.X64LiftedRun
import Trjitt.Backend.Arm64TxRun

/-!
# A kept path as machine code

`Compiled` is a tape whose code passed `codeOk`, as the proved verifier decoded it. `x64_tape_run`, `arm64_tape_run`: a C call of
the image the proved compiler writes for that code runs to the end of the guest's run, and when it reports success with
`r0 = 1`, the tape evaluates on the accounts' memory, to the results the caller finds in the frame. `tape_does_what_programs_do`
puts the certificate in front: then the programs of the transaction run to that memory and those units.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert Trjitt.Ir Trjitt.Backend
open Trjitt.Backend.X64PlannerCover (planOf)
open Trjitt.Backend.X64ProgramWitness (TxBegins)

/-- A checked tape: its text, the program the verifier made of it, and the notes. -/
structure Compiled (t : FissionTape) (text : ByteArray) (prog : VerifiedProgram) (C : TapeCode) : Prop where
  verified : verifyProgramWithConfig .v0 text 0 (.forVersion .v0) = .ok prog
  small    : text.size / 8 < 2 ^ 23
  checked  : codeOk prog t C = true

/-- What a run that ended as `code`, `vmF` says of the tape on the memory `M`. -/
def Follows (Ps : Array Prog) (t : FissionTape) (C : TapeCode) (M : Mem) (code : ExitCode) (vmF : VmState) : Prop :=
  code = .ok → vmF.getReg 0 = 1 → evalTape Ps t M = some (applyStores M (C.writes vmF.mem.stack.data), C.units.read vmF.mem.stack.data)

section
variable {t : FissionTape} {text : ByteArray} {prog : VerifiedProgram} {C : TapeCode} {M : Mem} {sys : SyscallHandler} {fuel : Nat} {vm vmF : VmState} {code : ExitCode}

theorem compiled_follows (Ps : Array Prog) (H : Compiled t text prog C) (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm) (hl : C.Loaded M vm.mem.stack.data)
    (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmF) : Follows Ps t C M code vmF := by
  intro e h0
  subst e
  obtain ⟨he, hm, hs, hw, hr⟩ := S
  obtain ⟨f2, f3, -, -⟩ := X64PlannerCover.lifted_stack H.verified
  refine code_sound H.checked he.pc he.regsWf ?_ he.frames hm.stack ?_ hw hl hrun h0
  · rw [hr, f3]; decide
  · rw [hs, f2, f3]; decide

/-- **A kept path on x86-64.** -/
theorem x64_tape_run (Ps : Array Prog) (H : Compiled t text prog C)
    (hcode : 3 * (X64Emit.compileX64 (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text))).code.size < 2 ^ 31)
    (arch : X64Arch) (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys) (cow : Nat → Bool) (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm)
    (hl : C.Loaded M vm.mem.stack.data) (pos : Nat) (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmF) :
    X64ProgramWitness.TxRunsMem arch (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) hsys cow vm code vmF pos ∧
      Follows Ps t C M code vmF :=
  ⟨X64PlannerCover.lifted_universal_tx_run_mem H.verified H.small hcode arch hsys hwf cow fuel S pos
      ((verifyProgramWithConfig_liftWithRaw_eq_sbpf .v0 text 0 (.forVersion .v0) prog H.verified (by have := H.small; omega) sys fuel vm).trans hrun),
    compiled_follows Ps H S hl hrun⟩

/-- **A kept path on ARM64**, with the built-in system calls in the handler's place (the code of a tape makes none). -/
theorem arm64_tape_run (Ps : Array Prog) (H : Compiled t text prog C) (hfits : Arm64ProgramWitness.arm64FitsB (liftVerifiedProgramWithRaw prog text) = true)
    (c : SvmSyscalls.SyscallCfg) (ra : BitVec 64) (cow : Nat → Bool) (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm)
    (hF : Arm64ProgramSim.HasFrames (liftVerifiedProgramWithRaw prog text) → Arm64ProgramSim.StackIn (liftVerifiedProgramWithRaw prog text) vm)
    (hl : C.Loaded M vm.mem.stack.data) (hrun : Sbpf.runFuel prog (SvmSyscalls.solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    Arm64ProgramWitness.TxRunsMem (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) (SvmSyscalls.solanaBuiltin_memorySyscalls c) cow ra vm code vmF ∧
      Follows Ps t C M code vmF :=
  ⟨Arm64ProgramWitness.lifted_universal_tx_run_mem H.verified H.small hfits c ra cow fuel ⟨S.entry, S.mem⟩ hF hrun, compiled_follows Ps H S hl hrun⟩

/-- **The certificate in front**: on the accounts' memory `M`, the transaction runs on the reference machine, with its inner
calls, to the accounts and the units the results of the run give, or fails as recorded. -/
theorem tape_does_what_programs_do {Ps : Array Prog} {c : Cert} {base : Handlers} (hc : certifyFissionTape Ps c = true) (hS : ∀ P ∈ Ps, ∀ n, BaseOk c.shape M P (base P n))
    (hD : Distinct c.shape M) (hf : Follows Ps c.tape C M .ok vmF) (h0 : vmF.getReg 0 = 1) {n : Nat} (hn : c.limit ≤ n) :
    (C.units.read vmF.mem.stack.data).toNat ≤ c.limit ∧
      Promise base Ps n c M (applyStores M (C.writes vmF.mem.stack.data)) (C.units.read vmF.mem.stack.data) :=
  certifyFissionTape_sound hc hS hD (hf rfl h0) hn

end

#trjitt_verify_axioms x64_tape_run
#trjitt_verify_axioms arm64_tape_run
#trjitt_verify_axioms tape_does_what_programs_do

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
