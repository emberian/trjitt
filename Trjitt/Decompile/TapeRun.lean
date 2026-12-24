import Trjitt.Decompile.TapeCompiled
import Trjitt.Decompile.FissionTapeSound
import Trjitt.Backend.X64LiftedRun

/-!
# A run of a kept path's code

`Compiled` is a tape whose code passed `codeOk`, as the proved verifier decoded it. `compiled_follows`: when a run of that code ends
well with `r0 = 1`, the tape evaluates on the accounts' memory, to the results the caller finds in the frame. `x64_tape_run`: a C call
of the x86-64 image does what that run does; `TapeMachine.lean` has ARM64. `tape_does_what_programs_do` puts the certificate in front:
then the programs of the transaction run to that memory and those units.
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

/-- **The certificate in front**: on the accounts' memory `M`, the transaction runs on the reference machine, with its inner
calls, to the accounts and the units the results of the run give, or fails as recorded. -/
theorem tape_does_what_programs_do {Ps : Array Prog} {c : Cert} {base : Handlers} (hc : certifyFissionTape Ps c = true) (hS : ∀ P ∈ Ps, ∀ n, BaseOk c.shape M P (base P n))
    (hD : Distinct c.shape M) (hf : Follows Ps c.tape C M .ok vmF) (h0 : vmF.getReg 0 = 1) {n : Nat} (hn : c.limit ≤ n) :
    (C.units.read vmF.mem.stack.data).toNat ≤ c.limit ∧
      Promise base Ps n c M (applyStores M (C.writes vmF.mem.stack.data)) (C.units.read vmF.mem.stack.data) :=
  certifyFissionTape_sound hc hS hD (hf rfl h0) hn

end

#trjitt_verify_axioms compiled_follows
#trjitt_verify_axioms x64_tape_run
#trjitt_verify_axioms tape_does_what_programs_do

end Trjitt.Decompile.TapeCode
