-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeStamped
import Trjitt.Decompile.FissionTapeSound
import Trjitt.Backend.X64TxRunUniversal
import Trjitt.Ir.OptPresetProofs

/-!
# A run of the code of kept paths

`Compiled` is some paths whose code passed `codeOk`, as the proved verifier decoded it. `compiled_follows`: when a run of that code ends well with
`r0 = 1 + n`, tape `n` evaluates on the accounts' memory, to the results the caller finds in the frame. `x64_paths_run`: a C call of the x86-64 image
does what that run does; `TapeMachine.lean` has ARM64. `path_does_what_programs_do` puts the
certificate in front: then the programs of the transaction run to that memory and those units.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert Trjitt.Ir Trjitt.Backend
open Trjitt.Backend.X64PlannerCover (planOf)
open Trjitt.Backend.X64ProgramWitness (TxBegins)

/-- Checked paths: the text of their code, the program the verifier made of it, and the notes. -/
structure Compiled (Ps : Array Prog) (D : Dag) (paths : Array Path) (text : ByteArray) (prog : VerifiedProgram) (C : PathCode) : Prop where
  verified : verifyProgramWithConfig .v0 text 0 (.forVersion .v0) = .ok prog
  small    : text.size / 8 < 2 ^ 23
  checked  : codeOk Ps prog D paths C = true

/-- Verified text and code checked relative to `assumed`. For lowerings
with stamped entries, `lowerTapes_stamped_compiled` supplies the separate
dominance and account coverage checks used by `stampedEntry_sound`. -/
structure CompiledAssuming (Ps : Array Prog) (D : Dag) (paths : Array Path) (text : ByteArray) (prog : VerifiedProgram) (C : PathCode) (assumed : List Fact) : Prop where
  verified : verifyProgramWithConfig .v0 text 0 (.forVersion .v0) = .ok prog
  small    : text.size / 8 < 2 ^ 23
  checked  : codeOkAssuming Ps prog D paths C assumed = true

/-- What a run that ended as `code`, `vmF` says of the tapes on the memory `M`. -/
def Follows (Ps : Array Prog) (paths : Array Path) (C : PathCode) (M : Mem) (code : ExitCode) (vmF : VmState) : Prop :=
  code = .ok → vmF.getReg 0 ≠ 0 → ∃ n, n < paths.size ∧ vmF.getReg 0 = (n + 1).toUInt64 ∧
    evalTape Ps paths[n]!.t M = some (applyStores M (C.leaves[n]!.writes (stk vmF) C.base), C.leaves[n]!.units.read (stk vmF) C.base)

section
variable {Ps : Array Prog} {D : Dag} {paths : Array Path} {text : ByteArray} {prog : VerifiedProgram} {C : PathCode} {M : Mem} {sys : SyscallHandler} {fuel : Nat} {vm vmF : VmState} {code : ExitCode}

/-- The caller loads the frame inputs. `Mapped` and `DataAt` constrain
the values of successful account and program-data loads in their respective
domains. They do not require the loads to succeed. -/
structure Given (Ps : Array Prog) (prog : VerifiedProgram) (C : PathCode) (M : Mem) (vm : VmState) : Prop where
  loaded : C.Loaded M (stk vm)
  mapped : Mapped prog.cfg (world Ps M) vm.mem
  data   : ∀ p P, C.data = some p → Ps[p]? = some P → DataAt P prog.cfg vm.mem

theorem set_of_begins (H : Compiled Ps D paths text prog C) (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm) (hG : Given Ps prog C M vm) : Set Ps prog C M vm := by
  obtain ⟨he, hm, -, hs, hw, hr⟩ := S
  obtain ⟨f2, f3, -, -⟩ := X64PlannerCover.lifted_stack H.verified
  have hz : stackLen = 262144 := by unfold stackLen; rfl
  exact { pc := he.pc, sane := ⟨he.regsWf, hm.stack, by rw [hs, f2, f3, hz], hw⟩, r10 := by rw [hr, f3]; decide, frames := he.frames, loaded := hG.loaded, mapped := hG.mapped, data := hG.data }

theorem compiled_follows (H : Compiled Ps D paths text prog C) (hD : C.acts.derives = true → Derives sys) (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm) (hG : Given Ps prog C M vm)
    (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmF) : Follows Ps paths C M code vmF := by
  intro e h0
  subst e
  exact code_sound H.checked hD (set_of_begins H S hG) hrun h0

theorem Compiled.no_gaps (H : Compiled Ps D paths text prog C) : prog.cfg.enableStackFrameGaps = false := by
  have h := H.checked
  simp only [codeOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact h.1.1.1.1.1.2

/-- A transaction's start is one that the whole-program theorems take. -/
theorem Compiled.starts (H : Compiled Ps D paths text prog C) (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm) : X64ProgramWitness.TxStarts (liftVerifiedProgramWithRaw prog text) vm := by
  have h2 : (liftVerifiedProgramWithRaw prog text).cfg = .forVersion .v0 := (verifyProgramWithConfig_raw_operandOk H.verified).2.1
  obtain ⟨f2, f3, -, -⟩ := X64PlannerCover.lifted_stack H.verified
  exact S.starts (by rw [h2]; exact targetConfigWf_forVersion .v0) (by rw [f2, f3]; decide)

/-- The program the backends get: the code of the paths, through an optimizer pipeline. -/
abbrev irOf (o : OptPreset) (prog : VerifiedProgram) (text : ByteArray) : PackedIrProg := o.pass.run (liftVerifiedProgramWithRaw prog text)

/-- **Kept paths on x86-64**, for the image of either pipeline, called wherever the placement `P` has it. -/
theorem x64_paths_run (H : Compiled Ps D paths text prog C) (o : OptPreset)
    (hcode : 3 * (X64Emit.compileX64 (irOf o prog text) (planOf (irOf o prog text))).code.size < 2 ^ 31)
    (arch : X64Arch) (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys) (hD : C.acts.derives = true → Derives sys) {P : X64EntryLive.TxPlacement}
    (hP : P.Wf (.forVersion .v0) vm.mem) (hmem : P.answers = true → X64OpSimCall.AnswersMem sys (.forVersion .v0)) (hsize : (X64Emit.compileX64 (irOf o prog text) (planOf (irOf o prog text))).code.size < P.codeLen)
    (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm) (hG : Given Ps prog C M vm) (pos : Nat) (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmF) :
    X64ProgramWitness.TxRunsMemAt arch P .v0 (X64Emit.compileX64 (irOf o prog text) (planOf (irOf o prog text))).code hsys vm code vmF pos ∧ Follows Ps paths C M code vmF := by
  refine ⟨?_, compiled_follows H hD S hG hrun⟩
  have T := H.starts S
  generalize e : irOf o prog text = ir at hcode hsize ⊢
  cases o with
  | full => exact X64ProgramWitness.full_tx_run_mem_at H.verified (targetConfigWf_forVersion .v0) H.small e.symm #[] hcode arch hsys hwf fuel hP hmem hsize T pos hrun
  | quick => exact X64ProgramWitness.quick_tx_run_mem_at H.verified (targetConfigWf_forVersion .v0) H.small e.symm #[] hcode arch hsys hwf fuel hP hmem hsize T pos hrun

theorem set_of_begins_assuming {assumed : List Fact} (H : CompiledAssuming Ps D paths text prog C assumed) (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm) (hG : Given Ps prog C M vm) : Set Ps prog C M vm := by
  obtain ⟨he, hm, -, hs, hw, hr⟩ := S
  obtain ⟨f2, f3, -, -⟩ := X64PlannerCover.lifted_stack H.verified
  have hz : stackLen = 262144 := by unfold stackLen; rfl
  exact { pc := he.pc, sane := ⟨he.regsWf, hm.stack, by rw [hs, f2, f3, hz], hw⟩, r10 := by rw [hr, f3]; decide, frames := he.frames, loaded := hG.loaded, mapped := hG.mapped, data := hG.data }

theorem CompiledAssuming.starts {assumed : List Fact} (H : CompiledAssuming Ps D paths text prog C assumed) (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm) : X64ProgramWitness.TxStarts (liftVerifiedProgramWithRaw prog text) vm := by
  have h2 : (liftVerifiedProgramWithRaw prog text).cfg = .forVersion .v0 := (verifyProgramWithConfig_raw_operandOk H.verified).2.1
  obtain ⟨f2, f3, -, -⟩ := X64PlannerCover.lifted_stack H.verified
  exact S.starts (by rw [h2]; exact targetConfigWf_forVersion .v0) (by rw [f2, f3]; decide)

theorem compiled_assuming_follows {assumed : List Fact} (H : CompiledAssuming Ps D paths text prog C assumed) (hD : C.acts.derives = true → Derives sys) (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm) (hG : Given Ps prog C M vm)
    (hAss : ∀ T, Values Ps D M T → ∀ f ∈ assumed, f.Holds Ps D T) (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmF) : Follows Ps paths C M code vmF := by
  intro e h0
  subst e
  exact code_sound_assuming H.checked hD (set_of_begins_assuming H S hG) hAss hrun h0

/-- **Stamped kept paths on x86-64**, for the image of either pipeline, called wherever the placement `P` has it. -/
theorem x64_stamped_paths_run {assumed : List Fact} (H : CompiledAssuming Ps D paths text prog C assumed) (o : OptPreset)
    (hcode : 3 * (X64Emit.compileX64 (irOf o prog text) (planOf (irOf o prog text))).code.size < 2 ^ 31)
    (arch : X64Arch) (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys) (hD : C.acts.derives = true → Derives sys) {P : X64EntryLive.TxPlacement}
    (hP : P.Wf (.forVersion .v0) vm.mem) (hmem : P.answers = true → X64OpSimCall.AnswersMem sys (.forVersion .v0)) (hsize : (X64Emit.compileX64 (irOf o prog text) (planOf (irOf o prog text))).code.size < P.codeLen)
    (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm) (hG : Given Ps prog C M vm)
    (hAss : ∀ T, Values Ps D M T → ∀ f ∈ assumed, f.Holds Ps D T) (pos : Nat) (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmF) :
    X64ProgramWitness.TxRunsMemAt arch P .v0 (X64Emit.compileX64 (irOf o prog text) (planOf (irOf o prog text))).code hsys vm code vmF pos ∧ Follows Ps paths C M code vmF := by
  refine ⟨?_, compiled_assuming_follows H hD S hG hAss hrun⟩
  have T := H.starts S
  generalize e : irOf o prog text = ir at hcode hsize ⊢
  cases o with
  | full => exact X64ProgramWitness.full_tx_run_mem_at H.verified (targetConfigWf_forVersion .v0) H.small e.symm #[] hcode arch hsys hwf fuel hP hmem hsize T pos hrun
  | quick => exact X64ProgramWitness.quick_tx_run_mem_at H.verified (targetConfigWf_forVersion .v0) H.small e.symm #[] hcode arch hsys hwf fuel hP hmem hsize T pos hrun

/-- **The certificate in front**: when the run ends as path `n`, and `c` is a certificate of its tape, then on the accounts' memory `M` the
transaction runs on the reference machine, with its inner calls, to the accounts and the units the results of the run give, or fails as recorded. -/
theorem path_does_what_programs_do {c : Cert} {base : Handlers} (hc : certifyFissionTape Ps c = true) (hS : ∀ P ∈ Ps, ∀ n, BaseOk c.shape M P (base P n))
    (hD : Distinct c.shape M) (hf : Follows Ps paths C M .ok vmF) {n : Nat} (hn : n < 1000) (h0 : vmF.getReg 0 = (n + 1).toUInt64) (hs : paths.size ≤ 1000) (ht : paths[n]!.t = c.tape) {k : Nat} (hk : c.limit ≤ k) :
    (C.leaves[n]!.units.read (stk vmF) C.base).toNat ≤ c.limit ∧
      Promise base Ps k c M (applyStores M (C.leaves[n]!.writes (stk vmF) C.base)) (C.leaves[n]!.units.read (stk vmF) C.base) := by
  obtain ⟨m, h1, h2, h3⟩ := hf rfl (fun z => by
    have := congrArg UInt64.toNat (h0.symm.trans z); rw [small_word (by omega)] at this; cases this)
  have : m = n := path_num (by omega) hn (h2.symm.trans h0)
  subst this
  exact certifyFissionTape_sound hc hS hD (by rw [← ht]; exact h3) hk

end

#trjitt_verify_axioms compiled_follows
#trjitt_verify_axioms x64_paths_run
#trjitt_verify_axioms compiled_assuming_follows
#trjitt_verify_axioms x64_stamped_paths_run
#trjitt_verify_axioms path_does_what_programs_do

end Trjitt.Decompile.TapeCode
