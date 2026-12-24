import Trjitt.ExportsProved
import Trjitt.Backend.X64TxRunUniversal
import Trjitt.Backend.Arm64TxRunUniversal

/-!
# The images the C interface returns, on a transaction

`registries_export` says that the C interface returns an image of `compileFor`. `Text.tx_runs` (x86-64) and `Text.tx_runs_arm64` run such an image on a transaction's
memory: read-only data, stack, heap, input and up to 2,048 mapped accounts, some of them copy-on-write. The system calls are any that write guest memory
only, for instance all of Solana's built-in ones (`solanaBuiltin_memorySyscalls`). The region table may show an account in several pieces that overlap, and
stack and heap once more (`TableOk`). After a
successful exit the caller finds the final bytes of every region and account. The text is any the verifier accepts, of any version, the pipeline either one, and the
host keeps its memory where it likes, as long as nothing overlaps (`TxPlacement.Wf`). The host and the call are constructed, not assumed.
The host may let the image answer the memory system calls itself (`P.answers`); the handler then has to go on as the built-in one does, wherever that one goes on (`hmem`).
-/

set_option autoImplicit false

namespace Trjitt.ExportsProved

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.CAbiExports
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64ProgramWitness (TxStarts)

section
variable (T : Text) (o : OptPreset) (order : Array UInt32) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys) {fuel : Nat} {vm vmF : VmState} {code : ExitCode}
include hwf

/-- **x86-64**, for every layout hint. -/
theorem Text.tx_runs (hcode : 3 * (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < 2 ^ 31) (arch : X64Arch)
    {P : X64EntryLive.TxPlacement} (hP : P.Wf T.cfg vm.mem)
    (hmem : P.answers = true → X64OpSimCall.AnswersMem sys T.cfg) (hsize : (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < P.codeLen)
    (S : TxStarts (liftVerifiedProgramWithRaw T.prog T.text) vm) (pos : Nat) (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    X64ProgramWitness.TxRunsMemAt arch P T.ver (compileFor 2 order (T.ir o) (planFor (T.ir o))).code hsys vm code vmF pos := by
  have e : compileFor 2 order (T.ir o) (planFor (T.ir o)) = X64Emit.compileX64 (T.ir o) (X64PlannerCover.planIn order (T.ir o)) := by
    rw [compileFor_x64]; exact X64Safe.compileIn_eq order (T.ir o)
  rw [e] at hcode hsize ⊢
  cases o with
  | full => exact X64ProgramWitness.full_tx_run_mem_at T.ok T.hcfg T.small rfl order hcode arch hsys hwf fuel hP hmem hsize S pos hrun
  | quick => exact X64ProgramWitness.quick_tx_run_mem_at T.ok T.hcfg T.small rfl order hcode arch hsys hwf fuel hP hmem hsize S pos hrun

/-- **ARM64**, the same. -/
theorem Text.tx_runs_arm64 (ra : BitVec 64) {P : Arm64ProgramSim.TxPlacement} (hmem : P.answers = true → MemSyscalls.BuiltinMem sys)
    (hcode : (compileFor 1 order (T.ir o) (planFor (T.ir o))).code.size ≠ 0)
    (hP : P.Wf (compileFor 1 order (T.ir o) (planFor (T.ir o))).code T.cfg vm.mem)
    (S : TxStarts (liftVerifiedProgramWithRaw T.prog T.text) vm) (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    Arm64ProgramWitness.TxRunsMemAt P T.ver (compileFor 1 order (T.ir o) (planFor (T.ir o))).code hsys hmem ra vm code vmF := by
  rw [compileFor_arm64] at hcode hP ⊢
  exact Arm64ProgramWitness.target_tx_run_mem_at T.ok T.hcfg T.small (some o) order rfl hsys hwf ra hmem hcode fuel hP S hrun

end

#trjitt_verify_axioms Text.tx_runs
#trjitt_verify_axioms Text.tx_runs_arm64

end Trjitt.ExportsProved
