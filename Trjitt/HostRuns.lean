import Trjitt.HostGlue
import Trjitt.Backend.RegionTableCheck
import Trjitt.ExportsTransaction

/-!
# The images the C interface returns, on the memory that our hosts show them

`Text.tx_runs` asks for a placement that is well formed (`TxPlacement.Wf`): nothing overlaps, and the region table serves the guest. Here the
second part is not asked for but proved, for the tables that emberdancer and the Agave adapters build (`HostGlue.emberdancer`, `HostGlue.agave`):
stack and heap open to stores in part and listed a second time, accounts in pieces that overlap, accounts that may grow, and an image that may answer the
memory system calls itself. `emberdancer_runs`, `agave_runs`: whatever the accounts, the marks and the open lengths are, the image runs as the program does.

What is left to assume is `Lies`: the host's memory is in user space, its parts do not overlap, and the native stack has room.
-/

set_option autoImplicit false

namespace Trjitt.ExportsProved

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.CAbiExports Trjitt.HostGlue
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64ProgramWitness (TxStarts)

/-- The table and the open lengths of `Q` are what a host that decides as `C` builds for the memory `m`. -/
structure Built (Q : TxPlaces) (C : Choice) (m : GuestMem) : Prop where
  fits  : C.Fits m
  opens : C.Opens m Q.opened
  count : Q.count = (shows (C.items m) m).length
  shows : ∀ k (hk : k < (shows (C.items m) m).length), Q.shows k = (shows (C.items m) m)[k]

theorem Built.table {Q : TxPlaces} {C : Choice} {ver : Version} {m : GuestMem} (h : Built Q C m) (hm : TxMem ver m) : X64HostOracle.TableOk (Q.layout m) m :=
  host_table hm.regions h.fits h.opens h.count h.shows

section
variable (T : Text) (o : OptPreset) (order : Array UInt32) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys) {fuel : Nat} {vm vmF : VmState} {code : ExitCode}
include hwf

/-- **x86-64, for the table of any choice.** -/
theorem Text.host_runs (C : Choice) (hcode : 3 * (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < 2 ^ 31) (arch : X64Arch)
    {P : X64EntryLive.TxPlacement} (hP : P.Lies T.cfg vm.mem) (hC : Built P.places C vm.mem)
    (hmem : P.answers = true → X64OpSimCall.AnswersMem sys T.cfg) (hsize : (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < P.codeLen)
    (S : TxStarts (liftVerifiedProgramWithRaw T.prog T.text) vm) (pos : Nat) (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    X64ProgramWitness.TxRunsMemAt arch P T.ver (compileFor 2 order (T.ir o) (planFor (T.ir o))).code hsys vm code vmF pos :=
  T.tx_runs o order hsys hwf hcode arch ⟨hP, hC.table S.mem⟩ hmem hsize S pos hrun

/-- **ARM64, for the table of any choice.** -/
theorem Text.host_runs_arm64 (C : Choice) (ra : BitVec 64) {P : Arm64ProgramSim.TxPlacement} (hmem : P.answers = true → MemSyscalls.BuiltinMem sys)
    (hcode : (compileFor 1 order (T.ir o) (planFor (T.ir o))).code.size ≠ 0)
    (hP : P.Lies (compileFor 1 order (T.ir o) (planFor (T.ir o))).code T.cfg vm.mem) (hC : Built P.places C vm.mem)
    (S : TxStarts (liftVerifiedProgramWithRaw T.prog T.text) vm) (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    Arm64ProgramWitness.TxRunsMemAt P T.ver (compileFor 1 order (T.ir o) (planFor (T.ir o))).code hsys hmem ra vm code vmF :=
  T.tx_runs_arm64 o order hsys hwf ra hmem hcode ⟨hP, hC.table S.mem⟩ S hrun

/-- **x86-64, for a table that passed the check**: `S` says where the regions of the guest are, and `tableB` looks at them and at the numbers in the table. A host
    that records both can have the premise computed for a run that it made (`tests/HostLayout.lean`). -/
theorem Text.checked_runs (hcode : 3 * (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < 2 ^ 31) (arch : X64Arch)
    {P : X64EntryLive.TxPlacement} (hP : P.Lies T.cfg vm.mem) {R : X64HostOracle.Shape} (hR : R.Of vm.mem)
    (hC : X64HostOracle.tableB R (P.places.layout vm.mem) = true)
    (hmem : P.answers = true → X64OpSimCall.AnswersMem sys T.cfg) (hsize : (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < P.codeLen)
    (S : TxStarts (liftVerifiedProgramWithRaw T.prog T.text) vm) (pos : Nat) (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    X64ProgramWitness.TxRunsMemAt arch P T.ver (compileFor 2 order (T.ir o) (planFor (T.ir o))).code hsys vm code vmF pos :=
  T.tx_runs o order hsys hwf hcode arch ⟨hP, (X64HostOracle.tableB_sound hR hC).1⟩ hmem hsize S pos hrun

/-- **ARM64, for a table that passed the check.** -/
theorem Text.checked_runs_arm64 (ra : BitVec 64) {P : Arm64ProgramSim.TxPlacement} (hmem : P.answers = true → MemSyscalls.BuiltinMem sys)
    (hcode : (compileFor 1 order (T.ir o) (planFor (T.ir o))).code.size ≠ 0)
    (hP : P.Lies (compileFor 1 order (T.ir o) (planFor (T.ir o))).code T.cfg vm.mem) {R : X64HostOracle.Shape} (hR : R.Of vm.mem)
    (hC : X64HostOracle.tableB R (P.places.layout vm.mem) = true)
    (S : TxStarts (liftVerifiedProgramWithRaw T.prog T.text) vm) (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    Arm64ProgramWitness.TxRunsMemAt P T.ver (compileFor 1 order (T.ir o) (planFor (T.ir o))).code hsys hmem ra vm code vmF :=
  T.tx_runs_arm64 o order hsys hwf ra hmem hcode ⟨hP, (X64HostOracle.tableB_sound hR hC).1⟩ S hrun

/-- **On emberdancer's memory**: `bounded` says that stack and heap are open to stores up to a limit, `mark` which chunks of an account may be written without
    asking, `growable` which accounts may grow. -/
theorem Text.emberdancer_runs (bounded : Bool) (mark : Nat → Mark) (growable : Nat → Bool)
    (hcode : 3 * (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < 2 ^ 31) (arch : X64Arch)
    {P : X64EntryLive.TxPlacement} (hP : P.Lies T.cfg vm.mem) (hC : Built P.places (emberdancer vm.mem bounded mark growable) vm.mem)
    (hmem : P.answers = true → X64OpSimCall.AnswersMem sys T.cfg) (hsize : (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < P.codeLen)
    (S : TxStarts (liftVerifiedProgramWithRaw T.prog T.text) vm) (pos : Nat) (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    X64ProgramWitness.TxRunsMemAt arch P T.ver (compileFor 2 order (T.ir o) (planFor (T.ir o))).code hsys vm code vmF pos :=
  T.host_runs o order hsys hwf _ hcode arch hP hC hmem hsize S pos hrun

/-- **On the memory of the Agave adapters**: `tracked` says that they bound what a program writes to stack and heap. -/
theorem Text.agave_runs (tracked inputGrows : Bool) (own growable : Nat → Bool)
    (hcode : 3 * (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < 2 ^ 31) (arch : X64Arch)
    {P : X64EntryLive.TxPlacement} (hP : P.Lies T.cfg vm.mem) (hC : Built P.places (agave tracked inputGrows own growable) vm.mem)
    (hmem : P.answers = true → X64OpSimCall.AnswersMem sys T.cfg) (hsize : (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < P.codeLen)
    (S : TxStarts (liftVerifiedProgramWithRaw T.prog T.text) vm) (pos : Nat) (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    X64ProgramWitness.TxRunsMemAt arch P T.ver (compileFor 2 order (T.ir o) (planFor (T.ir o))).code hsys vm code vmF pos :=
  T.host_runs o order hsys hwf _ hcode arch hP hC hmem hsize S pos hrun

end

#trjitt_verify_axioms Text.host_runs
#trjitt_verify_axioms Text.host_runs_arm64
#trjitt_verify_axioms Text.checked_runs
#trjitt_verify_axioms Text.checked_runs_arm64
#trjitt_verify_axioms Text.emberdancer_runs
#trjitt_verify_axioms Text.agave_runs

end Trjitt.ExportsProved
