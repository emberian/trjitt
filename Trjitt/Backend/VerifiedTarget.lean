import Trjitt.Backend.HostSim
import Trjitt.Backend.TargetCfgSim
import Trjitt.Ir.TargetIrWf

/-!
# The backend contract (`Trjitt.Backend.VerifiedTarget`)

A backend is an instance of `VerifiedTarget`: its production `compile`, the host ISA it runs on, a
simulation of every admissible program by the compiled image, and a `TargetAdequacyBundle` that
ties the simulation to what a C caller sets up and reads back.

Three things a simulation of `compile arch ir plan` depends on are explicit:

* **The host.** Compiled code leaves the image at guest syscalls and store-fault callbacks. What
  the callee may do is a `Host arch art ver cfg sys`: a call relation for the image `art` of a
  version `ver` program compiled for `cfg`, serving the guest syscalls `sys`. The configuration says
  how deep calls go and how large a frame is, which bounds the native stack and the guest stack the
  caller has to provide. `compile_sim` holds for every such host. A host is data and not a function
  of `sys`, because some handlers have none: the native ABI cannot signal `.halt .ok`, for example.
* **The program and the handler.** `TargetIrWf` and `TargetSyscallWf` state what the compiled code
  does not check. The optimizer output and the built-in syscalls satisfy them.
* **The image size.** Branch displacements have finite reach (`rel32`, `imm26`, `imm19`), and a
  plan may have up to `2 ^ 32` slots. `codeFits` states the reach. `codeFits_of_small` keeps it
  true of every image below 1 MiB.
-/

namespace Trjitt.Backend

open Trjitt.Sbpf
open Trjitt.Ir

/-! ## 1. Adequacy -/

/-- What makes a backend's simulation say something about the C caller: well-formed placements
    exist, entry states exist, every entry state is accepted by the simulation and has the image
    loaded, and every halt state shows the caller the guest's result.

    `Type`-valued, so that projections take the bundle explicitly. -/
structure TargetAdequacyBundle {Arch MState : Type} (S : PackedSemantics)
    (Host : Arch → CompiledArtifact → Version → AgaveConfig → SyscallHandler → Type)
    (hostMachine : ∀ {arch art ver cfg sys}, Host arch art ver cfg sys → HostMachine MState)
    (codeLoaded : Arch → MState → CompiledArtifact → Prop)
    (codeFits : Arch → CompiledArtifact → Prop)
    (compile : Arch → PackedIrProg → MachPlan → CompiledArtifact)
    (compile_sim :
      ∀ (arch : Arch) (ir : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler)
        (host : Host arch (compile arch ir plan) ir.version ir.cfg sys),
        TargetIrWf ir → CanonicalPlanWf S ir plan → TargetSyscallWf sys →
        codeFits arch (compile arch ir plan) →
        PackedSegmentSimSpec (hostMachine host) S ir sys) : Type where
  archWf           : Arch → Prop
  archWf_inhabited : ∃ arch : Arch, archWf arch
  /-- State in which the C caller enters the image on guest state `vm`. -/
  abiEntryRel      : ∀ {arch art ver cfg sys}, Host arch art ver cfg sys → VmState → MState → Prop
  atCleanReturn    : Arch → MState → Prop
  readExitCode     : Arch → MState → UInt32
  readRemCu        : Arch → MState → Int64
  readHaltPc       : Arch → MState → UInt64
  readRetR0        : Arch → MState → UInt64
  /-- The reach condition excludes no image below 1 MiB. -/
  codeFits_of_small :
    ∀ (arch : Arch) (art : CompiledArtifact),
      archWf arch → art.code.size < 2 ^ 20 → codeFits arch art
  /-- For every small image and every register-only handler there is a host, and an entry state
      with units in range, a zeroed call stack of the configured size and empty rodata, heap and input. The stack
      has its real size because compiled frame accesses carry no bounds check. -/
  abi_entry_nonvacuous :
    ∀ (arch : Arch) (ir : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler) (vm : VmState),
      archWf arch →
      TargetIrWf ir →
      CanonicalPlanWf S ir plan →
      RegisterSyscalls sys →
      EntryState ir vm →
      UnitsOk vm →
      vm.mem = canonicalStackGuestMem ir.version (ir.cfg.maxCallDepth * ir.cfg.stackFrameSize) →
      vm.getReg 10 = 0x200000000 + ir.cfg.stackFrameSize.toUInt64 →
      ir.cfg.maxCallDepth * ir.cfg.stackFrameSize ≤ 2 ^ 20 →
      (compile arch ir plan).code.size < 2 ^ 20 →
      ∃ (host : Host arch (compile arch ir plan) ir.version ir.cfg sys) (ms : MState),
        abiEntryRel host vm ms
  abi_entry_loads_code :
    ∀ {arch : Arch} {art : CompiledArtifact} {ver : Version} {cfg : AgaveConfig} {sys : SyscallHandler}
      (host : Host arch art ver cfg sys) (vm : VmState) (ms : MState),
      abiEntryRel host vm ms → codeLoaded arch ms art
  sim_accepts_abi_entry :
    ∀ (arch : Arch) (ir : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler)
      (host : Host arch (compile arch ir plan) ir.version ir.cfg sys)
      (hir : TargetIrWf ir) (hplan : CanonicalPlanWf S ir plan) (hsys : TargetSyscallWf sys)
      (hfit : codeFits arch (compile arch ir plan)) (vm : VmState) (ms : MState),
      EntryState ir vm →
      abiEntryRel host vm ms →
      (compile_sim arch ir plan sys host hir hplan hsys hfit).entryRel { vm := vm } ms
  entry_loads_code :
    ∀ (arch : Arch) (ir : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler)
      (host : Host arch (compile arch ir plan) ir.version ir.cfg sys)
      (hir : TargetIrWf ir) (hplan : CanonicalPlanWf S ir plan) (hsys : TargetSyscallWf sys)
      (hfit : codeFits arch (compile arch ir plan)) (st : PackedIrState) (ms : MState),
      (compile_sim arch ir plan sys host hir hplan hsys hfit).entryRel st ms →
      codeLoaded arch ms (compile arch ir plan)
  sim_observes_halt :
    ∀ (arch : Arch) (ir : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler)
      (host : Host arch (compile arch ir plan) ir.version ir.cfg sys)
      (hir : TargetIrWf ir) (hplan : CanonicalPlanWf S ir plan) (hsys : TargetSyscallWf sys)
      (hfit : codeFits arch (compile arch ir plan))
      (code : ExitCode) (vm : VmState) (ms : MState),
      (compile_sim arch ir plan sys host hir hplan hsys hfit).haltRel code vm ms →
      atCleanReturn arch ms ∧
      (code ≠ .syscallAbort → readExitCode arch ms = code.toUInt32) ∧
      (code = .syscallAbort → readExitCode arch ms ≠ 0) ∧
      readRemCu arch ms = vm.cu ∧
      (code ≠ .outOfCompute → readHaltPc arch ms = vm.pc.toUInt64) ∧
      (code = .ok → readRetR0 arch ms = vm.getReg 0)

/-! ## 2. The class -/

/-- **A verified backend.** `compile` is the production compiler. For every host that serves
    `sys`, every program the optimizer produces, its canonical plan and an image within branch
    reach, `compile_sim` simulates the guest semantics by the host machine running that image.
    `adequacy` excludes instances with an empty entry or a trivial halt relation. -/
class VerifiedTarget (Arch : Type) (MState : outParam Type) (S : PackedSemantics) where
  Host        : Arch → CompiledArtifact → Version → AgaveConfig → SyscallHandler → Type
  hostMachine : ∀ {arch art ver cfg sys}, Host arch art ver cfg sys → HostMachine MState
  codeLoaded  : Arch → MState → CompiledArtifact → Prop
  /-- Every branch displacement the compiler can need in this image is encodable. -/
  codeFits    : Arch → CompiledArtifact → Prop
  compile     : Arch → PackedIrProg → MachPlan → CompiledArtifact
  compile_sim :
    ∀ (arch : Arch) (ir : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler)
      (host : Host arch (compile arch ir plan) ir.version ir.cfg sys),
      TargetIrWf ir →
      CanonicalPlanWf S ir plan →
      TargetSyscallWf sys →
      codeFits arch (compile arch ir plan) →
      PackedSegmentSimSpec (hostMachine host) S ir sys
  adequacy    : TargetAdequacyBundle S Host hostMachine codeLoaded codeFits compile compile_sim

/-- Whole-program execution on any verified backend. -/
theorem verifiedTarget_whole_run {Arch MState : Type}
    [vt : VerifiedTarget Arch MState packedSemantics]
    (arch : Arch) (ir : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler)
    (host : vt.Host arch (vt.compile arch ir plan) ir.version ir.cfg sys)
    (hir : TargetIrWf ir) (hplan : CanonicalPlanWf packedSemantics ir plan)
    (hsys : TargetSyscallWf sys) (hfit : vt.codeFits arch (vt.compile arch ir plan))
    (fuel : Nat) (vm : VmState) (ms : MState) {code : ExitCode} {vmFinal : VmState}
    (hentry : (vt.compile_sim arch ir plan sys host hir hplan hsys hfit).entryRel { vm := vm } ms)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmFinal) :
    (∃ (k : Nat) (ms' : MState), 1 ≤ k ∧
      StepN (vt.hostMachine host) k ms ms' ∧
      (vt.compile_sim arch ir plan sys host hir hplan hsys hfit).haltRel code vmFinal ms') ∨
    (code = .outOfCompute ∧ ¬ vmFinal.cu ≤ 0) :=
  TargetCfgSim.packedSegmentSim_whole_run
    (vt.compile_sim arch ir plan sys host hir hplan hsys hfit) fuel vm ms hentry hrun

#trjitt_verify_axioms verifiedTarget_whole_run

end Trjitt.Backend
