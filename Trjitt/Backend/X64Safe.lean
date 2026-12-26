import Trjitt.Backend.X64EmptyEntry

/-!
# An image that simulates its program

`SafeImage ir art`: the image `art` is adequate for `ir`.
-/

namespace Trjitt.Backend.X64Safe

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64AdequacyBundle Trjitt.Backend.X64Adequacy

/-- **An adequate image of a program**: the fields of `TargetAdequacyBundle` that speak of a program, at `ir` and the image `art`. -/
structure SafeImage (ir : PackedIrProg) (art : CompiledArtifact) : Type where
  sim : ∀ (s : Site) {sys : SyscallHandler} (host : Host s art ir.version ir.cfg sys), TargetSyscallWf sys →
    PackedSegmentSimSpec host.machine packedSemantics ir sys
  units : ∀ (s : Site) {sys : SyscallHandler} (host : Host s art ir.version ir.cfg sys) (hsys : TargetSyscallWf sys) (pc : Nat),
    (sim s host hsys).endsUnit pc = true
  nonvacuous : ∀ (s : Site) {sys : SyscallHandler} {vm : VmState}, SiteWf s → RegisterSyscalls sys → UnitsOk vm →
    vm.mem = canonicalStackGuestMem ir.version (ir.cfg.maxCallDepth * ir.cfg.stackFrameSize) →
    vm.getReg 10 = 0x200000000 + ir.cfg.stackFrameSize.toUInt64 → ir.cfg.maxCallDepth * ir.cfg.stackFrameSize ≤ 2 ^ 20 →
    art.code.size < 2 ^ 20 → ∃ (host : Host s art ir.version ir.cfg sys) (m : HostedState), Entered host vm m
  accepts : ∀ (s : Site) {sys : SyscallHandler} (host : Host s art ir.version ir.cfg sys) (hsys : TargetSyscallWf sys) {vm : VmState}
    {m : HostedState}, EntryState ir vm → Entered host vm m → (sim s host hsys).entryRel { vm := vm } m
  loads : ∀ (s : Site) {sys : SyscallHandler} (host : Host s art ir.version ir.cfg sys) (hsys : TargetSyscallWf sys)
    {st : PackedIrState} {m : HostedState}, (sim s host hsys).entryRel st m → codeLoaded s m art
  observes : ∀ (s : Site) {sys : SyscallHandler} (host : Host s art ir.version ir.cfg sys) (hsys : TargetSyscallWf sys)
    {code : ExitCode} {vm : VmState} {m : HostedState}, (sim s host hsys).haltRel code vm m →
    atCleanReturn s.abi m.1.1 ∧ (code ≠ .syscallAbort → readExitCode s.abi m.1.1 = code.toUInt32) ∧
    (code = .syscallAbort → readExitCode s.abi m.1.1 ≠ 0) ∧ readRemCu s.abi m.1.1 = vm.cu ∧
    (code ≠ .outOfCompute → readHaltPc s.abi m.1.1 = vm.pc.toUInt64) ∧ (code = .ok → readRetR0 s.abi m.1.1 = vm.getReg 0)
  final : ∀ (s : Site) {sys : SyscallHandler} (host : Host s art ir.version ir.cfg sys) (hsys : TargetSyscallWf sys)
    {vm : VmState} {m : HostedState}, (sim s host hsys).haltRel .ok vm m → X64ProgramMem.HostReads s.abi vm.mem m.1.1 ∧ m.2 = .of vm
  calls : ∀ (s : Site) {sys : SyscallHandler} (host : Host s art ir.version ir.cfg sys) (hsys : TargetSyscallWf sys)
    {vm : VmState} {m : HostedState}, (sim s host hsys).haltRel .outOfCompute vm m → m.2 = .of vm ∨ ∃ hash v w, sys hash v = .halt .outOfCompute w

def SafeImage.ofAdequate {ir : PackedIrProg} {plan : MachPlan} (A : AdequateFor ir plan) : SafeImage ir (compileX64 ir plan) :=
  ⟨A.sim, A.units, A.nonvacuous, A.accepts, A.loads, A.observes, A.final, A.calls⟩

end Trjitt.Backend.X64Safe
