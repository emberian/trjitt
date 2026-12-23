import Trjitt.Backend.X64EmptyEntry
import Trjitt.Backend.LowerSim
import Trjitt.Ir.LowerWf

/-!
# Every program compiles to an image that simulates it

`SafeImage ir art`: the image `art` is adequate for `ir`. `ofLowered`: an image for a program with its memory operations written out is one for the program.
-/

namespace Trjitt.Backend.X64Safe

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64AdequacyBundle Trjitt.Backend.X64Adequacy Trjitt.Backend.LowerSim

/-- **An adequate image of a program**: the fields of `TargetAdequacyBundle` that speak of a program, at `ir` and the image `art`. -/
structure SafeImage (ir : PackedIrProg) (art : CompiledArtifact) : Type where
  sim : ∀ (s : Site) {sys : SyscallHandler} (host : Host s art ir.version ir.cfg sys), TargetSyscallWf sys →
    PackedSegmentSimSpec host.machine packedSemantics ir sys
  units : ∀ (s : Site) {sys : SyscallHandler} (host : Host s art ir.version ir.cfg sys) (hsys : TargetSyscallWf sys) (pc : Nat),
    (sim s host hsys).endsUnit pc = true
  nonvacuous : ∀ (s : Site) {sys : SyscallHandler} {vm : VmState}, SiteWf s → RegisterSyscalls sys →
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
    readHaltPc s.abi m.1.1 = vm.pc.toUInt64 ∧ (code = .ok → readRetR0 s.abi m.1.1 = vm.getReg 0)

def SafeImage.ofAdequate {ir : PackedIrProg} {plan : MachPlan} (A : AdequateFor ir plan) : SafeImage ir (compileX64 ir plan) :=
  ⟨A.sim, A.units, A.nonvacuous, A.accepts, A.loads, A.observes⟩

/-- The states in which the caller enters are the same. -/
theorem entry_lowered {q p : PackedIrProg} (h : Lowered q p) {vm : VmState} (e : EntryState p vm) : EntryState q vm := by
  obtain ⟨a, b, c⟩ := e
  exact ⟨a, by rw [h.entry]; exact b, c⟩

/-- **An image for the lowered program is one for the program.** -/
def SafeImage.ofLowered {q p : PackedIrProg} {art : CompiledArtifact} (h : Lowered q p) (wf : TargetIrWf p) (F : Reach.HeadsWf p)
    (hp : X64ColdMacro.Windowless p) (A : SafeImage q art) : SafeImage p art := by
  obtain ⟨qv, qc, qe, qn, qs, ql, qr⟩ := q
  obtain rfl : qv = p.version := h.version
  obtain rfl : qc = p.cfg := h.cfg
  exact {
    sim := fun s _ host hsys => lowerSpec h wf F hp hsys.pcWf (A.sim s host hsys) (A.units s host hsys)
    units := fun _ _ _ _ _ => rfl
    nonvacuous := A.nonvacuous
    accepts := fun s _ host hsys _ _ he e => ⟨A.accepts s host hsys (entry_lowered h he) e, good_entry F he⟩
    loads := fun s _ host hsys _ _ hr => A.loads s host hsys hr.1
    observes := fun s _ host hsys _ _ _ hr => A.observes s host hsys hr }

#trjitt_verify_axioms SafeImage.ofLowered

end Trjitt.Backend.X64Safe
