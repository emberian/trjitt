import Trjitt.Backend.X64EmptyEntry

/-!
# An image that simulates its program

`SafeImage ir art`: the image `art` is adequate for `ir`.
-/

namespace Trjitt.Backend.X64Safe
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64AdequacyBundle Trjitt.Backend.X64Adequacy

/-- **An adequate image of a program**: the fields of `TargetAdequacyBundle` that speak of a program, at `ir` and the image `art`. -/
structure SafeImage (ir : PackedIrProg) (art : CompiledArtifact) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Type where
  sim : ∀ (s : Site) {sys : SyscallHandler} (host : Host s art ir.version ir.cfg sys), TargetSyscallWf sys →
    PackedSegmentSimSpec host.machine packedSemantics ir sys
  units : ∀ (s : Site) {sys : SyscallHandler} (host : Host s art ir.version ir.cfg sys) (hsys : TargetSyscallWf sys) (pc : Nat),
    (sim s host hsys).endsUnit pc = true
  nonvacuous : ∀ (s : Site) {sys : SyscallHandler} {vm : VmState}, SiteWf s → RegisterSyscalls sys → UnitsOk vm →
    vm.mem = canonicalStackGuestMem ir.version (ir.cfg.maxCallDepth * ir.cfg.stackFrameSize) →
    vm.getReg 10 = 0x200000000 + ir.cfg.stackFrameSize.toUInt64 → ir.cfg.maxCallDepth * ir.cfg.stackFrameSize ≤ 2 ^ 20 →
    art.code.size < 2 ^ 20 → ∃ (host : Host s art ir.version ir.cfg sys X64HostOracle.TableOk) (m : HostedState), Entered host vm m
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
  /-- Match the terminal step itself, including the cause of exhaustion. -/
  calls : ∀ (s : Site) {sys : SyscallHandler} (host : Host s art ir.version ir.cfg sys) (hsys : TargetSyscallWf sys),
    MatchesHalt (sim s host hsys)

def SafeImage.ofAdequate {ir : PackedIrProg} {plan : MachPlan} (A : AdequateFor ir plan) : SafeImage ir (compileX64 ir plan) :=
  ⟨A.sim, A.units, A.nonvacuous, A.accepts, A.loads, A.observes, A.final, A.calls⟩

open Trjitt.Tactics.FrameSpec Trjitt.Backend.X64BlockRun Trjitt.Backend.X64ProgramSim
open Trjitt.Backend.X64HostOracle (HostSide)

section
variable {ir : PackedIrProg} {sys : SyscallHandler}

/-- A run of the image with an exhaustion observation about this run. -/
theorem SafeImage.run {art : CompiledArtifact} (A : SafeImage ir art) (s : Site)
    (host : Host s art ir.version ir.cfg sys) (hsys : TargetSyscallWf sys)
    {start vm : VmState} {m : HostedState} {fuel : Nat} {code : ExitCode}
    (entry : (A.sim s host hsys).entryRel { vm := start } m)
    (hrun : packedSemantics.runFuel ir sys fuel start = .halt code vm) :
    (∃ k t, 1 ≤ k ∧ StepN host.machine k m t ∧ (A.sim s host hsys).haltRel code vm t ∧
      (code = .outOfCompute → t.2 = .of vm ∨ CallTrace host.machine ir sys start m t vm)) ∨
      (code = .outOfCompute ∧ ¬ vm.cu ≤ 0) :=
  packedSegmentSim_whole_run (recording (A.sim s host hsys) (A.units s host hsys)
    (A.calls s host hsys).step start m) fuel start m ⟨entry, .startAt⟩ hrun

/-- With the 100-unit handler installed and zero units at entry the only
    possible observation is agreement of both return fields. -/
theorem no_call_ooc_keeps_side {art : CompiledArtifact} (A : SafeImage ir art) (s : Site)
    (host : Host s art ir.version ir.cfg X64ProgramWitness.charge) (v : VmState) (m : HostedState)
    (entry : (A.sim s host X64ProgramWitness.charge_wf).entryRel { vm := { v with cu := 0 } } m) :
    ∃ k t, 1 ≤ k ∧ StepN host.machine k m t ∧ t.2 = HostSide.of v := by
  have run := runState_cu_le_zero ir X64ProgramWitness.charge { vm := { v with cu := 0 } }
    (show (0 : Int64) ≤ 0 by decide) 0
  rcases A.run s host X64ProgramWitness.charge_wf (fuel := 1) entry run with
    ⟨k, t, hk, r, _, obs⟩ | ⟨_, ne⟩
  · exact ⟨k, t, hk, r, (obs rfl).resolve_right (no_call_ooc ir _ _ v m t _)⟩
  · exact absurd (show (0 : Int64) ≤ 0 by decide) ne

open X64MeterSim.HostExample in
/-- With the very same handler, two units fund the syscall slot but
    cannot pay the handler. This witness takes the exceptional branch. -/
theorem charge_exhausts_at_slot :
    ExhaustingCall prog X64ProgramWitness.charge guest { guest.vm with cu := 0 } :=
  ⟨by decide, by decide, rfl, 7, { guest.vm with pc := 1, cu := 0 }, rfl, rfl, rfl⟩

end

namespace DryRun
open Trjitt.Backend.X64DriverTotal.Covered (ir plan)
open Trjitt.Backend.X64ProgramWitness (charge charge_register charge_wf)
open X64HostOracle X64EntryLive X64WholeSim X64OpSimCall

/-- A real C call with nonempty return data, on the small compiled MOV/ADD
    program. Installing a handler that can exhaust the budget does not let
    the host discard these bytes when the entry meter is empty. -/
def start : VmState where
  regs := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000000 + ir.cfg.stackFrameSize.toUInt64]
  pc := ir.entryPc
  cu := 0
  frames := #[]
  mem := canonicalStackGuestMem ir.version (ir.cfg.maxCallDepth * ir.cfg.stackFrameSize)
  returnData := ⟨#[42]⟩
  returnProgramId := ⟨Array.replicate 32 7⟩

set_option maxRecDepth 8192 in
theorem charged_entry_keeps_side (arch : X64Arch) :
    let a := callAbi ir.cfg.maxCallDepth
    let H := registerHost ir.version arch.profile (oracleEnv a) charge_register
    let m : X64Arch.HostedState := ((abiEntry a (compileX64 ir plan).code 0 start, 0), .of start)
    (∃ hash v w, charge hash v = .halt .outOfCompute w) ∧
      (∀ t, ¬ CallTrace (arch.oracleMachine H) ir charge start m t start) ∧
      ∃ k t, 1 ≤ k ∧ StepN (arch.oracleMachine H) k m t ∧
        Observed a .outOfCompute start t.1.1 ∧ t.2 = .of start := by
  intro a H m
  have cov := X64ProgramWitness.Small.covered
  have entry : EntryState ir start := ⟨by unfold RegsWf start; simp, rfl, rfl⟩
  have units : UnitsOk start := ⟨by decide, by decide⟩
  have stack := stackOk_canonical (ver := ir.version) (cfg := ir.cfg) (vm := start)
    cov.wf.noGaps cov.wf.callDepth_pos cov.wf.frameSize_lt (by decide +kernel) rfl rfl
  have call := callAbi_call (prof := arch.profile) (cfg := ir.cfg) (ver := ir.version)
    (vm := start) (S := ir.cfg.maxCallDepth * ir.cfg.stackFrameSize)
    cov.wf.callDepth_lt (by decide +kernel) rfl X64ProgramWitness.Small.image_small
  have X : Setting arch a ir plan (fastOf ir) H :=
    ⟨cov, registerHost_serves _ _ _ charge_register, charge_wf, call.wf, call.room,
      call.pre.env.imgFits, (fun h => nomatch h), charge_wf.units⟩
  exact ⟨⟨7, start, start, rfl⟩, fun t => no_call_ooc ir charge _ start m t start,
    program_run_mem_zero X (ways X) (m := m) entry units (fun _ => stack) rfl call rfl⟩

#trjitt_verify_axioms charged_entry_keeps_side
end DryRun

#trjitt_verify_axioms charge_exhausts_at_slot
#trjitt_verify_axioms SafeImage.run
#trjitt_verify_axioms no_call_ooc
#trjitt_verify_axioms no_call_ooc_keeps_side

end Trjitt.Backend.X64Safe
