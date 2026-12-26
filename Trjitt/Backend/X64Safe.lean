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
  /-- Match the terminal step itself, including the cause of exhaustion. -/
  calls : ∀ (s : Site) {sys : SyscallHandler} (host : Host s art ir.version ir.cfg sys) (hsys : TargetSyscallWf sys),
    MatchesHalt (sim s host hsys)

def SafeImage.ofAdequate {ir : PackedIrProg} {plan : MachPlan} (A : AdequateFor ir plan) : SafeImage ir (compileX64 ir plan) :=
  ⟨A.sim, A.units, A.nonvacuous, A.accepts, A.loads, A.observes, A.final, A.calls⟩

open Trjitt.Tactics.FrameSpec Trjitt.Backend.X64BlockRun Trjitt.Backend.X64ProgramSim
open Trjitt.Backend.X64HostOracle (HostSide)

section
variable {ir : PackedIrProg} {sys : SyscallHandler} {M : HostMachine HostedState}

/-- A prefix of the paired execution. Each guest step is an actual
    continuation, paired with its segment of host steps. -/
inductive RunPrefix (M : HostMachine HostedState) (ir : PackedIrProg) (sys : SyscallHandler)
    (start : VmState) (initial : HostedState) : PackedIrState → HostedState → Prop where
  | startAt : RunPrefix M ir sys start initial { vm := start } initial
  | step {st m st' t k} : RunPrefix M ir sys start initial st m →
      (stepPackedIr ir sys st = .cont st' ∨ ∃ d short, stepPackedIr ir sys st = .contSpan d st' short) →
      StepN M k m t → RunPrefix M ir sys start initial st' t

/-- The last guest step issued the exhausting call. The host takes a
    positive number of steps from the matched state to this return. -/
def CallTrace (M : HostMachine HostedState) (ir : PackedIrProg) (sys : SyscallHandler)
    (start : VmState) (m t : HostedState) (vm : VmState) : Prop :=
  ∃ st u k, RunPrefix M ir sys start m st u ∧ 1 ≤ k ∧ StepN M k u t ∧ ExhaustingCall ir sys st vm

/-- Retain the paired prefix as the simulation advances. -/
private def recording (S : PackedSegmentSimSpec M packedSemantics ir sys)
    (every : ∀ pc, S.endsUnit pc = true) (calls : MatchesHalt S)
    (start : VmState) (initial : HostedState) : PackedSegmentSimSpec M packedSemantics ir sys where
  endsUnit := fun _ => true
  entryRel := fun st m => S.entryRel st m ∧ RunPrefix M ir sys start initial st m
  haltRel := fun code vm t => S.haltRel code vm t ∧ (code = .outOfCompute →
    t.2 = .of vm ∨ CallTrace M ir sys start initial t vm)
  step_valid := S.step_valid
  unit_cont := fun st0 m st st' h hv path _ hs => by
    have hs : stepPackedIr ir sys st0 = .cont st' := path_refl path ▸ hs
    obtain ⟨k, t, run, rel⟩ := S.unit_cont _ _ _ _ h.1 hv (.refl _) (every _) hs
    exact ⟨k, t, run, rel, .step h.2 (.inl hs) run⟩
  unit_span := fun st0 m st st' d short h hv path hs => by
    have hs : stepPackedIr ir sys st0 = .contSpan d st' short := path_refl path ▸ hs
    obtain ⟨k, t, run, rel⟩ := S.unit_span _ _ _ _ _ _ h.1 hv (.refl _) hs
    exact ⟨k, t, run, rel, .step h.2 (.inr ⟨d, short, hs⟩) run⟩
  unit_halt := fun st0 m st code vm h _ path hs => by
    have hs : stepPackedIr ir sys st0 = .halt code vm := path_refl path ▸ hs
    obtain ⟨k, t, hk, run, rel, obs⟩ := calls.step h.1 (.now hs)
    exact ⟨k, t, hk, run, rel, fun e => (obs e).imp_right fun call => ⟨_, _, k, h.2, hk, run, call⟩⟩
  unit_haltSpan := fun st0 m st d code vm short h _ path hs => by
    have hs : stepPackedIr ir sys st0 = .haltSpan d code vm short := path_refl path ▸ hs
    obtain ⟨k, t, hk, run, rel, obs⟩ := calls.step h.1 (.span d short hs)
    exact ⟨k, t, hk, run, rel, fun e => (obs e).imp_right fun call => ⟨_, _, k, h.2, hk, run, call⟩⟩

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
    (A.calls s host hsys) start m) fuel start m ⟨entry, .startAt⟩ hrun

/-- The meter guard runs before dispatch, even for a handler that can
    itself report exhaustion. -/
theorem no_call_ooc (ir : PackedIrProg) (sys : SyscallHandler) (M : HostMachine HostedState)
    (v : VmState) (m t : HostedState) (vm : VmState) :
    ¬ CallTrace M ir sys { v with cu := 0 } m t vm := by
  rintro ⟨st, u, _, p, _, _, call⟩
  have stay : ∀ {q x}, RunPrefix M ir sys { v with cu := 0 } m q x → q.vm.cu = 0 := by
    intro q x h
    induction h with
    | startAt => rfl
    | @step q _ _ _ _ _ cont _ ih =>
      have halt := stepPackedIr_cu_le_zero ir sys q (by rw [ih]; decide)
      rcases cont with h | ⟨_, _, h⟩ <;> rw [h] at halt <;> cases halt
  exact call.1 (by rw [stay p]; decide)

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

#trjitt_verify_axioms charge_exhausts_at_slot
#trjitt_verify_axioms SafeImage.run
#trjitt_verify_axioms no_call_ooc
#trjitt_verify_axioms no_call_ooc_keeps_side
end

end Trjitt.Backend.X64Safe
