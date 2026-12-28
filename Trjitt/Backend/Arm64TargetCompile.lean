import Trjitt.Backend.X64PlannedCover
import Trjitt.Backend.Arm64Cover
import Trjitt.Backend.Arm64AdequacyBundle
import Trjitt.Backend.Arm64PlannedCover
import Trjitt.Backend.TextImage
import Trjitt.Ir.ReturnData
import Trjitt.Backend.X64LiftedText

/-!
# The ARM64 compiler is adequate for every program of both pipelines

`laidAdequate`: any well-formed program, planned in the order of any hint, once its branches reach. No block of it is looked at, and no operation is excepted.
If a branch does not reach, the compiler gives no image. So an image is adequate because it is there: `targetAdequate` asks for nothing else.
`pipeline_adequate`: every verified text, of every version, without the optimizer or through either pipeline.
-/

namespace Trjitt.Backend.Arm64TargetCompile
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Relocation
open Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64CoverCheck Trjitt.Backend.Arm64AdequacyBundle
open Trjitt.Backend.Arm64PlannedCover
open Trjitt.Backend.X64PlannerCover (planOf planIn Plain lifted_plain)

set_option autoImplicit false

/-! ## 1. Planned programs -/

theorem _root_.Trjitt.Backend.X64HostOracle.HostSide.of_eq {v w : VmState} (h : v.returnData = w.returnData ∧ v.returnProgramId = w.returnProgramId) :
    X64HostOracle.HostSide.of v = .of w := by
  unfold X64HostOracle.HostSide.of; rw [h.1, h.2]

/-- The plan in the order of any hint. -/
theorem planIn_laid (order : Array UInt32) {ir : PackedIrProg} (wf : TargetIrWf ir) : LaidPlanWf packedSemantics ir (planIn order ir) :=
  buildMachPlan_laidWf ir wf.toPackedIrWf wf.numSlots_lt order

theorem laid_wf (order : Array UInt32) {ir : PackedIrProg} {plan : MachPlan} (wf : TargetIrWf ir) (canon : LaidPlanWf packedSemantics ir plan) :
    LaidPlanWf packedSemantics ir (X64Safe.laid order ir plan) := by
  unfold X64Safe.laid; split
  · exact canon
  · exact planIn_laid order wf

/-- **Every program is adequate**, once its branches reach. -/
def laidAdequate {ir : PackedIrProg} {plan : MachPlan} (wf : TargetIrWf ir) (canon : LaidPlanWf packedSemantics ir plan)
    (fits : outputB ir plan = true)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) :
    AdequateFor ir plan policy :=
  if he : (ir.getSlot ir.entryPc == .empty) = true then
    have F := output_fits fits
    emptyAdequate wf canon.toMachPlanWf he ⟨Nat.lt_trans F.1 (by decide), F.2.1⟩ F.2.2
  else adequateFor (covered_of_laid wf canon (Bool.eq_false_iff.mpr he) fits)

/-! ## 2. The compiler -/

theorem compile_fast {ir : PackedIrProg} {plan : MachPlan} (h : outputB ir plan = true) : compileLaid ir plan = compileArm64 ir plan := ite_eq_left h

/-- An image is there only if its branches reach. -/
theorem compiled_reach {ir : PackedIrProg} {plan : MachPlan} (hcode : (compileLaid ir plan).code.size ≠ 0) : outputB ir plan = true := by
  unfold compileLaid at hcode
  split at hcode
  · assumption
  · exact absurd rfl hcode

/-- Whatever it answers is under 2 GiB. -/
theorem target_small (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : (compileArm64Target order ir plan).code.size < 2 ^ 31 := by
  unfold compileArm64Target
  generalize X64Safe.laid order ir plan = p
  unfold compileLaid
  split
  · rename_i h; exact Arm64ProgramWitness.image_fits h
  · decide

/-! ## 3. The bundle, for an image -/

/-- **An adequate simulation of `ir` by the image `art`**: the fields of `TargetAdequacyBundle` that speak of a program, for a host of version `ver`
    and configuration `cfg`. -/
structure AdequateImage (art : CompiledArtifact) (ver : Version) (cfg : AgaveConfig) (ir : PackedIrProg) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Type where
  sim : ∀ (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s art ver cfg sys), TargetSyscallWf sys → PackedSegmentSimSpec host.machine packedSemantics ir sys
  units : ∀ (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s art ver cfg sys) (hsys : TargetSyscallWf sys) (pc : Nat), (sim s host hsys).endsUnit pc = true
  accepts : ∀ (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s art ver cfg sys) (hsys : TargetSyscallWf sys) {vm : VmState}
    {m : ArmHostedState}, EntryState ir vm → Entered host vm m → (sim s host hsys).entryRel { vm := vm } m
  loads : ∀ (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s art ver cfg sys) (hsys : TargetSyscallWf sys)
    {st : PackedIrState} {m : ArmHostedState}, (sim s host hsys).entryRel st m → codeLoaded s m art
  /-- What the C caller finds: the results in the context, and after `ok` the guest's memory. -/
  holds : ∀ (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s art ver cfg sys) (hsys : TargetSyscallWf sys)
    {code : ExitCode} {vm : VmState} {m : ArmHostedState}, (sim s host hsys).haltRel code vm m → ObservedAs host.env (s.fb + 192#64) s.ra code vm m.1
  /-- After `ok` the host's own side has the guest's return data. -/
  side : ∀ (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s art ver cfg sys) (hsys : TargetSyscallWf sys),
    ∀ {vm : VmState} {m : ArmHostedState}, (sim s host hsys).haltRel .ok vm m → m.2 = .of vm

/-- After `ok` the guest's final memory is in the caller's hands, and its return data on the host's side. -/
theorem AdequateImage.final {art : CompiledArtifact} {ver : Version} {cfg : AgaveConfig} {ir : PackedIrProg} (A : AdequateImage art ver cfg ir)
    (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s art ver cfg sys) (hsys : TargetSyscallWf sys)
    {vm : VmState} {m : ArmHostedState} (h : (A.sim s host hsys).haltRel .ok vm m) : HostReads host.env vm.mem m.1 ∧ m.2 = .of vm :=
  ⟨(A.holds s host hsys h).2 rfl, A.side s host hsys h⟩

/-- The results as the context's fields give them. -/
theorem AdequateImage.observes {art : CompiledArtifact} {ver : Version} {cfg : AgaveConfig} {ir : PackedIrProg} (A : AdequateImage art ver cfg ir)
    (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s art ver cfg sys) (hsys : TargetSyscallWf sys)
    {code : ExitCode} {vm : VmState} {m : ArmHostedState} (h : (A.sim s host hsys).haltRel code vm m) :
    atCleanReturn s m ∧ (code ≠ .syscallAbort → readExitCode s m = code.toUInt32) ∧ (code = .syscallAbort → readExitCode s m ≠ 0) ∧ readRemCu s m = vm.cu ∧
    readHaltPc s m = vm.pc.toUInt64 ∧ (code = .ok → readRetR0 s m = vm.getReg 0) := observed_reads host.ctx (A.holds s host hsys h).1

def ofFor {ir : PackedIrProg} {plan : MachPlan} (A : AdequateFor ir plan) : AdequateImage (compileArm64 ir plan) ir.version ir.cfg ir :=
  ⟨fun s => A.sim s, fun s => A.units s, fun s => A.accepts s, fun s => A.loads s, fun s => A.holds s, fun s => A.side s⟩

/-- **What the compiler makes of a program is adequate**, if it makes anything. -/
def targetAdequate {ir : PackedIrProg} {plan : MachPlan} (wf : TargetIrWf ir) (canon : LaidPlanWf packedSemantics ir plan) (hcode : (compileLaid ir plan).code.size ≠ 0)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) :
    AdequateImage (compileLaid ir plan) ir.version ir.cfg ir policy :=
  have h := compiled_reach hcode
  compile_fast h ▸ ofFor (laidAdequate wf canon h policy)

/-! ## 4. Both pipelines -/

/-- The compiled program: the text as it is, or through a pipeline. -/
def runPreset : Option OptPreset → PackedIrProg → PackedIrProg
  | none, p => p
  | some o, p => o.pass.run p

section
variable {ver : Version} {text : ByteArray} {entry : Nat} {cfg : AgaveConfig} {prog : VerifiedProgram}

theorem runPreset_header (o : Option OptPreset) (p : PackedIrProg) : SameHeader (runPreset o p) p ∧ (runPreset o p).entryPc = p.entryPc := by
  rcases o with _ | o
  · exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  · exact o.header p

/-- **Every program of either pipeline is adequate**, and every verified text without the optimizer: of every version, entered anywhere, with every
    block the optimizer makes, laid out in the order of any hint. No coverage check is left as a hypothesis. -/
def pipeline_adequate (hcfg : TargetConfigWf cfg) (h : verifyProgramWithConfig ver text entry cfg = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (o : Option OptPreset) (order : Array UInt32) {plan : MachPlan} (canon : LaidPlanWf packedSemantics (runPreset o (liftVerifiedProgramWithRaw prog text)) plan)
    (hcode : (compileArm64Target order (runPreset o (liftVerifiedProgramWithRaw prog text)) plan).code.size ≠ 0)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) :
    AdequateImage (compileArm64Target order (runPreset o (liftVerifiedProgramWithRaw prog text)) plan) (runPreset o (liftVerifiedProgramWithRaw prog text)).version
      (runPreset o (liftVerifiedProgramWithRaw prog text)).cfg (runPreset o (liftVerifiedProgramWithRaw prog text)) policy :=
  have wf0 := verifyProgramWithConfig_targetIrWf _ _ _ _ hcfg _ h hsz
  have wf : TargetIrWf (runPreset o (liftVerifiedProgramWithRaw prog text)) := by
    rcases o with _ | o
    · exact wf0
    · exact optPreset_targetIrWf o _ wf0 (fresh_lifted prog text)
  targetAdequate wf (laid_wf order wf canon) hcode policy

end

#trjitt_verify_axioms AdequateImage.final
#trjitt_verify_axioms laidAdequate
#trjitt_verify_axioms targetAdequate
#trjitt_verify_axioms target_small
#trjitt_verify_axioms pipeline_adequate

end Trjitt.Backend.Arm64TargetCompile
