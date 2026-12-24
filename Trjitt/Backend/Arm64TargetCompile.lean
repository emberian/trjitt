import Trjitt.Backend.X64PlannedCover
import Trjitt.Backend.Arm64Cover
import Trjitt.Backend.Arm64AdequacyBundle
import Trjitt.Backend.RunTransfer
import Trjitt.Backend.Arm64PlannedCover
import Trjitt.Backend.TextImage
import Trjitt.Ir.ReturnData
import Trjitt.Backend.X64LiftedText

/-!
# The ARM64 compiler is adequate for every program of both pipelines

`laidAdequate`: any well-formed program without a comparison of two keys at once, planned in the order of any hint, once its branches reach. No block of it is looked at.
`compileArm64Target` compiles such a program as the optimizer left it. Any other is compiled from its text, without the optimizer. That the program came from its text is computed and not assumed: `recover`
verifies the text again, and compares the program with what the pipelines make of it.
If a branch does not reach there either, the compiler gives no image. So an image is adequate because it is there: `targetAdequate` asks for nothing else.
`pipeline_adequate`: every verified text, of every version, without the optimizer or through either pipeline.
-/

namespace Trjitt.Backend.Arm64TargetCompile

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Relocation
open Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64CoverCheck Trjitt.Backend.Arm64AdequacyBundle
open Trjitt.Backend.Arm64PlannedCover
open Trjitt.Backend.X64PlannerCover (planOf planIn Plain lifted_plain)
open Trjitt.Backend.RunTransfer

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

/-- **Every program without a comparison of two keys is adequate**, once its branches reach. -/
def laidAdequate {ir : PackedIrProg} {plan : MachPlan} (wf : TargetIrWf ir) (canon : LaidPlanWf packedSemantics ir plan) (nokey : ∀ q, q < ir.numSlots → (ir.getSlot q).isKey = false)
    (fits : outputB ir plan = true) : AdequateFor ir plan :=
  if he : (ir.getSlot ir.entryPc == .empty) = true then
    have F := output_fits fits
    emptyAdequate wf canon.toMachPlanWf he ⟨Nat.lt_trans F.1 (by decide), F.2.1⟩ F.2.2
  else adequateFor (covered_of_laid wf canon (Bool.eq_false_iff.mpr he) nokey fits)

/-! ## 2. Where a program came from -/

theorem sameB_iff {p q : PackedIrProg} : sameB p q = true ↔ p = q := by
  constructor
  · intro h
    simp only [sameB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    obtain ⟨v, c, e, n, s, ⟨b, l⟩, r⟩ := p
    obtain ⟨v', c', e', n', s', ⟨b', l'⟩, r'⟩ := q
    dsimp only at *
    subst h1 h2 h3 h4 h5 h6 h7 h8; rfl
  · rintro rfl; simp [sameB]

/-- What `recover` finds. -/
structure Source (ir b : PackedIrProg) : Prop where
  version : ir.version = b.version
  cfg     : ir.cfg = b.cfg
  entry   : ir.entryPc = b.entryPc
  wf      : TargetIrWf b
  plain   : Plain b
  runs    : ∀ sys, SyscallPcWf sys → RunsAs ir b sys

theorem recover_source {ir b : PackedIrProg} (wf : TargetIrWf ir) (h : recover ir = some b) : Source ir b := by
  unfold recover at h
  cases hv : verifyProgramWithConfig ir.version ir.rawText ir.entryPc ir.cfg with
  | error e => rw [hv] at h; cases h
  | ok prog =>
    rw [hv] at h
    dsimp only at h
    split at h
    · rename_i hm
      cases h
      obtain ⟨h1, h2, h3, -⟩ := verifyProgramWithConfig_raw_operandOk hv
      have hn : ir.rawText.size / 8 < 2 ^ 23 := by
        have := wf.slots_lt
        rw [wf.toPackedIrWf.rawSize, Nat.mul_div_cancel_left _ (by decide)]; exact this
      have hw := verifyProgramWithConfig_targetIrWf _ _ _ _ ⟨wf.noGaps, wf.callDepth_pos, wf.callDepth_lt, wf.frameSize_lt⟩ _ hv hn
      have hr : ∀ sys, SyscallPcWf sys → RunsAs ir (liftVerifiedProgramWithRaw prog ir.rawText) sys := fun sys hs fuel vm he => by
        generalize liftVerifiedProgramWithRaw prog ir.rawText = b at hm he
        simp only [madeB, Bool.or_eq_true, sameB_iff] at hm
        rcases hm with e | e | e <;> rw [e]
        · exact OutcomeObsEq.refl _
        · exact OptPreset.quick.pass.sound b sys hs fuel vm he
        · exact OptPreset.full.pass.sound b sys hs fuel vm he
      exact ⟨h1.symm, h2.symm, by
        generalize liftVerifiedProgramWithRaw prog ir.rawText = b at hm
        simp only [madeB, Bool.or_eq_true, sameB_iff] at hm
        rcases hm with e | e | e
        · exact congrArg _ e
        · exact (congrArg _ e).trans (OptPreset.quick.pass.entryPc_eq b)
        · exact (congrArg _ e).trans (OptPreset.full.pass.entryPc_eq b), hw, lifted_plain hv, hr⟩
    · cases h

/-! ## 3. The compiler -/

theorem compile_fast {order : Array UInt32} {ir : PackedIrProg} {plan : MachPlan} (h : (keyFree ir && outputB ir plan) = true) : compileLaid order ir plan = compileArm64 ir plan := by
  unfold compileLaid; rw [ite_eq_left h]

theorem compile_source {order : Array UInt32} {ir b : PackedIrProg} {plan : MachPlan} (h : (keyFree ir && outputB ir plan) = false) (hr : recover ir = some b)
    (hb : outputB b (planIn order b) = true) : compileLaid order ir plan = compileArm64 b (planIn order b) := by
  unfold compileLaid imageB; rw [ite_eq_right (by rw [h]; decide), hr]; dsimp only; rw [ite_eq_left hb]

/-- An image comes from the program itself, or from its text, and its branches reach. -/
theorem compiled_from {order : Array UInt32} {ir : PackedIrProg} {plan : MachPlan} (h : (keyFree ir && outputB ir plan) = false) (hcode : (compileLaid order ir plan).code.size ≠ 0) :
    ∃ b, recover ir = some b ∧ outputB b (planIn order b) = true := by
  unfold compileLaid imageB at hcode
  rw [ite_eq_right (by rw [h]; decide)] at hcode
  cases hr : recover ir with
  | none => rw [hr] at hcode; exact absurd rfl hcode
  | some b =>
    rw [hr] at hcode
    dsimp only at hcode
    cases hb : outputB b (planIn order b) with
    | true => exact ⟨b, rfl, hb⟩
    | false => rw [ite_eq_right (by rw [hb]; decide)] at hcode; exact absurd rfl hcode

/-- Whatever it answers is under 2 GiB. -/
theorem target_small (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : (compileArm64Target order ir plan).code.size < 2 ^ 31 := by
  unfold compileArm64Target
  generalize X64Safe.laid order ir plan = p
  unfold compileLaid imageB
  have z : refused.code.size < 2 ^ 31 := by decide
  split
  · rename_i h; exact Arm64ProgramWitness.image_fits (Bool.and_eq_true_iff.mp h).2
  · split
    · split
      · rename_i h; exact Arm64ProgramWitness.image_fits h
      · exact z
    · exact z

/-! ## 4. The bundle, for an image -/

/-- **An adequate simulation of `ir` by the image `art`**: the fields of `TargetAdequacyBundle` that speak of a program, for a host of version `ver`
    and configuration `cfg`. -/
structure AdequateImage (art : CompiledArtifact) (ver : Version) (cfg : AgaveConfig) (ir : PackedIrProg) : Type where
  sim : ∀ (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s art ver cfg sys), TargetSyscallWf sys → PackedSegmentSimSpec host.machine packedSemantics ir sys
  units : ∀ (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s art ver cfg sys) (hsys : TargetSyscallWf sys) (pc : Nat), (sim s host hsys).endsUnit pc = true
  accepts : ∀ (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s art ver cfg sys) (hsys : TargetSyscallWf sys) {vm : VmState}
    {m : ArmHostedState}, EntryState ir vm → Entered host vm m → (sim s host hsys).entryRel { vm := vm } m
  loads : ∀ (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s art ver cfg sys) (hsys : TargetSyscallWf sys)
    {st : PackedIrState} {m : ArmHostedState}, (sim s host hsys).entryRel st m → codeLoaded s m art
  /-- What the C caller finds: the results in the context, and after `ok` the guest's memory. -/
  holds : ∀ (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s art ver cfg sys) (hsys : TargetSyscallWf sys)
    {code : ExitCode} {vm : VmState} {m : ArmHostedState}, (sim s host hsys).haltRel code vm m → ObservedAs sys host.env (s.fb + 192#64) s.ra code vm m.1
  /-- After `ok` the host's own side has the guest's return data. -/
  side : ∀ (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s art ver cfg sys) (hsys : TargetSyscallWf sys), SyscallsNotOk sys → SyscallsMetered sys →
    ∀ {vm : VmState} {m : ArmHostedState}, (sim s host hsys).haltRel .ok vm m → m.2 = .of vm

/-- After `ok` the guest's final memory is in the caller's hands, and its return data on the host's side. -/
theorem AdequateImage.final {art : CompiledArtifact} {ver : Version} {cfg : AgaveConfig} {ir : PackedIrProg} (A : AdequateImage art ver cfg ir)
    (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s art ver cfg sys) (hsys : TargetSyscallWf sys) (hn : SyscallsNotOk sys) (hq : SyscallsMetered sys)
    {vm : VmState} {m : ArmHostedState} (h : (A.sim s host hsys).haltRel .ok vm m) : HostReads host.env vm.mem m.1 ∧ m.2 = .of vm :=
  ⟨(A.holds s host hsys h).2 hn rfl, A.side s host hsys hn hq h⟩

/-- The results as the context's fields give them. -/
theorem AdequateImage.observes {art : CompiledArtifact} {ver : Version} {cfg : AgaveConfig} {ir : PackedIrProg} (A : AdequateImage art ver cfg ir)
    (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s art ver cfg sys) (hsys : TargetSyscallWf sys)
    {code : ExitCode} {vm : VmState} {m : ArmHostedState} (h : (A.sim s host hsys).haltRel code vm m) :
    atCleanReturn s m ∧ (code ≠ .syscallAbort → readExitCode s m = code.toUInt32) ∧ (code = .syscallAbort → readExitCode s m ≠ 0) ∧ readRemCu s m = vm.cu ∧
    readHaltPc s m = vm.pc.toUInt64 ∧ (code = .ok → readRetR0 s m = vm.getReg 0) := observed_reads host.ctx (A.holds s host hsys h).1

def ofFor {ir : PackedIrProg} {plan : MachPlan} (A : AdequateFor ir plan) : AdequateImage (compileArm64 ir plan) ir.version ir.cfg ir :=
  ⟨fun s => A.sim s, fun s => A.units s, fun s => A.accepts s, fun s => A.loads s, fun s => A.holds s, fun s _ host hsys hn _ => A.side s host hsys hn⟩

/-- **The image of the program `ir` was made from is an image of `ir`.** -/
def ofSource {ir b : PackedIrProg} (R : Source ir b) {art : CompiledArtifact} {ver : Version} {cfg : AgaveConfig} (A : AdequateImage art ver cfg b) :
    AdequateImage art ver cfg ir where
  sim := fun s _ host hsys => transfer (A.sim s host hsys) (flat_of_plain R.plain R.wf.toPackedIrWf hsys.pcWf) (R.runs _ hsys.pcWf)
  units := fun _ _ _ _ _ => rfl
  accepts := fun s _ host hsys vm _ he e =>
    have he : EntryState b vm := he.transport R.entry.symm
    ⟨vm, 0, he, A.accepts s host hsys he e, fun K => by rw [Nat.zero_add]⟩
  loads := fun s _ host hsys _ _ ⟨_, _, _, h, _⟩ => A.loads s host hsys h
  holds := fun s _ host hsys _ _ _ ⟨_, h, o, _⟩ => by
    obtain ⟨-, o1, o2, -, o4, o3⟩ := o
    exact (A.holds s host hsys h).congr o1 o2 o4 o3
  side := fun s _ host hsys hn hq _ _ ⟨_, h, _, fuel, vm0, he, r1, r2⟩ =>
    (A.side s host hsys hn hq h).trans (X64HostOracle.HostSide.of_eq (ReturnData.same_side (fun sys hs => R.runs sys hs _ _ he) hsys.pcWf hq r1 r2)).symm

/-- **What the compiler makes of a program is adequate**, if it makes anything. -/
def targetAdequate (order : Array UInt32) {ir : PackedIrProg} {plan : MachPlan} (wf : TargetIrWf ir) (canon : LaidPlanWf packedSemantics ir plan) (hcode : (compileLaid order ir plan).code.size ≠ 0) :
    AdequateImage (compileLaid order ir plan) ir.version ir.cfg ir :=
  match hf : keyFree ir && outputB ir plan with
  | true => compile_fast (order := order) hf ▸ ofFor (laidAdequate wf canon (keyFree_sound (Bool.and_eq_true_iff.mp hf).1) (Bool.and_eq_true_iff.mp hf).2)
  | false =>
    match hr : recover ir with
    | none => absurd (compiled_from hf hcode) (by rw [hr]; rintro ⟨_, h, -⟩; cases h)
    | some b =>
      have R := recover_source wf hr
      have hb : outputB b (planIn order b) = true := by obtain ⟨c, h, hc⟩ := compiled_from hf hcode; rw [hr] at h; cases h; exact hc
      have A := ofFor (laidAdequate R.wf (planIn_laid order R.wf) (plain_keyless R.plain) hb)
      compile_source (order := order) (plan := plan) (b := b) hf hr hb ▸ (ofSource R (R.version ▸ R.cfg ▸ A))

/-! ## 5. Both pipelines -/

/-- The compiled program: the text as it is, or through a pipeline. -/
def runPreset : Option OptPreset → PackedIrProg → PackedIrProg
  | none, p => p
  | some o, p => o.pass.run p

section
variable {ver : Version} {text : ByteArray} {entry : Nat} {cfg : AgaveConfig} {prog : VerifiedProgram}

theorem runPreset_header (o : Option OptPreset) (p : PackedIrProg) : SameHeader (runPreset o p) p ∧ (runPreset o p).entryPc = p.entryPc := by
  rcases o with _ | _ | _
  · exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  · exact ⟨optimizePackedFusedFull_header p, FusedPipeline.optimizePackedFusedFull.entryPc_eq p⟩
  · exact ⟨.of_hdr (FusedPipeline.optimizePackedQuick_hdr p), FusedPipeline.optimizePackedQuick.entryPc_eq p⟩

theorem verified_entry (h : verifyProgramWithConfig ver text entry cfg = .ok prog) : prog.entryPc = entry := by
  dsimp only [verifyProgramWithConfig, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

/-- **`recover` finds the text of every program both pipelines make.** -/
theorem recover_pipeline (h : verifyProgramWithConfig ver text entry cfg = .ok prog) (o : Option OptPreset) :
    recover (runPreset o (liftVerifiedProgramWithRaw prog text)) = some (liftVerifiedProgramWithRaw prog text) := by
  obtain ⟨⟨e1, e2, e3, e4⟩, e5⟩ := runPreset_header o (liftVerifiedProgramWithRaw prog text)
  obtain ⟨h1, h2, h3, -⟩ := verifyProgramWithConfig_raw_operandOk h
  have h5 : prog.entryPc = entry := verified_entry h
  have hm : madeB (runPreset o (liftVerifiedProgramWithRaw prog text)) (liftVerifiedProgramWithRaw prog text) = true := by
    simp only [madeB, Bool.or_eq_true, sameB_iff]
    rcases o with _ | _ | _
    · exact .inl rfl
    · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)
  unfold recover
  rw [e1, e2, e4, e5]
  rw [show (liftVerifiedProgramWithRaw prog text).version = ver from h1, show (liftVerifiedProgramWithRaw prog text).cfg = cfg from h2,
    show (liftVerifiedProgramWithRaw prog text).entryPc = entry from h5, show (liftVerifiedProgramWithRaw prog text).rawText = text from rfl, h]
  dsimp only
  rw [ite_eq_left hm]

/-- **Every program of either pipeline is adequate**, and every verified text without the optimizer: of every version, entered anywhere, with every
    block the optimizer makes, laid out in the order of any hint. No coverage check is left as a hypothesis. -/
def pipeline_adequate (hcfg : TargetConfigWf cfg) (h : verifyProgramWithConfig ver text entry cfg = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (o : Option OptPreset) (order : Array UInt32) {plan : MachPlan} (canon : LaidPlanWf packedSemantics (runPreset o (liftVerifiedProgramWithRaw prog text)) plan)
    (hcode : (compileArm64Target order (runPreset o (liftVerifiedProgramWithRaw prog text)) plan).code.size ≠ 0) :
    AdequateImage (compileArm64Target order (runPreset o (liftVerifiedProgramWithRaw prog text)) plan) (runPreset o (liftVerifiedProgramWithRaw prog text)).version
      (runPreset o (liftVerifiedProgramWithRaw prog text)).cfg (runPreset o (liftVerifiedProgramWithRaw prog text)) :=
  have wf0 := verifyProgramWithConfig_targetIrWf _ _ _ _ hcfg _ h hsz
  have wf : TargetIrWf (runPreset o (liftVerifiedProgramWithRaw prog text)) := by
    rcases o with _ | _ | _
    · exact wf0
    · exact optimizePackedFusedFull_targetIrWf _ wf0 (fresh_lifted prog text)
    · exact optimizePackedQuick_targetIrWf _ wf0 (fresh_lifted prog text)
  targetAdequate order wf (laid_wf order wf canon) hcode

end

#trjitt_verify_axioms laidAdequate
#trjitt_verify_axioms recover_source
#trjitt_verify_axioms targetAdequate
#trjitt_verify_axioms target_small
#trjitt_verify_axioms recover_pipeline
#trjitt_verify_axioms pipeline_adequate

end Trjitt.Backend.Arm64TargetCompile
