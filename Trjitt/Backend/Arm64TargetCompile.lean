import Trjitt.Backend.X64PlannedCover
import Trjitt.Backend.Arm64Cover
import Trjitt.Backend.Arm64AdequacyBundle
import Trjitt.Backend.RunTransfer
import Trjitt.Backend.LowerSim
import Trjitt.Backend.X64NativeKey
import Trjitt.Ir.LowerWf
import Trjitt.Backend.TextImage

/-!
# An ARM64 compiler that is adequate for every program of both pipelines

`compileArm64Target` writes the bytes of `compileArm64` when the program passes the coverage check (`fastB`). When it does not, the memory operations of the
rejected blocks are written out and the check runs again (`written`), and if that does not help either, the text the program came from is compiled without the optimizer. That the program came from its text is computed and not assumed: `recover` verifies the
text again, and compares the program with what the pipelines make of it.

`targetAdequate`: what the C caller of such an image can rely on, for every program that passes or comes from its text.
`pipeline_adequate`: every verified text, of every version, without the optimizer or through either pipeline.

A program that is neither covered nor made from its text gets the image of `compileArm64`, about which nothing is said here.
-/

namespace Trjitt.Backend.Arm64TargetCompile

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Relocation
open Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64CoverCheck Trjitt.Backend.Arm64AdequacyBundle
open Trjitt.Backend.Arm64Cold (stepperB)
open Trjitt.Backend.Arm64PlainCover (planB_of_plain stepperB_of_plain one_slice edges_plain)
open Trjitt.Backend.X64PlannerCover (planOf planIn Plain lifted_plain)
open Trjitt.Backend.RunTransfer

set_option autoImplicit false

/-! ## 1. Programs the optimizer has not touched -/

/-- The plan in the order of any hint. -/
theorem planIn_laid (order : Array UInt32) {ir : PackedIrProg} (wf : TargetIrWf ir) : LaidPlanWf packedSemantics ir (planIn order ir) :=
  buildMachPlan_laidWf ir wf.toPackedIrWf wf.numSlots_lt order

theorem laid_wf (order : Array UInt32) {ir : PackedIrProg} {plan : MachPlan} (wf : TargetIrWf ir) (canon : LaidPlanWf packedSemantics ir plan) :
    LaidPlanWf packedSemantics ir (X64Safe.laid order ir plan) := by
  unfold X64Safe.laid; split
  · exact canon
  · exact planIn_laid order wf

theorem plain_frameless {ir : PackedIrProg} (P : Plain ir) : ¬ HasFrames ir := fun ⟨pc, hpc, h⟩ => by
  rcases P.slots pc hpc with e | ⟨i, e⟩ <;> rw [e] at h
  · cases h
  · cases i <;> cases h

/-- **Every such program is adequate**, for every configuration. -/
def plainAdequate {ir : PackedIrProg} (order : Array UInt32) (wf : TargetIrWf ir) (P : Plain ir) {s : Arm64Site} (hcode : codeFits s (compileArm64 ir (planIn order ir))) :
    AdequateFor ir (planIn order ir) :=
  have canon : LaidPlanWf packedSemantics ir (planIn order ir) := planIn_laid order wf
  have fits : outputB ir (planIn order ir) = true := hcode.2.elim (outputB_of_small wf canon) fun h => h _ _ rfl
  if he : (ir.getSlot ir.entryPc == .empty) = true then
    have F : Fits ir (planIn order ir) ∧ relocOk (fin ir (planIn order ir)).1 (fin ir (planIn order ir)).2 = true := by
      unfold outputB at fits
      rw [body_phases] at fits
      simp only [outputOk, Bool.and_eq_true, decide_eq_true_eq] at fits
      exact ⟨⟨Nat.lt_trans fits.1.1.1.1 (by decide), fits.1.1.1.2⟩, fits.1.1.2⟩
    emptyAdequate wf canon.toMachPlanWf he F.1 F.2
  else
    have entry := Bool.eq_false_iff.mpr he
    have mid : CallxLive ir (planIn order ir) → X64ReturnSites.MidOk ir (planIn order ir) := fun hc =>
      X64PlannedCover.mid_of_planned wf (buildBlockBoundsCfg_callFlagsWf _) entry hc
    adequateFor (covered_of_check wf canon (fun h => absurd h (plain_frameless P))
      (by unfold arm64CoverB; rw [planB_of_plain wf P entry (fun hc => (mid hc).targets), fits]; rfl)) (stepperB_of_plain wf P entry mid)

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

theorem compile_fast {order : Array UInt32} {ir : PackedIrProg} {plan : MachPlan} (h : fastB ir plan = true) : compileLaid order ir plan = compileArm64 ir plan := by
  unfold compileLaid; rw [ite_eq_left h]

theorem compile_source {order : Array UInt32} {ir b : PackedIrProg} {plan : MachPlan} (h : fastB ir plan = false) (hr : (written order 4 (writeRejected ir plan)).or (recover ir) = some b) : compileLaid order ir plan = compileArm64 b (planIn order b) := by
  unfold compileLaid; rw [ite_eq_right (by rw [h]; decide), hr]

theorem fast_covered {ir : PackedIrProg} {plan : MachPlan} (wf : TargetIrWf ir) (canon : LaidPlanWf packedSemantics ir plan) (h : fastB ir plan = true) :
    Covered ir plan ∧ stepperB ir plan = true := by
  simp only [fastB, Bool.and_eq_true] at h
  exact ⟨covered_of_check wf canon (fun hF => ⟨hF.fixed wf, wf.operands, wf.frames, wf.rawOps⟩) h.1, h.2⟩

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
  observes : ∀ (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s art ver cfg sys) (hsys : TargetSyscallWf sys)
    {code : ExitCode} {vm : VmState} {m : ArmHostedState}, (sim s host hsys).haltRel code vm m →
    atCleanReturn s m ∧ (code ≠ .syscallAbort → readExitCode s m = code.toUInt32) ∧ (code = .syscallAbort → readExitCode s m ≠ 0) ∧ readRemCu s m = vm.cu ∧
    readHaltPc s m = vm.pc.toUInt64 ∧ (code = .ok → readRetR0 s m = vm.getReg 0)

def ofFor {ir : PackedIrProg} {plan : MachPlan} (A : AdequateFor ir plan) : AdequateImage (compileArm64 ir plan) ir.version ir.cfg ir :=
  ⟨fun s => A.sim s, fun s => A.units s, fun s => A.accepts s, fun s => A.loads s, fun s => A.observes s⟩

/-- **The image of the program `ir` was made from is an image of `ir`.** -/
def ofSource {ir b : PackedIrProg} (R : Source ir b) {art : CompiledArtifact} {ver : Version} {cfg : AgaveConfig} (A : AdequateImage art ver cfg b) :
    AdequateImage art ver cfg ir where
  sim := fun s _ host hsys => transfer (A.sim s host hsys) (flat_of_plain R.plain R.wf.toPackedIrWf hsys.pcWf) (R.runs _ hsys.pcWf)
  units := fun _ _ _ _ _ => rfl
  accepts := fun s _ host hsys vm _ he e =>
    have he : EntryState b vm := he.transport R.entry.symm
    ⟨vm, 0, he, A.accepts s host hsys he e, fun K => by rw [Nat.zero_add]⟩
  loads := fun s _ host hsys _ _ ⟨_, _, _, h, _⟩ => A.loads s host hsys h
  observes := fun s _ host hsys _ _ _ ⟨_, h, o⟩ => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := A.observes s host hsys h
    obtain ⟨-, o1, o2, -, -, o3⟩ := o
    exact ⟨a1, a2, a3, a4.trans o2.symm, by rw [o1]; exact a5, fun e => (a6 e).trans (o3 e).symm⟩

/-- **An image of `ir` with memory operations written out is an image of `ir`.** -/
def ofWritten {ir : PackedIrProg} (wf : TargetIrWf ir) (he : (ir.getSlot ir.entryPc == .empty) = false) {deep : Bool} {pick : Nat → Bool} {art : CompiledArtifact}
    {ver : Version} {cfg : AgaveConfig} (A : AdequateImage art ver cfg (lowerIr ir deep pick)) : AdequateImage art ver cfg ir :=
  have h := lowerIr_lowered (deep := deep) (pick := pick) wf.toPackedIrWf wf.operands wf.tails
  have F := wf.heads he
  { sim := fun s _ host hsys => LowerSim.lowerSpec h wf F (X64Native.windowless wf) hsys.pcWf (A.sim s host hsys) (A.units s host hsys)
    units := fun _ _ _ _ _ => rfl
    accepts := fun s _ host hsys _ _ ⟨a, b, c⟩ e => ⟨A.accepts s host hsys ⟨a, by rw [h.entry]; exact b, c⟩ e, LowerSim.good_entry F ⟨a, b, c⟩⟩
    loads := fun s _ host hsys _ _ hr => A.loads s host hsys hr.1
    observes := fun s _ host hsys _ _ _ hr => A.observes s host hsys hr }

/-- A covered program starts at an instruction. -/
theorem fast_entry {ir : PackedIrProg} {plan : MachPlan} (h : fastB ir plan = true) : (ir.getSlot ir.entryPc == .empty) = false := by
  simp only [fastB, arm64CoverB, planB, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1.1.1

theorem entry_written {ir : PackedIrProg} (wf : TargetIrWf ir) {deep : Bool} {pick : Nat → Bool}
    (h : ((lowerIr ir deep pick).getSlot (lowerIr ir deep pick).entryPc == .empty) = false) : (ir.getSlot ir.entryPc == .empty) = false := by
  rwa [(lowerIr_hdr (deep := deep) (pick := pick) wf.slotsSize).entry, lowerIr_slot wf.slotsSize, lowerAt_empty] at h

/-- What the rounds end with is covered, and its image is one of the program they started from. -/
theorem written_entry (order : Array UInt32) : ∀ (n : Nat) {ir q : PackedIrProg}, TargetIrWf ir → written order n ir = some q → (ir.getSlot ir.entryPc == .empty) = false
  | 0, _, _, _, h => by cases h
  | n + 1, ir, q, wf, h => by
    unfold written at h
    split at h
    · rename_i hf; exact fast_entry hf
    · exact entry_written wf (written_entry order n (lowerIr_targetIrWf wf) h)

def writtenImage (order : Array UInt32) : ∀ (n : Nat) {ir q : PackedIrProg}, TargetIrWf ir → written order n ir = some q → AdequateImage (compileArm64 q (planIn order q)) ir.version ir.cfg ir
  | 0, _, _, _, h => absurd h (by unfold written; exact fun h => by cases h)
  | n + 1, ir, q, wf, h =>
    if hf : fastB ir (planIn order ir) = true then
      have e : ir = q := by unfold written at h; rw [ite_eq_left hf] at h; exact Option.some.inj h
      have C := fast_covered wf (planIn_laid order wf) hf
      e ▸ ofFor (adequateFor C.1 C.2)
    else
      have h' : written order n (writeRejected ir (planIn order ir)) = some q := by unfold written at h; rwa [ite_eq_right hf] at h
      have wf' : TargetIrWf (writeRejected ir (planIn order ir)) := lowerIr_targetIrWf wf
      have H := lowerIr_hdr (p := ir) (deep := true) (pick := fun pc => (rejectedBlocks ir (planIn order ir)).any fun i =>
        decide ((planIn order ir).blocks[i]!.startPc.toNat ≤ pc) && decide (pc < (planIn order ir).blocks[i]!.endPc.toNat)) wf.slotsSize
      have A : AdequateImage (compileArm64 q (planIn order q)) ir.version ir.cfg (writeRejected ir (planIn order ir)) := H.version ▸ H.cfg ▸ writtenImage order n wf' h'
      ofWritten wf (entry_written wf (written_entry order n wf' h')) A

/-- **Every program that is covered, or comes from its text, is adequate.** -/
def targetAdequate (order : Array UInt32) {ir : PackedIrProg} {plan : MachPlan} (wf : TargetIrWf ir) (canon : LaidPlanWf packedSemantics ir plan)
    (h : fastB ir plan = true ∨ (recover ir).isSome = true) {s : Arm64Site} (hcode : codeFits s (compileLaid order ir plan)) :
    AdequateImage (compileLaid order ir plan) ir.version ir.cfg ir :=
  match hf : fastB ir plan with
  | true => compile_fast (order := order) hf ▸ ofFor (adequateFor (fast_covered wf canon hf).1 (fast_covered wf canon hf).2)
  | false =>
    match hw : written order 4 (writeRejected ir plan) with
    | some q =>
      have e := compile_source (order := order) (plan := plan) (b := q) hf (by rw [hw]; rfl)
      have wf' : TargetIrWf (writeRejected ir plan) := lowerIr_targetIrWf wf
      have H := lowerIr_hdr (p := ir) (deep := true) (pick := fun pc => (rejectedBlocks ir plan).any fun i =>
        decide (plan.blocks[i]!.startPc.toNat ≤ pc) && decide (pc < plan.blocks[i]!.endPc.toNat)) wf.slotsSize
      have A : AdequateImage (compileArm64 q (planIn order q)) ir.version ir.cfg (writeRejected ir plan) := H.version ▸ H.cfg ▸ writtenImage order 4 wf' hw
      e ▸ ofWritten wf (entry_written wf (written_entry order 4 wf' hw)) A
    | none =>
      match hr : recover ir with
      | none => absurd h (by rw [hf, hr]; decide)
      | some b =>
        have R := recover_source wf hr
        have e := compile_source (order := order) (plan := plan) (b := b) hf (by rw [hw, hr]; rfl)
        have A := ofFor (plainAdequate order R.wf R.plain (e ▸ hcode))
        e ▸ (ofSource R (R.version ▸ R.cfg ▸ A))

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
    {s : Arm64Site} (hcode : codeFits s (compileArm64Target order (runPreset o (liftVerifiedProgramWithRaw prog text)) plan)) :
    AdequateImage (compileArm64Target order (runPreset o (liftVerifiedProgramWithRaw prog text)) plan) (runPreset o (liftVerifiedProgramWithRaw prog text)).version
      (runPreset o (liftVerifiedProgramWithRaw prog text)).cfg (runPreset o (liftVerifiedProgramWithRaw prog text)) :=
  have wf0 := verifyProgramWithConfig_targetIrWf _ _ _ _ hcfg _ h hsz
  have wf : TargetIrWf (runPreset o (liftVerifiedProgramWithRaw prog text)) := by
    rcases o with _ | _ | _
    · exact wf0
    · exact optimizePackedFusedFull_targetIrWf _ wf0 (fresh_lifted prog text)
    · exact optimizePackedQuick_targetIrWf _ wf0 (fresh_lifted prog text)
  targetAdequate order wf (laid_wf order wf canon) (.inr (by rw [recover_pipeline h o]; rfl)) hcode

end

#trjitt_verify_axioms plainAdequate
#trjitt_verify_axioms recover_source
#trjitt_verify_axioms targetAdequate
#trjitt_verify_axioms recover_pipeline
#trjitt_verify_axioms pipeline_adequate

end Trjitt.Backend.Arm64TargetCompile
