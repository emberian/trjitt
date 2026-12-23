import Trjitt.Backend.X64Cover
import Trjitt.Backend.X64Safe
import Trjitt.Backend.X64CoverCheck
import Trjitt.Backend.VerifiedTarget
import Trjitt.Backend.TargetAdequacy
import Trjitt.Backend.X64IrWf
import Trjitt.Backend.X64IdCount
import Trjitt.Backend.X64FlatCover

set_option autoImplicit false
namespace Trjitt.Backend.X64Safe

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64SliceSim Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64AdequacyBundle Trjitt.Backend.X64Adequacy Trjitt.Backend.LowerSim Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64CoverCheck
open Trjitt.Backend.X64ColdBroke
open Trjitt.Backend.X64PlannerCover (planOf planIn planIn_empty)

/-! ## Every program has a covered image -/

theorem laidWf (order : Array UInt32) {ir : PackedIrProg} (h : TargetIrWf ir) : LaidPlanWf packedSemantics ir (planIn order ir) :=
  buildMachPlan_laidWf ir h.toPackedIrWf h.numSlots_lt order

/-- **A program with all its memory operations written out is covered**, in any order of its blocks. -/
theorem flat_cover (order : Array UInt32) {ir : PackedIrProg} (h : TargetIrWf ir) (he : (ir.getSlot ir.entryPc == .empty) = false)
    (hf : DriverFits (lowerIr ir true fun _ => true) (planIn order (lowerIr ir true fun _ => true))) :
    Covered (lowerIr ir true fun _ => true) (planIn order (lowerIr ir true fun _ => true)) (fastOf ir) ∧
      ∀ i, i < (planIn order (lowerIr ir true fun _ => true)).blocks.size → ColdOk (lowerIr ir true fun _ => true) (planIn order (lowerIr ir true fun _ => true)) i := by
  have H := lowerIr_hdr (deep := true) (pick := fun _ => true) h.slotsSize
  have wf : TargetIrWf (lowerIr ir true fun _ => true) := lowerIr_targetIrWf h
  have P := X64FlatCover.flat_of_lower h
  have entry : ((lowerIr ir true fun _ => true).getSlot (lowerIr ir true fun _ => true).entryPc == .empty) = false := by
    rw [H.entry, lowerIr_slot h.slotsSize, lowerAt_empty]; exact he
  refine X64FlatCover.covered_of_flat wf (laidWf order wf) P entry hf
    (fun hv => wf.frameSafe (by rw [H.version]; simpa using hv)) fun hc => ?_
  exact X64PlannerCover.midOk_of_plan wf (buildBlockBoundsCfg_callFlagsWf _) entry hc fun pc _ _ =>
    X64PlannerCover.certs_of_hint (X64FlatCover.flat_hint wf (wf.heads entry) P) _

theorem canon_fits (order : Array UInt32) {ir : PackedIrProg} (h : TargetIrWf ir) (hcode : 3 * (compileX64 ir (planIn order ir)).code.size < 2 ^ 31) :
    LaidPlanWf packedSemantics ir (planIn order ir) ∧ DriverFits ir (planIn order ir) :=
  ⟨laidWf order h, .of_planned_code _ _ h.toPackedIrWf (by have := h.slots_lt; omega) hcode⟩

def acceptedImage (order : Array UInt32) {ir : PackedIrProg} (h : TargetIrWf ir) (ha : accepts ir (planIn order ir) = true)
    (hcode : 3 * (compileX64 ir (planIn order ir)).code.size < 2 ^ 31) : SafeImage ir (compileX64 ir (planIn order ir)) :=
  have W := canon_fits order h hcode
  if he : (ir.getSlot ir.entryPc == .empty) = true then .ofAdequate (X64EmptyEntry.emptyEntry_adequate h W.1 W.2 he)
  else .ofAdequate (adequateFor (covered_of_check h W.1 W.2 (fun hv : fastOf ir = true => h.frameSafe (by simpa using hv)) (by unfold accepts at ha; simpa [he] using ha)))

/-- Writing operations out leaves an instruction at the entry. -/
theorem entry_written {ir : PackedIrProg} (h : TargetIrWf ir) (he : (ir.getSlot ir.entryPc == .empty) = false) (deep : Bool) (pick : Nat → Bool) :
    ((lowerIr ir deep pick).getSlot (lowerIr ir deep pick).entryPc == .empty) = false := by
  rw [(lowerIr_hdr (deep := deep) (pick := pick) h.slotsSize).entry, lowerIr_slot h.slotsSize, lowerAt_empty]; exact he

/-- An image of `ir` with memory operations written out is one of `ir`. -/
def ofWritten {ir : PackedIrProg} (h : TargetIrWf ir) (he : (ir.getSlot ir.entryPc == .empty) = false) {deep : Bool} {pick : Nat → Bool} {art : CompiledArtifact}
    (A : SafeImage (lowerIr ir deep pick) art) : SafeImage ir art :=
  .ofLowered (lowerIr_lowered h.toPackedIrWf h.operands h.tails) h (h.heads he) (X64Native.windowless h) A

/-- However many rounds it takes. -/
def writtenImage (order : Array UInt32) : ∀ (n : Nat) {ir : PackedIrProg}, TargetIrWf ir → (ir.getSlot ir.entryPc == .empty) = false →
    3 * (compileX64 (writeOut order n ir) (planIn order (writeOut order n ir))).code.size < 2 ^ 31 →
      SafeImage ir (compileX64 (writeOut order n ir) (planIn order (writeOut order n ir)))
  | 0, _, h, he, hcode => ofWritten h he (.ofAdequate (adequateFor (flat_cover order h he (canon_fits order (lowerIr_targetIrWf h) hcode).2)))
  | n + 1, ir, h, he, hcode =>
    if ha : accepts ir (planIn order ir) = true then by
      unfold writeOut at hcode ⊢
      rw [ite_eq_left ha] at hcode ⊢
      exact acceptedImage order h ha hcode
    else by
      unfold writeOut at hcode ⊢
      rw [ite_eq_right ha] at hcode ⊢
      exact ofWritten h he (writtenImage order n (lowerIr_targetIrWf h) (entry_written h he _ _) hcode)

/-- **Every program has an adequate image**, whatever the layout hint. -/
def safeImage (order : Array UInt32) {ir : PackedIrProg} (h : TargetIrWf ir) {plan : MachPlan} (hp : CanonicalPlanWf packedSemantics ir plan)
    (hcode : 3 * (compileSafe order ir plan).code.size < 2 ^ 31) : SafeImage ir (compileSafe order ir plan) := by
  obtain rfl : plan = planOf ir := hp.eq_buildBlockBounds
  unfold compileSafe at hcode ⊢
  rw [laid_eq] at hcode ⊢
  dsimp only at hcode ⊢
  by_cases ha : accepts ir (planIn order ir) = true
  · rw [ite_eq_left ha] at hcode ⊢
    exact acceptedImage order h ha hcode
  · rw [ite_eq_right ha] at hcode ⊢
    have he : (ir.getSlot ir.entryPc == .empty) = false := by
      cases e : (ir.getSlot ir.entryPc == .empty) with
      | false => rfl
      | true => exact absurd (by unfold accepts; rw [e]; rfl) ha
    exact ofWritten h he (writtenImage order 4 (lowerIr_targetIrWf h) (entry_written h he _ _) hcode)

/-- **The x86-64 backend with layout hints**, which may come from anywhere: `order` is any function of the program. -/
@[instance_reducible] def targetIn (order : PackedIrProg → Array UInt32) : VerifiedTarget Site HostedState packedSemantics where
  Host := Host
  hostMachine := fun h => h.machine
  codeLoaded := codeLoaded
  codeFits := codeFits
  compile := fun _ ir => compileSafe (order ir) ir
  compile_sim := fun s _ _ _ host hir hp hsys hf => (safeImage _ hir hp hf).sim s host hsys
  adequacy := {
    archWf := SiteWf
    archWf_inhabited := ⟨_, siteWf_inhabited X64Target.arch⟩
    abiEntryRel := fun h vm m => Entered h vm m
    atCleanReturn := fun s m => atCleanReturn s.abi m.1.1
    readExitCode := fun s m => readExitCode s.abi m.1.1
    readRemCu := fun s m => readRemCu s.abi m.1.1
    readHaltPc := fun s m => readHaltPc s.abi m.1.1
    readRetR0 := fun s m => readRetR0 s.abi m.1.1
    codeFits_of_small := fun s art _ h => codeFits_of_small s art h
    abi_entry_nonvacuous := fun s ir plan _ _ hs hir hp hsys _ hm hr hS hsz =>
      (safeImage _ hir hp (codeFits_of_small s _ hsz)).nonvacuous s hs hsys hm hr hS hsz
    abi_entry_loads_code := fun _ _ _ e => e.loaded
    sim_accepts_abi_entry := fun s _ _ _ host hir hp hsys hf _ _ he e => (safeImage _ hir hp hf).accepts s host hsys he e
    entry_loads_code := fun s _ _ _ host hir hp hsys hf _ _ h => (safeImage _ hir hp hf).loads s host hsys h
    sim_observes_halt := fun s _ _ _ host hir hp hsys hf _ _ _ h => (safeImage _ hir hp hf).observes s host hsys h }

/-- **The x86-64 backend.** -/
@[instance_reducible] instance target : VerifiedTarget Site HostedState packedSemantics := targetIn fun _ => #[]

#trjitt_verify_axioms targetIn
#trjitt_verify_axioms target

end Trjitt.Backend.X64Safe
