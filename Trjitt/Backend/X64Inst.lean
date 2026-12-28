import Trjitt.Backend.X64Cover
import Trjitt.Backend.X64Safe
import Trjitt.Backend.VerifiedTarget
import Trjitt.Backend.TargetAdequacy
import Trjitt.Backend.X64IrWf
import Trjitt.Backend.X64IdCount
import Trjitt.Backend.X64PlannedCover

set_option autoImplicit false
namespace Trjitt.Backend.X64Safe

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64SliceSim Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64AdequacyBundle Trjitt.Backend.X64Adequacy Trjitt.Backend.X64ProgramSim
open Trjitt.Backend.X64PlannerCover (planOf planIn planIn_empty)

/-! ## Every program has a covered image -/

theorem laidWf (order : Array UInt32) {ir : PackedIrProg} (h : TargetIrWf ir) : LaidPlanWf packedSemantics ir (planIn order ir) :=
  buildMachPlan_laidWf ir h.toPackedIrWf h.numSlots_lt order

theorem canon_fits (order : Array UInt32) {ir : PackedIrProg} (h : TargetIrWf ir) (hcode : 3 * (compileX64 ir (planIn order ir)).code.size < 2 ^ 31) :
    LaidPlanWf packedSemantics ir (planIn order ir) ∧ DriverFits ir (planIn order ir) :=
  ⟨laidWf order h, .of_planned_code _ _ h.toPackedIrWf (by have := h.slots_lt; omega) hcode⟩

/-- **Every program has an adequate image**, whatever the layout hint. -/
def safeImage (order : Array UInt32) {ir : PackedIrProg} (h : TargetIrWf ir) {plan : MachPlan} (hp : CanonicalPlanWf packedSemantics ir plan)
    (hcode : 3 * (compileIn order ir plan).code.size < 2 ^ 31)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) :
    SafeImage ir (compileIn order ir plan) policy := by
  obtain rfl : plan = planOf ir := hp.eq_buildBlockBounds
  rw [compileIn_eq] at hcode ⊢
  have W := canon_fits order h hcode
  by_cases he : (ir.getSlot ir.entryPc == .empty) = true
  · exact .ofAdequate (X64EmptyEntry.emptyEntry_adequate h W.1 W.2 he)
  · exact .ofAdequate (adequateFor (X64PlannedCover.covered_of_planned h (buildBlockBoundsCfg_callFlagsWf ir) W.1 (by simpa using he) W.2))

/-- **The x86-64 backend with layout hints**, which may come from anywhere: `order` is any function of the program. -/
@[instance_reducible] def targetIn (order : PackedIrProg → Array UInt32) : VerifiedTarget Site HostedState packedSemantics where
  Host := fun s art ver cfg sys => Host s art ver cfg sys X64HostOracle.TableOk
  hostMachine := fun h => h.machine
  codeLoaded := codeLoaded
  codeFits := codeFits
  compile := fun _ ir => compileIn (order ir) ir
  compile_sim := fun s _ _ _ host hir hp hsys hf => (safeImage (policy := X64HostOracle.TableOk) _ hir hp hf).sim s host hsys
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
    abi_entry_nonvacuous := fun s ir plan _ _ hs hir hp hsys _ hu hm hr hS hsz =>
      (safeImage (policy := X64HostOracle.TableOk) _ hir hp (codeFits_of_small s _ hsz)).nonvacuous s hs hsys hu hm hr hS hsz
    abi_entry_loads_code := fun _ _ _ e => e.loaded
    sim_accepts_abi_entry := fun s _ _ _ host hir hp hsys hf _ _ he e => (safeImage (policy := X64HostOracle.TableOk) _ hir hp hf).accepts s host hsys he e
    entry_loads_code := fun s _ _ _ host hir hp hsys hf _ _ h => (safeImage (policy := X64HostOracle.TableOk) _ hir hp hf).loads s host hsys h
    sim_observes_halt := fun s _ _ _ host hir hp hsys hf _ _ _ h => (safeImage (policy := X64HostOracle.TableOk) _ hir hp hf).observes s host hsys h }

/-- **The x86-64 backend.** -/
@[instance_reducible] instance target : VerifiedTarget Site HostedState packedSemantics := targetIn fun _ => #[]

#trjitt_verify_axioms targetIn
#trjitt_verify_axioms target

end Trjitt.Backend.X64Safe
