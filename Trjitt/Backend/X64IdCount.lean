import Trjitt.Backend.X64IdFront
import Trjitt.Backend.X64IdFlat

/-!
# `DriverFits` from the size of the code

`ids_le`: a program has at most as many target ids as it has reserved ids, blocks and bytes, and 400 for
the shared stepper. `DriverFits.of_bytes` drops the id half of `DriverFits` for a plan of moderate size, and
`DriverFits.of_planned_code` asks of a planned program only its slot count and the size of its final code.
-/

namespace Trjitt.Backend.X64DriverTotal

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

attribute [local irreducible] sHot sDeopt sOoc sMid sShared sExit sFault sOverrun sEpilogue sFaultShared sOocPure
  sRefresh sLoad sStore sSyscall sExtLoad sExtStore sRunEntry sMidEntry sCore sFaultTable sPool sEnd hotStart hot

section Count
variable (ir : PackedIrProg) (inp : X64Stream.Input)

/-- **The ids of a program are paid for by its bytes.** -/
theorem ids_le : (sEnd ir inp).targetOffs.size ≤
    fixedIds ir inp + inp.headers.size + (sEnd ir inp).cb.bytes.size + 400 := by
  have h1 := ids_fault ir inp
  have f1 := flat_front ir inp
  have k1 : (sCore ir inp).targets.skip = 0 := by
    rw [core_targets, f1.targets]; exact skip_fault ir inp
  have a1 : Flat (sCore ir inp) (sFaultTable ir inp) := by
    unfold sFaultTable; exact .of (reach_faultTable _ k1) (by unfold faultTablePhase; exact label_size _ _ _)
  have k2 : (sFaultTable ir inp).targets.skip = 0 := by rw [a1.targets]; exact k1
  have a2 : Flat (sFaultTable ir inp) (sPool ir inp) := by
    unfold sPool; exact .of (reach_pool _ k2) (by unfold poolPhase; exact label_size _ _ _)
  have k3 : (sPool ir inp).targets.skip = 0 := by rw [a2.targets]; exact k2
  have a3 : Flat (sPool ir inp) (sEnd ir inp) := by
    unfold sEnd; exact .of (reach_pcTable _ _ _ k3) (by
    unfold pcTablePhase
    dsimp only
    split
    · exact label_size _ _ _
    · exact mark_size _ _)
  have h3 := (a1.trans a2).trans a3
  have h4 := h3.size
  have h5 := h3.bytes
  have h6 := f1.size
  have h7 := f1.bytes
  have h8 : (sCore ir inp).targetOffs.size + (sMidEntry ir inp).cb.bytes.size ≤
    (sMidEntry ir inp).targetOffs.size + (sCore ir inp).cb.bytes.size + 400 := by unfold sCore; exact core_pay ir inp _ _
  omega

end Count

/-- **The id half of `DriverFits` follows from the byte half**, for a plan of fewer than `2 ^ 30` slots,
    blocks and descriptors together. -/
theorem DriverFits.of_bytes {ir : PackedIrProg} {plan : MachPlan}
    (hb : (compileX64CodeBuf ir plan).1.bytes.size < 2 ^ 31)
    (hn : ir.numSlots + plan.blocks.size + plan.coldOocDescs.size < 2 ^ 30) : DriverFits ir plan := by
  refine ⟨hb, ?_⟩
  have h := ids_le ir (drvInp plan)
  have e1 : (compileX64CodeBuf ir plan).2.size = (sEnd ir (drvInp plan)).targetOffs.size := by
    rw [compiled_offs]; exact (finalOffs_spec ir _ _).1
  have e2 : (sEnd ir (drvInp plan)).cb.bytes.size = (compileX64CodeBuf ir plan).1.bytes.size := by
    rw [(compiled_cb ir plan).1]
  have e3 : (drvInp plan).headers.size = plan.blocks.size := MachPlanSliceProofs.ofPlan_headers_size plan
  have e4 : fixedIds ir (drvInp plan) = ir.numSlots + 20 + plan.coldOocDescs.size := rfl
  rw [e1]
  omega

/-! ## Planned programs -/

theorem planned_descs_le (ir : PackedIrProg) (cfg : CfgSummary) (live : Option BitSet) :
    ∀ rem i blks oocs faults d, oocs.size ≤ blks.size →
      (buildMachBlocksLoop ir cfg live rem i blks oocs faults d).2.1.size ≤
        (buildMachBlocksLoop ir cfg live rem i blks oocs faults d).1.size
  | 0, _, _, _, _, _, h => h
  | rem + 1, i, blks, oocs, faults, d, h => by
    unfold buildMachBlocksLoop
    split
    · dsimp only
      split
      · refine planned_descs_le ir cfg live rem (i + 1) _ _ _ _ ?_
        rw [Array.size_push]
        show (if _ then oocs.push _ else oocs).size ≤ _
        split
        · rw [Array.size_push]; omega
        · omega
      · exact planned_descs_le ir cfg live rem (i + 1) _ _ _ _ h
    · exact h

/-- A planned program has no more blocks, and no more descriptors, than slots. -/
theorem planned_sizes (ir : PackedIrProg) (cfg : CfgSummary) (hir : PackedIrWf ir) (hn : ir.numSlots < 2 ^ 32) :
    (buildMachPlan ir cfg).blocks.size ≤ ir.numSlots ∧
      (buildMachPlan ir cfg).coldOocDescs.size ≤ (buildMachPlan ir cfg).blocks.size := by
  refine ⟨?_, planned_descs_le (Reach.directView ir) (directBounds (Reach.directView ir) cfg) _ _ 0 #[] #[] #[] 0
    (Nat.le_refl _)⟩
  by_cases h0 : (buildMachPlan ir cfg).blocks.size = 0
  · omega
  have hi : (buildMachPlan ir cfg).blocks.size - 1 < (buildMachPlan ir cfg).blocks.size := by omega
  have h1 := planned_index_le ir cfg hn _ hi
  have h2 := (buildMachPlan_wf ir cfg hir hn).blocks_cov _ (Array.getElem_mem_toList hi)
  rw [← getElem!_pos (buildMachPlan ir cfg).blocks _ hi] at h2
  omega

/-- **`DriverFits` for a planned program**, from its slot count and the size of its final code. -/
theorem DriverFits.of_planned_code (ir : PackedIrProg) (cfg : CfgSummary) (hir : PackedIrWf ir)
    (hn : 3 * ir.numSlots < 2 ^ 30) (hcode : 3 * (compileX64 ir (buildMachPlan ir cfg)).code.size < 2 ^ 31) :
    DriverFits ir (buildMachPlan ir cfg) := by
  obtain ⟨h1, h2⟩ := planned_sizes ir cfg hir (by omega)
  refine .of_bytes ?_ (by omega)
  have h3 := finalize_size_ge (compileX64CodeBuf ir (buildMachPlan ir cfg)).1
    (compileX64CodeBuf ir (buildMachPlan ir cfg)).2 (mkFixedTargets ir.numSlots).pcTable
  exact Nat.lt_of_le_of_lt h3 hcode

#trjitt_verify_axioms ids_le
#trjitt_verify_axioms DriverFits.of_bytes
#trjitt_verify_axioms DriverFits.of_planned_code

end Trjitt.Backend.X64DriverTotal
