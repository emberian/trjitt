import Trjitt.Backend.X64BlockEntry
import Trjitt.Backend.X64ColdOoc

/-!
# Where the code of a cold descriptor lies in the final buffer

`placed_ooc` is `placed_block` for a cold descriptor.
-/

namespace Trjitt.Backend.X64Native

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64BlockRun

variable {ir : PackedIrProg} {plan : MachPlan} {j : Nat}

/-- The state behind the label of descriptor `j`. -/
abbrev copyS0 (ir : PackedIrProg) (plan : MachPlan) (j : Nat) : EmitState :=
  (sOoc ir (drvInp plan) j).markTargetHere (oocId ir (drvInp plan) j)

/-- The state behind descriptor `j`. -/
abbrev copyS1 (ir : PackedIrProg) (plan : MachPlan) (j : Nat) : EmitState := sOoc ir (drvInp plan) (j + 1)

theorem copy_walk (B : Nat) : Walk B (copyS0 ir plan j) (copyS1 ir plan j) := walk_emitX64ColdOocDesc B ir (drvInp plan).info _ _ _

/-- A guest label bound in front of the descriptors is final. -/
theorem ooc_bound (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) (hj : j < plan.coldOocDescs.size) (tgt : Nat)
    (hne : (copyS0 ir plan j).targetOffs[jumpId ir tgt]! ≠ 0) :
    (compileX64CodeBuf ir plan).2[jumpId ir tgt]! = (copyS0 ir plan j).targetOffs[jumpId ir tgt]! := by
  have hfi := fixedIds_lt h
  have hj' : j ≤ (drvInp plan).info.coldOocDescs.size := Nat.le_of_lt hj
  have hid : jumpId ir tgt < fixedIds ir (drvInp plan) := by unfold jumpId fixedIds; split <;> omega
  have hlow : jumpId ir tgt < ir.numSlots + 20 := by unfold jumpId; split <;> omega
  have hD : Small (sDeopt ir (drvInp plan)) := small_ooc h (i := 0) (Nat.zero_le _)
  have gH := good_hot h (Nat.le_refl (drvInp plan).headers.size)
  have gO := good_ooc h hj'
  have h1 := oocW ir (drvInp plan) 0 j
  rw [Nat.zero_add] at h1
  have e : (copyS0 ir plan j).targetOffs[jumpId ir tgt]! = (sHot ir (drvInp plan)).targetOffs[jumpId ir tgt]! := by
    rw [mark_offs _ _ gO.skip, set!_get!_ne _ (by rw [oocId_toNat ir _ hfi hj]; omega),
      h1.keep (small_ooc h hj') (good_ooc h (Nat.zero_le _)) _ hid (fun ⟨k, _, hk, ek⟩ => by
        rw [oocId_toNat ir _ hfi (by omega)] at ek; omega)]
    exact (deoptW ir (drvInp plan)).keep hD gH _ hid
  rw [e] at hne ⊢
  have h0 := hotW ir (drvInp plan) 0 (drvInp plan).headers.size
  rw [Nat.zero_add] at h0
  have hS0 := small_hot h (Nat.le_refl (drvInp plan).headers.size)
  have hbound : ∃ k, 0 ≤ k ∧ k < (drvInp plan).headers.size ∧ jumpId ir tgt = ((drvInp plan).block k).startPc.toNat :=
    Classical.byContradiction fun hno => hne (by
      show (hot ir (drvInp plan) (drvInp plan).headers.size).1.targetOffs[jumpId ir tgt]! = 0
      rw [h0.keep hS0 (hotStart_good ir _ (h0.small hS0)) _ hid hno]
      exact hotStart_get ir _ _)
  obtain ⟨k, _, hk, ek⟩ := hbound
  have hkn := hs.lt k hk
  have hend := hot_keep h (Nat.le_refl (drvInp plan).headers.size) hid (fun j h1 h2 _ => by omega) (by omega) (by omega) (not_at_lt (by omega))
  rw [final_get (Or.inr (by rw [hend]; exact hne)), hend]; rfl

/-- **The emission of descriptor `j` lies in the final buffer.** -/
theorem placed_ooc (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) (hj : j < plan.coldOocDescs.size) :
    Placed (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      (drvTargets ir (drvInp plan)) (fixedIds ir (drvInp plan)) (dynEnd ir plan) (copyS0 ir plan j) (copyS1 ir plan j) := by
  have hj' : j + 1 ≤ (drvInp plan).info.coldOocDescs.size := hj
  have w := copy_walk (ir := ir) (plan := plan) (j := j) (fixedIds ir (drvInp plan))
  have hS := small_ooc h hj'
  have hG := (good_ooc h (Nat.le_of_lt hj)).mark (small_mark (w.small hS)).2 (oocId ir (drvInp plan) j)
  have h5 := oocW ir (drvInp plan) (j + 1) ((drvInp plan).info.coldOocDescs.size - (j + 1))
  rw [Nat.add_sub_cancel' hj'] at h5
  have h7 := restW ir (drvInp plan)
  refine ⟨hG, by rw [markTargetHere_targets]; exact X64ColdOoc.sOoc_targets ir _ j, hS, ext_compiled h (w.good hS hG).wf (grew_ooc h hj'),
    Nat.le_trans h5.size h7.size, h.bytes, fun tgt => ?_, fun s h0 h1 => ?_⟩
  · have e := jumpId_eq h (T := drvTargets ir (drvInp plan)) rfl tgt
    obtain ⟨j1, j2, j3⟩ := compiled_jump h tgt
    refine ⟨?_, by rw [e]; exact j1, by rw [e]; exact j2, by rw [e]; exact j3, by rw [e]; exact ooc_bound h hs hj tgt⟩
    rw [e]; unfold jumpId fixedIds; split <;> omega
  · exact inside_before h (h0.good (h1.small hS) hG).wf ((h1.cb.trans (h5.cb.trans h7.cb)).trans (fault_to_ooc h))

/-- The stubs the copy asks for are emitted. -/
theorem copy_tasks (hj : j < plan.coldOocDescs.size) : TasksLe (copyS1 ir plan j) (sExit ir (drvInp plan)) := by
  have hj' : j + 1 ≤ (drvInp plan).info.coldOocDescs.size := hj
  have h5 := oocW ir (drvInp plan) (j + 1) ((drvInp plan).info.coldOocDescs.size - (j + 1))
  rw [Nat.add_sub_cancel' hj'] at h5
  exact h5.tasks.trans (exitW ir (drvInp plan)).tasks

#trjitt_verify_axioms placed_ooc

end Trjitt.Backend.X64Native
