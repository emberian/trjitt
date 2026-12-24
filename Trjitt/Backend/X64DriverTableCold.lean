import Trjitt.Backend.X64DriverPhases

/-!
# Cold emission binds only its own ids

`Walk` for the cold phases of the driver: deopt slices, the per-block out-of-compute stepper,
the shared probe and call stubs, and the exit and fault stubs. An out-of-compute descriptor
binds one id below `B`, its own.
-/

namespace Trjitt.Backend.X64DriverTotal

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

/-! ## Folds over a state's own tasks -/

theorem walk_list_foldl_mem {B : Nat} {s : EmitState} {α : Type} (f : EmitState → α → EmitState)
    (l : List α) (hf : ∀ t a, a ∈ l → Walk B s t → Walk B s (f t a)) (t : EmitState)
    (h : Walk B s t) : Walk B s (l.foldl f t) := by
  induction l generalizing t with
  | nil => exact h
  | cons a l ih =>
    exact ih (fun t b hb => hf t b (List.mem_cons_of_mem _ hb)) (f t a)
      (hf t a List.mem_cons_self h)

theorem walk_array_foldl_mem {B : Nat} {s : EmitState} {α : Type}
    (f : EmitState → α → EmitState) (l : Array α)
    (hf : ∀ t a, a ∈ l → Walk B s t → Walk B s (f t a)) (t : EmitState)
    (h : Walk B s t) : Walk B s (l.foldl f t) := by
  rw [← Array.foldl_toList]
  exact walk_list_foldl_mem f l.toList (fun t a ha => hf t a (Array.mem_toList_iff.mp ha)) t h

/-! ## Deopt slices -/

theorem walk_deoptNext {B : Nat} {s : EmitState} (ir : PackedIrProg) (inp : X64Stream.Input)
    (t : ColdDeoptTask) (st : EmitState) [h : Walk B s st] (ht : DynAt B s t.targetId)
    (hr : DynAt B s t.rejoinTgt) :
    Walk B s (deoptNext ir inp t st) := by
  haveI := ht.all
  haveI := hr.all
  unfold deoptNext
  simp only [Id.run_pure, Id.run_bind]
  (repeat' split) <;> (simp only [Id.run_pure]; infer_instance)

theorem walk_deoptPhase (B : Nat) (ir : PackedIrProg) (inp : X64Stream.Input) (st : EmitState) :
    Walk B st (deoptPhase ir inp st) := by
  unfold deoptPhase
  refine walk_array_foldl_mem _ _ (fun u t ht hu => ?_) _ (Walk.refl B st)
  haveI := hu
  exact walk_deoptNext ir inp t u ⟨fun _ hg => (hg.ids.deopt t ht).1⟩ ⟨fun _ hg => (hg.ids.deopt t ht).2⟩

/-! ## Out-of-compute descriptors -/

theorem walk_rungAt_self {B : Nat} (t : EmitState) (k pc : Nat) : Walk B t (t.rungAt k pc) := by
  unfold EmitState.rungAt; simp only [withTargets_eq]; infer_instance

theorem walk_rungs_self {B : Nat} (t : EmitState) (f : Nat → Nat) : ∀ n, Walk B t (t.rungs f n)
  | 0 => .refl _ _
  | n + 1 => (walk_rungs_self t f n).trans (walk_rungAt_self (t.rungs f n) (n + 1) (f (n + 1)))

theorem walk_ladder_self {B : Nat} (t : EmitState) (f : Nat → Nat) (n : Nat) : Walk B t (t.ladder f n) := by
  unfold EmitState.ladder
  split
  · rw [withTargets_eq]; infer_instance
  · exact walk_rungs_self t f n

instance walk_ladder {B : Nat} {s : EmitState} (t : EmitState) (f : Nat → Nat) (n : Nat) [h : Walk B s t] : Walk B s (t.ladder f n) := h.trans (walk_ladder_self t f n)

instance walk_tick {B : Nat} {s : EmitState} (t : EmitState) (pc : Nat) [h : Walk B s t] : Walk B s (t.tick pc) := by unfold EmitState.tick; infer_instance

instance len_ladder {s : EmitState} (t : EmitState) (f : Nat → Nat) (n : Nat) [h : Len s t] : Len s (t.ladder f n) :=
  h.walk (B := 0) (walk_ladder_self t f n)


theorem walk_coldOocGo {B : Nat} {s : EmitState} (ir : PackedIrProg) (plan : MachPlan)
    (ePc : Nat) (targets : FixedTargets) :
    ∀ (fuel pc : Nat) (st : EmitState), Walk B s st →
      Walk B s (emitX64ColdOocDesc.go ir plan ePc targets pc fuel st)
  | 0, pc, st, h => by
    rw [emitX64ColdOocDesc.go]; exact h
  | fuel + 1, pc, st, h => by
    haveI := h
    haveI ih : ∀ (pc' : Nat) (st' : EmitState) [Walk B s st'],
        Walk B s (emitX64ColdOocDesc.go ir plan ePc targets pc' fuel st') :=
      fun pc' st' h' => walk_coldOocGo ir plan ePc targets fuel pc' st' h'
    rw [emitX64ColdOocDesc.go]
    dsimp only
    by_cases h1 : pc ≥ ePc
    · simp only [h1, ↓reduceIte]; exact h
    simp only [h1, ↓reduceIte]
    by_cases h2 : (ir.getSlot pc == IrOpView.empty) = true
    · simp only [h2, ↓reduceIte]; infer_instance
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : opCuMax (ir.getSlot pc) ≤ 1
    · simp only [h3, ↓reduceIte]; infer_instance
    simp only [h3, ↓reduceIte]
    generalize ir.getSlot pc = op
    simp only [Id.run_bind, Id.run_pure]
    cases op <;> (try dsimp only) <;> first
      | infer_instance
      | (repeat' split) <;> first
          | infer_instance
          | (generalize hX : (Id.run _ : EmitState) = X
             have hG : Walk B s X := by
               rw [← hX]
               refine walk_forIn_range_from _ _ _ inferInstance fun k t => ⟨?_⟩
               simp only [Id.run_pure, stepVal]
               split <;> infer_instance
             infer_instance)

/-- A descriptor is its label followed by emission that binds only its own ids. -/
theorem walk_emitX64ColdOocDesc (B : Nat) (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (desc : ColdOocBlockDesc) (tgt : UInt32) :
    Walk B (st.markTargetHere tgt) (emitX64ColdOocDesc ir plan st desc tgt) := by
  unfold emitX64ColdOocDesc
  dsimp only
  split
  · infer_instance
  · split
    · infer_instance
    · haveI := walk_coldOocGo (B := B) (s := st.markTargetHere tgt) ir plan desc.endPc.toNat
        st.targets (desc.endPc.toNat - desc.startPc.toNat + 1) desc.startPc.toNat _
        (inferInstance : Walk B _ (((st.markTargetHere tgt).appendColdRun ir desc.startPc.toNat
          desc.endPc.toNat desc.blockMaxCu.toNat).1.withCb fun b =>
            emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 desc.blockMaxCu)))
      infer_instance

/-! ## Shared, exit and fault stubs -/

theorem walk_midPhase (B : Nat) (ir : PackedIrProg) (inp : X64Stream.Input) (st : EmitState) :
    Walk B st (midPhase ir inp st).1 := by
  unfold midPhase
  split
  · rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    exact ⟨inferInstanceAs (Grew _ _), Nat.le_refl _, rfl,
      fun _ hs => ⟨hs.skip, hs.base, hs.wf, hs.valid,
        ⟨hs.ids.1, hs.ids.2, hs.ids.3, hs.ids.4, hs.ids.5, hs.ids.6, hs.ids.7,
          hs.ids.8, hs.ids.9, hs.ids.10⟩⟩,
      fun _ _ _ _ => rfl, ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, fun _ _ h => h, ColdOp.poolLe_addMid _ ir _ _⟩⟩
  · exact Walk.refl B st

theorem walk_sharedNext {B : Nat} {s : EmitState} (ir : PackedIrProg) (inp : X64Stream.Input)
    (key : SharedStub) (tid : UInt32) (st : EmitState) [h : Walk B s st] (hd : DynAt B s tid) :
    Walk B s (sharedNext ir inp key tid st) := by
  haveI := hd.all
  unfold sharedNext
  cases key <;> dsimp only <;> infer_instance

/-- The shared stubs, up to the depth-fault label. -/
theorem walk_sharedStubs (B : Nat) (ir : PackedIrProg) (inp : X64Stream.Input) (st : EmitState) :
    Walk B st ((stubList st).foldl (fun s kt => sharedNext ir inp kt.1 kt.2 s) st) := by
  refine walk_list_foldl_mem _ _ (fun u kt hkt hu => ?_) _ (Walk.refl B st)
  haveI := hu
  exact walk_sharedNext ir inp kt.1 kt.2 u ⟨fun _ hg =>
    hg.ids.shared kt.1 kt.2 (mem_stubList.mp hkt)⟩

theorem walk_exitPhase (B : Nat) (ir : PackedIrProg) (inp : X64Stream.Input) (st : EmitState) :
    Walk B st (exitPhase ir inp st) := by
  unfold exitPhase
  refine walk_array_foldl_mem _ _ (fun u e he hu => ?_) _ (Walk.refl B st)
  haveI := hu
  haveI := (⟨fun _ hg => hg.ids.exit e he⟩ : DynAt B st e.targetId).all
  unfold exitNext; dsimp only; infer_instance

theorem walk_faultPhase (B : Nat) (ir : PackedIrProg) (inp : X64Stream.Input) (st : EmitState) :
    Walk B st (faultPhase ir inp st) := by
  unfold faultPhase
  refine walk_array_foldl_mem _ _ (fun u f hf hu => ?_) _ (Walk.refl B st)
  haveI := hu
  haveI := (⟨fun _ hg => hg.ids.fault f hf⟩ : DynAt B st f.targetId).all
  unfold faultNext; dsimp only; infer_instance

#trjitt_verify_axioms walk_deoptPhase
#trjitt_verify_axioms walk_coldOocGo
#trjitt_verify_axioms walk_emitX64ColdOocDesc
#trjitt_verify_axioms walk_midPhase
#trjitt_verify_axioms walk_sharedStubs
#trjitt_verify_axioms walk_exitPhase
#trjitt_verify_axioms walk_faultPhase

end Trjitt.Backend.X64DriverTotal
