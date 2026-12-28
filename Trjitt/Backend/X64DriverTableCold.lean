import Trjitt.Backend.X64DriverPhases

/-!
# Cold emission binds only its own ids

`Walk` for the cold phases of the driver: deopt slices, the per-block out-of-compute stepper,
the shared probe and call stubs, and the exit and fault stubs. An out-of-compute descriptor
binds one id below `B`, its own.
-/

namespace Trjitt.Backend.X64DriverTotal
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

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

theorem walk_doorsPhase (B : Nat) (ir : PackedIrProg) (inp : X64Stream.Input) (st : EmitState)
    (hB : B ≤ proBound ir inp) (hdb : doorBound ir inp ≤ st.targetOffs.size) :
    Walk B st (doorsPhase ir inp st).1 := by
  unfold doorsPhase
  split
  · suffices ∀ k, k ≤ inp.headers.size → Walk B st (doorState ir inp st k).1 from this _ (Nat.le_refl _)
    intro k hk
    induction k with
    | zero => exact .refl _ _
    | succ k ih =>
      haveI := ih (by omega)
      change Walk B st (doorNext ir inp k (doorState ir inp st k)).1
      unfold doorNext
      split
      · exact this
      · have hd : DynAt B st (proBound ir inp + k).toUInt32 := ⟨fun hS _ => by
          have h1 := hS.1
          have h2 : proBound ir inp + k < doorBound ir inp := by unfold doorBound; omega
          unfold DynId
          rw [toUInt32_toNat_of_lt (by omega)]
          exact ⟨by omega, by omega⟩⟩
        haveI := hd.all
        infer_instance
  · exact .refl _ _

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
#trjitt_verify_axioms walk_midPhase
#trjitt_verify_axioms walk_doorsPhase
#trjitt_verify_axioms walk_sharedStubs
#trjitt_verify_axioms walk_exitPhase
#trjitt_verify_axioms walk_faultPhase

end Trjitt.Backend.X64DriverTotal
