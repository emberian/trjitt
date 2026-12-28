import Trjitt.Backend.X64DriverWalkEmit

/-!
# The sequential driver keeps the growth law

`layout 1` is walked phase by phase: prologue, hot blocks, cold deopt slices, the
doors of indirect calls, shared stubs, exit and fault stubs, the runtime helpers, and the tables. The pass-one buffer of `compileX64` is reached from the empty buffer, so it is well
formed for relaxation whenever it is shorter than 4 GiB.
-/

namespace Trjitt.Backend.X64DriverWalk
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

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 8000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem grew_buf_array_foldl {b₀ : CodeBuf} {α : Type} (f : CodeBuf → α → CodeBuf)
    (hf : ∀ b a, Grew b₀ b → Grew b₀ (f b a)) (l : Array α) (b : CodeBuf) (h : Grew b₀ b) :
    Grew b₀ (l.foldl f b) := by
  rw [← Array.foldl_toList]
  generalize l.toList = xs
  induction xs generalizing b with
  | nil => exact h
  | cons a xs ih => exact ih (f b a) (hf b a h)

theorem Id.run_ite' {α : Type} (c : Prop) [Decidable c] (x y : Id α) :
    (if c then x else y).run = if c then x.run else y.run := by
  split <;> rfl

macro "peel_mark" : tactic => `(tactic| refine @grew_markTargetHere _ _ _ ?_)
macro "peel_cb" : tactic => `(tactic| refine @grew_withCb _ _ _ ?_)

local notation "E₀" => CodeBuf.emptyWithCapacity 0 0 0

/-- A loop over emitter states whose body is one walked step: leaves the goal for the state
    the loop starts from. -/
macro "loop_arr" : tactic => `(tactic| (
  refine forIn_array_inv (fun s : EmitState => Grew E₀ s.cb) _ _ _ ?_ ?_
  rotate_left
  · intro a s hs
    haveI := hs
    simp only [Id.run_pure, stepVal]
    infer_instance))

macro "loop_range" : tactic => `(tactic| (
  refine forIn_range_inv (fun s : EmitState => Grew E₀ s.cb) _ _ _ ?_ ?_
  rotate_left
  · intro a s hs
    haveI := hs
    simp only [Id.run_pure, stepVal]
    infer_instance))

instance Patched.baWriteU32LE {b₀ : CodeBuf} {x y : ByteArray} (X : CodeBuf) (k : Nat) (v : UInt32)
    [hX : Grew b₀ X] [h : Patched b₀.bytes.size x y] :
    Patched b₀.bytes.size x (Trjitt.FastByteSlab.baWriteU32LE y (X.bytes.size + k) v) := by
  unfold Trjitt.FastByteSlab.baWriteU32LE
  split
  · refine ⟨by simp only [CodeBuf.byteArray_size_set!]; exact h.size, fun i hi => ?_⟩
    have := hX.le
    rw [byteArray_get!_set!_ne _ _ (by omega), byteArray_get!_set!_ne _ _ (by omega),
      byteArray_get!_set!_ne _ _ (by omega), byteArray_get!_set!_ne _ _ (by omega), h.keep i hi]
  · exact h

/-- From the cursor in front of the cold pool back to the empty buffer: the pool, the fault
    table, the runtime helpers, the stub loops, the cold descriptors, the cold deopt slices,
    the hot blocks and the prologue. -/
macro "walk_tail" : tactic => `(tactic| (
    peel_cb
    refine @grew_emitByteArray _ _ _ ?_
    refine @grew_emitByteArray _ _ _ ?_
    peel_mark; peel_cb
    refine grew_buf_array_foldl _ (fun b a h => by haveI := h; infer_instance) _ _ ?_
    peel_mark
    -- runtime helpers and shared stubs, down to the stub loops
    generalize hX : Id.run _ = X
    suffices hG : Grew E₀ X.cb by infer_instance
    subst hX
    -- exit and fault stubs
    simp only [Id.run_bind, Id.run_pure]
    loop_arr
    loop_arr
    -- shared stubs
    peel_cb
    refine @grew_emitJmpFixup _ _ _ ?_
    refine @grew_emitMov32ri _ _ _ _ ?_
    refine @grew_emitAlu64ri32 _ _ _ _ _ ?_
    peel_mark
    refine forIn_list_inv (fun s : EmitState => Grew E₀ s.cb) _ _ _ ?_ ?_
    rotate_left
    · intro a s hs
      haveI := hs
      rcases a with ⟨key, tid⟩
      cases key <;> simp only [Id.run_pure, stepVal] <;> infer_instance
    -- doors (when hasCallReg = true)
    first
      | (refine forIn_range_inv (fun r : EmitState × Array UInt32 => Grew E₀ r.1.cb) _ _ _ ?_ ?_
         rotate_left
         · intro i r hs
           haveI := hs
           (repeat' split) <;> simp only [Id.run_pure, stepVal] <;> infer_instance)
      | skip
    -- cold deopt slices
    refine forIn_array_inv (fun s : EmitState => Grew E₀ s.cb) _ _ _ ?_ ?_
    rotate_left
    · intro t s hs
      haveI := hs
      (repeat' split) <;> simp only [Id.run_pure, stepVal] <;> infer_instance
    -- hot blocks
    refine forIn_range_inv
      (fun r : EmitState × Option UInt32 => Grew E₀ r.1.cb)
      _ _ _ ?_ ?_
    rotate_left
    · intro i r hs
      haveI := hs
      (repeat' split) <;> simp only [Id.run_pure, stepVal] <;> infer_instance
    -- prologue
    infer_instance))

theorem grew_layout (ir : PackedIrProg) (input : X64Stream.Input) :
    Grew (CodeBuf.emptyWithCapacity 0 0 0) (layout 1 ir input).1.1 := by
  rcases input with ⟨plan, headers, callx, getBlock⟩
  unfold layout layoutWithMeter layoutGiven layoutWith midStage hotBlocks emitDoors X64FundedMulti3.Native.emitStub X64FundedWide.emitShared
  dsimp only
  by_cases hcr : plan.hasCallReg = true
  · simp only [hcr, Nat.le_refl, ↓reduceIte]
    rw [withCb_cb]
    generalize hS : EmitState.markTargetHere _ (mkFixedTargets _).pcTable = S
    have hSg : Grew E₀ S.cb := by
      subst hS
      peel_mark
      walk_tail
    unfold midTable pcTableOf
    simp only [Id.run_bind, Id.run_pure]
    refine forIn_range_inv (fun b : CodeBuf => Grew E₀ b) _ _ _ ?_ ?_
    rotate_left
    · intro g s hs
      haveI := hs
      simp only [Id.run_bind, Id.run_pure, stepVal]
      refine forIn_array_inv (fun b : CodeBuf => Grew E₀ b) _ _ _ ?_ ?_
      rotate_left
      · intro v s2 hs2
        haveI := hs2
        simp only [Id.run_pure, stepVal]
        infer_instance
      refine forIn_range_inv (fun r : CodeBuf × Array UInt32 => Grew E₀ r.1) _ _ _ ?_ ?_
      rotate_left
      · intro pc r hr
        haveI := hr
        simp only [Id.run_ite', Id.run_pure, apply_ite stepVal, stepVal_yield]
        infer_instance
      infer_instance
    infer_instance
  · simp only [hcr, Bool.false_eq_true, Nat.le_refl, ↓reduceIte]
    peel_mark
    walk_tail

/-! ## The compiled artifact -/

/-- **The pass-one buffer of `compileX64` is well formed for relaxation** whenever it is
    shorter than 4 GiB: it is reached from the empty buffer by the sequential driver. -/
theorem relaxWf_compileX64CodeBuf (ir : PackedIrProg) (plan : MachPlan)
    (hsize : (compileX64CodeBuf ir plan).1.bytes.size < 2 ^ 32) :
    X64RelaxFixupsWf (compileX64CodeBuf ir plan).1 :=
  relaxWf_of_same (compileX64CodeBuf_bytes ir plan) (compileX64CodeBuf_fixups ir plan)
    ((grew_layout ir (X64Stream.ofPlan plan)).relax
      (by rw [← compileX64CodeBuf_bytes]; exact hsize) (relaxWf_emptyWithCapacity 0 0 0))

theorem wf_compileX64CodeBuf (ir : PackedIrProg) (plan : MachPlan)
    (hsize : (compileX64CodeBuf ir plan).1.bytes.size < 2 ^ 32) :
    CodeBufFixupsWf (compileX64CodeBuf ir plan).1 :=
  (relaxWf_compileX64CodeBuf ir plan hsize).toCodeBufFixupsWf

/-- Every buffer the driver's cursor reaches the pass-one buffer from is extended by it: for a
    cursor `b` reached from the empty buffer with the pass-one buffer reached from `b`. -/
theorem ext_compileX64CodeBuf_of_grew (ir : PackedIrProg) (plan : MachPlan) {b : CodeBuf}
    (h0 : Grew (CodeBuf.emptyWithCapacity 0 0 0) b) (h1 : Grew b (layout 1 ir (X64Stream.ofPlan plan)).1.1)
    (hsize : (compileX64CodeBuf ir plan).1.bytes.size < 2 ^ 32) :
    CodeBufFixupsWf b ∧ X64Ext b (compileX64CodeBuf ir plan).1 := by
  have hs : (layout 1 ir (X64Stream.ofPlan plan)).1.1.bytes.size < 2 ^ 32 := by
    rw [← compileX64CodeBuf_bytes]; exact hsize
  have hle := h1.le
  have hw : CodeBufFixupsWf b :=
    (h0.ext (by omega) (CodeBufFixupsWf.emptyWithCapacity 0 0 0)).2
  exact ⟨hw, ext_of_same (compileX64CodeBuf_bytes ir plan) (compileX64CodeBuf_fixups ir plan)
    (h1.ext hs hw).1⟩

#trjitt_verify_axioms grew_layout
#trjitt_verify_axioms relaxWf_compileX64CodeBuf
#trjitt_verify_axioms wf_compileX64CodeBuf
#trjitt_verify_axioms ext_compileX64CodeBuf_of_grew

end Trjitt.Backend.X64DriverWalk
