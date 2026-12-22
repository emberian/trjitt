import Trjitt.Backend.X64IdPay

/-!
# No block allocates more ids than it pays for

The window probes, slices, loops and blocks of the emitter, and its cold phases, under `Owes`. The one id
without code of its own is the private body label a block hands to the next one.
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

/-! ## Slices -/

/-- Code appended with the tasks untouched. -/
theorem Owes.of_cb {s t : EmitState} (hg : Grew s.cb t.cb) (ht : t.toEmitTasks = s.toEmitTasks) : Owes 0 s t :=
  ⟨by have := hg.le; unfold pend; rw [ht]; omega⟩

theorem owes_sliceOp (ir : PackedIrProg) (env : SliceEnv) (pc cu : Nat) (tk : EmitTasks) (b : CodeBuf) :
    Owes 0 ⟨tk, b⟩ (sliceOp ir env pc cu tk b) := by
  simp only [sliceOp, emitX64SliceBody.go]
  split
  · exact owes_refl 0 _
  · generalize ir.getSlot pc = op
    cases op with
    | fastFrameStoreReg w src off =>
      cases w <;> dsimp only <;> (repeat' split) <;> first
        | infer_instance
        | exact Owes.of_cb (by infer_instance) rfl
    | fastFrameLoad w dst off =>
      cases w <;> dsimp only <;> (repeat' split) <;> first
        | infer_instance
        | exact Owes.of_cb (by infer_instance) rfl
    | _ => dsimp only <;> (repeat' split) <;> first
        | infer_instance
        | exact Owes.of_cb (by infer_instance) rfl

theorem owes_goE (ir : PackedIrProg) (env : SliceEnv) : ∀ (fuel pc cu : Nat) (tk : EmitTasks) (b : CodeBuf),
    Owes 0 ⟨tk, b⟩ (goE ir env pc cu fuel tk b)
  | 0, pc, cu, tk, b => by simp only [goE, emitX64SliceBody.go]; exact owes_refl 0 _
  | fuel + 1, pc, cu, tk, b => by
    by_cases hlt : pc < env.endPc
    · rw [go_succ ir env pc cu fuel tk b hlt]
      exact (owes_sliceOp ir env pc cu tk b).after (owes_goE ir env fuel _ _ _ _)
    · rw [go_done ir env pc cu (fuel + 1) tk b (by omega)]; exact owes_refl 0 _

instance owes_body {k : Nat} {s : EmitState} (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (sPc ePc bMax cuStart : Nat) (w0 w1 slow : Bool) (xmm : X64Xmm.Plan) [h : Owes k s st] :
    Owes k s (emitX64SliceBody ir plan st sPc ePc bMax cuStart w0 w1 slow xmm) := by
  rw [emitX64SliceBody_eq]
  exact h.after (owes_goE ir ⟨plan, ePc, bMax, w0, w1, slow, xmm⟩ _ _ _ _ _)

/-! ## Windows -/

instance owes_probeSite {k : Nat} {s : EmitState} (st : EmitState) (g : WindowGuardPlan) (spill : Bool) (deopt : UInt32)
    [h : Owes 4 s st] : Owes k s (emitProbeSite st g spill deopt) := by
  unfold emitProbeSite; dsimp only; infer_instance

instance owes_resolve {k : Nat} {s : EmitState} (st : EmitState) (w other : X64Reg) (span resolver : UInt32)
    [Owes k s st] : Owes k s (resolveExternal st w other span resolver) := by
  unfold resolveExternal; dsimp only; infer_instance

theorem owes_emitProbe (st : EmitState) (slot : UInt8) (write : Bool) (span : UInt32) :
    Owes 0 st (emitProbe st slot write span) := by
  unfold emitProbe; dsimp only; infer_instance

instance owes_firstProbe {k : Nat} {s : EmitState} (st : EmitState) (g : WindowGuardPlan) (spill : Bool) (deopt : UInt32)
    [h : Owes 2 s st] : Owes k s (firstProbe st g spill deopt).1 := by
  haveI : Owes 4 s st := ⟨by have := h.le; omega⟩
  unfold firstProbe; dsimp only; infer_instance

theorem owes_covered (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc : Nat)
    (route : Option (UInt32 × UInt32 × UInt32)) : Owes 0 st (emitCoveredEdge ir plan st pc route) := by
  unfold emitCoveredEdge
  rcases route with _ | ⟨body, cu, ooc⟩ <;> dsimp only <;> infer_instance

instance owes_coveredEdge {k : Nat} {s : EmitState} (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc : Nat)
    (route : Option (UInt32 × UInt32 × UInt32)) [h : Owes k s st] : Owes k s (emitCoveredEdge ir plan st pc route) :=
  h.after (owes_covered ..)

theorem owes_singleton (st : EmitState) (write : Bool) (span : UInt32) : Owes 0 st (emitSingleton st write span) := by
  unfold emitSingleton; dsimp only; infer_instance

instance owes_restore {k : Nat} {s : EmitState} (st : EmitState) (g : WindowGuardPlan) (u : X64Xmm.Use) (spill : Bool)
    (miss : UInt32) [h : Owes 5 s st] : Owes k s (restoreWindow st g u spill miss) := by
  unfold restoreWindow; dsimp only; infer_instance

instance owes_saveWindows {k : Nat} {s : EmitState} (st : EmitState) (h : X64Xmm.Hint) [Owes k s st] :
    Owes k s (saveWindows st h) := by
  unfold saveWindows; dsimp only; infer_instance

instance owes_clear {k : Nat} {s : EmitState} (st : EmitState) (mask : UInt16) [h : Owes k s st] :
    Owes k s (clearWindows st mask) := h.after (.of_cb inferInstance (clearWindows_tasks st mask))

theorem owes_repairReplay (st : EmitState) (h : X64Xmm.Hint) : Owes 0 st (repairReplay st h) := by
  unfold repairReplay
  exact (inferInstance : Owes 0 st (clearWindows st h.invalidate)).after
    (owes_foldl _ (fun t f => by (try dsimp only); infer_instance) _ _)

/-- Every form of a slice pays for its two labels. -/
theorem owes_slice (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (blk : MachBlock) (sl : MachSlice)
    (body : Option UInt32) (route : Option (UInt32 × UInt32 × UInt32)) (xmm : X64Xmm.Plan) :
    Owes 0 st (emitX64Slice ir plan st blk sl body route xmm) := by
  unfold emitX64Slice
  cases body <;> dsimp only <;>
    cases hx : ((X64Xmm.hint xmm sl.startPc.toNat).first.xmm == 0) <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> infer_instance

#trjitt_verify_axioms owes_slice
#trjitt_verify_axioms owes_singleton
#trjitt_verify_axioms owes_emitProbe
#trjitt_verify_axioms owes_repairReplay

end Trjitt.Backend.X64DriverTotal
