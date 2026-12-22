import Trjitt.Backend.X64BlockEntry
import Trjitt.Backend.X64IdCount

/-!
# `compiled_block_run` applies to a compiled program

The planner-side hypotheses of `compiled_block_run` hold for block 0 of the verified program of
`X64DriverInstance` (`mov64 r0, 7; add64 r0, r1; ja +1`), and `DriverFits.of_planned_code` gives its
`DriverFits`. What is left to the caller is the host side: `BlockCtx`, `ImageOk` and the entry state.
-/

namespace Trjitt.Backend.X64DriverTotal.Covered

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64RunSlots Trjitt.Backend.X64OpSimAluAll
open Trjitt.Backend.MachPlanSliceProofs

theorem next0 : nextPcAt (drvInp plan) 0 ≠ some 3 := by decide +kernel

theorem strides0 : Strides ir 0 3 := by
  obtain ⟨_, _, _, _, _, _, _, h0, h1, h2⟩ := shape
  exact .one (by rw [h0]; rfl) (.one (by rw [h1]; rfl) (.one (by rw [h2]; rfl) (.refl 3)))

/-- Each slot of block 0 is one `slot_step` covers. -/
theorem covered0 {F : Nat} (xmm : X64Xmm.Plan) (q : Nat) (hq : q < 3) : BlockOp false F xmm q (ir.getSlot q) := by
  obtain ⟨_, _, _, _, _, _, _, h0, h1, h2⟩ := shape
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
  · rw [h0]
    exact .run (.alu (.imm64 .mov 0 7 trivial) (fun _ h => by cases h)) trivial
  · rw [h1]
    exact .run (.alu (.reg64 .add 0 1 trivial) (fun src h => by cases h; decide)) trivial
  · rw [h2]; exact .ja 1

/-- **Every planner-side hypothesis of `compiled_block_run` at once**, for block 0. -/
theorem ready0 :
    DriverFits ir plan ∧ clearAt ir (drvInp plan) 0 = 0 ∧
    LoopSuperblock.select? ir ((drvInp plan).block 0) (kindAt ir (drvInp plan) 0)
      (if childOocAt ir (drvInp plan) 0 == 0xffffffff then none else childAt (drvInp plan) 0) = none ∧
    ((drvInp plan).block 0).slices.isEmpty = true ∧
    (nextPcAt (drvInp plan) 0 = some plan.blocks[0]!.endPc.toNat → clearAt ir (drvInp plan) 1 = 0) ∧
    Strides ir plan.blocks[0]!.startPc.toNat plan.blocks[0]!.endPc.toNat ∧
    (∀ q, Strides ir plan.blocks[0]!.startPc.toNat q → q < plan.blocks[0]!.endPc.toNat →
      BlockOp false 0 (drvXmm ir (drvInp plan)) q (ir.getSlot q)) ∧
    plan.blocks[0]!.blockMaxCu.toNat = 3 := by
  obtain ⟨_, s0, e0, c0, _⟩ := shape
  obtain ⟨b1, b2, b3, _⟩ := block0
  rw [s0, e0]
  exact ⟨fits, b1, Option.isNone_iff_eq_none.mp b2, b3, fun h => absurd h next0, strides0,
    fun q _ hq => covered0 _ q hq, c0⟩

#trjitt_verify_axioms ready0

end Trjitt.Backend.X64DriverTotal.Covered
