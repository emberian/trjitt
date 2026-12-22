import Trjitt.Backend.Arm64ColdBroke
import Trjitt.Backend.Arm64CoverCheck

/-!
# Which underfunded blocks are served

`coldB` decides, by a computation on the program and its plan, that the shared stepper serves an underfunded entry into a block.
`broke_all` discharges `Broke` for every block that it or the earlier check `brokeB` accepts.
-/

namespace Trjitt.Backend.Arm64Cold

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend.ColdOp Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64CoverCheck
open Trjitt.Backend.X64ColdBroke (coldTakes)
open Trjitt.Backend.X64CoverCheck (rangeAll rangeAll_sound)

set_option autoImplicit false

/-- The block costs more than one unit, is not one of the pure blocks, holds one-unit slots without window accesses, and the pool takes it. -/
def coldB (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : Bool :=
  let s := plan.blocks[i]!.startPc.toNat
  let e := plan.blocks[i]!.endPc.toNat
  let c := plan.blocks[i]!.blockMaxCu.toNat
  decide (1 < c) && !isPureSingleSlotBlock ir s e && rangeAll ir (fun op => unitSlot op && !readsWin op) (e - s) s && coldTakes ir s e c

/-- An underfunded entry into the block is served, by a stub or by the shared stepper. -/
def servedB (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : Bool := brokeB ir plan i || coldB ir plan i

variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}

/-- **Every underfunded block that the check accepts.** -/
theorem failed_all (X : Setting ir plan H base fb) {i : Nat} (hi : i < plan.blocks.size) (h : servedB ir plan i = true) : BrokeTo (Failed env sp ra) ir plan H base sp ra fb i := by
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact failed_of_check X hi h
  · simp only [coldB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine cold_block_ooc X hi h1 h2 (fun pc a b => ?_) h4
    have := rangeAll_sound _ _ h3 pc a (by omega)
    simpa only [Bool.and_eq_true, Bool.not_eq_true'] using this

theorem broke_all (X : Setting ir plan H base fb) {i : Nat} (hi : i < plan.blocks.size) (h : servedB ir plan i = true) : Broke ir plan H base sp ra fb i :=
  (failed_all X hi h).mono fun h => h.2

#trjitt_verify_axioms failed_all

end Trjitt.Backend.Arm64Cold
