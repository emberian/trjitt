import Trjitt.Backend.X64BlockHead
import Trjitt.Backend.MachPlanBounds

/-!
# What the meter's plan reads off a block

`scan_last`: the plan takes a block to end as its last operation does. `scan_sure_le`: the units it counts to the first fault are no more than the
block costs. So the numbers of a right plan are small (`meterSmall_of`).
-/

set_option autoImplicit false

namespace Trjitt.Backend.X64MeterCheck
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit.Meter
open Trjitt.Backend.MachPlanSliceProofs

variable {ir : PackedIrProg} {endPc : Nat}

/-- **A block ends as its last operation does.** -/
theorem scan_last : ∀ (fuel pc cu : Nat) (sure : Option Nat), Strides ir pc endPc → pc < endPc → endPc - pc < fuel →
    (∀ q, Strides ir pc q → q < endPc → (ir.getSlot q).slotStride = (ir.getSlot q).slotSpan) →
    ∃ q, Strides ir pc q ∧ q < endPc ∧ endPc = q + (ir.getSlot q).slotSpan ∧ (scan ir endPc fuel pc cu sure).1 = endOf (ir.getSlot q) q endPc
  | 0, _, _, _, _, _, h, _ => by omega
  | fuel + 1, pc, cu, sure, hs, hlt, hf, hq => by
    have hp := (ir.getSlot pc).slotStride_pos
    have e := hq pc (.refl _) hlt
    have hs' : Strides ir (pc + (ir.getSlot pc).slotStride) endPc := by
      cases hs with
      | refl => omega
      | step h => exact h
    unfold scan
    dsimp only
    by_cases hn : pc + (ir.getSlot pc).slotSpan < endPc
    · rw [if_pos hn]
      rw [e] at hs' hp
      obtain ⟨q, q1, q2, q3, q4⟩ := scan_last fuel _ (cu + minCuOf (ir.getSlot pc))
        (if sure.isNone && mayFault (ir.getSlot pc) then some (cu + 1) else sure) hs' hn (by omega) fun q h => hq q (.step (by rw [e]; exact h))
      exact ⟨q, .step (by rw [e]; exact q1), q2, q3, q4⟩
    · rw [if_neg hn]
      have := hs'.le
      exact ⟨pc, .refl _, hlt, by omega, rfl⟩

theorem scan_some : ∀ (fuel pc cu v : Nat), (scan ir endPc fuel pc cu (some v)).2 = v
  | 0, _, _, _ => rfl
  | fuel + 1, pc, cu, v => by
    unfold scan
    dsimp only
    split
    · exact scan_some fuel _ _ v
    · rfl

/-- **The units up to the first fault are among those the block costs.** -/
theorem scan_sure_le : ∀ (fuel pc cu : Nat), (∀ q, Strides ir pc q → q < endPc → (ir.getSlot q).slotStride = (ir.getSlot q).slotSpan) →
    (scan ir endPc fuel pc cu none).2 ≤ cu + blockCuSum ir pc endPc ∨ endPc ≤ pc
  | 0, pc, cu, _ => .inl (Nat.le_add_right _ _)
  | fuel + 1, pc, cu, hq => by
    by_cases hlt : pc < endPc
    case neg => exact .inr (by omega)
    left
    have e := hq pc (.refl _) hlt
    have h1 := minCuOf_pos (ir.getSlot pc)
    have h2 := minCuOf_le_maxCu (ir.getSlot pc)
    rw [blockCuSum_of_lt ir hlt]
    unfold scan
    dsimp only
    cases hm : mayFault (ir.getSlot pc) with
    | true =>
      simp only [Option.isNone_none, Bool.and_self, ↓reduceIte]
      split
      · rw [scan_some]; omega
      · dsimp only [Option.getD]; omega
    | false =>
      simp only [Option.isNone_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hn
        rcases scan_sure_le fuel (pc + (ir.getSlot pc).slotSpan) (cu + minCuOf (ir.getSlot pc)) (fun q h => hq q (.step (by rw [e]; exact h))) with h | h
        · rw [e]; omega
        · omega
      · dsimp only [Option.getD]; omega

/-- **The numbers of a right plan are small**, in a program whose blocks cost no more than `2 ^ 27`. -/
theorem meterSmall_of {hs : Array X64Stream.Header} {callee : Nat → Bool} {ms : Array At} {i : Nat} (B : BlockMeterOk ir hs callee ms i)
    (hc : hs[i]!.blockMaxCu.toNat ≤ 2 ^ 27) (hs' : ms[i]!.sure ≤ hs[i]!.blockMaxCu.toNat) : X64BlockRun.MeterSmall ms[i]! := by
  have h1 := B.phi_bound
  have h2 := B.charge_bound
  have hr : reach = 2 ^ 20 := rfl
  exact ⟨by omega, by omega, by omega⟩

#trjitt_verify_axioms scan_last
#trjitt_verify_axioms scan_sure_le
#trjitt_verify_axioms meterSmall_of

end Trjitt.Backend.X64MeterCheck
