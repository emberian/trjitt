-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.SkewMeter
import Trjitt.Backend.X64MeterSim
import Trjitt.Backend.Arm64MeterSim

/-!
# Reading the fast meter at a native cut

The two planners can move charges in opposite directions. Compare them in
guest units at the *same prefix*. A fast step may have prepaid a span whose
intermediate VM is still visible, or crossed to the cold interpreter. Stop
at the next consuming step, after all silent headers and before issuing
the call. No external flush is used to obtain a convenient cut.
-/

set_option autoImplicit false

namespace Trjitt.Backend.NativeCharge

open Trjitt.Sbpf Trjitt.Ir Trjitt.Ir.SkewMeter Trjitt.SkewSpan
open X64Emit

variable {ir : PackedIrProg} {sys : SyscallHandler} {bs : Array MachBlock}
  {ms : Array MeterAt} {callee : Nat → Bool} {vm : VmState}

/-- Follow the actual fast transition until it stops or the next tick would
exceed the requested prefix. This also works at a zero-tick observation. -/
theorem cut (ok : MeterOk ir bs callee ms) (sys : SyscallHandler) :
    ∀ (n k : Nat) (x : ChordState), 3 * k + x.phase.rank ≤ n → ChordInv bs ms x →
      ∃ (z : ChordState) (p : ChordPath ir bs ms sys x z),
        p.Own ∧ p.abstractSteps ≤ k ∧
        (z.IsRest ∨ (p.abstractSteps = k ∧ chordStepAbstractTicks ir bs ms sys z = 1)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k x bound inv
    cases step : chordFastStep ir bs ms sys x with
    | none => exact ⟨x, .stay x, trivial, Nat.zero_le _, .inl (isRest_of_chordFastStep_none step)⟩
    | some y =>
      let d := chordStepAbstractTicks ir bs ms sys x
      have small : d ≤ 1 := chordStepAbstractTicks_le_one ir bs ms sys x
      by_cases fits : d ≤ k
      · have less : 3 * (k - d) + y.phase.rank < n := by
          by_cases silent : d = 0
          · have := chordFastStep_silent_rank ok inv step silent
            omega
          · have := y.phase.rank_le_two
            omega
        obtain ⟨z, p, own, le, stop⟩ := ih _ less _ y (Nat.le_refl _)
          (chordFastStep_preserves_inv sys ok inv step)
        refine ⟨z, .cons (.step step) p, ⟨trivial, own⟩, ?_, ?_⟩
        · change d + p.abstractSteps ≤ k
          omega
        · exact stop.imp_right fun h => ⟨show d + p.abstractSteps = k by omega, h.2⟩
      · exact ⟨x, .stay x, trivial, Nat.zero_le _, .inr ⟨show 0 = k by omega, show d = 1 by omega⟩⟩

/-- The native register contains guest CU plus a specified signed offset.
The correction at a split span uses its visible intermediate VM. -/
def Accounts (ir : PackedIrProg) (bs : Array MachBlock) (ms : Array MeterAt)
    (sys : SyscallHandler) (vm : VmState) (k : Nat) (y : ColdState) (reg offset : Int) : Prop :=
  ∃ (z : ChordState) (p : ChordPath ir bs ms sys (ChordState.init ir bs ms vm) z) (r : Nat),
    p.Own ∧ ChordInv bs ms z ∧ p.abstractSteps + r = k ∧
    (z.IsRest ∨ (r = 0 ∧ chordStepAbstractTicks ir bs ms sys z = 1)) ∧
    iter (packedColdStep ir sys) r z.toColdState = some y ∧
    p.debits.sum + (z.meterCu - z.toColdState.cu) +
      (coldDebits ir sys r z.toColdState).sum + reg = vm.cu.toInt + offset

/-- Every prefix has an accounting cut, even if the native test was
delayed or the fast meter has already handed over. -/
theorem accounts (ok : MeterOk ir bs callee ms) {k : Nat} {y : ColdState} {reg offset : Int}
    (run : iter (packedColdStep ir sys) k (.running { vm := vm }) = some y)
    (read : reg = y.cu + offset) : Accounts ir bs ms sys vm k y reg offset := by
  let x := ChordState.init ir bs ms vm
  have inv := chordInit_inv ir bs ms vm
  obtain ⟨z, p, own, le, stop⟩ := cut ok sys (3 * k + x.phase.rank) k x (Nat.le_refl _) inv
  have middle := p.toColdIter ok inv
  rw [chordInit_toColdState] at middle
  have tail := iter_rest middle run le
  refine ⟨z, p, k - p.abstractSteps, own, p.preserves_inv ok inv, by omega,
    stop.imp_right (fun h => ⟨by omega, h.2⟩), tail, ?_⟩
  have start : x.meterCu = vm.cu.toInt := by unfold x ChordState.init; dsimp only; split <;> rfl
  rw [p.debits_sum.1, (coldDebits_sum tail).1]
  change x.meterCu - _ + _ + _ + _ = _
  omega

/-- Observation cuts are precisely the non-local transfers of the checker. -/
def observes : Meter.End → Prop
  | .host .. | .call .. | .callx .. | .exit => True
  | .jump .. | .cond .. => False

theorem transfer {hs : Array X64Stream.Header} {xs : Array Meter.At} {i : Nat}
    (ok : X64MeterCheck.BlockMeterOk ir hs callee xs i)
    (obs : observes (Meter.scanOf ir hs[i]!).1) :
    xs[i]!.paid = (hs[i]!.blockMaxCu.toNat : Int) := by
  have h := ok.end_ok
  dsimp only at h
  unfold Meter.At.paid
  cases he : (Meter.scanOf ir hs[i]!).1 <;> rw [he] at h obs
  all_goals first | exact False.elim obs | omega

/-- Difference between the actual header debit and the visible cost. A
local edge carries the entire difference to the next label. -/
theorem local_balance {hs : Array X64Stream.Header} {xs : Array Meter.At} {i j : Nat}
    (ok : X64MeterCheck.BlockMeterOk ir hs callee xs i) (hj : j < hs.size)
    (edge : Arm64Meter.Local (Meter.scanOf ir hs[i]!).1 hs[j]!.startPc.toNat)
    (before actual : Int) :
    before + xs[i]!.phi - xs[i]!.charge + (hs[i]!.blockMaxCu.toNat - actual) =
      before - actual + xs[j]!.phi := by
  have h := ok.end_ok
  dsimp only at h
  suffices xs[j]!.phi = xs[i]!.phi - xs[i]!.charge + hs[i]!.blockMaxCu.toNat by omega
  cases he : (Meter.scanOf ir hs[i]!).1 <;> rw [he] at h edge
  · exact (h.1 j hj edge).1
  · rcases edge with e | e
    · exact (h.1.1 j hj e).1
    · exact (h.2.1 j hj e).1
  all_goals exact False.elim edge

#trjitt_verify_axioms cut
#trjitt_verify_axioms accounts
#trjitt_verify_axioms transfer
#trjitt_verify_axioms local_balance

end Trjitt.Backend.NativeCharge
