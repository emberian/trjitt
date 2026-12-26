-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.CfgGvnConstProp
import Trjitt.Ir.LoopLicm
import Trjitt.Ir.KnownBitsElide

/-!
# General middleend after macro fusion

A packed pass proves a semantic property. Native emission also needs valid
operands, block boundaries, and the interior slots of wide operations.
Here a conditional can lose a successor, so equality of successor lists
would be too strong. The same transport proof serves both late passes.
-/

set_option autoImplicit false

namespace Trjitt.Ir
open Sbpf Backend.Reach

namespace GeneralMiddleend

structure Slot (v : Version) (n pc : Nat) (u t : IrOpView) : Prop where
  stride : u.slotStride = t.slotStride
  empty : (u == .empty) = (t == .empty)
  calls : u.isCall = true ∨ t.isCall = true → u = t
  term : u.isBlockTerminator = true → t.isBlockTerminator = true ∧
    ∀ p i, i ∈ starts p pc u → i ∈ starts p pc t
  operand : t.operandOk v n pc = true → u.operandOk v n pc = true
  changed : u ≠ t → u.readsTail = false ∧ u.fits = true ∧ u.isFrameOp = false

theorem Slot.refl {v n pc t} : Slot v n pc t t :=
  ⟨rfl, rfl, fun _ => rfl, fun h => ⟨h, fun _ _ => id⟩, id, fun h => absurd rfl h⟩

theorem transport {p q : PackedIrProg} (h : TargetIrWf p)
    (eq : ProgHeaderEq q p)
    (slots : ∀ i, i < p.numSlots → Slot p.version p.numSlots i (q.getSlot i) (p.getSlot i))
    (tails : ∀ i, i < p.numSlots → TailOk q i (p.getSlot i)) : TargetIrWf q := by
  have hn := eq.numSlots_eq
  have up : ∀ {i}, i < p.numSlots → Strides p 0 i → Strides q 0 i :=
    fun hi hs => hs.congr fun j hj => (slots j (by omega)).stride
  have down : ∀ {i}, i < p.numSlots → Strides q 0 i → Strides p 0 i :=
    fun hi hs => hs.congr fun j hj => (slots j (by omega)).stride.symm
  refine h.of_pass (.of_hdr eq) (eq.wf h.toPackedIrWf) ?_ ?_ ?_
    (.of_leaders (.of_hdr eq) (fun i hi => (slots i hi).calls) (fun _ => eq.leaders_eq)
      (fun i hi => (slots i hi).empty) (fun _ hi => down hi)) ?_ ?_
  · intro i hi
    rw [hn] at hi
    rw [eq.version_eq, hn]
    exact (slots i hi).operand (h.operands i hi)
  · intro i hi
    by_cases e : q.getSlot i = p.getSlot i
    · unfold Shaped; rw [e]; exact ⟨tails i hi, h.fits i hi⟩
    · have z := (slots i hi).changed e
      exact ⟨.of_not z.1, z.2.1⟩
  · intro i hi
    by_cases e : q.getSlot i = p.getSlot i
    · rw [e]; exact h.frames i hi
    exact .of_not_frameOp ((slots i hi).changed e).2.2
  · rw [eq.entryPc_eq]; exact (slots _ h.entryLt).empty
  · intro heads
    refine .of_edges ?_ (fun _ => ?_) (fun i hi hl => ?_) (fun j i hs hj ht hm hi => ?_)
    · rw [hn, eq.leaders_eq]; exact heads.bits
    · rw [eq.entryPc_eq]; exact up h.entryLt (heads.entry h.entryLt)
    · rw [hn] at hi
      rw [eq.isLeader_eq] at hl
      exact up hi (heads.leader hi hl)
    · rw [hn] at hi hj
      obtain ⟨ht', sub⟩ := (slots j hj).term ht
      exact up hi (heads.lands (down hj hs) hj ht'
        (mem_starts_congr (fun k hk => (slots k hk).empty) hi (sub q i hm)) hi)

private theorem target_zero (pc : Nat) : jumpTargetPc pc 0 = pc + 1 := by
  unfold jumpTargetPc
  rw [show (0 : Int16).toInt = 0 by rfl, Int.add_zero]
  rfl

open KnownBitsElide

abbrev knownBitsElidePass := KnownBitsElide.knownBitsElide

private theorem bits_slot {v n i u t} (e : Edit u t)
    (last : i+1 < n ∨ u.operandOk v n i = true) : Slot v n i u t := by
  cases e with
  | keep => exact .refl
  | mov =>
    exact ⟨rfl, rfl, (fun h => by rcases h with h | h <;> cases h),
      (fun h => by cases h), fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | imm _ _ _ _ _ h | reg _ _ _ _ _ h =>
    rcases h with rfl | rfl | rfl
    all_goals
      refine ⟨rfl, rfl, (fun h => by rcases h with h | h <;> cases h),
        ?_, ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
    all_goals first
      | (intro h; cases h; done)
      | (exact fun _ => rfl)
      | (exact fun _ => ⟨rfl, by simp [starts, successors, target_zero]⟩)
      | (intro orig; simp only [IrOpView.operandOk, Bool.and_eq_true] at orig; exact orig.2)
      | (intro _; rcases last with ht | ht; simp [IrOpView.operandOk, jumpOk, target_zero, ht]; exact ht)

private theorem bits_tail (p : PackedIrProg) (i : Nat) (h : TailOk p i (p.getSlot i)) :
    TailOk (KnownBitsElide.run p) i (p.getSlot i) := by
  apply h.congr
  intro k lo hi
  cases e : p.getSlot i with
  | macroOp kind sp =>
    rw [e] at h hi
    cases kind <;> simp only [IrOpView.tailLen] at hi <;> try omega
    all_goals
      have hs := h.1.1
      exact inside p i (i+k) e (by omega) (by rw [hs]; simp; omega)
  | _ => rw [e] at hi; simp only [IrOpView.tailLen] at hi; omega

theorem bits_wf (p : PackedIrProg) (h : TargetIrWf p) :
    TargetIrWf (knownBitsElidePass.run p) := by
  change TargetIrWf (KnownBitsElide.run p)
  refine transport h (header p) (fun i hi => bits_slot (slots p i) ?_)
    fun i hi => bits_tail p i (h.tails i hi)
  by_cases hl : i+1 < p.numSlots
  · exact .inl hl
  right
  have last := final_edit p
  rw [show p.numSlots - 1 = i by omega] at last
  rcases last with e | e
  · rw [e]; exact h.operands i hi
  · rw [e]; rfl

open LoopLicm

private theorem licm_slot {v n i t f} (hg : gen t = some f) :
    Slot v n i (replacement t) t := by
  unfold gen at hg
  split at hg <;> try contradiction
  all_goals
    refine ⟨rfl, rfl, (fun h => by rcases h with h | h <;> cases h),
      (fun h => by cases h), ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
  all_goals first
    | exact fun _ => rfl
    | (simp [replacement, IrOpView.operandOk, macroOperandOk, macroArgsOk,
        macroSpan, decodeMacroCu] <;> intros <;> simp_all)

private theorem licm_same (p : PackedIrProg) (i : Nat) (hg : gen (p.getSlot i) = none) :
    (optimize p).getSlot i = p.getSlot i := by
  rcases LoopLicm.slots p i with e | ⟨⟨f, he⟩, _⟩
  · exact e
  · rw [hg] at he; cases he

private theorem licm_tail (p : PackedIrProg) (i : Nat) (h : TailOk p i (p.getSlot i)) :
    TailOk (optimize p) i (p.getSlot i) := by
  apply h.congr
  intro k lo hi
  apply licm_same
  cases e : p.getSlot i with
  | macroOp kind =>
    rw [e] at h hi
    cases kind <;> simp only [IrOpView.tailLen] at hi <;> try omega
    case winLoadPair64 =>
      obtain ⟨_, _, _, _, he, _⟩ := h
      rw [show k = 1 by omega, he]; rfl
    case winStorePair64 =>
      obtain ⟨_, _, _, _, he, _⟩ := h
      rw [show k = 1 by omega, he]; rfl
    case pubkeyEqBranch =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, good⟩ := h
      have ok := good k lo hi
      generalize p.getSlot (i+k) = op at ok ⊢
      unfold gen
      split <;> first | rfl | cases ok
  | _ => rw [e] at hi; simp only [IrOpView.tailLen] at hi; omega

theorem licm_wf (p : PackedIrProg) (h : TargetIrWf p) :
    TargetIrWf (loopLicmPass.run p) := by
  change TargetIrWf (optimize p)
  refine transport h (LoopLicm.header p) ?_ (fun i hi => licm_tail p i (h.tails i hi))
  intro i _
  rcases LoopLicm.slots p i with e | ⟨⟨_, hg⟩, e⟩
  · rw [e]; exact .refl
  · rw [e]; exact licm_slot hg

#trjitt_verify_axioms bits_wf
#trjitt_verify_axioms licm_wf

end GeneralMiddleend
end Trjitt.Ir
