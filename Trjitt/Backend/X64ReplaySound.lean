import Trjitt.Backend.X64ColdPath
import Trjitt.Backend.OpHeads

/-!
# A run the test lets through

`replays` is what the emitter asks before it offers a block to the shared stepper. `replays_sound`: every slot of such a block, the ones behind
a fused slot included, is one the stepper goes over as the guest does.
-/

namespace Trjitt.Backend.X64ColdMacro
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.ColdOp Trjitt.Backend.Reach

/-- Neither a paired window access nor a comparison of two keys. -/
def inTurn : IrOpView → Bool
  | .macroOp .winLoadPair64 .. | .macroOp .winStorePair64 .. | .macroOp .pubkeyEqBranch .. => false
  | _ => true

/-- What the test leaves to be shown of an operation: it looks at the operation itself, or the slots are a pair, or slots the stepper goes over. -/
def Seen (p : PackedIrProg) (pc : Nat) : Prop :=
  inTurn (p.getSlot pc) = true ∨ (∃ i t, PairAt p pc i t) ∨ ∀ q, pc ≤ q → q < pc + (p.getSlot pc).slotStride → ColdSlot p q

theorem unitSlots_sound {p : PackedIrProg} : ∀ (n s : Nat), unitSlots p n s = true → ∀ q, s ≤ q → q < s + n → unitSlot (p.getSlot q) = true
  | 0, _, _ => fun q h1 h2 => by omega
  | n + 1, s, h => fun q h1 h2 => by
    rw [unitSlots, Bool.and_eq_true] at h
    by_cases hq : q = s
    · rw [hq]; exact h.1
    · exact unitSlots_sound n (s + 1) h.2 q (by omega) (by omega)

/-- Behind a macro that is its instructions stand single instructions. -/
theorem insns_tail {p : PackedIrProg} {pc q : Nat} (h : (macroInsns p pc).isEmpty = false) (h1 : pc < q) (h2 : q < pc + (p.getSlot pc).slotStride) :
    unitSlot (p.getSlot q) = true := by
  unfold macroInsns at h
  split at h
  all_goals first
    | (cases h; done)
    | skip
  all_goals
    rename_i hs
    rw [hs] at h2
    split at h
    case isFalse => cases h
    rename_i hc
    try simp only [Bool.and_eq_true] at hc
    simp only [IrOpView.slotStride] at h2
    first
      | (exfalso; revert h2; simp; omega)
      | (have hq : q = pc + 1 := by revert h2; simp; omega
         subst hq
         first
           | rw [isImm_sound hc]; rfl
           | rw [isImm_sound hc.2]; rfl
           | rw [isImm_sound hc.2.2]; rfl
           | rw [isImm_sound hc.2.2.2]; rfl)
      | (have hq : q = pc + 1 ∨ q = pc + 2 := by revert h2; simp; omega
         rcases hq with rfl | rfl
         · first
             | rw [isImm_sound hc.1]; rfl
             | rw [isImm_sound hc.2.1]; rfl
             | rw [isImm_sound hc.2.2.1]; rfl
         · first
             | rw [isImm_sound hc.2]; rfl
             | rw [isImm_sound hc.2.2]; rfl
             | rw [isImm_sound hc.2.2.2]; rfl)

/-- Every slot of an operation the test accepts is one the stepper goes over as the guest does. -/
theorem replaysAt_sound {p : PackedIrProg} (hw : PackedIrWf p) (wf : OperandWf p) {pc : Nat} (lt : pc < p.numSlots)
    (op : Seen p pc) (h : replaysAt p pc = true) :
    ∀ q, pc ≤ q → q < pc + (p.getSlot pc).slotStride → ColdSlot p q := by
  intro q h1 h2
  rcases op with op | ⟨i, t, j, hp, e1, e2⟩ | op
  rotate_right
  · exact op q h1 h2
  · unfold replaysAt at h
    split at h
    · rename_i hs
      obtain ⟨tok, ht⟩ := Option.isSome_iff_exists.mp h
      by_cases hq : q = pc
      · rw [hq]; exact .inr (.inr ⟨[tok], fused_sound wf lt ht⟩)
      · rw [hs] at h2
        obtain rfl : q = pc + 1 := by simp only [IrOpView.slotStride] at h2; omega
        refine .inl ?_
        unfold fusedTok at ht
        rw [hs] at ht
        dsimp only at ht
        split at ht
        · rename_i e; rw [e]; rfl
        · rename_i e; rw [e]; rfl
        · cases ht
    · rename_i hs; rw [hs] at op; cases op
    · rename_i hs; rw [hs] at op; cases op
    · rename_i hs; rw [hs] at op; cases op
    · obtain ⟨toks, ht⟩ := Option.isSome_iff_exists.mp h
      by_cases hq : q = pc
      · rw [hq]; exact .inr (.inl ⟨toks, macro_sound hw wf lt (Option.or_eq_some_iff.mpr (.inl ht))⟩)
      · refine .inl (insns_tail ?_ (by omega) h2)
        cases he : (macroInsns p pc).isEmpty with
        | false => rfl
        | true => unfold fixedToks at ht; rw [he] at ht; cases ht
    · rename_i hs
      by_cases hq : q = pc
      · rw [hq, ColdSlot, hs]; exact .inl rfl
      · rw [hs] at h2
        obtain rfl : q = pc + 1 := by simp only [IrOpView.slotStride] at h2; omega
        exact .inl h
    · rename_i n1 n2 n3 n4 n5 n6
      have hu : unitSlot (p.getSlot pc) = true ∧ (p.getSlot pc).slotStride = 1 := by
        cases hs : p.getSlot pc <;> first | exact ⟨rfl, rfl⟩ | (exfalso; grind)
      obtain rfl : q = pc := by omega
      exact .inl hu.1
  · have two : (p.getSlot pc).slotStride = 2 ∧ unitSlot (p.getSlot (pc + 1)) = true := by
      rcases hp with hp | hp
      · unfold pairInsns at hp
        split at hp
        case h_2 => cases hp
        rename_i a
        split at hp
        case h_2 => cases hp
        rename_i b
        exact ⟨by rw [a]; rfl, by rw [b]; rfl⟩
      · unfold storePairInsns at hp
        split at hp
        case h_2 => cases hp
        rename_i a
        split at hp
        case h_2 => cases hp
        rename_i b
        exact ⟨by rw [a]; rfl, by rw [b]; rfl⟩
    by_cases hq : q = pc
    · have ht : (macroToks p pc).isSome = true := by
        have : (pairToks p pc).isSome = true ∨ (storePairToks p pc).isSome = true := by
          rcases hp with hp | hp
          · left; unfold pairToks; rw [hp]; simp [List.mapM_cons, e1, e2]
          · right; unfold storePairToks; rw [hp]; simp [List.mapM_cons, e1, e2]
        unfold macroToks
        rcases this with h | h <;> simp [h]
      obtain ⟨toks, ht⟩ := Option.isSome_iff_exists.mp ht
      rw [hq]; exact .inr (.inl ⟨toks, macro_sound hw wf lt ht⟩)
    · obtain rfl : q = pc + 1 := by omega
      exact .inl two.2

theorem replaysFrom_sound {p : PackedIrProg} (hw : PackedIrWf p) (wf : OperandWf p) {e : Nat} (he : e ≤ p.numSlots) : ∀ (n pc : Nat), Strides p pc e →
    (∀ q, Strides p pc q → q < e → Seen p q) → replaysFrom p e n pc = true →
    ∀ q, pc ≤ q → q < e → ColdSlot p q
  | 0, _, _, _, h => by cases h
  | n + 1, pc, st, ops, h => fun q h1 h2 => by
    rw [replaysFrom, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨ha, hb⟩
    · omega
    by_cases hq : q < pc + (p.getSlot pc).slotStride
    · exact replaysAt_sound hw wf (by omega) (ops pc (.refl _) (by omega)) ha q h1 hq
    · cases st with
      | refl => omega
      | step st => exact replaysFrom_sound hw wf he n _ st (fun q hs hl => ops q (.step hs) hl) hb q (by omega) h2

/-- **The slots of a run the emitter offers the pool are slots the stepper runs as the guest does.** -/
theorem replays_sound {p : PackedIrProg} (hw : PackedIrWf p) (wf : OperandWf p) {s e : Nat} (he : e ≤ p.numSlots) (st : Strides p s e)
    (ops : ∀ q, Strides p s q → q < e → Seen p q) (h : replays p s e = true) :
    ∀ q, s ≤ q → q < e → ColdSlot p q := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact fun q h1 h2 => .inl (unitSlots_sound _ _ h q h1 (by omega))
  · exact replaysFrom_sound hw wf he _ _ st ops h

#trjitt_verify_axioms replays_sound

end Trjitt.Backend.X64ColdMacro
