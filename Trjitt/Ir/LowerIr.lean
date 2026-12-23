import Trjitt.Ir.LowerMem
import Trjitt.Ir.LowerPair
import Trjitt.Ir.OpClass
import Trjitt.Ir.MacroTails
import Trjitt.Ir.OpHeadsFusion

/-!
# Writing memory operations out (`Trjitt.Ir.LowerIr`)

`lowerIr p deep pick` replaces the window and paired accesses in the slots `pick` names by plain loads and stores, with `deep` also those through the
frame pointer. The accesses behind a pubkey comparison stay, because the macro reads them. A comparison in a slot inside another operation, which
control does not reach, becomes a `nop`, so that it holds nothing back. `lowerIr_lowered`: the result is `Lowered`.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf

/-! ## 1. The transformation -/


variable {p : PackedIrProg} {hd : BitSet} {deep : Bool} {pick : Nat → Bool}

/-! ## 2. What it leaves in the slots -/

theorem lowerOp_wf {op : IrOpView} (h : lowerOp op ≠ op) : (lowerOp op).WellFormed := by
  cases op <;> first | exact absurd rfl h | trivial

theorem lowerAt_wf {pc : Nat} (h : lowerAt p hd deep pick pc ≠ p.getSlot pc) : (lowerAt p hd deep pick pc).WellFormed := by
  unfold lowerAt at h ⊢
  split
  · trivial
  rename_i h0
  rw [ite_eq_right h0] at h
  split at h
  · rename_i hp
    rw [ite_eq_left hp]
    split at h
    · rename_i hk
      rw [ite_eq_left hk]
      split at h
      · trivial
      · trivial
      · exact absurd rfl h
    · exact absurd rfl h
  · rename_i hp
    rw [ite_eq_right hp]
    split at h
    · exact absurd rfl h
    · rename_i hk
      rw [ite_eq_right hk]; exact lowerOp_wf h

/-- The header fields and the size of the slots stay. -/
structure SameHdr (q p : PackedIrProg) : Prop where
  version : q.version = p.version
  cfg     : q.cfg = p.cfg
  entry   : q.entryPc = p.entryPc
  num     : q.numSlots = p.numSlots
  leaders : q.leaders = p.leaders
  raw     : q.rawText = p.rawText
  size    : q.slots.size = p.slots.size

theorem fold_spec (hsz : p.slots.size = 16 * p.numSlots) : ∀ n, n ≤ p.numSlots →
    let q := (List.range n).foldl (fun q pc => if lowerAt p hd deep pick pc = p.getSlot pc then q else q.setSlot pc (lowerAt p hd deep pick pc)) p
    SameHdr q p ∧ ∀ i, q.getSlot i = if i < n then lowerAt p hd deep pick i else p.getSlot i
  | 0, _ => ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun i => (ite_eq_right (Nat.not_lt_zero i)).symm⟩
  | n + 1, hn => by
    obtain ⟨H, S⟩ := fold_spec hsz n (by omega)
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    generalize (List.range n).foldl _ p = q at H S ⊢
    split
    · rename_i e
      refine ⟨H, fun i => ?_⟩
      rw [S i]
      by_cases h : i = n
      · subst h; rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Nat.lt_succ_self _), e]
      · by_cases h2 : i < n
        · rw [ite_eq_left h2, ite_eq_left (by omega)]
        · rw [ite_eq_right h2, ite_eq_right (by omega)]
    · rename_i e
      refine ⟨⟨by rw [PackedIrProg.setSlot_version, H.version], by rw [PackedIrProg.setSlot_cfg, H.cfg], by rw [PackedIrProg.setSlot_entryPc, H.entry],
        by rw [PackedIrProg.setSlot_numSlots, H.num], by rw [PackedIrProg.setSlot_leaders, H.leaders], by rw [PackedIrProg.setSlot_rawText, H.raw],
        by rw [PackedIrProg.setSlot_slots_size, H.size]⟩, fun i => ?_⟩
      by_cases h : i = n
      · subst h
        rw [PackedIrProg.getSlot_setSlot_self q i _ (by rw [H.size, hsz]; omega) (lowerAt_wf e), ite_eq_left (Nat.lt_succ_self _)]
      · rw [PackedIrProg.getSlot_setSlot_ne q n i _ (Ne.symm h), S i]
        by_cases h2 : i < n
        · rw [ite_eq_left h2, ite_eq_left (by omega)]
        · rw [ite_eq_right h2, ite_eq_right (by omega)]

theorem lowerIr_hdr (hsz : p.slots.size = 16 * p.numSlots) : SameHdr (lowerIr p deep pick) p := (fold_spec (hd := headSet p) hsz _ (Nat.le_refl _)).1

theorem lowerIr_slot (hsz : p.slots.size = 16 * p.numSlots) (i : Nat) : (lowerIr p deep pick).getSlot i = lowerAt p (headSet p) deep pick i := by
  have := (fold_spec (hd := headSet p) (deep := deep) (pick := pick) hsz _ (Nat.le_refl _)).2 i
  by_cases h : i < p.numSlots
  · rw [ite_eq_left h] at this; exact this
  · rw [ite_eq_right h] at this
    refine this.trans ?_
    unfold lowerAt
    rw [getSlot_out hsz (by omega)]
    simp only [IrOpView.isKey, IrOpView.isPair, lowerOp, ite_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-! ## 3. It is lowered -/

theorem lowerAt_jcc {pc : Nat} (a : JmpCond) (b c : Reg) (d : Int16) : lowerAt p hd deep pick pc = .jcc64Reg a b c d ↔ p.getSlot pc = .jcc64Reg a b c d := by
  unfold lowerAt
  generalize p.getSlot pc = op
  cases op with
  | macroOp k => cases k <;> simp only [IrOpView.isKey, IrOpView.isPair, lowerOp, ite_self, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] <;> repeat' split
                 all_goals simp
  | _ => simp only [IrOpView.isKey, IrOpView.isPair, lowerOp, ite_self, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] <;> (try split) <;> simp

theorem lowerAt_empty {pc : Nat} : (lowerAt p hd deep pick pc == .empty) = (p.getSlot pc == .empty) := by
  unfold lowerAt
  generalize p.getSlot pc = op
  cases op with
  | macroOp k => cases k <;> simp only [IrOpView.isKey, IrOpView.isPair, lowerOp, ite_self, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] <;> repeat' split
                 all_goals rfl
  | _ => simp only [IrOpView.isKey, IrOpView.isPair, lowerOp, ite_self, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] <;> (try split) <;> rfl

theorem lowerAt_held {pc : Nat} (hk : (p.getSlot pc).isKey = false) (h : (p.getSlot pc).isPair = false) (hh : heldBack p hd pick pc = true) : lowerAt p hd deep pick pc = p.getSlot pc := by
  unfold lowerAt
  rw [hk, h, hh]
  simp

/-! ## 4. Where operations start -/

open Backend.Reach in
theorem headsFrom_spec : ∀ (n pc : Nat) (bs : BitSet), p.numSlots ≤ pc + n → (∀ i, i < p.numSlots → i / 8 < bs.bytes.size) → ∀ i, i < p.numSlots →
    ((headsFrom p n pc bs).test i = true ↔ bs.test i = true ∨ Strides p pc i)
  | 0, pc, bs, hn, _, i, hi => by
    unfold headsFrom
    exact ⟨.inl, fun h => h.elim id fun h => by have := h.le; omega⟩
  | n + 1, pc, bs, hn, hb, i, hi => by
    unfold headsFrom
    have hp := (p.getSlot pc).slotStride_pos
    split
    · exact ⟨.inl, fun h => h.elim id fun h => by have := h.le; omega⟩
    · rename_i hlt
      rw [headsFrom_spec n _ _ (by omega) (fun j hj => by rw [BitSet.size_set]; exact hb j hj) i hi]
      constructor
      · rintro (h | h)
        · rcases test_set_cases h with rfl | h
          · exact .inr (.refl _)
          · exact .inl h
        · exact .inr (.step h)
      · rintro (h | h)
        · exact .inl (BitSet.test_set_mono _ _ _ h)
        · cases h with
          | refl => exact .inl (BitSet.test_set_self _ _ (hb _ hi))
          | step h => exact .inr h

theorem headSet_iff {i : Nat} (hi : i < p.numSlots) : (headSet p).test i = true ↔ Backend.Reach.Strides p 0 i := by
  unfold headSet
  rw [headsFrom_spec _ _ _ (by omega) (fun j hj => by
    show j / 8 < (zeroByteArray ((p.numSlots + 7) / 8)).size
    rw [zeroByteArray_size]; omega) i hi]
  exact ⟨fun h => h.elim (fun h => by rw [FastFrontend.bitSet_test_empty] at h; cases h) id, .inr⟩

#trjitt_verify_axioms lowerIr_slot
#trjitt_verify_axioms lowerAt_jcc
#trjitt_verify_axioms headSet_iff

end Trjitt.Ir
