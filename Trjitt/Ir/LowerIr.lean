import Trjitt.Ir.LowerPair
import Trjitt.Ir.MacroTails

/-!
# Writing memory operations out (`Trjitt.Ir.LowerIr`)

`lowerIr p deep pick` replaces the window and paired accesses in the slots `pick` names by plain loads and stores, with `deep` also those through the
frame pointer. The accesses behind a pubkey comparison stay, because the macro reads them. `lowered`: the result is `Lowered`.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf

/-! ## 1. The transformation -/

def IrOpView.isPair : IrOpView → Bool
  | .macroOp .winLoadPair64 .. | .macroOp .winStorePair64 .. => true
  | _ => false

def IrOpView.isKey : IrOpView → Bool
  | .macroOp .pubkeyEqBranch .. => true
  | _ => false

def IrOpView.isFrame : IrOpView → Bool
  | .fastFrameLoad .. | .fastFrameStoreReg .. | .fastFrameStoreImm .. => true
  | _ => false

section
variable (p : PackedIrProg) (deep : Bool) (pick : Nat → Bool)

/-- Slot `pc` is read by a macro in front of it that stays. -/
def heldBack (pc : Nat) : Bool :=
  (decide (1 ≤ pc) && ((p.getSlot (pc - 1)).isKey || ((p.getSlot (pc - 1)).isPair && !(pick (pc - 1) && pick pc)))) ||
    (decide (3 ≤ pc) && (p.getSlot (pc - 3)).isKey)

/-- The new operation in slot `pc`. -/
def lowerAt (pc : Nat) : IrOpView :=
  if (p.getSlot pc).isPair then
    if pick pc && pick (pc + 1) then
      match p.getSlot pc, p.getSlot (pc + 1) with
      | .macroOp .winLoadPair64 _ _ _ _ d1 _ _ _ _, .fastWinLoad _ .b8 _ b off _ => .ldx .b8 d1 b (Int16.ofInt (off.toInt - 8))
      | .macroOp .winStorePair64 _ _ _ _ s1 _ _ _ _, .fastWinStoreReg _ .b8 b _ off _ => .stx .b8 b s1 (Int16.ofInt (off.toInt - 8))
      | op, _ => op
    else p.getSlot pc
  else if !pick pc || (heldBack p pick pc || (!deep && (p.getSlot pc).isFrame)) then p.getSlot pc
  else lowerOp (p.getSlot pc)

/-- **`p` with the picked memory operations written out.** -/
def lowerIr : PackedIrProg :=
  (List.range p.numSlots).foldl (fun q pc => if lowerAt p deep pick pc = p.getSlot pc then q else q.setSlot pc (lowerAt p deep pick pc)) p

end

variable {p : PackedIrProg} {deep : Bool} {pick : Nat → Bool}

/-! ## 2. What it leaves in the slots -/

theorem lowerOp_wf {op : IrOpView} (h : lowerOp op ≠ op) : (lowerOp op).WellFormed := by
  cases op <;> first | exact absurd rfl h | trivial

theorem lowerAt_wf {pc : Nat} (h : lowerAt p deep pick pc ≠ p.getSlot pc) : (lowerAt p deep pick pc).WellFormed := by
  unfold lowerAt at h ⊢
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
    let q := (List.range n).foldl (fun q pc => if lowerAt p deep pick pc = p.getSlot pc then q else q.setSlot pc (lowerAt p deep pick pc)) p
    SameHdr q p ∧ ∀ i, q.getSlot i = if i < n then lowerAt p deep pick i else p.getSlot i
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

theorem lowerIr_hdr (hsz : p.slots.size = 16 * p.numSlots) : SameHdr (lowerIr p deep pick) p := (fold_spec hsz _ (Nat.le_refl _)).1

theorem lowerIr_slot (hsz : p.slots.size = 16 * p.numSlots) (i : Nat) : (lowerIr p deep pick).getSlot i = lowerAt p deep pick i := by
  have := (fold_spec (deep := deep) (pick := pick) hsz _ (Nat.le_refl _)).2 i
  by_cases h : i < p.numSlots
  · rw [ite_eq_left h] at this; exact this
  · rw [ite_eq_right h] at this
    refine this.trans ?_
    unfold lowerAt
    rw [getSlot_out hsz (by omega)]
    simp only [IrOpView.isPair, lowerOp, ite_self, Bool.false_eq_true, ↓reduceIte]

/-! ## 3. It is lowered -/

theorem lowerAt_jcc {pc : Nat} (a : JmpCond) (b c : Reg) (d : Int16) : lowerAt p deep pick pc = .jcc64Reg a b c d ↔ p.getSlot pc = .jcc64Reg a b c d := by
  unfold lowerAt
  generalize p.getSlot pc = op
  cases op with
  | macroOp k => cases k <;> simp only [IrOpView.isPair, lowerOp, ite_self, Bool.false_eq_true, ↓reduceIte] <;> repeat' split
                 all_goals simp
  | _ => simp only [IrOpView.isPair, lowerOp, ite_self, Bool.false_eq_true, ↓reduceIte] <;> (try split) <;> simp

theorem lowerAt_empty {pc : Nat} : (lowerAt p deep pick pc == .empty) = (p.getSlot pc == .empty) := by
  unfold lowerAt
  generalize p.getSlot pc = op
  cases op with
  | macroOp k => cases k <;> simp only [IrOpView.isPair, lowerOp, ite_self, Bool.false_eq_true, ↓reduceIte] <;> repeat' split
                 all_goals rfl
  | _ => simp only [IrOpView.isPair, lowerOp, ite_self, Bool.false_eq_true, ↓reduceIte] <;> (try split) <;> rfl

theorem lowerAt_held {pc : Nat} (h : (p.getSlot pc).isPair = false) (hh : heldBack p pick pc = true) : lowerAt p deep pick pc = p.getSlot pc := by
  unfold lowerAt
  rw [h, hh]
  simp

#trjitt_verify_axioms lowerIr_slot
#trjitt_verify_axioms lowerAt_jcc

end Trjitt.Ir
