import Trjitt.Backend.Reach
import Trjitt.Backend.SlotWord

/-!
# Which slots control can reach, on machine words

`reach` visits the slots in the order of `Reach.walk`, with the slot that is next in a register: only a branch puts one aside. The set is the bytes alone.
-/

namespace Trjitt.Backend.ReachWords

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend.Reach
open SlotWord (among off jump)

@[inline] def second (p : PackedIrProg) (pc : UInt32) : UInt64 := FastByteSlab.baReadU64LE p.slots (off 4 pc + 8)

/-- From slot `pc` on, with `todo` still to visit, the last one first. -/
def reach (p : PackedIrProg) (n : UInt32) : Nat → UInt32 → Array UInt32 → ByteArray → Option ByteArray
  | 0, _, _, _ => none
  | fuel + 1, pc, todo, seen =>
    let k := (pc >>> 3).toUInt64.toNat
    let old := if k < seen.size then seen.get! k else 0
    let bit := (1 : UInt8) <<< (pc.toUInt8 &&& 7)
    if pc < n && old &&& bit == 0 then
      let seen := if k < seen.size then seen.set! k (old ||| bit) else seen
      let lo := SlotWord.lo p pc
      let tag := IrOpView.byte0 lo
      if among 0x0ff903be tag then reach p n fuel (pc + 1) todo seen
      else if tag == 11 || tag == 12 || tag == 13 || tag == 14 then reach p n fuel (jump pc (IrOpView.half2 lo)) (todo.push (pc + 1)) seen
      else if tag == 10 then reach p n fuel (jump pc (IrOpView.half2 lo)) todo seen
      else if tag == 6 then reach p n fuel (pc + 2) todo seen
      else if tag == 15 then reach p n fuel (IrOpView.word0 (second p pc)) (todo.push (pc + 1)) seen
      else if tag == 17 then none
      else match successors pc.toNat (p.getSlot pc.toNat) with
        | [] => if h : todo.size = 0 then some seen else reach p n fuel (todo[todo.size - 1]'(by omega)) todo.pop seen
        | [a] => reach p n fuel a.toUInt32 todo seen
        | a :: b :: _ => reach p n fuel a.toUInt32 (todo.push b.toUInt32) seen
    else if h : todo.size = 0 then some seen else reach p n fuel (todo[todo.size - 1]'(by omega)) todo.pop seen

/-- The slots put aside, the next one first. -/
def aside (todo : Array UInt32) : List Nat := (todo.toList.map UInt32.toNat).reverse

theorem aside_push (todo : Array UInt32) (x : UInt32) : aside (todo.push x) = x.toNat :: aside todo := by
  unfold aside; simp

theorem aside_nil {todo : Array UInt32} (h : todo.size = 0) : aside todo = [] := by
  rw [Array.eq_empty_of_size_eq_zero h]; rfl

theorem aside_pop {todo : Array UInt32} (h : ¬ todo.size = 0) : aside todo = (todo[todo.size - 1]'(by omega)).toNat :: aside todo.pop := by
  have key : ∀ l : List UInt32, (h : ¬ l.length = 0) → (l.map UInt32.toNat).reverse = (l[l.length - 1]'(by omega)).toNat :: (l.dropLast.map UInt32.toNat).reverse := by
    intro l h
    have hl : l ≠ [] := fun e => h (by rw [e]; rfl)
    conv => lhs; rw [← List.dropLast_concat_getLast hl]
    rw [List.map_append, List.reverse_append, List.getLast_eq_getElem]; rfl
  cases todo with
  | mk l => exact key l h

theorem easy_tags : ∀ t : UInt8, among 0x0ff903be t = true → t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 16 ∨ t = 19 ∨ t = 20 ∨ t = 21 ∨
    t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 := SlotWord.tag_all (by decide +kernel)

/-- An indirect call. -/
def indirect : IrOpView → Bool
  | .callReg _ => true
  | _ => false

theorem walk_visit (p : PackedIrProg) (fuel pc : Nat) (todo : List Nat) (seen : BitSet) (h : pc < p.numSlots ∧ seen.test pc = false) :
    walk p (fuel + 1) (pc :: todo) seen = if indirect (p.getSlot pc) = true then none else walk p fuel (successors pc (p.getSlot pc) ++ todo) (seen.set pc) := by
  rw [walk, ite_eq_left h]
  dsimp only
  cases p.getSlot pc <;> rfl

theorem walk_skip (p : PackedIrProg) (fuel pc : Nat) (todo : List Nat) (seen : BitSet) (h : ¬ (pc < p.numSlots ∧ seen.test pc = false)) :
    walk p (fuel + 1) (pc :: todo) seen = walk p fuel todo seen := by
  rw [walk, ite_eq_right h]

theorem next_easy {lo : UInt64} (hi : UInt64) (pc : Nat) (h : among 0x0ff903be (IrOpView.byte0 lo) = true) :
    successors pc (IrOpView.decodeSlot lo hi) = [pc + 1] ∧ indirect (IrOpView.decodeSlot lo hi) = false := by
  unfold IrOpView.decodeSlot
  rcases easy_tags _ h with t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t <;> rw [t] <;> exact ⟨rfl, rfl⟩

theorem next_cond {lo : UInt64} (hi : UInt64) (pc : Nat) (h : (IrOpView.byte0 lo == 11 || IrOpView.byte0 lo == 12 || IrOpView.byte0 lo == 13 || IrOpView.byte0 lo == 14) = true) :
    successors pc (IrOpView.decodeSlot lo hi) = [jumpTargetPc pc (Int16.ofUInt16 (IrOpView.half2 lo)), pc + 1] ∧
      indirect (IrOpView.decodeSlot lo hi) = false := by
  unfold IrOpView.decodeSlot
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((t | t) | t) | t <;> rw [t] <;> exact ⟨rfl, rfl⟩

theorem next_jump {lo : UInt64} (hi : UInt64) (pc : Nat) (h : (IrOpView.byte0 lo == 10) = true) :
    successors pc (IrOpView.decodeSlot lo hi) = [jumpTargetPc pc (Int16.ofUInt16 (IrOpView.half2 lo))] ∧ indirect (IrOpView.decodeSlot lo hi) = false := by
  unfold IrOpView.decodeSlot
  rw [beq_iff_eq.mp h]; exact ⟨rfl, rfl⟩

theorem next_lddw {lo : UInt64} (hi : UInt64) (pc : Nat) (h : (IrOpView.byte0 lo == 6) = true) :
    successors pc (IrOpView.decodeSlot lo hi) = [pc + 2] ∧ indirect (IrOpView.decodeSlot lo hi) = false := by
  unfold IrOpView.decodeSlot
  rw [beq_iff_eq.mp h]; exact ⟨rfl, rfl⟩

theorem next_call {lo : UInt64} (hi : UInt64) (pc : Nat) (h : (IrOpView.byte0 lo == 15) = true) :
    successors pc (IrOpView.decodeSlot lo hi) = [(IrOpView.word0 hi).toNat, pc + 1] ∧ indirect (IrOpView.decodeSlot lo hi) = false := by
  unfold IrOpView.decodeSlot
  rw [beq_iff_eq.mp h]; exact ⟨rfl, rfl⟩

theorem next_callReg {lo : UInt64} (hi : UInt64) (h : (IrOpView.byte0 lo == 17) = true) : indirect (IrOpView.decodeSlot lo hi) = true := by
  unfold IrOpView.decodeSlot
  rw [beq_iff_eq.mp h]; rfl

theorem next_other {lo : UInt64} (hi : UInt64) (h : (IrOpView.byte0 lo == 17) = false) : indirect (IrOpView.decodeSlot lo hi) = false := by
  unfold IrOpView.decodeSlot
  generalize IrOpView.byte0 lo = t at h
  revert h
  split <;> first | exact fun _ => rfl | exact fun h => absurd h (by decide)

theorem target_lt {pc : Nat} (h : pc < 2 ^ 31) (o : Int16) : jumpTargetPc pc o < 2 ^ 32 := by
  have := o.toInt_lt
  unfold jumpTargetPc
  omega

/-- Where control goes from a slot fits in a word, and there are at most two ways. -/
theorem ways (pc : Nat) (h : pc < 2 ^ 31) (op : IrOpView) : successors pc op = [] ∨ (∃ a, a < 2 ^ 32 ∧ successors pc op = [a]) ∨
    ∃ a b, a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ successors pc op = [a, b] := by
  have one : pc + 1 < 2 ^ 32 := by omega
  cases op with
  | empty => exact Or.inl rfl
  | exit => exact Or.inl rfl
  | callReg => exact Or.inl rfl
  | callImm t => exact Or.inr (Or.inr ⟨_, _, t.toNat_lt, one, rfl⟩)
  | ja o => exact Or.inr (Or.inl ⟨_, target_lt h o, rfl⟩)
  | jcc64Imm _ _ o _ => exact Or.inr (Or.inr ⟨_, _, target_lt h o, one, rfl⟩)
  | jcc64Reg _ _ _ o => exact Or.inr (Or.inr ⟨_, _, target_lt h o, one, rfl⟩)
  | jcc32Imm _ _ o _ => exact Or.inr (Or.inr ⟨_, _, target_lt h o, one, rfl⟩)
  | jcc32Reg _ _ _ o => exact Or.inr (Or.inr ⟨_, _, target_lt h o, one, rfl⟩)
  | fusedCmpBranch _ _ _ _ _ _ o _ _ =>
    refine Or.inr (Or.inr ⟨_, _, ?_, ?_, rfl⟩)
    · have := o.toInt_lt; unfold jumpTargetPc; omega
    · omega
  | macroOp k span a b c d e f g arg1 =>
    have hs := span.toNat_lt
    have hst : (if span == 0 then 1 else span.toNat) < 257 := by split <;> omega
    cases k
    case pubkeyEqBranch =>
      refine Or.inr (Or.inr ⟨_, _, ?_, ?_, rfl⟩)
      · have := (Int16.ofUInt16 arg1.toUInt16).toInt_lt
        show ((pc : Int) + ((if span == 0 then 1 else span.toNat : Nat) : Int) + _).toNat < _
        omega
      · show pc + (if span == 0 then 1 else span.toNat) < _; omega
    all_goals
      refine Or.inr (Or.inl ⟨_, ?_, rfl⟩)
      show pc + IrOpView.slotStride _ < _
      unfold IrOpView.slotStride
      split <;> omega
  | lddw => exact Or.inr (Or.inl ⟨pc + 2, by omega, rfl⟩)
  | _ => exact Or.inr (Or.inl ⟨pc + 1, one, rfl⟩)

theorem bit_place (pc : UInt32) : (pc >>> 3).toUInt64.toNat = pc.toNat / 8 ∧ pc.toUInt8 &&& 7 = (pc.toNat % 8).toUInt8 := by
  refine ⟨by rw [UInt32.toNat_toUInt64, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl, UInt8.toNat_inj.mp ?_⟩
  rw [UInt8.toNat_and, UInt32.toNat_toUInt8, show (7 : UInt8).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  show _ = pc.toNat % 8 % 256
  omega

theorem bit_test : ∀ (k : Fin 8) (x : UInt8), ((x &&& ((1 : UInt8) <<< k.val.toUInt8)) == 0) = !((x >>> k.val.toUInt8 &&& 1) == 1) := by
  intro k x
  have h : ∀ (k : Fin 8) (b : BitVec 8), ((UInt8.ofBitVec b &&& ((1 : UInt8) <<< k.val.toUInt8)) == 0) = !((UInt8.ofBitVec b >>> k.val.toUInt8 &&& 1) == 1) := by
    decide +kernel
  exact h k x.toBitVec

theorem reach_eq (p : PackedIrProg) (hz : p.slots.size % 16 = 0) (n : UInt32) (hn : n.toNat = p.numSlots) (hs : p.numSlots < 2 ^ 31) (nb : Nat) :
    ∀ (fuel : Nat) (pc : UInt32) (todo : Array UInt32) (seen : ByteArray),
      (reach p n fuel pc todo seen).map (⟨nb, ·⟩) = walk p fuel (pc.toNat :: aside todo) ⟨nb, seen⟩
  | 0, _, _, _ => rfl
  | fuel + 1, pc, todo, seen => by
    have ih := reach_eq p hz n hn hs nb fuel
    have pop : ∀ seen, (if h : todo.size = 0 then some seen else reach p n fuel (todo[todo.size - 1]'(by omega)) todo.pop seen).map (⟨nb, ·⟩) =
        walk p fuel (aside todo) ⟨nb, seen⟩ := fun seen => by
      split
      · rename_i h; rw [aside_nil h]; cases fuel <;> rfl
      · rename_i h; rw [ih, ← aside_pop h]
    obtain ⟨p1, p2⟩ := bit_place pc
    have ht : (pc < n && (if pc.toNat / 8 < seen.size then seen.get! (pc.toNat / 8) else 0) &&& ((1 : UInt8) <<< (pc.toNat % 8).toUInt8) == 0) =
        decide (pc.toNat < p.numSlots ∧ (⟨nb, seen⟩ : BitSet).test pc.toNat = false) := by
      have e1 : (decide (pc < n) : Bool) = decide (pc.toNat < p.numSlots) := decide_eq_decide.mpr (by rw [UInt32.lt_iff_toNat_lt, hn])
      have e2 : ((if pc.toNat / 8 < seen.size then seen.get! (pc.toNat / 8) else 0) &&& ((1 : UInt8) <<< (pc.toNat % 8).toUInt8) == 0) =
          !(⟨nb, seen⟩ : BitSet).test pc.toNat := by
        rw [bit_test ⟨pc.toNat % 8, by omega⟩]
        unfold BitSet.test
        dsimp only
        split
        · rfl
        · rw [UInt8.zero_shiftRight]; rfl
      rw [e1, e2]
      cases (⟨nb, seen⟩ : BitSet).test pc.toNat <;> simp
    have hset : (⟨nb, seen⟩ : BitSet).set pc.toNat = ⟨nb, if pc.toNat / 8 < seen.size then
        seen.set! (pc.toNat / 8) ((if pc.toNat / 8 < seen.size then seen.get! (pc.toNat / 8) else 0) ||| ((1 : UInt8) <<< (pc.toNat % 8).toUInt8)) else seen⟩ := by
      rw [set_eq]
      unfold setBit
      dsimp only
      split
      · rfl
      · rfl
    rw [reach]
    dsimp only
    rw [p1, p2, ht]
    by_cases hc : pc.toNat < p.numSlots ∧ (⟨nb, seen⟩ : BitSet).test pc.toNat = false
    rotate_left
    · rw [decide_eq_false hc, ite_eq_right Bool.false_ne_true, walk_skip p fuel _ _ _ hc]; exact pop seen
    rw [decide_eq_true hc, ite_eq_left rfl, walk_visit p fuel _ _ _ hc, hset]
    generalize (if pc.toNat / 8 < seen.size then _ else seen) = seen'
    have hp := hc.1
    have e1 : (pc + 1).toNat = pc.toNat + 1 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by show pc.toNat + 1 < _; omega)
    have e2 : (pc + 2).toNat = pc.toNat + 2 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by show pc.toNat + 2 < _; omega)
    -- the two words of the slot
    have hw : p.getSlot pc.toNat = IrOpView.decodeSlot (SlotWord.lo p pc) (second p pc) := by
      rw [getSlot_eq_words, SlotWord.lo_eq]
      unfold second
      rw [SlotWord.off_eq (by decide), show 2 ^ (4 : UInt64).toNat = 16 from rfl]
      split
      · rfl
      · rename_i h
        have h0 : FastByteSlab.baReadU64LE p.slots (16 * pc.toNat) = 0 := by unfold FastByteSlab.baReadU64LE; rw [ite_eq_right (by omega)]
        rw [h0]; rfl
    by_cases h : among 0x0ff903be (IrOpView.byte0 (SlotWord.lo p pc)) = true
    · obtain ⟨a, b⟩ := next_easy (second p pc) pc.toNat h
      rw [ite_eq_left h, hw, a, b, ite_eq_right Bool.false_ne_true, ih, e1]; rfl
    rw [ite_eq_right h]
    by_cases h : (IrOpView.byte0 (SlotWord.lo p pc) == 11 || IrOpView.byte0 (SlotWord.lo p pc) == 12 || IrOpView.byte0 (SlotWord.lo p pc) == 13 ||
        IrOpView.byte0 (SlotWord.lo p pc) == 14) = true
    · obtain ⟨a, b⟩ := next_cond (second p pc) pc.toNat h
      rw [ite_eq_left h, hw, a, b, ite_eq_right Bool.false_ne_true, ih, aside_push, e1, SlotWord.jump_eq (by omega)]; rfl
    rw [ite_eq_right h]
    by_cases h : (IrOpView.byte0 (SlotWord.lo p pc) == 10) = true
    · obtain ⟨a, b⟩ := next_jump (second p pc) pc.toNat h
      rw [ite_eq_left h, hw, a, b, ite_eq_right Bool.false_ne_true, ih, SlotWord.jump_eq (by omega)]; rfl
    rw [ite_eq_right h]
    by_cases h : (IrOpView.byte0 (SlotWord.lo p pc) == 6) = true
    · obtain ⟨a, b⟩ := next_lddw (second p pc) pc.toNat h
      rw [ite_eq_left h, hw, a, b, ite_eq_right Bool.false_ne_true, ih, e2]; rfl
    rw [ite_eq_right h]
    by_cases h : (IrOpView.byte0 (SlotWord.lo p pc) == 15) = true
    · obtain ⟨a, b⟩ := next_call (second p pc) pc.toNat h
      rw [ite_eq_left h, hw, a, b, ite_eq_right Bool.false_ne_true, ih, aside_push, e1]; rfl
    rw [ite_eq_right h]
    by_cases h : (IrOpView.byte0 (SlotWord.lo p pc) == 17) = true
    · have b := next_callReg (second p pc) h
      rw [ite_eq_left h, hw, b, ite_eq_left rfl]; rfl
    rw [ite_eq_right h]
    have b := next_other (second p pc) (Bool.not_eq_true _ ▸ h)
    rw [hw, b, ite_eq_right Bool.false_ne_true, ← hw]
    have fit : ∀ {a : Nat}, a < 2 ^ 32 → a.toUInt32.toNat = a := fun h => Nat.mod_eq_of_lt h
    rcases ways pc.toNat (by omega) (p.getSlot pc.toNat) with e | ⟨a, ha, e⟩ | ⟨a, b, ha, hb, e⟩
    · rw [e]; exact pop seen'
    · rw [e]; dsimp only; rw [ih, fit ha]; rfl
    · rw [e]; dsimp only; rw [ih, aside_push, fit ha, fit hb]; rfl

/-- `Reach.mask`. -/
def mask (p : PackedIrProg) (cfg : CfgSummary) : Option BitSet :=
  if p.slots.size % 16 == 0 && p.numSlots < 0x80000000 && p.entryPc < 0x100000000 then
    match reach p p.numSlots.toUInt32 (2 * p.numSlots + 1) p.entryPc.toUInt32 #[] (BitSet.empty p.numSlots).bytes with
    | none => none
    | some seen => some ⟨p.numSlots, seen⟩
  else Reach.mask p cfg

theorem mask_eq (p : PackedIrProg) (cfg : CfgSummary) : mask p cfg = Reach.mask p cfg := by
  unfold mask
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have := reach_eq p h.1.1 p.numSlots.toUInt32 (Nat.mod_eq_of_lt (by omega)) h.1.2 p.numSlots (2 * p.numSlots + 1) p.entryPc.toUInt32 #[] (BitSet.empty p.numSlots).bytes
    rw [show p.entryPc.toUInt32.toNat = p.entryPc from Nat.mod_eq_of_lt h.2] at this
    refine Eq.trans ?_ this
    cases reach p p.numSlots.toUInt32 (2 * p.numSlots + 1) p.entryPc.toUInt32 #[] (BitSet.empty p.numSlots).bytes <;> rfl
  · rfl

#trjitt_verify_axioms mask_eq

end Trjitt.Backend.ReachWords
