import Trjitt.Backend.Reach

/-!
# Blocks start at operations

`Strides ir a b`: whole operations lead from slot `a` to slot `b`. `HeadsWf ir` says that every slot the planner
starts a block at is on the walk from slot 0. Without it a block can begin or end in the middle of an operation,
and compiled code loses the way behind it.

The planner marks the program's own leaders, the entry, the slot behind every transfer of control and the places
control goes to (`Reach.directView`). `HeadsWf.of_edges` reduces the property to these four.
-/

namespace Trjitt.Backend.Reach

open Trjitt.Sbpf Trjitt.Ir

/-! ## 1. The walk over operations -/

/-- Whole operations lead from slot `a` to slot `b`. -/
inductive Strides (ir : PackedIrProg) : Nat → Nat → Prop
  | refl (a : Nat) : Strides ir a a
  | step {a b : Nat} : Strides ir (a + (ir.getSlot a).slotStride) b → Strides ir a b

theorem Strides.le {ir : PackedIrProg} {a b : Nat} (h : Strides ir a b) : a ≤ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => omega

theorem Strides.one {ir : PackedIrProg} {a b : Nat} (h : (ir.getSlot a).slotStride = 1)
    (r : Strides ir (a + 1) b) : Strides ir a b := .step (h ▸ r)

theorem Strides.trans {ir : PackedIrProg} {a b c : Nat} (h1 : Strides ir a b)
    (h2 : Strides ir b c) : Strides ir a c := by
  induction h1 with
  | refl => exact h2
  | step _ ih => exact .step (ih h2)

/-- One more operation at the end. -/
theorem Strides.snoc {ir : PackedIrProg} {a b : Nat} (h : Strides ir a b) :
    Strides ir a (b + (ir.getSlot b).slotStride) := h.trans (.step (.refl _))

/-- Two boundaries reached from the same slot lie on one path. -/
theorem Strides.tail {ir : PackedIrProg} {a b c : Nat} (hb : Strides ir a b)
    (hc : Strides ir a c) (hle : b ≤ c) : Strides ir b c := by
  induction hb with
  | refl => exact hc
  | @step a b hb ih =>
    have hlt : a < b := by
      have h1 := hb.le
      have h2 := (ir.getSlot a).slotStride_pos
      omega
    cases hc with
    | refl => omega
    | step hc => exact ih hc hle

/-- No walk stops inside an operation. -/
theorem Strides.not_inside {ir : PackedIrProg} {a b c : Nat} (hb : Strides ir a b) (hc : Strides ir a c)
    (h1 : b < c) (h2 : c < b + (ir.getSlot b).slotStride) : False := by
  cases hb.tail hc (Nat.le_of_lt h1) with
  | refl => omega
  | step h => have := h.le; omega

/-- A walk depends on the strides below its end only. -/
theorem Strides.congr {p q : PackedIrProg} {a b : Nat} (h : Strides p a b)
    (e : ∀ i, i < b → (q.getSlot i).slotStride = (p.getSlot i).slotStride) : Strides q a b := by
  induction h with
  | refl => exact .refl _
  | @step a b h ih =>
    have h1 := h.le
    have h2 := (p.getSlot a).slotStride_pos
    exact .step (by rw [e a (by omega)]; exact ih e)

/-! ## 2. Leaders -/

/-- Slots the planner starts a block at. -/
abbrev hotLeader (ir : PackedIrProg) (pc : Nat) : Prop := (Reach.directView ir).isLeader pc = true

/-- **Blocks start at operations.** `bits`: the leader set has a bit for every slot. -/
structure HeadsWf (ir : PackedIrProg) : Prop where
  bits  : (ir.numSlots + 7) / 8 ≤ ir.leaders.bytes.size
  heads : ∀ pc, pc < ir.numSlots → hotLeader ir pc → Strides ir 0 pc

theorem foldl_set_mono (l : List Nat) (bs : BitSet) {i : Nat} (h : bs.test i = true) :
    (l.foldl BitSet.set bs).test i = true := by
  induction l generalizing bs with
  | nil => exact h
  | cons a l ih => exact ih _ (BitSet.test_set_mono _ a _ h)

theorem foldl_set_size (l : List Nat) (bs : BitSet) : (l.foldl BitSet.set bs).bytes.size = bs.bytes.size := by
  induction l generalizing bs with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, BitSet.size_set]

theorem foldl_set_mem (l : List Nat) (bs : BitSet) {i : Nat} (hi : i ∈ l) (hs : i / 8 < bs.bytes.size) :
    (l.foldl BitSet.set bs).test i = true := by
  induction l generalizing bs with
  | nil => cases hi
  | cons a l ih =>
    rcases List.mem_cons.mp hi with rfl | h
    · exact foldl_set_mono l _ (BitSet.test_set_self bs _ hs)
    · exact ih _ h (by rw [BitSet.size_set]; exact hs)

/-- A bit is set because it was, or because the insertion names it. -/
theorem test_set_cases {bs : BitSet} {a i : Nat} (h : (bs.set a).test i = true) : i = a ∨ bs.test i = true := by
  by_cases e : i = a
  · exact .inl e
  · exact .inr (by rwa [BitSet.test_set_ne bs a i (Ne.symm e)] at h)

theorem foldl_set_cases (l : List Nat) (bs : BitSet) {i : Nat} (h : (l.foldl BitSet.set bs).test i = true) :
    i ∈ l ∨ bs.test i = true := by
  induction l generalizing bs with
  | nil => exact .inr h
  | cons a l ih =>
    rcases ih _ h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · rcases test_set_cases h with rfl | h
      · exact .inl List.mem_cons_self
      · exact .inr h

theorem markDirect_mono (p : PackedIrProg) : ∀ (n pc : Nat) (bs : BitSet) {i : Nat}, bs.test i = true →
    (Reach.markDirect p n pc bs).test i = true
  | 0, _, _, _, h => h
  | n + 1, pc, bs, i, h => by
    rw [Reach.markDirect]
    split
    · exact h
    · apply markDirect_mono p n
      split
      · exact foldl_set_mono _ _ (BitSet.test_set_mono _ _ _ h)
      · exact h

/-- The scan from `pc` marks the slot behind every transfer it meets, and where that goes. -/
theorem markDirect_marks (p : PackedIrProg) : ∀ (n pc : Nat) (bs : BitSet) {q i : Nat}, Strides p pc q →
    q < p.numSlots → q - pc < n → (p.getSlot q).isBlockTerminator = true →
    (i = q + (p.getSlot q).slotStride ∨ i ∈ Reach.starts p q (p.getSlot q)) → i / 8 < bs.bytes.size →
    (Reach.markDirect p n pc bs).test i = true
  | 0, _, _, _, _, _, _, h, _, _, _ => by omega
  | n + 1, pc, bs, q, i, hs, hq, hn, ht, hi, hsz => by
    have hle := hs.le
    rw [Reach.markDirect]
    rw [if_neg (by omega)]
    dsimp only
    cases hs with
    | refl =>
      rw [if_pos ht]
      apply markDirect_mono
      rcases hi with rfl | hi
      · exact foldl_set_mono _ _ (BitSet.test_set_self _ _ hsz)
      · exact foldl_set_mem _ _ hi (by rw [BitSet.size_set]; exact hsz)
    | step hs =>
      have hl := hs.le
      have hp := (p.getSlot pc).slotStride_pos
      refine markDirect_marks p n _ _ hs hq (by omega) ht hi ?_
      split
      · rw [foldl_set_size, BitSet.size_set]; exact hsz
      · exact hsz

/-- The scan marks nothing else. -/
theorem markDirect_cases (p : PackedIrProg) : ∀ (n pc : Nat) (bs : BitSet) {i : Nat},
    (Reach.markDirect p n pc bs).test i = true → bs.test i = true ∨
      ∃ q, Strides p pc q ∧ q < p.numSlots ∧ (p.getSlot q).isBlockTerminator = true ∧
        (i = q + (p.getSlot q).slotStride ∨ i ∈ Reach.starts p q (p.getSlot q))
  | 0, _, _, _, h => .inl h
  | n + 1, pc, bs, i, h => by
    rw [Reach.markDirect] at h
    split at h
    · exact .inl h
    · rename_i hlt
      rcases markDirect_cases p n _ _ h with h | ⟨q, h1, h2⟩
      · split at h
        · rename_i ht
          rcases foldl_set_cases _ _ h with h | h
          · exact .inr ⟨pc, .refl _, by omega, ht, .inr h⟩
          · rcases test_set_cases h with h | h
            · exact .inr ⟨pc, .refl _, by omega, ht, .inl h⟩
            · exact .inl h
        · exact .inl h
      · exact .inr ⟨q, .step h1, h2⟩

theorem HeadsWf.marks {ir : PackedIrProg} (F : HeadsWf ir) {q i : Nat} (hq : Strides ir 0 q) (hlt : q < ir.numSlots)
    (ht : (ir.getSlot q).isBlockTerminator = true)
    (hi : i = q + (ir.getSlot q).slotStride ∨ i ∈ Reach.starts ir q (ir.getSlot q)) (hn : i < ir.numSlots) :
    hotLeader ir i := by
  have hb := F.bits
  exact markDirect_marks ir ir.numSlots 0 _ hq hlt (by omega) ht hi (by rw [BitSet.size_set]; omega)

/-- Control goes from operations to operations. -/
theorem HeadsWf.lands {ir : PackedIrProg} (F : HeadsWf ir) {q i : Nat} (hq : Strides ir 0 q) (hlt : q < ir.numSlots)
    (ht : (ir.getSlot q).isBlockTerminator = true) (hi : i ∈ Reach.starts ir q (ir.getSlot q)) (hn : i < ir.numSlots) :
    Strides ir 0 i := F.heads i hn (F.marks hq hlt ht (.inr hi) hn)

theorem HeadsWf.leader {ir : PackedIrProg} (F : HeadsWf ir) {i : Nat} (hn : i < ir.numSlots)
    (h : ir.isLeader i = true) : Strides ir 0 i := F.heads i hn (directView_keeps ir i h)

theorem HeadsWf.entry {ir : PackedIrProg} (F : HeadsWf ir) (hn : ir.entryPc < ir.numSlots) :
    Strides ir 0 ir.entryPc := by
  have hb := F.bits
  exact F.heads _ hn (markDirect_mono ir _ _ _ (BitSet.test_set_self _ _ (by omega)))

/-- **What has to be shown for `HeadsWf`**: the leaders of the program, its entry and every place control goes to
    are operations. -/
theorem HeadsWf.of_edges {ir : PackedIrProg} (bits : (ir.numSlots + 7) / 8 ≤ ir.leaders.bytes.size)
    (entry : ir.entryPc < ir.numSlots → Strides ir 0 ir.entryPc)
    (leaders : ∀ i, i < ir.numSlots → ir.isLeader i = true → Strides ir 0 i)
    (edges : ∀ q i, Strides ir 0 q → q < ir.numSlots → (ir.getSlot q).isBlockTerminator = true →
      i ∈ Reach.starts ir q (ir.getSlot q) → i < ir.numSlots → Strides ir 0 i) : HeadsWf ir := by
  refine ⟨bits, fun i hi h => ?_⟩
  rcases markDirect_cases ir _ _ _ h with h | ⟨q, h1, h2, h3, rfl | h4⟩
  · rcases test_set_cases h with rfl | h
    · exact entry hi
    · exact leaders i hi h
  · exact h1.snoc
  · exact edges q i h1 h2 h3 h4 hi

#trjitt_verify_axioms HeadsWf.of_edges
#trjitt_verify_axioms HeadsWf.marks

end Trjitt.Backend.Reach
