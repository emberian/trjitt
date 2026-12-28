-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate

/-!
# List passes that mostly change nothing

A store forgets the known words that it may change, and cuts the ranges that it touches. Most elements stay, and most of the time all of them do. `List.filter` and
`List.flatMap` build the whole list anew; `flatMapShare` finds the last element that changes and shares everything behind it.
-/

namespace Trjitt.Decompile.Kind

section
variable {α : Type}

/-- One more than the place of the last element that does not stay, or `n`. -/
@[specialize] def lastChanged (same : α → Bool) : List α → (i n : Nat) → Nat
  | [], _, n => n
  | x :: l, i, n => lastChanged same l (i + 1) (if same x then n else i + 1)

/-- The first `n` elements remade, in front of the rest. -/
@[specialize] def remake (same : α → Bool) (f : α → List α) : Nat → List α → List α → List α
  | 0, l, acc => acc.reverseAux l
  | _ + 1, [], acc => acc.reverse
  | n + 1, x :: l, acc => remake same f n l (if same x then x :: acc else (f x).reverseAux acc)

/-- `l.flatMap f`, where `f` gives `[x]` for every `x` that stays the `same`. -/
@[inline] def flatMapShare (same : α → Bool) (f : α → List α) (l : List α) : List α :=
  match lastChanged same l 0 0 with
  | 0 => l
  | n => remake same f n l []

theorem lastChanged_ge (same : α → Bool) : ∀ (l : List α) (i n : Nat), n ≤ i → n ≤ lastChanged same l i n
  | [], _, _, _ => Nat.le_refl _
  | x :: l, i, n, h => by
    unfold lastChanged
    split
    · exact lastChanged_ge same l _ _ (by omega)
    · exact Nat.le_trans (by omega) (lastChanged_ge same l (i + 1) (i + 1) (by omega))

theorem lastChanged_drop (same : α → Bool) : ∀ (l : List α) (i n : Nat), n ≤ i → ∀ x ∈ l.drop (lastChanged same l i n - i), same x = true
  | [], _, _, _ => by simp
  | y :: l, i, n, h => by
    intro x hx
    unfold lastChanged at hx
    by_cases hy : same y = true
    · rw [ite_eq_left hy] at hx
      by_cases hz : lastChanged same l (i + 1) n ≤ i
      · rw [show lastChanged same l (i + 1) n - i = 0 by omega, List.drop_zero] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hy
        · exact lastChanged_drop same l (i + 1) n (by omega) x (by rw [show lastChanged same l (i + 1) n - (i + 1) = 0 by omega]; exact hx)
      · obtain ⟨k, hk⟩ : ∃ k, lastChanged same l (i + 1) n - i = k + 1 := ⟨lastChanged same l (i + 1) n - i - 1, by omega⟩
        rw [hk, List.drop_succ_cons] at hx
        exact lastChanged_drop same l (i + 1) n (by omega) x (by rwa [show lastChanged same l (i + 1) n - (i + 1) = k by omega])
    · rw [ite_eq_right hy] at hx
      have hz := lastChanged_ge same l (i + 1) (i + 1) (by omega)
      obtain ⟨k, hk⟩ : ∃ k, lastChanged same l (i + 1) (i + 1) - i = k + 1 := ⟨lastChanged same l (i + 1) (i + 1) - i - 1, by omega⟩
      rw [hk, List.drop_succ_cons] at hx
      exact lastChanged_drop same l (i + 1) (i + 1) (by omega) x (by rwa [show lastChanged same l (i + 1) (i + 1) - (i + 1) = k by omega])

theorem flatMap_same {same : α → Bool} {f : α → List α} (h : ∀ x, same x = true → f x = [x]) : ∀ (l : List α), (∀ x ∈ l, same x = true) → l.flatMap f = l
  | [], _ => rfl
  | x :: l, hl => by
    rw [List.flatMap_cons, h x (hl x List.mem_cons_self), flatMap_same h l fun y hy => hl y (List.mem_cons_of_mem _ hy)]
    rfl

theorem remake_eq {same : α → Bool} {f : α → List α} (h : ∀ x, same x = true → f x = [x]) :
    ∀ (n : Nat) (l acc : List α), remake same f n l acc = acc.reverse ++ ((l.take n).flatMap f ++ l.drop n)
  | 0, l, acc => by simp [remake, List.reverseAux_eq]
  | n + 1, [], acc => by simp [remake]
  | n + 1, x :: l, acc => by
    unfold remake
    rw [remake_eq h n l]
    split
    · rename_i hx; simp [h x hx]
    · simp [List.reverseAux_eq]

theorem flatMapShare_eq {same : α → Bool} {f : α → List α} (h : ∀ x, same x = true → f x = [x]) (l : List α) : flatMapShare same f l = l.flatMap f := by
  have key := lastChanged_drop same l 0 0 (Nat.le_refl _)
  rw [Nat.sub_zero] at key
  unfold flatMapShare
  split
  · rename_i h0
    rw [h0, List.drop_zero] at key
    exact (flatMap_same h l key).symm
  · rw [remake_eq h, List.reverse_nil, List.nil_append]
    conv => rhs; rw [← List.take_append_drop (lastChanged same l 0 0) l, List.flatMap_append, flatMap_same h _ key]

theorem filter_flatMap (p : α → Bool) : ∀ l : List α, l.filter p = l.flatMap fun x => if p x then [x] else []
  | [] => rfl
  | x :: l => by
    rw [List.filter_cons, List.flatMap_cons, ← filter_flatMap p l]
    split <;> rfl

/-- `l.filter p`. -/
@[inline] def filterShare (p : α → Bool) (l : List α) : List α := flatMapShare p (fun x => if p x then [x] else []) l

theorem filterShare_eq (p : α → Bool) (l : List α) : filterShare p l = l.filter p := by
  rw [filterShare, flatMapShare_eq (fun x hx => by simp [hx]), filter_flatMap]

/-- `l.map f`, where `f` leaves what is the `same`. -/
@[inline] def mapShare (same : α → Bool) (f : α → α) (l : List α) : List α := flatMapShare same (fun x => [f x]) l

theorem mapShare_eq {same : α → Bool} {f : α → α} (h : ∀ x, same x = true → f x = x) (l : List α) : mapShare same f l = l.map f := by
  rw [mapShare, flatMapShare_eq fun x hx => by rw [h x hx]]
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, List.map_cons, ih]; rfl

end
end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.flatMapShare_eq
#trjitt_verify_axioms Trjitt.Decompile.Kind.filterShare_eq
#trjitt_verify_axioms Trjitt.Decompile.Kind.mapShare_eq
