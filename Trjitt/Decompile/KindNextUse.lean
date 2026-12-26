-- SPDX-License-Identifier: Apache-2.0

import Trjitt.AxiomGate

namespace Trjitt.Decompile

/-- First use at or after `pos` in a nondecreasing schedule. Search the half-open
    interval [lo, hi), keeping the leftmost match even at repeated positions. -/
def nextAtOrAfter (xs : Array Nat) (pos : Nat) : Option Nat :=
  let rec go (lo hi : Nat) (bound : hi ≤ xs.size) : Nat :=
    if h : lo < hi then
      let mid := (lo + hi) / 2
      if xs[mid]'(by omega) < pos then go (mid + 1) hi bound
      else go lo mid (by omega)
    else lo
  termination_by hi - lo
  decreasing_by all_goals omega
  xs[go 0 xs.size (Nat.le_refl _)]?

/-- Uses on the sibling side of a branch do not count. -/
@[inline] def nextBefore (xs : Array Nat) (pos stop : Nat) : Option Nat :=
  (nextAtOrAfter xs pos).filter (· < stop)

/-- On schedules in traversal order the binary search returns exactly
    the old linear result, including duplicates and absent uses. -/
theorem nextAtOrAfter_eq_find? (xs : Array Nat) (pos : Nat)
    (ordered : ∀ (i j : Nat) (h : i ≤ j) (hj : j < xs.size),
      xs[i]'(Nat.lt_of_le_of_lt h hj) ≤ xs[j]) :
    nextAtOrAfter xs pos = xs.find? (pos ≤ ·) := by
  let first := xs.findIdx (pos ≤ ·)
  have search : ∀ lo hi (bound : hi ≤ xs.size), lo ≤ first → first ≤ hi →
      nextAtOrAfter.go xs pos lo hi bound = first := by
    intro lo hi bound
    induction lo, hi, bound using nextAtOrAfter.go.induct xs pos with
    | case1 lo hi bound h mid small ih =>
      intro _ high
      rw [nextAtOrAfter.go, dite_eq_left h, ite_eq_left small]
      apply ih _ high
      exact Array.lt_findIdx_of_not (i := mid) (by omega) fun i le p =>
         Nat.not_le.mpr (Nat.lt_of_le_of_lt (ordered i mid le (by omega)) small) (of_decide_eq_true p)
    | case2 lo hi bound h mid big ih =>
      intro low _
      rw [nextAtOrAfter.go, dite_eq_left h, ite_eq_right big]
      apply ih low
      apply Nat.le_of_not_gt
      intro lt
      exact big (Nat.lt_of_not_ge (of_decide_eq_false (Array.not_of_lt_findIdx lt)))
    | case3 lo hi bound h =>
      intro low high
      rw [nextAtOrAfter.go, dite_eq_right h]; omega
  rw [nextAtOrAfter, search _ _ _ (Nat.zero_le _) Array.findIdx_le_size, Array.find?_eq_getElem?_findIdx]

#trjitt_verify_axioms nextAtOrAfter_eq_find?

end Trjitt.Decompile
