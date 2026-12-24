-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.FissionTree

/-!
# A certificate is good for every larger budget

A tape is certified with a limit of compute units. A program that is called by another starts with
whatever its caller has left, which differs from run to run. `certifyFissionTape_limit`: what is
certified with one limit is certified with every larger one. So a recording is certified with the
most its path can take, and `certifyFissionTree_from` then speaks of every run that has as much.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls

/-- `y` gives what `x` gives, wherever `x` gives something. -/
def TM.Le {α : Type} (x y : TM α) : Prop := ∀ (t : Tab) (r : α × Tab), x.run t = .ok r → y.run t = .ok r

theorem TM.Le.rfl {α : Type} {x : TM α} : x.Le x := fun _ _ h => h

theorem TM.Le.bind {α β : Type} {x y : TM α} {f g : α → TM β} (h : x.Le y) (hf : ∀ a, (f a).Le (g a)) : (x >>= f).Le (y >>= g) := by
  intro t r e
  change (match x.run t with | .ok (a, t') => (f a).run t' | .error e => .error e) = _ at e
  change (match y.run t with | .ok (a, t') => (g a).run t' | .error e => .error e) = _
  cases hx : x.run t with
  | error e' => rw [hx] at e; cases e
  | ok q =>
    rw [hx] at e
    rw [h t q hx]
    exact hf q.1 q.2 r e

theorem TM.Le.ensure {p q : Prop} [Decidable p] [Decidable q] {e : String} (h : p → q) : (ensure p e).Le (FissionCert.ensure q e) := by
  intro t r hr
  unfold FissionCert.ensure at hr ⊢
  by_cases hp : p
  · rw [if_pos hp] at hr
    rw [if_pos (h hp)]
    exact hr
  · rw [if_neg hp] at hr
    cases hr

theorem unitsOk_mono {tp : FissionTape} {tab : Tab} {guards : List Atom} {τ : XSt} {u : Atom} {a b : Nat} (hab : a ≤ b) (hb : b < 2 ^ 40)
    (h : unitsOk tp tab guards τ u a a = true) : unitsOk tp tab guards τ u b b = true := by
  unfold unitsOk at h ⊢
  cases hl : chargeLin tab τ with
  | none => rw [hl] at h; cases h
  | some l =>
    rw [hl] at h
    dsimp only at h ⊢
    simp only [Nat.sub_self, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    refine ⟨⟨⟨⟨⟨h1, h2⟩, Nat.le_refl _⟩, hb⟩, h5⟩, ?_⟩
    cases u with
    | k v => simp only [decide_eq_true_eq] at h6 ⊢; omega
    | v n =>
      simp only [List.any_eq_true] at h6 ⊢
      obtain ⟨g, hg, h6⟩ := h6
      refine ⟨g, hg, ?_⟩
      split at h6
      · rename_i x c heq
        simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at h6 ⊢
        exact ⟨h6.1, by omega⟩
      · cases h6

theorem certifyTM_limit {Ps : Array Prog} {c : Cert} {L : Nat} (h : c.limit ≤ L) (hL : L < 2 ^ 40) : (certifyTM Ps c).Le (certifyTM Ps { c with limit := L }) := by
  unfold certifyTM
  refine .bind .rfl fun q => .bind .rfl fun r => .bind .rfl fun _ => .bind .rfl fun t => ?_
  dsimp only
  split
  · exact .bind (.ensure (unitsOk_mono h hL)) fun _ => .rfl
  · exact .rfl

/-- **What is certified with a limit is certified with every larger one.** -/
theorem certifyFissionTape_limit {Ps : Array Prog} {c : Cert} {L : Nat} (hc : certifyFissionTape Ps c = true) (h : c.limit ≤ L) (hL : L < 2 ^ 40) :
    certifyFissionTape Ps { c with limit := L } = true := by
  unfold certifyFissionTape certify? at hc ⊢
  cases hr : (certifyTM Ps c).run {} with
  | error e => rw [hr] at hc; cases hc
  | ok r =>
    rw [hr] at hc
    rw [certifyTM_limit h hL {} r hr]
    exact hc

/-- **A certified tree on a run with `L` units left**, at least as many as its certificate names. `base` may be the system
calls of any depth of calls: a program that another one calls is the only instruction of its shape, and its handlers are
those of its depth. -/
theorem certifyFissionTree_from {Ps : Array Prog} {c : TreeCert} (hc : certifyFissionTree Ps c = true) {base : Handlers} {M M' : Mem}
    {i : Nat} {u : UInt64} (hS : ∀ P ∈ Ps, ∀ n, BaseOk c.shape M P (base P n)) (hD : Distinct c.shape M) (ht : evalTree Ps c.tape c.tree M = some (i, M', u))
    {L : Nat} (hL : c.limit ≤ L) (hL' : L < 2 ^ 40) {fuel : Nat} (hfuel : L ≤ fuel) :
    u.toNat ≤ L ∧ Promise base Ps fuel { c.at' i c.tape with limit := L } M M' u := by
  obtain ⟨q, hq, he⟩ := evalTree_leaf ht
  have h1 := certifyFissionTape_limit (L := L) (List.all_eq_true.mp hc (i, q) hq) hL hL'
  exact certifyFissionTape_sound (c := { c.at' i q with limit := L }) h1 hS hD he hfuel

/-- A ComputeBudget instruction takes 150 units and does nothing else. So the transaction without it, whose certificate the
engine keeps, and the transaction with it differ by what `certifyFissionTape_budget` allows for: the budget. -/
theorem runIxs_computeBudget {T : FissionCert.Shape} {K : Mem} {Ps : Array Prog} {base : Handlers} {fuel i : Nat} {x : Ix} {xs : List Ix} {M : Mem} {cu : Int}
    (hp : (T.acct x.pid).prog = none) (hk : (T.acct x.pid).key = some BUDGET) (hc : 150 ≤ cu) (hr : T.ret = none) :
    runIxs T K Ps base fuel i (x :: xs) M cu = runIxs T K Ps base fuel (i + 1) xs M (cu - 150) := by
  rw [runIxs, runProgram]
  simp only [hp, hk, if_neg (Int.not_lt.mpr hc), if_true, Shape.keep, hr]

end Trjitt.Decompile.FissionCert
