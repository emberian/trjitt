import Trjitt.Backend.X64MeterCheck

/-!
# A run behind the end of its units comes back

The native code looks at the meter only where the plan has a test, so it may run on when the guest has no units left. `dead_back`: under a
right plan (`MeterOk`) it does so for finitely many blocks, and its meter stays far inside 64 bits.

The induction goes over the units first: every block costs at least one. A test may let such a run pass, because the plan may hold units in
advance, but not below `-2 * reach`. From there on it stops at the next test, and `stackRank` bounds the blocks without one.
-/

set_option autoImplicit false

namespace Trjitt.Backend.X64MeterCheck

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit.Meter

variable {ir : PackedIrProg} {hs : Array X64Stream.Header} {callee : Nat → Bool} {ms : Array At}

/-- Behind block `i` and `more` units, a way may come to `k`: it looks, or knows of all units since the last look. -/
def Fits (hs : Array X64Stream.Header) (ms : Array At) (i more : Nat) (k : At) : Prop :=
  k.test = true ∨ (if ms[i]!.test then 0 else ms[i]!.run) + hs[i]!.blockMaxCu.toNat + more ≤ k.run

/-- **A way out of block `i` to the label of another**, for `u` units. `rs` are the return sites of the pending calls, the last one first. -/
inductive Way (hs : Array X64Stream.Header) (ms : Array At) (i : Nat) (rs : List At) : Nat → List At → Nat → Prop
  | near {j u : Nat} (h : Fits hs ms i 0 ms[j]!) (hl : ms[j]!.test = true ∨ ms[j]!.leaf = ms[i]!.leaf) (hu : u ≤ hs[i]!.blockMaxCu.toNat) :
      Way hs ms i rs j rs u
  /-- Over a callee whose work the block does itself. -/
  | over {j u : Nat} (h : Fits hs ms i 0 ms[j]!) (hl : ms[j]!.test = true ∨ ms[j]!.leaf = ms[i]!.leaf) (hc : ms[i]!.leaf = false)
      (hu : u ≤ hs[i]!.blockMaxCu.toNat + 2 ^ 19) : Way hs ms i rs j rs u
  | call {j u : Nat} {r : At} (hc : ms[i]!.leaf = false) (hj : ms[j]!.test = true ∨ ms[j]!.leaf = true) (h : Fits hs ms i 0 r)
      (hu : u ≤ hs[i]!.blockMaxCu.toNat) : Way hs ms i rs j (r :: rs) u
  | back {j u : Nat} {rs' : List At} (h : rs = ms[j]! :: rs') (hu : u ≤ hs[i]!.blockMaxCu.toNat) :
      Way hs ms i rs j rs' u
  /-- An indirect call. Its block looks. -/
  | far {j u : Nat} {rs' : List At} (h : ms[i]!.test = true) : Way hs ms i rs j rs' u

/-- Between blocks without a test the rank falls, by one at least for every 1024 units. -/
theorem Way.rank {i j u : Nat} {rs rs' : List At} (B : BlockMeterOk ir hs callee ms i) (hi : ms[i]!.test = false) (hj : ms[j]!.test = false)
    (w : Way hs ms i rs j rs' u) : stackRank ms[j]! rs' < stackRank ms[i]! rs ∧ u ≤ 1024 * (stackRank ms[i]! rs - stackRank ms[j]! rs') := by
  have hpos := B.cost_pos
  have hb : bound = 1024 := rfl
  have hrb := B.run_bound.resolve_left (by rw [hi]; decide)
  rw [hb] at hrb
  have near : ∀ {k : At}, Fits hs ms i 0 k → k.test = false → frameRem k < frameRem ms[i]! := fun h ht => by
    have h := h.resolve_left (by rw [ht]; decide)
    rw [hi] at h
    unfold frameRem
    rw [hi, ht]
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [hb]
    omega
  have rem : frameRem ms[i]! = 1024 - ms[i]!.run := by unfold frameRem; rw [hi]; rfl
  cases w with
  | near h hl hu =>
    have hl := hl.resolve_left (by rw [hj]; decide)
    have hf := near h hj
    unfold stackRank
    rw [hb]
    rw [hl]
    cases ms[i]!.leaf <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  | over h hl hc hu =>
    have hl := hl.resolve_left (by rw [hj]; decide)
    have hf := near h hj
    unfold stackRank
    rw [hb]
    rw [hl, hc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  | call hc hl h hu =>
    rename_i r
    have hl := hl.resolve_left (by rw [hj]; decide)
    have hf : frameRem r < frameRem ms[i]! := by
      cases ht : r.test with
      | false => exact near h ht
      | true => rw [show frameRem r = 0 by unfold frameRem; rw [ht]; rfl]; omega
    have hle := frameRem_le_bound ms[j]!
    rw [hb] at hle
    unfold stackRank
    rw [hb]
    rw [hl, hc]
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
    omega
  | back h hu =>
    subst h
    unfold stackRank
    rw [hb]
    cases ms[i]!.leaf <;> cases ms[j]!.leaf <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] <;> omega
  | far h => rw [hi] at h; cases h

theorem sum_frameRem_le (rs : List At) : (rs.map frameRem).sum ≤ bound * rs.length := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have := frameRem_le_bound r
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

theorem stackRank_le (m : At) (rs : List At) : stackRank m rs ≤ (bound * (rs.length + 1)) * (bound + 1) := by
  have h1 := frameRem_le_bound m
  have h2 := sum_frameRem_le rs
  have hb : bound = 1024 := rfl
  rw [hb] at h1 h2
  unfold stackRank
  rw [hb]
  dsimp only
  split <;> omega

/-- **A run without units comes back.** `S i v rs s`: the host's state `s` is at the label of block `i`, the guest has `v` units, and its
    pending calls return to `rs`. `goes`: from there the host comes back, or it comes to another label. `looks`: a failed test sends it back. -/
theorem dead_back {σ : Type} {Back : σ → Prop} {S : Nat → Int → List At → σ → Prop} (M : MeterOk ir hs callee ms)
    (lt : ∀ {i v rs s}, S i v rs s → i < hs.size ∧ rs.length < 2 ^ 31)
    (looks : ∀ {i v rs s}, S i v rs s → -2 ^ 62 + 2 ^ 28 < v → ms[i]!.test = true → v - ms[i]!.paid < 0 → v < ms[i]!.sure → Back s)
    (goes : ∀ {i v rs s}, S i v rs s → -2 ^ 62 + 2 ^ 28 < v → v < 0 → Back s ∨
      ∃ j u rs' s', S j (v - (u : Nat)) rs' s' ∧ (Back s' → Back s) ∧ 1 ≤ u ∧ u ≤ 2 ^ 28 ∧ Way hs ms i rs j rs' u)
    {i : Nat} {v : Int} {rs : List At} {s : σ} (h : S i v rs s) (hv : v < 0) (hlo : -2 ^ 30 ≤ v) : Back s := by
  have hr : reach = 2 ^ 20 := rfl
  -- below the line, a test sends it back
  have stop : ∀ {i v rs s}, S i v rs s → -2 ^ 62 + 2 ^ 28 < v → v < -(2 * (reach : Int)) → ms[i]!.test = true → Back s := fun h h1 h2 ht => by
    have := (M.block _ (lt h).1).tested_fails_of_cu_low (by omega) h2
    exact looks h h1 ht this.1 this.2
  have low : ∀ (n : Nat) {i v rs s}, S i v rs s → stackRank ms[i]! rs = n → v < -(2 * (reach : Int)) → -2 ^ 62 + 2 ^ 29 + 1024 * (n : Int) < v → Back s := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i v rs s h hn h2 h1
      cases ht : ms[i]!.test with
      | true => exact stop h (by omega) h2 ht
      | false =>
        rcases goes h (by omega) (by omega) with hb | ⟨j, u, rs', s', h', hb, -, hu, w⟩
        · exact hb
        · cases htj : ms[j]!.test with
          | true => exact hb (stop h' (by omega) (by omega) htj)
          | false =>
            obtain ⟨r1, r2⟩ := w.rank (M.block _ (lt h).1) ht htj
            exact hb (ih _ (by omega) h' rfl (by omega) (by omega))
  have high : ∀ (k : Nat) {i v rs s}, S i v rs s → v < 0 → -2 ^ 31 ≤ v → v + 2 ^ 31 ≤ k → Back s := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro i v rs s h h0 h1 hk
      by_cases h2 : v < -(2 * (reach : Int))
      · have hl := (lt h).2
        have hr1 := stackRank_le ms[i]! rs
        have hb : bound = 1024 := rfl
        rw [hb] at hr1
        exact low _ h rfl h2 (by omega)
      · rcases goes h (by omega) h0 with hb | ⟨j, u, rs', s', h', hb, hu0, hu, -⟩
        · exact hb
        · exact hb (ih (v - (u : Nat) + 2 ^ 31).toNat (by omega) h' (by omega) (by omega) (by omega))
  exact high (v + 2 ^ 31).toNat h hv (by omega) (by omega)

#trjitt_verify_axioms Way.rank
#trjitt_verify_axioms dead_back

end Trjitt.Backend.X64MeterCheck
