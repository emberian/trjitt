-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.EarlyKernel
import Trjitt.Decompile.EarlyHost

/-!
# What the answers of the kernel mean

* `changed_none`, `changed_payer`: the answer of `changed` is that of the comparison of all names.
* `room_iff`: a room made with `least` and `most`, one question after the other, has just the balances at which every question is answered as it was.
* `payer_take`: **if the accounts named are what they were, but for the balance of one, and `payer` says yes, then the transaction gives now what the early run left, with `balance` for that one.**
* `all_take`, `first_take`: the same from the tables of names, which is the whole decision that a host makes.
-/

namespace Trjitt.Decompile.EarlyKernel
open PathWindow EarlyRun

/-! ## Names -/

theorem succ_toNat {i n : UInt64} (h : i < n) : (i + 1).toNat = i.toNat + 1 := by
  have h1 := UInt64.lt_iff_toNat_lt.mp h
  have h2 := n.toNat_lt
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega)

theorem differ_spec (a b : ByteArray) (n : UInt64) : ∀ (k : Nat) (i : UInt64), n.toNat - i.toNat = k →
    (differ a b n i = none_ ∧ ∀ j : UInt64, i ≤ j → j < n → word a j = word b j) ∨
      (i ≤ differ a b n i ∧ differ a b n i < n ∧ word a (differ a b n i) ≠ word b (differ a b n i) ∧ ∀ j : UInt64, i ≤ j → j < differ a b n i → word a j = word b j) := by
  intro k
  induction k with
  | zero =>
    intro i hk
    have hn : ¬ i < n := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
    rw [differ, dite_eq_right hn]
    refine .inl ⟨rfl, fun j h1 h2 => ?_⟩
    rw [UInt64.le_iff_toNat_le] at h1; rw [UInt64.lt_iff_toNat_lt] at h2 hn; omega
  | succ k ih =>
    intro i hk
    have hi : i < n := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hs := succ_toNat hi
    rw [differ, dite_eq_left hi]
    by_cases hw : word a i = word b i
    · rw [ite_eq_left (by simpa using hw)]
      have step : ∀ j : UInt64, i ≤ j → j = i ∨ i + 1 ≤ j := fun j h => by
        rw [UInt64.le_iff_toNat_le] at h
        by_cases e : j.toNat = i.toNat
        · exact .inl (UInt64.toNat_inj.mp e)
        · exact .inr (UInt64.le_iff_toNat_le.mpr (by omega))
      rcases ih (i + 1) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
      · exact .inl ⟨h1, fun j a1 a2 => (step j a1).elim (fun e => e ▸ hw) fun e => h2 j e a2⟩
      · refine .inr ⟨?_, h2, h3, fun j a1 a2 => (step j a1).elim (fun e => e ▸ hw) fun e => h4 j e a2⟩
        rw [UInt64.le_iff_toNat_le] at h1 ⊢; omega
    · rw [ite_eq_right (by simpa using hw)]
      refine .inr ⟨UInt64.le_refl _, hi, hw, fun j h1 h2 => ?_⟩
      rw [UInt64.le_iff_toNat_le] at h1; rw [UInt64.lt_iff_toNat_lt] at h2; omega

theorem none_top (i n : UInt64) (h : i < n) : i ≠ none_ := fun e => by
  have h1 := UInt64.lt_iff_toNat_lt.mp h
  have h2 := n.toNat_lt
  have h3 : i.toNat = 2 ^ 64 - 1 := by rw [e]; rfl
  omega

theorem changed_none {name now : ByteArray} {n : UInt64} : changed name now n = none_ ↔ ∀ i : UInt64, i < n → word name i = word now i := by
  have zero : ∀ i : UInt64, i = 0 ∨ 1 ≤ i := fun i => by
    by_cases e : i.toNat = 0
    · exact .inl (UInt64.toNat_inj.mp e)
    · exact .inr (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))
  have pos : ∀ i : UInt64, i < n → n ≠ 0 := fun i h e => by
    have := UInt64.lt_iff_toNat_lt.mp h; rw [e] at this; simp at this
  unfold changed
  dsimp only
  rcases differ_spec name now n _ 1 rfl with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · rw [h1, ite_eq_right (by simp)]
    by_cases hc : (n != 0 && word name 0 != word now 0) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, bne_iff_ne] at hc
      refine ⟨fun h => by simp [none_] at h, fun h => absurd (h 0 ?_) hc.2⟩
      rw [UInt64.lt_iff_toNat_lt]
      have : n.toNat ≠ 0 := fun e => hc.1 (UInt64.toNat_inj.mp e)
      simp only [UInt64.reduceToNat]; omega
    · rw [ite_eq_right hc]
      refine ⟨fun _ i hi => (zero i).elim (fun e => ?_) fun e => h2 i e hi, fun _ => rfl⟩
      subst e
      simp only [Bool.and_eq_true, bne_iff_ne, not_and, Classical.not_not] at hc
      exact hc (pos _ hi)
  · have := none_top _ _ h2
    rw [ite_eq_left (by simpa using this)]
    exact ⟨fun h => absurd h this, fun h => absurd (h _ h2) h3⟩

/-- The answer 0: only the first account has another name. -/
theorem changed_payer {name now : ByteArray} {n : UInt64} (h : changed name now n = 0) : ∀ i : UInt64, i < n → i ≠ 0 → word name i = word now i := by
  intro i hi h0
  unfold changed at h
  dsimp only at h
  have h1i : (1 : UInt64) ≤ i := UInt64.le_iff_toNat_le.mpr (by
    have : i.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    simp only [UInt64.reduceToNat]; omega)
  rcases differ_spec name now n _ 1 rfl with ⟨_, h2⟩ | ⟨h1, h2, h3, h4⟩
  · exact h2 i h1i hi
  · rw [ite_eq_left (by simpa using none_top _ _ h2)] at h
    rw [h, UInt64.le_iff_toNat_le] at h1; simp at h1

/-! ## The room -/

/-- A question about the balance: there was `now`, and at least `x` was asked for. -/
abbrev Check := UInt64 × UInt64

/-- The question, of the balance `L` at the start of a run that began with `start`. -/
def Check.of (start : UInt64) (c : Check) : Int := c.2.toNat - (c.1.toNat - start.toNat)

/-- The least and the most, from all balances on. -/
def room (start : UInt64) (cs : List Check) : UInt64 × UInt64 :=
  cs.foldl (fun r c => (least r.1 start c.1 c.2, most r.2 start c.1 c.2)) (0, none_)

theorem least_iff (lo start now x L : UInt64) : least lo start now x ≤ L ↔ lo ≤ L ∧ (x ≤ now → Check.of start (now, x) ≤ L.toNat) := by
  have a1 := lo.toNat_lt; have a2 := start.toNat_lt; have a3 := now.toNat_lt
  unfold least Check.of
  dsimp only
  by_cases h1 : now < x
  · have := UInt64.lt_iff_toNat_lt.mp h1
    rw [ite_eq_left h1, UInt64.le_iff_toNat_le (a := x)]
    exact ⟨fun h => ⟨h, fun _ => by omega⟩, fun h => h.1⟩
  · have hx := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h1)
    have e1 := UInt64.toNat_sub_of_le _ _ (UInt64.not_lt.mp h1)
    rw [ite_eq_right h1]
    by_cases h2 : start ≤ now - x
    · have := UInt64.le_iff_toNat_le.mp h2
      rw [ite_eq_left h2, UInt64.le_iff_toNat_le (a := x)]
      exact ⟨fun h => ⟨h, fun _ => by omega⟩, fun h => h.1⟩
    · have h2' := UInt64.not_le.mp h2
      have h3 := UInt64.lt_iff_toNat_lt.mp h2'
      have e2 := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h2')
      rw [ite_eq_right h2, UInt64.le_iff_toNat_le (a := x), UInt64.le_iff_toNat_le (a := lo)]
      split
      · rename_i h4
        have := UInt64.lt_iff_toNat_lt.mp h4
        rw [UInt64.le_iff_toNat_le]
        exact ⟨fun h => ⟨by omega, fun _ => by omega⟩, fun h => by have := h.2 hx; omega⟩
      · rename_i h4
        have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h4)
        rw [UInt64.le_iff_toNat_le]
        exact ⟨fun h => ⟨h, fun _ => by omega⟩, fun h => h.1⟩

theorem most_iff (hi start now x L : UInt64) : L ≤ most hi start now x ↔ L ≤ hi ∧ (¬ x ≤ now → ¬ Check.of start (now, x) ≤ L.toNat) := by
  have a1 := L.toNat_lt; have a2 := start.toNat_lt; have a3 := now.toNat_lt; have a4 := x.toNat_lt
  unfold most Check.of
  dsimp only
  by_cases h1 : x ≤ now
  · rw [ite_eq_left h1]; exact ⟨fun h => ⟨h, fun g => absurd h1 g⟩, fun h => h.1⟩
  · have h1' := UInt64.not_le.mp h1
    have hx := UInt64.lt_iff_toNat_lt.mp h1'
    have e1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h1')
    have e2 : (x - now - 1).toNat = x.toNat - now.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e1]; simp only [UInt64.reduceToNat]; omega)), e1]; rfl
    have n1 : (none_).toNat = 2 ^ 64 - 1 := rfl
    have e3 : (none_ - start).toNat = 2 ^ 64 - 1 - start.toNat := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), n1]
    rw [ite_eq_right h1]
    by_cases h2 : none_ - start ≤ x - now - 1
    · have := UInt64.le_iff_toNat_le.mp h2
      rw [ite_eq_left h2]
      exact ⟨fun h => ⟨h, fun _ => by omega⟩, fun h => h.1⟩
    · have h3 := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h2)
      have e4 : (start + (x - now - 1)).toNat = start.toNat + (x.toNat - now.toNat - 1) := by rw [UInt64.toNat_add, e2]; exact Nat.mod_eq_of_lt (by omega)
      rw [ite_eq_right h2, UInt64.le_iff_toNat_le (a := L) (b := hi)]
      split
      · rename_i h4
        have := UInt64.lt_iff_toNat_lt.mp h4
        rw [UInt64.le_iff_toNat_le]
        exact ⟨fun h => ⟨by omega, fun _ => by omega⟩, fun h => by have := h.2 h1; omega⟩
      · rename_i h4
        have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h4)
        rw [UInt64.le_iff_toNat_le]
        exact ⟨fun h => ⟨h, fun _ => by omega⟩, fun h => h.1⟩

/-- **The room has just the balances at which every question is answered as it was.** -/
theorem room_iff (start : UInt64) (cs : List Check) (L : UInt64) :
    ((room start cs).1 ≤ L ∧ L ≤ (room start cs).2) ↔ ∀ c ∈ cs, decide (c.of start ≤ (L.toNat : Int)) = decide (c.2 ≤ c.1) := by
  suffices ∀ (cs : List Check) (r : UInt64 × UInt64), let r' := cs.foldl (fun r c => (least r.1 start c.1 c.2, most r.2 start c.1 c.2)) r
      (r'.1 ≤ L ∧ L ≤ r'.2) ↔ (r.1 ≤ L ∧ L ≤ r.2) ∧ ∀ c ∈ cs, decide (c.of start ≤ (L.toNat : Int)) = decide (c.2 ≤ c.1) by
    have h := this cs (0, none_)
    have all : (0 : UInt64) ≤ L ∧ L ≤ none_ := ⟨UInt64.le_iff_toNat_le.mpr (Nat.zero_le _), UInt64.le_iff_toNat_le.mpr (by have := L.toNat_lt; show _ ≤ 2 ^ 64 - 1; omega)⟩
    exact h.trans ⟨fun h => h.2, fun h => ⟨all, h⟩⟩
  intro cs
  induction cs with
  | nil => intro r; simp
  | cons c cs ih =>
    intro r
    have := ih (least r.1 start c.1 c.2, most r.2 start c.1 c.2)
    dsimp only at this ⊢
    rw [List.foldl_cons, this, least_iff, most_iff, List.forall_mem_cons]
    have key : ((c.2 ≤ c.1 → Check.of start (c.1, c.2) ≤ L.toNat) ∧ (¬ c.2 ≤ c.1 → ¬ Check.of start (c.1, c.2) ≤ L.toNat)) ↔
        decide (c.of start ≤ (L.toNat : Int)) = decide (c.2 ≤ c.1) := by
      rw [decide_eq_decide]
      exact ⟨fun h => ⟨fun a => Classical.not_not.mp fun b => h.2 b a, h.1⟩, fun h => ⟨h.2, fun a b => a (h.1 b)⟩⟩
    rw [← key]
    exact ⟨fun ⟨⟨⟨a, b⟩, c, d⟩, e⟩ => ⟨⟨a, c⟩, ⟨b, d⟩, e⟩, fun ⟨⟨a, c⟩, ⟨b, d⟩, e⟩ => ⟨⟨⟨a, b⟩, c, d⟩, e⟩⟩

/-! ## Taking the result -/

theorem on_at (c : Change) (m : Moves) (X : Bank) (g : Nat) {pl : Place} (h : pl ≠ .lam) : (c.on m X g).at pl = if c.wr g pl then (c.vals g).at pl else (X g).at pl := by
  rw [← mix_at]
  unfold Change.on
  dsimp only
  split
  · rfl
  · cases pl <;> first | exact absurd rfl h | rfl

theorem on_lam {c : Change} {m : Moves} {X : Bank} {g : Nat} (h : c.wr g .lam = false) :
    (c.on m X g).lam = if m g = 0 then (X g).lam else (((X g).lam.toNat : Int) + m g).toNat.toUInt64 := by
  unfold Change.on
  dsimp only
  split <;> simp only [mix, h, Bool.false_eq_true, ↓reduceIte]

/-- **What the host has noted of the balance of account `p`** in the run `q` on `A`, which left it with `left`: a room from `lo` to `hi`. `cs`: its questions. -/
structure Noted {α : Type} (q : Look α) (A : Bank) (p : Nat) (left : UInt64) (cs : List Check) (lo hi : UInt64) : Prop where
  /-- Every question about the balance, with what there was when it was asked. -/
  all : ∀ y yes, .least p y yes ∈ (q.run A fun _ => 0).seen → ∃ c ∈ cs, y = Check.of (A p).lam c ∧ yes = decide (c.2 ≤ c.1)
  /-- The room is no wider than they leave it. -/
  least : (room (A p).lam cs).1 ≤ lo
  most : hi ≤ (room (A p).lam cs).2
  /-- If the run saw the balance itself, the room is that balance. -/
  read : ∀ v, .place p .lam v ∈ (q.run A fun _ => 0).seen → lo = (A p).lam ∧ hi = (A p).lam
  remains : (left.toNat : Int) = (A p).lam.toNat + (q.run A fun _ => 0).moved p
  /-- At the end the host asks for 0 as well. So nothing is taken from the account that is not there, whether or not the run asked. -/
  last : (left, 0) ∈ cs

/-- **The result of an early run, taken on accounts that are what they were but for the balance of `p`.** -/
theorem payer_take {t : Tx} {q : Look (Option (Change × Receipt))} (hq : Runs t q) {A B : Bank} {c : Change} {r : Receipt} (hr : (q.run A fun _ => 0).val = some (c, r))
    {p : Nat} (hp : t.names p = true) {left : UInt64} {cs : List Check} {lo hi : UInt64} (hn : Noted q A p left cs lo hi) (hw : c.wr p .lam = false)
    (others : ∀ g, t.names g = true → g ≠ p → B g = A g) {same : Bool} (rest : same = true → ∀ a, a ≠ .lam → (B p).at a = (A p).at a)
    (yes : payer same lo hi (B p).lam = true) :
    ∃ image, t.run A = some (image, r) ∧
      t.run B = some (fun g => if g = p then { image p with lam := balance (A p).lam left (B p).lam } else if t.names g then image g else B g, r) := by
  unfold payer at yes
  simp only [Bool.and_eq_true, decide_eq_true_eq] at yes
  obtain ⟨⟨hs, h1⟩, h2⟩ := yes
  have rest := rest hs
  have hroom := (room_iff _ _ _).mp ⟨UInt64.le_trans hn.least h1, UInt64.le_trans h2 hn.most⟩
  have stands : Stands (q.run A fun _ => 0).seen B := by
    intro a ha
    have hname := hq.asks A a ha
    have self := q.stands_self A _ a ha
    cases a with
    | place g pl v =>
      show (B g).at pl = v
      by_cases e : g = p
      · subst e
        by_cases h : pl = .lam
        · subst h
          obtain ⟨e1, e2⟩ := hn.read v ha
          have : (B g).lam = (A g).lam := UInt64.le_antisymm (e2 ▸ h2) (e1 ▸ h1)
          show (B g).lam.toNat = v
          rw [this]; exact self
        · rw [rest pl h]; exact self
      · rw [others g hname e]; exact self
    | least g y b =>
      show decide (y ≤ ((B g).lam.toNat : Int)) = b
      by_cases e : g = p
      · subst e
        obtain ⟨c, hc, rfl, rfl⟩ := hn.all y b ha
        exact hroom c hc
      · rw [others g hname e]; exact self
  refine ⟨_, by rw [hq.run A, hr]; rfl, ?_⟩
  rw [hq.take hr stands]
  congr 2
  funext g
  by_cases e : g = p
  · subst e
    rw [ite_eq_left rfl]
    have hl := hn.remains
    have h0 := hroom _ hn.last
    have h0 : ((A g).lam.toNat : Int) - left.toNat ≤ (B g).lam.toNat := by
      have z : decide ((0 : UInt64) ≤ left) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))
      rw [show decide (((left, 0) : Check).2 ≤ ((left, 0) : Check).1) = true from z] at h0
      have := of_decide_eq_true h0
      simp only [Check.of, UInt64.toNat_zero] at this; omega
    generalize (q.run A fun _ => 0).moved = m at hl ⊢
    refine acct_ext fun pl => ?_
    by_cases h : pl = .lam
    · subst h
      show (c.on m B g).lam.toNat = (balance (A g).lam left (B g).lam).toNat
      have a1 := (A g).lam.toNat_lt; have a2 := (B g).lam.toNat_lt; have a3 := left.toNat_lt
      rw [on_lam hw, balance, UInt64.toNat_add, UInt64.toNat_sub]
      split
      · omega
      · simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
    · have e1 := on_at c m B g h
      have e2 := on_at c m A g h
      rw [e1, show ({ c.on m A g with lam := balance (A g).lam left (B g).lam } : AcctSt).at pl = (c.on m A g).at pl by cases pl <;> first | exact absurd rfl h | rfl, e2, rest pl h]
  · rw [ite_eq_right e]
    cases hg : t.names g with
    | true => simp only [↓reduceIte, Change.on, others g hg e]
    | false => obtain ⟨a, b⟩ := hq.stores A c r hr g hg; simp only [Bool.false_eq_true, ↓reduceIte, Change.on, b, mix_none a]

/-! ## The whole decision -/

/-- **What the tables of names say.** `key i` is the account of word `i`; word 0 is the fee payer's. While an account has the name that came with its copy, it is that copy. -/
structure Named (t : Tx) (key : UInt64 → Nat) (name now : ByteArray) (n : UInt64) (A B : Bank) : Prop where
  every : ∀ g, t.names g = true → ∃ i, i < n ∧ key i = g
  names : ∀ i, i < n → word name i = word now i → B (key i) = A (key i)

/-- **`changed` answers that all have their names**: the images of the early run are what the transaction gives now. -/
theorem all_take {t : Tx} {q : Look (Option (Change × Receipt))} (hq : Runs t q) {key : UInt64 → Nat} {name now : ByteArray} {n : UInt64} {A B image : Bank} {r : Receipt}
    (hN : Named t key name now n A B) (hr : t.run A = some (image, r)) (h : changed name now n = none_) : t.run B = some (fun g => if t.names g then image g else B g, r) :=
  hq.take_named (fun g hg => by obtain ⟨i, hi, rfl⟩ := hN.every g hg; exact hN.names i hi (changed_none.mp h i hi)) hr

/-- **`changed` answers 0 and `payer` yes**: the same, with `balance` for the fee payer. -/
theorem first_take {t : Tx} {q : Look (Option (Change × Receipt))} (hq : Runs t q) {key : UInt64 → Nat} {name now : ByteArray} {n : UInt64} {A B : Bank} {c : Change} {r : Receipt}
    (hN : Named t key name now n A B) (hr : (q.run A fun _ => 0).val = some (c, r)) (h : changed name now n = 0) (hp : t.names (key 0) = true) {left : UInt64} {cs : List Check} {lo hi : UInt64}
    (hn : Noted q A (key 0) left cs lo hi) (hw : c.wr (key 0) .lam = false) {same : Bool} (rest : same = true → ∀ a, a ≠ .lam → (B (key 0)).at a = (A (key 0)).at a)
    (yes : payer same lo hi (B (key 0)).lam = true) :
    ∃ image, t.run A = some (image, r) ∧ t.run B =
      some (fun g => if g = key 0 then { image (key 0) with lam := balance (A (key 0)).lam left (B (key 0)).lam } else if t.names g then image g else B g, r) :=
  payer_take hq hr hp hn hw (fun g hg e => by
    obtain ⟨i, hi, rfl⟩ := hN.every g hg
    exact hN.names i hi (changed_payer h i hi fun e' => e (by rw [e']))) rest yes

/-! ## Overlay-fed inputs (uncommitted predecessor chaining and cross-block sysvar prediction) -/

theorem differOv_spec (name now ovEq : ByteArray) (n : UInt64) : ∀ (k : Nat) (i : UInt64), n.toNat - i.toNat = k →
    (differOv name now ovEq n i = none_ ∧ ∀ j : UInt64, i ≤ j → j < n → acctOk name now ovEq j = true) ∨
      (i ≤ differOv name now ovEq n i ∧ differOv name now ovEq n i < n ∧ acctOk name now ovEq (differOv name now ovEq n i) = false ∧
        ∀ j : UInt64, i ≤ j → j < differOv name now ovEq n i → acctOk name now ovEq j = true) := by
  intro k
  induction k with
  | zero =>
    intro i hk
    have hn : ¬ i < n := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
    rw [differOv, dite_eq_right hn]
    refine .inl ⟨rfl, fun j h1 h2 => ?_⟩
    rw [UInt64.le_iff_toNat_le] at h1; rw [UInt64.lt_iff_toNat_lt] at h2 hn; omega
  | succ k ih =>
    intro i hk
    have hi : i < n := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hs := succ_toNat hi
    rw [differOv, dite_eq_left hi]
    cases hok : acctOk name now ovEq i with
    | true =>
      rw [ite_eq_left rfl]
      have step : ∀ j : UInt64, i ≤ j → j = i ∨ i + 1 ≤ j := fun j h => by
        rw [UInt64.le_iff_toNat_le] at h
        by_cases e : j.toNat = i.toNat
        · exact .inl (UInt64.toNat_inj.mp e)
        · exact .inr (UInt64.le_iff_toNat_le.mpr (by omega))
      rcases ih (i + 1) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
      · exact .inl ⟨h1, fun j a1 a2 => (step j a1).elim (fun e => e ▸ hok) fun e => h2 j e a2⟩
      · refine .inr ⟨?_, h2, h3, fun j a1 a2 => (step j a1).elim (fun e => e ▸ hok) fun e => h4 j e a2⟩
        rw [UInt64.le_iff_toNat_le] at h1 ⊢; omega
    | false =>
      rw [ite_eq_right (by decide)]
      refine .inr ⟨UInt64.le_refl _, hi, hok, fun j h1 h2 => ?_⟩
      rw [UInt64.le_iff_toNat_le] at h1; rw [UInt64.lt_iff_toNat_lt] at h2; omega

theorem changedOv_none {name now ovEq : ByteArray} {n : UInt64} :
    changedOv name now ovEq n = none_ ↔ ∀ i : UInt64, i < n → acctOk name now ovEq i = true := by
  have zero : ∀ i : UInt64, i = 0 ∨ 1 ≤ i := fun i => by
    by_cases e : i.toNat = 0
    · exact .inl (UInt64.toNat_inj.mp e)
    · exact .inr (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))
  have pos : ∀ i : UInt64, i < n → n ≠ 0 := fun i h e => by
    have := UInt64.lt_iff_toNat_lt.mp h; rw [e] at this; simp at this
  unfold changedOv
  dsimp only
  rcases differOv_spec name now ovEq n _ 1 rfl with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · rw [h1, ite_eq_right (by simp)]
    by_cases hc : (n != 0 && !acctOk name now ovEq 0) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hc
      refine ⟨fun h => by simp [none_] at h, fun h => ?_⟩
      have h0 : (0 : UInt64) < n := by
        rw [UInt64.lt_iff_toNat_lt]
        have : n.toNat ≠ 0 := fun e => hc.1 (UInt64.toNat_inj.mp e)
        simp only [UInt64.reduceToNat]; omega
      have := h 0 h0
      rw [hc.2] at this; cases this
    · rw [ite_eq_right hc]
      refine ⟨fun _ i hi => (zero i).elim (fun e => ?_) fun e => h2 i e hi, fun _ => rfl⟩
      subst e
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', not_and] at hc
      cases h0 : acctOk name now ovEq 0
      · exact absurd h0 (hc (pos _ hi))
      · rfl
  · have := none_top _ _ h2
    rw [ite_eq_left (by simpa using this)]
    exact ⟨fun h => absurd h this, fun h => by have := h _ h2; rw [h3] at this; cases this⟩

theorem changedOv_payer {name now ovEq : ByteArray} {n : UInt64} (h : changedOv name now ovEq n = 0) :
    ∀ i : UInt64, i < n → i ≠ 0 → acctOk name now ovEq i = true := by
  intro i hi h0
  unfold changedOv at h
  dsimp only at h
  have h1i : (1 : UInt64) ≤ i := UInt64.le_iff_toNat_le.mpr (by
    have : i.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    simp only [UInt64.reduceToNat]; omega)
  rcases differOv_spec name now ovEq n _ 1 rfl with ⟨_, h2⟩ | ⟨h1, h2, h3, h4⟩
  · exact h2 i h1i hi
  · rw [ite_eq_left (by simpa using none_top _ _ h2)] at h
    rw [h, UInt64.le_iff_toNat_le] at h1; simp at h1

/-- **What the tables of names and overlay witnesses say.** Each account `i` either came from `accdb` (verified by version name equality) or from an uncommitted overlay / predicted sysvar (`word name i = overlay_`, verified by exact content witness `word ovEq i ≠ 0`). -/
structure NamedOv (t : Tx) (key : UInt64 → Nat) (name now ovEq : ByteArray) (n : UInt64) (A B : Bank) : Prop where
  every : ∀ g, t.names g = true → ∃ i, i < n ∧ key i = g
  names : ∀ i, i < n → word name i ≠ overlay_ → word name i = word now i → B (key i) = A (key i)
  overlays : ∀ i, i < n → word name i = overlay_ → word ovEq i ≠ 0 → B (key i) = A (key i)

theorem NamedOv.eq_of_ok {t : Tx} {key : UInt64 → Nat} {name now ovEq : ByteArray} {n : UInt64} {A B : Bank}
    (hN : NamedOv t key name now ovEq n A B) {i : UInt64} (hi : i < n) (hok : acctOk name now ovEq i = true) :
    B (key i) = A (key i) := by
  unfold acctOk at hok
  by_cases hov : word name i = overlay_
  · rw [ite_eq_left (by simpa using hov)] at hok
    exact hN.overlays i hi hov (by simpa using hok)
  · rw [ite_eq_right (by simpa using hov)] at hok
    exact hN.names i hi hov (by simpa using hok)

/-- **`changedOv` answers that all accounts hold (by version name or overlay witness)**: the early run's images are exact. -/
theorem all_take_ov {t : Tx} {q : Look (Option (Change × Receipt))} (hq : Runs t q) {key : UInt64 → Nat} {name now ovEq : ByteArray} {n : UInt64} {A B image : Bank} {r : Receipt}
    (hN : NamedOv t key name now ovEq n A B) (hr : t.run A = some (image, r)) (h : changedOv name now ovEq n = none_) :
    t.run B = some (fun g => if t.names g then image g else B g, r) :=
  hq.take_named (fun g hg => by obtain ⟨i, hi, rfl⟩ := hN.every g hg; exact hN.eq_of_ok hi (changedOv_none.mp h i hi)) hr

/-- **`changedOv` answers 0 and `payer` yes**: every non-payer account holds (by version name or overlay witness) and the fee payer shifts validly. -/
theorem first_take_ov {t : Tx} {q : Look (Option (Change × Receipt))} (hq : Runs t q) {key : UInt64 → Nat} {name now ovEq : ByteArray} {n : UInt64} {A B : Bank} {c : Change} {r : Receipt}
    (hN : NamedOv t key name now ovEq n A B) (hr : (q.run A fun _ => 0).val = some (c, r)) (h : changedOv name now ovEq n = 0) (hp : t.names (key 0) = true) {left : UInt64} {cs : List Check} {lo hi : UInt64}
    (hn : Noted q A (key 0) left cs lo hi) (hw : c.wr (key 0) .lam = false) {same : Bool} (rest : same = true → ∀ a, a ≠ .lam → (B (key 0)).at a = (A (key 0)).at a)
    (yes : payer same lo hi (B (key 0)).lam = true) :
    ∃ image, t.run A = some (image, r) ∧ t.run B =
      some (fun g => if g = key 0 then { image (key 0) with lam := balance (A (key 0)).lam left (B (key 0)).lam } else if t.names g then image g else B g, r) :=
  payer_take hq hr hp hn hw (fun g hg e => by
    obtain ⟨i, hi, rfl⟩ := hN.every g hg
    exact hN.eq_of_ok hi (changedOv_payer h i hi fun e' => e (by rw [e']))) rest yes

/-! ## The premises hold together -/

namespace Witness
open EarlyRun.Witness

/-- The questions of `payQ` on `early`, and the one at the end. -/
def checks : List Check := [(1000, 5), (995, 150), (895, 0)]

/-- The payer has 700 now and had 1000. The result of the early run left 895, and what is stored is 595. -/
theorem taken : Noted payQ early 0 895 checks 155 none_ ∧ payer true 155 none_ 700 = true ∧ balance 1000 895 700 = 595 ∧ payer true 155 none_ 154 = false := by
  have seen : (payQ.run early fun _ => 0).seen = [.least 0 5 true, .least 0 155 true, .place 2 (.data 0) 41] := by decide
  refine ⟨⟨fun y yes h => ?_, by decide +kernel, by decide +kernel, fun v h => ?_, by decide, by simp [checks]⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [seen] at h
    simp only [List.mem_cons, Ask.least.injEq, reduceCtorEq, List.not_mem_nil, or_false, true_and] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(1000, 5), by simp [checks], by decide, by decide⟩
    · exact ⟨(995, 150), by simp [checks], by decide, by decide⟩
  · rw [seen] at h; simp at h

end Witness

#trjitt_verify_axioms changed_none
#trjitt_verify_axioms changed_payer
#trjitt_verify_axioms changedOv_none
#trjitt_verify_axioms changedOv_payer
#trjitt_verify_axioms room_iff
#trjitt_verify_axioms payer_take
#trjitt_verify_axioms all_take
#trjitt_verify_axioms first_take
#trjitt_verify_axioms all_take_ov
#trjitt_verify_axioms first_take_ov
#trjitt_verify_axioms Witness.taken

end Trjitt.Decompile.EarlyKernel
