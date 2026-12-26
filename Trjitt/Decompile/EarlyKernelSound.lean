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

/-! ## Multi-tier per-account validation, generalized balance shift, and 64-bit chunk masks -/

/-- Header metadata equivalence (`region[0]` non-balance metadata: `owner` and `data_len`). -/
def HdrSame (a b : AcctSt) : Prop :=
  (∀ j, a.owner j = b.owner j) ∧ a.len = b.len

/-- Account `g`'s data slice (`region[1]`) was never read during `q` on `A`. -/
def DataUnread {α : Type} (q : Look α) (A : Bank) (g : Nat) : Prop :=
  ∀ o v, .place g (.data o) v ∉ (q.run A fun _ => 0).seen

theorem verOk_acctOk (name now ovEq : ByteArray) (i : UInt64) :
    acctOk name now ovEq i = verOk (word name i) (word now i) (word ovEq i != 0) := rfl

/-- A version names a snapshot of one account. A write to that account
advances its counter without wrapping. Other accounts can change freely. -/
inductive VersionTrail (g : Nat) (A : Bank) (s : UInt64) : Bank → UInt64 → Prop
  | start : s < overlay_ → VersionTrail g A s A s
  | other {B : Bank} {v : UInt64} (t : VersionTrail g A s B v)
      (k : Nat) (a : AcctSt) (h : k ≠ g) :
      VersionTrail g A s (fun i => if i = k then a else B i) v
  | write {B : Bank} {v : UInt64} (t : VersionTrail g A s B v) (C : Bank)
      {u : UInt64} (inc : v < u) (bound : u < overlay_) : VersionTrail g A s C u

theorem VersionTrail.valid {A B : Bank} {g : Nat} {s v : UInt64}
    (t : VersionTrail g A s B v) :
    s < overlay_ ∧ s.toNat ≤ v.toNat ∧ (s = v → B g = A g) := by
  induction t with
  | start hs => exact ⟨hs, Nat.le_refl _, fun _ => rfl⟩
  | other _ k a h ih =>
    exact ⟨ih.1, ih.2.1, fun e => by simpa only [ite_eq_right (Ne.symm h)] using ih.2.2 e⟩
  | write _ _ h _ ih =>
    have lt := Nat.lt_of_le_of_lt ih.2.1 (UInt64.lt_iff_toNat_lt.mp h)
    exact ⟨ih.1, Nat.le_of_lt lt, fun e => absurd (congrArg UInt64.toNat e) (Nat.ne_of_lt lt)⟩

/-- The zero padding convention of `AcctSt` makes a finite byte comparison complete. -/
def Padded (a : AcctSt) : Prop :=
  (∀ j, 32 ≤ j → a.owner j = 0) ∧ (∀ i, a.len ≤ i → a.data i = 0)

def overlayCompare (a b : AcctSt) : Bool :=
  a.lam == b.lam && a.len == b.len &&
    (List.range 32).all (fun j => a.owner j == b.owner j) &&
    (List.range a.len).all (fun i => a.data i == b.data i)

theorem overlayCompare_refl (a : AcctSt) : overlayCompare a a = true := by
  simp [overlayCompare, List.all_eq_true]

theorem overlayCompare_sound {a b : AcctSt} (ha : Padded a) (hb : Padded b)
    (h : overlayCompare a b = true) : a = b := by
  simp only [overlayCompare, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hl, hn⟩, ho⟩, hd⟩ := h
  refine acct_ext fun p => ?_
  cases p with
  | lam => exact congrArg UInt64.toNat hl
  | len => exact hn
  | owner j =>
    apply congrArg UInt8.toNat
    by_cases hj : j < 32
    · exact ho j hj
    · exact (ha.1 j (Nat.le_of_not_lt hj)).trans (hb.1 j (Nat.le_of_not_lt hj)).symm
  | data i =>
    apply congrArg UInt8.toNat
    by_cases hi : i < a.len
    · exact hd i hi
    · exact (ha.2 i (by omega)).trans (hb.2 i (by omega)).symm

/-- Source of the version fields at the validation boundary. -/
inductive VersionEvidence (A B : Bank) (g : Nat) : UInt64 → UInt64 → Bool → Prop
  | committed {s v : UInt64} {b : Bool} (t : VersionTrail g A s B v) :
      VersionEvidence A B g s v b
  | overlay {v : UInt64} {b : Bool} (ha : Padded (A g)) (hb : Padded (B g))
      (checked : overlayCompare (B g) (A g) = b) : VersionEvidence A B g overlay_ v b

/-- A passing tier-zero check identifies the account by a nonwrapping
write history or by comparing the live and predicted images. -/
theorem verOk_sound {A B : Bank} {g : Nat} {seenVer ver : UInt64} {ovEq : Bool}
    (ev : VersionEvidence A B g seenVer ver ovEq)
    (hok : verOk seenVer ver ovEq = true) : B g = A g := by
  cases ev with
  | committed t =>
    have ne : seenVer ≠ overlay_ := fun h => Nat.ne_of_lt (UInt64.lt_iff_toNat_lt.mp t.valid.1) (congrArg UInt64.toNat h)
    exact t.valid.2.2 (by simpa [verOk, ne] using hok)
  | overlay ha hb checked =>
    exact overlayCompare_sound hb ha (checked.trans (by simpa [verOk] using hok))

/-- Account zero survives a write at one. The prediction hits too, but
changing byte zero of the prediction rejects it. -/
theorem verOk_both_routes :
    ∃ A B C : Bank, (B 1).lam ≠ (A 1).lam ∧
      VersionEvidence A B 0 7 7 false ∧ verOk 7 7 false = true ∧
      VersionEvidence A B 0 overlay_ 7 true ∧ verOk overlay_ 7 true = true ∧
      (C 0).data 0 ≠ (A 0).data 0 ∧
      verOk overlay_ 7 (overlayCompare (B 0) (C 0)) = false := by
  let acct (x : UInt8) : AcctSt := ⟨1, fun _ => 0, 1, fun i => if i = 0 then x else 0⟩
  let A : Bank := fun _ => acct 2
  let B : Bank := fun i => if i = 1 then .gone else A i
  have hp : Padded (A 0) :=
    ⟨fun _ _ => rfl, fun i hi => by change 1 ≤ i at hi; simp [A, acct, show i ≠ 0 by omega]⟩
  refine ⟨A, B, fun _ => acct 3, ?_, .committed (.other (.start (by decide)) 1 .gone (by decide)),
    rfl, .overlay hp hp (overlayCompare_refl _), rfl, ?_, rfl⟩
  · change (0 : UInt64) ≠ 1
    decide
  · change (3 : UInt8) ≠ 2
    decide

/-- Account equality alone cannot certify the reserved non-version. -/
theorem no_reserved_version (A : Bank) (g : Nat) :
    ¬ VersionEvidence A A g none_ none_ false := by
  intro h
  cases h with
  | committed t => exact absurd t.valid.1 (by decide)

/-- Tier 2 (`roomOk`): generalized `[lo, hi]` room characterization for any `u64` balance or accumulator word. -/
theorem roomOk_iff (seen : UInt64) (cs : List Check) (cur : UInt64) :
    roomOk (room seen cs).1 (room seen cs).2 cur = true ↔
      ∀ c ∈ cs, decide (c.of seen ≤ (cur.toNat : Int)) = decide (c.2 ≤ c.1) := by
  unfold roomOk
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact room_iff seen cs cur

/-- Tier 2 (`leastEnd` / `mostEnd` / `balance`): closing any `u64` balance room with `leastEnd` and `mostEnd`
    rules out both 64-bit unsigned underflow and overflow, guaranteeing exact integer shift `cur + (post - seen)`. -/
theorem balance_no_wrap_sound (lo hi seen post cur : UInt64)
    (h : roomOk (leastEnd lo seen post) (mostEnd hi seen post) cur = true) :
    0 ≤ (cur.toNat : Int) + ((post.toNat : Int) - (seen.toNat : Int)) ∧
    (cur.toNat : Int) + ((post.toNat : Int) - (seen.toNat : Int)) < 2 ^ 64 ∧
    ((balance seen post cur).toNat : Int) = (cur.toNat : Int) + ((post.toNat : Int) - (seen.toNat : Int)) := by
  unfold roomOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlo0, hhi0⟩ := h
  have hs := seen.toNat_lt
  have hp := post.toNat_lt
  have hc := cur.toNat_lt
  unfold leastEnd at hlo0
  have hlow : 0 ≤ (cur.toNat : Int) + ((post.toNat : Int) - (seen.toNat : Int)) := by
    have h1 := ((least_iff lo seen post 0 cur).mp hlo0).2 (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))
    simp only [Check.of, UInt64.toNat_zero] at h1
    omega
  have hhigh : (cur.toNat : Int) + ((post.toNat : Int) - (seen.toNat : Int)) < 2 ^ 64 := by
    unfold mostEnd at hhi0
    by_cases hsp : seen < post
    · rw [ite_eq_left hsp] at hhi0
      have hsp_nat : seen.toNat < post.toNat := UInt64.lt_iff_toNat_lt.mp hsp
      have hsub : (post - seen).toNat = post.toNat - seen.toNat :=
        UInt64.toNat_sub_of_le post seen (UInt64.le_of_lt hsp)
      have hneg : ((0 : UInt64) - (post - seen)).toNat = 2 ^ 64 - (post.toNat - seen.toNat) := by
        rw [UInt64.toNat_sub, hsub]
        simp only [UInt64.toNat_zero]
        omega
      have hnotle : ¬ ((0 : UInt64) - (post - seen) ≤ seen) := by
        rw [UInt64.le_iff_toNat_le, hneg]
        omega
      have h2 := ((most_iff hi seen seen (0 - (post - seen)) cur).mp hhi0).2 hnotle
      simp only [Check.of, hneg] at h2
      omega
    · have hps : post.toNat ≤ seen.toNat :=
        UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hsp)
      omega
  refine ⟨hlow, hhigh, ?_⟩
  unfold balance
  rw [UInt64.toNat_add, UInt64.toNat_sub]
  omega

/-- Little-endian 64-bit accumulator word at byte offset `off` inside `a.data` (e.g. `off = 64` for SPL Token `amount`). -/
def dataWord (a : AcctSt) (off : Nat) : UInt64 :=
  (a.data off).toUInt64 |||
  ((a.data (off + 1)).toUInt64 <<< 8) |||
  ((a.data (off + 2)).toUInt64 <<< 16) |||
  ((a.data (off + 3)).toUInt64 <<< 24) |||
  ((a.data (off + 4)).toUInt64 <<< 32) |||
  ((a.data (off + 5)).toUInt64 <<< 40) |||
  ((a.data (off + 6)).toUInt64 <<< 48) |||
  ((a.data (off + 7)).toUInt64 <<< 56)

/-- Write a 64-bit little-endian accumulator word `w` into `a.data[off .. off + 8)`. -/
def writeDataWord (a : AcctSt) (off : Nat) (w : UInt64) : AcctSt :=
  { a with data := fun o =>
      if o = off then w.toUInt8
      else if o = off + 1 then (w >>> 8).toUInt8
      else if o = off + 2 then (w >>> 16).toUInt8
      else if o = off + 3 then (w >>> 24).toUInt8
      else if o = off + 4 then (w >>> 32).toUInt8
      else if o = off + 5 then (w >>> 40).toUInt8
      else if o = off + 6 then (w >>> 48).toUInt8
      else if o = off + 7 then (w >>> 56).toUInt8
      else a.data o }

/-- Canonical SPL Token `Account.amount` byte offset (`bytes 64..72`). -/
def splTokenAmountOff : Nat := 64

private theorem u64_shl_getLsbD (x s : UInt64) (hs : s.toNat < 64) (i : Nat) (hi : i < 64) :
    (x <<< s).toBitVec.getLsbD i = (decide (s.toNat ≤ i) && x.toBitVec.getLsbD (i - s.toNat)) := by
  have hm : (s.toBitVec % 64#64).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 64 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt64.toBitVec_shiftLeft]
  change (x.toBitVec <<< (s.toBitVec % 64#64).toNat).getLsbD i = _
  rw [hm, BitVec.getLsbD_shiftLeft]
  by_cases hlt : i < s.toNat
  · simp [hi, hlt, show ¬ (s.toNat ≤ i) by omega]
  · simp [hi, hlt, show s.toNat ≤ i by omega]

private theorem u64_shr_getLsbD (x s : UInt64) (hs : s.toNat < 64) (i : Nat) :
    (x >>> s).toBitVec.getLsbD i = x.toBitVec.getLsbD (s.toNat + i) := by
  have hm : (s.toBitVec % 64#64).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 64 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt64.toBitVec_shiftRight]
  change (x.toBitVec >>> (s.toBitVec % 64#64).toNat).getLsbD i = _
  rw [hm, BitVec.getLsbD_ushiftRight]

private theorem u8_toUInt64_getLsbD (x : UInt8) (i : Nat) :
    x.toUInt64.toBitVec.getLsbD i = (decide (i < 8) && x.toBitVec.getLsbD i) := by
  have h : x.toUInt64.toBitVec = x.toBitVec.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
    have hx : x.toNat < 256 := x.toBitVec.isLt
    change x.toUInt64.toNat = x.toNat % 2 ^ 64
    rw [UInt8.toNat_toUInt64]; exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [h, BitVec.getLsbD_setWidth]
  by_cases hi : i < 8
  · simp [hi, show i < 64 by omega]
  · simp [hi, BitVec.getLsbD_of_ge x.toBitVec i (by omega)]

private theorem u64_toUInt8_getLsbD (x : UInt64) (i : Nat) (hi : i < 8) :
    x.toUInt8.toBitVec.getLsbD i = x.toBitVec.getLsbD i := by
  have h : x.toUInt8.toBitVec = x.toBitVec.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt64.toNat_toUInt8 _
  rw [h, BitVec.getLsbD_setWidth]; simp [hi]

private theorem repackU64 (w : UInt64) :
    w.toUInt8.toUInt64 |||
    ((w >>> 8).toUInt8.toUInt64 <<< 8) |||
    ((w >>> 16).toUInt8.toUInt64 <<< 16) |||
    ((w >>> 24).toUInt8.toUInt64 <<< 24) |||
    ((w >>> 32).toUInt8.toUInt64 <<< 32) |||
    ((w >>> 40).toUInt8.toUInt64 <<< 40) |||
    ((w >>> 48).toUInt8.toUInt64 <<< 48) |||
    ((w >>> 56).toUInt8.toUInt64 <<< 56) = w := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbyte : ∀ (s : UInt64), s.toNat < 64 → ∀ k,
      ((w >>> s).toUInt8.toUInt64).toBitVec.getLsbD k =
        (decide (k < 8) && w.toBitVec.getLsbD (s.toNat + k)) := by
    intro s hs k
    rw [u8_toUInt64_getLsbD]
    by_cases hk : k < 8
    · rw [u64_toUInt8_getLsbD _ k hk, u64_shr_getLsbD _ s hs k]
    · simp [hk]
  have h0 : w.toUInt8.toUInt64.toBitVec.getLsbD i = (decide (i < 8) && w.toBitVec.getLsbD i) := by
    rw [u8_toUInt64_getLsbD]
    by_cases hk : i < 8
    · rw [u64_toUInt8_getLsbD _ i hk]
    · simp [hk]
  have s8 : (8 : UInt64).toNat = 8 := rfl
  have s16 : (16 : UInt64).toNat = 16 := rfl
  have s24 : (24 : UInt64).toNat = 24 := rfl
  have s32 : (32 : UInt64).toNat = 32 := rfl
  have s40 : (40 : UInt64).toNat = 40 := rfl
  have s48 : (48 : UInt64).toNat = 48 := rfl
  have s56 : (56 : UInt64).toNat = 56 := rfl
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or]
  rw [u64_shl_getLsbD _ 8 (by decide) i hi,
      u64_shl_getLsbD _ 16 (by decide) i hi,
      u64_shl_getLsbD _ 24 (by decide) i hi,
      u64_shl_getLsbD _ 32 (by decide) i hi,
      u64_shl_getLsbD _ 40 (by decide) i hi,
      u64_shl_getLsbD _ 48 (by decide) i hi,
      u64_shl_getLsbD _ 56 (by decide) i hi,
      h0,
      hbyte 8 (by decide), hbyte 16 (by decide), hbyte 24 (by decide),
      hbyte 32 (by decide), hbyte 40 (by decide), hbyte 48 (by decide), hbyte 56 (by decide),
      s8, s16, s24, s32, s40, s48, s56]
  by_cases c1 : i < 8
  · simp [c1, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega,
      show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
  · by_cases c2 : i < 16
    · simp [c1, show 8 ≤ i by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega,
        show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega, show ¬ (32 ≤ i) by omega,
        show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
    · by_cases c3 : i < 24
      · simp [c1, show ¬ (i - 8 < 8) by omega, show 16 ≤ i by omega, show i - 16 < 8 by omega,
          show 16 + (i - 16) = i by omega, show ¬ (24 ≤ i) by omega, show ¬ (32 ≤ i) by omega,
          show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
      · by_cases c4 : i < 32
        · simp [c1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
            show 24 ≤ i by omega, show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega,
            show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
        · by_cases c5 : i < 40
          · simp [c1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
              show 32 ≤ i by omega, show i - 32 < 8 by omega, show 32 + (i - 32) = i by omega,
              show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
          · by_cases c6 : i < 48
            · simp [c1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                show ¬ (i - 32 < 8) by omega, show 40 ≤ i by omega, show i - 40 < 8 by omega,
                show 40 + (i - 40) = i by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
            · by_cases c7 : i < 56
              · simp [c1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                  show ¬ (i - 32 < 8) by omega, show ¬ (i - 40 < 8) by omega,
                  show 48 ≤ i by omega, show i - 48 < 8 by omega, show 48 + (i - 48) = i by omega,
                  show ¬ (56 ≤ i) by omega]
              · simp [c1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                  show ¬ (i - 32 < 8) by omega, show ¬ (i - 40 < 8) by omega, show ¬ (i - 48 < 8) by omega,
                  show 56 ≤ i by omega, show i - 56 < 8 by omega, show 56 + (i - 56) = i by omega]

theorem dataWord_writeDataWord_self (a : AcctSt) (off : Nat) (w : UInt64) :
    dataWord (writeDataWord a off w) off = w := by
  unfold dataWord writeDataWord
  dsimp only
  simp only [↓reduceIte,
    show off + 1 ≠ off by omega, show off + 2 ≠ off by omega, show off + 2 ≠ off + 1 by omega,
    show off + 3 ≠ off by omega, show off + 3 ≠ off + 1 by omega, show off + 3 ≠ off + 2 by omega,
    show off + 4 ≠ off by omega, show off + 4 ≠ off + 1 by omega, show off + 4 ≠ off + 2 by omega,
    show off + 4 ≠ off + 3 by omega,
    show off + 5 ≠ off by omega, show off + 5 ≠ off + 1 by omega, show off + 5 ≠ off + 2 by omega,
    show off + 5 ≠ off + 3 by omega, show off + 5 ≠ off + 4 by omega,
    show off + 6 ≠ off by omega, show off + 6 ≠ off + 1 by omega, show off + 6 ≠ off + 2 by omega,
    show off + 6 ≠ off + 3 by omega, show off + 6 ≠ off + 4 by omega, show off + 6 ≠ off + 5 by omega,
    show off + 7 ≠ off by omega, show off + 7 ≠ off + 1 by omega, show off + 7 ≠ off + 2 by omega,
    show off + 7 ≠ off + 3 by omega, show off + 7 ≠ off + 4 by omega, show off + 7 ≠ off + 5 by omega,
    show off + 7 ≠ off + 6 by omega]
  exact repackU64 w

theorem writeDataWord_other (a : AcctSt) (off : Nat) (w : UInt64) (p : Place)
    (hp : ∀ k < 8, p ≠ .data (off + k)) :
    (writeDataWord a off w).at p = a.at p := by
  cases p with
  | lam | owner _ | len => rfl
  | data o =>
    unfold writeDataWord AcctSt.at
    dsimp only
    have ne (k : Nat) (hk : k < 8) : o ≠ off + k := fun e => hp k hk (by rw [e])
    have n0 : o ≠ off := by simpa using ne 0 (by omega)
    simp only [n0, ne 1 (by omega), ne 2 (by omega), ne 3 (by omega),
      ne 4 (by omega), ne 5 (by omega), ne 6 (by omega), ne 7 (by omega), ↓reduceIte]

/-- Tier 2 (`dataWord` / SPL Token `u64 amount` at `off = 64`): shifting an in-data 64-bit balance word
    within a closed `[leastEnd, mostEnd]` room stores the exact non-wrapping shifted balance and leaves all
    other account places intact. -/
theorem dataWord_shift_sound (a : AcctSt) (off : Nat) (lo hi seen post : UInt64)
    (h : roomOk (leastEnd lo seen post) (mostEnd hi seen post) (dataWord a off) = true) :
    let a' := writeDataWord a off (balance seen post (dataWord a off))
    0 ≤ ((dataWord a off).toNat : Int) + ((post.toNat : Int) - (seen.toNat : Int)) ∧
    ((dataWord a off).toNat : Int) + ((post.toNat : Int) - (seen.toNat : Int)) < 2 ^ 64 ∧
    ((dataWord a' off).toNat : Int) =
      ((dataWord a off).toNat : Int) + ((post.toNat : Int) - (seen.toNat : Int)) ∧
    ∀ p, (∀ k < 8, p ≠ .data (off + k)) → a'.at p = a.at p := by
  dsimp only
  obtain ⟨h1, h2, h3⟩ := balance_no_wrap_sound lo hi seen post (dataWord a off) h
  rw [dataWord_writeDataWord_self]
  exact ⟨h1, h2, h3, fun p hp => writeDataWord_other a off _ p hp⟩

/-! ### Tier 1: Data-row unread write-lock severing -/

/-- Tier 1 (`unreadDataOk`): when header metadata matches, `account.data` was never read (`dataReadTouched = false`),
    and `lamports` satisfies `[lamLo, lamHi]`, arbitrary prior mutations to `(B g).data` preserve every observation
    made by `q` on account `g`. -/
theorem unreadDataOk_stands_sound {α : Type} {q : Look α} {A B : Bank} {g : Nat}
    {hdrSame dataReadTouched : Bool} {left lamLo lamHi : UInt64} {cs : List Check}
    (hhdr : hdrSame = true → HdrSame (B g) (A g))
    (hunread : dataReadTouched = false → DataUnread q A g)
    (hn : Noted q A g left cs lamLo lamHi)
    (hok : unreadDataOk hdrSame dataReadTouched lamLo lamHi (B g).lam = true) :
    ∀ a ∈ (q.run A fun _ => 0).seen,
      (match a with | .place h _ _ | .least h _ _ => h = g) → a.holds B := by
  unfold unreadDataOk at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hs, hd⟩, h1⟩, h2⟩ := hok
  obtain ⟨hown, hlen⟩ := hhdr hs
  have hun := hunread hd
  have hroom := (room_iff _ _ _).mp ⟨UInt64.le_trans hn.least h1, UInt64.le_trans h2 hn.most⟩
  intro a ha hg
  have self := q.stands_self A _ a ha
  cases a with
  | place h pl v =>
    dsimp only at hg; subst hg
    cases pl with
    | lam =>
      obtain ⟨e1, e2⟩ := hn.read v ha
      have hlam : (B h).lam = (A h).lam := UInt64.le_antisymm (e2 ▸ h2) (e1 ▸ h1)
      show (B h).lam.toNat = v
      rw [hlam]; exact self
    | owner j =>
      show ((B h).owner j).toNat = v
      rw [hown j]; exact self
    | len =>
      show (B h).len = v
      rw [hlen]; exact self
    | data o =>
      exact absurd ha (hun o v)
  | least h y yes =>
    dsimp only at hg; subst hg
    obtain ⟨c, hc, rfl, rfl⟩ := hn.all y yes ha
    exact hroom c hc

/-- Tier 1 (`unreadDataOk`) transaction commit theorem: an untouched write-locked account `p` whose `account.data`
    was overwritten by a prior transaction commits cleanly without invalidation, shifting `p`'s lamports and
    preserving `(B p).data` on unwritten bytes (while applying any blind data writes in `c.wr p`). -/
theorem unreadDataOk_take_sound {t : Tx} {q : Look (Option (Change × Receipt))} (hq : Runs t q)
    {A B : Bank} {c : Change} {r : Receipt} (hr : (q.run A fun _ => 0).val = some (c, r))
    {p : Nat} {hdrSame dataReadTouched : Bool} {left lamLo lamHi : UInt64} {cs : List Check}
    (hhdr : hdrSame = true → HdrSame (B p) (A p))
    (hunread : dataReadTouched = false → DataUnread q A p)
    (hn : Noted q A p left cs lamLo lamHi)
    (hwLam : c.wr p .lam = false)
    (others : ∀ g, t.names g = true → g ≠ p → B g = A g)
    (hok : unreadDataOk hdrSame dataReadTouched lamLo lamHi (B p).lam = true) :
    t.run B = some (fun g =>
      if g = p then
        let merged := mix (c.wr p) (c.vals p) (B p)
        { merged with lam := balance (A p).lam left (B p).lam }
      else if t.names g then c.on (q.run A fun _ => 0).moved A g
      else B g, r) := by
  have stands : Stands (q.run A fun _ => 0).seen B := by
    intro a ha
    have hname := hq.asks A a ha
    have self := q.stands_self A _ a ha
    cases a with
    | place g pl v =>
      by_cases e : g = p
      · subst e
        exact unreadDataOk_stands_sound hhdr hunread hn hok _ ha rfl
      · show (B g).at pl = v
        rw [others g hname e]; exact self
    | least g y yes =>
      by_cases e : g = p
      · subst e
        exact unreadDataOk_stands_sound hhdr hunread hn hok _ ha rfl
      · show decide (y ≤ ((B g).lam.toNat : Int)) = yes
        rw [others g hname e]; exact self
  rw [hq.take hr stands]
  congr 2
  funext g
  by_cases e : g = p
  · subst e
    rw [ite_eq_left rfl]
    unfold unreadDataOk at hok
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
    obtain ⟨⟨_, h1⟩, h2⟩ := hok
    have hroom := (room_iff _ _ _).mp ⟨UInt64.le_trans hn.least h1, UInt64.le_trans h2 hn.most⟩
    have hl := hn.remains
    have h0 := hroom _ hn.last
    have h0' : ((A g).lam.toNat : Int) - left.toNat ≤ (B g).lam.toNat := by
      have z : decide ((0 : UInt64) ≤ left) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))
      rw [show decide (((left, 0) : Check).2 ≤ ((left, 0) : Check).1) = true from z] at h0
      have := of_decide_eq_true h0
      simp only [Check.of, UInt64.toNat_zero] at this; omega
    generalize (q.run A fun _ => 0).moved = m at hl ⊢
    refine acct_ext fun pl => ?_
    by_cases hpl : pl = .lam
    · subst hpl
      show (c.on m B g).lam.toNat = (balance (A g).lam left (B g).lam).toNat
      have a1 := (A g).lam.toNat_lt; have a2 := (B g).lam.toNat_lt; have a3 := left.toNat_lt
      rw [on_lam hwLam, balance, UInt64.toNat_add, UInt64.toNat_sub]
      split
      · omega
      · simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
    · have hm : ({ mix (c.wr g) (c.vals g) (B g) with lam := balance (A g).lam left (B g).lam } : AcctSt).at pl =
          (mix (c.wr g) (c.vals g) (B g)).at pl := by
        cases pl <;> first | exact absurd rfl hpl | rfl
      rw [on_at c m B g hpl, hm, mix_at]
  · rw [ite_eq_right e]
    cases hg : t.names g with
    | true => simp only [↓reduceIte, Change.on, others g hg e]
    | false => obtain ⟨a, b⟩ := hq.stores A c r hr g hg; simp only [Bool.false_eq_true, ↓reduceIte, Change.on, b, mix_none a]

/-! ### Tier 3: 64-bit chunk read/dirty masks and selective `writtenChunks` merge -/

private theorem one_shl_getLsbD :
    ∀ (k i : Fin 64), (((1 : UInt64) <<< (k.1.toUInt64 &&& 63)).toBitVec.getLsbD i.1) = (i.1 == k.1) := by
  decide

theorem chunkIdx_lt_64 (off shift : UInt64) : (chunkIdx off shift).toNat < 64 := by
  unfold chunkIdx
  dsimp only
  split
  · rename_i h
    have := UInt64.lt_iff_toNat_lt.mp h
    simp only [UInt64.reduceToNat] at this
    omega
  · decide

private theorem chunkBit_getLsbD (off shift : UInt64) (i : Nat) (hi : i < 64) :
    (chunkBit off shift).toBitVec.getLsbD i = (i == (chunkIdx off shift).toNat) := by
  have hk := chunkIdx_lt_64 off shift
  have hcast : (chunkIdx off shift).toNat.toUInt64 = chunkIdx off shift :=
    UInt64.toNat_inj.mp (by rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega))
  have h1 := one_shl_getLsbD ⟨(chunkIdx off shift).toNat, hk⟩ ⟨i, hi⟩
  dsimp only at h1
  rw [hcast] at h1
  unfold chunkBit
  exact h1

theorem and_chunkBit_ne_zero_iff (m off shift : UInt64) :
    (m &&& chunkBit off shift) ≠ 0 ↔ m.toBitVec.getLsbD (chunkIdx off shift).toNat = true := by
  have hk := chunkIdx_lt_64 off shift
  constructor
  · intro hne
    cases hm : m.toBitVec.getLsbD (chunkIdx off shift).toNat with
    | true => rfl
    | false =>
      refine absurd ?_ hne
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [UInt64.toBitVec_and, BitVec.getLsbD_and, chunkBit_getLsbD off shift i hi]
      by_cases e : i = (chunkIdx off shift).toNat
      · subst e; simp [hm]
      · have hef : (i == (chunkIdx off shift).toNat) = false := beq_eq_false_iff_ne.mpr e
        simp [hef]
  · intro hm h0
    have hbit := congrArg (fun x : UInt64 => x.toBitVec.getLsbD (chunkIdx off shift).toNat) h0
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, chunkBit_getLsbD off shift _ hk, hm] at hbit
    simp at hbit

theorem chunkMark_spec (mask off shift : UInt64) :
    (chunkMark mask off shift &&& chunkBit off shift) ≠ 0 ∧
    ∀ b : UInt64, (mask &&& b) ≠ 0 → (chunkMark mask off shift &&& b) ≠ 0 := by
  have hk := chunkIdx_lt_64 off shift
  refine ⟨?_, fun b hb h0 => ?_⟩
  · rw [and_chunkBit_ne_zero_iff]
    unfold chunkMark
    rw [UInt64.toBitVec_or, BitVec.getLsbD_or, chunkBit_getLsbD off shift _ hk]
    simp
  · refine hb ?_
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbi := congrArg (fun x : UInt64 => x.toBitVec.getLsbD i) h0
    unfold chunkMark at hbi
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_or, BitVec.getLsbD_or] at hbi
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and]
    cases hm : mask.toBitVec.getLsbD i <;> cases hbb : b.toBitVec.getLsbD i <;> simp [hm, hbb] at hbi ⊢

theorem chunkSelect_spec (writtenChunks chunkMask postWord curWord : UInt64) :
    chunkSelect writtenChunks chunkMask postWord curWord =
      if (writtenChunks &&& chunkMask) != 0 then postWord else curWord := rfl

theorem chunks_disjoint_at (r d off shift : UInt64)
    (hdj : (r &&& d) = 0)
    (hr : (r &&& chunkBit off shift) ≠ 0) :
    (d &&& chunkBit off shift) = 0 := by
  have hrb := (and_chunkBit_ne_zero_iff r off shift).mp hr
  exact Classical.byContradiction fun hdnz => by
    have hdb := (and_chunkBit_ne_zero_iff d off shift).mp hdnz
    have h0 := congrArg (fun x : UInt64 => x.toBitVec.getLsbD (chunkIdx off shift).toNat) hdj
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, hrb, hdb] at h0
    simp at h0

/-- Tier 3 (`chunksOk`): when header metadata matches, `lamports` satisfies `[lamLo, lamHi]`, every read data
    offset sets its bit in `readChunks`, and every data offset modified between `A` and `B` sets its bit in
    `dirtyChunksSince`, `(readChunks & dirtyChunksSince) == 0` guarantees every observation on `g` holds on `B`. -/
theorem chunksOk_stands_sound {α : Type} {q : Look α} {A B : Bank} {g : Nat}
    {hdrSame : Bool} {left lamLo lamHi readChunks dirtyChunksSince shift : UInt64} {cs : List Check}
    (hhdr : hdrSame = true → HdrSame (B g) (A g))
    (hn : Noted q A g left cs lamLo lamHi)
    (hread : ∀ o v, .place g (.data o) v ∈ (q.run A fun _ => 0).seen → (readChunks &&& chunkBit o.toUInt64 shift) ≠ 0)
    (hdirty : ∀ o, (B g).data o ≠ (A g).data o → (dirtyChunksSince &&& chunkBit o.toUInt64 shift) ≠ 0)
    (hok : chunksOk hdrSame lamLo lamHi (B g).lam readChunks dirtyChunksSince = true) :
    ∀ a ∈ (q.run A fun _ => 0).seen,
      (match a with | .place h _ _ | .least h _ _ => h = g) → a.holds B := by
  unfold chunksOk at hok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hs, h1⟩, h2⟩, hdj⟩ := hok
  obtain ⟨hown, hlen⟩ := hhdr hs
  have hroom := (room_iff _ _ _).mp ⟨UInt64.le_trans hn.least h1, UInt64.le_trans h2 hn.most⟩
  intro a ha hg
  have self := q.stands_self A _ a ha
  cases a with
  | place h pl v =>
    dsimp only at hg; subst hg
    cases pl with
    | lam =>
      obtain ⟨e1, e2⟩ := hn.read v ha
      have hlam : (B h).lam = (A h).lam := UInt64.le_antisymm (e2 ▸ h2) (e1 ▸ h1)
      show (B h).lam.toNat = v
      rw [hlam]; exact self
    | owner j =>
      show ((B h).owner j).toNat = v
      rw [hown j]; exact self
    | len =>
      show (B h).len = v
      rw [hlen]; exact self
    | data o =>
      show ((B h).data o).toNat = v
      have heq : (B h).data o = (A h).data o :=
        Classical.byContradiction fun hne =>
          absurd (chunks_disjoint_at readChunks dirtyChunksSince o.toUInt64 shift hdj (hread o v ha)) (hdirty o hne)
      rw [heq]; exact self
  | least h y yes =>
    dsimp only at hg; subst hg
    obtain ⟨c, hc, rfl, rfl⟩ := hn.all y yes ha
    exact hroom c hc

/-- Selective whole-chunk account merge at commit turn: picks `imageG.data o` on chunks in `writtenChunks`,
    preserves `curG.data o` and `curG`'s header on untouched chunks, and stores `newLam`. -/
def mergeAccountChunks (writtenChunks shift : UInt64) (imageG curG : AcctSt) (newLam : UInt64) : AcctSt where
  lam := newLam
  owner := curG.owner
  len := curG.len
  data o := if (writtenChunks &&& chunkBit o.toUInt64 shift) != 0 then imageG.data o else curG.data o

/-- Tier 3 (`chunkMergeOk`) commit theorem: when `chunkMergeOk writtenChunks fullWrittenChunks dirtyChunksSince = true`,
    copying whole chunks marked in `writtenChunks` from the early run's post-image `imageG` and preserving `B g`'s
    chunks elsewhere reproduces the exact byte-level `Change.on` commit `c.on m B g`! -/
theorem chunkMergeOk_commit_sound {α : Type} {q : Look α} {A B : Bank} {c : Change} {g : Nat}
    {left lamLo lamHi writtenChunks fullWrittenChunks dirtyChunksSince shift : UInt64} {cs : List Check}
    (hn : Noted q A g left cs lamLo lamHi)
    (hroomOk : roomOk lamLo lamHi (B g).lam = true)
    (hwLam : c.wr g .lam = false)
    (hwLen : c.wr g .len = false)
    (hwOwn : ∀ j, c.wr g (.owner j) = false)
    (hwrCov : ∀ o, c.wr g (.data o) = true → (writtenChunks &&& chunkBit o.toUInt64 shift) ≠ 0)
    (hfull : ∀ o, (fullWrittenChunks &&& chunkBit o.toUInt64 shift) ≠ 0 → c.wr g (.data o) = true)
    (hdirty : ∀ o, (B g).data o ≠ (A g).data o → (dirtyChunksSince &&& chunkBit o.toUInt64 shift) ≠ 0)
    (hmOk : chunkMergeOk writtenChunks fullWrittenChunks dirtyChunksSince = true) :
    mergeAccountChunks writtenChunks shift (c.on (q.run A fun _ => 0).moved A g) (B g)
      (balance (A g).lam left (B g).lam) =
    c.on (q.run A fun _ => 0).moved B g := by
  unfold roomOk at hroomOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hroomOk
  obtain ⟨h1, h2⟩ := hroomOk
  have hroom := (room_iff _ _ _).mp ⟨UInt64.le_trans hn.least h1, UInt64.le_trans h2 hn.most⟩
  have hl := hn.remains
  have h0 := hroom _ hn.last
  have h0' : ((A g).lam.toNat : Int) - left.toNat ≤ (B g).lam.toNat := by
    have z : decide ((0 : UInt64) ≤ left) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))
    rw [show decide (((left, 0) : Check).2 ≤ ((left, 0) : Check).1) = true from z] at h0
    have := of_decide_eq_true h0
    simp only [Check.of, UInt64.toNat_zero] at this; omega
  unfold chunkMergeOk at hmOk
  simp only [beq_iff_eq] at hmOk
  generalize (q.run A fun _ => 0).moved = m at hl ⊢
  refine acct_ext fun pl => ?_
  cases pl with
  | lam =>
    show (balance (A g).lam left (B g).lam).toNat = (c.on m B g).lam.toNat
    have a1 := (A g).lam.toNat_lt; have a2 := (B g).lam.toNat_lt; have a3 := left.toNat_lt
    rw [on_lam hwLam, balance, UInt64.toNat_add, UInt64.toNat_sub]
    split
    · omega
    · simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  | owner j =>
    have e := on_at c m B g (pl := .owner j) (by simp)
    rw [e, hwOwn j]
    rfl
  | len =>
    have e := on_at c m B g (pl := .len) (by simp)
    rw [e, hwLen]
    rfl
  | data o =>
    have eB := on_at c m B g (pl := .data o) (by simp)
    have eA := on_at c m A g (pl := .data o) (by simp)
    rw [eB]
    show (if (writtenChunks &&& chunkBit o.toUInt64 shift) != 0
          then ((c.on m A g).data o) else (B g).data o).toNat =
         if c.wr g (.data o) then ((c.vals g).data o).toNat else ((B g).data o).toNat
    have eA' : ((c.on m A g).data o).toNat =
        if c.wr g (.data o) then ((c.vals g).data o).toNat else ((A g).data o).toNat := eA
    cases hcw : c.wr g (.data o) with
    | true =>
      have hcov : ((writtenChunks &&& chunkBit o.toUInt64 shift) != 0) = true :=
        bne_iff_ne.mpr (hwrCov o hcw)
      rw [hcov]
      simp only [hcw, ↓reduceIte] at eA' ⊢
      exact eA'
    | false =>
      simp only [hcw, Bool.false_eq_true, ↓reduceIte] at eA' ⊢
      cases hbit : (writtenChunks &&& chunkBit o.toUInt64 shift) != 0 with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        rw [eA']
        have heq : (B g).data o = (A g).data o :=
          Classical.byContradiction fun hne => by
            have hd := (and_chunkBit_ne_zero_iff dirtyChunksSince o.toUInt64 shift).mp (hdirty o hne)
            have hw := (and_chunkBit_ne_zero_iff writtenChunks o.toUInt64 shift).mp (bne_iff_ne.mp hbit)
            have h0bit := congrArg (fun x : UInt64 => x.toBitVec.getLsbD (chunkIdx o.toUInt64 shift).toNat) hmOk
            rw [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_xor, BitVec.getLsbD_xor,
              UInt64.toBitVec_and, BitVec.getLsbD_and, hw, hd] at h0bit
            have hf : fullWrittenChunks.toBitVec.getLsbD (chunkIdx o.toUInt64 shift).toNat = true := by
              cases hfb : fullWrittenChunks.toBitVec.getLsbD (chunkIdx o.toUInt64 shift).toNat <;>
                simp [hfb] at h0bit ⊢
            have hfc := hfull o ((and_chunkBit_ne_zero_iff fullWrittenChunks o.toUInt64 shift).mpr hf)
            rw [hcw] at hfc; cases hfc
        rw [heq]

/-! ### Unified multi-tier per-account and transaction commit theorem -/

/-- Host invariants for account `g` supporting all active tiers of `accountTier`. -/
structure TierWitness {α : Type} (q : Look α) (A B : Bank) (g : Nat)
    (seenVer ver : UInt64) (ovEq hdrSame dataReadTouched : Bool)
    (left lamLo lamHi readChunks dirtyChunksSince shift : UInt64) (cs : List Check) : Prop where
  version : VersionEvidence A B g seenVer ver ovEq
  hdr : hdrSame = true → HdrSame (B g) (A g)
  unread : dataReadTouched = false → DataUnread q A g
  noted : Noted q A g left cs lamLo lamHi
  reads : dataReadTouched = true →
    ∀ o v, .place g (.data o) v ∈ (q.run A fun _ => 0).seen → (readChunks &&& chunkBit o.toUInt64 shift) ≠ 0
  dirty : ∀ o, (B g).data o ≠ (A g).data o → (dirtyChunksSince &&& chunkBit o.toUInt64 shift) ≠ 0

/-- Unified multi-tier account validation theorem: whenever `accountTier` returns a non-zero tier (`1`, `2`, or `3`),
    every observation made by `q` on account `g` holds in `B`! -/
theorem accountTier_stands_sound {α : Type} {q : Look α} {A B : Bank} {g : Nat}
    {seenVer ver : UInt64} {ovEq hdrSame dataReadTouched : Bool}
    {left lamLo lamHi readChunks dirtyChunksSince shift : UInt64} {cs : List Check}
    (hw : TierWitness q A B g seenVer ver ovEq hdrSame dataReadTouched left lamLo lamHi readChunks dirtyChunksSince shift cs)
    (hok : accountTier seenVer ver ovEq hdrSame dataReadTouched lamLo lamHi (B g).lam readChunks dirtyChunksSince ≠ 0) :
    ∀ a ∈ (q.run A fun _ => 0).seen,
      (match a with | .place h _ _ | .least h _ _ => h = g) → a.holds B := by
  unfold accountTier at hok
  by_cases hv : verOk seenVer ver ovEq = true
  · have hEq := verOk_sound hw.version hv
    intro a ha hg
    have self := q.stands_self A _ a ha
    cases a with
    | place h pl v => dsimp only at hg; subst hg; show (B h).at pl = v; rw [hEq]; exact self
    | least h y yes => dsimp only at hg; subst hg; show decide (y ≤ ((B h).lam.toNat : Int)) = yes; rw [hEq]; exact self
  · rw [ite_eq_right hv] at hok
    by_cases hu : unreadDataOk hdrSame dataReadTouched lamLo lamHi (B g).lam = true
    · exact unreadDataOk_stands_sound hw.hdr hw.unread hw.noted hu
    · rw [ite_eq_right hu] at hok
      by_cases hc : chunksOk hdrSame lamLo lamHi (B g).lam readChunks dirtyChunksSince = true
      · cases hdt : dataReadTouched with
        | true =>
          exact chunksOk_stands_sound hw.hdr hw.noted (hw.reads hdt) hw.dirty hc
        | false =>
          have hu' : unreadDataOk hdrSame false lamLo lamHi (B g).lam = true := by
            unfold chunksOk at hc
            unfold unreadDataOk
            simp only [Bool.and_eq_true] at hc ⊢
            exact ⟨⟨⟨hc.1.1.1, rfl⟩, hc.1.1.2⟩, hc.1.2⟩
          rw [hdt] at hu
          exact absurd hu' hu
      · rw [ite_eq_right hc] at hok
        exact absurd rfl hok

/-- Multi-account multi-tier transaction commit theorem: when every named account `g` validates at Tier `1`, `2`, or `3`
    (`accountTier ... ≠ 0`), the early run stands on `B` and `t.run B` commits with `c.on m B` and exact receipt `r`! -/
theorem accountTier_take_sound {t : Tx} {q : Look (Option (Change × Receipt))} (hq : Runs t q)
    {A B : Bank} {c : Change} {r : Receipt} (hr : (q.run A fun _ => 0).val = some (c, r))
    {seenVer ver : Nat → UInt64} {ovEq hdrSame dataReadTouched : Nat → Bool}
    {left lamLo lamHi readChunks dirtyChunksSince shift : Nat → UInt64} {cs : Nat → List Check}
    (hw : ∀ g, t.names g = true →
      TierWitness q A B g (seenVer g) (ver g) (ovEq g) (hdrSame g) (dataReadTouched g)
        (left g) (lamLo g) (lamHi g) (readChunks g) (dirtyChunksSince g) (shift g) (cs g))
    (hok : ∀ g, t.names g = true →
      accountTier (seenVer g) (ver g) (ovEq g) (hdrSame g) (dataReadTouched g)
        (lamLo g) (lamHi g) (B g).lam (readChunks g) (dirtyChunksSince g) ≠ 0) :
    t.run B = some (c.on (q.run A fun _ => 0).moved B, r) := by
  refine hq.take hr ?_
  intro a ha
  have hname := hq.asks A a ha
  cases a with
  | place g pl v => exact accountTier_stands_sound (hw g hname) (hok g hname) _ ha rfl
  | least g y yes => exact accountTier_stands_sound (hw g hname) (hok g hname) _ ha rfl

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

/-- Joint multi-tier witness:
    - Tier 0 (`verOk 7 7 false = true`, `accountTier ... = 1`),
    - Tier 1 (`accountTier 7 8 false true false 155 none_ 700 0 0xFF = 2`: dirty chunks ignored when `dataReadTouched = false`),
    - Tier 2 (`leastEnd` / `mostEnd` credit + debit shift without overflow or underflow),
    - Tier 3 (`accountTier 7 8 false true true 0 none_ 500 (chunkBit 128 6) (chunkBit 0 6) = 3`: chunk 2 read, chunk 0 dirtied -> disjoint!). -/
theorem multiTierWitness :
    accountTier 7 7 false false true 0 0 0 0xFF 0xFF = 1 ∧
    accountTier 7 8 false true false 155 none_ 700 0 0xFFFFFFFFFFFFFFFF = 2 ∧
    accountTier 7 8 false true true 0 none_ 500 (chunkBit 128 6) (chunkBit 0 6) = 3 ∧
    accountTier 7 8 false true true 0 none_ 500 (chunkBit 128 6) (chunkBit 140 6) = 0 ∧
    roomOk (leastEnd 0 100 250) (mostEnd none_ 100 250) (none_ - 150) = true ∧
    roomOk (leastEnd 0 100 250) (mostEnd none_ 100 250) (none_ - 149) = false ∧
    chunkMergeOk (chunkBit 64 6) 0 (chunkBit 0 6) = true ∧
    chunkMergeOk (chunkBit 64 6) 0 (chunkBit 64 6) = false ∧
    chunkMergeOk (chunkBit 64 6) (chunkBit 64 6) (chunkBit 64 6) = true := by
  decide +kernel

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
#trjitt_verify_axioms verOk_sound
#trjitt_verify_axioms verOk_both_routes
#trjitt_verify_axioms no_reserved_version
#trjitt_verify_axioms roomOk_iff
#trjitt_verify_axioms balance_no_wrap_sound
#trjitt_verify_axioms dataWord_writeDataWord_self
#trjitt_verify_axioms dataWord_shift_sound
#trjitt_verify_axioms unreadDataOk_stands_sound
#trjitt_verify_axioms unreadDataOk_take_sound
#trjitt_verify_axioms chunkMark_spec
#trjitt_verify_axioms chunkSelect_spec
#trjitt_verify_axioms chunksOk_stands_sound
#trjitt_verify_axioms chunkMergeOk_commit_sound
#trjitt_verify_axioms accountTier_stands_sound
#trjitt_verify_axioms accountTier_take_sound
#trjitt_verify_axioms Witness.taken
#trjitt_verify_axioms Witness.multiTierWitness

end Trjitt.Decompile.EarlyKernel
