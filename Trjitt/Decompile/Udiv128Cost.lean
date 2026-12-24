-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Udiv128Exec
import Trjitt.Decompile.Udiv128Mk

/-!
# What a cost says

`Cost.steps ρ c` is the number of instructions, for operands `ρ`. The rules by which the certifier puts costs together
(`Cost.fork`, `Cost.seq`, `Bits.at`) keep it.
-/

namespace Trjitt.Decompile.Udiv128
open Sbpf

variable {ρ ρ' : Nat → UInt64} {F : Facts}

/-! ## Values -/

def Bits.val (ρ : Nat → UInt64) : Bits → Nat
  | .nil => 0
  | .ite c ka a kb b r => (if c.den ρ != 0 then ka + a.val ρ else kb + b.val ρ) + r.val ρ

/-- The variables at the head, where the roles stand for the terms `r`. -/
def Roles.env (r : Roles) (ρ : Nat → UInt64) (i : Nat) : UInt64 :=
  if i = 6 then r.u.1.den ρ else if i = 7 then r.u.2.den ρ else if i = 8 then r.q.1.den ρ else if i = 9 then r.q.2.den ρ
  else if i = 10 then r.lu.den ρ else ρ i

/-- `back`: what follows an arrival at the head costs; `loop`: what a loop costs. -/
def Way.eval (back : Roles → Nat) (loop : Roles → Nat → Bits → Way → Nat) (ρ : Nat → UInt64) : Way → Nat
  | .done => 0
  | .back r => back r
  | .fork c ka wa a kb wb b => if c.den ρ != 0 then ka + wa.val ρ + a.eval back loop ρ else kb + wb.val ρ + b.eval back loop ρ
  | .loop r k w b => loop r k w b

/-- At most `n` passes of a loop, whose body costs `k`, `w` and `body`. -/
def passes (k : Nat) (w : Bits) (body : Way) : Nat → (Nat → UInt64) → Nat
  | 0, _ => 0
  | n + 1, ρ => k + w.val ρ + body.eval (fun r => passes k w body n (r.env ρ)) (fun _ _ _ _ => 0) ρ

/-- A loop takes three passes at most (`loop_sound`). -/
def loops (ρ : Nat → UInt64) (r : Roles) (k : Nat) (w : Bits) (b : Way) : Nat := passes k w b 3 (r.env ρ)

def Cost.eval (back : Roles → Nat) (loop : Roles → Nat → Bits → Way → Nat) (ρ : Nat → UInt64) (c : Cost) : Nat :=
  c.k + c.w.val ρ + c.way.eval back loop ρ

/-- **How many instructions.** -/
def Cost.steps (ρ : Nat → UInt64) (c : Cost) : Nat := c.eval (fun _ => 0) (loops ρ) ρ

/-- The operands as variables. -/
def operands (a b c d : UInt64) : Nat → UInt64
  | 2 => a
  | 3 => b
  | 4 => c
  | 5 => d
  | _ => 0

/-! ## The rules -/

variable {back : Roles → Nat} {loop : Roles → Nat → Bits → Way → Nat}

theorem one_eval : Cost.one.eval back loop ρ = 1 := rfl

theorem Bits.val_append (a b : Bits) : (a.append b).val ρ = a.val ρ + b.val ρ := by
  induction a with
  | nil => simp [Bits.append, Bits.val]
  | ite c ka a kb b' r _ _ ih => simp only [Bits.append, Bits.val, ih]; omega

theorem Bits.val_split (w : Bits) : ∀ n, (w.take n).val ρ + (w.drop n).val ρ = w.val ρ := by
  induction w with
  | nil => intro n; cases n <;> rfl
  | ite c ka a kb b r _ _ ih =>
    intro n
    cases n with
    | zero => simp [Bits.take, Bits.drop, Bits.val]
    | succ n => simp only [Bits.take, Bits.drop, Bits.val, Nat.add_assoc, ih n]

theorem drop_len (w : Bits) : w.drop w.len = .nil := by
  induction w with
  | nil => rfl
  | ite c ka a kb b r _ _ ih => exact ih

theorem common_spec (a b : Bits) (n : Nat) : a.drop (a.len - common a b n) = b.drop (b.len - common a b n) := by
  induction n with
  | zero => simp only [common, Nat.sub_zero, drop_len]
  | succ n ih =>
    unfold common
    split
    · rename_i h; exact h.2.2
    · exact ih

theorem Cost.eval_fork (c : T) (a b : Cost) :
    (Cost.fork c a b).eval back loop ρ = if c.den ρ != 0 then a.eval back loop ρ else b.eval back loop ρ := by
  have ka : min a.k b.k + (a.k - min a.k b.k) = a.k := by omega
  have kb : min a.k b.k + (b.k - min a.k b.k) = b.k := by omega
  unfold Cost.fork
  dsimp only
  split
  · rename_i hw
    have hs := common_spec a.w b.w (min a.w.len b.w.len)
    generalize common a.w b.w (min a.w.len b.w.len) = n at hs
    have va := Bits.val_split (ρ := ρ) a.w (a.w.len - n)
    have vb := Bits.val_split (ρ := ρ) b.w (b.w.len - n)
    rw [← hs] at vb
    split
    · rename_i h
      obtain ⟨h1, h2, h3⟩ := h
      rw [h2] at va
      rw [h3] at vb
      simp only [Bits.val, Nat.zero_add] at va vb
      simp only [Cost.eval, hw, ← va, ← vb, h1, Nat.min_self, ite_self]
    · simp only [Cost.eval, Bits.val, hw]
      split <;> omega
  · simp only [Cost.eval, Bits.val, Way.eval]
    split <;> omega

theorem Cost.eval_seq {a b c : Cost} (h : a.seq b = some c) : c.eval back loop ρ = a.eval back loop ρ + b.eval back loop ρ := by
  unfold Cost.seq at h
  split at h
  · rename_i ha
    cases h
    simp only [Cost.eval, Bits.val_append, ha, Way.eval]; omega
  · split at h
    · rename_i hb
      cases h
      simp only [Cost.eval, hb.1, hb.2, Way.eval, Bits.val]; omega
    · cases h

/-! ### Operands put in -/

/-- The variables that the terms `x` stand for. -/
def put (x : List T) (ρ : Nat → UInt64) (i : Nat) : UInt64 := ((x[i - 2]?).getD (.k 0)).den ρ

theorem den_at (h : Holds ρ F) (x : List T) (t : T) : (t.at F x).den ρ = t.den (put x ρ) := by
  induction t with
  | k c => rfl
  | var i => rfl
  | add c a t iha iht => simp only [T.at, den_mkAdd, den_mkScale, iha, iht, T.den]
  | app f a b c d ha hb hc hd =>
    cases f <;> simp only [T.at, T.den, ha, hb, hc, hd, den_mkLow32 h, den_mkMul, den_mkAnd h, den_mkShr h, den_mkLtu h, den_mkEqz h, Fn.eval, bit, decide_eq_true_eq]

theorem val_at (h : Holds ρ F) (x : List T) (w : Bits) : (w.at F x).1 + (w.at F x).2.val ρ = w.val (put x ρ) := by
  induction w with
  | nil => rfl
  | ite c ka a kb b r iha ihb ihr =>
    have hc := den_at h x c
    simp only [Bits.at, Bits.val]
    rw [← hc]
    split
    · rename_i v hv
      rw [hv]
      simp only [T.den]
      by_cases h0 : (v != 0) = true <;> simp only [h0, Bool.false_eq_true, ↓reduceIte, Bits.val_append] <;> omega
    · simp only [Bits.val]
      by_cases h0 : ((c.at F x).den ρ != 0) = true <;> simp only [h0, Bool.false_eq_true, ↓reduceIte] <;> omega

/-! ### Which variables matter -/

theorem den_within {lo hi : Nat} (h : ∀ i, lo ≤ i → i < hi → ρ' i = ρ i) {t : T} (ht : t.within lo hi = true) : t.den ρ' = t.den ρ := by
  induction t with
  | k c => rfl
  | var i => have := of_decide_eq_true ht; exact h i this.1 this.2
  | app f a b c d ha hb hc hd =>
    simp only [T.within, Bool.and_eq_true] at ht
    simp only [T.den, ha ht.1.1.1, hb ht.1.1.2, hc ht.1.2, hd ht.2]
  | add c a t ha htt =>
    simp only [T.within, Bool.and_eq_true] at ht
    simp only [T.den, ha ht.1, htt ht.2]

theorem val_within {lo hi : Nat} (h : ∀ i, lo ≤ i → i < hi → ρ' i = ρ i) {w : Bits} (hw : w.within lo hi = true) : w.val ρ' = w.val ρ := by
  induction w with
  | nil => rfl
  | ite c ka a kb b r ha hb hr =>
    simp only [Bits.within, Bool.and_eq_true] at hw
    simp only [Bits.val, den_within h hw.1.1.1, ha hw.1.1.2, hb hw.1.2, hr hw.2]

theorem env_within {lo hi : Nat} (h : ∀ i, lo ≤ i → i < hi → ρ' i = ρ i) (h6 : ∀ i, lo ≤ i → i < 6 → ρ' i = ρ i) {r : Roles} (hr : r.within lo hi = true) :
    ∀ i, lo ≤ i → i < 11 → r.env ρ' i = r.env ρ i := by
  simp only [Roles.within, Bool.and_eq_true] at hr
  intro i h1 h2
  unfold Roles.env
  rw [den_within h hr.1.1.1.1, den_within h hr.1.1.1.2, den_within h hr.1.1.2, den_within h hr.1.2, den_within h hr.2]
  by_cases hi : i < 6
  · rw [h6 i h1 hi]
  · have : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem eval_within {lo hi : Nat} (h : ∀ i, lo ≤ i → i < hi → ρ' i = ρ i) {back' : Roles → Nat} {loop' : Roles → Nat → Bits → Way → Nat} {w : Way}
    (hw : w.within lo hi = true) (hb : ∀ r : Roles, r.within lo hi = true → back' r = back r)
    (hl : ∀ r k v b, (Way.loop r k v b).within lo hi = true → loop' r k v b = loop r k v b) : w.eval back' loop' ρ' = w.eval back loop ρ := by
  induction w with
  | done => rfl
  | back r => exact hb r hw
  | loop r k v b _ => exact hl r k v b hw
  | fork c ka wa a kb wb b iha ihb =>
    simp only [Way.within, Bool.and_eq_true] at hw
    simp only [Way.eval, den_within h hw.1.1.1.1, val_within h hw.1.1.1.2, val_within h hw.1.2, iha hw.1.1.2, ihb hw.2]

theorem passes_within {lo : Nat} {k : Nat} {w : Bits} {body : Way} (hw : w.within lo 11 = true) (hb : body.within lo 11 = true) : ∀ n (ρ ρ' : Nat → UInt64),
    (∀ i, lo ≤ i → i < 11 → ρ' i = ρ i) → passes k w body n ρ' = passes k w body n ρ := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro ρ ρ' h
    simp only [passes]
    rw [val_within h hw, eval_within h hb (fun r hr => ih _ _ (env_within h (fun i h1 h2 => h i h1 (by omega)) hr)) fun _ _ _ _ _ => rfl]

/-- A cost depends on the variables that occur in it alone. -/
theorem steps_within {hi : Nat} (h6 : hi ≤ 6) (h : ∀ i, 2 ≤ i → i < hi → ρ' i = ρ i) {c : Cost} (hc : c.within 2 hi = true)
    (hr : c.way = .done ∨ hi = 6) : c.steps ρ' = c.steps ρ := by
  simp only [Cost.within, Bool.and_eq_true] at hc
  unfold Cost.steps Cost.eval
  rw [val_within h hc.1]
  rcases hr with hr | rfl
  · rw [hr]; rfl
  · rw [eval_within h hc.2 (fun _ _ => rfl)]
    intro r k v b hw
    simp only [Way.within, Bool.and_eq_true] at hw
    exact passes_within hw.1.2 hw.2 3 _ _ (env_within h h hw.1.1)

theorem eval_flat {w : Way} (h : w.flat = true) (loop' : Roles → Nat → Bits → Way → Nat) : w.eval back loop' ρ = w.eval back loop ρ := by
  induction w with
  | done => rfl
  | back r => rfl
  | loop r k v b _ => cases h
  | fork c ka wa a kb wb b iha ihb =>
    simp only [Way.flat, Bool.and_eq_true] at h
    simp only [Way.eval, iha h.1, ihb h.2]

/-- No way comes back to a head outside its loop. -/
theorem eval_inside {w : Way} (h : w.inside = true) (back' : Roles → Nat) : w.eval back' loop ρ = w.eval back loop ρ := by
  induction w with
  | done => rfl
  | back r => cases h
  | loop r k v b _ => rfl
  | fork c ka wa a kb wb b iha ihb =>
    simp only [Way.inside, Bool.and_eq_true] at h
    simp only [Way.eval, iha h.1, ihb h.2]

end Trjitt.Decompile.Udiv128
