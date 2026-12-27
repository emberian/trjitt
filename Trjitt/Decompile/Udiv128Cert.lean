-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Udiv128Alg
import Trjitt.Decompile.Udiv128Run
import Trjitt.Decompile.Multi3

/-!
# The certifier

`scan p` looks at every function a program calls and lists those that multiply, shift or divide 128-bit
numbers, with the way they take their arguments. **`scan_sound`**: what it lists is so, for every state at the
function's entry, whatever syscalls do. Finding a function's loop and what its registers hold there is search
(`divSearch`) and trusted for nothing: `certDiv` checks what it finds.
-/

namespace Trjitt.Decompile.Udiv128
open Sbpf MemFrame Summary

/-! ## Return -/

/-- The variables at entry. -/
def args (s : Spec) (R : Regs) : Nat → UInt64
  | 0 => R.get 10
  | 1 => R.get 1
  | i + 2 => if i < 4 then s.arg R i else 0

variable {p : VerifiedProgram} {W : World p}

abbrev ctx (W : World p) (s : Spec) (st : W.S) (R : Regs) (m : W.Mem) : Ctx W := ⟨s.depth, s.len, st, R.get 10, R.get 1, m⟩

theorem args_base (s : Spec) (st : W.S) (R : Regs) (m : W.Mem) : Base (ctx W s st R m) (args s R) := ⟨rfl, fun _ => rfl⟩

theorem entry_rel (s : Spec) (st : W.S) (R : Regs) (m : W.Mem) (f : Nat) : Rel (ctx W s st R m) (args s R) (entry s f) R m := by
  refine ⟨by unfold entry; cases s.regs <;> rfl, fun i t h => ?_, fun x hx => (by cases hx), ⟨fun _ _ _ => rfl, fun _ h => h, fun _ h => h⟩⟩
  unfold entry Sy.reg at h
  cases hr : s.regs <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
  all_goals
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      first
        | (cases h; done)
        | (cases h; simp only [T.den, args, Spec.arg, hr, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, Nat.reduceAdd]; done)
        | (cases h; simp only [T.den, args, Spec.arg, hr, Bool.false_eq_true, ↓reduceIte]; rfl)
    | n + 11 => cases h

/-- A return in a checked state is a return with the promised words. -/
theorem finish {s : Spec} {st : W.S} {R0 R : Regs} {m0 m : W.Mem} {ρ : Nat → UInt64} {σ : Sy} (hr : Rel (ctx W s st R0 m0) ρ σ R m)
    {out : List T} (ho : outWords s σ = some out) {w : List UInt64} (hw : out.map (T.den ρ) = w) : Post W s w R0 m0 R m := by
  refine ⟨hr.frame, ?_, ?_⟩
  · intro hreg
    unfold outWords at ho
    rw [ite_eq_left hreg] at ho
    simp only [takeRegs] at ho
    split at ho
    · rename_i a l ha hl
      split at hl
      · rename_i b l' hb' hl'
        cases hl'; cases hl; cases ho
        rw [← hw]
        have e0 := hr.regs _ _ ha
        have e1 := hr.regs _ _ hb'
        simp only [List.map_cons, List.map_nil, ← e0, ← e1]
      · cases hl
    · cases ho
  · intro hreg i w hi
    rw [← hw, List.getElem?_map] at hi
    have cell : ∀ o t, σ.cell (true, o) = some t → W.load m .b8 (R0.get 1 + UInt64.ofNat o) = some (t.den ρ) :=
      fun o t h => (hr.cells _ (cell_mem h)).2
    unfold outWords at ho
    rw [ite_eq_right (by rw [hreg]; decide)] at ho
    split at ho
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ho
      obtain ⟨a, ha, b, hb', c, hc, d, hd, rfl⟩ := ho
      match i with
      | 0 => cases hi; exact cell _ _ ha
      | 1 => cases hi; exact cell _ _ hb'
      | 2 => cases hi; exact cell _ _ hc
      | 3 => cases hi; exact cell _ _ hd
      | n + 4 => cases hi
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ho
      obtain ⟨a, ha, b, hb', rfl⟩ := ho
      match i with
      | 0 => cases hi; exact cell _ _ ha
      | 1 => cases hi; exact cell _ _ hb'
      | n + 2 => cases hi

/-! ## Helpers -/

def bumpOk (p : VerifiedProgram) : Bool := decide (4096 ≤ (bump p).toNat)

def env (p : VerifiedProgram) (l : Specs) (s : Spec) : Env := ⟨p, l, s.depth, s.len, s.kind.divides⟩

/-- What the function at `f` costs, if it is what `s` says. -/
def certHelper (p : VerifiedProgram) (l : Specs) (f : Nat) (s : Spec) : Option Cost :=
  if bumpOk p then (explore (env p l s) none (helperExit s) (fun _ _ => none) (fun _ _ => false) (s.bound + 1) true s.bound [] (entry s f)).filter
    fun c => c.within 2 s.kind.vars && (c.way = .done || s.kind.vars = 6) else none

theorem mulWords_sound {ρ : Nat → UInt64} {F : Facts} (h : Holds ρ F) (a0 a1 b0 b1 : T) :
    (mulWords F a0 a1 b0 b1).map (T.den ρ) =
      [Multi3.low (a0.den ρ) (b0.den ρ), Multi3.high (a0.den ρ) (a1.den ρ) (b0.den ρ) (b1.den ρ)] := by
  have lo : ∀ x : T, (mkLow32 F x).den ρ = Multi3.lo32 (x.den ρ) := by
    intro x
    rw [den_mkLow32 h]
    apply UInt64.toNat_inj.mp
    rw [low_toNat, Multi3.lo32_toNat]
  have hi : ∀ x : T, (mkShr F x (.k 32)).den ρ = Multi3.hi32 (x.den ρ) := fun x => den_mkShr h _ _
  have sl : ∀ x : T, (mkShl x (.k 32)).den ρ = x.den ρ <<< Multi3.sh := fun x => den_mkShl _ _
  have ecr : Multi3.hi32 (b0.den ρ) * Multi3.lo32 (a0.den ρ) + Multi3.lo32 (b0.den ρ) * Multi3.hi32 (a0.den ρ) =
      Multi3.cross (a0.den ρ) (b0.den ρ) := rfl
  have elo : Multi3.lo32 (a0.den ρ) * Multi3.lo32 (b0.den ρ) + Multi3.cross (a0.den ρ) (b0.den ρ) <<< Multi3.sh =
      Multi3.low (a0.den ρ) (b0.den ρ) := by rw [UInt64.mul_comm (Multi3.lo32 (a0.den ρ))]; rfl
  have carry : ∀ c : Bool, ∀ y : UInt64, y.toNat < 2 ^ 32 → bit c <<< Multi3.sh + y = bit c <<< Multi3.sh ||| y := by
    intro c y hy
    have e : bit c <<< Multi3.sh = 4294967296 * bit c := shl_eq_mul _ 32
    rw [e, or_add hy]
  unfold mulWords
  simp only [List.map_cons, List.map_nil, den_mkAdd, den_mkMul, den_mkLtu h, lo, hi, sl, ecr, elo]
  rw [carry _ _ (by rw [Multi3.hi32_toNat]; have := (Multi3.cross (a0.den ρ) (b0.den ρ)).toNat_lt; omega)]
  unfold Multi3.high bit
  simp only [decide_eq_true_eq]
  rw [UInt64.mul_comm (Multi3.lo32 (a0.den ρ)) (Multi3.lo32 (b0.den ρ))]
  rfl

theorem shiftWords_sound {ρ : Nat → UInt64} {F : Facts} (h : Holds ρ F) {k : Kind} {x y s : T} {out : List T}
    (hs : shiftWords F k x y s = some out) : (k = .shl ∨ k = .shr) ∧ out.map (T.den ρ) = k.words (x.den ρ) (y.den ρ) (s.den ρ) 0 := by
  have e64 : ∀ b, look F (.app1 .eqz (.app2 .and s (.k 64))) = some b → decide (s.den ρ &&& 64 = 0) = b := fun b hb => look_eqz h hb
  have e0 : ∀ b, look F (.app1 .eqz s) = some b → decide (s.den ρ = 0) = b := fun b hb => look_eqz h hb
  unfold shiftWords at hs
  split at hs
  · rename_i h1; cases hs
    have h1 := of_decide_eq_false (e64 _ h1)
    refine ⟨.inl rfl, ?_⟩
    simp only [List.map_cons, List.map_nil, den_mkShl, Kind.words, Fn.eval, h1, ↓reduceIte, T.den]
  · rename_i h1 h2; cases hs
    have h2 := of_decide_eq_true (e0 _ h2)
    refine ⟨.inl rfl, ?_⟩
    simp only [List.map_cons, List.map_nil, Kind.words, Fn.eval, h2]
    simp
  · rename_i h1 h2; cases hs
    have h1 := of_decide_eq_true (e64 _ h1)
    have h2 := of_decide_eq_false (e0 _ h2)
    refine ⟨.inl rfl, ?_⟩
    simp only [List.map_cons, List.map_nil, den_mkShl, den_mkShr h, den_mkOr h, den_mkNeg, Kind.words, Fn.eval, h1, h2, ↓reduceIte]
  · rename_i h1; cases hs
    have h1 := of_decide_eq_false (e64 _ h1)
    refine ⟨.inr rfl, ?_⟩
    simp only [List.map_cons, List.map_nil, den_mkShr h, Kind.words, Fn.eval, h1, ↓reduceIte, T.den]
  · rename_i h1 h2; cases hs
    have h2 := of_decide_eq_true (e0 _ h2)
    refine ⟨.inr rfl, ?_⟩
    simp only [List.map_cons, List.map_nil, Kind.words, Fn.eval, h2]
    simp
  · rename_i h1 h2; cases hs
    have h1 := of_decide_eq_true (e64 _ h1)
    have h2 := of_decide_eq_false (e0 _ h2)
    refine ⟨.inr rfl, ?_⟩
    simp only [List.map_cons, List.map_nil, den_mkShl, den_mkShr h, den_mkOr h, den_mkNeg, Kind.words, Fn.eval, h1, h2, ↓reduceIte]
  · cases hs

theorem mul_words (a0 a1 b0 b1 : UInt64) : [Multi3.low a0 b0, Multi3.high a0 a1 b0 b1] = Kind.words .mul a0 a1 b0 b1 := by
  have e : nat2 (Multi3.low a0 b0) (Multi3.high a0 a1 b0 b1) = nat2 a0 a1 * nat2 b0 b1 % 2 ^ 128 := Multi3.low_high a0 a1 b0 b1
  obtain ⟨h1, h2⟩ := words_eq e
  rw [h1, h2]; rfl

/-- The count for the variables at entry is the count for the operands. -/
theorem steps_args {s : Spec} {R : Regs} {c : Cost} {hi : Nat} (h6 : hi ≤ 6) (hc : c.within 2 hi = true) (hr : c.way = .done ∨ hi = 6) :
    c.steps (operands (s.arg R 0) (s.arg R 1) (s.arg R 2) (s.arg R 3)) = c.steps (args s R) :=
  steps_within h6 (operands_eq (f := args s R) rfl rfl rfl (fun _ => rfl) h6) hc hr

/-- Specifications that are certified. -/
def AllCertified (W : World p) (l : Specs) : Prop := ∀ f s, (f, s) ∈ l → CertIn W f s

theorem lookup_mem {f : Nat} {s : Spec} : ∀ {l : Specs}, l.lookup f = some s → (f, s) ∈ l
  | [], h => by cases h
  | (a, b) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i he; cases h; rw [beq_iff_eq.mp he]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem env_ok {l : Specs} (hl : AllCertified W l) (hb : bumpOk p = true) (s : Spec) (st : W.S) (R : Regs) (m : W.Mem) :
    EnvOk (env p l s) (ctx W s st R m) :=
  ⟨rfl, rfl, rfl, of_decide_eq_true hb, fun f s h => hl f s (lookup_mem h)⟩

theorem args_good {s : Spec} {R : Regs} (h : s.ok R) : Good s.kind.divides (args s R) := h

theorem certHelper_sound {l : Specs} (hl : AllCertified W l) {f : Nat} {s : Spec} (h : certHelper p l f s = some s.cost) : CertIn W f s := by
  unfold certHelper at h
  split at h
  rotate_left
  · cases h
  rename_i hbump
  obtain ⟨hx, hc⟩ := Option.filter_eq_some_iff.mp h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  intro st R0 m0 hp hok
  obtain ⟨j, F, σ, R, m, hj, reach, hr, hF, fin⟩ := explore_sound (env_ok hl hbump s st R0 m0) hp (args_base s st R0 m0) (args_good hok) (fun _ => 0) _ _ _ _ _ _ hx
    R0 m0 (entry_rel s st R0 m0 f) (fun _ h => by cases h)
  rcases fin with fin | fin | fin
  · cases fin.1
  · obtain ⟨hcost, hj1, hf, hx⟩ := fin
    unfold helperExit at hx
    split at hx
    · cases hx
    · rename_i out ho
      have hst : j + 1 = s.steps R0 := hcost.symm.trans (steps_args (by cases s.kind <;> decide) hc.1 hc.2).symm
      refine ⟨j, σ.pc, R, m, hst, hj1, reach, hf, finish hr ho ?_⟩
      unfold Spec.words
      split at hx
      · rename_i hk
        rw [of_decide_eq_true hx, mulWords_sound hF, hk]; exact mul_words _ _ _ _
      · rename_i hk
        have := (shiftWords_sound hF (of_decide_eq_true hx).symm).2
        rw [this, hk]; rfl
      · rename_i hk
        have := (shiftWords_sound hF (of_decide_eq_true hx).symm).2
        rw [this, hk]; rfl
      · rename_i hk; rw [of_decide_eq_true hx, hk]; rfl
      · rename_i hk; rw [of_decide_eq_true hx, hk]; rfl
      · cases hx
  · cases fin.2.2.1

/-! ## The division -/

/-- The function at `f` divides; `head`: its loop's first instruction, `n0`, `n1`: the most instructions before
the loop (or without it) and in one pass of it. There are three passes at most. -/
def certDiv (p : VerifiedProgram) (l : Specs) (f : Nat) (s : Spec) (head n0 n1 : Nat) (cands : Facts → T → T → Sy → List Sy) : Option Cost :=
  if bumpOk p && s.kind = .divmod && decide (n0 + 3 * n1 ≤ s.bound) then
    (explore (env p l s) (some head) (divExit s firstView) (divEnter (env p l s) s head n1 cands) (fun _ _ => false) (n0 + 1) true n0 [] (entry s f)).filter
      (·.within 2 6) else none

theorem den_under {ρ ρ' : Nat → UInt64} {n : Nat} (h : ∀ i, i < n → ρ' i = ρ i) {t : T} (ht : t.under n = true) : t.den ρ' = t.den ρ := by
  induction t with
  | k c => rfl
  | var i => exact h i (of_decide_eq_true ht)
  | app f a b c d ha hb hc hd =>
    simp only [T.under, Bool.and_eq_true] at ht
    simp only [T.den, ha ht.1.1.1, hb ht.1.1.2, hc ht.1.2, hd ht.2]
  | add c a t ha htt =>
    simp only [T.under, Bool.and_eq_true] at ht
    simp only [T.den, ha ht.1, htt ht.2]

theorem env_low (r : Roles) (ρ : Nat → UInt64) (i : Nat) (h : i < 6) : r.env ρ i = ρ i := by
  unfold Roles.env
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem of_low (r : Roles) {t : T} (h : t.under 6 = true) : r.of t = t := by
  unfold Roles.of
  split <;> first | rfl | exact absurd h (by decide)

theorem fits_sound {r : Roles} {ρ : Nat → UInt64} {l t : T} (h : fits r (some l) (some t) = true) : l.den (r.env ρ) = t.den ρ := by
  unfold fits at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Option.some.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  rcases h1 with h1 | h1
  · rw [of_low r h1]; exact den_under (env_low r ρ) h1
  · unfold isRole at h1
    split at h1
    · rename_i i
      have h1 := of_decide_eq_true h1
      have : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
    · cases h1

theorem fits_some {r : Roles} {l : T} {t : Option T} (h : fits r (some l) t = true) : ∃ u, t = some u := by
  unfold fits at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_, h.2⟩

theorem covers_sound {C : Ctx W} {ρ : Nat → UInt64} {r : Roles} {H σ : Sy} {R : Regs} {m : W.Mem} (hc : covers r H σ = true) (hr : Rel C ρ σ R m) :
    H.pc = σ.pc ∧ Rel C (r.env ρ) H R m := by
  unfold covers at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  refine ⟨h1, h2, fun i t ht => ?_, fun x hx => ?_, hr.frame⟩
  · have hi : i < 11 := by
      apply Decidable.byContradiction; intro hn
      unfold Sy.reg at ht
      rw [List.getElem?_eq_none (by omega)] at ht; cases ht
    have := h3 i (List.mem_range.mpr hi)
    rw [ht] at this
    obtain ⟨u, hu⟩ := fits_some this
    rw [hu] at this
    rw [hr.regs i u hu, fits_sound this]
  · have := h4 x hx
    obtain ⟨u, hu⟩ := fits_some this
    rw [hu] at this
    obtain ⟨hl, hv⟩ := hr.cells _ (cell_mem hu)
    exact ⟨hl, by rw [fits_sound this]; exact hv⟩

/-- What holds at every arrival at the head. -/
structure AtHead (ρ : Nat → UInt64) (n d : Nat) (Ld : T) : Prop where
  view : ViewOk ρ n d { u := (U0, U1), q := (Q0, Q1), lu := LU, first := false }
  lu : (ρ 10).toNat < (Ld.den ρ).toNat
  small : (ρ 10).toNat ≤ 63

theorem loopFacts_hold {ρ ρ' : Nat → UInt64} {F : Facts} {Ld : T} (hF : Holds ρ F) (h : ∀ i, i < 6 → ρ' i = ρ i)
    (h1 : (ρ' 10).toNat < (Ld.den ρ').toNat) (h2 : (ρ' 10).toNat ≤ 63) : Holds ρ' (loopFacts F Ld) := by
  intro f hf
  unfold loopFacts at hf
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [ltu_den]; exact decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h1)
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [ltu_den]
    refine decide_eq_false ?_
    rw [UInt64.lt_iff_toNat_lt]
    show ¬ 63 < (ρ' 10).toNat
    omega
  · obtain ⟨hf, hu⟩ := List.mem_filter.mp hf
    rw [den_under h hu]; exact hF f hf

theorem loop_again {ρ ρ' : Nat → UInt64} {F : Facts} {Ld : T} (hF : Holds ρ (loopFacts F Ld)) (h : ∀ i, i < 6 → ρ' i = ρ i)
    (h1 : (ρ' 10).toNat < (Ld.den ρ').toNat) (h2 : (ρ' 10).toNat ≤ 63) : Holds ρ' (loopFacts F Ld) := by
  have hF' : Holds ρ (F.filter fun f => f.1.under 6) := fun f hf => hF f (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))
  have := loopFacts_hold (F := F.filter fun f => f.1.under 6) (Ld := Ld) hF' h h1 h2
  unfold loopFacts at this ⊢
  rwa [List.filter_filter, show (fun a : T × Bool => a.1.under 6 && a.1.under 6) = fun a => a.1.under 6 by funext a; simp] at this

theorem arrives_sound {ρ : Nat → UInt64} {F : Facts} (h : Holds ρ F) {Ld : T} {r : Roles} (ha : arrives F Ld r = true) :
    lzT F r.u.1 r.u.2 = some r.lu ∧ (r.lu.den ρ).toNat < (Ld.den ρ).toNat ∧ (r.lu.den ρ).toNat ≤ 63 := by
  unfold arrives at ha
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
  exact ⟨ha.1.1, ltu_one h ha.1.2, Nat.le_trans (UB_sound h _) ha.2⟩

variable {s : Spec} {st : W.S} {R0 : Regs} {m0 : W.Mem} {l : Specs}

/-- Dividend and divisor of the call. -/
def top2 (s : Spec) (R : Regs) : Nat := nat2 (s.arg R 0) (s.arg R 1)
def bot2 (s : Spec) (R : Regs) : Nat := nat2 (s.arg R 2) (s.arg R 3)

/-- The function at `f` comes to a return with what was promised. -/
def Returns (W : World p) (f : Nat) (s : Spec) (st : W.S) (R : Regs) (m : W.Mem) : Prop :=
  ∃ n pc' R' m', n + 1 = s.steps R ∧ n + 1 ≤ s.bound ∧ W.Go st f R m n pc' R' m' ∧ Fetch p pc' .exit ∧ Post W s (s.words R) R m R' m'

theorem div_exit {ρ : Nat → UInt64} (hk : s.kind = .divmod) (hlow : ∀ i, i < 6 → ρ i = args s R0 i) (h0 : 0 < bot2 s R0) {vw : Facts → Option View}
    {F : Facts} (hF : Holds ρ F) (hv : ∀ v, vw F = some v → ViewOk ρ (top2 s R0) (bot2 s R0) v) {f j : Nat} {σ : Sy} {R : Regs} {m : W.Mem}
    (reach : W.Go st f R0 m0 j σ.pc R m) (hr : Rel (ctx W s st R0 m0) ρ σ R m) (hf : Fetch p σ.pc .exit) (hj : j + 1 ≤ s.bound)
    (hst : j + 1 = s.steps R0) (hx : divExit s vw F σ = true) : Returns W f s st R0 m0 := by
  unfold divExit at hx
  split at hx
  rotate_left
  · cases hx
  rename_i q0 q1 r0 r1 v Ld ho hvw hLd
  have hB : (D : P2).val ρ = bot2 s R0 := by
    unfold P2.val D bot2
    show nat2 (ρ 4) (ρ 5) = _
    rw [hlow 4 (by decide), hlow 5 (by decide)]; rfl
  have hd := lzT_sound hF hLd
  have hd : Lz (Ld.den ρ).toNat ((D : P2).val ρ) := hd
  obtain ⟨w, hw, hx⟩ := List.any_eq_true.mp hx
  obtain ⟨e, he, hx⟩ := List.any_eq_true.mp hx
  have hx := of_decide_eq_true hx
  subst hx
  have hn : top2 s R0 < 2 ^ 128 := nat2_lt _ _
  have hvv := hv v hvw
  rw [← hB] at hvv h0
  have hww := views_sound hF hd h0 hn hvv w hw
  obtain ⟨e1, e2⟩ := endings_sound hF hd h0 hn hww _ he
  rw [hB] at e1 e2
  refine ⟨j, σ.pc, R, m, hst, hj, reach, hf, finish hr ho ?_⟩
  have l1 : top2 s R0 / bot2 s R0 < 2 ^ 128 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn
  have l2 : top2 s R0 % bot2 s R0 < 2 ^ 128 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hn
  obtain ⟨a1, a2⟩ := words_eq (a := q0.den ρ) (b := q1.den ρ) (e1.trans (Nat.mod_eq_of_lt l1).symm)
  obtain ⟨a3, a4⟩ := words_eq (a := r0.den ρ) (b := r1.den ρ) (e2.trans (Nat.mod_eq_of_lt l2).symm)
  unfold Spec.words
  rw [hk]
  simp only [List.map_cons, List.map_nil, a1, a2, a3, a4]
  rfl

/-- The loop, by induction on the passes that are left. -/
theorem loop_sound (hl : AllCertified W l) (hbump : bumpOk p = true) (hk : s.kind = .divmod)
    (hp : (ctx W s st R0 m0).Pre) (hok : s.ok R0) (h0 : 0 < bot2 s R0) {f head n1 : Nat} {F0 : Facts} {Ld : T} {H : Sy} {B : Cost}
    (hLd : Ld.under 6 = true) (hfl : B.way.flat = true)
    (hx : explore (env p l s) (some head) (divExit s loopView) (divBack H Ld) (fun _ _ => false) (n1 + 1) true n1 (loopFacts F0 Ld) H = some B) :
    ∀ (c j : Nat) (ρ : Nat → UInt64) (R : Regs) (m : W.Mem), (∀ i, i < 6 → ρ i = args s R0 i) → j + c * n1 ≤ s.bound →
      64 ≤ (ρ 10).toNat + 30 * c → AtHead ρ (top2 s R0) (bot2 s R0) Ld → Lz (Ld.den ρ).toNat (bot2 s R0) → Holds ρ (loopFacts F0 Ld) →
      W.Go st f R0 m0 j H.pc R m → Rel (ctx W s st R0 m0) ρ H R m → j + passes B.k B.w B.way c ρ = s.steps R0 → Returns W f s st R0 m0 := by
  intro c
  induction c with
  | zero => intro j ρ R m _ _ hc ha; have := ha.small; omega
  | succ c ih =>
    intro j ρ R m hlow hj hc ha hz hF reach hr hst
    rw [Nat.add_mul, Nat.one_mul] at hj
    have hbase : Base (ctx W s st R0 m0) ρ := ⟨hlow 0 (by decide), fun _ => hlow 1 (by decide)⟩
    have hgood : Good s.kind.divides ρ := by
      intro hd
      rw [hlow 4 (by decide), hlow 5 (by decide)]; exact hok hd
    obtain ⟨i, F', σ, R', m', hi, reach', hr', hF', fin⟩ := explore_sound (env_ok hl hbump s st R0 m0) hp hbase hgood
      (fun r => passes B.k B.w B.way c (r.env ρ)) _ _ _ _ _ _ hx R m hr hF
    have hpass : passes B.k B.w B.way (c + 1) ρ = B.eval (fun r => passes B.k B.w B.way c (r.env ρ)) (loops ρ) ρ := by
      simp only [passes, Cost.eval]; rw [eval_flat hfl (loops ρ)]
    rw [hpass] at hst
    have reach2 := W.trans reach reach'
    have hB : (D : P2).val ρ = bot2 s R0 := by
      unfold P2.val D bot2
      show nat2 (ρ 4) (ρ 5) = _
      rw [hlow 4 (by decide), hlow 5 (by decide)]; rfl
    rcases fin with fin | fin | fin
    · obtain ⟨hpc, c', hbk, hcost⟩ := fin
      unfold divBack loopView at hbk
      dsimp only at hbk
      split at hbk
      · cases hbk
      rename_i u q hs
      split at hbk
      · cases hbk
      rename_i lu hlu
      split at hbk
      rotate_left
      · cases hbk
      rename_i hbk'
      cases hbk
      have hbk := hbk'
      rw [Bool.and_eq_true] at hbk
      obtain ⟨a1, a2, a3⟩ := arrives_sound hF' hbk.1
      obtain ⟨epc, hr2⟩ := covers_sound hbk.2 hr'
      have hn : top2 s R0 < 2 ^ 128 := nat2_lt _ _
      have hv := ha.view
      rw [← hB] at hv h0 hz
      obtain ⟨v1, v2⟩ := step_view hF' hz h0 hn hv hs hlu
      rw [hB] at v1 hz
      let r : Roles := { u, q, lu }
      have low : ∀ i, i < 6 → r.env ρ i = args s R0 i := fun i hi => (env_low r ρ i hi).trans (hlow i hi)
      have eLd : Ld.den (r.env ρ) = Ld.den ρ := den_under (env_low r ρ) hLd
      have ha' : AtHead (r.env ρ) (top2 s R0) (bot2 s R0) Ld :=
        ⟨⟨v1.inv, v1.lz, fun h => (by cases h), fun _ => v1.later rfl⟩, by rw [eLd]; exact a2, a3⟩
      refine ih (j + i) (r.env ρ) R' m' low (by omega) ?_ ha' (by rw [eLd]; exact hz) (loop_again hF (env_low r ρ) ha'.lu ha'.small) ?_ hr2 ?_
      · have : (ρ 10).toNat + 30 ≤ (r.env ρ 10).toNat := v2
        omega
      · rw [epc]; exact reach2
      · have : ({ way := .back { u, q, lu } } : Cost).eval (fun r => passes B.k B.w B.way c (r.env ρ)) (loops ρ) ρ = passes B.k B.w B.way c (r.env ρ) := by
          simp only [Cost.eval, Bits.val, Way.eval, Nat.zero_add]; rfl
        omega
    · obtain ⟨hcost, hi1, hf, hx'⟩ := fin
      exact div_exit hk hlow h0 hF' (fun v hv => by cases hv; exact ha.view) reach2 hr' hf (by omega) (by omega) hx'
    · cases fin.2.2.1

theorem certDiv_sound (hl : AllCertified W l) {f head n0 n1 : Nat} {cands : Facts → T → T → Sy → List Sy}
    (h : certDiv p l f s head n0 n1 cands = some s.cost) : CertIn W f s := by
  unfold certDiv at h
  split at h
  rotate_left
  · cases h
  rename_i h'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨hbump, hk⟩, hbound⟩ := h'
  obtain ⟨hx, hc⟩ := Option.filter_eq_some_iff.mp h
  intro st R0 m0 hp hok
  have h0 : 0 < bot2 s R0 := Nat.pos_of_ne_zero (hok (by rw [hk]; rfl))
  have hn : top2 s R0 < 2 ^ 128 := nat2_lt _ _
  have hst : s.steps R0 = s.cost.eval (fun _ => 0) (loops (args s R0)) (args s R0) := steps_args (Nat.le_refl 6) hc (.inr rfl)
  obtain ⟨j, F, σ, R, m, hj, reach, hr, hF, fin⟩ := explore_sound (env_ok hl hbump s st R0 m0) hp (args_base s st R0 m0) (args_good hok) (fun _ => 0) _ _ _ _ _ _ hx
    R0 m0 (entry_rel s st R0 m0 f) (fun _ h => by cases h)
  have first : ∀ lu, lzT F A0 A1 = some lu → ViewOk (args s R0) (top2 s R0) (bot2 s R0) { u := N, q := P2.nil, lu, first := true } := by
    intro lu hlu
    refine ⟨?_, lzT_sound hF hlu, fun _ => rfl, fun h => by cases h⟩
    show nat2 0 0 * _ + top2 s R0 = _
    rw [show nat2 0 0 = 0 from rfl, Nat.zero_mul, Nat.zero_add]
  rcases fin with fin | fin | fin
  · obtain ⟨hh, c', hen, hcost⟩ := fin
    unfold divEnter at hen
    split at hen
    rotate_left
    · cases hen
    rename_i lu Ld hlu hLd
    dsimp only at hen
    split at hen
    rotate_left
    · cases hen
    rename_i hen'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hen'
    obtain ⟨⟨a, u6⟩, far⟩ := hen'
    obtain ⟨H, -, hH'⟩ := List.exists_of_findSome?_eq_some hen
    split at hH'
    rotate_left
    · cases hH'
    rename_i hcov
    obtain ⟨B, hB, hH'⟩ := Option.bind_eq_some_iff.mp hH'
    split at hH'
    rotate_left
    · cases hH'
    rename_i hfl
    cases hH'
    have hH := And.intro hcov hB
    obtain ⟨-, a2, a3⟩ := arrives_sound hF a
    obtain ⟨epc, hr2⟩ := covers_sound hH.1 hr
    have hd : Lz (Ld.den (args s R0)).toNat (bot2 s R0) := lzT_sound hF hLd
    have far := Nat.le_trans far (LB_sound hF _)
    have a2 : (lu.den (args s R0)).toNat < (Ld.den (args s R0)).toNat := a2
    rw [den_mkSub, sub_le_toNat rfl (Nat.le_of_lt a2)] at far
    let r : Roles := { u := N, q := P2.nil, lu }
    have eLd : Ld.den (r.env (args s R0)) = Ld.den (args s R0) := den_under (env_low r _) u6
    have v1 := first lu hlu
    have uniq : ∀ x y n, 0 < n → Lz x n → Lz y n → x = y := by
      intro x y n h0 hx hy
      have hx := hx.2 (by omega)
      have hy := hy.2 (by omega)
      have a := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (Nat.lt_of_le_of_lt hx.2.1 hy.2.2)
      have b := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (Nat.lt_of_le_of_lt hy.2.1 hx.2.2)
      omega
    have ha : AtHead (r.env (args s R0)) (top2 s R0) (bot2 s R0) Ld :=
      ⟨⟨v1.inv, v1.lz, fun h => (by cases h), fun _ => .inr fun x hx => by
          have e := uniq _ _ _ h0 hd hx
          show (lu.den (args s R0)).toNat + 32 ≤ x
          omega⟩, by rw [eLd]; exact a2, a3⟩
    refine loop_sound hl hbump hk hp hok h0 u6 hfl hH.2 3 j (r.env (args s R0)) R m (env_low r _) (by omega) (by omega) ha
      (by rw [eLd]; exact hd) (loopFacts_hold hF (env_low r _) ha.lu ha.small) ?_ hr2 ?_
    · rw [epc]; exact reach
    · have : ({ way := .loop { u := N, q := P2.nil, lu } B.k B.w B.way } : Cost).eval (fun _ => 0) (loops (args s R0)) (args s R0) =
          passes B.k B.w B.way 3 (r.env (args s R0)) := by
        simp only [Cost.eval, Bits.val, Way.eval, Nat.zero_add]; rfl
      omega
  · obtain ⟨hcost, hj1, hf, hx'⟩ := fin
    refine div_exit hk (fun _ _ => rfl) h0 hF (fun v hv => ?_) reach hr hf (by omega) (by omega) hx'
    unfold firstView at hv
    cases hlu : lzT F A0 A1 with
    | none => rw [hlu] at hv; cases hv
    | some lu => rw [hlu] at hv; cases hv; exact first lu hlu
  · cases fin.2.2.1

/-! ## A divisor that is zero -/

/-- The state at entry when the divisor is zero. -/
def entry0 (s : Spec) (pc : Nat) : Sy :=
  { entry s pc with regs := (entry s pc).regs.map fun t => if t = some B0 ∨ t = some B1 then some (.k 0) else t }

/-- The facts say that the dividend is zero. -/
def noN (F : Facts) : Bool :=
  isZero F A1 = some true && (isZero F A0 = some true || decide (64 ≤ LB F (.app1 .clz A0)))
/-- The facts say that it is not. -/
def someN (F : Facts) : Bool :=
  isZero F A1 = some false || isZero F A0 = some false || decide (UB F (.app1 .clz A0) ≤ 63) || look F (.app1 .eqz (comm .or A0 A1)) = some false

def certZero (p : VerifiedProgram) (l : Specs) (f : Nat) (s : Spec) : Bool :=
  bumpOk p && (explore ⟨p, l, s.depth, s.len, false⟩ none (fun F σ => outWords s σ = some [.k 1, .k 0, A0, A1] && noN F) (fun _ _ => none)
    (fun F _ => someN F) (s.bound + 1) true s.bound [] (entry0 s f)).isSome

/-- What the function does when the divisor is zero: with a dividend of zero it returns quotient 1 and
remainder 0, with any other it comes to a division by zero, which stops the program. -/
def ZeroIn (W : World p) (f : Nat) (s : Spec) : Prop :=
  ∀ st R m, Pre W s.depth s.len st (R.get 10) (R.get 1) m → bot2 s R = 0 →
    ∃ n pc' R' m', n + 1 ≤ s.bound ∧ W.Go st f R m n pc' R' m' ∧
      ((top2 s R = 0 ∧ Fetch p pc' .exit ∧ Post W s [1, 0, 0, 0] R m R' m') ∨ (top2 s R ≠ 0 ∧ W.Trap st pc' R' m'))

theorem nat2_zero {a b : UInt64} : nat2 a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    unfold nat2 at h
    exact ⟨UInt64.toNat_inj.mp (show a.toNat = 0 by omega), UInt64.toNat_inj.mp (show b.toNat = 0 by omega)⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem certZero_sound (hl : AllCertified W l) {f : Nat} (h : certZero p l f s = true) : ZeroIn W f s := by
  unfold certZero at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hbump, h⟩ := h
  obtain ⟨c0, h⟩ := Option.isSome_iff_exists.mp h
  intro st R0 m0 hp hz
  obtain ⟨z0, z1⟩ := nat2_zero.mp hz
  have hrel : Rel (ctx W s st R0 m0) (args s R0) (entry0 s f) R0 m0 := by
    have hr := entry_rel s st R0 m0 f
    refine ⟨by simp only [entry0, List.length_map]; exact hr.len, fun i t ht => ?_, hr.cells, hr.frame⟩
    unfold entry0 Sy.reg at ht
    simp only [List.getElem?_map] at ht
    cases hi : (entry s f).regs[i]? with
    | none => rw [hi] at ht; cases ht
    | some u =>
      rw [hi] at ht
      have hu : (entry s f).reg i = u := by unfold Sy.reg; rw [hi]; rfl
      simp only [Option.map_some, Option.getD_some] at ht
      split at ht
      · rename_i hb
        cases ht
        rcases hb with rfl | rfl
        · rw [hr.regs i _ hu]; exact z0
        · rw [hr.regs i _ hu]; exact z1
      · subst ht; exact hr.regs i _ hu
  have hE : EnvOk (⟨p, l, s.depth, s.len, false⟩ : Env) (ctx W s st R0 m0) := by
    have := env_ok hl hbump s st R0 m0
    exact ⟨rfl, rfl, rfl, this.bump, this.specs⟩
  obtain ⟨j, F, σ, R, m, hj, reach, hr, hF, fin⟩ := explore_sound hE hp (args_base s st R0 m0) (fun h => by cases h) (fun _ => 0) _ _ _ _ _ _ h
    R0 m0 hrel (fun _ h => by cases h)
  rcases fin with fin | fin | fin
  · cases fin.1
  · obtain ⟨-, hj1, hf, hx⟩ := fin
    rw [Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨ho, hx⟩ := hx
    unfold noN at hx
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hx
    have n1 : s.arg R0 1 = 0 := of_decide_eq_true (isZero_sound hF hx.1)
    have n0 : s.arg R0 0 = 0 := by
      rcases hx.2 with hx | hx
      · exact of_decide_eq_true (isZero_sound hF hx)
      · have := Nat.le_trans hx (LB_sound hF _)
        apply Decidable.byContradiction
        intro hne
        have := ((clzF_spec (s.arg R0 0)).2.2 hne).1
        have : 64 ≤ (clzF (s.arg R0 0)).toNat := by assumption
        omega
    have ht : top2 s R0 = 0 := by unfold top2; rw [n0, n1]; rfl
    refine ⟨j, σ.pc, R, m, hj1, reach, .inl ⟨ht, hf, finish hr ho ?_⟩⟩
    show [1, 0, s.arg R0 0, s.arg R0 1] = _
    rw [n0, n1]
  · obtain ⟨-, hj1, hx, ht⟩ := fin
    have hne : top2 s R0 ≠ 0 := by
      intro h0
      obtain ⟨n0, n1⟩ := nat2_zero.mp h0
      unfold someN at hx
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
      rcases hx with ((hx | hx) | hx) | hx
      · exact of_decide_eq_false (isZero_sound hF hx) n1
      · exact of_decide_eq_false (isZero_sound hF hx) n0
      · have := Nat.le_trans (UB_sound hF _) hx
        have : (clzF (s.arg R0 0)).toNat ≤ 63 := this
        rw [n0, clzF_zero] at this
        exact absurd this (by decide)
      · have := of_decide_eq_false (look_eqz hF hx)
        rw [den_comm (f := .or) (fun x y => UInt64.or_comm x y)] at this
        apply this
        show s.arg R0 0 ||| s.arg R0 1 = 0
        rw [n0, n1]; rfl
    exact ⟨j, σ.pc, R, m, hj1, reach, .inr ⟨hne, ht⟩⟩

/-! ## Search -/

/-- What a walk over all ways finds: `left` of its budget of instructions, the longest way, and the states
that arrive at the head. -/
structure Seen where
  left : Nat
  most : Nat := 0
  here : List (Facts × Sy) := []

/-- The most instructions of one way that are followed, and of all ways together, and the most branches of a way.
A program is not to be trusted with the time it takes to refuse it. -/
def reach : Nat := 4000
def budget : Nat := 60000
def branches : Nat := 60

/-- `n`: instructions taken. -/
def walk (e : Env) (head : Option Nat) : Nat → Bool → Nat → Facts → Sy → Seen → Seen
  | 0, _, _, _, _, r => { r with left := 0 }
  | fuel + 1, start, n, F, σ, r =>
    if r.left = 0 then r
    else if n > reach ∨ F.length > branches then { r with left := 0 }
    else if !start && head = some σ.pc then { left := r.left - 1, most := max r.most n, here := (F, σ) :: r.here }
    else
      let r := { r with left := r.left - 1 }
      match (e.p.insns[σ.pc]?).join with
      | some .exit => { r with most := max r.most (n + 1) }
      | some i => match execT e F σ i with
        | .bad => { r with left := 0 }
        | .trap => { r with most := max r.most (n + 1) }
        | .go m _ τ => walk e head fuel false (n + m) F τ r
        | .fork c t f => walk e head fuel false (n + 1) ((c, false) :: F) f (walk e head fuel false (n + 1) ((c, true) :: F) t r)
      | none => { r with left := 0 }

/-- All ways from `σ`, if they stay within the limits and nothing on them is refused. -/
def walkAll (e : Env) (head : Option Nat) (F : Facts) (σ : Sy) : Option Seen :=
  let r := walk e head reach true 0 F σ { left := budget }
  if r.left = 0 then none else some r

/-- Drop from the head's state what the arrival does not have. -/
def prune (r : Roles) (H σ : Sy) : Sy :=
  { H with
    regs := H.regs.zipIdx.map fun (t, i) => if fits r t (σ.reg i) then t else none
    cells := H.cells.filter fun c => fits r (some c.2) (σ.cell c.1) }

/-- One round: the loop from `H`, and `H` less what its own arrivals contradict. -/
def refine1 (e : Env) (head : Nat) (Ld : T) (F0 : Facts) (H : Sy) : Option Sy :=
  (walkAll e (some head) F0 H).map fun r => r.here.foldl (fun H (G, τ) =>
    match loopView G with
    | none => H
    | some v => match stepA G D Ld v with
      | none => H
      | some (u, q) => match lzT G u.1 u.2 with
        | none => H
        | some lu => prune { u, q, lu } H τ) H

/-- Candidates for the state at the head: each choice of two places that are zero on arrival for the words of
the quotient, less what the loop contradicts. -/
def candidates (e : Env) (head : Nat) (F : Facts) (lu Ld : T) (σ : Sy) : List Sy :=
  let inRegs := (σ.regs.zipIdx.filter fun x => x.1 = some (.k 0)).map (·.2)
  let inCells := (σ.cells.zipIdx.filter fun x => x.1.2 = .k 0).map fun x => 11 + x.2
  let zeros := (inRegs ++ inCells).take 6
  let F0 := loopFacts F Ld
  zeros.flatMap fun i => (zeros.filter (· != i)).filterMap fun j =>
    let H := template F lu σ fun n => if n = i then Q0 else if n = j then Q1 else .k 0
    let next (H : Option Sy) : Option Sy := H.bind (refine1 e head Ld F0)
    match next (next (next (some H))) with
    | none => none
    | some H => if (walkAll e (some head) F0 H).isSome then some H else none

/-- Where the code after `pc` can go. -/
def nexts (p : VerifiedProgram) (pc : Nat) : List Nat :=
  match (p.insns[pc]?).join with
  | some (.ja off) => [jumpTargetPc pc off]
  | some (.jcc64Imm _ _ off _) | some (.jcc64Reg _ _ _ off) | some (.jcc32Imm _ _ off _) | some (.jcc32Reg _ _ _ off) => [jumpTargetPc pc off, pc + 1]
  | some .exit | none => []
  | some i => [pc + i.slots]

/-- Depth first through a function: what was visited, and the target of the first jump back. -/
def dfs (p : VerifiedProgram) : Nat → Std.HashSet Nat → Std.HashSet Nat × Option Nat → Nat → Std.HashSet Nat × Option Nat
  | 0, _, r, _ => r
  | fuel + 1, path, (seen, head), pc =>
    if seen.size > reach then (seen, head)
    else if path.contains pc then (seen, head <|> some pc)
    else if seen.contains pc then (seen, head)
    else (nexts p pc).foldl (dfs p fuel (path.insert pc)) (seen.insert pc, head)

/-- Head and numbers of instructions for `certDiv`. -/
def divSearch (p : VerifiedProgram) (l : Specs) (f : Nat) (s : Spec) : Option (Nat × Nat × Nat) :=
  let (seen, head) := dfs p reach {} ({}, none) f
  let calls (k : Kind) : Bool := seen.any fun pc => match (p.insns[pc]?).join with
    | some (.callImm g) => (l.lookup g).any (·.kind = k)
    | _ => false
  if seen.size ≤ reach && calls .shr && calls .shl && calls .mul then
    head.bind fun head =>
      let e := env p l s
      (walkAll e (some head) [] (entry s f)).map fun r =>
        (head, r.most, r.here.foldl (fun n (F, σ) =>
          match lzT F A0 A1, lzT F B0 B1 with
          | some lu, some Ld => match (candidates e head F lu Ld σ).find? fun H =>
              (explore e (some head) (divExit s loopView) (divBack H Ld) (fun _ _ => false) (reach + 1) true reach (loopFacts F Ld) H).isSome with
            | some H => max n ((walkAll e (some head) (loopFacts F Ld) H).elim 0 (·.most))
            | none => n
          | _, _ => n) 0)
  else none

/-! ## The scan -/

/-- Frames below its own: a function that calls the division has the division's and its helpers'. -/
def Kind.depth : Kind → Nat
  | .div | .rem => 2
  | .divmod => 1
  | _ => 0

/-- A helper or a function that calls the division, if `f` is one. -/
def helper (p : VerifiedProgram) (l : Specs) (f : Nat) (ks : List (Kind × Bool)) : Option Spec :=
  ks.findSome? fun (kind, regs) =>
    let s : Spec := { kind, regs, depth := kind.depth, bound := reach }
    match walkAll (env p l s) none [] (entry s f) with
    | some r =>
      let s := { s with bound := r.most }
      (certHelper p l f s).map fun cost => { s with cost }
    | none => none

def division (p : VerifiedProgram) (l : Specs) (f : Nat) : Option Spec :=
  let s : Spec := { kind := .divmod, regs := false, depth := 1, bound := 0 }
  match divSearch p l f s with
  | none => none
  | some (head, n0, n1) =>
    let s := { s with bound := n0 + 3 * n1 }
    (certDiv p l f s head n0 n1 (candidates (env p l s) head)).map fun cost => { s with cost }

/-- The functions the program calls, each once. -/
def targets (p : VerifiedProgram) : List Nat :=
  (p.insns.foldl (fun (s : Std.HashSet Nat × List Nat) i => match i with
    | some (.callImm f) => if s.1.contains f then s else (s.1.insert f, f :: s.2)
    | _ => s) ({}, [])).2.reverse

def collect (find : Specs → Nat → Option Spec) (l : Specs) (fs : List Nat) : Specs :=
  fs.foldl (fun l f => match find l f with | some s => (f, s) :: l | none => l) l

/-- The 128-bit helpers among the functions `fs`: shifts and products first, then the division, then what calls it. -/
def scanOf (p : VerifiedProgram) (fs : List Nat) : Specs :=
  let l := collect (fun _ f => helper p [] f [(.mul, false), (.mul, true), (.shl, false), (.shl, true), (.shr, false), (.shr, true)]) [] fs
  let l := collect (division p) l (fs.filter fun f => (l.lookup f).isNone)
  if l.any (·.2.kind = .divmod) then
    collect (fun l f => helper p l f [(.div, false), (.rem, false), (.div, true), (.rem, true)]) l (fs.filter fun f => (l.lookup f).isNone)
  else l

/-- **Every 128-bit helper of a program.** -/
def scan (p : VerifiedProgram) : Specs := scanOf p (targets p)

/-- The functions that the function at `f` calls. -/
def callees (p : VerifiedProgram) (f : Nat) : List Nat :=
  (dfs p reach {} ({}, none) f).1.toList.filterMap fun (pc : Nat) => match (p.insns[pc]?).join with
    | some (.callImm g) => some g
    | _ => none

/-- The function at `f`, those it calls and those they call. -/
def needs (p : VerifiedProgram) (f : Nat) : List Nat :=
  let direct := callees p f
  (f :: direct ++ direct.flatMap (callees p)).eraseDups

/-- What the function at `f` is, found without a look at the rest of the program. -/
def certifyAt (p : VerifiedProgram) (f : Nat) : Option Spec := (scanOf p (needs p f)).lookup f

theorem collect_sound {find : Specs → Nat → Option Spec}
    (h : ∀ l f s, AllCertified W l → find l f = some s → CertIn W f s) :
    ∀ (fs : List Nat) (l : Specs), AllCertified W l → AllCertified W (collect find l fs) := by
  intro fs
  induction fs with
  | nil => intro l hl; exact hl
  | cons f fs ih =>
    intro l hl
    refine ih _ ?_
    dsimp only
    split
    · rename_i s hs
      intro g t hm
      rcases List.mem_cons.mp hm with he | hm
      · cases he; exact h l f s hl hs
      · exact hl g t hm
    · exact hl

theorem helper_sound (hl : AllCertified W l) {f : Nat} {ks : List (Kind × Bool)} (h : helper p l f ks = some s) : CertIn W f s := by
  unfold helper at h
  obtain ⟨⟨k, r⟩, -, h⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at h
  split at h
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    exact certHelper_sound hl hc
  · cases h

theorem division_sound (hl : AllCertified W l) {f : Nat} (h : division p l f = some s) : CertIn W f s := by
  unfold division at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    exact certDiv_sound hl hc

theorem no_specs : AllCertified W [] := fun _ _ h => by cases h

/-- The scan's contract in an arbitrary world. Division, remainder and
divmod need a nonzero divisor. The VM instantiation of `Go` requires fuel
and CU for the prefix before the final return. -/
theorem scanOf_sound (W : World p) (fs : List Nat) : ∀ f s, (f, s) ∈ scanOf p fs →
    ∀ st R m, Pre W s.depth s.len st (R.get 10) (R.get 1) m →
      (s.kind.divides = true → bot2 s R ≠ 0) → Returns W f s st R m := by
  have h1 := collect_sound (W := W) (find := fun _ f => helper p [] f [(.mul, false), (.mul, true), (.shl, false), (.shl, true), (.shr, false), (.shr, true)])
    (fun _ _ _ _ h => helper_sound no_specs h) fs [] no_specs
  have h2 := collect_sound (W := W) (find := division p) (fun _ _ _ hl h => division_sound hl h)
  have h3 := collect_sound (W := W) (find := fun l f => helper p l f [(.div, false), (.rem, false), (.div, true), (.rem, true)])
    (fun _ _ _ hl h => helper_sound hl h)
  unfold scanOf
  dsimp only
  split
  · exact h3 _ _ (h2 _ _ h1)
  · exact h2 _ _ h1

theorem scan_sound (W : World p) : ∀ f s, (f, s) ∈ scan p → CertIn W f s :=
  scanOf_sound W _

/-- **A function the host asks about** is what `certifyAt` says it is. -/
theorem certifyAt_sound (W : World p) {f : Nat} {s : Spec} (h : certifyAt p f = some s) : CertIn W f s :=
  scanOf_sound W _ f s (lookup_mem h)

/-- The divisions of the scan that also do the known thing for a divisor of zero. -/
def scanZero (p : VerifiedProgram) (l : Specs) : List Nat :=
  (l.filter fun x => x.2.kind = .divmod && (walkAll ⟨p, l, x.2.depth, x.2.len, false⟩ none [] (entry0 x.2 x.1)).isSome &&
    certZero p l x.1 x.2).map (·.1)

theorem scanZero_sound (W : World p) : ∀ f ∈ scanZero p (scan p),
    ∃ s, (f, s) ∈ scan p ∧ s.kind = .divmod ∧ CertIn W f s ∧ ZeroIn W f s := by
  intro f hf
  obtain ⟨⟨g, s⟩, hm, rfl⟩ := List.mem_map.mp hf
  obtain ⟨hm, hc⟩ := List.mem_filter.mp hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨s, hm, hc.1.1, scan_sound W _ _ hm, certZero_sound (scan_sound W) hc.2⟩

/-- A single scanned divmod spec covers both cases. A zero divisor
only has a contract where the additional zero check succeeded. -/
theorem scanZero_cases (W : World p) {f : Nat} (hit : f ∈ scanZero p (scan p)) :
    ∃ s, (f, s) ∈ scan p ∧ s.kind = .divmod ∧ ∀ st R m,
      Pre W s.depth s.len st (R.get 10) (R.get 1) m →
      (bot2 s R ≠ 0 → Returns W f s st R m) ∧
      (bot2 s R = 0 → ∃ n pc r u, n + 1 ≤ s.bound ∧ W.Go st f R m n pc r u ∧
        ((top2 s R = 0 ∧ Fetch p pc .exit ∧ Post W s [1, 0, 0, 0] R m r u) ∨
         (top2 s R ≠ 0 ∧ W.Trap st pc r u))) := by
  obtain ⟨s, mem, kind, regular, zero⟩ := scanZero_sound W f hit
  exact ⟨s, mem, kind, fun st R m pre =>
    ⟨fun hn => regular st R m pre (fun _ => hn), zero st R m pre⟩⟩

#trjitt_verify_axioms scanOf_sound
#trjitt_verify_axioms scanZero_cases
#trjitt_verify_axioms scan_sound
#trjitt_verify_axioms certifyAt_sound
#trjitt_verify_axioms scanZero_sound

end Trjitt.Decompile.Udiv128
