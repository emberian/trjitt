-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Udiv128Math

/-!
# Dividing a double word by a word: the terms and their values

`n = n1:n0` with `n1 ≠ 0`, and a divisor `d` of one word. compiler-builtins shifts both by `s = 64 - clz n1`,
divides the leading words `X / Y = q` and compares `q d` with `n`. All that its branches ask follows from one
test, `2 ^ 32 ≤ d >> s` (`Dom`), and from the comparison of the two double words. Four leaves: whether the
lower words borrow, and whether the lower product carries.
-/

set_option autoImplicit false
namespace Trjitt.Backend.X64FundedDiv64.Wide
open Trjitt.Sbpf Trjitt.Decompile.Udiv128

abbrev n0 : T := .var 2
abbrev n1 : T := .var 3
abbrev d0 : T := .var 4
def zn : T := .app1 .clz n1
def zd : T := .app1 .clz d0
def s : T := mkSub (.k 64) zn
def X : T := mkOr [] (mkShl n1 (mkNeg s)) (mkShr [] n0 s)
/-- The guest shifts the divisor as a double word whose upper word is zero. -/
def Y : T := mkOr [] (mkShl (.k 0) (mkNeg s)) (mkShr [] d0 s)
/-- The walk calls the larger values by variables of their own (`names`): `X`, `Y`, and
    the estimate with the two halves of its product with `d`. -/
abbrev vX : T := .var 20
abbrev vY : T := .var 21
abbrev q : T := .var 22
abbrev low : T := .var 23
abbrev cross : T := .var 24
/-- The product `q d`, word by word. -/
def P : T := mkAdd low (mkShl cross (.k 32))
def PH (c : Bool) : T := mkAdd (mkShr [] cross (.k 32)) (.k (if c then 1 else 0))

/-- What the walk up to the comparisons asks. -/
def domain : Facts :=
  [(.app1 .eqz n1, false), (.app2 .ltu (.k 31) zd, false), (.app2 .ltu (mkSub (mkAdd zd (.k 64)) zn) (.k 32), true),
   (.app1 .eqz (.app2 .and s (.k 64)), true), (.app1 .eqz vY, false), (.app1 .eqz (mkOr [] n0 n1), false),
   (.app2 .ltu q (.k 0x100000000), true)]

/-- `equal`: the upper words of `n` and `q d` agree, and the lower ones do not borrow. `c`: the carry into the upper word of `q d`. -/
def leaf (equal c : Bool) : Facts :=
  [(.app2 .ltu P low, c), (.app2 .ltu n0 P, !equal), (.app2 .ltu n1 (PH c), false), (.app1 .eqz (mkSub n1 (PH c)), equal),
   (.app1 .eqz n1, false), (.app1 .eqz d0, false)]

/-- The upper word of the remainder. -/
def top (equal c : Bool) : T := mkSub (mkSub n1 (PH c)) (.k (if equal then 0 else 1))

/-! ## Values -/

variable {ρ : Nat → UInt64}

theorem sub_zero_iff (a b : UInt64) : a - b = 0 ↔ a = b := by constructor <;> intro h <;> grind

theorem nil : Holds ρ [] := by intro f hf; cases hf

/-- What the stub measures. -/
structure Dom (n1 d : UInt64) : Prop where
  pos : n1 ≠ 0
  big : 2 ^ 32 ≤ d.toNat / 2 ^ (64 - (clzF n1).toNat)

theorem den_s : s.den ρ = 64 - clzF (ρ 3) := by rw [s, den_mkSub]; rfl

theorem den_X : X.den ρ = (ρ 3 <<< ((0 - (64 - clzF (ρ 3))) &&& 63)) ||| (ρ 2 >>> ((64 - clzF (ρ 3)) &&& 63)) := by
  rw [X, den_mkOr nil, den_mkShl, den_mkNeg, den_mkShr nil, den_s]; rfl

theorem den_Y : Y.den ρ = ρ 4 >>> ((64 - clzF (ρ 3)) &&& 63) := by
  rw [Y, den_mkOr nil, den_mkShl, den_mkShr nil, den_s]
  change (0 : UInt64) <<< _ ||| _ = _
  rw [UInt64.zero_shiftLeft, UInt64.zero_or]; rfl

theorem den_shift : (mkShr [] d0 s).den ρ = Y.den ρ := by rw [den_mkShr nil, den_s, den_Y]; rfl

/-- The variables have the values they are named for. -/
structure Named (ρ : Nat → UInt64) : Prop where
  x : ρ 20 = X.den ρ
  y : ρ 21 = Y.den ρ
  q : ρ 22 = ρ 20 / ρ 21
  low : ρ 23 = (ρ 4 &&& 0xFFFFFFFF) * ρ 22
  cross : ρ 24 = (ρ 4 >>> (32 &&& 63)) * ρ 22

/-- What the walk calls what. -/
def names : List (T × T) :=
  [(X, vX), (Y, vY), (mkDiv vX vY, q), (mkMul (mkLow32 [] d0) q, low), (mkMul (mkShr [] d0 (.k 32)) q, cross),
   (mkShr [] n1 s, .k 0), (mkShr [] (.k 0) s, .k 0)]

theorem den_P : P.den ρ = low.den ρ + cross.den ρ <<< (32 &&& 63) := by
  rw [P, den_mkAdd, den_mkShl]; rfl

theorem den_PH (c : Bool) : (PH c).den ρ = cross.den ρ >>> (32 &&& 63) + (if c then 1 else 0) := by
  rw [PH, den_mkAdd, den_mkShr nil]; rfl

/-- The numbers in the domain. -/
structure Nums (ρ : Nat → UInt64) : Prop where
  cn : (clzF (ρ 3)).toNat ≤ 63
  gap : (clzF (ρ 4)).toNat + 33 ≤ (clzF (ρ 3)).toNat
  d : 2 ^ 32 < (ρ 4).toNat
  n : (ρ 3).toNat < 2 ^ 31
  sv : (s.den ρ).toNat = 64 - (clzF (ρ 3)).toNat
  xv : (X.den ρ).toNat = nat2 (ρ 2) (ρ 3) / 2 ^ (64 - (clzF (ρ 3)).toNat)
  yv : (Y.den ρ).toNat = (ρ 4).toNat / 2 ^ (64 - (clzF (ρ 3)).toNat)
  y0 : 2 ^ 32 ≤ (Y.den ρ).toNat
  qv : (q.den ρ).toNat < 2 ^ 32
  exact : (q.den ρ).toNat * (ρ 4).toNat ≤ nat2 (ρ 2) (ρ 3) →
    nat2 (ρ 2) (ρ 3) - (q.den ρ).toNat * (ρ 4).toNat < (ρ 4).toNat

theorem nums (V : Named ρ) (h : Dom (ρ 3) (ρ 4)) : Nums ρ := by
  obtain ⟨hn, hb⟩ := h
  obtain ⟨-, n2, n3⟩ := clzF_spec (ρ 3)
  obtain ⟨n4, n5⟩ := n3 hn
  have hd0 : ρ 4 ≠ 0 := by
    intro e; rw [e, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_div] at hb; exact absurd hb (by decide)
  obtain ⟨-, d2, d3⟩ := clzF_spec (ρ 4)
  obtain ⟨d4, d5⟩ := d3 hd0
  generalize hcn : (clzF (ρ 3)).toNat = cn at *
  generalize hcd : (clzF (ρ 4)).toNat = cd at *
  have hd : 2 ^ (32 + (64 - cn)) ≤ (ρ 4).toNat := by
    rw [Nat.pow_add]; exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp hb
  have gap : cd + 33 ≤ cn := by
    have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (Nat.lt_of_le_of_lt hd d2)
    omega
  have hs : (s.den ρ).toNat = 64 - cn := by
    rw [den_s, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hcn]; exact Nat.le_trans n4 (by decide))), hcn]; rfl
  have hs0 : s.den ρ ≠ 0 := by intro e; rw [e] at hs; change 0 = _ at hs; omega
  have hs1 := hs; rw [den_s] at hs1
  have hs2 := hs0; rw [den_s] at hs2
  have e31 : (ρ 3).toNat < 2 ^ 31 := Nat.lt_of_lt_of_le n2 (Nat.pow_le_pow_right (by decide) (by omega))
  have big : 2 ^ 32 < (ρ 4).toNat := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega)) hd
  have hY : (Y.den ρ).toNat = (ρ 4).toNat / 2 ^ (64 - cn) := by
    rw [den_Y, shr_toNat, hs1, Nat.mod_eq_of_lt (by omega)]
  have hX : (X.den ρ).toNat = nat2 (ρ 2) (ρ 3) / 2 ^ (64 - cn) := by
    have a : X.den ρ = Fn.shrLo.eval (ρ 2) (ρ 3) (64 - clzF (ρ 3)) 0 := by
      rw [den_X, UInt64.or_comm]
      simp only [Fn.eval]
      rw [ite_eq_left ((and64 _).mpr (by rw [hs1]; omega)), ite_eq_right hs2]
    rw [a, shrLo_toNat _ _ _ (by rw [hs1]; omega), hs1, Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    have := (ρ 2).toNat_lt
    have e : 2 ^ (64 + (64 - cn)) = 2 ^ 64 * 2 ^ (64 - cn) := Nat.pow_add ..
    rw [e]; unfold nat2; omega
  have hu : Lz cn (nat2 (ρ 2) (ρ 3)) := by
    have := (ρ 2).toNat_lt
    have l : 2 ^ (127 - cn) = 2 ^ 64 * 2 ^ (63 - cn) := by rw [← Nat.pow_add]; congr 1; omega
    have r : 2 ^ (128 - cn) = 2 ^ 64 * 2 ^ (64 - cn) := by rw [← Nat.pow_add]; congr 1; omega
    refine ⟨fun e => ?_, fun _ => ⟨by omega, ?_, ?_⟩⟩
    · exfalso; have := Nat.two_pow_pos (63 - cn); unfold nat2 at e; omega
    · rw [l]; unfold nat2; omega
    · rw [r]; unfold nat2; omega
  have hv : Lz (64 + cd) (ρ 4).toNat :=
    ⟨fun e => absurd (UInt64.toNat_inj.mp e) hd0, fun _ => ⟨by omega, by rw [show 127 - (64 + cd) = 63 - cd by omega]; exact d5,
      by rw [show 128 - (64 + cd) = 64 - cd by omega]; exact d2⟩⟩
  obtain ⟨-, -, -, q1, -, q2, -⟩ := two_quotients hu hv (by omega) (by omega) n4
  have hq : (q.den ρ).toNat = nat2 (ρ 2) (ρ 3) / 2 ^ (64 - cn) / ((ρ 4).toNat / 2 ^ (64 - cn)) := by
    change (ρ 22).toNat = _
    rw [V.q, V.x, V.y, UInt64.toNat_div, hX, hY]
  refine ⟨by omega, by omega, big, e31, by rw [hcn]; exact hs, by rw [hcn]; exact hX, by rw [hcn]; exact hY, by rw [hY]; exact hb,
    by rw [hq]; exact q1, fun h => ?_⟩
  rw [hq] at h ⊢
  rw [← (q2 h).2]
  exact Nat.mod_lt _ (by omega)

/-- The two words of the product. -/
theorem product (V : Named ρ) (h : Nums ρ) {c : Bool} (hc : decide (P.den ρ < low.den ρ) = c) :
    nat2 (P.den ρ) ((PH c).den ρ) = (q.den ρ).toNat * (ρ 4).toNat := by
  have hd := (ρ 4).toNat_lt
  have hq := h.qv
  have el : (low.den ρ).toNat = (ρ 4).toNat % 2 ^ 32 * (q.den ρ).toNat := by
    change (ρ 23).toNat = _ % _ * (ρ 22).toNat
    rw [V.low, UInt64.toNat_mul, low_toNat, Nat.mod_eq_of_lt]
    calc _ < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' (Nat.mod_lt _ (by decide)) hq
      _ = 2 ^ 64 := by decide
  have ec : (cross.den ρ).toNat = (ρ 4).toNat / 2 ^ 32 * (q.den ρ).toNat := by
    change (ρ 24).toNat = _ / _ * (ρ 22).toNat
    rw [V.cross, UInt64.toNat_mul, shr_toNat, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.mod_eq_of_lt]
    calc _ < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' (by omega) hq
      _ = 2 ^ 64 := by decide
  have ep : (q.den ρ).toNat * (ρ 4).toNat = (low.den ρ).toNat + 2 ^ 32 * (cross.den ρ).toNat := by
    rw [el, ec, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_comm, Nat.mod_add_div]
  have a := (low.den ρ).toNat_lt
  have b := (cross.den ρ).toNat_lt
  have e1 : (P.den ρ).toNat = ((low.den ρ).toNat + (cross.den ρ).toNat * 2 ^ 32 % 2 ^ 64) % 2 ^ 64 := by
    rw [den_P, UInt64.toNat_add, shl_toNat]; rfl
  have e2 : ((PH c).den ρ).toNat = ((cross.den ρ).toNat / 2 ^ 32 + (if c then 1 else 0)) % 2 ^ 64 := by
    rw [den_PH, UInt64.toNat_add, shr_toNat]
    cases c <;> rfl
  have hc : decide ((P.den ρ).toNat < (low.den ρ).toNat) = c := by
    rw [← hc]; exact decide_eq_decide.mpr UInt64.lt_iff_toNat_lt.symm
  rw [ep]
  unfold nat2
  rw [e2]
  cases c
  · have := of_decide_eq_false hc
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · have := of_decide_eq_true hc
    simp only [↓reduceIte]
    omega

theorem holds_domain (V : Named ρ) (h : Dom (ρ 3) (ρ 4)) : Holds ρ domain := by
  have N := nums V h
  have cd := (clzF_spec (ρ 4)).1
  have g := N.gap; have cn := N.cn; have dd := N.d; have nn := N.n; have y0 := N.y0; have ss := N.sv
  intro x hx
  simp only [domain, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [eqz_den]; exact decide_eq_false h.pos
  · rw [ltu_den]; exact decide_eq_false (by rw [UInt64.lt_iff_toNat_lt]; change ¬ 31 < (clzF (ρ 4)).toNat; omega)
  · rw [ltu_den]
    refine decide_eq_true (UInt64.lt_iff_toNat_lt.mpr ?_)
    rw [den_mkSub, den_mkAdd]
    change (clzF (ρ 4) + 64 - clzF (ρ 3)).toNat < 32
    have e : (clzF (ρ 4) + 64).toNat = (clzF (ρ 4)).toNat + 64 := by
      rw [UInt64.toNat_add]; change ((clzF (ρ 4)).toNat + 64) % 2 ^ 64 = _; omega
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e]
    omega
  · rw [eqz_den]; exact decide_eq_true ((and64 _).mpr (by rw [ss]; omega))
  · rw [eqz_den]; exact decide_eq_false (by intro e; change ρ 21 = 0 at e; rw [← V.y, e] at y0; exact absurd y0 (by decide))
  · rw [eqz_den, den_mkOr nil]
    refine decide_eq_false fun e => h.pos ?_
    exact (UInt64.or_eq_zero_iff.mp e).2
  · rw [ltu_den]; exact decide_eq_true (UInt64.lt_iff_toNat_lt.mpr N.qv)

/-- **The facts of a leaf** follow from the test of the domain and the two comparisons. -/
theorem holds_leaf (V : Named ρ) (h : Dom (ρ 3) (ρ 4)) {equal c : Bool} (hc : decide (P.den ρ < low.den ρ) = c)
    (he : if equal then P.den ρ ≤ ρ 2 ∧ ρ 3 = (PH c).den ρ else ρ 2 < P.den ρ ∧ (PH c).den ρ < ρ 3) : Holds ρ (leaf equal c) := by
  have N := nums V h
  intro x hx
  simp only [leaf, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ltu_den]; exact hc
  · rw [ltu_den]
    cases equal
    · exact decide_eq_true he.1
    · exact decide_eq_false (UInt64.not_lt.mpr he.1)
  · rw [ltu_den]
    cases equal
    · exact decide_eq_false (UInt64.not_lt.mpr (UInt64.le_of_lt he.2))
    · exact decide_eq_false (by change ¬ ρ 3 < _; rw [he.2]; exact UInt64.lt_irrefl _)
  · rw [eqz_den, den_mkSub]
    cases equal
    · refine decide_eq_false fun e => ?_
      have e : ρ 3 = (PH c).den ρ := (sub_zero_iff _ _).mp e
      have := he.2; rw [e] at this; exact UInt64.lt_irrefl _ this
    · exact decide_eq_true ((sub_zero_iff _ _).mpr he.2)
  · rw [eqz_den]; exact decide_eq_false h.pos
  · have dd := (nums V h).d
    rw [eqz_den]; exact decide_eq_false (by intro e; change ρ 4 = 0 at e; rw [e] at dd; exact absurd dd (by decide))

/-- The remainder has one word. -/
theorem den_top (V : Named ρ) (h : Dom (ρ 3) (ρ 4)) {equal c : Bool} (hc : decide (P.den ρ < low.den ρ) = c)
    (he : if equal then P.den ρ ≤ ρ 2 ∧ ρ 3 = (PH c).den ρ else ρ 2 < P.den ρ ∧ (PH c).den ρ < ρ 3) : (top equal c).den ρ = 0 := by
  have N := nums V h
  rw [top, den_mkSub, den_mkSub]
  cases equal
  · obtain ⟨h1, h2⟩ := he
    have e := product V N hc
    have x := N.exact
    rw [← e] at x
    rw [UInt64.lt_iff_toNat_lt] at h1 h2
    have := (ρ 4).toNat_lt; have := (ρ 2).toNat_lt; have := (P.den ρ).toNat_lt
    unfold nat2 at x
    have x := x (by omega)
    have e3 : (ρ 3).toNat = ((PH c).den ρ).toNat + 1 := by omega
    apply UInt64.toNat_inj.mp
    change (ρ 3 - (PH c).den ρ - 1).toNat = 0
    have a : (ρ 3 - (PH c).den ρ).toNat = 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [a]; decide)), a]; rfl
  · change ρ 3 - (PH c).den ρ - 0 = 0
    rw [he.2, UInt64.sub_self, UInt64.sub_zero]

/-- Nothing is left of the upper words behind the shift. -/
theorem den_gone (V : Named ρ) (h : Dom (ρ 3) (ρ 4)) : (mkShr [] n1 s).den ρ = 0 ∧ (mkShr [] (.k 0) s).den ρ = 0 := by
  have N := nums V h
  have hs := N.sv; have g := N.gap; have cn := N.cn
  rw [den_mkShr nil, den_mkShr nil]
  constructor <;> apply UInt64.toNat_inj.mp <;> rw [shr_toNat]
  · rw [hs, Nat.mod_eq_of_lt (by omega)]
    exact Nat.div_eq_of_lt (clzF_spec (ρ 3)).2.1
  · exact Nat.zero_div _

/-- The names are sound. -/
theorem names_hold (V : Named ρ) (h : Dom (ρ 3) (ρ 4)) : ∀ x ∈ names, x.1.den ρ = x.2.den ρ := by
  intro x hx
  simp only [names, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact V.x.symm
  · exact V.y.symm
  · exact V.q.symm
  · dsimp only; rw [den_mkMul, den_mkLow32 nil]; exact V.low.symm
  · dsimp only; rw [den_mkMul, den_mkShr nil]; exact V.cross.symm
  · exact (den_gone V h).1
  · exact (den_gone V h).2

#trjitt_verify_axioms names_hold
#trjitt_verify_axioms holds_leaf
#trjitt_verify_axioms den_top
#trjitt_verify_axioms den_gone
#trjitt_verify_axioms product

end Trjitt.Backend.X64FundedDiv64.Wide
