-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Udiv128Step

/-!
# The ways the division ends

`ViewOk`: what is left to divide and the quotient so far make up the dividend. A step of the long division keeps
that (`stepA_sound`), and every ending of `endings` is quotient and remainder (`endings_sound`).
-/

namespace Trjitt.Decompile.Udiv128
open Sbpf

variable {ρ : Nat → UInt64} {F : Facts}

def P2.val (ρ : Nat → UInt64) (a : P2) : Nat := nat2 (a.1.den ρ) (a.2.den ρ)

theorem P2.lt (a : P2) : a.val ρ < 2 ^ 128 := nat2_lt _ _

theorem add2_val (h : Holds ρ F) (a b : P2) : (add2 F a b).val ρ = (a.val ρ + b.val ρ) % 2 ^ 128 := by
  unfold P2.val add2
  simp only [den_mkAdd, den_mkLtu h]
  exact nat2_add _ _ _ _

theorem sub2_val (h : Holds ρ F) (a b : P2) : (sub2 F a b).val ρ = (a.val ρ + 2 ^ 128 - b.val ρ) % 2 ^ 128 := by
  unfold P2.val sub2
  simp only [den_mkSub, den_mkLtu h]
  exact nat2_sub _ _ _ _

theorem lt2_sound (h : Holds ρ F) {a b : P2} {r : Bool} (hl : lt2 F a b = some r) : decide (a.val ρ < b.val ρ) = r := by
  have a1 := (a.1.den ρ).toNat_lt; have b1 := (b.1.den ρ).toNat_lt
  unfold lt2 at hl
  unfold P2.val nat2
  have e1 := den_mkLtu h a.2 b.2
  have e2 := den_mkEqz h (mkSub a.2 b.2)
  have e3 := den_mkLtu h a.1 b.1
  split at hl
  · rename_i c hc
    rw [hc] at e1
    split at hl
    · rename_i hn; cases hl
      have : a.2.den ρ < b.2.den ρ := by
        apply Decidable.byContradiction; intro hh; rw [decide_eq_false hh] at e1; exact hn e1
      rw [UInt64.lt_iff_toNat_lt] at this
      rw [decide_eq_true_eq]; omega
    · rename_i hn
      have hge : ¬ a.2.den ρ < b.2.den ρ := by
        intro hh; rw [decide_eq_true hh] at e1; exact hn (by rw [show c = 1 from e1]; decide)
      rw [UInt64.lt_iff_toNat_lt] at hge
      split at hl
      · rename_i c' hc'
        rw [hc', den_mkSub] at e2
        split at hl
        · rename_i h0; cases hl
          have hne : a.2.den ρ ≠ b.2.den ρ := by
            intro hh; rw [hh, UInt64.sub_self, decide_eq_true rfl] at e2
            exact absurd (h0.symm.trans e2) (by decide)
          have : (a.2.den ρ).toNat ≠ (b.2.den ρ).toNat := fun hh => hne (UInt64.toNat_inj.mp hh)
          rw [decide_eq_false_iff_not]; omega
        · rename_i h0
          have heq : a.2.den ρ = b.2.den ρ := by
            apply Decidable.byContradiction; intro hh
            have : ¬ (a.2.den ρ - b.2.den ρ = 0) := fun h => hh (by grind)
            rw [decide_eq_false this] at e2; exact h0 e2
          rw [heq]
          split at hl
          · rename_i c'' hc''; cases hl
            rw [hc''] at e3
            have e3 : c'' = _ := e3
            rw [e3, bit_ne, decide_eq_decide, UInt64.lt_iff_toNat_lt]; omega
          · cases hl
      · cases hl
  · cases hl

theorem shl2_val {x : P2} {s : T} (hs : (s.den ρ).toNat < 128) :
    (shl2 x s).val ρ = x.val ρ * 2 ^ (s.den ρ).toNat % 2 ^ 128 := by
  have e : (if x.1 = .k 0 then T.k 0 else .app2 .shlLo x.1 s).den ρ = Fn.shlLo.eval (x.1.den ρ) (s.den ρ) 0 0 := by
    split
    · rename_i he; rw [he]; simp only [T.den, Fn.eval, UInt64.zero_shiftLeft, ite_self]
    · rfl
  unfold P2.val shl2
  rw [e]
  exact shl_nat2 _ _ _ hs

theorem mul2_val (d : P2) (c : T) : P2.val ρ (mkMul d.1 c, mkAdd (mkMulhi d.1 c) (mkMul d.2 c)) = d.val ρ * (c.den ρ).toNat % 2 ^ 128 := by
  unfold P2.val
  simp only [den_mkMul, den_mkAdd, den_mkMulhi]
  exact nat2_mul _ _ _

/-- What a view says of the division of `n` by `d`. -/
structure ViewOk (ρ : Nat → UInt64) (n d : Nat) (v : View) : Prop where
  inv : v.q.val ρ * d + v.u.val ρ = n
  lz : Lz (v.lu.den ρ).toNat (v.u.val ρ)
  first : v.first = true → v.q.val ρ = 0
  later : v.first = false → v.u.val ρ + d < 2 ^ 128 ∨ ∀ l, Lz l d → (v.lu.den ρ).toNat + 32 ≤ l

theorem quot_lt {n d q : Nat} (h0 : 0 < d) (hn : n < 2 ^ 128) (h : q * d ≤ n) : q < 2 ^ 128 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_right q h0) h) hn

theorem stepA_sound (h : Holds ρ F) {d : P2} {Ld : T} {v : View} {n : Nat} {u q : P2} (hd : Lz (Ld.den ρ).toNat (d.val ρ))
    (h0 : 0 < d.val ρ) (hn : n < 2 ^ 128) (hv : ViewOk ρ n (d.val ρ) v) (hs : stepA F d Ld v = some (u, q)) :
    q.val ρ * d.val ρ + u.val ρ = n ∧ u.val ρ < 2 ^ (98 - (v.lu.den ρ).toNat) ∧ (v.lu.den ρ).toNat < (Ld.den ρ).toNat := by
  unfold stepA at hs
  dsimp only at hs
  split at hs
  rotate_left
  · cases hs
  rename_i hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
  have c1 := ltu_zero h c1
  have c2 := ltu_one h c2
  have c3 := Nat.le_trans (UB_sound h v.lu) c3
  have c4 := Nat.le_trans (UB_sound h Ld) c4
  have eE : ((mkSub (.k 64) v.lu).den ρ).toNat = 64 - (v.lu.den ρ).toNat := by
    rw [den_mkSub]; exact sub_le_toNat rfl (by omega)
  have eD : ((mkSub (.k 96) Ld).den ρ).toNat = 96 - (Ld.den ρ).toNat := by
    rw [den_mkSub]; exact sub_le_toNat rfl (by omega)
  rw [eE, eD] at c1
  obtain ⟨l1, l2, l3, l4⟩ := long_step hv.lz hd c2 c3 c4 c1
  have lz := hv.inv
  have hvu := v.u.lt (ρ := ρ)
  -- the part of the quotient
  generalize hP : mkDiv (.app3 .shrLo v.u.1 v.u.2 (mkSub (.k 64) v.lu)) (mkAdd (mkLow32 F (.app3 .shrLo d.1 d.2 (mkSub (.k 96) Ld))) (.k 1)) = part at hs
  have ePart : (part.den ρ).toNat = v.u.val ρ / 2 ^ (64 - (v.lu.den ρ).toNat) / (d.val ρ / 2 ^ (96 - (Ld.den ρ).toNat) + 1) := by
    rw [← hP, den_mkDiv, UInt64.toNat_div, den_mkAdd, UInt64.toNat_add, den_mkLow32 h, low_toNat]
    have a1 : ((T.app3 .shrLo v.u.1 v.u.2 (mkSub (.k 64) v.lu)).den ρ).toNat = v.u.val ρ / 2 ^ (64 - (v.lu.den ρ).toNat) := by
      have := shrLo_toNat (v.u.1.den ρ) (v.u.2.den ρ) ((mkSub (.k 64) v.lu).den ρ) (by omega)
      rw [eE] at this
      exact this.trans (Nat.mod_eq_of_lt l1)
    have a2 : ((T.app3 .shrLo d.1 d.2 (mkSub (.k 96) Ld)).den ρ).toNat = d.val ρ / 2 ^ (96 - (Ld.den ρ).toNat) := by
      have := shrLo_toNat (d.1.den ρ) (d.2.den ρ) ((mkSub (.k 96) Ld).den ρ) (by omega)
      rw [eD] at this
      exact this.trans (Nat.mod_eq_of_lt (Nat.lt_trans l2 (by decide)))
    rw [a1, a2, show ((T.k 1).den ρ).toNat = 1 from rfl]
    congr 1; omega
  have eS : ((mkSub (mkSub (.k 64) v.lu) (mkSub (.k 96) Ld)).den ρ).toNat = 64 - (v.lu.den ρ).toNat - (96 - (Ld.den ρ).toNat) := by
    rw [den_mkSub, ← eE, ← eD]
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  rw [← ePart, ← eS] at l3 l4
  cases hs
  rw [sub2_val h, add2_val h, shl2_val (by omega), shl2_val (by omega), mul2_val]
  have eq0 : P2.val ρ (part, .k 0) = (part.den ρ).toNat := by unfold P2.val nat2; simp [T.den]
  rw [eq0]
  generalize ((mkSub (mkSub (.k 64) v.lu) (mkSub (.k 96) Ld)).den ρ).toNat = s at *
  generalize (part.den ρ).toNat = x at *
  have m1 : d.val ρ * x % 2 ^ 128 * 2 ^ s % 2 ^ 128 = x * 2 ^ s * d.val ρ := by
    rw [Nat.mod_mul_mod, show d.val ρ * x * 2 ^ s = x * 2 ^ s * d.val ρ by ac_rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have x1 : x * 2 ^ s < 2 ^ 128 := quot_lt h0 hvu l3
  have x2 : (v.q.val ρ + x * 2 ^ s) * d.val ρ ≤ n := by rw [Nat.add_mul]; omega
  have x3 := quot_lt h0 hn x2
  rw [m1, Nat.mod_eq_of_lt x1, Nat.mod_eq_of_lt x3]
  have m2 : (v.u.val ρ + 2 ^ 128 - x * 2 ^ s * d.val ρ) % 2 ^ 128 = v.u.val ρ - x * 2 ^ s * d.val ρ := by omega
  rw [m2]
  refine ⟨?_, l4, c2⟩
  rw [Nat.add_mul]; omega

/-- The view after a step. -/
theorem step_view (h : Holds ρ F) {d : P2} {Ld : T} {v : View} {n : Nat} {u q : P2} {lu : T} (hd : Lz (Ld.den ρ).toNat (d.val ρ))
    (h0 : 0 < d.val ρ) (hn : n < 2 ^ 128) (hv : ViewOk ρ n (d.val ρ) v) (hs : stepA F d Ld v = some (u, q)) (hl : lzT F u.1 u.2 = some lu) :
    ViewOk ρ n (d.val ρ) { u, q, lu, first := false } ∧ (v.lu.den ρ).toNat + 30 ≤ (lu.den ρ).toNat := by
  obtain ⟨h1, h2, h3⟩ := stepA_sound h hd h0 hn hv hs
  have hz : Lz (lu.den ρ).toNat (u.val ρ) := lzT_sound h hl
  refine ⟨⟨h1, hz, fun h => (by cases h), fun _ => .inl ?_⟩, ?_⟩
  · have a : u.val ρ < 2 ^ 98 := Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))
    have b : d.val ρ < 2 ^ 127 := Nat.lt_of_lt_of_le hd.lt (Nat.pow_le_pow_right (by decide) (by omega))
    show u.val ρ + _ < _
    omega
  · by_cases hu : u.val ρ = 0
    · have := hz.1 hu
      have : (Ld.den ρ).toNat ≤ 127 := (hd.2 (by omega)).1
      by_cases hl : (v.lu.den ρ).toNat ≤ 98
      · omega
      · have := (hv.lz.lt)
        unfold stepA at hs
        dsimp only at hs
        split at hs
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have := Nat.le_trans (UB_sound h v.lu) hc.1.2
          omega
        · cases hs
    · have a := (hz.2 hu).2.1
      have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (Nat.lt_of_le_of_lt a h2)
      omega

theorem views_sound (h : Holds ρ F) {d : P2} {Ld : T} {v : View} {n : Nat} (hd : Lz (Ld.den ρ).toNat (d.val ρ))
    (h0 : 0 < d.val ρ) (hn : n < 2 ^ 128) (hv : ViewOk ρ n (d.val ρ) v) : ∀ w ∈ views F d Ld v, ViewOk ρ n (d.val ρ) w := by
  intro w hw
  unfold views at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact hv
  · split at hw
    · rename_i u q hs
      split at hw
      · rename_i lu hl
        rw [List.mem_singleton] at hw; subst hw
        exact (step_view h hd h0 hn hv hs hl).1
      · cases hw
    · cases hw

/-! ## Endings -/

theorem val_lo {a : P2} (h : a.2.den ρ = 0) : a.val ρ = (a.1.den ρ).toNat := by unfold P2.val nat2; rw [h]; simp

theorem val_k0 (a : T) : P2.val ρ (a, .k 0) = (a.den ρ).toNat := val_lo rfl

theorem endings_sound (h : Holds ρ F) {d : P2} {Ld : T} {v : View} {n : Nat} (hd : Lz (Ld.den ρ).toNat (d.val ρ))
    (h0 : 0 < d.val ρ) (hn : n < 2 ^ 128) (hv : ViewOk ρ n (d.val ρ) v) :
    ∀ e ∈ endings F d Ld v, e.1.val ρ = n / d.val ρ ∧ e.2.val ρ = n % d.val ρ := by
  obtain ⟨r1, r2⟩ := rest_div h0 hv.inv
  have hq : n / d.val ρ < 2 ^ 128 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn
  have hu := v.u.lt (ρ := ρ)
  have hdl := d.lt (ρ := ρ)
  intro e he
  unfold endings at he
  simp only [List.mem_append] at he
  rcases he with ((he | he) | he) | he
  · -- 0 or 1
    split at he
    · rename_i hl
      rw [List.mem_singleton] at he; subst he
      have hl := of_decide_eq_true (lt2_sound h hl)
      rw [r1, r2, Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl]
      exact ⟨rfl, rfl⟩
    · rename_i hl
      have hl := of_decide_eq_false (lt2_sound h hl)
      split at he
      · rename_i hz
        rw [List.mem_singleton] at he; subst he
        obtain ⟨o1, o2⟩ := once hv.lz hd (ltu_zero h hz) (Nat.not_lt.mp hl) h0
        rw [add2_val h, sub2_val h, val_k0, r1, r2, o1, o2, show ((T.k 1).den ρ).toNat = 1 from rfl]
        rw [r1, o1] at hq
        exact ⟨Nat.mod_eq_of_lt hq, by omega⟩
      · cases he
    · cases he
  · -- 64 bits
    split at he
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [List.mem_singleton] at he; subst he
      have hz := of_decide_eq_true (isZero_sound h hc.1)
      have hl := Nat.le_trans hc.2 (LB_sound h v.lu)
      have hs : v.u.val ρ < 2 ^ 64 := Nat.lt_of_lt_of_le hv.lz.lt (Nat.pow_le_pow_right (by decide) (by omega))
      have hu2 : v.u.2.den ρ = 0 := by
        apply UInt64.toNat_inj.mp
        unfold P2.val nat2 at hs
        rw [show (0 : UInt64).toNat = 0 from rfl]; omega
      have ed := val_lo (ρ := ρ) hz
      have eu := val_lo (ρ := ρ) hu2
      have e1 : ((mkDiv v.u.1 d.1).den ρ).toNat = v.u.val ρ / d.val ρ := by rw [den_mkDiv, UInt64.toNat_div, ed, eu]
      have e2 : ((mkMod v.u.1 d.1).den ρ).toNat = v.u.val ρ % d.val ρ := by rw [den_mkMod, UInt64.toNat_mod, ed, eu]
      dsimp only
      rw [add2_val h, val_k0, val_k0, e1, e2, ← r1, ← r2]
      exact ⟨Nat.mod_eq_of_lt hq, rfl⟩
    · cases he
  · -- a divisor of 32 bits
    split at he
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [List.mem_singleton] at he; subst he
      have hz := of_decide_eq_true (isZero_sound h hc.1.2)
      have hl := Nat.lt_of_le_of_lt (UB_sound h d.1) hc.2
      have ed := val_lo (ρ := ρ) hz
      have eq0 := hv.first hc.1.1
      rw [eq0, Nat.zero_add] at r1
      rw [r1, r2]
      rw [ed] at h0 ⊢
      generalize hd0 : (d.1.den ρ).toNat = dn at *
      have ul := (v.u.1.den ρ).toNat_lt
      generalize hm : mkOr F (mkShl (mkMod v.u.2 d.1) (.k 32)) (mkShr F v.u.1 (.k 32)) = mid
      generalize hw : mkOr F (mkShl (mkMod mid d.1) (.k 32)) (mkLow32 F v.u.1) = low
      have join32 : ∀ {x y : UInt64}, x.toNat < 2 ^ 32 → y.toNat < 2 ^ 32 → (x <<< ((32 : UInt64) &&& 63) ||| y).toNat = x.toNat * 2 ^ 32 + y.toNat := by
        intro x y hx hy
        rw [UInt64.toNat_or, shl_toNat, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
          ← Nat.two_pow_add_eq_or_of_lt hy]
      have em : (mid.den ρ).toNat = (v.u.2.den ρ).toNat % dn * 2 ^ 32 + (v.u.1.den ρ).toNat / 2 ^ 32 := by
        have hr : ((v.u.2.den ρ) % (d.1.den ρ)).toNat < 2 ^ 32 := by
          rw [UInt64.toNat_mod, hd0]; exact Nat.lt_trans (Nat.mod_lt _ h0) hl
        have hs : (v.u.1.den ρ >>> ((32 : UInt64) &&& 63)).toNat = (v.u.1.den ρ).toNat / 2 ^ 32 := shr_toNat _ _
        rw [← hm, den_mkOr h, den_mkShl, den_mkShr h, den_mkMod]
        show ((_ <<< ((32 : UInt64) &&& 63)) ||| (_ >>> ((32 : UInt64) &&& 63))).toNat = _
        rw [join32 hr (by rw [hs]; omega), hs, UInt64.toNat_mod, hd0]
      have el : (low.den ρ).toNat = (mid.den ρ).toNat % dn * 2 ^ 32 + (v.u.1.den ρ).toNat % 2 ^ 32 := by
        have hr : ((mid.den ρ) % (d.1.den ρ)).toNat < 2 ^ 32 := by
          rw [UInt64.toNat_mod, hd0]; exact Nat.lt_trans (Nat.mod_lt _ h0) hl
        rw [← hw, den_mkOr h, den_mkShl, den_mkLow32 h, den_mkMod]
        show ((_ <<< ((32 : UInt64) &&& 63)) ||| _).toNat = _
        rw [join32 hr (by rw [low_toNat]; omega), low_toNat, UInt64.toNat_mod, hd0]
      obtain ⟨-, -, s3, s4, s5, s6⟩ := short_div h0 hl ul em el
      have q1 : ((mid.den ρ) / (d.1.den ρ)).toNat = (mid.den ρ).toNat / dn := by rw [UInt64.toNat_div, hd0]
      have q0 : ((low.den ρ) / (d.1.den ρ)).toNat = (low.den ρ).toNat / dn := by rw [UInt64.toNat_div, hd0]
      have evu : v.u.val ρ = (v.u.1.den ρ).toNat + 2 ^ 64 * (v.u.2.den ρ).toNat := rfl
      rw [evu, s5, s6]
      constructor
      · have hi : ((mid.den ρ) / (d.1.den ρ)) >>> ((32 : UInt64) &&& 63) = 0 := by
          apply UInt64.toNat_inj.mp
          rw [shr_toNat, q1, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.div_eq_of_lt s3]; rfl
        unfold P2.val nat2
        dsimp only
        rw [den_mkOr h, den_mkOr h, den_mkShl, den_mkShr h, den_mkDiv, den_mkDiv, den_mkDiv]
        show ((_ <<< ((32 : UInt64) &&& 63)) ||| _).toNat + 2 ^ 64 * ((_ >>> ((32 : UInt64) &&& 63)) ||| _).toNat = _
        rw [hi, UInt64.zero_or, join32 (by rw [q1]; exact s3) (by rw [q0]; exact s4), q1, q0, UInt64.toNat_div, hd0]
        omega
      · dsimp only
        rw [val_k0, den_mkMod, UInt64.toNat_mod, hd0]
    · cases he
  · -- one of two
    split at he
    rotate_left
    · cases he
    rename_i hc
    obtain ⟨c1, c2, c3⟩ := close_sound h hc
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := two_quotients hv.lz hd c1 c2 c3
    have eE : ((mkSub (.k 64) v.lu).den ρ).toNat = 64 - (v.lu.den ρ).toNat := by
      rw [den_mkSub]; exact sub_le_toNat rfl (by omega)
    generalize hQ : mkDiv (.app3 .shrLo v.u.1 v.u.2 (mkSub (.k 64) v.lu)) (.app3 .shrLo d.1 d.2 (mkSub (.k 64) v.lu)) = q at he
    have eQ : (q.den ρ).toNat = v.u.val ρ / 2 ^ (64 - (v.lu.den ρ).toNat) / (d.val ρ / 2 ^ (64 - (v.lu.den ρ).toNat)) := by
      rw [← hQ, den_mkDiv, UInt64.toNat_div]
      have a1 : ((T.app3 .shrLo v.u.1 v.u.2 (mkSub (.k 64) v.lu)).den ρ).toNat = v.u.val ρ / 2 ^ (64 - (v.lu.den ρ).toNat) := by
        have := shrLo_toNat (v.u.1.den ρ) (v.u.2.den ρ) ((mkSub (.k 64) v.lu).den ρ) (by omega)
        rw [eE] at this
        exact this.trans (Nat.mod_eq_of_lt t1)
      have a2 : ((T.app3 .shrLo d.1 d.2 (mkSub (.k 64) v.lu)).den ρ).toNat = d.val ρ / 2 ^ (64 - (v.lu.den ρ).toNat) := by
        have := shrLo_toNat (d.1.den ρ) (d.2.den ρ) ((mkSub (.k 64) v.lu).den ρ) (by omega)
        rw [eE] at this
        exact this.trans (Nat.mod_eq_of_lt t2)
      rw [a1, a2]
    rw [← eQ] at t4 t5 t6 t7
    have eT : (mul2 q d).val ρ = (q.den ρ).toNat * d.val ρ % 2 ^ 128 := by
      have := mul2_val (ρ := ρ) d q
      unfold P2.val mul2 at *
      simp only [den_mkMul, den_mkAdd, den_mkMulhi] at this ⊢
      rw [UInt64.mul_comm, UInt64.mul_comm (q.den ρ) (d.2.den ρ), Nat.mul_comm (q.den ρ).toNat (d.1.den ρ).toNat, this, Nat.mul_comm]
    -- the two answers
    have less : v.u.val ρ < (q.den ρ).toNat * d.val ρ →
        (add2 F v.q (mkAdd q (.k 0xFFFFFFFFFFFFFFFF), .k 0)).val ρ = n / d.val ρ ∧ (sub2 F (add2 F v.u d) (mul2 q d)).val ρ = n % d.val ρ := by
      intro hlt
      obtain ⟨g1, g2, g3⟩ := t7 hlt
      have e1 : ((mkAdd q (.k 0xFFFFFFFFFFFFFFFF)).den ρ).toNat = (q.den ρ).toNat - 1 := by
        rw [den_mkAdd, UInt64.toNat_add]
        show ((q.den ρ).toNat + 18446744073709551615) % 2 ^ 64 = _
        omega
      have hn' : v.q.val ρ + ((q.den ρ).toNat - 1) = n / d.val ρ := by rw [r1, g2]
      rw [add2_val h, val_k0, e1, sub2_val h, add2_val h, eT, hn', r2, g3]
      refine ⟨Nat.mod_eq_of_lt hq, ?_⟩
      generalize (q.den ρ).toNat * d.val ρ = x at *
      generalize d.val ρ = y at *
      generalize v.u.val ρ = z at *
      omega
    have more : (q.den ρ).toNat * d.val ρ ≤ v.u.val ρ →
        (add2 F v.q (q, .k 0)).val ρ = n / d.val ρ ∧ (sub2 F v.u (mul2 q d)).val ρ = n % d.val ρ := by
      intro hle
      obtain ⟨g2, g3⟩ := t6 hle
      have hn' : v.q.val ρ + (q.den ρ).toNat = n / d.val ρ := by rw [r1, g2]
      rw [add2_val h, val_k0, sub2_val h, eT, hn', r2, g3]
      refine ⟨Nat.mod_eq_of_lt hq, ?_⟩
      generalize (q.den ρ).toNat * d.val ρ = x at *
      generalize v.u.val ρ = z at *
      omega
    -- the product's words beyond 128 bits
    have wide : (q.den ρ).toNat * d.val ρ = (mul2 q d).val ρ + 2 ^ 128 *
        (highW ((q.den ρ).toNat * (d.2.den ρ).toNat) + bit (decide ((mul2 q d).2.den ρ < (mkMulhi q d.1).den ρ))).toNat := by
      have lim : (q.den ρ).toNat * d.val ρ < 2 ^ 129 := by omega
      unfold P2.val nat2 at lim ⊢
      unfold mul2
      simp only [den_mkMul, den_mkAdd, den_mkMulhi, UInt64.toNat_add, UInt64.toNat_mul, highW_toNat, bit_toNat, UInt64.lt_iff_toNat_lt, decide_eq_true_eq]
      rw [Nat.mul_add, show (q.den ρ).toNat * (2 ^ 64 * (d.2.den ρ).toNat) = 2 ^ 64 * ((q.den ρ).toNat * (d.2.den ρ).toNat) by ac_rfl] at lim ⊢
      have bx : (q.den ρ).toNat * (d.1.den ρ).toNat < 2 ^ 32 * 2 ^ 64 := Nat.mul_lt_mul'' t4 (UInt64.toNat_lt _)
      have by' : (q.den ρ).toNat * (d.2.den ρ).toNat < 2 ^ 32 * 2 ^ 64 := Nat.mul_lt_mul'' t4 (UInt64.toNat_lt _)
      clear eQ less more eT t5 t6 t7 r1 r2
      generalize (q.den ρ).toNat * (d.1.den ρ).toNat = x at *
      generalize (q.den ρ).toNat * (d.2.den ρ).toNat = y at *
      split <;> omega
    have eover : (mkEqz F (beyond F q d)).den ρ =
        bit (decide (highW ((q.den ρ).toNat * (d.2.den ρ).toNat) + bit (decide ((mul2 q d).2.den ρ < (mkMulhi q d.1).den ρ)) = 0)) := by
      rw [den_mkEqz h, beyond, den_mkAdd, den_mkMulhi q d.2, den_mkLtu h]
    unfold pick at he
    dsimp only at he
    split at he
    · rename_i hov
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hov
      rw [List.mem_singleton] at he; subst he
      apply less
      rw [hov.2] at eover
      have hne : ¬ (highW ((q.den ρ).toNat * (d.2.den ρ).toNat) + bit (decide ((mul2 q d).2.den ρ < (mkMulhi q d.1).den ρ)) = 0) := by
        intro hh; rw [decide_eq_true hh] at eover; exact absurd eover (by decide : (0 : UInt64) ≠ 1)
      have : (highW ((q.den ρ).toNat * (d.2.den ρ).toNat) + bit (decide ((mul2 q d).2.den ρ < (mkMulhi q d.1).den ρ))).toNat ≠ 0 :=
        fun hh => hne (UInt64.toNat_inj.mp hh)
      omega
    · split at he
      rotate_left
      · cases he
      rename_i hov
      have fits : (q.den ρ).toNat * d.val ρ < 2 ^ 128 := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hov
        rcases hov with hov | hov
        · rcases hv.later hov with hh | hh
          · omega
          · have := hh _ hd; omega
        · rw [hov] at eover
          have hz : highW ((q.den ρ).toNat * (d.2.den ρ).toNat) + bit (decide ((mul2 q d).2.den ρ < (mkMulhi q d.1).den ρ)) = 0 := by
            apply Decidable.byContradiction
            intro hh; rw [decide_eq_false hh] at eover; exact absurd eover (by decide : (1 : UInt64) ≠ 0)
          rw [hz, show (0 : UInt64).toNat = 0 from rfl] at wide
          have := (mul2 q d).lt (ρ := ρ)
          omega
      rw [Nat.mod_eq_of_lt fits] at eT
      split at he
      · rename_i hl
        rw [List.mem_singleton] at he; subst he
        have hl := of_decide_eq_true (lt2_sound h hl)
        exact less (by rw [← eT]; exact hl)
      · rename_i hl
        rw [List.mem_singleton] at he; subst he
        have hl := of_decide_eq_false (lt2_sound h hl)
        exact more (by rw [← eT]; exact Nat.not_lt.mp hl)
      · cases he

end Trjitt.Decompile.Udiv128
