import Trjitt.Emit.ConstDiv

/-!
# Every constant divisor other than zero has a multiplier

`chooseUdiv64Magic` and `chooseUdiv32Magic` check the multiplier they compute, so they are sound by construction.
`chooseUdiv64Magic_isSome` and `chooseUdiv32Magic_isSome`: the check never fails for a divisor other than zero.
-/

namespace Trjitt.Emit.ConstDiv

/-- The multiple of `d` that rounding up reaches lies less than `d` above `p`. -/
theorem ceil_mul {p d : Nat} (hd : 0 < d) : p ≤ d * ((p + d - 1) / d) ∧ d * ((p + d - 1) / d) < p + d := by
  have h1 := Nat.div_add_mod (p + d - 1) d
  have h2 := Nat.mod_lt (p + d - 1) hd
  omega

/-- An excess of at most `s` is small enough, because `(W - 1) * s < W * s`. -/
theorem excess_ok {W s e : Nat} (hW : 0 < W) (hs : 0 < s) (he : e ≤ s) : (W - 1) * e < W * s := by
  have h1 : (W - 1) * e ≤ (W - 1) * s := Nat.mul_le_mul_left _ he
  have h2 : W * s = (W - 1) * s + s := by
    obtain ⟨k, rfl⟩ : ∃ k, W = k + 1 := ⟨W - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
  omega

/-- **A 64-bit divisor other than zero has a multiplier.** -/
theorem chooseUdiv64Magic_isSome {d : UInt64} (h : d ≠ 0) : (chooseUdiv64Magic d).isSome = true := by
  have hd : d.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
  have hlt : d.toNat < 2 ^ 64 := d.toBitVec.isLt
  unfold chooseUdiv64Magic
  dsimp only
  generalize d.toNat = n at hd hlt
  have lo : 2 ^ n.log2 ≤ n := Nat.log2_self_le hd
  have hi : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  generalize n.log2 = k at lo hi
  have hk : k < 64 := (Nat.pow_lt_pow_iff_right (by decide)).mp (Nat.lt_of_le_of_lt lo hlt)
  split
  · rename_i e; exact absurd (beq_iff_eq.mp e) hd
  split
  · rfl
  split
  · rfl
  rename_i h1 h2
  have h1 : n ≠ 1 := fun e => h1 (beq_iff_eq.mpr e)
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with e | e
    · subst e; simp only [Nat.zero_add, Nat.pow_one] at hi; omega
    · exact e
  have hne : n ≠ 2 ^ k := fun e => h2 (by rw [beq_iff_eq.mpr e, decide_eq_true ⟨hk1, hk⟩]; rfl)
  split
  · rfl
  · have ok : checkUdiv64MagicAdd n ((2 ^ (64 + (k + 1)) + n - 1) / n - 2 ^ 64) (k + 1) = true := by
      obtain ⟨c1, c2⟩ := ceil_mul (p := 2 ^ (64 + (k + 1))) (Nat.pos_of_ne_zero hd)
      generalize (2 ^ (64 + (k + 1)) + n - 1) / n = m at c1 c2
      have e : 2 ^ (64 + (k + 1)) = 2 ^ 64 * 2 ^ (k + 1) := Nat.pow_add ..
      have e' : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ ..
      have hp : 0 < 2 ^ k := Nat.two_pow_pos k
      -- the multiplier has 65 bits
      have m1 : 2 ^ 64 ≤ m := by
        refine Nat.le_of_not_lt fun hm => ?_
        have : n * m ≤ n * 2 ^ 64 := Nat.mul_le_mul_left n (Nat.le_of_lt hm)
        have : n * 2 ^ 64 < 2 ^ (k + 1) * 2 ^ 64 := Nat.mul_lt_mul_of_pos_right hi (by decide)
        rw [e, Nat.mul_comm (2 ^ 64)] at c1
        omega
      have m2 : m < 2 ^ 64 + 2 ^ 64 := by
        refine Nat.lt_of_not_le fun hm => ?_
        have a1 : n * (2 ^ 64 + 2 ^ 64) ≤ n * m := Nat.mul_le_mul_left n hm
        have a2 : (2 ^ k + 1) * (2 ^ 64 + 2 ^ 64) ≤ n * (2 ^ 64 + 2 ^ 64) := Nat.mul_le_mul_right _ (by omega)
        rw [e, e'] at c2
        omega
      unfold checkUdiv64MagicAdd
      rw [Nat.add_sub_cancel' m1]
      refine decide_eq_true ⟨Nat.pos_of_ne_zero hd, by omega, by omega, by omega, c1, ?_⟩
      rw [e] at c1 c2 ⊢
      exact excess_ok (by decide) (Nat.two_pow_pos _) (by omega)
    rw [ok]; rfl

/-- **A 32-bit divisor other than zero has a multiplier.** -/
theorem chooseUdiv32Magic_isSome {d : UInt32} (h : d ≠ 0) : (chooseUdiv32Magic d).isSome = true := by
  have hd : d.toNat ≠ 0 := fun e => h (UInt32.toNat_inj.mp e)
  have hlt : d.toNat < 2 ^ 32 := d.toBitVec.isLt
  unfold chooseUdiv32Magic
  dsimp only
  generalize d.toNat = n at hd hlt
  split
  · rename_i e; exact absurd (beq_iff_eq.mp e) hd
  split
  · rfl
  split
  · rfl
  rename_i h1 _
  have h1 : n ≠ 1 := fun e => h1 (beq_iff_eq.mpr e)
  have ok : checkUdiv32Magic n ((2 ^ 64 + n - 1) / n) = true := by
    obtain ⟨c1, c2⟩ := ceil_mul (p := 2 ^ 64) (Nat.pos_of_ne_zero hd)
    generalize (2 ^ 64 + n - 1) / n = m at c1 c2
    have hm : m < 2 ^ 64 := by
      refine Nat.lt_of_not_le fun hm => ?_
      have a1 : n * 2 ^ 64 ≤ n * m := Nat.mul_le_mul_left n hm
      have a2 : 2 * 2 ^ 64 ≤ n * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
      omega
    unfold checkUdiv32Magic
    refine decide_eq_true ⟨Nat.pos_of_ne_zero hd, hlt, hm, c1, ?_⟩
    have := excess_ok (W := 2 ^ 32) (s := 2 ^ 32) (e := n * m - 2 ^ 64) (by decide) (by decide) (by omega)
    rwa [show (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 by decide] at this
  rw [ok]; rfl

#trjitt_verify_axioms chooseUdiv64Magic_isSome
#trjitt_verify_axioms chooseUdiv32Magic_isSome

end Trjitt.Emit.ConstDiv
