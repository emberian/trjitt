/-!
# 256-bit arithmetic on four 64-bit limbs

A 256-bit word of the EVM is held on the 64-bit machine as four `UInt64`
limbs, least significant first; `val4` is the number they denote. This module
proves what the limb-by-limb code of `Trjitt.Compile.Weth.wethTransfer`
computes: the borrow that leaves the top limb of a subtraction is zero
exactly when the minuend is at least the subtrahend, the four difference
limbs then denote the difference, and the four sum limbs of an addition
denote the sum modulo `2^256`.

The borrow and carry expressions are the ones the program text contains
(`borrowOut`, `carryOut`), so the statements apply to it by unfolding.
-/

namespace Trjitt.Compile

set_option autoImplicit false

/-- The number four limbs denote, least significant first. -/
def val4 (x0 x1 x2 x3 : UInt64) : Nat :=
  x0.toNat + 2 ^ 64 * x1.toNat + 2 ^ 128 * x2.toNat + 2 ^ 192 * x3.toNat

theorem val4_lt (x0 x1 x2 x3 : UInt64) : val4 x0 x1 x2 x3 < 2 ^ 256 := by
  have h0 := x0.toNat_lt; have h1 := x1.toNat_lt; have h2 := x2.toNat_lt; have h3 := x3.toNat_lt
  unfold val4; omega

/-- The borrow out of the lowest limb of `a - w`. -/
def borrow0 (a w : UInt64) : UInt64 := if a < w then 1 else 0

/-- The borrow out of a limb of `a - w` that receives the borrow `bin`. -/
def borrowOut (a w bin : UInt64) : UInt64 :=
  (if a < w then 1 else 0) ||| (if a - w < bin then 1 else 0)

/-- The carry out of the lowest limb of `y + z`. -/
def carry0 (y z : UInt64) : UInt64 := if y + z < y then 1 else 0

/-- The carry out of a limb of `y + z` that receives the carry `cin`. -/
def carryOut (y z cin : UInt64) : UInt64 :=
  (if y + z < y then 1 else 0) ||| (if y + z + cin < y + z then 1 else 0)

private theorem or01 (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then (1 : UInt64) else 0) ||| (if q then 1 else 0)).toNat =
      if p ∨ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem borrow0_spec (a w : UInt64) :
    (borrow0 a w).toNat ≤ 1 ∧
      a.toNat + 2 ^ 64 * (borrow0 a w).toNat = w.toNat + (a - w).toNat := by
  have ha := a.toNat_lt; have hw := w.toNat_lt
  unfold borrow0
  by_cases h : a < w
  · have h' := UInt64.lt_iff_toNat_lt.1 h
    simp only [h, ↓reduceIte, UInt64.toNat_sub]
    refine ⟨by decide, ?_⟩
    have : (1 : UInt64).toNat = 1 := rfl
    omega
  · have h' : w.toNat ≤ a.toNat := Nat.le_of_not_lt (fun x => h (UInt64.lt_iff_toNat_lt.2 x))
    simp only [h, ↓reduceIte, UInt64.toNat_sub]
    refine ⟨by decide, ?_⟩
    have : (0 : UInt64).toNat = 0 := rfl
    omega

/-- One limb of a subtraction with borrow: `a + 2^64 * bout = w + bin + d`. -/
theorem borrowOut_spec (a w bin : UInt64) (hbin : bin.toNat ≤ 1) :
    (borrowOut a w bin).toNat ≤ 1 ∧
      a.toNat + 2 ^ 64 * (borrowOut a w bin).toNat = w.toNat + bin.toNat + (a - w - bin).toNat := by
  have ha := a.toNat_lt; have hw := w.toNat_lt
  unfold borrowOut
  rw [or01]
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub]
  by_cases h1 : a.toNat < w.toNat <;>
    by_cases h2 : (2 ^ 64 - w.toNat + a.toNat) % 2 ^ 64 < bin.toNat <;>
    simp only [h1, h2, or_self, or_true, true_or, ↓reduceIte] <;>
    refine ⟨by omega, ?_⟩ <;> omega

theorem carry0_spec (y z : UInt64) :
    (carry0 y z).toNat ≤ 1 ∧
      y.toNat + z.toNat = (y + z).toNat + 2 ^ 64 * (carry0 y z).toNat := by
  have hy := y.toNat_lt; have hz := z.toNat_lt
  unfold carry0
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  by_cases h : (y.toNat + z.toNat) % 2 ^ 64 < y.toNat <;> simp only [h, ↓reduceIte]
  · have : (1 : UInt64).toNat = 1 := rfl
    refine ⟨by omega, ?_⟩; omega
  · have : (0 : UInt64).toNat = 0 := rfl
    refine ⟨by omega, ?_⟩; omega

/-- One limb of an addition with carry: `y + z + cin = s + 2^64 * cout`. -/
theorem carryOut_spec (y z cin : UInt64) (hcin : cin.toNat ≤ 1) :
    (carryOut y z cin).toNat ≤ 1 ∧
      y.toNat + z.toNat + cin.toNat = (y + z + cin).toNat + 2 ^ 64 * (carryOut y z cin).toNat := by
  have hy := y.toNat_lt; have hz := z.toNat_lt
  unfold carryOut
  rw [or01]
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  by_cases h1 : (y.toNat + z.toNat) % 2 ^ 64 < y.toNat <;>
    by_cases h2 : ((y.toNat + z.toNat) % 2 ^ 64 + cin.toNat) % 2 ^ 64 < (y.toNat + z.toNat) % 2 ^ 64 <;>
    simp only [h1, h2, or_self, or_true, true_or, ↓reduceIte] <;>
    refine ⟨by omega, ?_⟩ <;> omega

/-- The subtraction identity over all four limbs:
    `val4 a + 2^256 * borrow = val4 w + val4 d`. -/
theorem sub4_identity (a0 a1 a2 a3 w0 w1 w2 w3 : UInt64) :
    let b0 := borrow0 a0 w0
    let b1 := borrowOut a1 w1 b0
    let b2 := borrowOut a2 w2 b1
    let b3 := borrowOut a3 w3 b2
    b3.toNat ≤ 1 ∧
    val4 a0 a1 a2 a3 + 2 ^ 256 * b3.toNat =
      val4 w0 w1 w2 w3 + val4 (a0 - w0) (a1 - w1 - b0) (a2 - w2 - b1) (a3 - w3 - b2) := by
  intro b0 b1 b2 b3
  have s0 : b0.toNat ≤ 1 ∧ a0.toNat + 2 ^ 64 * b0.toNat = w0.toNat + (a0 - w0).toNat :=
    borrow0_spec a0 w0
  have s1 : b1.toNat ≤ 1 ∧
      a1.toNat + 2 ^ 64 * b1.toNat = w1.toNat + b0.toNat + (a1 - w1 - b0).toNat :=
    borrowOut_spec a1 w1 b0 s0.1
  have s2 : b2.toNat ≤ 1 ∧
      a2.toNat + 2 ^ 64 * b2.toNat = w2.toNat + b1.toNat + (a2 - w2 - b1).toNat :=
    borrowOut_spec a2 w2 b1 s1.1
  have s3 : b3.toNat ≤ 1 ∧
      a3.toNat + 2 ^ 64 * b3.toNat = w3.toNat + b2.toNat + (a3 - w3 - b2).toNat :=
    borrowOut_spec a3 w3 b2 s2.1
  obtain ⟨hb0, e0⟩ := s0
  obtain ⟨hb1, e1⟩ := s1
  obtain ⟨hb2, e2⟩ := s2
  obtain ⟨hb3, e3⟩ := s3
  refine ⟨hb3, ?_⟩
  unfold val4
  omega

/-- The top borrow is zero exactly when the minuend is at least the subtrahend. -/
theorem sub4_borrow_eq_zero_iff (a0 a1 a2 a3 w0 w1 w2 w3 : UInt64) :
    borrowOut a3 w3 (borrowOut a2 w2 (borrowOut a1 w1 (borrow0 a0 w0))) = 0 ↔
      val4 w0 w1 w2 w3 ≤ val4 a0 a1 a2 a3 := by
  obtain ⟨hb, e⟩ := sub4_identity a0 a1 a2 a3 w0 w1 w2 w3
  have hd := val4_lt (a0 - w0) (a1 - w1 - borrow0 a0 w0)
    (a2 - w2 - borrowOut a1 w1 (borrow0 a0 w0))
    (a3 - w3 - borrowOut a2 w2 (borrowOut a1 w1 (borrow0 a0 w0)))
  have ha := val4_lt a0 a1 a2 a3
  have hw := val4_lt w0 w1 w2 w3
  rw [← UInt64.toNat_inj]
  have : (0 : UInt64).toNat = 0 := rfl
  constructor
  · intro h; rw [this] at h; rw [h] at e; omega
  · intro h; rw [this]; omega

/-- With no borrow out of the top limb the difference limbs denote the difference. -/
theorem sub4_val (a0 a1 a2 a3 w0 w1 w2 w3 : UInt64)
    (h : val4 w0 w1 w2 w3 ≤ val4 a0 a1 a2 a3) :
    val4 (a0 - w0) (a1 - w1 - borrow0 a0 w0)
        (a2 - w2 - borrowOut a1 w1 (borrow0 a0 w0))
        (a3 - w3 - borrowOut a2 w2 (borrowOut a1 w1 (borrow0 a0 w0))) =
      val4 a0 a1 a2 a3 - val4 w0 w1 w2 w3 := by
  obtain ⟨hb, e⟩ := sub4_identity a0 a1 a2 a3 w0 w1 w2 w3
  have hz := (sub4_borrow_eq_zero_iff a0 a1 a2 a3 w0 w1 w2 w3).2 h
  rw [hz] at e
  have : (0 : UInt64).toNat = 0 := rfl
  omega

/-- The sum limbs denote the sum modulo `2^256` (the carry out of the top limb is dropped). -/
theorem add4_val (y0 y1 y2 y3 z0 z1 z2 z3 : UInt64) :
    let c0 := carry0 y0 z0
    let c1 := carryOut y1 z1 c0
    let c2 := carryOut y2 z2 c1
    val4 (y0 + z0) (y1 + z1 + c0) (y2 + z2 + c1) (y3 + z3 + c2) =
      (val4 y0 y1 y2 y3 + val4 z0 z1 z2 z3) % 2 ^ 256 := by
  intro c0 c1 c2
  have s0 : c0.toNat ≤ 1 ∧ y0.toNat + z0.toNat = (y0 + z0).toNat + 2 ^ 64 * c0.toNat :=
    carry0_spec y0 z0
  have s1 : c1.toNat ≤ 1 ∧
      y1.toNat + z1.toNat + c0.toNat = (y1 + z1 + c0).toNat + 2 ^ 64 * c1.toNat :=
    carryOut_spec y1 z1 c0 s0.1
  have s2 : c2.toNat ≤ 1 ∧
      y2.toNat + z2.toNat + c1.toNat = (y2 + z2 + c1).toNat + 2 ^ 64 * c2.toNat :=
    carryOut_spec y2 z2 c1 s1.1
  obtain ⟨hc0, e0⟩ := s0
  obtain ⟨hc1, e1⟩ := s1
  obtain ⟨hc2, e2⟩ := s2
  have h3 : (y3 + z3 + c2).toNat = (y3.toNat + z3.toNat + c2.toNat) % 2 ^ 64 := by
    simp only [UInt64.toNat_add]; omega
  have hlt := val4_lt (y0 + z0) (y1 + z1 + c0) (y2 + z2 + c1) (y3 + z3 + c2)
  unfold val4 at hlt ⊢
  omega

end Trjitt.Compile
