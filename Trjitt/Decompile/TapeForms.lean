-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeSym

/-!
# The formulas that code computes operations with

Comparisons without a jump, sums of 128 bits, and the difference of the first bytes that differ, are several instructions each.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert

theorem bit_ne (b : Bool) : (bit b != 0) = b := by cases b <;> rfl
theorem bit_word (b : Bool) : bit b = if b then 1 else 0 := by cases b <;> rfl

/-- The top bit of a word. -/
def top (x : UInt64) : Bool := decide (2 ^ 63 ≤ x.toNat)

theorem top_shift (x : UInt64) : (x >>> (63 &&& 63) : UInt64) = bit (top x) := by
  apply UInt64.toNat.inj
  have h := x.toNat_lt
  rw [UInt64.toNat_shiftRight, show ((63 &&& 63 : UInt64).toNat % 64) = 63 from rfl, Nat.shiftRight_eq_div_pow, bit_word]
  unfold top
  by_cases g : 2 ^ 63 ≤ x.toNat
  · rw [decide_eq_true g]; show _ = 1; omega
  · rw [decide_eq_false g]; show _ = 0; omega

theorem top_msb (x : UInt64) : top x = x.toBitVec.msb := by
  rw [BitVec.msb_eq_decide]; rfl

theorem top_xor (x y : UInt64) : top (x ^^^ y) = (top x ^^ top y) := by simp only [top_msb, UInt64.toBitVec_xor, BitVec.msb_xor]
theorem top_and (x y : UInt64) : top (x &&& y) = (top x && top y) := by simp only [top_msb, UInt64.toBitVec_and, BitVec.msb_and]
theorem top_or (x y : UInt64) : top (x ||| y) = (top x || top y) := by simp only [top_msb, UInt64.toBitVec_or, BitVec.msb_or]

theorem sub_nat (a b : UInt64) : (a - b).toNat = (a.toNat + (2 ^ 64 - b.toNat)) % 2 ^ 64 := by
  rw [UInt64.toNat_sub]; congr 1; omega

theorem bne_dec (x y : UInt64) : (x != y) = decide (x.toNat ≠ y.toNat) := by
  by_cases h : x = y
  · subst h; simp
  · have g : x.toNat ≠ y.toNat := fun e => h (UInt64.toNat.inj e)
    rw [bne_iff_ne.mpr h, decide_eq_true g]

theorem neZero_val (x : UInt64) : ((x ||| (0 - x)) >>> (63 &&& 63) : UInt64) = bit (x != 0) := by
  rw [top_shift, top_or]
  congr 1
  have h := x.toNat_lt
  have h0 : (0 - x).toNat = (2 ^ 64 - x.toNat) % 2 ^ 64 := by rw [sub_nat]; simp
  rw [bne_dec]
  unfold top
  rw [← Bool.decide_or, decide_eq_decide, h0]
  show _ ↔ x.toNat ≠ 0
  omega

theorem lt_top (a b : UInt64) : decide (a < b) = ((top (a - b)) ^^ ((top a ^^ top b) && (top (a - b) ^^ top b))) := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hs := sub_nat a b
  rw [show decide (a < b) = decide (a.toNat < b.toNat) from decide_eq_decide.mpr UInt64.lt_iff_toNat_lt]
  unfold top
  by_cases h1 : 2 ^ 63 ≤ a.toNat <;> by_cases h2 : 2 ^ 63 ≤ b.toNat <;> by_cases h3 : a.toNat < b.toNat <;> by_cases h4 : 2 ^ 63 ≤ (a - b).toNat <;>
    simp only [h1, h2, h3, h4, decide_true, decide_false, Bool.xor_self, Bool.xor_true, Bool.xor_false, Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.and_self, Bool.true_and, Bool.false_and] <;> omega

theorem ltu_val (a b : UInt64) : (((a - b) ^^^ ((a ^^^ b) &&& ((a - b) ^^^ b))) >>> (63 &&& 63) : UInt64) = bit (a < b) := by
  rw [top_shift, top_xor, top_and, top_xor, top_xor, ← lt_top]

theorem lts_val (a b : UInt64) : (((a - b) ^^^ ((a ^^^ b) &&& ((a - b) ^^^ a))) >>> (63 &&& 63) : UInt64) = bit (evalJcc64 .slt a b) := by
  rw [top_shift, top_xor, top_and, top_xor, top_xor]
  congr 1
  have h : evalJcc64 .slt a b = a.toBitVec.slt b.toBitVec := rfl
  rw [h, BitVec.slt_eq_ult, ← top_msb, ← top_msb, show a.toBitVec.ult b.toBitVec = decide (a < b) from rfl, lt_top]
  cases top a <;> cases top b <;> cases top (a - b) <;> rfl

theorem flip_val (b : Bool) : (bit b ^^^ 1 : UInt64) = bit (!b) := by cases b <;> rfl

theorem xor_ne (p q : UInt64) : ((p ^^^ q : UInt64) != 0) = (p != q) := by
  by_cases h : p = q
  · subst h; simp
  · rw [bne_iff_ne.mpr h, bne_iff_ne]
    exact fun e => h (UInt64.xor_eq_zero_iff.mp e)


section
variable {M : Mem} {T : Nat → UInt64}

theorem neZero_eval (x : Sx) : (neZero x).eval M T = bit (x.eval M T != 0) := neZero_val _

theorem flip_eval {x : Sx} {b : Bool} (h : x.eval M T = bit b) : (flip x).eval M T = bit (!b) := by
  show (x.eval M T ^^^ 1 : UInt64) = _
  rw [h, flip_val]

theorem boolOf_sound {op : BinOp} {a b x : Sx} (h : boolOf op a b = some x) : x.eval M T = op.eval (a.eval M T) (b.eval M T) := by
  have hd : ((if b = .lit 0 then a else bin' .xor a b : Sx).eval M T != 0) = (a.eval M T != b.eval M T) := by
    split
    · rename_i e; subst e; rfl
    · show ((a.eval M T ^^^ b.eval M T : UInt64) != 0) = _
      exact xor_ne _ _
  cases op <;> simp only [boolOf, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · rw [flip_eval (neZero_eval _), hd]; simp only [BinOp.eval, bne, Bool.not_not]
  · rw [neZero_eval, hd]; rfl
  · exact ltu_val _ _
  · rw [flip_eval (b := decide (b.eval M T < a.eval M T)) (ltu_val _ _)]
    simp only [BinOp.eval]
    congr 1
    generalize a.eval M T = p; generalize b.eval M T = q
    simp only [← decide_not, UInt64.not_lt]
  · exact lts_val _ _
  · rw [flip_eval (b := evalJcc64 .slt (b.eval M T) (a.eval M T)) (lts_val _ _)]
    simp only [BinOp.eval, evalJcc64]
    congr 1
    simp only [← decide_not, Int64.not_lt]
  · rw [neZero_eval]; rfl

/-! ## Sums of 128 bits -/

theorem low32_eval (x : Sx) : ((low32 x).eval M T).toNat = (x.eval M T).toNat % 2 ^ 32 := by
  have : (low32 x).eval M T = (x.eval M T).toUInt32.toUInt64 := rfl
  rw [this]; simp

theorem high32_eval (x : Sx) : ((bin' .rsh x (.lit 32)).eval M T).toNat = (x.eval M T).toNat / 2 ^ 32 := by
  have : (bin' .rsh x (.lit 32)).eval M T = x.eval M T >>> (32 &&& 63) := rfl
  rw [this, UInt64.toNat_shiftRight, show ((32 &&& 63 : UInt64).toNat % 64) = 32 from rfl, Nat.shiftRight_eq_div_pow]

theorem add_eval (x y : Sx) : (bin' .add x y).eval M T = x.eval M T + y.eval M T := rfl

variable {D : Dag} (hc : ∀ k, k < D.nc → T k = D.consts.getD k 0)

include hc in
theorem halves_eval : ∀ (l : List Nat), l.length < 2 ^ 20 →
    ((halves D l).1.eval M T).toNat ≤ l.length * 2 ^ 32 ∧ ((halves D l).2.eval M T).toNat ≤ l.length * 2 ^ 32 ∧
      total T l = ((halves D l).1.eval M T).toNat + 2 ^ 32 * ((halves D l).2.eval M T).toNat
  | [], _ => ⟨by simp [halves, Sx.eval], by simp [halves, Sx.eval], by simp [halves, Sx.eval, total]⟩
  | a :: l, h => by
    have hl : l.length + 1 < 2 ^ 20 := by simpa using h
    obtain ⟨h1, h2, h3⟩ := halves_eval l (by omega)
    have hx : (if a < D.nc then Sx.lit (D.consts.getD a 0) else Sx.v a).eval M T = T a := by
      split
      · rename_i e; exact (hc a e).symm
      · rfl
    have ht := (T a).toNat_lt
    simp only [halves, total, add_eval, UInt64.toNat_add, low32_eval, high32_eval, hx, h3, List.length_cons]
    generalize ((halves D l).1.eval M T).toNat = p at *
    generalize ((halves D l).2.eval M T).toNat = q at *
    generalize (T a).toNat = t at *
    have hn : l.length * 2 ^ 32 ≤ 2 ^ 20 * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
    omega

theorem eq_zero_or (x y : UInt64) : ((x ||| y) != 0) = (x != 0 || y != 0) := by
  by_cases h : x = 0
  · subst h; simp
  · have : (x ||| y) ≠ 0 := fun e => h (UInt64.toNat.inj (by
      have e' := congrArg UInt64.toNat e
      rw [UInt64.toNat_or] at e'
      have := Nat.left_le_or (n := x.toNat) (m := y.toNat)
      have z : (0 : UInt64).toNat = 0 := rfl
      omega))
    rw [bne_iff_ne.mpr h, bne_iff_ne.mpr this]; rfl

include hc in
theorem sameSum_eval {A B : List Nat} (hA : A.length < 2 ^ 20) (hB : B.length < 2 ^ 20) : (sameSum D A B).eval M T = bit (total T A == total T B) := by
  obtain ⟨a1, a2, a3⟩ := halves_eval (M := M) hc A hA
  obtain ⟨b1, b2, b3⟩ := halves_eval (M := M) hc B hB
  unfold sameSum
  dsimp only
  rw [flip_eval (neZero_eval _)]
  congr 1
  have e : ∀ x y : Sx, (bin' .or x y).eval M T = x.eval M T ||| y.eval M T := fun _ _ => rfl
  have e2 : ∀ x y : Sx, (bin' .xor x y).eval M T = x.eval M T ^^^ y.eval M T := fun _ _ => rfl
  rw [e, eq_zero_or, e2, e2, xor_ne, xor_ne, bne_dec, bne_dec, low32_eval, low32_eval, add_eval, add_eval, UInt64.toNat_add, UInt64.toNat_add, high32_eval, high32_eval, a3, b3]
  have hn : A.length * 2 ^ 32 ≤ 2 ^ 20 * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
  have hm : B.length * 2 ^ 32 ≤ 2 ^ 20 * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
  generalize ((halves D A).1.eval M T).toNat = p at *
  generalize ((halves D A).2.eval M T).toNat = q at *
  generalize ((halves D B).1.eval M T).toNat = u at *
  generalize ((halves D B).2.eval M T).toNat = v at *
  by_cases h : p + 2 ^ 32 * q = u + 2 ^ 32 * v
  · rw [beq_iff_eq.mpr h, decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
  · rw [beq_eq_false_iff_ne.mpr h, ← Bool.decide_or, decide_eq_true (by omega)]; rfl

/-! ## The first bytes that differ -/

theorem byteOf_xor (x y : UInt64) {i : Nat} (hi : i < 8) : byteOf (x ^^^ y) i = byteOf x i ^^^ byteOf y i := by
  apply byte_ext
  intro k hk
  rw [UInt8.toBitVec_xor, BitVec.getLsbD_xor, byteOf_bit _ hi, byteOf_bit _ hi, byteOf_bit _ hi, UInt64.toBitVec_xor, BitVec.getLsbD_xor]
  simp [hk]

theorem byte_xor_zero (a b : UInt8) : a ^^^ b = 0 ↔ a = b := UInt8.xor_eq_zero_iff

/-- `n = 8 m`: the first `m` bytes agree. -/
def agree (m : Nat) (a b : UInt64) : Prop := ∀ i, i < m → byteOf a i = byteOf b i
instance {m : Nat} {a b : UInt64} : Decidable (agree m a b) := inferInstanceAs (Decidable (∀ i, i < m → _))

theorem low_zero {m : Nat} (hm : 0 < m ∧ m < 8) (a b : UInt64) : ((a ^^^ b) <<< (8 * (8 - m)).toUInt64 = 0) ↔ agree m a b := by
  constructor
  · intro h i hi
    have := congrArg (fun x => byteOf x (i + (8 - m))) h
    rw [byteOf_shl _ (by omega) (by omega), ite_eq_right (by omega), byteOf_zero, Nat.add_sub_cancel, byteOf_xor _ _ (by omega)] at this
    exact (byte_xor_zero _ _).mp this
  · intro h
    apply word_ext
    intro i hi
    rw [byteOf_shl _ (by omega) hi, byteOf_zero]
    split
    · rfl
    · rw [byteOf_xor _ _ (by omega)]; exact (byte_xor_zero _ _).mpr (h _ (by omega))

/-- Bytes that agree may go. -/
theorem cmp8_shift {m : Nat} (hm : m = 1 ∨ m = 2 ∨ m = 4) {a b : UInt64} (h : agree m a b) :
    cmp8From (a >>> (8 * m).toUInt64) (b >>> (8 * m).toUInt64) 0 8 = cmp8From a b 0 8 := by
  rcases hm with rfl | rfl | rfl
  · have h0 := h 0 (by decide)
    simp only [cmp8From, Nat.zero_add, byteOf_shr _ (show 1 < 8 by decide) (show 0 < 8 by decide), byteOf_shr _ (show 1 < 8 by decide) (show 1 < 8 by decide), byteOf_shr _ (show 1 < 8 by decide) (show 2 < 8 by decide),
      byteOf_shr _ (show 1 < 8 by decide) (show 3 < 8 by decide), byteOf_shr _ (show 1 < 8 by decide) (show 4 < 8 by decide), byteOf_shr _ (show 1 < 8 by decide) (show 5 < 8 by decide),
      byteOf_shr _ (show 1 < 8 by decide) (show 6 < 8 by decide), byteOf_shr _ (show 1 < 8 by decide) (show 7 < 8 by decide), h0, Nat.reduceAdd, Nat.reduceLT, ite_true, ite_false]
  · have h0 := h 0 (by decide); have h1 := h 1 (by decide)
    simp only [cmp8From, Nat.zero_add, byteOf_shr _ (show 2 < 8 by decide) (show 0 < 8 by decide), byteOf_shr _ (show 2 < 8 by decide) (show 1 < 8 by decide), byteOf_shr _ (show 2 < 8 by decide) (show 2 < 8 by decide),
      byteOf_shr _ (show 2 < 8 by decide) (show 3 < 8 by decide), byteOf_shr _ (show 2 < 8 by decide) (show 4 < 8 by decide), byteOf_shr _ (show 2 < 8 by decide) (show 5 < 8 by decide),
      byteOf_shr _ (show 2 < 8 by decide) (show 6 < 8 by decide), byteOf_shr _ (show 2 < 8 by decide) (show 7 < 8 by decide), h0, h1, Nat.reduceAdd, Nat.reduceLT, ite_true, ite_false]
  · have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
    simp only [cmp8From, Nat.zero_add, byteOf_shr _ (show 4 < 8 by decide) (show 0 < 8 by decide), byteOf_shr _ (show 4 < 8 by decide) (show 1 < 8 by decide), byteOf_shr _ (show 4 < 8 by decide) (show 2 < 8 by decide),
      byteOf_shr _ (show 4 < 8 by decide) (show 3 < 8 by decide), byteOf_shr _ (show 4 < 8 by decide) (show 4 < 8 by decide), byteOf_shr _ (show 4 < 8 by decide) (show 5 < 8 by decide),
      byteOf_shr _ (show 4 < 8 by decide) (show 6 < 8 by decide), byteOf_shr _ (show 4 < 8 by decide) (show 7 < 8 by decide), h0, h1, h2, h3, Nat.reduceAdd, Nat.reduceLT, ite_true, ite_false]

/-- What `bringDown` keeps: `x` says where `a` and `b` differ, their comparison is what it was, and the first `m` bytes differ or all agree. -/
structure Brought (a b : UInt64) (m : Nat) (r : Sx × Sx × Sx) (M : Mem) (T : Nat → UInt64) : Prop where
  xor : r.1.eval M T = r.2.1.eval M T ^^^ r.2.2.eval M T
  cmp : cmp8From (r.2.1.eval M T) (r.2.2.eval M T) 0 8 = cmp8From a b 0 8
  dif : agree m (r.2.1.eval M T) (r.2.2.eval M T) → r.2.1.eval M T = r.2.2.eval M T

theorem shr_xor (x y n : UInt64) : (x ^^^ y) >>> n = (x >>> n) ^^^ (y >>> n) := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_shiftRight, UInt64.toBitVec_xor]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

theorem bringDown_sound {a b : UInt64} {m : Nat} (hm : m = 1 ∨ m = 2 ∨ m = 4) {r : Sx × Sx × Sx} (h : Brought a b (2 * m) r M T) : Brought a b m (bringDown (8 * m).toUInt64 r) M T := by
  have hs : ∀ x : Sx, (bin' .rsh x (bin' .mul (flip (neZero (bin' .lsh r.1 (.lit (64 - (8 * m).toUInt64))))) (.lit (8 * m).toUInt64))).eval M T =
      if agree m (r.2.1.eval M T) (r.2.2.eval M T) then x.eval M T >>> (8 * m).toUInt64 else x.eval M T := fun x => by
    have e1 : (bin' .rsh x (bin' .mul (flip (neZero (bin' .lsh r.1 (.lit (64 - (8 * m).toUInt64))))) (.lit (8 * m).toUInt64))).eval M T =
        x.eval M T >>> (((flip (neZero (bin' .lsh r.1 (.lit (64 - (8 * m).toUInt64))))).eval M T * (8 * m).toUInt64) &&& 63) := rfl
    have e2 : (bin' .lsh r.1 (.lit (64 - (8 * m).toUInt64))).eval M T = (r.2.1.eval M T ^^^ r.2.2.eval M T) <<< (8 * (8 - m)).toUInt64 := by
      have : (bin' .lsh r.1 (.lit (64 - (8 * m).toUInt64))).eval M T = r.1.eval M T <<< ((64 - (8 * m).toUInt64) &&& 63) := rfl
      rw [this, h.xor]; rcases hm with rfl | rfl | rfl <;> rfl
    rw [e1, flip_eval (neZero_eval _), e2]
    have hz := low_zero (m := m) (by omega) (r.2.1.eval M T) (r.2.2.eval M T)
    split
    · rename_i hg
      rw [hz.mpr hg]
      rcases hm with rfl | rfl | rfl <;> rfl
    · rename_i hg
      rw [bne_iff_ne.mpr fun e => hg (hz.mp e)]
      have : (bit (!true) * (8 * m).toUInt64) &&& 63 = 0 := by rcases hm with rfl | rfl | rfl <;> rfl
      rw [this]
      apply UInt64.toNat.inj; simp
  have b1 : (bringDown (8 * m).toUInt64 r).1.eval M T = _ := hs r.1
  have b2 : (bringDown (8 * m).toUInt64 r).2.1.eval M T = _ := hs r.2.1
  have b3 : (bringDown (8 * m).toUInt64 r).2.2.eval M T = _ := hs r.2.2
  by_cases hg : agree m (r.2.1.eval M T) (r.2.2.eval M T)
  · rw [ite_eq_left hg] at b1 b2 b3
    refine ⟨by rw [b1, b2, b3, h.xor, shr_xor], by rw [b2, b3, cmp8_shift hm hg, h.cmp], fun hd => ?_⟩
    rw [b2, b3] at hd ⊢
    rw [h.dif fun i hi => ?_]
    by_cases h1 : i < m
    · exact hg i h1
    · have := hd (i - m) (by omega)
      rw [byteOf_shr _ (by omega) (by omega), byteOf_shr _ (by omega) (by omega), ite_eq_left (by omega), ite_eq_left (by omega), Nat.sub_add_cancel (by omega)] at this
      exact this
  · rw [ite_eq_right hg] at b1 b2 b3
    exact ⟨by rw [b1, b2, b3, h.xor], by rw [b2, b3, h.cmp], fun hd => by rw [b2, b3] at hd; exact absurd hd hg⟩

theorem and255 (x : UInt64) : x &&& 255 = (byteOf x 0).toUInt64 := by
  apply UInt64.toNat.inj
  have : (255 : UInt64).toNat = 2 ^ 8 - 1 := by decide
  rw [UInt64.toNat_and, this, Nat.and_two_pow_sub_one_eq_mod]
  simp [byteOf]

theorem cmp8Of_eval (a b : Sx) : (cmp8Of a b).eval M T = BinOp.cmp8.eval (a.eval M T) (b.eval M T) := by
  have h0 : Brought (a.eval M T) (b.eval M T) 8 (bin' .xor a b, a, b) M T := ⟨rfl, rfl, fun h => word_ext h⟩
  have h1 := bringDown_sound (m := 1) (.inl rfl) (bringDown_sound (m := 2) (.inr (.inl rfl)) (bringDown_sound (m := 4) (.inr (.inr rfl)) h0))
  have e : (cmp8Of a b).eval M T = ((bringDown 8 (bringDown 16 (bringDown 32 (bin' .xor a b, a, b)))).2.1.eval M T &&& 255) - ((bringDown 8 (bringDown 16 (bringDown 32 (bin' .xor a b, a, b)))).2.2.eval M T &&& 255) := rfl
  rw [e, and255, and255]
  show _ = cmp8From _ _ 0 8
  rw [← h1.cmp]
  have h2 := h1.dif
  generalize ((bringDown (8 * 1).toUInt64 (bringDown (8 * 2).toUInt64 (bringDown (8 * 4).toUInt64 (bin' .xor a b, a, b)))).2.1.eval M T) = p at h2 ⊢
  generalize ((bringDown (8 * 1).toUInt64 (bringDown (8 * 2).toUInt64 (bringDown (8 * 4).toUInt64 (bin' .xor a b, a, b)))).2.2.eval M T) = q at h2 ⊢
  by_cases hb : byteOf p 0 = byteOf q 0
  · have := h2 fun i hi => by have : i = 0 := by omega
                              subst this; exact hb
    subst this
    simp [cmp8From]
  · rw [cmp8From, ite_eq_right hb]

/-- The words are the same when their comparison gives 0. -/
theorem cmp8_zero (a b : UInt64) : (cmp8From a b 0 8 == 0) = (a == b) := by
  have key : ∀ n i, (∀ j, j < i → byteOf a j = byteOf b j) → i + n = 8 → (cmp8From a b i n == 0) = (a == b) := by
    intro n
    induction n with
    | zero => intro i h hi; have : a = b := word_ext fun j hj => h j (by omega)
              subst this; simp [cmp8From]
    | succ n ih =>
      intro i h hi
      rw [cmp8From]
      split
      · rename_i e; exact ih (i + 1) (fun j hj => by rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl; exact h j hj; exact e) (by omega)
      · rename_i e
        have h1 : a ≠ b := fun h => e (by rw [h])
        have h2 : (byteOf a i).toUInt64 - (byteOf b i).toUInt64 ≠ 0 := fun h => e (by
          have := congrArg UInt64.toNat h
          rw [sub_nat] at this
          have h3 := (byteOf a i).toNat_lt
          have h4 := (byteOf b i).toNat_lt
          simp only [UInt8.toNat_toUInt64, show (0 : UInt64).toNat = 0 from rfl] at this
          exact UInt8.toNat_inj.mp (by omega))
        rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
  exact key 8 0 (fun _ h => absurd h (by omega)) rfl

end
end Trjitt.Decompile.TapeCode
