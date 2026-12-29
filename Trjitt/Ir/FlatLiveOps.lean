-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatWords

/-!
# One slot of the liveness walk

`stepF s E f pc`: what the walks write for slot `pc` when `f` says what is live in front of each slot. `backward`, `again` and `settle` all write it with `f` the table itself (`liveAt L`).
It grows with `f` (`stepF_mono`), and it asks `f` only at the slot behind it, at the target of a branch and at the callee of a call (`stepF_congr`).
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Live

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Ir.IrOpView (byte0 byte1 byte2 byte3)

local macro_rules | `($x <<< $y) => `(ShiftLeft.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(ShiftRight.shiftRight $x $y)

/-! ## Sets of registers -/

def has (x : UInt32) (r : Nat) : Bool := x.toBitVec.getLsbD r
/-- Every register of `x` is one of `y`. -/
def Sub (x y : UInt32) : Prop := ∀ r, has x r = true → has y r = true

theorem Sub.refl (x : UInt32) : Sub x x := fun _ h => h
theorem Sub.trans {x y z : UInt32} (h : Sub x y) (k : Sub y z) : Sub x z := fun r e => k r (h r e)

theorem has_or (x y : UInt32) (r : Nat) : has (x ||| y) r = (has x r || has y r) := by simp [has]
theorem has_and (x y : UInt32) (r : Nat) : has (x &&& y) r = (has x r && has y r) := by simp [has]
theorem has_not (x : UInt32) (r : Nat) : has (~~~x) r = (decide (r < 32) && !has x r) := by simp [has]
theorem has_zero (r : Nat) : has 0 r = false := by simp [has]
theorem has_ge (x : UInt32) (r : Nat) (h : 32 ≤ r) : has x r = false := BitVec.getLsbD_of_ge _ _ h
theorem has_all (r : Nat) : has 0x7FF r = decide (r < 11) := by
  by_cases h : r < 32
  · have : ∀ k : Fin 32, has 0x7FF k.val = decide (k.val < 11) := by decide
    exact this ⟨r, h⟩
  · rw [has_ge _ _ (by omega), decide_eq_false (by omega)]
theorem has_callee (r : Nat) : has 0x7C0 r = (decide (6 ≤ r) && decide (r < 11)) := by
  by_cases h : r < 32
  · have : ∀ k : Fin 32, has 0x7C0 k.val = (decide (6 ≤ k.val) && decide (k.val < 11)) := by decide
    exact this ⟨r, h⟩
  · rw [has_ge _ _ (by omega), decide_eq_false (p := r < 11) (by omega), Bool.and_false]
theorem has_bitR (d : UInt32) (h : d.toNat < 32) (r : Nat) : has (bitR d) r = decide (r = d.toNat) := by
  by_cases hr : r < 32
  · have key : ∀ d r : Fin 32, has (bitR d.val.toUInt32) r.val = decide (r.val = d.val) := by decide
    have := key ⟨d.toNat, h⟩ ⟨r, hr⟩
    rwa [show (d.toNat.toUInt32) = d from u32_ofNat] at this
  · rw [has_ge _ _ (by omega), decide_eq_false (by omega)]
theorem ext {x y : UInt32} (h : ∀ r, has x r = has y r) : x = y :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun r _ => h r)
theorem small_iff (x : UInt32) : x.toNat < 2048 ↔ ∀ r, 11 ≤ r → has x r = false := by
  constructor
  · intro h r hr
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (n := 2) (by decide) hr))
  · intro h
    exact Nat.lt_pow_two_of_testBit (n := 11) _ fun r hr => h r hr
theorem and_bit_zero (x d : UInt32) (h : d.toNat < 32) : (x &&& bitR d == 0) = !has x d.toNat := by
  cases hx : has x d.toNat
  · show _ = true
    rw [beq_iff_eq]; apply ext; intro r
    rw [has_and, has_bitR _ h, has_zero]
    by_cases e : r = d.toNat
    · rw [e, hx]; rfl
    · rw [decide_eq_false e, Bool.and_false]
  · show _ = false
    rw [beq_eq_false_iff_ne]; intro e
    have := congrArg (has · d.toNat) e
    simp only [has_and, has_bitR _ h, has_zero, hx, decide_true, Bool.and_self] at this
    cases this

/-! ## The step -/

def eff (E : ByteArray) (lo : UInt64) : UInt8 := r8 E (((lo.toUInt32 >>> 3) &&& 0x3E0) ||| (lo.toUInt32 &&& 31))
/-- A pure definition nothing behind it reads. -/
def skips (e : UInt8) (lo : UInt64) (out : UInt32) : Bool := e &&& 8 != 0 && out &&& bitR (dstOf lo) == 0 && dstOf lo < 10
def inside (e : UInt8) (lo : UInt64) (out : UInt32) : UInt32 := if skips e lo out then out else through e lo out
def calleeOf (s : ByteArray) (pc : UInt32) : UInt32 := (r64 s ((pc <<< 4) + 8)).toUInt32
def noCallee (s : ByteArray) (c : UInt32) : Bool := (c <<< 4).toNat < s.size && tagOf (r64 s (c <<< 4)) == 0

def endF (s E : ByteArray) (f : UInt32 → UInt32) (pc out : UInt32) (lo : UInt64) : UInt32 :=
  if tagOf lo == 10 then f (target pc lo)
  else if tagOf lo - 11 < 4 then
    (f (target pc lo) ||| out ||| bitR (dstOf lo) ||| (if tagOf lo &&& 1 == 1 then 0 else bitR (srcOf lo))) &&& 0x7FF
  else if tagOf lo == 15 then if noCallee s (calleeOf s pc) then 0x7FF else 0x7C0 ||| f (calleeOf s pc)
  else if tagOf lo == 18 then (r8 E 1024).toUInt32
  else 0x7FF

def stepF (s E : ByteArray) (f : UInt32 → UInt32) (pc : UInt32) : UInt32 :=
  let lo := r64 s (pc <<< 4)
  if eff E lo < 32 then inside (eff E lo) lo (f (pc + 1)) else endF s E f pc (f (pc + 1)) lo

theorem atEnd_eq (s E L : ByteArray) (pc out : UInt32) (lo : UInt64) : atEnd s E L pc out lo = endF s E (liveAt L) pc out lo := rfl

/-! ### It grows -/

theorem through_eq (e : UInt8) (lo : UInt64) (out : UInt32) : ∃ K U : UInt32, (∀ x, through e lo x = ((x &&& ~~~K) ||| U) &&& 0x7FF) := by
  refine ⟨if e.toUInt32 &&& 4 != 0 then bitR (dstOf lo) else 0, (if e.toUInt32 &&& 1 != 0 then bitR (dstOf lo) else 0) ||| (if e.toUInt32 &&& 2 != 0 then bitR (srcOf lo) else 0) |||
    ((e.toUInt32 &&& 16) <<< 6), fun x => ?_⟩
  unfold through; dsimp only
  rw [UInt32.or_assoc, UInt32.or_assoc, UInt32.or_assoc]
theorem through_mono (e : UInt8) (lo : UInt64) {x y : UInt32} (h : Sub x y) : Sub (through e lo x) (through e lo y) := by
  obtain ⟨K, U, k⟩ := through_eq e lo x
  intro r; rw [k, k]
  simp only [has_and, has_or, Bool.and_eq_true, Bool.or_eq_true]
  exact fun ⟨h1, h2⟩ => ⟨h1.imp_left fun ⟨a, b⟩ => ⟨h r a, b⟩, h2⟩
theorem through_small (e : UInt8) (lo : UInt64) (x : UInt32) : (through e lo x).toNat < 2048 := by
  obtain ⟨K, U, k⟩ := through_eq e lo x
  rw [k, small_iff]; intro r hr
  rw [has_and, has_all, decide_eq_false (by omega), Bool.and_false]

/-- What is dead behind a definition and live there is live in front of it, whatever the definition reads. -/
theorem keep_through (e : UInt8) (lo : UInt64) (x : UInt32) (hs : skips e lo x = true) (hx : x.toNat < 2048) : Sub x (through e lo x) := by
  unfold skips at hs; simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  have hd : (dstOf lo).toNat < 10 := UInt32.lt_iff_toNat_lt.mp hs.2
  have hz := hs.1.2
  rw [and_bit_zero _ _ (by omega)] at hz
  intro r hr
  have h11 : r < 11 := Nat.lt_of_not_le fun hc => by rw [(small_iff x).mp hx r hc] at hr; cases hr
  have hne : r ≠ (dstOf lo).toNat := fun e => by rw [← e, hr] at hz; cases hz
  unfold through; dsimp only
  simp only [has_and, has_or, has_not, has_all, hr, h11, decide_true, Bool.and_true, Bool.true_and, Bool.or_eq_true]
  refine .inl (.inl (.inl ?_))
  rw [decide_eq_true (show r < 32 by omega), Bool.true_and]
  split
  · rw [has_bitR _ (by omega), decide_eq_false hne]; rfl
  · rw [has_zero]; rfl

theorem inside_mono (e : UInt8) (lo : UInt64) {x y : UInt32} (h : Sub x y) (hx : x.toNat < 2048) : Sub (inside e lo x) (inside e lo y) := by
  unfold inside
  cases hs : skips e lo x <;> cases ht : skips e lo y
  · exact through_mono e lo h
  · exfalso
    unfold skips at hs ht; simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    have hd : (dstOf lo).toNat < 10 := UInt32.lt_iff_toNat_lt.mp ht.2
    have hz := ht.1.2
    rw [ht.1.1, decide_eq_true ht.2, Bool.true_and, Bool.and_true] at hs
    rw [and_bit_zero _ _ (by omega)] at hz hs
    cases hc : has x (dstOf lo).toNat
    · rw [hc] at hs; cases hs
    · rw [h _ hc] at hz; cases hz
  · exact (keep_through e lo x hs hx).trans (through_mono e lo h)
  · exact h
theorem inside_small (e : UInt8) (lo : UInt64) (x : UInt32) (h : x.toNat < 2048) : (inside e lo x).toNat < 2048 := by
  unfold inside; split
  · exact h
  · exact through_small ..

theorem endF_mono (s E : ByteArray) {f g : UInt32 → UInt32} (pc : UInt32) {x y : UInt32} (lo : UInt64) (h : ∀ t, Sub (f t) (g t)) (hx : Sub x y) :
    Sub (endF s E f pc x lo) (endF s E g pc y lo) := by
  unfold endF
  split
  · exact h _
  split
  · intro r; simp only [has_and, has_or, Bool.and_eq_true, Bool.or_eq_true]
    exact fun ⟨a, b⟩ => ⟨a.imp_left (Or.imp_left (Or.imp (h _ r) (hx r))), b⟩
  split
  · split
    · exact .refl _
    · intro r; simp only [has_or, Bool.or_eq_true]; exact Or.imp_right (h _ r)
  split <;> exact .refl _
theorem endF_small (s E : ByteArray) {f : UInt32 → UInt32} (pc x : UInt32) (lo : UInt64) (h : ∀ t, (f t).toNat < 2048) (hE : (r8 E 1024).toNat < 2048) :
    (endF s E f pc x lo).toNat < 2048 := by
  unfold endF
  split
  · exact h _
  split
  · rw [small_iff]; intro r hr; rw [has_and, has_all, decide_eq_false (by omega), Bool.and_false]
  split
  · split
    · decide
    · rw [small_iff]; intro r hr; rw [has_or, has_callee, decide_eq_false (p := r < 11) (by omega), (small_iff _).mp (h _) r hr]; rw [Bool.and_false]; rfl
  split
  · rw [UInt8.toNat_toUInt32]; exact hE
  · decide

theorem stepF_mono (s E : ByteArray) {f g : UInt32 → UInt32} (pc : UInt32) (h : ∀ t, Sub (f t) (g t)) (hf : ∀ t, (f t).toNat < 2048) : Sub (stepF s E f pc) (stepF s E g pc) := by
  unfold stepF; dsimp only; split
  · exact inside_mono _ _ (h _) (hf _)
  · exact endF_mono s E pc _ h (h _)
theorem stepF_small (s E : ByteArray) {f : UInt32 → UInt32} (pc : UInt32) (h : ∀ t, (f t).toNat < 2048) (hE : (r8 E 1024).toNat < 2048) : (stepF s E f pc).toNat < 2048 := by
  unfold stepF; dsimp only; split
  · exact inside_small _ _ _ (h _)
  · exact endF_small s E pc _ _ h hE

end Trjitt.Ir.FlatOptimizer.Live
