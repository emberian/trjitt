/- SPDX-License-Identifier: Apache-2.0 -/
import Trjitt.FastByteSlab
import Trjitt.Backend.X64CodeBuf

/-!
# Tables of double words that only grow

A walk writes down what it finds by appending. An entry once written stays (`rq_push`), so what was true of the walk so far is still true behind the next step.
-/

namespace Trjitt.Backend.FlatSlab

open Trjitt.FastByteSlab

/-- Entry `q`. -/
@[inline] def rq (b : ByteArray) (q : Nat) : UInt64 := baReadU64LE b (8 * q)

@[inline] def push (buf : ByteArray) (v : UInt64) : ByteArray := X64CodeBuf.pushLe64Fast buf v

@[simp] theorem push_size (b : ByteArray) (v : UInt64) : (push b v).size = b.size + 8 := by
  simp only [push, X64CodeBuf.pushLe64Fast, ByteArray.size_push]

/-- A double word is what its bytes are. -/
theorem rq_congr {b c : ByteArray} {o : Nat} (hb : o + 8 ≤ b.size) (hc : o + 8 ≤ c.size) (h : ∀ k, k < 8 → b.get! (o + k) = c.get! (o + k)) :
    baReadU64LE b o = baReadU64LE c o := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  unfold baReadU64LE baReadU32LE
  simp only [hb, hc, show o + 4 ≤ b.size by omega, show o + 4 ≤ c.size by omega,
    ↓reduceIte, Nat.add_assoc, Nat.reduceAdd]
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

theorem get_push_lt (b : ByteArray) (v : UInt8) {i : Nat} (hi : i < b.size) : (b.push v).get! i = b.get! i := by
  cases b with
  | mk data =>
    have hi1 : i < data.size := hi
    change (data.push v)[i]! = data[i]!
    have hi2 : i < (data.push v).size := by rw [Array.size_push]; omega
    rw [getElem!_pos _ i hi2, Array.getElem_push_lt hi1, ← getElem!_pos data i hi1]

theorem get_push_self (b : ByteArray) (v : UInt8) : (b.push v).get! b.size = v := by
  cases b with
  | mk data =>
    change (data.push v)[data.size]! = v
    rw [getElem!_pos _ data.size (by rw [Array.size_push]; omega), Array.getElem_push_eq]

theorem push_get_lt (b : ByteArray) (v : UInt64) {i : Nat} (hi : i < b.size) : (push b v).get! i = b.get! i := by
  unfold push X64CodeBuf.pushLe64Fast
  iterate 7 rw [get_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
  exact get_push_lt _ _ hi

theorem push_get (b : ByteArray) (v : UInt64) {k : Nat} (hk : k < 8) : (push b v).get! (b.size + k) = (v >>> (8 * k).toUInt64).toUInt8 := by
  have at_ : ∀ (c : ByteArray) (x : UInt8) (i : Nat), i = c.size → (c.push x).get! i = x := fun c x i h => by rw [h]; exact get_push_self c x
  unfold push X64CodeBuf.pushLe64Fast
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · iterate 7 rw [get_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
    rw [at_ _ _ _ (Nat.add_zero _)]
    simp
  · iterate 6 rw [get_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
    exact at_ _ _ _ (by simp only [ByteArray.size_push])
  · iterate 5 rw [get_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
    exact at_ _ _ _ (by simp only [ByteArray.size_push])
  · iterate 4 rw [get_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
    exact at_ _ _ _ (by simp only [ByteArray.size_push])
  · iterate 3 rw [get_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
    exact at_ _ _ _ (by simp only [ByteArray.size_push])
  · iterate 2 rw [get_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
    exact at_ _ _ _ (by simp only [ByteArray.size_push])
  · rw [get_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
    exact at_ _ _ _ (by simp only [ByteArray.size_push])
  · exact at_ _ _ _ (by simp only [ByteArray.size_push])

theorem byte_and (x : UInt64) : (x &&& 0xFF).toUInt8 = x.toUInt8 := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_toUInt8, UInt64.toNat_and, show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

/-- The bytes of a double word written in place are those pushed. -/
theorem write_get {b : ByteArray} {o : Nat} (v : UInt64) (h : o + 8 ≤ b.size) {k : Nat} (hk : k < 8) :
    (baWriteU64LE b o v).get! (o + k) = (v >>> (8 * k).toUInt64).toUInt8 := by
  have self : ∀ (c : ByteArray) (x : UInt8) (i j : Nat), i = j → i < c.size → (c.set! i x).get! j = x := fun c x i j e hi => by
    subst e
    change (c.data.setIfInBounds i x)[i]! = x
    have hi : i < c.data.size := hi
    rw [getElem!_pos _ _ (by simpa using hi), Array.getElem_setIfInBounds_self]
  have other : ∀ (c : ByteArray) (x : UInt8) (i j : Nat), i ≠ j → (c.set! i x).get! j = c.get! j := fun c x i j e => by
    change (c.data.setIfInBounds i x)[j]! = c.data[j]!
    by_cases hj : j < c.data.size
    · rw [getElem!_pos (c.data.setIfInBounds i x) j (by simpa using hj), getElem!_pos c.data j hj, Array.getElem_setIfInBounds_ne _ e]
    · rw [getElem!_neg (c.data.setIfInBounds i x) j (by simpa using hj), getElem!_neg c.data j hj]
  unfold baWriteU64LE
  rw [ite_eq_left h]
  dsimp only
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · iterate 7 rw [other _ _ _ _ (by omega)]
    rw [self _ _ _ _ (by omega) (by omega), byte_and]; simp
  · iterate 6 rw [other _ _ _ _ (by omega)]
    rw [self _ _ _ _ (by omega) (by simp only [ByteArray.size_set!]; omega), byte_and]; rfl
  · iterate 5 rw [other _ _ _ _ (by omega)]
    rw [self _ _ _ _ (by omega) (by simp only [ByteArray.size_set!]; omega), byte_and]; rfl
  · iterate 4 rw [other _ _ _ _ (by omega)]
    rw [self _ _ _ _ (by omega) (by simp only [ByteArray.size_set!]; omega), byte_and]; rfl
  · iterate 3 rw [other _ _ _ _ (by omega)]
    rw [self _ _ _ _ (by omega) (by simp only [ByteArray.size_set!]; omega), byte_and]; rfl
  · iterate 2 rw [other _ _ _ _ (by omega)]
    rw [self _ _ _ _ (by omega) (by simp only [ByteArray.size_set!]; omega), byte_and]; rfl
  · rw [other _ _ _ _ (by omega), self _ _ _ _ (by omega) (by simp only [ByteArray.size_set!]; omega), byte_and]; rfl
  · rw [self _ _ _ _ (by omega) (by simp only [ByteArray.size_set!]; omega), byte_and]; rfl

theorem rq_push_self {b : ByteArray} {q : Nat} (h : b.size = 8 * q) (v : UInt64) : rq (push b v) q = v := by
  have hp : (push b 0).size = 8 * q + 8 := by rw [push_size, h]
  refine Eq.trans ?_ (baReadU64LE_write_self (push b 0) (8 * q) v (by omega))
  refine rq_congr (by rw [push_size]; omega) (by rw [baWriteU64LE_size]; omega) fun k hk => ?_
  rw [write_get v (by omega) hk, ← h, push_get b v hk]

theorem rq_push {b : ByteArray} {q : Nat} (h : 8 * q + 8 ≤ b.size) (v : UInt64) : rq (push b v) q = rq b q :=
  rq_congr (by rw [push_size]; omega) h fun k hk => push_get_lt b v (by omega)

#trjitt_verify_axioms rq_push_self
#trjitt_verify_axioms rq_push
#trjitt_verify_axioms write_get

end Trjitt.Backend.FlatSlab
