-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64HostOracle

/-!
# Bytes written in pieces

`Done M0 M D V lo hi`: memory `M` is `M0` with the bytes `V lo`, .., `V (hi - 1)` at `D + lo` and up. A store that continues
the run on either side keeps the form (`Done.above`, `Done.below`). Copies and fills are runs of such stores.
-/

namespace Trjitt.Backend.Arm64MemRoutine
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Backend.Arm64HostOracle (add_toNat)

/-- Byte `k` of a value that was read. -/
theorem byte_read {n k : Nat} {a : BitVec 64} {M : Memory} (hn : n < 2 ^ 64) (hk : k < n) :
    (Memory.read_bytes n a M).extractLsByte k = M (a + BitVec.ofNat 64 k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 : j ≤ 7 := by omega
  have h2 : (k * 8 + j) / 8 = k := by omega
  have h3 : (k * 8 + j) % 8 = j := by omega
  have h4 : k * 8 + j < n * 8 := by omega
  rw [BitVec.getLsbD_extractLsByte, Memory.getLsbD_read_bytes (by omega), h2, h3]
  simp [h1, h4]

/-- A byte inside a store. -/
theorem write_in {n : Nat} {a x : BitVec 64} {v : BitVec (n * 8)} {M : Memory} (ha : a.toNat + n ≤ 2 ^ 64) (h1 : a.toNat ≤ x.toNat) (h2 : x.toNat < a.toNat + n) :
    Memory.write_bytes n a v M x = v.extractLsByte (x.toNat - a.toNat) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Memory.getLsbD_write_bytes ha, if_neg (by rw [BitVec.lt_def]; omega), if_neg (by omega), BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h1)]

/-- A byte outside a store. -/
theorem write_out {n : Nat} {a x : BitVec 64} {v : BitVec (n * 8)} {M : Memory} (ha : a.toNat + n ≤ 2 ^ 64) (h : x.toNat < a.toNat ∨ a.toNat + n ≤ x.toNat) :
    Memory.write_bytes n a v M x = M x := by
  rcases h with h | h
  · exact Memory.write_bytes_eq_of_le h ha
  · exact Memory.write_bytes_eq_of_ge h ha

def Done (M0 M : Memory) (D : BitVec 64) (V : Nat → BitVec 8) (lo hi : Nat) : Prop :=
  ∀ x : BitVec 64, M x = if D.toNat + lo ≤ x.toNat ∧ x.toNat < D.toNat + hi then V (x.toNat - D.toNat) else M0 x

theorem Done.none (M0 : Memory) (D : BitVec 64) (V : Nat → BitVec 8) (n : Nat) : Done M0 M0 D V n n := fun x => by
  rw [if_neg (by omega)]

variable {M0 M : Memory} {D : BitVec 64} {V : Nat → BitVec 8} {lo hi n : Nat} {v : BitVec (n * 8)}

/-- `n` more bytes behind. -/
theorem Done.above (h : Done M0 M D V lo hi) (hl : lo ≤ hi) (hf : D.toNat + hi + n ≤ 2 ^ 64) (hn : 0 < n) (hv : ∀ k, k < n → v.extractLsByte k = V (hi + k)) :
    Done M0 (Memory.write_bytes n (D + BitVec.ofNat 64 hi) v M) D V lo (hi + n) := fun x => by
  have ha : (D + BitVec.ofNat 64 hi).toNat = D.toNat + hi := add_toNat (by omega)
  by_cases hx : D.toNat + hi ≤ x.toNat ∧ x.toNat < D.toNat + hi + n
  · rw [write_in (by omega) (by omega) (by omega), if_pos (by omega), hv _ (by omega)]; congr 1; omega
  · rw [write_out (by omega) (by omega), h x]
    by_cases h' : D.toNat + lo ≤ x.toNat ∧ x.toNat < D.toNat + hi
    · rw [if_pos h', if_pos (by omega)]
    · rw [if_neg h', if_neg (by omega)]

/-- `n` more bytes in front. -/
theorem Done.below (h : Done M0 M D V (lo + n) hi) (hl : lo + n ≤ hi) (hf : D.toNat + hi ≤ 2 ^ 64) (hn : 0 < n) (hv : ∀ k, k < n → v.extractLsByte k = V (lo + k)) :
    Done M0 (Memory.write_bytes n (D + BitVec.ofNat 64 lo) v M) D V lo hi := fun x => by
  have ha : (D + BitVec.ofNat 64 lo).toNat = D.toNat + lo := add_toNat (by omega)
  by_cases hx : D.toNat + lo ≤ x.toNat ∧ x.toNat < D.toNat + lo + n
  · rw [write_in (by omega) (by omega) (by omega), if_pos (by omega), hv _ (by omega)]; congr 1; omega
  · rw [write_out (by omega) (by omega), h x]
    by_cases h' : D.toNat + (lo + n) ≤ x.toNat ∧ x.toNat < D.toNat + hi
    · rw [if_pos h', if_pos (by omega)]
    · rw [if_neg h', if_neg (by omega)]

/-- What a finished run left. -/
theorem Done.byte (h : Done M0 M D V 0 n) (hf : D.toNat + n ≤ 2 ^ 64) {i : Nat} (hi : i < n) : M (D + BitVec.ofNat 64 i) = V i := by
  have ha : (D + BitVec.ofNat 64 i).toNat = D.toNat + i := add_toNat (by omega)
  rw [h, if_pos (by omega), ha]; congr 1; omega

theorem Done.other (h : Done M0 M D V 0 n) {x : BitVec 64} (hx : x.toNat < D.toNat ∨ D.toNat + n ≤ x.toNat) : M x = M0 x := by
  rw [h, if_neg (by omega)]

/-- The bytes of a source the run has not reached yet. A run upwards may start at or below its source, one downwards at or above it. -/
theorem Done.source {S : BitVec 64} (h : Done M0 M D V lo hi) {p : Nat} (hf : S.toNat + p < 2 ^ 64) (hs : S.toNat + p < D.toNat + lo ∨ D.toNat + hi ≤ S.toNat + p) :
    M (S + BitVec.ofNat 64 p) = M0 (S + BitVec.ofNat 64 p) := by
  have ha : (S + BitVec.ofNat 64 p).toNat = S.toNat + p := add_toNat hf
  rw [h, if_neg (by omega)]

#trjitt_verify_axioms Done.above
#trjitt_verify_axioms Done.below

end Trjitt.Backend.Arm64MemRoutine
