-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatLiveTable

/-!
# The list of dead definitions

`Lists dead ds`: the buffer holds the slots `ds`, eight bytes each, in the order in which they were found.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Live

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Backend.X64CodeBuf (pushLe64Fast)
open Trjitt.Ir.DeadStoreAndCopyDce (deadAt pureDefDst)

theorem or_shl32 {a b : UInt32} (k : UInt32) (hk : k.toNat < 32) (ha : a.toNat < 2 ^ k.toNat) (hb : b.toNat * 2 ^ k.toNat < 2 ^ 32) :
    (a ||| (b <<< k)).toNat = a.toNat + b.toNat * 2 ^ k.toNat := by
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb, Nat.or_comm, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq, Nat.add_comm]
theorem four_nat (a b c d : UInt8) : (a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)).toNat =
    a.toNat + b.toNat * 256 + c.toNat * 65536 + d.toNat * 16777216 := by
  have h0 := a.toNat_lt; have h1 := b.toNat_lt; have h2 := c.toNat_lt; have h3 := d.toNat_lt
  have e1 : (a.toUInt32 ||| (b.toUInt32 <<< 8)).toNat = a.toNat + b.toNat * 256 := by
    rw [or_shl32 8 (by decide) (by simp; omega) (by simp; omega)]; simp
  have e2 : (a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16)).toNat = a.toNat + b.toNat * 256 + c.toNat * 65536 := by
    rw [or_shl32 16 (by decide) (by rw [e1]; simp; omega) (by simp; omega), e1]; simp
  rw [or_shl32 24 (by decide) (by rw [e2]; simp; omega) (by simp; omega), e2]; simp

theorem size_push (t : ByteArray) (x : UInt8) : (t.push x).size = t.size + 1 := Array.size_push ..
theorem size_push64 (t : ByteArray) (v : UInt64) : (pushLe64Fast t v).size = t.size + 8 := by unfold pushLe64Fast; simp only [size_push]
/-- Byte `i` of a buffer with one more byte. -/
theorem get_push (t : ByteArray) (x : UInt8) (i : Nat) (h : i ≤ t.size) : (t.push x).get! i = if i = t.size then x else t.get! i := by
  split
  · exact get_push_eq _ _ _ ‹_›
  · exact get_push_lt _ _ _ (by omega)
theorem push64_low (t : ByteArray) (v : UInt64) (i : Nat) (h : i < t.size) : (pushLe64Fast t v).get! i = t.get! i := by
  unfold pushLe64Fast
  iterate 7 rw [get_push_lt _ _ _ (by simp only [size_push]; omega)]
  exact get_push_lt _ _ _ h
theorem read_push64 (t : ByteArray) (v : UInt64) (o : Nat) (h : o + 4 ≤ t.size) : baReadU32LE (pushLe64Fast t v) o = baReadU32LE t o := by
  unfold baReadU32LE
  rw [size_push64, ite_eq_left h, ite_eq_left (by omega)]
  repeat rw [push64_low _ _ _ (by omega)]
theorem read_push64_end (t : ByteArray) (q : UInt32) (o : Nat) (h : o = t.size) : baReadU32LE (pushLe64Fast t q.toUInt64) o = q := by
  unfold baReadU32LE
  rw [size_push64, ite_eq_left (by omega)]
  have b0 : (pushLe64Fast t q.toUInt64).get! o = q.toUInt64.toUInt8 := by
    unfold pushLe64Fast
    iterate 7 rw [get_push_lt _ _ _ (by simp only [size_push]; omega)]
    exact get_push_eq _ _ _ h
  have b1 : (pushLe64Fast t q.toUInt64).get! (o + 1) = (q.toUInt64 >>> 8).toUInt8 := by
    unfold pushLe64Fast
    iterate 6 rw [get_push_lt _ _ _ (by simp only [size_push]; omega)]
    exact get_push_eq _ _ _ (by simp only [size_push]; omega)
  have b2 : (pushLe64Fast t q.toUInt64).get! (o + 2) = (q.toUInt64 >>> 16).toUInt8 := by
    unfold pushLe64Fast
    iterate 5 rw [get_push_lt _ _ _ (by simp only [size_push]; omega)]
    exact get_push_eq _ _ _ (by simp only [size_push]; omega)
  have b3 : (pushLe64Fast t q.toUInt64).get! (o + 3) = (q.toUInt64 >>> 24).toUInt8 := by
    unfold pushLe64Fast
    iterate 4 rw [get_push_lt _ _ _ (by simp only [size_push]; omega)]
    exact get_push_eq _ _ _ (by simp only [size_push]; omega)
  rw [b0, b1, b2, b3]
  apply UInt32.toNat_inj.mp
  have hq := q.toNat_lt
  have s8 : (q.toUInt64 >>> 8).toUInt8.toNat = q.toNat / 256 % 256 := by
    rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt32.toNat_toUInt64, Nat.shiftRight_eq_div_pow]; rfl
  have s16 : (q.toUInt64 >>> 16).toUInt8.toNat = q.toNat / 65536 % 256 := by
    rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt32.toNat_toUInt64, Nat.shiftRight_eq_div_pow]; rfl
  have s24 : (q.toUInt64 >>> 24).toUInt8.toNat = q.toNat / 16777216 % 256 := by
    rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt32.toNat_toUInt64, Nat.shiftRight_eq_div_pow]; rfl
  have s0 : q.toUInt64.toUInt8.toNat = q.toNat % 256 := by rw [UInt64.toNat_toUInt8, UInt32.toNat_toUInt64]
  rw [four_nat, s0, s8, s16, s24]; omega

structure Lists (dead : ByteArray) (ds : List UInt32) : Prop where
  size : dead.size = 8 * ds.length
  at_  : ∀ i (h : i < ds.length), baReadU32LE dead (8 * i) = ds[i]

theorem Lists.nil {dead : ByteArray} (h : dead.size = 0) : Lists dead [] := ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Lists.push {dead : ByteArray} {ds : List UInt32} (h : Lists dead ds) (q : UInt32) : Lists (pushLe64Fast dead q.toUInt64) (ds ++ [q]) where
  size := by rw [size_push64, h.size, List.length_append]; show _ = 8 * (_ + 1); omega
  at_ i hi := by
    rw [List.length_append] at hi; replace hi : i < ds.length + 1 := hi
    by_cases e : i < ds.length
    · rw [read_push64 _ _ _ (by rw [h.size]; omega), h.at_ i e, List.getElem_append_left e]
    · rw [read_push64_end _ _ _ (by rw [h.size]; omega)]
      have e : i = ds.length := by omega
      subst e; exact (List.getElem_concat_length rfl _).symm

/-- As many different numbers below `n` as there are. -/
theorem nodup_below : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ a ∈ l, a < n) → l.length ≤ n
  | 0, l, _, h => by cases l with
    | nil => exact Nat.le_refl _
    | cons a _ => exact absurd (h a (.head _)) (Nat.not_lt_zero _)
  | n + 1, l, hd, h => by
    have := nodup_below n (l.erase n) (hd.erase n) fun a ha => by
      have h1 := h a (List.mem_of_mem_erase ha)
      have h2 : a ≠ n := fun e => by rw [e] at ha; exact (List.Nodup.not_mem_erase hd) ha
      omega
    by_cases hn : n ∈ l
    · rw [List.length_erase_of_mem hn] at this; omega
    · rw [List.erase_of_not_mem hn] at this; omega
theorem nodup32_below (n : Nat) (l : List UInt32) (hd : l.Nodup) (h : ∀ a ∈ l, a.toNat < n) : l.length ≤ n := by
  rw [← List.length_map (f := UInt32.toNat)]
  refine nodup_below n _ (List.Pairwise.map _ (fun a b hab e => hab (UInt32.toNat_inj.mp e)) hd) fun a ha => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha; exact h b hb

/-! ## Dead definitions -/

/-- Slot `k` is a pure definition that nothing behind it reads. -/
def Dead (p : PackedIrProg) (L : ByteArray) (k : Nat) : Prop := (pureDefDst (p.getSlot k)).toNat < 10 ∧ has (lv L (k + 1)) (pureDefDst (p.getSlot k)).toNat = false
/-- Liveness only grows, so what is dead later was dead before. -/
theorem Dead.before {p : PackedIrProg} {L L' : ByteArray} {k : Nat} (h : Dead p L' k) (le : Le L L') : Dead p L k :=
  ⟨h.1, by cases e : has (lv L (k + 1)) (pureDefDst (p.getSlot k)).toNat
           · rfl
           · have := le _ _ e; rw [h.2] at this; exact this.symm⟩
theorem dead_iff {p : PackedIrProg} {L : ByteArray} (h : Shape p.numSlots L) (k : Nat) : deadAt p L k = true ↔ Dead p L k := by
  rw [deadAt_eq, live_eq h, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  unfold Dead
  split
  · exact .rfl
  · rw [h.over _ (by omega)]

end Trjitt.Ir.FlatOptimizer.Live
