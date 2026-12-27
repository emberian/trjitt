-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.SkewPatch

/-! The callback can service a store or a syscall with the ordinary
transaction machinery once it has written the outstanding length words.
Only a load is required to open a single candidate. -/
namespace Trjitt.Backend.X64HostOracle

open Sbpf

/-- A materialized length stays materialized when only the low two permission
bits change to "writable". In particular, making a CoW row private cannot
silently enlarge its readable extent. -/
def Complete (C : Capacity) (L : HostLayout) : Prop :=
  ∀ i, (L.ext i).reveal C = L.ext i

variable {L K : HostLayout} {C : Capacity} {m : GuestMem}

theorem complete_reveal (L : HostLayout) (C : Capacity) : Complete C (L.reveal C) :=
  fun _ => ExtEntry.reveal_idem _ _

theorem Complete.skew (h : Complete C L) (t : TableOk L m) : SkewTableOk C L m := by
  have eq : L.reveal C = L :=
    congrArg (fun f => { L with ext := f }) (funext h)
  exact ⟨by rw [eq]; exact t⟩

theorem Complete.write {e f : ExtEntry} (h : e.reveal C = e)
    (a : f.vmAddr = e.vmAddr) (b : f.len = e.len)
    (c : f.flags &&& 8 = e.flags &&& 8) (d : f.flags &&& 4 = e.flags &&& 4)
    (w : f.flags &&& 3 = 1) : f.reveal C = f := by
  have hi : ¬ ((f.flags &&& 8 ≠ 0 ∧ (f.flags &&& 3 = 1 → f.flags &&& 6 ≠ 0)) ∧
      f.len.toNat < (C f.vmAddr).toNat) := by
    rintro ⟨⟨lazy, trap⟩, lt⟩
    rw [a,b] at lt
    have grow : e.flags &&& 6 ≠ 0 := by
      have ne := trap w
      have eq : (f.flags &&& 6) = ((f.flags &&& 3) &&& 2) ||| (f.flags &&& 4) := by
        rw [BitVec.and_assoc, ← BitVec.and_or_distrib_left]; rfl
      have eq' : e.flags &&& 4 = (e.flags &&& 6) &&& 4 := by rw [BitVec.and_assoc]; rfl
      intro bad
      rw [eq, w, d, eq', bad] at ne
      exact ne (by decide)
    have flag : (e.flags &&& 8 ≠ 0 ∧ (e.flags &&& 3 = 1 → e.flags &&& 6 ≠ 0)) ∧
        e.len.toNat < (C e.vmAddr).toNat := ⟨⟨by rwa [← c], fun _ => grow⟩, lt⟩
    have hh := congrArg ExtEntry.len h
    simp only [ExtEntry.reveal, ite_eq_left flag] at hh
    rw [hh] at lt
    exact Nat.lt_irrefl _ lt
  simp only [ExtEntry.reveal, ite_eq_right hi]

/-- Write the first n physical length words. The bound on n is needed for
the physical writes, never for an equality outside the active table. -/
def HostLayout.prefixOpen (L : HostLayout) (C : Capacity) (n : Nat) : HostLayout :=
  { L with ext := fun i => if i < n then (L.ext i).reveal C else L.ext i }

@[simp] theorem HostLayout.prefix_zero (L : HostLayout) (C : Capacity) :
    L.prefixOpen C 0 = L := by simp [prefixOpen]

theorem HostLayout.prefix_next (L : HostLayout) (C : Capacity) (n : Nat) :
    L.prefixOpen C (n+1) = (L.prefixOpen C n).openRow C n := by
  unfold prefixOpen openRow
  congr 1
  funext i
  by_cases eq : i = n
  · subst i; simp [ExtEntry.reveal]
  · have h : i < n + 1 ↔ i < n := by omega
    simp [h, eq]

theorem HostLayout.prefix_row (L : HostLayout) (C : Capacity) (n : Nat) :
    (L.prefixOpen C n).ext n = L.ext n := by simp [prefixOpen]

theorem HostLayout.prefix_done (L : HostLayout) (C : Capacity) (i : Nat) (h : i < L.count) :
    (L.prefixOpen C L.count).ext i = (L.reveal C).ext i := ite_eq_left h

#trjitt_verify_axioms Complete.write
#trjitt_verify_axioms Complete.skew
#trjitt_verify_axioms HostLayout.prefix_next
end Trjitt.Backend.X64HostOracle
