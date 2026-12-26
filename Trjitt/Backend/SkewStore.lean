-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.SkewTable
import Trjitt.Backend.SkewGrowthView
import Trjitt.Backend.Arm64StoreGuest
import Trjitt.Backend.X64StoreFaultProofs

/-! The same writable access reaches a hit or callback on each target.
This includes the crossing store at the end of an open run. -/
namespace Trjitt.Backend.X64HostOracle.SkewTableOk
open Sbpf Emit.MemAndCallSim
variable {m : GuestMem} {L : HostLayout} {C : Capacity} {a : UInt64}

theorem x64_store {n : Nat} (T : SkewTableOk C L m) (R : Regions m)
    (h1 : 1 ≤ n) (h8 : n ≤ 8) (ok : GuestStoreOk m a n) :
    L.StoreHit a n ∨ X64StoreFault.NeedsHost L a n := by
  by_cases direct : L.Open a n
  · exact .inl (.inl direct)
  have nowrap : a.toNat + (n - 1) < 2^64 := by
    rcases ok with ⟨rid, hr, _, lo, hi⟩ | ⟨i, h, _, lo, hi⟩
    · have sz := R.flat_size rid hr
      have base := R.flat_vaddr rid hr
      rw [base] at lo hi
      have b : (flatBase rid).toNat ≤ 4 * 2^32 := by cases rid <;> decide
      omega
    · have := R.ext_nowrap i h; omega
  obtain ⟨k, c, ⟨fit, perm | perm⟩ | miss⟩ := T.store_candidate R h1 h8 ok direct
  · exact .inl (.inr ⟨k, c, perm, fit⟩)
  · exact .inr ⟨nowrap, direct, k, c, .inl ⟨fit, perm⟩⟩
  · exact .inr ⟨nowrap, direct, k, c, .inr miss⟩

open Arm64SlowMem in
theorem arm_store {n : BitVec 64} (T : SkewTableOk C L m) (R : Regions m)
    (h1 : 1 ≤ n.toNat) (h8 : n.toNat ≤ 8) (ok : GuestStoreOk m a n.toNat)
    (closed : ¬ L.Open a n.toNat) :
    storeFind a.toBitVec n (rawTable L L.count) ≠ .refuse := by
  obtain ⟨k, c, outcome⟩ := T.store_candidate R h1 h8 ok closed
  rw [find_at n c]
  unfold StoreEntry.find
  have lo : ¬ a.toBitVec.toNat < (rawEntry L k).vm.toNat := Nat.not_lt.mpr c.le
  rw [ite_eq_right lo]
  rcases outcome with ⟨fit, perm⟩ | ⟨bad, host⟩
  · have inside : InRegion (rawEntry L k).vm (rawEntry L k).len a.toBitVec n :=
      inRegion_nat.mpr ⟨c.le, fit⟩
    rw [ite_eq_left inside]
    by_cases wr : (rawEntry L k).flags &&& 3 = 1
    · rw [ite_eq_left wr]; intro h; cases h
    · have cow : (rawEntry L k).flags &&& 3 = 2 := perm.resolve_left wr
      rw [ite_eq_right wr, ite_eq_left cow]; intro h; cases h
  · have outside : ¬ InRegion (rawEntry L k).vm (rawEntry L k).len a.toBitVec n :=
      fun h => bad (inRegion_nat.mp h).2
    have calls : (rawEntry L k).flags &&& 6 ≠ 0 := host
    rw [ite_eq_right outside, ite_eq_right calls]; intro h; cases h

#trjitt_verify_axioms x64_store
#trjitt_verify_axioms arm_store
end Trjitt.Backend.X64HostOracle.SkewTableOk

namespace Trjitt.Backend.SkewGrowthView
open Sbpf Emit.MemAndCallSim X64HostOracle Arm64SlowMem

/-- A store crossing the visible end of a growable account takes the
callback on both targets. The account is already writable at the padded
guest extent. No LAZY_READ bit is needed for this path. -/
theorem trigger {S : Shape} {L : HostLayout} {m : GuestMem} {i c : Nat}
    {v : UInt64} {n : BitVec 64}
    (shape : S.Of m) (table : tableB S L = true)
    (space : canGrowExtB S L i (m.extRegions[i]!.data.size + maxPermittedDataIncrease) = true)
    (h1 : 1 ≤ n.toNat) (h8 : n.toNat ≤ 8)
    (row : Candidate L v c) (home : L.home c = .ext i)
    (stop : (L.ext c).vmAddr.toNat + (L.ext c).len.toNat =
      m.extRegions[i]!.vaddr.toNat + m.extRegions[i]!.data.size)
    (flags : (L.ext c).flags &&& 6 ≠ 0)
    (cross : m.extRegions[i]!.vaddr.toNat + m.extRegions[i]!.data.size < v.toNat + n.toNat)
    (fits : v.toNat + n.toNat ≤ m.extRegions[i]!.vaddr.toNat + m.extRegions[i]!.data.size +
      maxPermittedDataIncrease) :
    GuestExtStoreOk (pad ⟨i, maxPermittedDataIncrease⟩ m) v n.toNat ∧
    X64StoreFault.NeedsHost L v n.toNat ∧
    storeFind v.toBitVec n (rawTable L L.count) = .cow := by
  obtain ⟨T, R⟩ := tableB_sound shape table
  have grow := canGrowExtB_iff.mp space
  have hi : i < m.extRegions.size := by rw [← shape.count]; exact grow.valid
  have nv := grow.nowrap
  have wr := grow.writable
  rw [shape.ext i hi] at nv wr
  simp only [Extent.of] at nv wr
  have lo := (T.piece c row.lt).lo
  rw [home] at lo
  simp only [regionOf] at lo
  have le := row.le
  have oob : ¬ v.toNat - (L.ext c).vmAddr.toNat + n.toNat ≤ (L.ext c).len.toNat := by omega
  have no : ¬ L.Open v n.toNat := by
    rintro ⟨rid, hr, b, e⟩
    rw [← R.flat_vaddr rid hr] at b e
    have bound := T.opened_le rid
    have D := grow.flat rid
    rw [shape.flat rid, shape.ext i hi] at D
    simp only [Extent.stop, Extent.of] at D
    omega
  refine ⟨⟨i, by rw [pad_size]; exact hi, ?_, ?_, ?_⟩,
    ⟨by omega, no, c, row, .inr ⟨oob, flags⟩⟩, ?_⟩
  · rw [pad_at, ite_eq_left ⟨rfl, hi⟩]; exact wr
  · rw [pad_at, ite_eq_left ⟨rfl, hi⟩]; exact Nat.le_trans lo le
  · have len := (checked_growth shape table space).2.length
    rw [len, pad_at, ite_eq_left ⟨rfl, hi⟩]
    dsimp only
    omega
  · rw [find_at n row]
    have outside : ¬ InRegion (rawEntry L c).vm (rawEntry L c).len v.toBitVec n :=
      fun h => oob (inRegion_nat.mp h).2
    have calls : (rawEntry L c).flags &&& 6 ≠ 0 := flags
    have start : ¬ v.toBitVec.toNat < (rawEntry L c).vm.toNat := Nat.not_lt.mpr le
    rw [StoreEntry.find, ite_eq_right start, ite_eq_right outside, ite_eq_right calls]

#trjitt_verify_axioms trigger
end Trjitt.Backend.SkewGrowthView
