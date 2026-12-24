import Trjitt.Backend.Arm64StoreFind
import Trjitt.Backend.Arm64GuestTables

/-!
# The store search against the guest's ext regions

`find_hit`: a hit names a writable region that holds the store, and the host address of its first
byte. `find_refuse`: a store the guest accepts into an ext region is never refused. Both hold for
every table, `COW` and `GROWABLE` entries included.
-/

namespace Trjitt.Backend.Arm64SlowMem

open BitVec
open Trjitt.Sbpf Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64HostOracle (HostLayout GuestExtStoreOk Candidate)
open Trjitt.Backend.X64StoreFaultGuest (Within)

variable {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : ArmState}

/-- Entry `i` of the host's table. -/
def rawEntry (L : HostLayout) (i : Nat) : StoreEntry :=
  { vm := (L.ext i).vmAddr, len := (L.ext i).len, host := (L.ext i).hostPtr, flags := (L.ext i).flags }

/-- The host's table. -/
def rawTable (L : HostLayout) (size : Nat) : List StoreEntry := (List.range size).map (rawEntry L)

theorem rawTable_length {size : Nat} : (rawTable L size).length = size := by simp [rawTable]

theorem rawTable_get {size k : Nat} (hk : k < (rawTable L size).length) : (rawTable L size)[k] = rawEntry L k := by simp [rawTable]

/-- `InRegion` over plain numbers. -/
theorem inRegion_nat {vm len v n : BitVec 64} :
    InRegion vm len v n ↔ vm.toNat ≤ v.toNat ∧ v.toNat - vm.toNat + n.toNat ≤ len.toNat := by
  have h1 := v.isLt
  have h2 := vm.isLt
  have h3 := len.isLt
  unfold InRegion
  constructor
  · rintro ⟨a, b, c⟩
    have hd : (v - vm).toNat = v.toNat - vm.toNat := by rw [BitVec.toNat_sub]; omega
    rw [hd] at b
    have he : (len - (v - vm)).toNat = len.toNat - (v.toNat - vm.toNat) := by
      rw [BitVec.toNat_sub, hd]; omega
    rw [he] at c
    exact ⟨a, by omega⟩
  · rintro ⟨a, b⟩
    have hd : (v - vm).toNat = v.toNat - vm.toNat := by rw [BitVec.toNat_sub]; omega
    have he : (len - (v - vm)).toNat = len.toNat - (v.toNat - vm.toNat) := by
      rw [BitVec.toNat_sub, hd]; omega
    rw [hd, he]
    exact ⟨a, by omega, by omega⟩

/-- Entries start in order. -/
theorem raw_sorted (hm : GuestMapped ver env L m s) {j k : Nat} (hjk : j ≤ k) (hk : k < L.count) :
    (L.ext j).vmAddr.toNat ≤ (L.ext k).vmAddr.toNat := hm.ext_ok.mono j k hjk hk

/-- The search ends at an entry of the table: the last one at or below the address, or the first if there is none. -/
theorem find_ends (L : HostLayout) (v : UInt64) (n : BitVec 64) (h0 : 0 < L.count) :
    ∃ i, i < L.count ∧ (∀ j, i < j → j < L.count → v.toNat < (L.ext j).vmAddr.toNat) ∧
      (i = 0 ∨ (L.ext i).vmAddr.toNat ≤ v.toNat) ∧
      storeFind v.toBitVec n (rawTable L L.count) = (rawEntry L i).find v.toBitVec n := by
  have key : ∀ i, i < L.count → (∀ j, i < j → j < L.count → v.toNat < (L.ext j).vmAddr.toNat) →
      (i = 0 ∨ (L.ext i).vmAddr.toNat ≤ v.toNat) →
      storeFind v.toBitVec n (rawTable L L.count) = (rawEntry L i).find v.toBitVec n := fun i hi h2 h1 => by
    have hl : i < (rawTable L L.count).length := by rwa [rawTable_length]
    rw [storeFind_at hl (by rw [rawTable_get]; exact h1) fun j hj hij => by
      rw [rawTable_get]; exact h2 j hij (by rwa [rawTable_length] at hj), rawTable_get]
  -- the last entry at or below the address, looking from the end
  have scan : ∀ d, d < L.count → (∀ j, d < j → j < L.count → v.toNat < (L.ext j).vmAddr.toNat) →
      ∃ i, i < L.count ∧ (∀ j, i < j → j < L.count → v.toNat < (L.ext j).vmAddr.toNat) ∧
        (i = 0 ∨ (L.ext i).vmAddr.toNat ≤ v.toNat) := by
    intro d
    induction d with
    | zero => exact fun h h2 => ⟨0, h, h2, .inl rfl⟩
    | succ d ih =>
      intro h h2
      by_cases hd : (L.ext (d + 1)).vmAddr.toNat ≤ v.toNat
      · exact ⟨d + 1, h, h2, .inr hd⟩
      · refine ih (by omega) fun j h3 h4 => ?_
        by_cases he : j = d + 1
        · rw [he]; exact Nat.not_le.mp hd
        · exact h2 j (by omega) h4
  obtain ⟨i, hi, h2, h1⟩ := scan (L.count - 1) (by omega) (fun j h3 h4 => by omega)
  exact ⟨i, hi, h2, h1, key i hi h2 h1⟩

theorem StoreEntry.find_hit {e : StoreEntry} {v n h : BitVec 64} (hf : e.find v n = .hit h) :
    InRegion e.vm e.len v n ∧ e.flags &&& 3 = 1 ∧ h = e.host + (v - e.vm) := by
  unfold StoreEntry.find at hf
  by_cases h1 : v.toNat < e.vm.toNat
  · rw [ite_eq_left h1] at hf; cases hf
  rw [ite_eq_right h1] at hf
  by_cases h2 : InRegion e.vm e.len v n
  · rw [ite_eq_left h2] at hf
    by_cases h3 : e.flags &&& 3 = 1
    · rw [ite_eq_left h3] at hf; injection hf with hf; exact ⟨h2, h3, hf.symm⟩
    rw [ite_eq_right h3] at hf
    by_cases h4 : e.flags &&& 3 = 2
    · rw [ite_eq_left h4] at hf; cases hf
    · rw [ite_eq_right h4] at hf; cases hf
  rw [ite_eq_right h2] at hf
  by_cases h5 : e.flags &&& 6 = 0
  · rw [ite_eq_left h5] at hf; cases hf
  · rw [ite_eq_right h5] at hf; cases hf

theorem storeFind_empty {v n : BitVec 64} (h0 : L.count = 0) : storeFind v n (rawTable L L.count) = .refuse := by
  rw [h0]; rfl

/-- **A hit is an entry that takes stores directly and holds the bytes**, and the host address is what it gives. -/
theorem find_hit {v : UInt64} {n : BitVec 64} {h : BitVec 64}
    (hf : storeFind v.toBitVec n (rawTable L L.count) = .hit h) :
    ∃ k, k < L.count ∧ (L.ext k).flags &&& 3 = 1 ∧ (L.ext k).vmAddr.toNat ≤ v.toNat ∧
      v.toNat - (L.ext k).vmAddr.toNat + n.toNat ≤ (L.ext k).len.toNat ∧
      h = (L.ext k).hostPtr + (v.toBitVec - (L.ext k).vmAddr) := by
  rcases Nat.eq_zero_or_pos L.count with h0 | h0
  · rw [storeFind_empty h0] at hf; cases hf
  obtain ⟨i, hi, _, _, e0⟩ := find_ends L v n h0
  obtain ⟨hin, hfl, hh⟩ := StoreEntry.find_hit (e0.symm.trans hf)
  obtain ⟨a, b⟩ := inRegion_nat.mp hin
  exact ⟨i, hi, hfl, a, b, hh⟩

/-- The search ends at the candidate. -/
theorem find_at {v : UInt64} (n : BitVec 64) {c : Nat} (hc : Candidate L v c) :
    storeFind v.toBitVec n (rawTable L L.count) = (rawEntry L c).find v.toBitVec n := by
  have hl : c < (rawTable L L.count).length := by rw [rawTable_length]; exact hc.lt
  rw [storeFind_at hl (.inr (by rw [rawTable_get]; exact hc.le)) fun j hj hij => by
    rw [rawTable_length] at hj
    rw [rawTable_get]; exact hc.last j hij hj, rawTable_get]

/-- **A store the guest accepts is never refused.** -/
theorem find_refuse (hm : GuestMapped ver env L m s) {v : UInt64} {n : BitVec 64} (hn : 1 ≤ n.toNat) (h8 : n.toNat ≤ 8)
    (hf : storeFind v.toBitVec n (rawTable L L.count) = .refuse) :
    ¬ GuestExtStoreOk m v n.toNat := by
  rintro ⟨i, hi, hwr, h1, h2⟩
  obtain ⟨c, hc, hh, he⟩ := hm.ext_ok.covers i hi v n.toNat hn h8 h1 (by omega)
  have hle := hc.le
  rw [find_at n hc] at hf
  have hw := (hm.ext_ok.piece c hc.lt).writable_iff
  rw [hh] at hw
  revert hf
  unfold StoreEntry.find
  have a1 : ¬ v.toBitVec.toNat < (rawEntry L c).vm.toNat := by
    show ¬ v.toNat < (L.ext c).vmAddr.toNat
    omega
  have a2 : InRegion (rawEntry L c).vm (rawEntry L c).len v.toBitVec n := inRegion_nat.mpr ⟨hle, by show v.toNat - (L.ext c).vmAddr.toNat + _ ≤ (L.ext c).len.toNat; omega⟩
  rw [ite_eq_right a1, ite_eq_left a2]
  by_cases p1 : (rawEntry L c).flags &&& 3 = 1
  · rw [ite_eq_left p1]; exact fun h => nomatch h
  · have p2 : (rawEntry L c).flags &&& 3 = 2 := (hw.mp hwr).resolve_left p1
    rw [ite_eq_right p1, ite_eq_left p2]; exact fun h => nomatch h

/-- **After a served callback the search hits.** `StoreHit` is what the host contract promises. -/
theorem find_of_storeHit {v : UInt64} {n : BitVec 64}
    (hs : L.StoreHit v n.toNat) : ∃ h, storeFind v.toBitVec n (rawTable L L.count) = .hit h := by
  obtain ⟨c, hc, hfl, h2⟩ := hs
  rw [find_at n hc]
  unfold StoreEntry.find
  have a1 : ¬ v.toBitVec.toNat < (rawEntry L c).vm.toNat := Nat.not_lt.mpr hc.le
  have a2 : InRegion (rawEntry L c).vm (rawEntry L c).len v.toBitVec n := inRegion_nat.mpr ⟨hc.le, h2⟩
  have a3 : (rawEntry L c).flags &&& 3 = 1 := hfl
  rw [ite_eq_right a1, ite_eq_left a2, ite_eq_left a3]
  exact ⟨_, rfl⟩

#trjitt_verify_axioms find_hit
#trjitt_verify_axioms find_refuse
#trjitt_verify_axioms find_of_storeHit

end Trjitt.Backend.Arm64SlowMem
