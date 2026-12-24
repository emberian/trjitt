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
open Trjitt.Backend.X64HostOracle (HostLayout GuestExtStoreOk)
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

theorem ext_vm (hm : GuestMapped ver env L m s) {i : Nat} (hi : i < m.extRegions.size) :
    (L.ext i).vmAddr.toNat = (m.extRegions[i]!).vaddr.toNat := by
  rw [(hm.ext_rel i hi).vaddr_eq]; rfl

/-- Entries start in order. -/
theorem raw_sorted (hm : GuestMapped ver env L m s) {j k : Nat} (hjk : j ≤ k) (hk : k < m.extRegions.size) :
    (L.ext j).vmAddr.toNat ≤ (L.ext k).vmAddr.toNat := by
  rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
  · exact Nat.le_refl _
  · have := hm.ext_sorted j k hlt hk
    rw [ext_vm hm (by omega), ext_vm hm hk]; omega

/-- The search ends at an entry of the table: the last one at or below the address, or the first if there is none. -/
theorem find_ends (hm : GuestMapped ver env L m s) (v : UInt64) (n : BitVec 64) (h0 : 0 < m.extRegions.size) :
    ∃ i, i < m.extRegions.size ∧ (∀ j, i < j → j < m.extRegions.size → v.toNat < (L.ext j).vmAddr.toNat) ∧
      (i = 0 ∨ (L.ext i).vmAddr.toNat ≤ v.toNat) ∧
      storeFind v.toBitVec n (rawTable L m.extRegions.size) = (rawEntry L i).find v.toBitVec n := by
  have key : ∀ i, i < m.extRegions.size → (∀ j, i < j → j < m.extRegions.size → v.toNat < (L.ext j).vmAddr.toNat) →
      (i = 0 ∨ (L.ext i).vmAddr.toNat ≤ v.toNat) →
      storeFind v.toBitVec n (rawTable L m.extRegions.size) = (rawEntry L i).find v.toBitVec n := fun i hi h2 h1 => by
    have hl : i < (rawTable L m.extRegions.size).length := by rwa [rawTable_length]
    rw [storeFind_at hl (by rw [rawTable_get]; exact h1) fun j hj hij => by
      rw [rawTable_get]; exact h2 j hij (by rwa [rawTable_length] at hj), rawTable_get]
  -- the last entry at or below the address, looking from the end
  have scan : ∀ d, d < m.extRegions.size → (∀ j, d < j → j < m.extRegions.size → v.toNat < (L.ext j).vmAddr.toNat) →
      ∃ i, i < m.extRegions.size ∧ (∀ j, i < j → j < m.extRegions.size → v.toNat < (L.ext j).vmAddr.toNat) ∧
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
  obtain ⟨i, hi, h2, h1⟩ := scan (m.extRegions.size - 1) (by omega) (fun j h3 h4 => by omega)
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

theorem storeFind_empty {v n : BitVec 64} (h0 : m.extRegions.size = 0) : storeFind v n (rawTable L m.extRegions.size) = .refuse := by
  rw [h0]; rfl

/-- **A hit is a store the guest accepts, at the host address of its first byte.** -/
theorem find_hit (hm : GuestMapped ver env L m s) {v : UInt64} {n : BitVec 64} {h : BitVec 64}
    (hf : storeFind v.toBitVec n (rawTable L m.extRegions.size) = .hit h) :
    ∃ i, i < m.extRegions.size ∧ (m.extRegions[i]!).writable = true ∧
      (L.ext i).flags &&& 3 = 1 ∧
      (L.ext i).vmAddr.toNat ≤ v.toNat ∧
      v.toNat - (L.ext i).vmAddr.toNat + n.toNat ≤ (L.ext i).len.toNat ∧
      Within (m.extRegions[i]!) v n.toNat ∧
      h = (L.ext i).hostPtr + BitVec.ofNat 64 (v.toNat - (m.extRegions[i]!).vaddr.toNat) := by
  rcases Nat.eq_zero_or_pos m.extRegions.size with h0 | h0
  · rw [storeFind_empty h0] at hf; cases hf
  obtain ⟨i, hi, _, _, e0⟩ := find_ends hm v n h0
  obtain ⟨hin, hfl, hh⟩ := StoreEntry.find_hit (e0.symm.trans hf)
  have hr := hm.ext_rel i hi
  obtain ⟨a, b⟩ := inRegion_nat.mp hin
  have a : (L.ext i).vmAddr.toNat ≤ v.toNat := a
  have b : v.toNat - (L.ext i).vmAddr.toNat + n.toNat ≤ (L.ext i).len.toNat := b
  have e := ext_vm hm hi
  have hle := hr.len_le
  refine ⟨i, hi, hr.writable_iff.mpr (.inl hfl), hfl, a, b, ⟨by omega, by omega⟩, hh.trans ?_⟩
  refine congrArg ((L.ext i).hostPtr + ·) (BitVec.eq_of_toNat_eq ?_)
  show (v.toBitVec - (L.ext i).vmAddr).toNat = _
  have hvlt := v.toBitVec.isLt
  have e2 : v.toBitVec.toNat = v.toNat := rfl
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, e2, ← e]
  omega

/-- Where the guest range of an entry holds a store, the search ends at that entry. -/
theorem find_at (hm : GuestMapped ver env L m s) {v : UInt64} {n : BitVec 64} (hn : 1 ≤ n.toNat) {i : Nat}
    (hi : i < m.extRegions.size) (h1 : (m.extRegions[i]!).vaddr.toNat ≤ v.toNat)
    (h2 : v.toNat - (m.extRegions[i]!).vaddr.toNat + n.toNat ≤ (m.extRegions[i]!).data.size) :
    storeFind v.toBitVec n (rawTable L m.extRegions.size) = (rawEntry L i).find v.toBitVec n := by
  have hl : i < (rawTable L m.extRegions.size).length := by rwa [rawTable_length]
  have e := ext_vm hm hi
  rw [storeFind_at hl (.inr (by rw [rawTable_get]; show (L.ext i).vmAddr.toNat ≤ v.toNat; omega)) fun j hj hij => by
    rw [rawTable_length] at hj
    have hs := hm.ext_sorted i j hij hj
    have e' := ext_vm hm hj
    rw [rawTable_get]; show v.toNat < (L.ext j).vmAddr.toNat; omega, rawTable_get]

/-- **A store the guest accepts is never refused.** -/
theorem find_refuse (hm : GuestMapped ver env L m s) {v : UInt64} {n : BitVec 64} (hn : 1 ≤ n.toNat)
    (hf : storeFind v.toBitVec n (rawTable L m.extRegions.size) = .refuse) :
    ¬ GuestExtStoreOk m v n.toNat := by
  rintro ⟨i, hi, hwr, h1, h2⟩
  rw [find_at hm hn hi h1 h2] at hf
  have hr := hm.ext_rel i hi
  have e := ext_vm hm hi
  have hle := hr.len_le
  revert hf
  unfold StoreEntry.find
  have a1 : ¬ v.toBitVec.toNat < (rawEntry L i).vm.toNat := by
    show ¬ v.toNat < (L.ext i).vmAddr.toNat
    omega
  rw [ite_eq_right a1]
  by_cases hin : InRegion (rawEntry L i).vm (rawEntry L i).len v.toBitVec n
  · rw [ite_eq_left hin]
    by_cases p1 : (rawEntry L i).flags &&& 3 = 1
    · rw [ite_eq_left p1]; exact fun h => nomatch h
    · have p2 : (rawEntry L i).flags &&& 3 = 2 := (hr.writable_iff.mp hwr).resolve_left p1
      rw [ite_eq_right p1, ite_eq_left p2]; exact fun h => nomatch h
  · rw [ite_eq_right hin]
    have hgrow : ¬ (rawEntry L i).flags &&& 6 = 0 := by
      intro h6
      have h4 : (L.ext i).flags &&& 4 = 0 := by
        have : (L.ext i).flags &&& 4 = ((L.ext i).flags &&& 6) &&& 4 := by
          rw [BitVec.and_assoc]; rfl
        rw [this, show (L.ext i).flags &&& 6 = 0 from h6]; rfl
      have hl := hr.len_eq h4
      refine hin (inRegion_nat.mpr ?_)
      show (L.ext i).vmAddr.toNat ≤ v.toNat ∧
        v.toNat - (L.ext i).vmAddr.toNat + n.toNat ≤ (L.ext i).len.toNat
      omega
    rw [ite_eq_right hgrow]
    exact fun h => nomatch h

/-- **After a served callback the search hits.** `StoreHit` is what the host contract promises. -/
theorem find_of_storeHit (hm : GuestMapped ver env L m s) {v : UInt64} {n : BitVec 64} (hn : 1 ≤ n.toNat)
    (hs : L.StoreHit m v n.toNat) : ∃ h, storeFind v.toBitVec n (rawTable L m.extRegions.size) = .hit h := by
  obtain ⟨i, hi, hfl, h1, h2⟩ := hs
  have e := ext_vm hm hi
  have hle := (hm.ext_rel i hi).len_le
  rw [find_at hm hn hi (by omega) (by omega)]
  unfold StoreEntry.find
  have a1 : ¬ v.toBitVec.toNat < (rawEntry L i).vm.toNat := by
    show ¬ v.toNat < (L.ext i).vmAddr.toNat
    omega
  have a2 : InRegion (rawEntry L i).vm (rawEntry L i).len v.toBitVec n := inRegion_nat.mpr ⟨h1, h2⟩
  have a3 : (rawEntry L i).flags &&& 3 = 1 := hfl
  rw [ite_eq_right a1, ite_eq_left a2, ite_eq_left a3]
  exact ⟨_, rfl⟩

/-- A host entry that takes the store directly is one the guest accepts. -/
theorem accept_of_storeHit (hm : GuestMapped ver env L m s) {v : UInt64} {n : Nat}
    (hs : L.StoreHit m v n) : GuestExtStoreOk m v n := by
  obtain ⟨i, hi, hfl, h1, h2⟩ := hs
  have e := ext_vm hm hi
  have hr := hm.ext_rel i hi
  have hle := hr.len_le
  exact ⟨i, hi, hr.writable_iff.mpr (.inl hfl), by omega, by omega⟩

#trjitt_verify_axioms find_hit
#trjitt_verify_axioms find_refuse
#trjitt_verify_axioms find_of_storeHit
#trjitt_verify_axioms accept_of_storeHit

end Trjitt.Backend.Arm64SlowMem
