import Trjitt.Backend.Arm64StoreFind
import Trjitt.Backend.Arm64GuestTables

/-!
# The store walk against the guest's ext regions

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

/-- The host's table from entry `j` on. -/
def rawFrom (L : HostLayout) (size j : Nat) : List StoreEntry :=
  (List.range' j (size - j)).map (rawEntry L)

theorem rawFrom_cons {size j : Nat} (hj : j < size) :
    rawFrom L size j = rawEntry L j :: rawFrom L size (j + 1) := by
  unfold rawFrom
  rw [show size - j = (size - (j + 1)) + 1 by omega, List.range'_succ, List.map_cons]

theorem rawFrom_nil {size : Nat} : rawFrom L size size = [] := by simp [rawFrom]

theorem rawFrom_head {size j : Nat} :
    (rawFrom L size j).head?.map (·.vm) = if j < size then some (L.ext j).vmAddr else none := by
  by_cases h : j < size
  · rw [rawFrom_cons h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, rawFrom, show size - j = 0 by omega]; rfl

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

theorem verdict_hit {vm len v n : BitVec 64} {fl : BitVec 32} {o : Option (BitVec 64)}
    (h : verdict vm len v n fl o = .hit) : InRegion vm len v n ∧ fl &&& 3 = 1 := by
  unfold verdict at h
  by_cases h1 : v.toNat < vm.toNat
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h2 : InRegion vm len v n
  · rw [ite_eq_left h2] at h
    by_cases h3 : fl &&& 3 = 1
    · exact ⟨h2, h3⟩
    rw [ite_eq_right h3] at h
    by_cases h4 : fl &&& 3 = 2
    · rw [ite_eq_left h4] at h; cases h
    · rw [ite_eq_right h4] at h; cases h
  rw [ite_eq_right h2] at h
  by_cases h5 : fl &&& 6 = 0
  · rw [ite_eq_left h5] at h; cases h
  rw [ite_eq_right h5] at h
  cases o with
  | none => cases h
  | some a =>
    by_cases h6 : v.toNat < a.toNat
    · simp only [h6, ↓reduceIte] at h; cases h
    · simp only [h6, ↓reduceIte] at h; cases h

/-- **A hit is a store the guest accepts, at the host address of its first byte.** -/
theorem find_hit (hm : GuestMapped ver env L m s) {v : UInt64} {n : BitVec 64} {h : BitVec 64} :
    ∀ (k j : Nat), k = m.extRegions.size - j → j ≤ m.extRegions.size →
      storeFind v.toBitVec n (rawFrom L m.extRegions.size j) = .hit h →
      ∃ i, i < m.extRegions.size ∧ (m.extRegions[i]!).writable = true ∧
        (L.ext i).flags &&& 3 = 1 ∧
        (L.ext i).vmAddr.toNat ≤ v.toNat ∧
        v.toNat - (L.ext i).vmAddr.toNat + n.toNat ≤ (L.ext i).len.toNat ∧
        Within (m.extRegions[i]!) v n.toNat ∧
        h = (L.ext i).hostPtr + BitVec.ofNat 64 (v.toNat - (m.extRegions[i]!).vaddr.toNat) := by
  intro k
  induction k with
  | zero =>
    intro j hk hj hf
    rw [show j = m.extRegions.size by omega, rawFrom_nil] at hf
    cases hf
  | succ k ih =>
    intro j hk hj hf
    have hlt : j < m.extRegions.size := by omega
    rw [rawFrom_cons hlt] at hf
    unfold storeFind at hf
    split at hf
    · rename_i hv
      injection hf with hf
      obtain ⟨hin, hfl⟩ := verdict_hit hv
      have hr := hm.ext_rel j hlt
      obtain ⟨a, b⟩ := inRegion_nat.mp hin
      have a : (L.ext j).vmAddr.toNat ≤ v.toNat := a
      have b : v.toNat - (L.ext j).vmAddr.toNat + n.toNat ≤ (L.ext j).len.toNat := b
      have e := ext_vm hm hlt
      have hle := hr.len_le
      refine ⟨j, hlt, hr.writable_iff.mpr (.inl hfl), hfl, a, b, ⟨by omega, by omega⟩, hf.symm.trans ?_⟩
      refine congrArg ((L.ext j).hostPtr + ·) (BitVec.eq_of_toNat_eq ?_)
      show (v.toBitVec - (L.ext j).vmAddr).toNat = _
      have hvlt := v.toBitVec.isLt
      have e2 : v.toBitVec.toNat = v.toNat := rfl
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, e2, ← e]
      omega
    · cases hf
    · cases hf
    · exact ih (j + 1) (by omega) (by omega) hf

/-- The search passes over every entry below one whose guest range holds the store. -/
theorem find_skip (hm : GuestMapped ver env L m s) {v : UInt64} {n : BitVec 64} (hn : 1 ≤ n.toNat) {i : Nat}
    (hi : i < m.extRegions.size) (h1 : (m.extRegions[i]!).vaddr.toNat ≤ v.toNat) :
    storeFind v.toBitVec n (rawFrom L m.extRegions.size 0) = storeFind v.toBitVec n (rawFrom L m.extRegions.size i) := by
  have e2 : v.toBitVec.toNat = v.toNat := rfl
  -- every earlier entry is passed over
  have skip : ∀ j, j < i → storeFind v.toBitVec n (rawFrom L m.extRegions.size j) =
      storeFind v.toBitVec n (rawFrom L m.extRegions.size (j + 1)) := by
    intro j hj
    have hjs : j < m.extRegions.size := by omega
    have hs := hm.ext_sorted j i hj hi
    have e := ext_vm hm hjs
    have hle := (hm.ext_rel j hjs).len_le
    rw [rawFrom_cons hjs]
    conv => lhs; unfold storeFind
    have hvd : verdict (rawEntry L j).vm (rawEntry L j).len v.toBitVec n (rawEntry L j).flags
        ((rawFrom L m.extRegions.size (j + 1)).head?.map (·.vm)) = .next := by
      unfold verdict
      have a1 : ¬ v.toBitVec.toNat < (rawEntry L j).vm.toNat := by
        show ¬ v.toBitVec.toNat < (L.ext j).vmAddr.toNat
        omega
      have a2 : ¬ InRegion (rawEntry L j).vm (rawEntry L j).len v.toBitVec n := by
        intro hin
        obtain ⟨_, b⟩ := inRegion_nat.mp hin
        have b : v.toBitVec.toNat - (L.ext j).vmAddr.toNat + n.toNat ≤ (L.ext j).len.toNat := b
        omega
      rw [ite_eq_right a1, ite_eq_right a2]
      by_cases h6 : (rawEntry L j).flags &&& 6 = 0
      · rw [ite_eq_left h6]
      · have hl : j + 1 < m.extRegions.size := by omega
        rw [ite_eq_right h6, rawFrom_head, ite_eq_left hl]
        have hnext : (m.extRegions[j + 1]!).vaddr.toNat ≤ (m.extRegions[i]!).vaddr.toNat := by
          by_cases he : j + 1 = i
          · rw [he]; exact Nat.le_refl _
          · have := hm.ext_sorted (j + 1) i (by omega) hi
            omega
        have e' := ext_vm hm hl
        have hva : ¬ v.toBitVec.toNat < (L.ext (j + 1)).vmAddr.toNat := by omega
        simp only [hva, ↓reduceIte]
    rw [hvd]
  have down : ∀ k, k ≤ i → storeFind v.toBitVec n (rawFrom L m.extRegions.size (i - k)) =
      storeFind v.toBitVec n (rawFrom L m.extRegions.size i) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [skip (i - (k + 1)) (by omega), show i - (k + 1) + 1 = i - k by omega]
      exact ih (by omega)
  have := down i (Nat.le_refl i)
  rwa [Nat.sub_self] at this

/-- **A store the guest accepts is never refused.** -/
theorem find_refuse (hm : GuestMapped ver env L m s) {v : UInt64} {n : BitVec 64} (hn : 1 ≤ n.toNat)
    (hf : storeFind v.toBitVec n (rawFrom L m.extRegions.size 0) = .refuse) :
    ¬ GuestExtStoreOk m v n.toNat := by
  rintro ⟨i, hi, hwr, h1, h2⟩
  have e2 : v.toBitVec.toNat = v.toNat := rfl
  -- the deciding entry is not refused
  have here : storeFind v.toBitVec n (rawFrom L m.extRegions.size i) ≠ .refuse := by
    rw [rawFrom_cons hi]
    have hr := hm.ext_rel i hi
    have e := ext_vm hm hi
    have hle := hr.len_le
    unfold storeFind verdict
    have a1 : ¬ v.toBitVec.toNat < (rawEntry L i).vm.toNat := by
      show ¬ v.toBitVec.toNat < (L.ext i).vmAddr.toNat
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
        show (L.ext i).vmAddr.toNat ≤ v.toBitVec.toNat ∧
          v.toBitVec.toNat - (L.ext i).vmAddr.toNat + n.toNat ≤ (L.ext i).len.toNat
        omega
      rw [ite_eq_right hgrow, rawFrom_head]
      by_cases hl : i + 1 < m.extRegions.size
      · rw [ite_eq_left hl]
        have hs := hm.ext_sorted i (i + 1) (by omega) hl
        have e' := ext_vm hm hl
        have hva : v.toBitVec.toNat < (L.ext (i + 1)).vmAddr.toNat := by omega
        simp only [hva, ↓reduceIte]
        exact fun h => nomatch h
      · rw [ite_eq_right hl]
        exact fun h => nomatch h
  rw [find_skip hm hn hi h1] at hf
  exact here hf

/-- **After a served callback the search hits.** `StoreHit` is what the host contract promises. -/
theorem find_of_storeHit (hm : GuestMapped ver env L m s) {v : UInt64} {n : BitVec 64} (hn : 1 ≤ n.toNat)
    (hs : L.StoreHit m v n.toNat) : ∃ h, storeFind v.toBitVec n (rawFrom L m.extRegions.size 0) = .hit h := by
  obtain ⟨i, hi, hfl, h1, h2⟩ := hs
  have e := ext_vm hm hi
  rw [find_skip hm hn hi (by omega), rawFrom_cons hi]
  unfold storeFind verdict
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
