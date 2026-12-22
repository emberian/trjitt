import Trjitt.Backend.Arm64LoadHelper
import Trjitt.Backend.GuestSearch
import Trjitt.Backend.X64StoreFaultGuest

/-!
# Guest loads and the ARM64 lookup

The guest semantics and the load helper search the same regions in the same order: stack, input,
heap, rodata, then the ext regions. `load_served` states that they agree on every access.
-/

namespace Trjitt.Backend.Arm64SlowMem

open BitVec
open Trjitt.Sbpf Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.GuestSearch
open Trjitt.Backend.X64HostOracle (HostLayout)
open Trjitt.Backend.X64StoreFaultGuest (Within offsetOf_eq_some_iff offsetOf_eq_none_iff)

/-! ## Agreement -/

/-- A guest region and the host address of its first byte, as a table entry. -/
def entryOf (p : MemRegion × BitVec 64) : Entry :=
  ⟨p.1.vaddr.toBitVec, BitVec.ofNat 64 p.1.data.size, p.2⟩

/-- The region neither wraps nor fills the address space. -/
def Sized (r : MemRegion) : Prop := r.vaddr.toNat + r.data.size ≤ 2 ^ 64 ∧ r.data.size < 2 ^ 64

theorem inRegion_iff {p : MemRegion × BitVec 64} (hs : Sized p.1) (v : UInt64) {n : Nat} (hn : n < 2 ^ 64) :
    InRegion (entryOf p).vm (entryOf p).len v.toBitVec (BitVec.ofNat 64 n) ↔ Within p.1 v n := by
  have hv := v.toBitVec.isLt
  have hb := p.1.vaddr.toBitVec.isLt
  have hz : p.1.data.size < 2 ^ 64 := hs.2
  have e1 : p.1.vaddr.toBitVec.toNat = p.1.vaddr.toNat := rfl
  have e2 : v.toBitVec.toNat = v.toNat := rfl
  unfold InRegion Within entryOf
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hs.2, e1, e2]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hd : (v.toBitVec - p.1.vaddr.toBitVec).toNat = v.toNat - p.1.vaddr.toNat := by
      rw [BitVec.toNat_sub, e1, e2]; omega
    rw [hd] at h2
    have hd2 : (BitVec.ofNat 64 p.1.data.size - (v.toBitVec - p.1.vaddr.toBitVec)).toNat =
        p.1.data.size - (v.toNat - p.1.vaddr.toNat) := by
      rw [BitVec.toNat_sub, hd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs.2]; omega
    rw [hd2] at h3
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    have hd : (v.toBitVec - p.1.vaddr.toBitVec).toNat = v.toNat - p.1.vaddr.toNat := by
      rw [BitVec.toNat_sub, e1, e2]; omega
    have hd2 : (BitVec.ofNat 64 p.1.data.size - (v.toBitVec - p.1.vaddr.toBitVec)).toNat =
        p.1.data.size - (v.toNat - p.1.vaddr.toNat) := by
      rw [BitVec.toNat_sub, hd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs.2]; omega
    rw [hd, hd2]
    exact ⟨h1, by omega, by omega⟩

theorem width_toNat (w : MemWidth) : (BitVec.ofNat 64 w.bytes.toNat).toNat = w.bytes.toNat := by
  cases w <;> rfl

/-- The host search and the guest search stop at the same region. -/
theorem search_agree (w : MemWidth) (v : UInt64) :
    ∀ ps : List (MemRegion × BitVec 64), (∀ p ∈ ps, Sized p.1) →
      match serve (ps.map entryOf) v.toBitVec (BitVec.ofNat 64 w.bytes.toNat) with
      | none => firstLoad w v (ps.map (·.1)) = none
      | some e => ∃ p ∈ ps, e = entryOf p ∧ Within p.1 v w.bytes.toNat ∧
          firstLoad w v (ps.map (·.1)) = some (readRegionBytes p.1 w (v.toNat - p.1.vaddr.toNat)) := by
  intro ps
  induction ps with
  | nil => intro _; rfl
  | cons p ps ih =>
    intro hs
    have hw : w.bytes.toNat < 2 ^ 64 := by cases w <;> decide
    have iff := inRegion_iff (hs p (by simp)) v hw
    have ih := ih (fun q hq => hs q (by simp [hq]))
    unfold serve at ih ⊢
    by_cases h : Within p.1 v w.bytes.toNat
    · simp only [List.map_cons, List.find?_cons, iff.mpr h, decide_true]
      refine ⟨p, by simp, rfl, h, ?_⟩
      simp only [firstLoad, offsetOf_eq_some_iff.mpr ⟨h, rfl⟩]
    · have hoff : p.1.offsetOf v w.bytes = none := offsetOf_eq_none_iff.mpr h
      have hno : ¬ InRegion (entryOf p).vm (entryOf p).len v.toBitVec (BitVec.ofNat 64 w.bytes.toNat) :=
        fun hc => h (iff.mp hc)
      simp only [List.map_cons, List.find?_cons, hno, decide_false, firstLoad, hoff]
      split at ih <;> rename_i hf <;> simp only [hf]
      · exact ih
      · obtain ⟨q, hq, rest⟩ := ih
        exact ⟨q, by simp [hq], rest⟩

/-- A wrapping access is inside no region. -/
theorem firstLoad_wrap (w : MemWidth) (v : UInt64) (hv : 2 ^ 64 ≤ v.toNat + (w.bytes.toNat - 1)) :
    ∀ rs : List MemRegion, (∀ r ∈ rs, Sized r) → firstLoad w v rs = none := by
  intro rs
  induction rs with
  | nil => intro _; rfl
  | cons r rs ih =>
    intro hs
    have hn := (memWidth_bytes_pos w).1
    have h : ¬ Within r v w.bytes.toNat := by
      rintro ⟨h1, h2⟩
      have := (hs r (by simp)).1
      omega
    simp only [firstLoad, offsetOf_eq_none_iff.mpr h]
    exact ih (fun q hq => hs q (by simp [hq]))

/-- The regions of `m` with their host addresses under `L`, in search order. -/
def placed (L : HostLayout) (m : GuestMem) : List (MemRegion × BitVec 64) :=
  (m.stack, L.flatPtr .stack) :: (m.input, L.flatPtr .input) :: (m.heap, L.flatPtr .heap) ::
    (m.rodata, L.flatPtr .rodata) ::
    (List.range m.extRegions.size).map fun i => (m.extRegions[i]!, (L.ext i).hostPtr)

theorem placed_regions (L : HostLayout) (m : GuestMem) :
    (placed L m).map (·.1) = m.stack :: m.input :: m.heap :: m.rodata :: m.extRegions.toList := by
  simp only [placed, List.map_cons, List.map_map]
  congr 4
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < m.extRegions.size := by simpa using h2
    simp [getElem!_pos m.extRegions i hi]

variable {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : ArmState}

theorem placed_sized (hm : GuestMapped ver env L m s) (hL : L.Fixed m) :
    ∀ p ∈ placed L m, Sized p.1 := by
  have f1 := hm.flat_vaddr .stack (by decide)
  have f2 := hm.flat_vaddr .input (by decide)
  have f3 := hm.flat_vaddr .heap (by decide)
  have z1 := hm.flat_size .stack (by decide)
  have z2 := hm.flat_size .input (by decide)
  have z3 := hm.flat_size .heap (by decide)
  simp only [getRegion] at f1 f2 f3 z1 z2 z3
  intro p hp
  simp only [placed, List.mem_cons, List.mem_map, List.mem_range] at hp
  rcases hp with rfl | rfl | rfl | rfl | ⟨i, hi, rfl⟩
  · refine ⟨?_, by dsimp only; omega⟩
    dsimp only; rw [f1]; simp only [X64HostOracle.flatBase]
    have : (0x200000000 : UInt64).toNat = 0x200000000 := rfl
    omega
  · refine ⟨?_, by dsimp only; omega⟩
    dsimp only; rw [f2]; simp only [X64HostOracle.flatBase]
    have : (0x400000000 : UInt64).toNat = 0x400000000 := rfl
    omega
  · refine ⟨?_, by dsimp only; omega⟩
    dsimp only; rw [f3]; simp only [X64HostOracle.flatBase]
    have : (0x300000000 : UInt64).toNat = 0x300000000 := rfl
    omega
  · exact ⟨hm.rodata_nowrap, Nat.lt_of_le_of_lt hm.rodata_size (by decide)⟩
  · refine ⟨hm.ext_nowrap i hi, ?_⟩
    rw [← (hm.ext_rel i hi).len_eq (hL i hi)]
    exact (L.ext i).len.isLt

/-- Every placed region is byte-synced at its host address. -/
theorem placed_synced (hm : GuestMapped ver env L m s) (hL : L.Fixed m) :
    ∀ p ∈ placed L m, ∀ i, i < p.1.data.size →
      s.mem (p.2 + BitVec.ofNat 64 i) = (p.1.data.get! i).toBitVec := by
  intro p hp
  simp only [placed, List.mem_cons, List.mem_map, List.mem_range] at hp
  rcases hp with rfl | rfl | rfl | rfl | ⟨j, hj, rfl⟩
  · exact hm.flat_sync .stack
  · exact hm.flat_sync .input
  · exact hm.flat_sync .heap
  · exact hm.flat_sync .rodata
  · intro i hi
    exact (hm.ext_rel j hj).synced i (by rw [(hm.ext_rel j hj).len_eq (hL j hj)]; exact hi)

/-- **The lookup is the guest's translation.** For every address and width, the helper's search
    refuses exactly the loads the guest faults on, and otherwise names the region the guest reads
    and the host address of the first byte. -/
theorem load_served (hm : GuestMapped ver env L m s) (hL : L.Fixed m) (w : MemWidth) (v : UInt64) :
    match (if 2 ^ 64 ≤ v.toBitVec.toNat + (BitVec.ofNat 64 w.bytes.toNat - 1#64).toNat then none
      else serve ((placed L m).map entryOf) v.toBitVec (BitVec.ofNat 64 w.bytes.toNat)) with
    | none => m.load w v = none
    | some e => ∃ p ∈ placed L m, e = entryOf p ∧ Within p.1 v w.bytes.toNat ∧
        m.load w v = some (readRegionBytes p.1 w (v.toNat - p.1.vaddr.toNat)) ∧
        e.host + (v.toBitVec - e.vm) = p.2 + BitVec.ofNat 64 (v.toNat - p.1.vaddr.toNat) := by
  have hn : (BitVec.ofNat 64 w.bytes.toNat - 1#64).toNat = w.bytes.toNat - 1 := by cases w <;> rfl
  have hreg := placed_regions L m
  have hsz := placed_sized hm hL
  rw [hn, load_eq_first, ← hreg]
  by_cases hov : 2 ^ 64 ≤ v.toBitVec.toNat + (w.bytes.toNat - 1)
  · rw [ite_eq_left hov]
    refine firstLoad_wrap w v hov _ fun r hr => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact hsz p hp
  rw [ite_eq_right hov]
  have h := search_agree w v (placed L m) hsz
  revert h
  cases serve ((placed L m).map entryOf) v.toBitVec (BitVec.ofNat 64 w.bytes.toNat) with
  | none => exact id
  | some e =>
    rintro ⟨p, hp, rfl, hin, hl⟩
    refine ⟨p, hp, rfl, hin, hl, congrArg (p.2 + ·) ?_⟩
    apply BitVec.eq_of_toNat_eq
    have h1 := hin.1
    have hv := v.toBitVec.isLt
    have hb := p.1.vaddr.toBitVec.isLt
    have e1 : p.1.vaddr.toBitVec.toNat = p.1.vaddr.toNat := rfl
    have e2 : v.toBitVec.toNat = v.toNat := rfl
    simp only [entryOf, BitVec.toNat_sub, BitVec.toNat_ofNat, e1, e2]
    omega

#trjitt_verify_axioms search_agree
#trjitt_verify_axioms load_served

end Trjitt.Backend.Arm64SlowMem
