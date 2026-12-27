import Trjitt.Backend.Arm64LoadHelper
import Trjitt.Backend.GuestSearch
import Trjitt.Backend.GuestStore

/-!
# Guest loads and the ARM64 lookup

The first-match model `serve` checks stack, input, heap, rodata and then the extended regions.
`load_served` compares its answer with the guest load. The current lazy helper searches by
last start and may call the host. See `loadAll_found` and `armLoadOut_memWidth` in `Arm64LoadLazy`.
-/

namespace Trjitt.Backend.Arm64SlowMem

open BitVec
open Trjitt.Sbpf Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.GuestSearch
open Trjitt.Backend.X64HostOracle (HostLayout Owner Regions regionOf)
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

theorem firstLoad_none {w : MemWidth} {v : UInt64} : ∀ {rs : List MemRegion}, (∀ r ∈ rs, ¬ Within r v w.bytes.toNat) → firstLoad w v rs = none
  | [], _ => rfl
  | r :: rs, h => by
    simp only [firstLoad, offsetOf_eq_none_iff.mpr (h r List.mem_cons_self)]
    exact firstLoad_none fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- The search over the accounts ends at the one that holds the access. -/
theorem firstLoad_ext {m : GuestMem} (hR : Regions m) {i : Nat} (hi : i < m.extRegions.size) {w : MemWidth} {v : UInt64}
    (hin : Within (m.extRegions[i]!) v w.bytes.toNat) :
    firstLoad w v m.extRegions.toList = some (readRegionBytes (m.extRegions[i]!) w (v.toNat - (m.extRegions[i]!).vaddr.toNat)) := by
  have h := GuestStore.findExtRegionIdx_of_within hR hi (len := w.bytes) (memWidth_bytes_pos w).1 hin
  unfold findExtRegionIdx at h
  rw [← findExt_go m.extRegions w v m.extRegions.toList 0 (by simp), h]

/-- A load depends on its own bytes. -/
theorem readRegionBytes_congr (w : MemWidth) {r r' : MemRegion} {o o' : Nat} (h : ∀ j, j < w.bytes.toNat → r.data.get! (o + j) = r'.data.get! (o' + j)) :
    readRegionBytes r w o = readRegionBytes r' w o' := by
  have h1 := zellicX86_ofBytesLE_eq_readRegionBytes r w o ((List.range w.bytes.toNat).map fun k => (r.data.get! (o + k)).toBitVec)
    (by simp) (fun k hk => by simp)
  have h2 := zellicX86_ofBytesLE_eq_readRegionBytes r' w o' ((List.range w.bytes.toNat).map fun k => (r.data.get! (o + k)).toBitVec)
    (by simp) (fun k hk => by simp only [List.getElem_map, List.getElem_range]; rw [h k (by simpa using hk)])
  exact UInt64.toBitVec_inj.mp (h1.symm.trans h2)

/-- What entry `k` of the table shows, as a region of its own: a part of an account. -/
def pieceRegion (L : HostLayout) (m : GuestMem) (k : Nat) : MemRegion where
  vaddr := .ofBitVec (L.ext k).vmAddr
  data := (regionOf m (L.home k)).data.extract ((L.ext k).vmAddr.toNat - (regionOf m (L.home k)).vaddr.toNat)
    ((L.ext k).vmAddr.toNat - (regionOf m (L.home k)).vaddr.toNat + (L.ext k).len.toNat)
  writable := (regionOf m (L.home k)).writable

/-- The flat regions of `m` and the entries of the table, with their host addresses under `L`, in search order. -/
def placed (L : HostLayout) (m : GuestMem) : List (MemRegion × BitVec 64) :=
  (m.stack, L.flatPtr .stack) :: (m.input, L.flatPtr .input) :: (m.heap, L.flatPtr .heap) ::
    (m.rodata, L.flatPtr .rodata) ::
    (List.range L.count).map fun k => (pieceRegion L m k, (L.ext k).hostPtr)

variable {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : ArmState}

theorem GuestMapped.regions {P : HostLayout → GuestMem → Prop} (hm : GuestMapped ver env L m s P) : Regions m :=
  ⟨hm.flat_vaddr, hm.flat_size, hm.ext_sorted, hm.ext_nowrap, hm.ext_flat_disj⟩

theorem piece_size {P : HostLayout → GuestMem → Prop} [X64HostOracle.ReadableTable P] (hm : GuestMapped ver env L m s P) {k : Nat} (hk : k < L.count) : (pieceRegion L m k).data.size = (L.ext k).len.toNat := by
  have p := (X64HostOracle.ReadableTable.piece hm.ext_ok) k hk
  have h1 := p.lo
  have h2 := p.hi
  show ((regionOf m (L.home k)).data.extract _ _).size = _
  rw [ByteArray.size_extract]; omega

theorem piece_get {P : HostLayout → GuestMem → Prop} [X64HostOracle.ReadableTable P] (hm : GuestMapped ver env L m s P) {k : Nat} (hk : k < L.count) {i : Nat} (hi : i < (L.ext k).len.toNat) :
    (pieceRegion L m k).data.get! i = (regionOf m (L.home k)).data.get! ((L.ext k).vmAddr.toNat - (regionOf m (L.home k)).vaddr.toNat + i) := by
  have hz := piece_size hm hk
  have p := (X64HostOracle.ReadableTable.piece hm.ext_ok) k hk
  have h1 := p.lo
  have h2 := p.hi
  show ((regionOf m (L.home k)).data.extract _ _).data[i]! = (regionOf m (L.home k)).data.data[_]!
  rw [getElem!_pos _ i (by show i < (pieceRegion L m k).data.size; omega), getElem!_pos (regionOf m (L.home k)).data.data _ (by show _ < (regionOf m (L.home k)).data.size; omega)]
  simp [ByteArray.data_extract]

/-- Every region's bytes are in step with the host. -/
theorem owner_sync {P : HostLayout → GuestMem → Prop} (hm : GuestMapped ver env L m s P) {o : Owner} (ho : o.Valid m) {i : Nat} (hi : i < (regionOf m o).data.size) :
    s.mem (L.base o + BitVec.ofNat 64 i) = ((regionOf m o).data.get! i).toBitVec := by
  cases o with
  | flat rid => exact hm.flat_sync rid i hi
  | table => exact absurd hi (Nat.not_lt_zero i)
  | ext j => exact hm.ext_sync j i ho hi

/-- No region wraps. -/
theorem region_nowrap {P : HostLayout → GuestMem → Prop} (hm : GuestMapped ver env L m s P) {o : Owner} (ho : o.Valid m) :
    (regionOf m o).vaddr.toNat + (regionOf m o).data.size ≤ 2 ^ 64 := by
  cases o with
  | flat rid =>
    show (getRegion m rid).vaddr.toNat + (getRegion m rid).data.size ≤ _
    by_cases hr : rid = .rodata
    · subst hr; exact hm.rodata_nowrap
    · have h1 := hm.flat_size rid hr
      have h2 := X64StoreFaultGuest.flatBase_toNat rid
      have h3 : X64StoreFaultGuest.flatTag rid ≤ 4 := by cases rid <;> decide
      rw [hm.flat_vaddr rid hr, h2]; omega
  | table => show (0 : UInt64).toNat + 0 ≤ _; decide
  | ext i => exact hm.ext_nowrap i ho

theorem placed_sized {P : HostLayout → GuestMem → Prop} [X64HostOracle.ReadableTable P] (hm : GuestMapped ver env L m s P) :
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
  · have hz := piece_size hm hi
    have h1 := ((X64HostOracle.ReadableTable.piece hm.ext_ok) i hi).hi
    have h2 := region_nowrap hm ((X64HostOracle.ReadableTable.home hm.ext_ok) i hi).1
    have h3 := (L.ext i).len.isLt
    refine ⟨?_, by dsimp only; omega⟩
    show (L.ext i).vmAddr.toNat + (pieceRegion L m i).data.size ≤ _
    omega

/-- Every placed region is byte-synced at its host address. -/
theorem placed_synced {P : HostLayout → GuestMem → Prop} [X64HostOracle.ReadableTable P] (hm : GuestMapped ver env L m s P) :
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
    have hi : i < (L.ext j).len.toNat := by rw [← piece_size hm hj]; exact hi
    have p := (X64HostOracle.ReadableTable.piece hm.ext_ok) j hj
    have h1 := p.lo
    have h2 := p.hi
    show s.mem ((L.ext j).hostPtr + BitVec.ofNat 64 i) = _
    rw [p.host, piece_get hm hj hi]
    show s.mem (L.base (L.home j) + BitVec.ofNat 64 _ + BitVec.ofNat 64 i) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact owner_sync hm ((X64HostOracle.ReadableTable.home hm.ext_ok) j hj).1 (by omega)

/-- **The search over flat regions and entries reads what the guest reads**: every entry shows the account's own bytes, and an access
    inside an account lies in some entry. -/
theorem firstLoad_placed (hm : GuestMapped ver env L m s) (w : MemWidth) (v : UInt64) :
    firstLoad w v ((placed L m).map (·.1)) = m.load w v := by
  have hR := GuestMapped.regions hm
  have pos := (memWidth_bytes_pos w).1
  -- the entries
  have ext : ∀ ks : List Nat, (∀ k ∈ ks, k < L.count) → (∀ rid, (getRegion m rid).offsetOf v w.bytes = none) →
      firstLoad w v (ks.map (pieceRegion L m)) = none ∧ (∀ k ∈ ks, ¬ Within (pieceRegion L m k) v w.bytes.toNat) ∨
      firstLoad w v (ks.map (pieceRegion L m)) = firstLoad w v m.extRegions.toList := by
    intro ks
    induction ks with
    | nil => exact fun _ _ => .inl ⟨rfl, fun _ h => nomatch h⟩
    | cons k ks ih =>
      intro hk hflat
      by_cases h : Within (pieceRegion L m k) v w.bytes.toNat
      · refine .inr ?_
        have hk' := hk k List.mem_cons_self
        have p := hm.ext_ok.piece k hk'
        have hh := hm.ext_ok.home k hk'
        have hz := piece_size hm hk'
        obtain ⟨a1, a2⟩ := h
        have a1 : (L.ext k).vmAddr.toNat ≤ v.toNat := a1
        have a2 : v.toNat - (L.ext k).vmAddr.toNat + w.bytes.toNat ≤ (L.ext k).len.toNat := by rw [← hz]; exact a2
        have h1 := p.lo
        have h2 := p.hi
        have hin : Within (regionOf m (L.home k)) v w.bytes.toNat := ⟨by omega, by omega⟩
        simp only [List.map_cons, firstLoad, offsetOf_eq_some_iff.mpr ⟨(⟨a1, by rw [hz]; exact a2⟩ : Within (pieceRegion L m k) v w.bytes.toNat), rfl⟩]
        cases e : L.home k with
        | table => exact absurd e hh.2.1
        | flat rid => rw [e] at hin; exact absurd hin (offsetOf_eq_none_iff.mp (hflat rid))
        | ext i =>
          rw [e] at hin hh
          rw [firstLoad_ext hR hh.1 hin]
          refine congrArg some (readRegionBytes_congr w fun j hj => ?_)
          show (pieceRegion L m k).data.get! (v.toNat - (L.ext k).vmAddr.toNat + j) = _
          rw [piece_get hm hk' (by omega), e]
          simp only [regionOf]
          rw [e] at h1
          simp only [regionOf] at h1
          congr 1; omega
      · simp only [List.map_cons, firstLoad, offsetOf_eq_none_iff.mpr h]
        rcases ih (fun x hx => hk x (List.mem_cons_of_mem _ hx)) hflat with ⟨h1, h2⟩ | h1
        · exact .inl ⟨h1, fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ h) (h2 x)⟩
        · exact .inr h1
  rw [load_eq_first]
  simp only [placed, List.map_cons, List.map_map, firstLoad]
  cases h1 : m.stack.offsetOf v w.bytes with
  | some _ => rfl
  | none =>
  cases h2 : m.input.offsetOf v w.bytes with
  | some _ => rfl
  | none =>
  cases h3 : m.heap.offsetOf v w.bytes with
  | some _ => rfl
  | none =>
  cases h4 : m.rodata.offsetOf v w.bytes with
  | some _ => rfl
  | none =>
  simp only
  rcases ext (List.range L.count) (fun k hk => List.mem_range.mp hk) (fun rid => by cases rid <;> assumption) with ⟨e, h⟩ | e
  · refine Eq.trans e (Eq.symm (firstLoad_none fun r hr hin => ?_))
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi' : i < m.extRegions.size := by simpa using hi
    have er : m.extRegions.toList[i] = m.extRegions[i]! := by rw [getElem!_pos m.extRegions i hi']; simp
    rw [er] at hin
    obtain ⟨b1, b2⟩ := hin
    obtain ⟨k, c, hh, he⟩ := hm.ext_ok.covers i hi' v w.bytes.toNat pos (X64StoreFaultGuest.memWidth_bytes_le w) b1 (by omega)
    refine h k (List.mem_range.mpr c.lt) ⟨c.le, ?_⟩
    rw [piece_size hm c.lt]
    have := c.le
    show v.toNat - (L.ext k).vmAddr.toNat + _ ≤ _
    omega
  · exact e

/-- For each address and width, failure of the wrap-checked first-match lookup implies
    guest failure. A match identifies the guest bytes and the host address of their first byte. -/
theorem load_served (hm : GuestMapped ver env L m s) (w : MemWidth) (v : UInt64) :
    match (if 2 ^ 64 ≤ v.toBitVec.toNat + (BitVec.ofNat 64 w.bytes.toNat - 1#64).toNat then none
      else serve ((placed L m).map entryOf) v.toBitVec (BitVec.ofNat 64 w.bytes.toNat)) with
    | none => m.load w v = none
    | some e => ∃ p ∈ placed L m, e = entryOf p ∧ Within p.1 v w.bytes.toNat ∧
        m.load w v = some (readRegionBytes p.1 w (v.toNat - p.1.vaddr.toNat)) ∧
        e.host + (v.toBitVec - e.vm) = p.2 + BitVec.ofNat 64 (v.toNat - p.1.vaddr.toNat) := by
  have hn : (BitVec.ofNat 64 w.bytes.toNat - 1#64).toNat = w.bytes.toNat - 1 := by cases w <;> rfl
  have hsz := placed_sized hm
  rw [hn, ← firstLoad_placed hm]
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
