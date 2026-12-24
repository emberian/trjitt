import Trjitt.Backend.X64Adequacy
import Trjitt.Backend.RegionTable

/-!
# Where a host may keep a transaction's memory

`TxMem` is guest memory as the C interface takes it: four flat regions and mapped accounts, all with contents. `TxPlaces` says where in
the host's address space each region, the region table and each account lies, and what the table shows: its entries are pieces of regions. An
account may be shown in several pieces that overlap, and the table may list a flat region again. Nothing is fixed: a target asks that the
table serves the guest (`TableOk`), and that the spans lie in user space and do not overlap, together with its own spans (image, context,
native stack).

The host's memory is a list of spans with their contents. `lookupByte_of_mem`: in a list of disjoint spans each holds its own.
-/

namespace Trjitt.Backend

open Trjitt.Sbpf
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64Adequacy
open ZellicX86 (Addr Byte)

/-- **Guest memory as the C API takes it.** Accounts are sorted, apart from each other and from the flat regions, and
    at most 4 GiB each. -/
structure TxMem (ver : Version) (m : GuestMem) : Prop where
  rodata : ver.lowerRodataVaddr = true → m.rodata.vaddr = 0
  low    : m.rodata.vaddr.toNat + m.rodata.data.size ≤ 2 * 2 ^ 32
  ro     : m.rodata.writable = false
  stack  : m.stack.vaddr = 0x200000000
  heap   : m.heap.vaddr = 0x300000000
  input  : m.input.vaddr = 0x400000000
  size   : ∀ rid, (getRegion m rid).data.size ≤ 2 ^ 32
  count  : m.extRegions.size ≤ 2048
  extLen : ∀ i, i < m.extRegions.size → (m.extRegions[i]!).data.size ≤ 2 ^ 32
  sorted : ∀ i j, i < j → j < m.extRegions.size →
    (m.extRegions[i]!).vaddr.toNat + (m.extRegions[i]!).data.size ≤ (m.extRegions[j]!).vaddr.toNat
  nowrap : ∀ i, i < m.extRegions.size → (m.extRegions[i]!).vaddr.toNat + (m.extRegions[i]!).data.size ≤ 2 ^ 64
  apart  : ∀ i, i < m.extRegions.size → ∀ rid, guestDisjoint (m.extRegions[i]!) (getRegion m rid)

/-- An entry of the region table: `len` bytes from offset `off` of the region `home`. -/
structure Show where
  home  : Owner
  off   : Nat
  len   : Nat
  flags : BitVec 32

/-- Host addresses of the flat regions, of the region table and of each account, and the entries of the table. Stores to a flat region go
    straight to the part below `opened`, if the region may be written. -/
structure TxPlaces where
  flat    : MemRegionId → Addr
  opened  : MemRegionId → Nat
  table   : Addr
  account : Nat → Addr
  count   : Nat
  shows   : Nat → Show

namespace TxPlaces

/-- Where the bytes of a region start. -/
def base (Q : TxPlaces) : Owner → Addr
  | .flat rid => Q.flat rid
  | .table => Q.table
  | .ext i => Q.account i

/-- Entry `k` of the table. -/
def entry (Q : TxPlaces) (m : GuestMem) (k : Nat) : ExtEntry where
  vmAddr := (regionOf m (Q.shows k).home).vaddr.toBitVec + BitVec.ofNat 64 (Q.shows k).off
  len := BitVec.ofNat 64 (Q.shows k).len
  hostPtr := (Q.base (Q.shows k).home).add (Q.shows k).off
  flags := (Q.shows k).flags

def layout (Q : TxPlaces) (m : GuestMem) : HostLayout :=
  ⟨Q.flat, fun rid => openLen (getRegion m rid) (Q.opened rid), Q.account, Q.table, Q.count, Q.entry m, fun k => (Q.shows k).home⟩

/-- The span of a region, of the table or of an account. -/
def span (Q : TxPlaces) (m : GuestMem) : Owner → HostSpan
  | .flat rid => ⟨Q.flat rid, (getRegion m rid).data.size⟩
  | .table => ⟨Q.table, 32 * Q.count⟩
  | .ext i => ⟨Q.account i, (m.extRegions[i]!).data.size⟩

/-- A store to account `i` may still have to ask the host. -/
def pendingB (Q : TxPlaces) (i : Nat) : Bool := (List.range Q.count).any fun k => decide ((Q.shows k).home = .ext i) && ((Q.shows k).flags &&& 3 == 2)

theorem pendingB_iff {Q : TxPlaces} {m : GuestMem} {i : Nat} : Q.pendingB i = true ↔ (Q.layout m).Pending i := by
  unfold pendingB HostLayout.Pending
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact Iff.rfl

end TxPlaces

def entryWord (e : ExtEntry) (k : Nat) : BitVec 64 :=
  if k = 0 then e.vmAddr else if k = 1 then e.len else if k = 2 then e.hostPtr else e.flags.setWidth 64

/-- What the owner's span holds. -/
def TxPlaces.byte (Q : TxPlaces) (m : GuestMem) : Owner → Nat → Byte
  | .flat rid, k => ((getRegion m rid).data.get! k).toBitVec
  | .table, k => (entryWord (Q.entry m (k / 32)) (k % 32 / 8) >>> (8 * (k % 8))).setWidth 8
  | .ext i, k => ((m.extRegions[i]!).data.get! k).toBitVec

/-- Everything that holds guest data: the flat regions, the table, the accounts. -/
def owners (m : GuestMem) : List Owner :=
  .flat .rodata :: .flat .stack :: .flat .heap :: .flat .input :: .table :: (List.range m.extRegions.size).map .ext

theorem mem_owners {m : GuestMem} {o : Owner} : o ∈ owners m ↔ o.Valid m := by
  unfold owners
  cases o with
  | flat rid => cases rid <;> simp [Owner.Valid]
  | table => simp [Owner.Valid]
  | ext i => simp [Owner.Valid]

/-- The guest's part of the host's memory. -/
def TxPlaces.contents (Q : TxPlaces) (m : GuestMem) : List (HostSpan × (Nat → Byte)) :=
  (owners m).map fun o => (Q.span m o, Q.byte m o)

/-- Disjointness does not depend on the order. -/
theorem pairwise_apart {α : Type _} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) {l : List α} (h : l.Pairwise R) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : R a b := by
  induction h with
  | nil => cases ha
  | cons h1 _ ih =>
    rcases List.mem_cons.mp ha with ea | ka <;> rcases List.mem_cons.mp hb with eb | kb
    · exact absurd (ea.trans eb.symm) hne
    · exact ea ▸ h1 _ kb
    · exact eb ▸ hs _ _ (h1 _ ka)
    · exact ih ka kb

/-- **In a list of disjoint spans each holds its own contents.** -/
theorem lookupByte_of_mem {l : List (HostSpan × (Nat → Byte))} (hd : (l.map Prod.fst).Pairwise HostSpan.disjoint) {sp : HostSpan} {f : Nat → Byte}
    (h : (sp, f) ∈ l) (hc : sp.canonicalLa48) {i : Nat} (hi : i < sp.len) : lookupByte l (Addr.add sp.base i) = f i := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    obtain ⟨sp', f'⟩ := p
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hd
    rcases List.mem_cons.mp h with e | h
    · cases e
      exact (lookupByte_cons_eq (in_span_self hi hc)).trans (congrArg f (span_add_sub hi hc))
    · exact (lookupByte_cons_ne (not_in_span_of_disjoint (h1 sp (List.mem_map_of_mem (f := Prod.fst) h)) hi hc)).trans (ih h2 h)

section
variable {Q : TxPlaces} {ver : Version} {m : GuestMem}

/-- The layout has every owner where the placement has it. -/
theorem TxPlaces.span_eq (o : Owner) : X64HostOracle.span (Q.layout m) m o = Q.span m o := by
  cases o <;> rfl

theorem TxPlaces.owner {sp : HostSpan} (h : (Q.layout m).Owns m sp) : ∃ o ∈ owners m, sp = Q.span m o := by
  cases h with
  | flat rid => exact ⟨.flat rid, mem_owners.mpr trivial, rfl⟩
  | table => exact ⟨.table, mem_owners.mpr trivial, rfl⟩
  | ext i hi => exact ⟨.ext i, mem_owners.mpr hi, rfl⟩

theorem TxMem.regions (hm : TxMem ver m) : Regions m where
  flat_vaddr rid hr := by
    cases rid with
    | rodata => exact absurd rfl hr
    | stack => exact hm.stack
    | heap => exact hm.heap
    | input => exact hm.input
  flat_size rid _ := hm.size rid
  ext_sorted := hm.sorted
  ext_nowrap := hm.nowrap
  ext_flat_disj := hm.apart

/-- Disjoint spans make a layout whose owners are apart. -/
theorem TxPlaces.apart_of (h : ((owners m).map (Q.span m)).Pairwise HostSpan.disjoint) : Apart (Q.layout m) m := by
  intro o o' v v' hne
  rw [TxPlaces.span_eq, TxPlaces.span_eq]
  exact pairwise_apart (R := fun a b => (Q.span m a).disjoint (Q.span m b)) (fun _ _ h => h.symm) (List.pairwise_map.mp h) (mem_owners.mpr v) (mem_owners.mpr v') hne

/-- Byte `k` of table entry `i`. -/
theorem TxPlaces.table_byte {i k : Nat} (hk : k < 32) :
    Q.byte m .table (32 * i + k) = (entryWord (Q.entry m i) (k / 8) >>> (8 * (k % 8))).setWidth 8 := by
  have e1 : (32 * i + k) / 32 = i := by omega
  have e2 : (32 * i + k) % 32 = k := by omega
  have e3 : (32 * i + k) % 8 = k % 8 := by omega
  show (entryWord (Q.entry m ((32 * i + k) / 32)) ((32 * i + k) % 32 / 8) >>> (8 * ((32 * i + k) % 8))).setWidth 8 = _
  rw [e1, e2, e3]

/-! ## A table with one entry for each account -/

/-- Each account whole: read-only, writable, or still copy-on-write where `cow` says so. -/
def wholeShow (m : GuestMem) (cow : Nat → Bool) (i : Nat) : Show :=
  ⟨.ext i, 0, (m.extRegions[i]!).data.size, if (m.extRegions[i]!).writable then (if cow i then 2 else 1) else 0⟩

theorem whole_flags (cow : Nat → Bool) (i : Nat) :
    (m.extRegions[i]!).writable = true ↔ ((wholeShow m cow i).flags &&& 3 = 1 ∨ (wholeShow m cow i).flags &&& 3 = 2) := by
  unfold wholeShow
  dsimp only
  cases (m.extRegions[i]!).writable <;> cases cow i <;> decide

/-- **It serves every guest** whose flat regions are open. -/
theorem whole_table (hm : TxMem ver m) (cow : Nat → Bool) (ho : ∀ rid, 2 ^ 32 ≤ Q.opened rid) (hc : Q.count = m.extRegions.size) (hs : ∀ i, i < m.extRegions.size → Q.shows i = wholeShow m cow i) :
    TableOk (Q.layout m) m := by
  have hv : ∀ i, i < m.extRegions.size → ((Q.layout m).ext i).vmAddr.toNat = (m.extRegions[i]!).vaddr.toNat := fun i hi => by
    show ((regionOf m (Q.shows i).home).vaddr.toBitVec + BitVec.ofNat 64 (Q.shows i).off).toNat = _
    rw [hs i hi]
    show ((m.extRegions[i]!).vaddr.toBitVec + BitVec.ofNat 64 0).toNat = _
    rw [BitVec.add_zero]; rfl
  have hl : ∀ i, i < m.extRegions.size → ((Q.layout m).ext i).len.toNat = (m.extRegions[i]!).data.size := fun i hi => by
    show (BitVec.ofNat 64 (Q.shows i).len).toNat = _
    rw [hs i hi, BitVec.toNat_ofNat]
    have := hm.extLen i hi
    exact Nat.mod_eq_of_lt (show (m.extRegions[i]!).data.size < 2 ^ 64 by omega)
  have hh : ∀ i, i < m.extRegions.size → (Q.layout m).home i = .ext i := fun i hi => congrArg Show.home (hs i hi)
  have ct : (Q.layout m).count = m.extRegions.size := hc
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun j k h1 h2 => ?_, fun i hi a n h1 h2 h3 h4 => ?_, fun i hi => ⟨i, by rw [ct]; exact hi, hh i hi⟩,
    fun j k i i' h1 h2 h3 h4 => ?_, fun k hk => ?_, fun rid => openLen_le _ _, fun rid _ hw h => ?_⟩
  rotate_right
  · have e : (Q.layout m).opened rid = _ := openLen_all (Nat.le_trans (hm.size rid) (ho rid))
    rw [e, hw] at h; exact absurd h (Nat.lt_irrefl _)
  · rw [ct] at hk; rw [hh k hk]; exact ⟨hk, by simp, by simp⟩
  · rw [ct] at hk
    rw [hh k hk]
    refine ⟨Nat.le_of_eq (hv k hk).symm, Nat.le_of_eq (by rw [hv k hk, hl k hk]; rfl), ?_, ?_⟩
    · rw [hv k hk]
      show (Q.base (Q.shows k).home).add (Q.shows k).off = _
      rw [hs k hk]
      show (Q.account k).add 0 = (Q.account k).add ((m.extRegions[k]!).vaddr.toNat - (m.extRegions[k]!).vaddr.toNat)
      rw [Nat.sub_self]
    · show (m.extRegions[k]!).writable = true ↔ ((Q.shows k).flags &&& 3 = 1 ∨ (Q.shows k).flags &&& 3 = 2)
      rw [hs k hk]; exact whole_flags cow k
  · rw [ct] at h2
    rw [hv j (by omega), hv k h2]
    rcases Nat.eq_or_lt_of_le h1 with rfl | h
    · exact Nat.le_refl _
    · have := hm.sorted j k h h2; omega
  · refine ⟨i, ⟨by rw [ct]; exact hi, by rw [hv i hi]; exact h3, fun j h5 h6 => ?_⟩, hh i hi, by rw [hv i hi, hl i hi]; exact h4⟩
    rw [ct] at h6
    rw [hv j h6]
    have := hm.sorted i j h5 h6; omega
  · rw [ct] at h2
    rw [hh j (by omega)] at h3; rw [hh k h2] at h4
    injection h3; injection h4
    omega
  · rw [ct] at hk
    rw [hl k hk]
    by_cases hz : (m.extRegions[k]!).data.size = 0
    · exact .inr ⟨k, hh k hk, hz⟩
    · exact .inl (by omega)

end

/-! ## A placement for every transaction -/

theorem two_pow_toNat {x : Nat} (h : x < 2 ^ 47) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- A table at `2^43` with an entry for each account, and accounts 8 GiB apart from `2^44`. -/
def spreadPlaces (flat : MemRegionId → Addr) (m : GuestMem) (cow : Nat → Bool) : TxPlaces :=
  ⟨flat, fun _ => 2 ^ 32, BitVec.ofNat 64 (2 ^ 43), fun i => BitVec.ofNat 64 (2 ^ 44 + i * 2 ^ 33), m.extRegions.size, wholeShow m cow⟩

#trjitt_verify_axioms lookupByte_of_mem
#trjitt_verify_axioms TxPlaces.apart_of
#trjitt_verify_axioms whole_table

end Trjitt.Backend
