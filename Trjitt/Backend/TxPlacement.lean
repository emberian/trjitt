import Trjitt.Backend.X64Adequacy
import Trjitt.Backend.X64HostOracle

/-!
# Where a host may keep a transaction's memory

`TxMem` is guest memory as the C interface takes it: four flat regions and mapped accounts, all with contents. `TxPlaces` says where in
the host's address space each region, the table of accounts and each account lies. Nothing is fixed: a target asks that the spans lie in
user space and do not overlap, together with its own spans (image, context, native stack).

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

/-- Host addresses of the flat regions, of the table of accounts and of each account. -/
structure TxPlaces where
  flat    : MemRegionId → Addr
  table   : Addr
  account : Nat → Addr

namespace TxPlaces

/-- The table entry of account `i`. `cow` says which writable accounts are still copy-on-write. -/
def entry (Q : TxPlaces) (m : GuestMem) (cow : Nat → Bool) (i : Nat) : ExtEntry where
  vmAddr := (m.extRegions[i]!).vaddr.toBitVec
  len := BitVec.ofNat 64 (m.extRegions[i]!).data.size
  hostPtr := Q.account i
  flags := if (m.extRegions[i]!).writable then (if cow i then 2 else 1) else 0

def layout (Q : TxPlaces) (m : GuestMem) (cow : Nat → Bool) : HostLayout := ⟨Q.flat, Q.table, Q.entry m cow⟩

/-- The span of a region, of the table or of an account. -/
def span (Q : TxPlaces) (m : GuestMem) : Owner → HostSpan
  | .flat rid => ⟨Q.flat rid, (getRegion m rid).data.size⟩
  | .table => ⟨Q.table, 32 * m.extRegions.size⟩
  | .ext i => ⟨Q.account i, (m.extRegions[i]!).data.size⟩

end TxPlaces

def entryWord (e : ExtEntry) (k : Nat) : BitVec 64 :=
  if k = 0 then e.vmAddr else if k = 1 then e.len else if k = 2 then e.hostPtr else e.flags.setWidth 64

/-- What the owner's span holds. -/
def TxPlaces.byte (Q : TxPlaces) (m : GuestMem) (cow : Nat → Bool) : Owner → Nat → Byte
  | .flat rid, k => ((getRegion m rid).data.get! k).toBitVec
  | .table, k => (entryWord (Q.entry m cow (k / 32)) (k % 32 / 8) >>> (8 * (k % 8))).setWidth 8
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
def TxPlaces.contents (Q : TxPlaces) (m : GuestMem) (cow : Nat → Bool) : List (HostSpan × (Nat → Byte)) :=
  (owners m).map fun o => (Q.span m o, Q.byte m cow o)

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
variable {Q : TxPlaces} {ver : Version} {m : GuestMem} {cow : Nat → Bool}

theorem TxMem.len_toNat (hm : TxMem ver m) {i : Nat} (hi : i < m.extRegions.size) : ((Q.entry m cow i).len).toNat = (m.extRegions[i]!).data.size := by
  have := hm.extLen i hi
  show (BitVec.ofNat 64 _).toNat = _
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- The layout has every owner where the placement has it. -/
theorem TxMem.span_eq (hm : TxMem ver m) {o : Owner} (h : o.Valid m) : X64HostOracle.span (Q.layout m cow) m o = Q.span m o := by
  cases o with
  | ext i => exact congrArg (HostSpan.mk (Q.account i)) (hm.len_toNat h)
  | _ => rfl

theorem TxMem.owner (hm : TxMem ver m) {sp : HostSpan} (h : (Q.layout m cow).Owns m sp) : ∃ o ∈ owners m, sp = Q.span m o := by
  cases h with
  | flat rid => exact ⟨.flat rid, mem_owners.mpr trivial, rfl⟩
  | table => exact ⟨.table, mem_owners.mpr trivial, rfl⟩
  | ext i hi => exact ⟨.ext i, mem_owners.mpr hi, hm.span_eq (Q := Q) (cow := cow) (o := .ext i) hi⟩

/-- Disjoint spans make a layout whose owners are apart. -/
theorem TxMem.apart_of (hm : TxMem ver m) (h : ((owners m).map (Q.span m)).Pairwise HostSpan.disjoint) : Apart (Q.layout m cow) m := by
  intro o o' v v' hne
  rw [hm.span_eq v, hm.span_eq v']
  exact pairwise_apart (R := fun a b => (Q.span m a).disjoint (Q.span m b)) (fun _ _ h => h.symm) (List.pairwise_map.mp h) (mem_owners.mpr v) (mem_owners.mpr v') hne

/-- Byte `k` of table entry `i`. -/
theorem TxPlaces.table_byte {i k : Nat} (hk : k < 32) :
    Q.byte m cow .table (32 * i + k) = (entryWord (Q.entry m cow i) (k / 8) >>> (8 * (k % 8))).setWidth 8 := by
  have e1 : (32 * i + k) / 32 = i := by omega
  have e2 : (32 * i + k) % 32 = k := by omega
  have e3 : (32 * i + k) % 8 = k % 8 := by omega
  show (entryWord (Q.entry m cow ((32 * i + k) / 32)) ((32 * i + k) % 32 / 8) >>> (8 * ((32 * i + k) % 8))).setWidth 8 = _
  rw [e1, e2, e3]

/-- What the flags of an entry say. -/
theorem TxPlaces.flags (i : Nat) : ((m.extRegions[i]!).writable = true ↔ ((Q.entry m cow i).flags &&& 3 = 1 ∨ (Q.entry m cow i).flags &&& 3 = 2)) ∧
    (Q.entry m cow i).flags &&& 4 = 0 ∧ ((Q.entry m cow i).flags &&& 3 = 2 ↔ ((m.extRegions[i]!).writable && cow i) = true) := by
  unfold TxPlaces.entry
  dsimp only
  cases (m.extRegions[i]!).writable <;> cases cow i <;> decide

end

/-! ## A placement for every transaction -/

theorem two_pow_toNat {x : Nat} (h : x < 2 ^ 47) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- A table at `2^43` and accounts 8 GiB apart from `2^44`. -/
def spreadPlaces (flat : MemRegionId → Addr) : TxPlaces := ⟨flat, BitVec.ofNat 64 (2 ^ 43), fun i => BitVec.ofNat 64 (2 ^ 44 + i * 2 ^ 33)⟩

#trjitt_verify_axioms lookupByte_of_mem
#trjitt_verify_axioms TxMem.apart_of

end Trjitt.Backend
