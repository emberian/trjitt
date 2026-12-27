import Trjitt.Backend.X64TablePick
import Trjitt.Backend.Arm64ExtFastSim
import Trjitt.Backend.Arm64StoreLookup

/-!
# Region lookup when table entries overlap

A host that copies only what a program writes marks the chunks of an account that are its own to
write, and shows native code the account in pieces: each run of marked chunks is an entry that can
be stored to directly, and the rest traps, so that the first store to a chunk reaches the host.
Loads never reach the host. An access must lie inside one entry, so a load across the end of a
piece would be an access violation, and the pieces overlap:

* an entry that traps goes on to the end of its account, over whatever follows;
* the last 7 bytes of a run belong to the trapping entry after it.

`CoherentOverlappingTable` is what such a table satisfies: entries sorted by address, each a part of
one account, all of an account's entries translating an address alike. `glue` is the table the host
builds, piece by piece, and `glue_coherent` shows it is one.

Which entry serves an access depends on the lookup. Both targets try a guessed entry first, and then
search for the last entry that starts at or below the address. The ARM64 load helper behind the search
walks to the first entry that holds the access. Soundness is therefore stated for every entry that
holds the access, and `x64_pick`, `arm64_load` and `arm64_overlap_load_last` instantiate it.

A store to marked chunks must also get through. The last entry at or below the address is the direct one
(`last_direct`), and `arm64_overlap_store_last_direct` is that for the words of the ARM64 store helper.
`first_match_refuses_marked` shows why a store must not take the first entry that holds it.

A store that traps reaches the host, which marks the chunks of the store and of the 7 bytes after it (`markStore`)
and publishes the table of the accounts as they then are. `StoreRun` is that protocol with the calls of the host it
takes, and `store_traps_at_most_once` shows that it always ends, with no call or with one: the entry that decides the
second try is direct. `run_end_traps_once` is a store that takes exactly one.
-/

namespace Trjitt.OverlapRegionLookup

open Trjitt.Backend.X64HostOracle (ExtEntry)

/-! ## Accounts and tables -/

/-- Guest memory with one host buffer. Chunk `c` is the `chunk` bytes from offset `c * chunk`; the
    first `cnt` chunks have marks. A stack or heap is an account without marks, and an account that
    is not tracked has all chunks marked. -/
structure Account where
  base     : BitVec 64
  host     : BitVec 64
  len      : BitVec 64
  chunk    : Nat
  cnt      : Nat
  marked   : Nat → Bool
  writable : Bool
  growable : Bool

/-- One past the last guest address. -/
def Account.stop (A : Account) : Nat := A.base.toNat + A.len.toNat

/-- The chunk of guest address `b` is the program's to write. -/
def Account.MarkedAt (A : Account) (b : Nat) : Prop := A.marked ((b - A.base.toNat) / A.chunk) = true

/-- `[a, a + k)` is inside the account. -/
def Account.Inside (A : Account) (a k : Nat) : Prop := A.base.toNat ≤ a ∧ a + k ≤ A.stop

/-- One past the last guest address of an entry. -/
def stop (e : ExtEntry) : Nat := e.vmAddr.toNat + e.len.toNat

/-- The entry holds all of `[a, a + k)`. -/
def Holds (e : ExtEntry) (a k : Nat) : Prop := e.vmAddr.toNat ≤ a ∧ a + k ≤ stop e

/-- Native code stores through the entry without asking (`WRITABLE` and not `COW`). -/
def Direct (e : ExtEntry) : Prop := e.flags &&& 3#32 = 1#32

/-- A store calls the host first (`COW` and not `WRITABLE`). -/
def Traps (e : ExtEntry) : Prop := e.flags &&& 3#32 = 2#32

instance (e : ExtEntry) : Decidable (Direct e) := inferInstanceAs (Decidable (_ = _))
instance (e : ExtEntry) : Decidable (Traps e) := inferInstanceAs (Decidable (_ = _))

theorem not_direct_of_traps {e : ExtEntry} (h : Traps e) : ¬ Direct e := by
  unfold Traps at h; unfold Direct; rw [h]; decide

/-- The entry is a part of the account. -/
structure PieceOf (A : Account) (e : ExtEntry) : Prop where
  lo    : A.base.toNat ≤ e.vmAddr.toNat
  hi    : stop e ≤ A.stop
  full  : 0 < e.len.toNat ∨ A.len.toNat = 0
  host  : e.hostPtr = A.host + (e.vmAddr - A.base)
  marks : Direct e → ∀ b, e.vmAddr.toNat ≤ b → b < stop e → A.MarkedAt b
  traps : ¬ Direct e → A.writable = true → Traps e

/-- A region table whose entries may overlap. -/
structure CoherentOverlappingTable (accts : List Account) (t : List ExtEntry) : Prop where
  fits   : ∀ A ∈ accts, A.stop ≤ 2 ^ 64
  apart  : accts.Pairwise fun A B => A.stop ≤ B.base.toNat
  sorted : t.Pairwise fun e f => e.vmAddr.toNat ≤ f.vmAddr.toNat ∧
             (0 < e.len.toNat → e.vmAddr.toNat = f.vmAddr.toNat → 0 < f.len.toNat)
  piece  : ∀ e ∈ t, ∃ A ∈ accts, PieceOf A e
  head   : ∀ A ∈ accts, 0 < A.len.toNat → ∃ e ∈ t, e.vmAddr.toNat = A.base.toNat ∧ 0 < e.len.toNat
  /-- An entry that stops short of its account's end is overlapped by a later one from 7 bytes
      before its own end on. -/
  tail   : ∀ A ∈ accts, ∀ e ∈ t, PieceOf A e → 0 < e.len.toNat →
             stop e = A.stop ∨ ∃ f ∈ t, e.vmAddr.toNat < f.vmAddr.toNat ∧ f.vmAddr.toNat + 7 ≤ stop e

/-- Entry `i` is the last that starts at or below `a`: where the x86-64 search ends. -/
def LastAt (t : List ExtEntry) (a i : Nat) : Prop :=
  ∃ h : i < t.length, t[i].vmAddr.toNat ≤ a ∧ ∀ j (hj : j < t.length), i < j → a < t[j].vmAddr.toNat

variable {accts : List Account} {t : List ExtEntry} {A B : Account} {e : ExtEntry} {a k : Nat}

/-! ## Any entry that holds an access -/

/-- Two accounts that share an address are the same one. -/
theorem account_unique (h : accts.Pairwise fun A B => A.stop ≤ B.base.toNat) (hA : A ∈ accts)
    (hB : B ∈ accts) {b : Nat} (h1 : A.base.toNat ≤ b) (h2 : b < A.stop) (h3 : B.base.toNat ≤ b)
    (h4 : b < B.stop) : A = B := by
  induction h with
  | nil => cases hA
  | cons hx _ ih =>
    rcases List.mem_cons.mp hA with rfl | hA' <;> rcases List.mem_cons.mp hB with rfl | hB'
    · rfl
    · have := hx _ hB'; omega
    · have := hx _ hA'; omega
    · exact ih hA' hB'

/-- An entry that holds an access to `A` is a part of `A`. -/
theorem pieceOf_of_holds (h : CoherentOverlappingTable accts t) (hA : A ∈ accts) (he : e ∈ t)
    (hk : 0 < k) (hin : A.Inside a k) (hh : Holds e a k) : PieceOf A e := by
  obtain ⟨B, hB, p⟩ := h.piece e he
  have hhi := p.hi
  have hlo := p.lo
  have : A = B := account_unique h.apart hA hB (b := a) hin.1 (by have := hin.2; omega)
    (by have := hh.1; omega) (by have := hh.2; omega)
  exact this ▸ p

/-- **Loads are sound.** Whichever entry holds a load, it gives the host address of the account's
    own buffer. -/
theorem overlap_lookup_load_sound (h : CoherentOverlappingTable accts t) (hA : A ∈ accts)
    (he : e ∈ t) {va : BitVec 64} (hk : 0 < k) (hin : A.Inside va.toNat k)
    (hh : Holds e va.toNat k) :
    e.hostPtr + (va - e.vmAddr) = A.host + (va - A.base) := by
  rw [(pieceOf_of_holds h hA he hk hin hh).host]
  generalize A.host = x, A.base = y, e.vmAddr = z
  bv_omega

/-- **Direct stores are tracked.** Every byte of a store that goes through an entry without asking
    is in a marked chunk. -/
theorem overlap_lookup_store_marks_all_chunks (h : CoherentOverlappingTable accts t)
    (hA : A ∈ accts) (he : e ∈ t) (hin : A.Inside a k) (hh : Holds e a k) (hd : Direct e) :
    ∀ b, a ≤ b → b < a + k → A.MarkedAt b := fun b h1 h2 =>
  (pieceOf_of_holds h hA he (by omega) hin hh).marks hd b (Nat.le_trans hh.1 h1)
    (Nat.lt_of_lt_of_le h2 hh.2)

/-- **A store with a byte in an unmarked chunk calls the host**, whichever entry holds it. -/
theorem overlap_lookup_store_unmarked_traps (h : CoherentOverlappingTable accts t)
    (hA : A ∈ accts) (hw : A.writable = true) (he : e ∈ t) (hin : A.Inside a k) (hh : Holds e a k)
    {b : Nat} (h1 : a ≤ b) (h2 : b < a + k) (hb : ¬ A.MarkedAt b) : Traps e :=
  (pieceOf_of_holds h hA he (by omega) hin hh).traps
    (fun hd => hb (overlap_lookup_store_marks_all_chunks h hA he hin hh hd b h1 h2)) hw

/-! ## The last entry that starts at or below the address -/

theorem exists_last (P : Nat → Prop) [DecidablePred P] :
    ∀ n, (∃ i, i < n ∧ P i) → ∃ i, i < n ∧ P i ∧ ∀ j, j < n → i < j → ¬ P j
  | 0, ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)
  | n + 1, ⟨i, hi, hp⟩ => by
    by_cases hn : P n
    · exact ⟨n, Nat.lt_succ_self n, hn, fun j h1 h2 => absurd h1 (by omega)⟩
    · have hne : i ≠ n := fun heq => hn (heq ▸ hp)
      obtain ⟨m, h1, h2, h3⟩ := exists_last P n ⟨i, by omega, hp⟩
      refine ⟨m, by omega, h2, fun j hj hmj => ?_⟩
      by_cases heq : j = n
      · exact heq ▸ hn
      · exact h3 j (by omega) hmj

theorem lastAt_exists (h : ∃ e ∈ t, e.vmAddr.toNat ≤ a) : ∃ i, LastAt t a i := by
  obtain ⟨e, he, hle⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  obtain ⟨m, h1, ⟨_, h2⟩, h3⟩ := exists_last (fun i => ∃ h : i < t.length, t[i].vmAddr.toNat ≤ a)
    t.length ⟨i, hi, hi, hle⟩
  exact ⟨m, h1, h2, fun j hj hmj => Nat.lt_of_not_le fun hc => h3 j hj hmj ⟨hj, hc⟩⟩

/-- The search ends at or after every entry that starts at or below the address. -/
theorem lastAt_max (h : CoherentOverlappingTable accts t) {i : Nat} (hl : LastAt t a i)
    (hi : i < t.length) : ∀ f ∈ t, f.vmAddr.toNat ≤ a → f.vmAddr.toNat ≤ t[i].vmAddr.toNat := by
  intro f hf hfa
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
  rcases Nat.lt_trichotomy j i with hlt | rfl | hgt
  · exact (List.pairwise_iff_getElem.mp h.sorted j i hj hi hlt).1
  · exact Nat.le_refl _
  · have := hl.2.2 j hj hgt; omega

/-- **The search never misses.** The last entry that starts at or below an access of up to 8 bytes
    inside an account holds all of it. -/
theorem last_holds (h : CoherentOverlappingTable accts t) (hA : A ∈ accts) (hk : 0 < k)
    (hk8 : k ≤ 8) (hin : A.Inside a k) {i : Nat} (hl : LastAt t a i) :
    ∃ hi : i < t.length, Holds t[i] a k := by
  obtain ⟨hi, hle, hlast⟩ := hl
  refine ⟨hi, hle, ?_⟩
  obtain ⟨hin1, hin2⟩ := hin
  have hsort := List.pairwise_iff_getElem.mp h.sorted
  have hmax := lastAt_max h ⟨hi, hle, hlast⟩ hi
  obtain ⟨e0, he0, hv0, hl0⟩ := h.head A hA (by unfold Account.stop at hin2; omega)
  have hbase := hmax e0 he0 (by omega)
  obtain ⟨B, hB, p⟩ := h.piece t[i] (List.getElem_mem hi)
  have hBlo := p.lo
  have hBhi := p.hi
  have hpos : 0 < t[i].len.toNat := by
    rcases p.full with hf | hf
    · exact hf
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he0
      rcases Nat.lt_trichotomy j i with hlt | rfl | hgt
      · -- an empty account inside `A` could only start where `A` does
        have hBA : B.base.toNat ≤ A.base.toNat ∨ A.stop ≤ B.base.toNat := by
          by_cases heq : A = B
          · subst heq; exact Or.inl (Nat.le_refl _)
          · obtain ⟨x, hx, hxA⟩ := List.getElem_of_mem hA
            obtain ⟨y, hy, hyB⟩ := List.getElem_of_mem hB
            have hap := List.pairwise_iff_getElem.mp h.apart
            rcases Nat.lt_trichotomy x y with hxy | rfl | hxy
            · right; have := hap x y hx hy hxy; rwa [hxA, hyB] at this
            · exact absurd (hxA.symm.trans hyB) heq
            · left
              have := hap y x hy hx hxy
              rw [hxA, hyB] at this
              unfold Account.stop at this; omega
        unfold stop at hBhi
        unfold Account.stop at hBhi hBA hin2
        exact (hsort j i hj hi hlt).2 hl0 (by omega)
      · exact hl0
      · have := hlast j hj hgt; omega
  have hAB : B = A := account_unique h.apart hB hA (b := t[i].vmAddr.toNat) hBlo
    (by unfold stop at hBhi; omega) (by omega) (by omega)
  subst hAB
  rcases h.tail B hB t[i] (List.getElem_mem hi) p hpos with he | ⟨f, hf, h1, h2⟩
  · omega
  · have : a < f.vmAddr.toNat := Nat.lt_of_not_le fun hc => by
      have := hmax f hf hc; omega
    omega

/-- Every access of up to 8 bytes inside an account has an entry that holds it. -/
theorem exists_holds (h : CoherentOverlappingTable accts t) (hA : A ∈ accts) (hk : 0 < k)
    (hk8 : k ≤ 8) (hin : A.Inside a k) : ∃ e ∈ t, Holds e a k := by
  obtain ⟨e0, he0, hv0, _⟩ := h.head A hA (by
    obtain ⟨h1, h2⟩ := hin; unfold Account.stop at h2; omega)
  obtain ⟨i, hl⟩ := lastAt_exists (a := a) ⟨e0, he0, by have := hin.1; omega⟩
  obtain ⟨hi, hh⟩ := last_holds h hA hk hk8 hin hl
  exact ⟨t[i], List.getElem_mem hi, hh⟩

/-! ## The lookups of the two backends -/

section X64

open ZellicX86 ZellicX86.Decode
open Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64StoreFault Trjitt.Backend.X64StoreFaultLayout
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64XmmProofs

theorem inEntry_iff {g : Gprs} {e : ExtEntry} :
    InEntry g e ↔ Holds e (g.get rax).toNat (g.get rcx).toNat := by
  unfold InEntry Holds stop
  generalize g.get rax = x, g.get rcx = y
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1), BitVec.toNat_sub_of_le (BitVec.le_def.mpr h2)] at h3
    omega
  · rintro ⟨h1, h2⟩
    have h2' : y.toNat ≤ e.len.toNat := by omega
    refine ⟨h1, h2', ?_⟩
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1), BitVec.toNat_sub_of_le (BitVec.le_def.mpr h2')]
    omega

/-- **The x86-64 search on an overlapping table.** For an access of up to 8 bytes inside an account,
    the lookup shared by the load and store helpers (`pick_run`) reaches `hit` at an entry whose host
    address for the access is the account's own; it does not reach `bad`. -/
theorem x64_pick {prof : Profile} {X : Act} {s : State} {e ctx : Addr} {o : Nat} {tab : Addr}
    {ext : Nat → ExtEntry} {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}
    {k0 hit bad : Nat} {vs : List (BitVec 64)}
    (F : PickFrame prof.feat X ctx t.length tab ext)
    (C : PickCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0 hit bad)
    (hcan : Addr.canonical prof.feat.la57 (Addr.add e bad) = true)
    (ht : ∀ i (h : i < t.length), ext i = t[i])
    (h : CoherentOverlappingTable accts t) (hA : A ∈ accts) (hk : 0 < (g.get rcx).toNat)
    (hk8 : (g.get rcx).toNat ≤ 8) (hin : A.Inside (g.get rax).toNat (g.get rcx).toNat)
    {sp r10v r12v r13v r14v : BitVec 64}
    (hr : Run X s ⟨Addr.add e k0, searchRegs g sp r10v ctx r12v r13v r14v, mem, vec, cf, zf⟩ o vs) :
    ExecReach prof s fun s' => ∃ i r10v' r13v' r14v' cf' zf', i < t.length ∧
      Holds (ext i) (g.get rax).toNat (g.get rcx).toNat ∧
      (ext i).hostPtr + (g.get rax - (ext i).vmAddr) = A.host + (g.get rax - A.base) ∧
      Run X s' ⟨Addr.add e hit, searchRegs g sp r10v' (Addr.add tab (32 * i))
        (g.get rax - (ext i).vmAddr) r13v' r14v', mem, vec, cf', zf'⟩ o vs := by
  have hsort := List.pairwise_iff_getElem.mp h.sorted
  refine (pick_run F C hcan (fun i j hij hj => ?_) hr).mono ?_
  · rw [ht i (by omega), ht j hj]
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact Nat.le_refl _
    · exact (hsort i j (by omega) hj hlt).1
  · rintro s' (⟨i, r10v', r13v', r14v', cf', zf', hi, hh, hs⟩ | ⟨hno, _⟩)
    · have hh' := inEntry_iff.mp hh
      refine ⟨i, r10v', r13v', r14v', cf', zf', hi, hh', ?_, hs⟩
      rw [ht i hi] at hh' ⊢
      exact overlap_lookup_load_sound h hA (List.getElem_mem hi) hk hin hh'
    · exfalso
      obtain ⟨e0, he0, hv0, _⟩ := h.head A hA (by
        obtain ⟨h1, h2⟩ := hin; unfold Account.stop at h2; omega)
      obtain ⟨i, hl⟩ := lastAt_exists (a := (g.get rax).toNat) ⟨e0, he0, by have := hin.1; omega⟩
      obtain ⟨hi, hh⟩ := last_holds h hA hk hk8 hin hl
      refine hno i hi (fun j hij hj => ?_) (inEntry_iff.mpr (ht i hi ▸ hh))
      rw [ht j hj]; exact hl.2.2 j hj hij

end X64

section Arm64

open Trjitt.Backend.Arm64SlowMem

/-- A table entry as the ARM64 walk reads it. -/
def armEntry (e : ExtEntry) : Entry := ⟨e.vmAddr, e.len, e.hostPtr⟩

theorem inRegion_iff {e : ExtEntry} {v n : BitVec 64} :
    InRegion e.vmAddr e.len v n ↔ Holds e v.toNat n.toNat := by
  unfold InRegion Holds stop
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h2)] at h3
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1)] at h2 h3
    omega
  · rintro ⟨h1, h2⟩
    have h3 : (v - e.vmAddr).toNat = v.toNat - e.vmAddr.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1)
    have h4 : (v - e.vmAddr).toNat ≤ e.len.toNat := by omega
    refine ⟨h1, h4, ?_⟩
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h4)]
    omega

/-- **The ARM64 load walk on an overlapping table** (`walk`): the first entry that holds the load
    exists and gives the account's own host address. -/
theorem arm64_load (h : CoherentOverlappingTable accts t) (hA : A ∈ accts) {v n : BitVec 64}
    (hk : 0 < n.toNat) (hk8 : n.toNat ≤ 8) (hin : A.Inside v.toNat n.toNat) :
    ∃ e, (t.map armEntry).find? (fun e => decide (InRegion e.vm e.len v n)) = some e ∧
      e.host + (v - e.vm) = A.host + (v - A.base) := by
  cases hf : (t.map armEntry).find? (fun e => decide (InRegion e.vm e.len v n)) with
  | none =>
    obtain ⟨e, he, hh⟩ := exists_holds h hA hk hk8 hin
    have := List.find?_eq_none.mp hf (armEntry e) (List.mem_map_of_mem he)
    exact absurd (decide_eq_true (inRegion_iff.mpr hh)) this
  | some x =>
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
    have hs := List.find?_some hf
    have hh : Holds e v.toNat n.toNat := inRegion_iff.mp (of_decide_eq_true hs)
    exact ⟨_, rfl, overlap_lookup_load_sound h hA he hk hin hh⟩

/-- A table entry as the ARM64 store helper reads it. -/
def armStoreEntry (e : ExtEntry) : StoreEntry := { armEntry e with flags := e.flags }

theorem sorted_le (h : CoherentOverlappingTable accts t) {j k : Nat} (hj : j < t.length) (hk : k < t.length) (hjk : j ≤ k) :
    t[j].vmAddr.toNat ≤ t[k].vmAddr.toNat := by
  rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
  · exact Nat.le_refl _
  · exact (List.pairwise_iff_getElem.mp h.sorted j k hj hk hlt).1

/-- Some entry starts at or below an access inside an account. -/
theorem exists_below (h : CoherentOverlappingTable accts t) (hA : A ∈ accts) (hk : 0 < k) (hin : A.Inside a k) :
    ∃ e ∈ t, e.vmAddr.toNat ≤ a := by
  obtain ⟨h1, h2⟩ := hin
  obtain ⟨e0, he0, hv0, _⟩ := h.head A hA (by unfold Account.stop at h2; omega)
  exact ⟨e0, he0, by omega⟩

/-- The store helper decides by the last entry that starts at or below the address. -/
theorem storeFind_last (h : CoherentOverlappingTable accts t) {v n : BitVec 64} {i : Nat} (hl : LastAt t v.toNat i) :
    ∃ hi : i < t.length, storeFind v n (t.map armStoreEntry) = (armStoreEntry t[i]).find v n := by
  obtain ⟨hi, h1, h2⟩ := hl
  refine ⟨hi, ?_⟩
  rw [storeFind_at (k := i) (by simpa using hi) (.inr (by rw [List.getElem_map]; exact h1)) fun j hj hij => by
    rw [List.getElem_map]; exact h2 j (by simpa using hj) hij]
  simp

section
open Trjitt.Tactics.LnsymSim Trjitt.Tactics.FrameSpec Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames Trjitt.Backend.Arm64IsaLemmas

/-- The table part of the ARM64 store helper at word `i`, entered at `s` with the address in `xWin0`, the width in `xWin1` and the
    table `t` in memory. It leaves at word `i + 40` with the host address in `xTmp1`, at `i + 44` for the host call, and at `i + 33`
    to refuse the store. -/
structure ArmStore (base : BitVec 64) (i : Nat) (s : ArmState) (t : List ExtEntry) (tab : BitVec 64) : Prop where
  pc    : r .PC s = wordAddr base i
  err   : r .ERR s = .None
  words : HasWords base i s (storeTableWords ++ (storeSearchWords ++ storeEntryWords))
  small : tab.toNat + 32 * t.length < 2 ^ 64
  table : read_mem_bytes 16 (r (.GPR xCtx) s + 0x108#64) s = (BitVec.ofNat 64 t.length ++ tab).cast (by decide)
  entry : ∀ k (hk : k < t.length), StoreEntryIs s (tab + BitVec.ofNat 64 (32 * k)) t[k].vmAddr t[k].len t[k].hostPtr t[k].flags

variable {base : BitVec 64} {i : Nat} {s : ArmState} {tab : BitVec 64}

/-- The helper runs to the exit of the last entry that starts at or below the address, and that entry holds the store. -/
theorem arm64_store_run (S : ArmStore base i s t tab) (h : CoherentOverlappingTable accts t) (hA : A ∈ accts)
    (hk : 0 < (r (.GPR xWin1) s).toNat) (hk8 : (r (.GPR xWin1) s).toNat ≤ 8)
    (hin : A.Inside (r (.GPR xWin0) s).toNat (r (.GPR xWin1) s).toNat) :
    ∃ k, LastAt t (r (.GPR xWin0) s).toNat k ∧ ∃ hk : k < t.length, Holds t[k] (r (.GPR xWin0) s).toNat (r (.GPR xWin1) s).toNat ∧
      StoreDone base restMask (i + 12) s ((armStoreEntry t[k]).find (r (.GPR xWin0) s) (r (.GPR xWin1) s)) := by
  obtain ⟨k, hl⟩ := lastAt_exists (exists_below h hA hk hin)
  obtain ⟨hi, hh⟩ := last_holds h hA hk hk8 hin hl
  obtain ⟨_, hf⟩ := storeFind_last h (n := r (.GPR xWin1) s) hl
  have run := storeTable base i (t.map armStoreEntry) tab s S.pc S.err S.words (by simpa using S.small)
    (by simpa using S.table) (fun j k hj hk hjk => by
      simp only [List.getElem_map]; exact sorted_le h (by simpa using hj) (by simpa using hk) hjk)
    (fun k hk => by simp only [List.getElem_map]; exact S.entry k (by simpa using hk))
  rw [hf] at run
  exact ⟨k, hl, hi, hh, run⟩

/-- **A direct store on ARM64**: where the last entry at or below the address takes stores directly, the helper leaves with the
    account's own host address. -/
theorem arm64_store_direct (S : ArmStore base i s t tab) (h : CoherentOverlappingTable accts t) (hA : A ∈ accts)
    (hk : 0 < (r (.GPR xWin1) s).toNat) (hk8 : (r (.GPR xWin1) s).toNat ≤ 8)
    (hin : A.Inside (r (.GPR xWin0) s).toNat (r (.GPR xWin1) s).toNat)
    (hd : ∀ k, LastAt t (r (.GPR xWin0) s).toNat k → ∃ hk : k < t.length, Direct t[k]) :
    ∃ u, Cur base restMask s (i + 40) u ∧ r (.GPR xTmp1) u = A.host + (r (.GPR xWin0) s - A.base) := by
  obtain ⟨k, hl, hi, hh, run⟩ := arm64_store_run S h hA hk hk8 hin
  obtain ⟨_, hd⟩ := hd k hl
  unfold StoreEntry.find at run
  rw [ite_eq_right (show ¬ (r (.GPR xWin0) s).toNat < (armStoreEntry t[k]).vm.toNat from Nat.not_lt.mpr hh.1),
      ite_eq_left (show InRegion (armStoreEntry t[k]).vm (armStoreEntry t[k]).len _ _ from inRegion_iff.mpr hh), ite_eq_left (show (armStoreEntry t[k]).flags &&& 3 = 1 from hd)] at run
  obtain ⟨u, cu, hu⟩ := run
  exact ⟨u, cu, hu.trans (overlap_lookup_load_sound h hA (List.getElem_mem hi) hk hin hh)⟩

/-- ARM64 helper dispatch for a store of one to eight bytes inside a
    writable account. At `i + 40` the address is translated and all bytes
    are marked. The other branch reaches `i + 44`. A host response and
    completion of the store require separate arguments. -/
theorem arm64_overlap_store (S : ArmStore base i s t tab) (h : CoherentOverlappingTable accts t) (hA : A ∈ accts)
    (hw : A.writable = true) (hk : 0 < (r (.GPR xWin1) s).toNat) (hk8 : (r (.GPR xWin1) s).toNat ≤ 8)
    (hin : A.Inside (r (.GPR xWin0) s).toNat (r (.GPR xWin1) s).toNat) :
    (∃ u, Cur base restMask s (i + 40) u ∧ r (.GPR xTmp1) u = A.host + (r (.GPR xWin0) s - A.base) ∧
      ∀ b, (r (.GPR xWin0) s).toNat ≤ b → b < (r (.GPR xWin0) s).toNat + (r (.GPR xWin1) s).toNat → A.MarkedAt b) ∨
    ∃ u, Cur base restMask s (i + 44) u := by
  obtain ⟨k, hl, hi, hh, run⟩ := arm64_store_run S h hA hk hk8 hin
  have hm := List.getElem_mem hi
  by_cases hd : Direct t[k]
  · have only : ∀ j, LastAt t (r (.GPR xWin0) s).toNat j → ∃ hj : j < t.length, Direct t[j] := fun j hj => by
      have : j = k := by
        rcases Nat.lt_trichotomy j k with hlt | he | hgt
        · have := hj.2.2 k hi hlt; have := hl.2.1; omega
        · exact he
        · have := hl.2.2 j hj.1 hgt; have := hj.2.1; omega
      subst this; exact ⟨hi, hd⟩
    obtain ⟨u, cu, hu⟩ := arm64_store_direct S h hA hk hk8 hin only
    exact .inl ⟨u, cu, hu, overlap_lookup_store_marks_all_chunks h hA hm hin hh hd⟩
  · have ht : (armStoreEntry t[k]).flags &&& 3 = 2 := (pieceOf_of_holds h hA hm hk hin hh).traps hd hw
    unfold StoreEntry.find at run
    rw [ite_eq_right (show ¬ (r (.GPR xWin0) s).toNat < (armStoreEntry t[k]).vm.toNat from Nat.not_lt.mpr hh.1),
      ite_eq_left (show InRegion (armStoreEntry t[k]).vm (armStoreEntry t[k]).len _ _ from inRegion_iff.mpr hh),
      ite_eq_right (show ¬ (armStoreEntry t[k]).flags &&& 3 = 1 from hd), ite_eq_left ht] at run
    exact .inr run

/-- **The search of the ARM64 fast path on an overlapping table**, for loads and stores: it ends at the last entry that starts at or
    below the address. That entry holds an access of up to 8 bytes inside an account and gives the account's own host address. -/
theorem arm64_overlap_load_last (h : CoherentOverlappingTable accts t) (hA : A ∈ accts) (hpc : r .PC s = wordAddr base i)
    (herr : r .ERR s = .None) (hw : HasWords base i s searchLoop) (hN : t.length < 2 ^ 64)
    (hes : ∀ k (hk : k < t.length), read_mem_bytes 8 (r (.GPR xTmp3) s + BitVec.ofNat 64 (32 * k)) s = t[k].vmAddr)
    (hlo : r (.GPR xCallDepth) s = 0#64) (hsz : r (.GPR xFrameTop) s = BitVec.ofNat 64 t.length)
    {n : Nat} (hk : 0 < n) (hk8 : n ≤ 8) (hin : A.Inside (r (.GPR xTmp1) s).toNat n) :
    ∃ u k, Cur base fastMask s (i + 10) u ∧ r (.GPR xCallDepth) u = BitVec.ofNat 64 k ∧ LastAt t (r (.GPR xTmp1) s).toNat k ∧
      ∃ hk : k < t.length, Holds t[k] (r (.GPR xTmp1) s).toNat n ∧
        t[k].hostPtr + (r (.GPR xTmp1) s - t[k].vmAddr) = A.host + (r (.GPR xTmp1) s - A.base) := by
  obtain ⟨e, he, hev⟩ := exists_below h hA hk hin
  obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem he
  obtain ⟨u, k, cu, hkN, h19, _, _, hend⟩ := search base i t.length hN t.length 0 s hpc herr hw (by omega) (by omega)
    (hlo.trans (by decide)) hsz
  let key : Nat → BitVec 64 := fun k => if h : k < t.length then t[k].vmAddr else 0#64
  have hkey : ∀ k (h : k < t.length), key k = t[k].vmAddr := fun k h => dite_eq_left h
  obtain ⟨_, e1, e2⟩ := hend key ⟨fun k hk => (hes k hk).trans (hkey k hk).symm, fun j k hjk hk => by
    rw [hkey j (by omega), hkey k hk]; exact sorted_le h (by omega) hk hjk, hN⟩ (.inl rfl) (fun j h1 h2 => by omega)
  have hl : LastAt t (r (.GPR xTmp1) s).toNat k := by
    refine ⟨hkN, ?_, fun j hj hkj => by have := e2 j hkj hj; rwa [hkey j hj] at this⟩
    rcases e1 with rfl | e1
    · exact Nat.le_trans (sorted_le h hkN hx (Nat.zero_le _)) hev
    · rwa [hkey k hkN] at e1
  obtain ⟨hi, hh⟩ := last_holds h hA hk hk8 hin hl
  refine ⟨u, k, cu, h19, hl, hi, hh, ?_⟩
  exact overlap_lookup_load_sound h hA (List.getElem_mem hi) hk hin hh

end

end Arm64

/-! ## The table the host builds -/

/-- The least `x` from `c` on with `p x`, or `cnt`. -/
def next (p : Nat → Bool) (cnt c : Nat) : Nat :=
  if c < cnt then if p c then c else next p cnt (c + 1) else c
termination_by cnt - c

theorem next_spec (p : Nat → Bool) (cnt c : Nat) :
    c ≤ next p cnt c ∧ (c ≤ cnt → next p cnt c ≤ cnt) ∧ (next p cnt c < cnt → p (next p cnt c) = true) ∧
      ∀ x, c ≤ x → x < next p cnt c → p x = false := by
  fun_induction next p cnt c with
  | case1 c h hp => exact ⟨Nat.le_refl _, fun _ => Nat.le_of_lt h, fun _ => hp, fun x h1 h2 => by omega⟩
  | case2 c h hp ih =>
    refine ⟨by omega, fun _ => ih.2.1 h, ih.2.2.1, fun x h1 h2 => ?_⟩
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · simpa using hp
    · exact ih.2.2.2 x hlt h2
  | case3 c h => exact ⟨Nat.le_refl _, id, fun h' => absurd h' h, fun x h1 h2 => by omega⟩

/-- Offsets `[lo, hi)` of an account, stored to directly or not. -/
structure Piece where
  lo : Nat
  hi : Nat
  direct : Bool
deriving DecidableEq

/-- Where the trapping piece after a run that ends at `hi` starts. -/
def trapFrom (hi len : Nat) : Nat := if hi = len then len else hi - 7

/-- The pieces of an account of `len` bytes from chunk `c` on; `at0` is where the next trapping
    piece starts. A run of marked chunks is direct, a trapping piece goes on to the end of the
    account, and the last 7 bytes of a run are in the trapping piece after it. -/
def split (m : Nat → Bool) (C cnt len : Nat) (at0 c : Nat) : List Piece :=
  if h : next m cnt c < cnt ∧ next m cnt c * C < len then
    let r := next m cnt c
    let e := next (fun x => !m x) cnt r
    let hi := min (e * C) len
    (if at0 < r * C then [⟨at0, len, false⟩] else []) ++
      ⟨r * C, hi, true⟩ :: split m C cnt len (trapFrom hi len) e
  else if at0 < len then [⟨at0, len, false⟩] else []
termination_by cnt - c
decreasing_by
  have h1 := next_spec m cnt c
  have h2 := next_spec (fun x => !m x) cnt (next m cnt c)
  have h3 : next (fun x => !m x) cnt (next m cnt c) ≠ next m cnt c := fun heq => by
    have := h2.2.2.1 (by rw [heq]; exact h.1)
    rw [heq, h1.2.2.1 h.1] at this
    exact absurd this (by decide)
  omega

/-- What the pieces from `at0` on satisfy. -/
structure Pieces (m : Nat → Bool) (C len at0 : Nat) (l : List Piece) : Prop where
  mem    : ∀ p ∈ l, at0 ≤ p.lo ∧ p.lo < p.hi ∧ p.hi ≤ len
  sorted : l.Pairwise fun p q => p.lo < q.lo
  first  : at0 < len → ∃ p ∈ l, p.lo = at0
  marks  : ∀ p ∈ l, p.direct = true → ∀ b, p.lo ≤ b → b < p.hi → m (b / C) = true
  tail   : ∀ p ∈ l, p.hi = len ∨ ∃ q ∈ l, p.lo < q.lo ∧ q.lo + 7 ≤ p.hi
  /-- Where the 8 bytes from `b` on are all marked, the last piece that starts at or below `b` is
      direct. -/
  direct : ∀ b, at0 ≤ b → b < len → (∀ x, b ≤ x → x ≤ b + 7 → x < len → m (x / C) = true) →
             ∃ q ∈ l, q.direct = true ∧ q.lo ≤ b ∧ ∀ p ∈ l, p.lo ≤ b → p.lo ≤ q.lo

theorem split_pieces {m : Nat → Bool} {C cnt len : Nat} (hC : 8 ≤ C) (hcnt : len ≤ cnt * C) :
    ∀ at0 c, at0 ≤ len → c ≤ cnt → at0 ≤ c * C → (at0 < len → c = 0 ∨ m c = false ∧ c * C ≤ at0 + 7 ∧ c * C < len) →
      Pieces m C len at0 (split m C cnt len at0 c) := by
  intro at0 c
  fun_induction split m C cnt len at0 c with
  | case1 at0 c h r e hi ih =>
    intro hat hc hac hinv
    have hr := next_spec m cnt c
    have he := next_spec (fun x => !m x) cnt r
    have hrc : c ≤ r := hr.1
    have hmr : m r = true := hr.2.2.1 h.1
    have hre : r < e := by
      rcases Nat.eq_or_lt_of_le he.1 with heq | hlt
      · exfalso
        have h1 : r < cnt := h.1
        have := he.2.2.1 (by omega)
        rw [← heq] at this
        simp [hmr] at this
      · exact hlt
    have hecnt : e ≤ cnt := he.2.1 (Nat.le_of_lt h.1)
    have hrun : ∀ x, r ≤ x → x < e → m x = true := fun x h1 h2 => by simpa using he.2.2.2 x h1 h2
    have hrlen : r * C < len := h.2
    have hmul : r * C + C ≤ e * C := by
      have := Nat.mul_le_mul_right C hre; rwa [Nat.succ_mul] at this
    have hcr : c * C ≤ r * C := Nat.mul_le_mul_right C hrc
    have hatr : at0 ≤ r * C := Nat.le_trans hac hcr
    have hhi : hi = min (e * C) len := rfl
    have hhilo : r * C < hi := by omega
    have hhilen : hi ≤ len := by omega
    generalize hn : trapFrom hi len = at1 at ih ⊢
    unfold trapFrom at hn
    have hat1 : (hi = len ∧ at1 = len) ∨ (hi < len ∧ hi = e * C ∧ at1 + 7 = hi) := by
      by_cases heq : hi = len
      · left; exact ⟨heq, by rw [← hn, ite_eq_left heq]⟩
      · right; rw [ite_eq_right heq] at hn; omega
    have hme : hi < len → e < cnt ∧ m e = false := fun hlt => by
      have : e < cnt := by
        rcases Nat.eq_or_lt_of_le hecnt with heq | hlt'
        · rw [heq] at hhi; omega
        · exact hlt'
      exact ⟨this, by simpa using he.2.2.1 this⟩
    have H := ih (by omega) hecnt (by omega) (fun hl => by
      rcases hat1 with ⟨_, h2⟩ | ⟨h1, h2, h3⟩
      · omega
      · exact Or.inr ⟨(hme h1).2, by omega, by omega⟩)
    have hlo1 : r * C < at1 := by omega
    have hsub : ∀ p, p ∈ (if at0 < r * C then [(⟨at0, len, false⟩ : Piece)] else []) →
        p = ⟨at0, len, false⟩ ∧ at0 < r * C := fun p hp => by
      split at hp
      · rename_i hlt; exact ⟨List.mem_singleton.mp hp, hlt⟩
      · cases hp
    have hq : (⟨r * C, hi, true⟩ : Piece) ∈ (if at0 < r * C then [(⟨at0, len, false⟩ : Piece)] else []) ++
        ⟨r * C, hi, true⟩ :: split m C cnt len at1 e :=
      List.mem_append_right _ (List.mem_cons_self ..)
    have hrest : ∀ p ∈ split m C cnt len at1 e, p ∈ (if at0 < r * C then [(⟨at0, len, false⟩ : Piece)] else []) ++
        ⟨r * C, hi, true⟩ :: split m C cnt len at1 e := fun p hp =>
      List.mem_append_right _ (List.mem_cons_of_mem _ hp)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨rfl, hlt⟩ := hsub p hp; exact ⟨Nat.le_refl _, by dsimp only; omega, Nat.le_refl _⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨hatr, hhilo, hhilen⟩
        · have := H.mem p hp; omega
    · refine List.pairwise_append.mpr ⟨?_, List.pairwise_cons.mpr ⟨fun p hp => ?_, H.sorted⟩, ?_⟩
      · split
        · exact List.pairwise_singleton ..
        · exact List.Pairwise.nil
      · have := H.mem p hp; dsimp only; omega
      · intro p hp q hq
        obtain ⟨rfl, hlt⟩ := hsub p hp
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hlt
        · have := H.mem q hq; dsimp only; omega
    · intro _
      by_cases hlt : at0 < r * C
      · exact ⟨⟨at0, len, false⟩, List.mem_append_left _ (by rw [ite_eq_left hlt]; exact List.mem_singleton.mpr rfl), rfl⟩
      · exact ⟨_, hq, by dsimp only; omega⟩
    · intro p hp hd b h1 h2
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨rfl, _⟩ := hsub p hp; cases hd
      · rcases List.mem_cons.mp hp with rfl | hp
        · dsimp only at h1 h2
          exact hrun _ ((Nat.le_div_iff_mul_le (by omega)).mpr h1)
            ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
        · exact H.marks p hp hd b h1 h2
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨rfl, _⟩ := hsub p hp; exact Or.inl rfl
      · rcases List.mem_cons.mp hp with rfl | hp
        · rcases hat1 with ⟨h1, _⟩ | ⟨h1, _, h3⟩
          · exact Or.inl h1
          · obtain ⟨q, hq', hqlo⟩ := H.first (by omega)
            exact Or.inr ⟨q, hrest q hq', by dsimp only; omega, by dsimp only; omega⟩
        · rcases H.tail p hp with h1 | ⟨q, hq', h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨q, hrest q hq', h2⟩
    · intro b hb1 hb2 hall
      have hbm : m (b / C) = true := hall b (Nat.le_refl _) (by omega) hb2
      -- `b` is not in the last 7 bytes of the run before, so its chunk is `c` or later
      have hbc : c ≤ b / C := by
        refine Nat.le_of_not_lt fun hlt => ?_
        have hbC : b < c * C := (Nat.div_lt_iff_lt_mul (by omega)).mp hlt
        rcases hinv (by omega) with h0 | ⟨h1, h2, h3⟩
        · subst h0; omega
        · have := hall (c * C) (by omega) (by omega) (by omega)
          rw [Nat.mul_div_cancel _ (by omega), h1] at this
          cases this
      have hrb : r ≤ b / C := Nat.le_of_not_lt fun hlt => by
        rw [hr.2.2.2 _ hbc hlt] at hbm; cases hbm
      have hrb' : r * C ≤ b := (Nat.le_div_iff_mul_le (by omega)).mp hrb
      by_cases hb : b < at1
      · refine ⟨_, hq, rfl, hrb', fun p hp hpb => ?_⟩
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨rfl, hlt⟩ := hsub p hp; exact Nat.le_of_lt hlt
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact Nat.le_refl _
          · have := H.mem p hp; omega
      · obtain ⟨q, hq', hqd, hqb, hqm⟩ := H.direct b (by omega) hb2 hall
        refine ⟨q, hrest q hq', hqd, hqb, fun p hp hpb => ?_⟩
        have := H.mem q hq'
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨rfl, hlt⟩ := hsub p hp; dsimp only; omega
        · rcases List.mem_cons.mp hp with rfl | hp
          · dsimp only; omega
          · exact hqm p hp hpb
  | case2 at0 c h hlt =>
    intro hat hc hac hinv
    refine ⟨?_, List.pairwise_singleton .., fun _ => ⟨_, List.mem_singleton.mpr rfl, rfl⟩, ?_, ?_, ?_⟩
    · intro p hp; rw [List.mem_singleton.mp hp]; exact ⟨Nat.le_refl _, hlt, Nat.le_refl _⟩
    · intro p hp hd; rw [List.mem_singleton.mp hp] at hd; cases hd
    · intro p hp; rw [List.mem_singleton.mp hp]; exact Or.inl rfl
    · intro b hb1 hb2 hall
      exfalso
      have hr := next_spec m cnt c
      have hbm : m (b / C) = true := hall b (Nat.le_refl _) (by omega) hb2
      have hbcnt : b / C < cnt := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hbc : c ≤ b / C := by
        refine Nat.le_of_not_lt fun hlt => ?_
        have hbC : b < c * C := (Nat.div_lt_iff_lt_mul (by omega)).mp hlt
        rcases hinv (by omega) with h0 | ⟨h1, h2, h3⟩
        · subst h0; omega
        · have := hall (c * C) (by omega) (by omega) h3
          rw [Nat.mul_div_cancel _ (by omega), h1] at this
          cases this
      have hrb : next m cnt c ≤ b / C := Nat.le_of_not_lt fun hlt => by
        rw [hr.2.2.2 _ hbc hlt] at hbm; cases hbm
      have : next m cnt c * C ≤ b := (Nat.le_div_iff_mul_le (by omega)).mp hrb
      exact h ⟨by omega, by omega⟩
  | case3 at0 c h hge =>
    intro hat hc hac hinv
    exact ⟨by simp, List.Pairwise.nil, fun hl => absurd hl hge, by simp, by simp,
      fun b h1 h2 => by omega⟩

/-- The table entry of a piece. Only one that ends where its account ends can grow it. -/
def Account.entry (A : Account) (p : Piece) : ExtEntry where
  vmAddr  := A.base + BitVec.ofNat 64 p.lo
  len     := BitVec.ofNat 64 (p.hi - p.lo)
  hostPtr := A.host + BitVec.ofNat 64 p.lo
  flags   := if p.direct then (if p.hi = A.len.toNat && A.growable then 5#32 else 1#32)
             else if A.writable then 2#32 else 0#32

/-- The pieces of an account; an empty one has an entry too, which a store can grow. -/
def Account.pieces (A : Account) : List Piece :=
  if A.len.toNat = 0 then [⟨0, 0, A.marked 0⟩] else split A.marked A.chunk A.cnt A.len.toNat 0 0

/-- The region table of the accounts, in address order. -/
def glue (accts : List Account) : List ExtEntry := accts.flatMap fun A => A.pieces.map A.entry

/-- What the host's accounts satisfy. -/
structure Account.Ok (A : Account) : Prop where
  fits  : A.stop ≤ 2 ^ 64
  chunk : 8 ≤ A.chunk
  cnt   : A.len.toNat ≤ A.cnt * A.chunk
  ro    : A.writable = false → ∀ c, A.marked c = false

theorem Account.Ok.pieces (h : A.Ok) (h0 : 0 < A.len.toNat) :
    Pieces A.marked A.chunk A.len.toNat 0 A.pieces := by
  unfold Account.pieces
  rw [ite_eq_right (by omega)]
  exact split_pieces h.chunk h.cnt 0 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) fun _ => Or.inl rfl

theorem Account.Ok.bounds (h : A.Ok) {p : Piece} (hp : p ∈ A.pieces) :
    p.lo ≤ p.hi ∧ p.hi ≤ A.len.toNat ∧ (p.lo < p.hi ∨ A.len.toNat = 0) := by
  by_cases h0 : A.len.toNat = 0
  · unfold Account.pieces at hp
    rw [ite_eq_left h0] at hp
    rw [List.mem_singleton.mp hp]
    exact ⟨Nat.le_refl _, Nat.zero_le _, Or.inr h0⟩
  · have := (h.pieces (by omega)).mem p hp; omega

theorem Account.Ok.entry_vm (h : A.Ok) {p : Piece} (hp : p ∈ A.pieces) :
    (A.entry p).vmAddr.toNat = A.base.toNat + p.lo := by
  have h1 := h.bounds hp
  have h2 := h.fits
  have h3 := A.base.isLt
  unfold Account.stop at h2
  simp only [Account.entry, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show p.lo < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]

theorem Account.Ok.entry_len (h : A.Ok) {p : Piece} (hp : p ∈ A.pieces) :
    (A.entry p).len.toNat = p.hi - p.lo := by
  have h1 := h.bounds hp
  have h2 := A.len.isLt
  simp only [Account.entry, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem Account.Ok.entry_stop (h : A.Ok) {p : Piece} (hp : p ∈ A.pieces) :
    OverlapRegionLookup.stop (A.entry p) = A.base.toNat + p.hi := by
  have := h.bounds hp
  unfold OverlapRegionLookup.stop
  rw [h.entry_vm hp, h.entry_len hp]; omega

theorem direct_entry {p : Piece} : Direct (A.entry p) ↔ p.direct = true := by
  unfold Direct Account.entry
  cases p.direct <;> cases A.writable <;> cases A.growable <;>
    by_cases h : p.hi = A.len.toNat <;> simp [h]

theorem Account.Ok.pieceOf (h : A.Ok) {p : Piece} (hp : p ∈ A.pieces) : PieceOf A (A.entry p) where
  lo := by rw [h.entry_vm hp]; omega
  hi := by have := h.bounds hp; rw [h.entry_stop hp]; unfold Account.stop; omega
  full := by have := h.bounds hp; rw [h.entry_len hp]; omega
  host := by
    simp only [Account.entry]
    generalize A.host = x, A.base = y, BitVec.ofNat 64 p.lo = z
    bv_omega
  marks := fun hd b h1 h2 => by
    rw [h.entry_vm hp] at h1
    rw [h.entry_stop hp] at h2
    have := h.bounds hp
    exact (h.pieces (by omega)).marks p hp (direct_entry.mp hd) _ (by omega) (by omega)
  traps := fun hd hw => by
    have : p.direct = false := by simpa using fun h' => hd (direct_entry.mpr h')
    simp [Traps, Account.entry, this, hw]

theorem mem_glue : e ∈ glue accts ↔ ∃ A ∈ accts, ∃ p ∈ A.pieces, A.entry p = e := by
  unfold glue; simp only [List.mem_flatMap, List.mem_map]

/-- **The host's table is coherent**, for any accounts and any marks. -/
theorem glue_coherent (hok : ∀ A ∈ accts, A.Ok)
    (hap : accts.Pairwise fun A B => A.stop ≤ B.base.toNat) :
    CoherentOverlappingTable accts (glue accts) where
  fits := fun A hA => (hok A hA).fits
  apart := hap
  sorted := by
    refine List.pairwise_flatMap.mpr ⟨fun A hA => ?_, ?_⟩
    · have h := hok A hA
      refine List.pairwise_map.mpr ?_
      by_cases h0 : A.len.toNat = 0
      · unfold Account.pieces; rw [ite_eq_left h0]; exact List.pairwise_singleton ..
      · refine (h.pieces (by omega)).sorted.imp_of_mem fun hp hq hlt => ?_
        rw [h.entry_vm hp, h.entry_vm hq]; omega
    · refine hap.imp_of_mem fun hA hB hAB => ?_
      intro x hx y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
      have h1 := (hok _ hA).bounds hp
      rw [(hok _ hA).entry_vm hp, (hok _ hA).entry_len hp, (hok _ hB).entry_vm hq]
      unfold Account.stop at hAB
      omega
  piece := fun e he => by
    obtain ⟨A, hA, p, hp, rfl⟩ := mem_glue.mp he
    exact ⟨A, hA, (hok A hA).pieceOf hp⟩
  head := fun A hA h0 => by
    obtain ⟨p, hp, hlo⟩ := ((hok A hA).pieces h0).first h0
    have := (hok A hA).bounds hp
    refine ⟨_, mem_glue.mpr ⟨A, hA, p, hp, rfl⟩, ?_, ?_⟩
    · rw [(hok A hA).entry_vm hp]; omega
    · rw [(hok A hA).entry_len hp]; omega
  tail := fun A hA e he hpe hpos => by
    obtain ⟨B, hB, p, hp, rfl⟩ := mem_glue.mp he
    have hBA : B = A := by
      have h1 := hpe.lo
      have h2 := hpe.hi
      have hq := (hok B hB).pieceOf hp
      have h3 := hq.lo
      have h4 := hq.hi
      unfold OverlapRegionLookup.stop at h2 h4
      exact account_unique hap hB hA h3 (by omega) h1 (by omega)
    subst hBA
    have h := hok B hB
    have hb := h.bounds hp
    rw [h.entry_len hp] at hpos
    rw [h.entry_stop hp, h.entry_vm hp]
    rcases (h.pieces (by omega)).tail p hp with h1 | ⟨q, hq, h1, h2⟩
    · left; unfold Account.stop; omega
    · right
      refine ⟨_, mem_glue.mpr ⟨B, hB, q, hq, rfl⟩, ?_, ?_⟩ <;> rw [h.entry_vm hq] <;> omega

/-- **A store to marked chunks goes through.** Where the 8 bytes from the address on are marked, or
    those of them the account has, the search of either target ends at a direct entry. The host marks 7 bytes
    past a store that trapped, so the store does not trap again. -/
theorem last_direct (hok : ∀ A ∈ accts, A.Ok)
    (hap : accts.Pairwise fun A B => A.stop ≤ B.base.toNat) (hA : A ∈ accts) (hk : 0 < k)
    (hk8 : k ≤ 8) (hin : A.Inside a k)
    (hm : ∀ b, a ≤ b → b ≤ a + 7 → b < A.stop → A.MarkedAt b) {i : Nat}
    (hl : LastAt (glue accts) a i) :
    ∃ hi : i < (glue accts).length, Holds (glue accts)[i] a k ∧ Direct (glue accts)[i] := by
  have h := glue_coherent hok hap
  obtain ⟨hi, hh⟩ := last_holds h hA hk hk8 hin hl
  refine ⟨hi, hh, ?_⟩
  have hO := hok A hA
  have hin' := hin
  unfold Account.Inside Account.stop at hin'
  obtain ⟨q, hq, hqd, hqa, hqm⟩ := (hO.pieces (by omega)).direct (a - A.base.toNat) (Nat.zero_le _)
    (by omega) fun x h1 h2 h3 => by
      have := hm (A.base.toNat + x) (by omega) (by omega) (by unfold Account.stop; omega)
      unfold Account.MarkedAt at this
      rwa [Nat.add_sub_cancel_left] at this
  have hmax := lastAt_max h hl hi _ (mem_glue.mpr ⟨A, hA, q, hq, rfl⟩)
    (by rw [hO.entry_vm hq]; omega)
  obtain ⟨B, hB, p, hp, hpe⟩ := mem_glue.mp (List.getElem_mem hi)
  rw [← hpe] at hh hmax ⊢
  have hBA : B = A := by
    have hbo := (hok B hB).bounds hp
    obtain ⟨h1, h2⟩ := hh
    rw [(hok B hB).entry_vm hp] at h1
    rw [(hok B hB).entry_stop hp] at h2
    exact account_unique hap hB hA (b := a) (by omega) (by unfold Account.stop; omega) hin.1
      (by unfold Account.stop; omega)
  subst hBA
  have h1 := hh.1
  rw [hO.entry_vm hp] at h1 hmax
  rw [hO.entry_vm hq] at hmax
  have hpq : p = q := by
    have hle := hqm p hp (by omega)
    obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨y, hy, rfl⟩ := List.getElem_of_mem hq
    have hs := List.pairwise_iff_getElem.mp (hO.pieces (by omega)).sorted
    rcases Nat.lt_trichotomy x y with hxy | rfl | hxy
    · have := hs x y hx hy hxy; omega
    · rfl
    · have := hs y x hy hx hxy; omega
  exact direct_entry.mpr (hpq ▸ hqd)

/-- **A store to marked chunks goes through on ARM64**: on the host's table the store helper leaves with the account's own host address
    and does not call the host. -/
theorem arm64_overlap_store_last_direct (hok : ∀ A ∈ accts, A.Ok)
    (hap : accts.Pairwise fun A B => A.stop ≤ B.base.toNat) (hA : A ∈ accts) {base tab : BitVec 64} {i : Nat} {s : ArmState}
    (S : ArmStore base i s (glue accts) tab)
    (hk : 0 < (r (.GPR Trjitt.Backend.Arm64IsaLemmas.xWin1) s).toNat) (hk8 : (r (.GPR Trjitt.Backend.Arm64IsaLemmas.xWin1) s).toNat ≤ 8)
    (hin : A.Inside (r (.GPR Trjitt.Backend.Arm64IsaLemmas.xWin0) s).toNat (r (.GPR Trjitt.Backend.Arm64IsaLemmas.xWin1) s).toNat)
    (hm : ∀ b, (r (.GPR Trjitt.Backend.Arm64IsaLemmas.xWin0) s).toNat ≤ b → b ≤ (r (.GPR Trjitt.Backend.Arm64IsaLemmas.xWin0) s).toNat + 7 →
      b < A.stop → A.MarkedAt b) :
    ∃ u, Trjitt.Backend.Arm64SlowMem.Cur base Trjitt.Backend.Arm64SlowMem.restMask s (i + 40) u ∧
      r (.GPR Trjitt.Backend.Arm64IsaLemmas.xTmp1) u = A.host + (r (.GPR Trjitt.Backend.Arm64IsaLemmas.xWin0) s - A.base) :=
  arm64_store_direct S (glue_coherent hok hap) hA hk hk8 hin fun k hl => by
    obtain ⟨hi, _, hd⟩ := last_direct hok hap hA hk hk8 hin hm hl
    exact ⟨hi, hd⟩

/-! ## What goes wrong otherwise -/

instance {e : ExtEntry} {a k : Nat} : Decidable (Holds e a k) := inferInstanceAs (Decidable (_ ∧ _))
instance {A : Account} {b : Nat} : Decidable (A.MarkedAt b) := inferInstanceAs (Decidable (_ = _))
instance {A : Account} {a k : Nat} : Decidable (A.Inside a k) := inferInstanceAs (Decidable (_ ∧ _))
deriving instance DecidableEq for ExtEntry

/-- Three chunks of 4 KiB, one of which is marked. -/
def demo (c : Nat) : Account :=
  ⟨0x400000000#64, 0x10000000#64, 12288#64, 4096, 3, fun x => x == c, true, false⟩

theorem demo_ok (c : Nat) : (demo c).Ok where
  fits  := show 0x400000000 + 12288 ≤ 2 ^ 64 by decide
  chunk := show 8 ≤ 4096 by decide
  cnt   := show 12288 ≤ 3 * 4096 by decide
  ro    := fun h => by cases h

theorem glue_demo0 : glue [demo 0] =
    [⟨0x400000000#64, 4096#64, 0x10000000#64, 1#32⟩, ⟨0x400000ff9#64, 8199#64, 0x10000ff9#64, 2#32⟩] := by
  decide +kernel

theorem glue_demo1 : glue [demo 1] =
    [⟨0x400000000#64, 12288#64, 0x10000000#64, 2#32⟩, ⟨0x400001000#64, 4096#64, 0x10001000#64, 1#32⟩,
     ⟨0x400001ff9#64, 4103#64, 0x10001ff9#64, 2#32⟩] := by
  decide +kernel

/-- If a run went on for 7 bytes past its last chunk, so that loads across its end find an entry,
    then an 8-byte store at offset 4095 would go through without asking and write 7 bytes to a chunk
    that is not marked, which the commit does not copy. -/
theorem tooth_run_past_its_end :
    let t : List ExtEntry := [⟨0x400000000#64, 4103#64, 0x10000000#64, 1#32⟩,
      ⟨0x400001000#64, 8192#64, 0x10001000#64, 2#32⟩]
    LastAt t 0x400000fff 0 ∧ Holds t[0] 0x400000fff 8 ∧ Direct t[0] ∧
      ∀ b, 0x400001000 ≤ b → b < 0x400000fff + 8 → ¬ (demo 0).MarkedAt b := by
  refine ⟨⟨by decide, by decide, fun j hj h0 => ?_⟩, by decide, by decide, fun b h1 h2 => ?_⟩
  · have : j = 1 := by simp only [List.length_cons, List.length_nil] at hj; omega
    subst this; exact (by decide : 0x400000fff < (0x400001000#64).toNat)
  · have : b = 0x400001000 ∨ b = 0x400001001 ∨ b = 0x400001002 ∨ b = 0x400001003 ∨
        b = 0x400001004 ∨ b = 0x400001005 ∨ b = 0x400001006 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- If the pieces did not overlap, no entry would hold an 8-byte load at offset 4095, from a marked
    chunk into the next one: an access violation inside the account. A store there finds no entry
    either, so it is refused, not lost. -/
theorem tooth_run_not_trimmed :
    let t : List ExtEntry := [⟨0x400000000#64, 4096#64, 0x10000000#64, 1#32⟩,
      ⟨0x400001000#64, 8192#64, 0x10001000#64, 2#32⟩]
    (demo 0).Inside 0x400000fff 8 ∧ ∀ e ∈ t, ¬ Holds e 0x400000fff 8 := by decide

/-- Likewise if a trapping piece ended where the next run starts: a load at offset 4092, from an
    unmarked chunk into a marked one, has no entry. -/
theorem tooth_trapping_piece_stops :
    let t : List ExtEntry := [⟨0x400000000#64, 4096#64, 0x10000000#64, 2#32⟩,
      ⟨0x400001000#64, 4096#64, 0x10001000#64, 1#32⟩, ⟨0x400001ff9#64, 4103#64, 0x10001ff9#64, 2#32⟩]
    (demo 1).Inside 0x400000ffc 8 ∧ ∀ e ∈ t, ¬ Holds e 0x400000ffc 8 := by decide

/-! ## A store that traps: the host's step and the second try -/

/-- **The host's answer to a trapped store of `k` bytes at `a`** (`mark` in `tests/overlap_cow.c`): the chunks of the store and of the 7
    bytes after it, as far as the account goes, are now the program's. -/
def Account.mark (A : Account) (a k : Nat) : Account :=
  { A with marked := fun c => A.marked c ||
      (decide ((a - A.base.toNat) / A.chunk ≤ c) && decide (c * A.chunk < min (a - A.base.toNat + k + 7) A.len.toNat)) }

/-- The accounts after the host has answered: the writable account that holds the store is marked (`owner` and `mark` in
    `tests/overlap_cow.c`), the others are as they were. -/
def markStore (accts : List Account) (a k : Nat) : List Account :=
  accts.map fun B => if B.Inside a k ∧ B.writable = true then B.mark a k else B

/-- The entry that decides a store at `a`, the last that starts at or below it, is direct. -/
def DirectAt (t : List ExtEntry) (a : Nat) : Prop := ∃ i, ∃ l : LastAt t a i, Direct (t[i]'l.1)

/-- The entry that decides a store at `a` traps: native code calls the host. -/
def TrapsAt (t : List ExtEntry) (a : Nat) : Prop := ∃ i, ∃ l : LastAt t a i, Traps (t[i]'l.1)

/-- The deciding entry is one entry. -/
theorem lastAt_unique {t : List ExtEntry} {a i j : Nat} (hi : LastAt t a i) (hj : LastAt t a j) : i = j := by
  obtain ⟨h1, h2, h3⟩ := hi
  obtain ⟨g1, g2, g3⟩ := hj
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := h3 j g1 h; omega
  · exact h
  · have := g3 i h1 h; omega

theorem not_directAt_of_trapsAt {t : List ExtEntry} {a : Nat} (h : TrapsAt t a) : ¬ DirectAt t a := by
  rintro ⟨j, lj, hd⟩
  obtain ⟨i, li, ht⟩ := h
  have e := lastAt_unique li lj
  subst e
  exact not_direct_of_traps ht hd

/-- **A store by native code and the host together**, with the calls of the host it takes. Where the entry that decides is direct the
    store is done with no call. Where it traps, the host is called once, marks (`markStore`) and publishes the table of the accounts
    as they then are, and the store is tried again: it is done if the entry that decides now is direct. There is no third case, so a
    store that this relation does not describe is one that never gets through. -/
inductive StoreRun (accts : List Account) (a k : Nat) : List Account → Nat → Prop
  | direct : DirectAt (glue accts) a → StoreRun accts a k accts 0
  | trapped : TrapsAt (glue accts) a → DirectAt (glue (markStore accts a k)) a → StoreRun accts a k (markStore accts a k) 1

theorem mark_ok (hO : A.Ok) (hw : A.writable = true) (a k : Nat) : (A.mark a k).Ok where
  fits := hO.fits
  chunk := hO.chunk
  cnt := hO.cnt
  ro := fun h => by rw [show (A.mark a k).writable = A.writable from rfl, hw] at h; cases h

theorem mark_marks (hO : A.Ok) (hk : 0 < k) (hlo : A.base.toNat ≤ a) {b : Nat} (h1 : a ≤ b) (h2 : b ≤ a + 7) (h3 : b < A.stop) :
    (A.mark a k).MarkedAt b := by
  have hc := hO.chunk
  unfold Account.stop at h3
  show (A.marked ((b - A.base.toNat) / A.chunk) ||
    (decide ((a - A.base.toNat) / A.chunk ≤ (b - A.base.toNat) / A.chunk) &&
      decide ((b - A.base.toNat) / A.chunk * A.chunk < min (a - A.base.toNat + k + 7) A.len.toNat))) = true
  have e1 : (a - A.base.toNat) / A.chunk ≤ (b - A.base.toNat) / A.chunk := Nat.div_le_div_right (by omega)
  have e2 : (b - A.base.toNat) / A.chunk * A.chunk ≤ b - A.base.toNat := Nat.div_mul_le_self _ _
  have e3 : (b - A.base.toNat) / A.chunk * A.chunk < min (a - A.base.toNat + k + 7) A.len.toNat := by
    rw [Nat.lt_min]; omega
  rw [decide_eq_true e1, decide_eq_true e3]
  simp

theorem markStore_ok (hok : ∀ A ∈ accts, A.Ok) (a k : Nat) : ∀ B ∈ markStore accts a k, B.Ok := by
  intro B hB
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hB
  split
  · rename_i h; exact mark_ok (hok C hC) h.2 a k
  · exact hok C hC

theorem markStore_apart (hap : accts.Pairwise fun A B => A.stop ≤ B.base.toNat) (a k : Nat) :
    (markStore accts a k).Pairwise fun A B => A.stop ≤ B.base.toNat := by
  have e : ∀ B : Account, (if B.Inside a k ∧ B.writable = true then B.mark a k else B).stop = B.stop ∧
      (if B.Inside a k ∧ B.writable = true then B.mark a k else B).base = B.base := fun B => by
    split <;> exact ⟨rfl, rfl⟩
  refine List.pairwise_map.mpr (hap.imp fun {A B} h => ?_)
  rw [(e A).1, (e B).2]
  exact h

/-- **After the host's step the store is direct.** The entry that decides a store of at most 8 bytes inside a writable account, in
    the table of the accounts as the host has marked them, holds the store, is direct and is a part of that account. -/
theorem marked_store_direct (hok : ∀ A ∈ accts, A.Ok) (hap : accts.Pairwise fun A B => A.stop ≤ B.base.toNat) (hA : A ∈ accts)
    (hw : A.writable = true) (hk : 0 < k) (hk8 : k ≤ 8) (hin : A.Inside a k) :
    ∃ i, ∃ l : LastAt (glue (markStore accts a k)) a i,
      Holds ((glue (markStore accts a k))[i]'l.1) a k ∧ Direct ((glue (markStore accts a k))[i]'l.1) := by
  have hok' := markStore_ok hok a k
  have hap' := markStore_apart hap a k
  have hA' : A.mark a k ∈ markStore accts a k :=
    List.mem_map.mpr ⟨A, hA, by rw [ite_eq_left ⟨hin, hw⟩]⟩
  have hin' : (A.mark a k).Inside a k := hin
  obtain ⟨i, hl⟩ := lastAt_exists (exists_below (glue_coherent hok' hap') hA' hk hin')
  obtain ⟨hi, hh, hd⟩ := last_direct hok' hap' hA' hk hk8 hin'
    (fun b h1 h2 h3 => mark_marks (hok A hA) hk hin.1 h1 h2 h3) hl
  exact ⟨i, hl, hh, hd⟩

/-- **A store traps at most once.** A store of at most 8 bytes inside a writable account always gets through, with no call of the
    host or with exactly one, and then the entry that decides it is direct and holds it. The count is 1 exactly when the deciding entry
    of the table before it traps. -/
theorem store_traps_at_most_once (hok : ∀ A ∈ accts, A.Ok) (hap : accts.Pairwise fun A B => A.stop ≤ B.base.toNat) (hA : A ∈ accts)
    (hw : A.writable = true) (hk : 0 < k) (hk8 : k ≤ 8) (hin : A.Inside a k) :
    ∃ accts' n, StoreRun accts a k accts' n ∧ n ≤ 1 ∧ (n = 1 ↔ TrapsAt (glue accts) a) ∧
      ∃ i, ∃ l : LastAt (glue accts') a i, Holds ((glue accts')[i]'l.1) a k ∧ Direct ((glue accts')[i]'l.1) := by
  have coh := glue_coherent hok hap
  obtain ⟨i, hl⟩ := lastAt_exists (exists_below coh hA hk hin)
  obtain ⟨hi, hh⟩ := last_holds coh hA hk hk8 hin hl
  by_cases hd : Direct (glue accts)[i]
  · have hD : DirectAt (glue accts) a := ⟨i, hl, hd⟩
    refine ⟨accts, 0, .direct hD, Nat.zero_le _, ⟨fun h => absurd h (by decide), fun h => absurd hD (not_directAt_of_trapsAt h)⟩, i, hl, hh, hd⟩
  · have hp := pieceOf_of_holds coh hA (List.getElem_mem hi) hk hin hh
    have hT : TrapsAt (glue accts) a := ⟨i, hl, hp.traps hd hw⟩
    obtain ⟨j, lj, hj, hdj⟩ := marked_store_direct hok hap hA hw hk hk8 hin
    exact ⟨markStore accts a k, 1, .trapped hT ⟨j, lj, hdj⟩, Nat.le_refl _, ⟨fun _ => hT, fun _ => rfl⟩, j, lj, hj, hdj⟩

theorem glue_demo1_marked : glue (markStore [demo 1] 0x400001ffa 8) =
    [⟨0x400000000#64, 12288#64, 0x10000000#64, 2#32⟩, ⟨0x400001000#64, 8192#64, 0x10001000#64, 1#32⟩] := by
  decide +kernel

/-- **A store to the last 7 bytes of a marked run takes exactly one call of the host**, although its chunk is marked: the last entry
    at or below offset 8186 is the trapping one from 8185 on. The host's step (`markStore`) marks the 7 bytes after the store too, so
    the next chunk, and in the table it then publishes the store is direct. -/
theorem run_end_traps_once :
    (demo 1).MarkedAt 0x400001ffa ∧ LastAt (glue [demo 1]) 0x400001ffa 2 ∧ (∃ e, (glue [demo 1])[2]? = some e ∧ Traps e) ∧
      StoreRun [demo 1] 0x400001ffa 8 (markStore [demo 1] 0x400001ffa 8) 1 ∧
      (∀ accts' n, StoreRun [demo 1] 0x400001ffa 8 accts' n → n = 1) ∧
      glue (markStore [demo 1] 0x400001ffa 8) =
        [⟨0x400000000#64, 12288#64, 0x10000000#64, 2#32⟩, ⟨0x400001000#64, 8192#64, 0x10001000#64, 1#32⟩] := by
  have hl : LastAt (glue [demo 1]) 0x400001ffa 2 := by
    rw [glue_demo1]
    refine ⟨by decide, by decide, fun j hj h0 => ?_⟩
    simp only [List.length_cons, List.length_nil] at hj; omega
  have ht : TrapsAt (glue [demo 1]) 0x400001ffa := by
    refine ⟨2, hl, ?_⟩
    have key : ∀ (t : List ExtEntry) (h2 : 2 < t.length),
        t = [⟨0x400000000#64, 12288#64, 0x10000000#64, 2#32⟩, ⟨0x400001000#64, 4096#64, 0x10001000#64, 1#32⟩,
          ⟨0x400001ff9#64, 4103#64, 0x10001ff9#64, 2#32⟩] → Traps t[2] := by
      intro t h2 e; subst e; decide +revert
    exact key _ _ glue_demo1
  obtain ⟨accts', n, hrun, -, hn, -⟩ := store_traps_at_most_once (accts := [demo 1]) (A := demo 1) (a := 0x400001ffa) (k := 8)
    (fun A hA => by rw [List.mem_singleton.mp hA]; exact demo_ok 1) (List.pairwise_singleton ..) (List.mem_singleton.mpr rfl) rfl
    (by decide) (by decide) (by decide)
  have h1 : n = 1 := hn.mpr ht
  subst h1
  have hrun' : StoreRun [demo 1] 0x400001ffa 8 (markStore [demo 1] 0x400001ffa 8) 1 := by
    cases hrun with
    | trapped _ hd => exact .trapped ht hd
  refine ⟨by decide, hl, ⟨_, by rw [glue_demo1]; rfl, by decide⟩, hrun', fun accts'' m hr => ?_, glue_demo1_marked⟩
  cases hr with
  | direct hd => exact absurd hd (not_directAt_of_trapsAt ht)
  | trapped _ _ => rfl

/-- **The first entry that holds a store can trap although its chunk is marked.** A helper that takes that
    entry asks the host, finds it again and reports an access violation. The last entry that starts at or
    below the address is direct, which is why both targets search for that one. -/
theorem first_match_refuses_marked :
    (∃ e, (glue [demo 1]).find? (fun e => decide (Holds e 0x400001000 8)) = some e ∧ Traps e) ∧
    (∃ e ∈ glue [demo 1], Holds e 0x400001000 8 ∧ Direct e) ∧
    ∀ b, 0x400001000 ≤ b → b < 0x400001000 + 8 → (demo 1).MarkedAt b := by
  rw [glue_demo1]
  refine ⟨⟨_, rfl, by decide⟩, by decide, fun b h1 h2 => ?_⟩
  have : b = 0x400001000 ∨ b = 0x400001001 ∨ b = 0x400001002 ∨ b = 0x400001003 ∨
      b = 0x400001004 ∨ b = 0x400001005 ∨ b = 0x400001006 ∨ b = 0x400001007 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

#trjitt_verify_axioms overlap_lookup_load_sound
#trjitt_verify_axioms overlap_lookup_store_marks_all_chunks
#trjitt_verify_axioms overlap_lookup_store_unmarked_traps
#trjitt_verify_axioms last_holds
#trjitt_verify_axioms x64_pick
#trjitt_verify_axioms arm64_load
#trjitt_verify_axioms arm64_overlap_load_last
#trjitt_verify_axioms arm64_overlap_store
#trjitt_verify_axioms arm64_overlap_store_last_direct
#trjitt_verify_axioms marked_store_direct
#trjitt_verify_axioms store_traps_at_most_once
#trjitt_verify_axioms run_end_traps_once
#trjitt_verify_axioms glue_coherent
#trjitt_verify_axioms last_direct
#trjitt_verify_axioms tooth_run_past_its_end
#trjitt_verify_axioms tooth_run_not_trimmed
#trjitt_verify_axioms tooth_trapping_piece_stops
#trjitt_verify_axioms first_match_refuses_marked

end Trjitt.OverlapRegionLookup
