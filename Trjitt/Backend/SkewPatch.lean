-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.SkewTable

/-! A minimal in-place load callback. Only the candidate length changes. -/
namespace Trjitt.Backend.X64HostOracle
open Sbpf Emit.MemAndCallSim

def HostLayout.openRow (L : HostLayout) (C : Capacity) (k : Nat) : HostLayout :=
  { L with ext := fun j => { L.ext j with
      len := if j = k then ((L.ext j).reveal C).len else (L.ext j).len } }

variable {C : Capacity} {L L' : HostLayout} {m : GuestMem} {v : UInt64} {n k : Nat}

theorem HostLayout.openRow_wider (L : HostLayout) (C : Capacity) (k : Nat) : L.Wider (L.openRow C k) :=
  .of_rows rfl rfl fun j _ => ⟨rfl, rfl, rfl, by
    show (L.ext j).len.toNat ≤ (if j = k then ((L.ext j).reveal C).len else (L.ext j).len).toNat
    split
    · exact (L.ext j).len_le C
    · exact Nat.le_refl _⟩

theorem HostLayout.openRow_same (L : HostLayout) (C : Capacity) (k : Nat) :
    (L.openRow C k).reveal C = L.reveal C := by
  suffices e : ((L.openRow C k).reveal C).ext = (L.reveal C).ext from
    congrArg (fun f => {L with ext := f}) e
  funext j
  change ((L.openRow C k).ext j).reveal C = (L.ext j).reveal C
  by_cases h : j = k
  · simp only [openRow, ite_eq_left h]
    exact (L.ext j).reveal_idem C
  · simp only [openRow, ite_eq_right h]

theorem SkewTableOk.openRow (T : SkewTableOk C L m) (k : Nat) : SkewTableOk C (L.openRow C k) m :=
  ⟨by rw [HostLayout.openRow_same]; exact T.logical⟩

theorem HostLayout.openRow_owns {sp : HostSpan} (h : (L.openRow C k).Owns m sp) : L.Owns m sp := by
  cases h with
  | flat r => exact .flat r
  | table => exact .table
  | ext i hi => exact .ext i hi

/-- Everything required to fulfill the load is fixed by the physical table,
the request, and the capacity known to this host. -/
structure Opens (C : Capacity) (L : HostLayout) (v : UInt64) (n k : Nat) : Prop where
  cand : Candidate L v k
  fits : v.toNat - (L.ext k).vmAddr.toNat + n ≤ ((L.ext k).reveal C).len.toNat

theorem SkewTableOk.opens (T : SkewTableOk C L m) (miss : ¬ L.LoadHit m v n)
    (ok : GuestLoadOk m v n) : ∃ k, Opens C L v n k := by
  rcases T.logical.loadHit ok with h | ⟨k, c, fits⟩
  · exact absurd (.inl h) miss
  · exact ⟨k, c.physical, fits⟩

theorem Opens.hit (o : Opens C L v n k) (m : GuestMem) : (L.openRow C k).LoadHit m v n := by
  refine .inr ⟨k, ⟨o.cand.lt, o.cand.le, o.cand.last⟩, ?_⟩
  simp only [HostLayout.openRow, ↓reduceIte]
  exact o.fits

theorem Opens.transfer (o : Opens C L v n k) (hn : L'.count = L.count)
    (he : ∀ j, j < L.count → L'.ext j = L.ext j) : Opens C L' v n k :=
  ⟨o.cand.of_eq hn he, by rw [he k o.cand.lt]; exact o.fits⟩

/-- Change just one row's flags. The load search only inspects starts and lengths. -/
def HostLayout.setRowFlags (L : HostLayout) (k : Nat) (flags : BitVec 32) : HostLayout :=
  { L with ext := fun j => { L.ext j with flags := if j = k then flags else (L.ext j).flags } }

theorem HostLayout.setRowFlags_hit (f : BitVec 32) :
    (L.setRowFlags k f).LoadHit m v n ↔ L.LoadHit m v n := by
  constructor <;> rintro (flat | ⟨i, c, fits⟩)
  · exact .inl flat
  · exact .inr ⟨i, ⟨c.lt, c.le, c.last⟩, fits⟩
  · exact .inl flat
  · exact .inr ⟨i, ⟨c.lt, c.le, c.last⟩, fits⟩

/-- The guest can read the bytes even though the chosen physical row is shut.
    The checked logical table supplies the capacity and forces the lazy flag. -/
theorem SkewTableOk.open_shut (T : SkewTableOk C L m) (ok : GuestLoadOk m v n)
    (flat : ∀ rid, ¬ ((getRegion m rid).vaddr.toNat ≤ v.toNat ∧
      v.toNat - (getRegion m rid).vaddr.toNat + n ≤ (getRegion m rid).data.size))
    (cand : Candidate L v k) (shut : (L.ext k).len = 0) :
    ¬ L.LoadHit m v n ∧ (L.ext k).flags &&& 8 ≠ 0 ∧
    ((L.openRow C k).ext k).len = C (L.ext k).vmAddr ∧ (L.openRow C k).LoadHit m v n := by
  have pos := ok.1
  have zero : (L.ext k).len.toNat = 0 := by rw [shut]; rfl
  have miss : ¬ L.LoadHit m v n := by
    rintro (⟨r, h⟩ | ⟨j, c, h⟩)
    · exact flat r h
    · rw [c.unique cand] at h
      omega
  obtain ⟨j, o⟩ := T.opens miss ok
  have eq := o.cand.unique cand
  subst j
  have short : (L.ext k).len.toNat < ((L.ext k).reveal C).len.toNat := by
    have := o.fits
    omega
  refine ⟨miss, (ExtEntry.short short).1, ?_, o.hit m⟩
  simp only [HostLayout.openRow, ↓reduceIte]
  simp only [ExtEntry.reveal] at short ⊢
  split at short <;> simp_all

namespace LazyWitness

/-- One copy-on-write byte, initially unreadable in the physical table. -/
def byteMem : GuestMem :=
  ⟨⟨0, ⟨#[]⟩, false⟩, ⟨0x200000000, ⟨#[]⟩, true⟩, ⟨0x300000000, ⟨#[]⟩, true⟩,
   ⟨0x400000000, ⟨#[]⟩, true⟩, #[⟨0x400001000, ⟨#[42]⟩, true⟩]⟩

def byteLayout : HostLayout :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0x400040, 0x400000, 1,
   fun _ => ⟨0x400001000, 0, 0x400040, 10⟩, fun _ => .ext 0⟩

theorem byte_ready :
    SkewTableOk (fun _ => 1) byteLayout byteMem ∧ GuestLoadOk byteMem 0x400001000 1 ∧
    Candidate byteLayout 0x400001000 0 ∧ (byteLayout.ext 0).len = 0 ∧
    ∀ rid, ¬ ((getRegion byteMem rid).vaddr.toNat ≤ (0x400001000 : UInt64).toNat ∧
      (0x400001000 : UInt64).toNat - (getRegion byteMem rid).vaddr.toNat + 1 ≤
        (getRegion byteMem rid).data.size) := by
  let S : Shape := ⟨fun rid => .of (getRegion byteMem rid), #[⟨0x400001000, 1, true⟩]⟩
  have hs : S.Of byteMem := by
    refine ⟨fun _ => rfl, rfl, fun i hi => ?_⟩
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rfl
  have ck : skewTableB (fun _ => 1) S byteLayout = true := by decide +kernel
  refine ⟨(skewTableB_sound hs ck).1,
    ⟨by decide, by decide, .inr ⟨0, by decide, by decide, by decide⟩⟩,
    ⟨by decide, by decide, fun j hj hj' => absurd hj (Nat.not_lt_of_ge (Nat.le_of_lt_succ hj'))⟩,
    rfl, fun rid => ?_⟩
  cases rid <;> decide +kernel

end LazyWitness

#trjitt_verify_axioms SkewTableOk.open_shut
#trjitt_verify_axioms LazyWitness.byte_ready
#trjitt_verify_axioms Opens.hit
#trjitt_verify_axioms SkewTableOk.openRow
end Trjitt.Backend.X64HostOracle
