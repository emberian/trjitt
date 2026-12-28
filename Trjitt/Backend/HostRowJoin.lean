import Trjitt.Backend.X64HostOracle

/-!
When a load reveals a hidden balance, two pieces of an input region become one.
The first row keeps its addresses. The second row supplies the right edge and
the flags that say what to do at that edge. Rows after it move down one place.
This file proves the widening and retry obligations of the load callback for
that change to the table. The host still owes the memory mapping and the ABI.
-/
namespace Trjitt.Backend.X64HostOracle.HostLayout

open ZellicX86 Trjitt.Sbpf

/-- Join the two pieces at indices `i` and `i+1`, including the gap between them. -/
def joinAt (L : HostLayout) (i : Nat) : HostLayout :=
  let a := L.ext i
  let b := L.ext (i + 1)
  { L with
    count := L.count - 1
    ext := fun k =>
      if k < i then L.ext k
      else if k = i then { a with len := b.vmAddr - a.vmAddr + b.len, flags := b.flags }
      else L.ext (k + 1)
    home := fun k => if k ≤ i then L.home k else L.home (k + 1) }

/-- The two rows have a common address translation and store permission.
    The end of the second row may be exactly one past the last guest address. -/
structure Joinable (L : HostLayout) (i : Nat) : Prop where
  pair : i + 1 < L.count
  gap : (L.ext i).vmAddr.toNat + (L.ext i).len.toNat < (L.ext (i + 1)).vmAddr.toNat
  fits : (L.ext (i + 1)).vmAddr.toNat - (L.ext i).vmAddr.toNat + (L.ext (i + 1)).len.toNat < 2 ^ 64
  ptr : (L.ext (i + 1)).hostPtr = Addr.add (L.ext i).hostPtr
    ((L.ext (i + 1)).vmAddr.toNat - (L.ext i).vmAddr.toNat)
  perm : (L.ext (i + 1)).flags &&& 3 = (L.ext i).flags &&& 3

variable {L : HostLayout} {i : Nat}

theorem Joinable.length (h : L.Joinable i) :
    ((L.joinAt i).ext i).len.toNat =
      (L.ext (i + 1)).vmAddr.toNat - (L.ext i).vmAddr.toNat + (L.ext (i + 1)).len.toNat := by
  have high := h.gap
  have fits := h.fits
  simp only [joinAt, Nat.lt_irrefl, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_sub]
  omega

/-- Every old row remains usable as one span, including a cached writable window
    into the second piece or into a later row whose index changed. -/
theorem Joinable.wider (h : L.Joinable i) : L.Wider (L.joinAt i) := by
  refine ⟨rfl, fun k hk => ?_⟩
  have count : (L.joinAt i).count = L.count - 1 := rfl
  have pair := h.pair
  by_cases outside : k < i ∨ i + 1 < k
  · have copy : ∃ j, j < (L.joinAt i).count ∧ (L.joinAt i).ext j = L.ext k := by
      rcases outside with before | after
      · exact ⟨k, by omega, by simp [joinAt, before]⟩
      · exact ⟨k - 1, by omega, by
          simp [joinAt, show ¬ k - 1 < i by omega, show k - 1 ≠ i by omega, show k - 1 + 1 = k by omega]⟩
    obtain ⟨j, hj, e⟩ := copy
    refine ⟨j, hj, ?_⟩
    rw [e, Nat.sub_self]
    exact ⟨Nat.le_refl _, Nat.le_refl _, (BitVec.add_zero _).symm, id⟩
  refine ⟨i, by omega, ?_⟩
  rw [h.length]
  have gap := h.gap
  simp only [joinAt, Nat.lt_irrefl, ↓reduceIte]
  rcases show k = i ∨ k = i + 1 by omega with rfl | rfl
  · exact ⟨Nat.le_refl _, by omega, by rw [Nat.sub_self]; exact (BitVec.add_zero _).symm,
      fun w => h.perm.trans w⟩
  · exact ⟨by omega, by omega, h.ptr, id⟩

/-- A load starting in the left piece or gap and ending in the joined span
    now hits. In particular a scalar load may cross either edge of a balance. -/
theorem Joinable.retry (h : L.Joinable i) {v : UInt64} {width : Nat} (m : GuestMem)
    (atLeft : Candidate L v i)
    (ends : v.toNat + width ≤ (L.ext (i + 1)).vmAddr.toNat + (L.ext (i + 1)).len.toNat) :
    (L.joinAt i).LoadHit m v width := by
  have count : (L.joinAt i).count = L.count - 1 := rfl
  have pair := h.pair
  have lo := atLeft.le
  have gap := h.gap
  refine .inr ⟨i, ⟨by omega, by simpa [joinAt] using lo, ?_⟩, ?_⟩
  · intro j hj hj'
    simpa [joinAt, show ¬ j < i by omega, Nat.ne_of_gt hj] using atLeft.last (j + 1) (by omega) (by omega)
  · rw [h.length]
    simp only [joinAt, Nat.lt_irrefl, ↓reduceIte]
    omega

/- A 96-byte writable header with its eight lamport bytes hidden, between
   two other rows. The first piece carries lazy-read and growable flags. -/
private def balanceRows : HostLayout :=
  ⟨fun _ => 0, fun _ => 0, fun i => BitVec.ofNat 64 (0x500000 + 256*i), 0x400000, 4,
   (fun | 0 => ⟨0x400000000, 32, 0x500000, 1⟩
        | 1 => ⟨0x400000100, 72, 0x500100, 13⟩
        | 2 => ⟨0x400000150, 16, 0x500150, 1⟩
        | _ => ⟨0x400000200, 32, 0x500200, 1⟩),
   fun i => .ext (if i ≤ 1 then i else i - 1)⟩

private def balanceMem : GuestMem :=
  ⟨⟨0, ⟨#[]⟩, false⟩, ⟨0x200000000, ⟨#[]⟩, true⟩, ⟨0x300000000, ⟨#[]⟩, true⟩,
   ⟨0x400000000, ⟨#[]⟩, true⟩, #[⟨0x400000000, ⟨Array.replicate 32 0⟩, true⟩,
   ⟨0x400000100, ⟨Array.replicate 96 0⟩, true⟩, ⟨0x400000200, ⟨Array.replicate 32 0⟩, true⟩]⟩

/-- A load that straddles the start of the gap goes from a miss to a hit.
    The last row is now third, with its address and rights unchanged. -/
theorem balance_join :
    let L := balanceRows
    let K := L.joinAt 1
    GuestLoadOk balanceMem 0x400000147 8 ∧ ¬ L.LoadHit balanceMem 0x400000147 8 ∧
      K.LoadHit balanceMem 0x400000147 8 ∧
      L.Wider K ∧ K.count = 3 ∧ K.ext 2 = L.ext 3 ∧ (K.ext 1).flags = 1 := by
  have h : balanceRows.Joinable 1 := by constructor <;> decide +kernel
  have cand : Candidate balanceRows 0x400000147 1 := by
    refine ⟨by decide, by decide, fun j hj hj' => ?_⟩
    change j < 4 at hj'
    rcases show j = 2 ∨ j = 3 by omega with rfl | rfl <;> decide
  have valid : GuestLoadOk balanceMem 0x400000147 8 :=
    ⟨by decide, by decide, .inr ⟨1, by decide, by decide +kernel, by decide +kernel⟩⟩
  refine ⟨valid, ?_, h.retry _ cand (by decide), h.wider, rfl, rfl, rfl⟩
  rintro (⟨rid, hflat⟩ | ⟨k, other, bound⟩)
  · cases rid <;> revert hflat <;> decide +kernel
  · obtain rfl := other.unique cand
    exact (by decide : ¬ (0x400000147 : UInt64).toNat - (balanceRows.ext 1).vmAddr.toNat + 8 ≤
      (balanceRows.ext 1).len.toNat) bound

#trjitt_verify_axioms balance_join
#trjitt_verify_axioms Joinable.wider
#trjitt_verify_axioms Joinable.retry

end Trjitt.Backend.X64HostOracle.HostLayout
