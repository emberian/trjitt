import Trjitt.AxiomGate
import Trjitt.SvmSyscalls
import Trjitt.Backend.BackwardBuf
import Trjitt.Ir.SlotSpecPrefix

/-!
# Models of the memory and logging syscalls (`Trjitt.Ir.SlotSpec`)

`memModel c` lets the prefix evaluator step through the memory and logging syscalls of
`solanaBuiltinSyscallHandler c`. `Trjitt.Ir.SlotSpecHost` adds the rest (`builtinModel`).

* `sol_memcpy_`, `sol_memmove_`: the destination bytes become the source bytes and the
  destination marks become the source marks;
* `sol_memset_`: the destination bytes become one value and are unmarked;
* `sol_memcmp_`: when the first difference comes before any marked byte, or no compared byte is
  marked, the 4-byte result is the template's and is unmarked; otherwise it is marked;
* `sol_log_`, `sol_log_64_`, `sol_log_compute_units_`: only `r0` changes.

Pointers and lengths must be unmarked. The models ignore every condition under which the
handler halts (compute budget, overlap, alignment, invalid UTF-8): `memModel_sound` only
speaks about calls from which the handler continues, and a call that halts halts identically
in the original and the residual program because the syscall slot itself is never rewritten.

A new intrinsic is added by writing its model and proving `SysModel.Sound` for it; nothing in
the certificate or the soundness theorems changes.
-/

namespace Trjitt.Ir.SlotSpec

open Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Backend

/-! ## 1. Byte ranges: copy, fill, compare -/

theorem ite_of_pos {c : Prop} [Decidable c] {α : Sort _} (hc : c) (a b : α) :
    (if c then a else b) = a := by
  simp only [hc, ↓reduceIte]

theorem blit_get! (dst : ByteArray) (dOff : Nat) (src : ByteArray) (sOff len i : Nat)
    (hsrc : sOff + len ≤ src.size) (hdst : dOff + len ≤ dst.size) (hi : i < dst.size) :
    (blitBytesSlice dst dOff src sOff len).get! i =
      if dOff ≤ i ∧ i < dOff + len then src.get! (sOff + (i - dOff)) else dst.get! i := by
  have hcond : (decide (sOff + len ≤ src.size) && decide (dOff + len ≤ dst.size)) = true := by
    simp only [hsrc, hdst, decide_true, Bool.and_self]
  unfold blitBytesSlice
  simp only [hcond, ↓reduceIte]
  by_cases h1 : i < dOff
  · rw [BackwardBuf.copySlice_inPlace_get!_left src dst sOff dOff len i false hsrc hdst h1]
    have hn : ¬ (dOff ≤ i ∧ i < dOff + len) := by omega
    simp only [hn, ↓reduceIte]
  · by_cases h2 : i < dOff + len
    · obtain ⟨k, rfl⟩ : ∃ k, i = dOff + k := ⟨i - dOff, by omega⟩
      rw [BackwardBuf.copySlice_inPlace_get!_mid src dst sOff dOff len k false hsrc hdst (by omega)]
      have hy : dOff ≤ dOff + k ∧ dOff + k < dOff + len := by omega
      simp only [hy, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    · rw [BackwardBuf.copySlice_inPlace_get!_right src dst sOff dOff len i false hsrc hdst
        (by omega) hi]
      have hn : ¬ (dOff ≤ i ∧ i < dOff + len) := by omega
      simp only [hn, ↓reduceIte]

theorem fillGo_get! (off : Nat) (v : UInt8) : ∀ (k : Nat) (acc : ByteArray) (i : Nat),
    (fillBytesSpec.go off v k acc).get! i =
      if off ≤ i ∧ i < off + k ∧ i < acc.size then v else acc.get! i
  | 0, acc, i => by
    have hn : ¬ (off ≤ i ∧ i < off + 0 ∧ i < acc.size) := by omega
    simp only [fillBytesSpec.go, hn, ↓reduceIte]
  | k + 1, acc, i => by
    simp only [fillBytesSpec.go]
    rw [fillGo_get! off v k, get!_set!, ByteArray.size_set!]
    by_cases hA : off ≤ i ∧ i < off + k ∧ i < acc.size
    · have hC : off ≤ i ∧ i < off + (k + 1) ∧ i < acc.size := by omega
      rw [ite_of_pos hA, ite_of_pos hC]
    · by_cases hB : off + k = i ∧ off + k < acc.size
      · have hC : off ≤ i ∧ i < off + (k + 1) ∧ i < acc.size := by omega
        rw [ite_of_not hA, ite_of_pos hB, ite_of_pos hC]
      · have hC : ¬ (off ≤ i ∧ i < off + (k + 1) ∧ i < acc.size) := by omega
        rw [ite_of_not hA, ite_of_not hB, ite_of_not hC]

theorem fill_get! (dst : ByteArray) (off len : Nat) (v : UInt8) (i : Nat) :
    (fillBytes dst off len v).get! i =
      if off ≤ i ∧ i < off + len ∧ i < dst.size then v else dst.get! i :=
  fillGo_get! off v len dst i

theorem compareGo_congr (a1 a2 t1 t2 : ByteArray) : ∀ (rem i1 i2 : Nat),
    (∀ k, k < rem → a1.get! (i1 + k) = t1.get! (i1 + k) ∧ a2.get! (i2 + k) = t2.get! (i2 + k)) →
    compareBytesDiffAt.go a1 a2 i1 i2 rem = compareBytesDiffAt.go t1 t2 i1 i2 rem
  | 0, _, _, _ => rfl
  | r + 1, i1, i2, h => by
    simp only [compareBytesDiffAt.go]
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0.1, h0.2]
    split
    · rfl
    · exact compareGo_congr a1 a2 t1 t2 r (i1 + 1) (i2 + 1) (fun k hk => by
        have hk1 := h (k + 1) (by omega)
        have e1 : i1 + (k + 1) = i1 + 1 + k := by omega
        have e2 : i2 + (k + 1) = i2 + 1 + k := by omega
        rw [e1, e2] at hk1
        exact hk1)

/-- The comparison is settled by unmarked bytes: walking both ranges, a difference comes before the
    first marked byte, or no byte is marked. -/
def cmpDecided (a1 a2 m1 m2 : ByteArray) (i1 i2 : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
    if m1.get! i1 != 0 || m2.get! i2 != 0 then false
    else if a1.get! i1 != a2.get! i2 then true
    else cmpDecided a1 a2 m1 m2 (i1 + 1) (i2 + 1) r

theorem compareGo_decided (a1 a2 t1 t2 m1 m2 : ByteArray) : ∀ (rem i1 i2 : Nat),
    (∀ k, k < rem → m1.get! (i1 + k) = 0 → a1.get! (i1 + k) = t1.get! (i1 + k)) →
    (∀ k, k < rem → m2.get! (i2 + k) = 0 → a2.get! (i2 + k) = t2.get! (i2 + k)) →
    cmpDecided t1 t2 m1 m2 i1 i2 rem = true →
    compareBytesDiffAt.go a1 a2 i1 i2 rem = compareBytesDiffAt.go t1 t2 i1 i2 rem
  | 0, _, _, _, _, _ => rfl
  | r + 1, i1, i2, h1, h2, h => by
    rw [cmpDecided] at h
    split at h
    · cases h
    rename_i hm
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hm
    have e1 := h1 0 (by omega) hm.1
    have e2 := h2 0 (by omega) hm.2
    simp only [Nat.add_zero] at e1 e2
    simp only [compareBytesDiffAt.go, e1, e2]
    split
    · rfl
    · rename_i hne
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      refine compareGo_decided a1 a2 t1 t2 m1 m2 r (i1 + 1) (i2 + 1) (fun k hk => ?_) (fun k hk => ?_) h
      · have := h1 (k + 1) (by omega)
        rwa [show i1 + (k + 1) = i1 + 1 + k by omega] at this
      · have := h2 (k + 1) (by omega)
        rwa [show i2 + (k + 1) = i2 + 1 + k by omega] at this

/-- Whether any marker in `[off, off + n)` is set. -/
def anyMarkedN (mk : ByteArray) (off : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => if mk.get! (off + n) != 0 then true else anyMarkedN mk off n

theorem anyMarkedN_false (mk : ByteArray) (off : Nat) :
    ∀ n, anyMarkedN mk off n = false → ∀ k, k < n → mk.get! (off + k) = 0
  | 0, _, k, hk => by omega
  | n + 1, h, k, hk => by
    rw [anyMarkedN] at h
    split at h
    · cases h
    · rename_i hb
      by_cases hkn : k = n
      · subst hkn
        simpa using hb
      · exact anyMarkedN_false mk off n h k (by omega)

/-! ## 2. Where a syscall slice lands -/

/-- Region and offset of a readable non-empty syscall slice (`resolveReadSlice` without
    external regions). The stack is translated by `MemRegion.sliceOffset`. -/
def locR (cfg : AgaveConfig) (m : GuestMem) (vaddr len : UInt64) : Option (MemRegionId × Nat) :=
  match m.stack.sliceOffset cfg vaddr len with
  | some o => some (.stack, o)
  | none =>
    match m.input.offsetOf vaddr len with
    | some o => some (.input, o)
    | none =>
      match m.heap.offsetOf vaddr len with
      | some o => some (.heap, o)
      | none =>
        match m.rodata.offsetOf vaddr len with
        | some o => some (.rodata, o)
        | none => none

theorem findExt_empty (vaddr len : UInt64) : findExtRegionIdx #[] vaddr len = none := by
  unfold findExtRegionIdx findExtRegionIdxGo
  simp

theorem resolveReadSlice_eq (cfg : AgaveConfig) (m : GuestMem) (vaddr len : UInt64)
    (hext : m.extRegions = #[]) (hl : (len == 0) = false) :
    resolveReadSlice cfg m vaddr len =
      (locR cfg m vaddr len).map (fun p => ((getRegion m p.1).data, p.2)) := by
  obtain ⟨ro, st, hp, inp, ext⟩ := m
  simp only at hext; subst hext
  unfold resolveReadSlice locR
  simp only [hl, Bool.false_eq_true, ↓reduceIte]
  cases h1 : st.sliceOffset cfg vaddr len with
  | some o => rfl
  | none =>
    cases h2 : inp.offsetOf vaddr len with
    | some o => rfl
    | none =>
      cases h3 : hp.offsetOf vaddr len with
      | some o => rfl
      | none =>
        cases h4 : ro.offsetOf vaddr len with
        | some o => rfl
        | none => simp only [findExt_empty]; rfl

theorem locR_bound (cfg : AgaveConfig) (m : GuestMem) (vaddr len : UInt64) (rid : MemRegionId)
    (o : Nat) (h : locR cfg m vaddr len = some (rid, o)) :
    o + len.toNat ≤ (getRegion m rid).data.size := by
  unfold locR at h
  cases h1 : m.stack.sliceOffset cfg vaddr len with
  | some o1 =>
    simp only [h1] at h; injection h with h; injection h with ha hb; subst ha; subst hb
    exact MemRegion.sliceOffset_fit h1
  | none =>
    simp only [h1] at h
    cases h2 : m.input.offsetOf vaddr len with
    | some o2 =>
      simp only [h2] at h; injection h with h; injection h with ha hb; subst ha; subst hb
      exact offsetOf_bound _ _ _ _ h2
    | none =>
      simp only [h2] at h
      cases h3 : m.heap.offsetOf vaddr len with
      | some o3 =>
        simp only [h3] at h; injection h with h; injection h with ha hb; subst ha; subst hb
        exact offsetOf_bound _ _ _ _ h3
      | none =>
        simp only [h3] at h
        cases h4 : m.rodata.offsetOf vaddr len with
        | some o4 =>
          simp only [h4] at h; injection h with h; injection h with ha hb; subst ha; subst hb
          exact offsetOf_bound _ _ _ _ h4
        | none => simp only [h4] at h; cases h

theorem MemRel.locR_eq {T : Marks} {a t : GuestMem} (h : MemRel T a t) (cfg : AgaveConfig)
    (vaddr len : UInt64) : locR cfg a vaddr len = locR cfg t vaddr len := by
  simp only [locR, MemRegion.sliceOffset, MemRegion.offsetOf, h.stack.vaddr, h.stack.size,
    h.input.vaddr, h.input.size, h.heap.vaddr, h.heap.size, h.rodata]

/-- Region (flat or external) and offset of a readable non-empty syscall slice. -/
def locRAll (cfg : AgaveConfig) (m : GuestMem) (vaddr len : UInt64) : Option (SlotLoc × Nat) :=
  match m.stack.sliceOffset cfg vaddr len with
  | some o => some (.flat .stack, o)
  | none =>
    match m.input.offsetOf vaddr len with
    | some o => some (.flat .input, o)
    | none =>
      match m.heap.offsetOf vaddr len with
      | some o => some (.flat .heap, o)
      | none =>
        match m.rodata.offsetOf vaddr len with
        | some o => some (.flat .rodata, o)
        | none => (findExtRegionIdx m.extRegions vaddr len).map fun p => (.ext p.1, p.2)

theorem resolveReadSlice_eq_all (cfg : AgaveConfig) (m : GuestMem) (vaddr len : UInt64)
    (hl : (len == 0) = false) :
    resolveReadSlice cfg m vaddr len =
      (locRAll cfg m vaddr len).map (fun p => ((getLoc m p.1).data, p.2)) := by
  unfold resolveReadSlice locRAll
  simp only [hl, Bool.false_eq_true, ↓reduceIte]
  cases m.stack.sliceOffset cfg vaddr len with
  | some _ => rfl
  | none =>
    cases m.input.offsetOf vaddr len with
    | some _ => rfl
    | none =>
      cases m.heap.offsetOf vaddr len with
      | some _ => rfl
      | none =>
        cases m.rodata.offsetOf vaddr len with
        | some _ => rfl
        | none => cases findExtRegionIdx m.extRegions vaddr len <;> rfl

theorem locRAll_bound (cfg : AgaveConfig) (m : GuestMem) (vaddr len : UInt64) (loc : SlotLoc)
    (o : Nat) (h : locRAll cfg m vaddr len = some (loc, o)) :
    o + len.toNat ≤ (getLoc m loc).data.size ∧
      (∀ idx, loc = .ext idx → idx < m.extRegions.size) := by
  unfold locRAll at h
  cases h1 : m.stack.sliceOffset cfg vaddr len with
  | some o1 =>
    simp only [h1] at h; injection h with h; injection h with ha hb; subst ha; subst hb
    exact ⟨MemRegion.sliceOffset_fit h1, fun _ he => by cases he⟩
  | none =>
    simp only [h1] at h
    cases h2 : m.input.offsetOf vaddr len with
    | some o2 =>
      simp only [h2] at h; injection h with h; injection h with ha hb; subst ha; subst hb
      exact ⟨offsetOf_bound _ _ _ _ h2, fun _ he => by cases he⟩
    | none =>
      simp only [h2] at h
      cases h3 : m.heap.offsetOf vaddr len with
      | some o3 =>
        simp only [h3] at h; injection h with h; injection h with ha hb; subst ha; subst hb
        exact ⟨offsetOf_bound _ _ _ _ h3, fun _ he => by cases he⟩
      | none =>
        simp only [h3] at h
        cases h4 : m.rodata.offsetOf vaddr len with
        | some o4 =>
          simp only [h4] at h; injection h with h; injection h with ha hb; subst ha; subst hb
          exact ⟨offsetOf_bound _ _ _ _ h4, fun _ he => by cases he⟩
        | none =>
          simp only [h4, Option.map_eq_some_iff] at h
          obtain ⟨⟨idx, o5⟩, h5, heq⟩ := h
          injection heq with ha hb; subst ha; subst hb
          obtain ⟨hilt, hhit, _⟩ := findExtRegionIdx_bounds h5
          exact ⟨offsetOf_bound _ _ _ _ hhit, fun _ he => by injection he with he; subst he; exact hilt⟩

theorem MemRel.locRAll_eq {T : Marks} {a t : GuestMem} (h : MemRel T a t) (cfg : AgaveConfig)
    (vaddr len : UInt64) : locRAll cfg a vaddr len = locRAll cfg t vaddr len := by
  simp only [locRAll, MemRegion.sliceOffset, MemRegion.offsetOf, h.stack.vaddr, h.stack.size,
    h.input.vaddr, h.input.size, h.heap.vaddr, h.heap.size, h.rodata,
    findExtRegionIdx_congr_layout h.extLayout]

theorem MemRel.locateWrite_eq {T : Marks} {a t : GuestMem} (h : MemRel T a t) (cfg : AgaveConfig)
    (vaddr len : UInt64) : locateWrite cfg a vaddr len = locateWrite cfg t vaddr len := by
  simp only [locateWrite, MemRegion.sliceOffset, MemRegion.offsetOf, h.stack.vaddr, h.stack.size,
    h.input.vaddr, h.input.size, h.heap.vaddr, h.heap.size, h.rodata,
    findExtRegionIdx_congr_layout h.extLayout]

/-- Well-scoped write destination in `m`. -/
def _root_.Trjitt.SvmSyscalls.SliceDst.Valid (d : SliceDst) (m : GuestMem) : Prop :=
  match d with
  | .stack | .input | .heap => True
  | .ext i => i < m.extRegions.size

theorem _root_.Trjitt.SvmSyscalls.SliceDst.Valid.of_memRel {T : Marks} {a t : GuestMem} {d : SliceDst}
    (hd : d.Valid t) (h : MemRel T a t) : d.Valid a := by
  cases d with
  | stack | input | heap => trivial
  | ext i => show i < a.extRegions.size; rw [h.extSize]; exact hd

theorem setSlice_self {m : GuestMem} {d : SliceDst} (hd : d.Valid m) :
    m.setSlice d (d.region m).data = m := by
  obtain ⟨ro, st, hp, inp, ext⟩ := m
  cases d with
  | stack => cases st; rfl
  | input => cases inp; rfl
  | heap => cases hp; rfl
  | ext i =>
    have hi : i < ext.size := hd
    simp only [GuestMem.setSlice, SliceDst.region, GuestMem.mk.injEq, true_and]
    apply Array.ext
    · exact array_set_bang_size ext i _
    · intro j hj1 hj2
      have e1 : (ext.set! i { ext[i]! with data := (ext[i]!).data })[j] =
          (ext.set! i { ext[i]! with data := (ext[i]!).data })[j]! := (getElem!_pos _ j hj1).symm
      have e2 : ext[j] = ext[j]! := (getElem!_pos ext j hj2).symm
      rw [e1, e2]
      by_cases hij : i = j
      · subst hij
        exact getElem_bang_set_bang_self _ _ _ hi
      · exact getElem_bang_set_bang_ne _ _ _ _ hij

/-- A located write lands in the stack, input, heap or an in-bounds external region. -/
theorem locateWrite_cases_all (cfg : AgaveConfig) (m : GuestMem) (vaddr len : UInt64) (d : SliceDst)
    (o : Nat) (h : locateWrite cfg m vaddr len = some (d, o)) :
    d.Valid m ∧ o + len.toNat ≤ (d.region m).data.size := by
  unfold locateWrite at h
  cases h1 : m.stack.sliceOffset cfg vaddr len with
  | some o1 =>
    simp only [h1] at h; injection h with h; injection h with ha hb; subst ha; subst hb
    exact ⟨trivial, MemRegion.sliceOffset_fit h1⟩
  | none =>
    simp only [h1] at h
    cases h2 : m.input.offsetOf vaddr len with
    | some o2 =>
      simp only [h2] at h; injection h with h; injection h with ha hb; subst ha; subst hb
      exact ⟨trivial, offsetOf_bound _ _ _ _ h2⟩
    | none =>
      simp only [h2] at h
      cases h3 : m.heap.offsetOf vaddr len with
      | some o3 =>
        simp only [h3] at h; injection h with h; injection h with ha hb; subst ha; subst hb
        exact ⟨trivial, offsetOf_bound _ _ _ _ h3⟩
      | none =>
        simp only [h3] at h
        cases h4 : m.rodata.offsetOf vaddr len with
        | some o4 => simp only [h4] at h; cases h
        | none =>
          simp only [h4, Option.map_eq_some_iff] at h
          obtain ⟨⟨idx, o5⟩, h5, heq⟩ := h
          injection heq with ha hb; subst ha; subst hb
          obtain ⟨hilt, hhit, _⟩ := findExtRegionIdx_bounds h5
          exact ⟨hilt, offsetOf_bound _ _ _ _ hhit⟩

/-- Without external regions a located write lands in the stack, input or heap, in bounds. -/
theorem locateWrite_cases (cfg : AgaveConfig) (m : GuestMem) (vaddr len : UInt64) (d : SliceDst)
    (o : Nat) (hext : m.extRegions = #[]) (h : locateWrite cfg m vaddr len = some (d, o)) :
    (d = .stack ∨ d = .input ∨ d = .heap) ∧ o + len.toNat ≤ (d.region m).data.size := by
  obtain ⟨hval, hb⟩ := locateWrite_cases_all cfg m vaddr len d o h
  refine ⟨?_, hb⟩
  cases d with
  | stack => exact Or.inl rfl
  | input => exact Or.inr (Or.inl rfl)
  | heap => exact Or.inr (Or.inr rfl)
  | ext i =>
    have hi : i < m.extRegions.size := hval
    rw [hext] at hi
    exact absurd hi (Nat.not_lt_zero _)

/-! ## 3. Marks and relations under a slice update -/

namespace Marks

/-- Marks of the region a write destination names. -/
def dst (T : Marks) : SliceDst → ByteArray
  | .stack => T.stack
  | .input => T.input
  | .heap => T.heap
  | .ext i => T.ext[i]!

/-- Replace the marks of the region a write destination names. -/
def setDst (T : Marks) : SliceDst → ByteArray → Marks
  | .stack, bs => { T with stack := bs }
  | .input, bs => { T with input := bs }
  | .heap, bs => { T with heap := bs }
  | .ext i, bs => { T with ext := T.ext.set! i bs }

theorem setDst_regs (T : Marks) (d : SliceDst) (bs : ByteArray) : (T.setDst d bs).regs = T.regs := by
  cases d <;> rfl

theorem setDst_fm (T : Marks) (d : SliceDst) (bs : ByteArray) : (T.setDst d bs).fm = T.fm := by
  cases d <;> rfl

end Marks

theorem RegsRel.of_regs_eq {T T' : Marks} {sr tr : Array UInt64} (h : RegsRel T sr tr)
    (he : T'.regs = T.regs) : RegsRel T' sr tr :=
  ⟨h.size, h.wf, by rw [he]; exact h.mkSize,
    fun r hr => h.vals r (by simpa only [Marks.reg, he] using hr)⟩

/-- Replace the data of two related regions and their marks, given agreement of the new data
    wherever the new marks are clear. -/
theorem RegionRel.update {mk : ByteArray} {a t : MemRegion} (h : RegionRel mk a t)
    (da dt mk' : ByteArray) (hda : da.size = a.data.size) (hdt : dt.size = t.data.size)
    (hmk : mk'.size = mk.size)
    (hb : ∀ i, i < t.data.size → mk'.get! i = 0 → da.get! i = dt.get! i) :
    RegionRel mk' { a with data := da } { t with data := dt } where
  vaddr := h.vaddr
  writable := h.writable
  size := by show da.size = dt.size; rw [hda, hdt]; exact h.size
  mkSize := by show mk'.size = dt.size; rw [hmk, hdt]; exact h.mkSize
  bytes := by
    intro i hi hm
    exact hb i (by show i < t.data.size; simpa only [hdt] using hi) hm

/-- Copy `n` bytes from related sources into related regions. `mk'` are the new marks: clear
    marks inside the range imply the source bytes agree; outside the range they are the old
    marks. -/
theorem RegionRel.blit {mk : ByteArray} {a t : MemRegion} (h : RegionRel mk a t)
    (od os n : Nat) (aS tS mk' : ByteArray)
    (hSa : os + n ≤ aS.size) (hSt : os + n ≤ tS.size) (hD : od + n ≤ t.data.size)
    (hmk : mk'.size = mk.size)
    (hin : ∀ k, k < n → mk'.get! (od + k) = 0 → aS.get! (os + k) = tS.get! (os + k))
    (hout : ∀ i, i < t.data.size → ¬ (od ≤ i ∧ i < od + n) → mk'.get! i = mk.get! i) :
    RegionRel mk' { a with data := blitBytesSlice a.data od aS os n }
      { t with data := blitBytesSlice t.data od tS os n } := by
  have hDa : od + n ≤ a.data.size := by rw [h.size]; exact hD
  refine h.update _ _ mk' (blitBytesSlice_size _ _ _ _ _) (blitBytesSlice_size _ _ _ _ _) hmk ?_
  intro i hi hm
  rw [blit_get! a.data od aS os n i hSa hDa (by rw [h.size]; exact hi),
      blit_get! t.data od tS os n i hSt hD hi]
  by_cases hr : od ≤ i ∧ i < od + n
  · simp only [hr, and_self, ↓reduceIte]
    obtain ⟨k, rfl⟩ : ∃ k, i = od + k := ⟨i - od, by omega⟩
    rw [Nat.add_sub_cancel_left]
    exact hin k (by omega) hm
  · simp only [hr, ↓reduceIte]
    rw [hout i hi hr] at hm
    exact h.bytes i hi hm

/-- Fill `n` bytes of related regions with one value. -/
theorem RegionRel.fill {mk : ByteArray} {a t : MemRegion} (h : RegionRel mk a t)
    (od n : Nat) (v : UInt8) (mk' : ByteArray) (hmk : mk'.size = mk.size)
    (hout : ∀ i, i < t.data.size → ¬ (od ≤ i ∧ i < od + n) → mk'.get! i = mk.get! i) :
    RegionRel mk' { a with data := fillBytes a.data od n v }
      { t with data := fillBytes t.data od n v } := by
  refine h.update _ _ mk' (fillBytes_size _ _ _ _) (fillBytes_size _ _ _ _) hmk ?_
  intro i hi hm
  rw [fill_get!, fill_get!, h.size]
  by_cases hr : od ≤ i ∧ i < od + n
  · have hc : od ≤ i ∧ i < od + n ∧ i < t.data.size := ⟨hr.1, hr.2, hi⟩
    simp only [hc, and_self, ↓reduceIte]
  · have hc : ¬ (od ≤ i ∧ i < od + n ∧ i < t.data.size) := fun hh => hr ⟨hh.1, hh.2.1⟩
    simp only [hc, ↓reduceIte]
    rw [hout i hi hr] at hm
    exact h.bytes i hi hm

theorem MemRel.dstRel_all {T : Marks} {a t : GuestMem} (h : MemRel T a t) (d : SliceDst)
    (hd : d.Valid t) : RegionRel (T.dst d) (d.region a) (d.region t) := by
  cases d with
  | stack => exact h.stack
  | input => exact h.input
  | heap => exact h.heap
  | ext i => exact h.ext i hd

theorem MemRel.dstRel {T : Marks} {a t : GuestMem} (h : MemRel T a t) (d : SliceDst)
    (hd : d = .stack ∨ d = .input ∨ d = .heap) : RegionRel (T.dst d) (d.region a) (d.region t) := by
  rcases hd with rfl | rfl | rfl <;> exact h.dstRel_all _ trivial

theorem MemRel.setSlice_all {T : Marks} {a t : GuestMem} (h : MemRel T a t) (d : SliceDst)
    (hd : d.Valid t) (da dt mk' : ByteArray)
    (hrel : RegionRel mk' { d.region a with data := da } { d.region t with data := dt }) :
    MemRel (T.setDst d mk') (a.setSlice d da) (t.setSlice d dt) := by
  cases d with
  | stack => exact ⟨hrel, h.input, h.heap, h.rodata, h.extSize, h.mkExt, h.ext⟩
  | input => exact ⟨h.stack, hrel, h.heap, h.rodata, h.extSize, h.mkExt, h.ext⟩
  | heap => exact ⟨h.stack, h.input, hrel, h.rodata, h.extSize, h.mkExt, h.ext⟩
  | ext idx =>
    have hilt : idx < t.extRegions.size := hd
    have hidxA : idx < a.extRegions.size := by rw [h.extSize]; exact hilt
    have hidxM : idx < T.ext.size := by rw [h.mkExt]; exact hilt
    refine ⟨h.stack, h.input, h.heap, h.rodata, ?_, ?_, ?_⟩
    · show (a.extRegions.set! idx _).size = (t.extRegions.set! idx _).size
      rw [array_set_bang_size, array_set_bang_size]; exact h.extSize
    · show (T.ext.set! idx _).size = (t.extRegions.set! idx _).size
      rw [array_set_bang_size, array_set_bang_size]; exact h.mkExt
    · intro i hi
      have hi' : i < t.extRegions.size := by simpa only [GuestMem.setSlice, array_set_bang_size] using hi
      by_cases hieq : idx = i
      · subst hieq
        show RegionRel ((T.ext.set! idx mk')[idx]!) ((a.extRegions.set! idx _)[idx]!)
          ((t.extRegions.set! idx _)[idx]!)
        rw [getElem_bang_set_bang_self _ _ _ hidxM,
            getElem_bang_set_bang_self _ _ _ hidxA,
            getElem_bang_set_bang_self _ _ _ hilt]
        exact hrel
      · show RegionRel ((T.ext.set! idx mk')[i]!) ((a.extRegions.set! idx _)[i]!)
          ((t.extRegions.set! idx _)[i]!)
        rw [getElem_bang_set_bang_ne _ _ _ _ hieq,
            getElem_bang_set_bang_ne _ _ _ _ hieq,
            getElem_bang_set_bang_ne _ _ _ _ hieq]
        exact h.ext i hi'

theorem MemRel.setSlice {T : Marks} {a t : GuestMem} (h : MemRel T a t) (d : SliceDst)
    (hd : d = .stack ∨ d = .input ∨ d = .heap) (da dt mk' : ByteArray)
    (hrel : RegionRel mk' { d.region a with data := da } { d.region t with data := dt }) :
    MemRel (T.setDst d mk') (a.setSlice d da) (t.setSlice d dt) := by
  rcases hd with rfl | rfl | rfl
  · exact h.setSlice_all .stack trivial da dt mk' hrel
  · exact h.setSlice_all .input trivial da dt mk' hrel
  · exact h.setSlice_all .heap trivial da dt mk' hrel

/-- Source bytes of a located read agree wherever the source marks are clear. -/
theorem MemRel.srcAgree {T : Marks} {a t : GuestMem} (h : MemRel T a t) (rs : MemRegionId) :
    (getRegion a rs).data.size = (getRegion t rs).data.size ∧
    ∀ j, j < (getRegion t rs).data.size → (T.region rs).get! j = 0 →
      (getRegion a rs).data.get! j = (getRegion t rs).data.get! j := by
  cases rs with
  | stack => exact ⟨h.stack.size, h.stack.bytes⟩
  | input => exact ⟨h.input.size, h.input.bytes⟩
  | heap => exact ⟨h.heap.size, h.heap.bytes⟩
  | rodata =>
    refine ⟨by show a.rodata.data.size = t.rodata.data.size; rw [h.rodata], fun j _ _ => ?_⟩
    show a.rodata.data.get! j = t.rodata.data.get! j
    rw [h.rodata]

theorem MemRel.srcAgree_all {T : Marks} {a t : GuestMem} (h : MemRel T a t) (rs : SlotLoc)
    (hrs : ∀ idx, rs = .ext idx → idx < t.extRegions.size) :
    (getLoc a rs).data.size = (getLoc t rs).data.size ∧
    ((rs ≠ .flat .rodata → (T.loc rs).size = (getLoc t rs).data.size)) ∧
    ∀ j, j < (getLoc t rs).data.size → (T.loc rs).get! j = 0 →
      (getLoc a rs).data.get! j = (getLoc t rs).data.get! j := by
  cases rs with
  | flat rid =>
    obtain ⟨hsz, hbytes⟩ := h.srcAgree rid
    refine ⟨hsz, fun hne => ?_, hbytes⟩
    cases rid with
    | stack => exact h.stack.mkSize
    | input => exact h.input.mkSize
    | heap => exact h.heap.mkSize
    | rodata => exact absurd rfl hne
  | ext idx =>
    have hr := h.ext idx (hrs idx rfl)
    exact ⟨hr.size, fun _ => hr.mkSize, hr.bytes⟩

/-- Related states stay related when compute units change and `r0` is set to the same value. -/
theorem PrefixRel.ret0 {T : Marks} {s t : VmState} (h : PrefixRel T s t) (c : Int64) :
    PrefixRel (T.setReg 0 false) (({ s with cu := c } : VmState).setReg 0 0) (t.setReg 0 0) :=
  PrefixRel.setReg_same (s := { s with cu := c }) ⟨h.pc, h.frames, h.regs, h.mem⟩ 0 (by decide) 0

/-- As `ret0`, with related replacement memories. -/
theorem PrefixRel.ret0_mem {T : Marks} {s t : VmState} (h : PrefixRel T s t) (c : Int64)
    (T' : Marks) (hregs : T'.regs = T.regs) (hfm : T'.fm = T.fm) (ma mt : GuestMem)
    (hm : MemRel T' ma mt) : PrefixRel (T'.setReg 0 false) (({ s with cu := c, mem := ma } : VmState).setReg 0 0)
      (({ t with mem := mt } : VmState).setReg 0 0) :=
  PrefixRel.setReg_same (s := { s with cu := c, mem := ma }) (t := { t with mem := mt })
    ⟨h.pc, by rw [hfm]; exact h.frames, h.regs.of_regs_eq hregs, hm⟩ 0 (by decide) 0

/-! ## 4. Shape of a continuing builtin call -/

theorem consumeCu_some {st st1 : VmState} {cost : UInt64} (h : consumeCu st cost = some st1) :
    ∃ c, st1 = { st with cu := c } := by
  unfold consumeCu at h
  split at h
  · cases h
  · injection h with h
    exact ⟨_, h.symm⟩

theorem builtin_copy_cont (c : SyscallCfg) (h : UInt32)
    (hh : h = SYS_SOL_MEMCPY ∨ h = SYS_SOL_MEMMOVE) (s s' : VmState)
    (hs : solanaBuiltinSyscallHandler c h s = .cont s') :
    ∃ cu srcBuf srcOff mem',
      resolveReadSlice c.vm s.mem (s.getReg 2) (s.getReg 3) = some (srcBuf, srcOff) ∧
      blitGuestSliceFrom c.vm s.mem (s.getReg 1) srcBuf srcOff (s.getReg 3) = some mem' ∧
      s' = ({ s with cu := cu, mem := mem' } : VmState).setReg 0 0 := by
  rcases hh with rfl | rfl
  · have h1 : (SYS_SOL_MEMCPY == SYS_ABORT) = false := by decide
    have h2 : (SYS_SOL_MEMCPY == SYS_SOL_PANIC) = false := by decide
    have h3 : (SYS_SOL_MEMCPY == SYS_SOL_LOG) = false := by decide
    have h4 : (SYS_SOL_MEMCPY == SYS_SOL_LOG_64 || SYS_SOL_MEMCPY == SYS_SOL_LOG_COMPUTE_UNITS) = false := by decide
    have h5 : (SYS_SOL_MEMCPY == SYS_SOL_MEMCPY) = true := by decide
    unfold solanaBuiltinSyscallHandler at hs
    dsimp only at hs
    simp only [h1, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte] at hs
    split at hs
    · cases hs
    · rename_i st1 hc
      obtain ⟨cu, rfl⟩ := consumeCu_some hc
      split at hs
      · cases hs
      · split at hs
        · cases hs
        · rename_i srcBuf srcOff hr
          split at hs
          · cases hs
          · rename_i mem' hb
            injection hs with hs
            exact ⟨cu, srcBuf, srcOff, mem', hr, hb, hs.symm⟩
  · have h1 : (SYS_SOL_MEMMOVE == SYS_ABORT) = false := by decide
    have h2 : (SYS_SOL_MEMMOVE == SYS_SOL_PANIC) = false := by decide
    have h3 : (SYS_SOL_MEMMOVE == SYS_SOL_LOG) = false := by decide
    have h4 : (SYS_SOL_MEMMOVE == SYS_SOL_LOG_64 || SYS_SOL_MEMMOVE == SYS_SOL_LOG_COMPUTE_UNITS) = false := by decide
    have h5 : (SYS_SOL_MEMMOVE == SYS_SOL_MEMCPY) = false := by decide
    have h6 : (SYS_SOL_MEMMOVE == SYS_SOL_MEMMOVE) = true := by decide
    unfold solanaBuiltinSyscallHandler at hs
    dsimp only at hs
    simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte] at hs
    split at hs
    · cases hs
    · rename_i st1 hc
      obtain ⟨cu, rfl⟩ := consumeCu_some hc
      split at hs
      · cases hs
      · rename_i srcBuf srcOff hr
        split at hs
        · cases hs
        · rename_i mem' hb
          injection hs with hs
          exact ⟨cu, srcBuf, srcOff, mem', hr, hb, hs.symm⟩

theorem builtin_set_cont (c : SyscallCfg) (s s' : VmState)
    (hs : solanaBuiltinSyscallHandler c SYS_SOL_MEMSET s = .cont s') :
    ∃ cu mem',
      fillGuestSlice c.vm s.mem (s.getReg 1) (s.getReg 3) (s.getReg 2).toUInt8 = some mem' ∧
      s' = ({ s with cu := cu, mem := mem' } : VmState).setReg 0 0 := by
  have h1 : (SYS_SOL_MEMSET == SYS_ABORT) = false := by decide
  have h2 : (SYS_SOL_MEMSET == SYS_SOL_PANIC) = false := by decide
  have h3 : (SYS_SOL_MEMSET == SYS_SOL_LOG) = false := by decide
  have h4 : (SYS_SOL_MEMSET == SYS_SOL_LOG_64 || SYS_SOL_MEMSET == SYS_SOL_LOG_COMPUTE_UNITS) = false := by decide
  have h5 : (SYS_SOL_MEMSET == SYS_SOL_MEMCPY) = false := by decide
  have h6 : (SYS_SOL_MEMSET == SYS_SOL_MEMMOVE) = false := by decide
  have h7 : (SYS_SOL_MEMSET == SYS_SOL_MEMSET) = true := by decide
  unfold solanaBuiltinSyscallHandler at hs
  dsimp only at hs
  simp only [h1, h2, h3, h4, h5, h6, h7, Bool.false_eq_true, ↓reduceIte] at hs
  split at hs
  · cases hs
  · rename_i st1 hc
    obtain ⟨cu, rfl⟩ := consumeCu_some hc
    split at hs
    · cases hs
    · rename_i mem' hf
      injection hs with hs
      exact ⟨cu, mem', hf, hs.symm⟩

theorem builtin_cmp_cont (c : SyscallCfg) (s s' : VmState)
    (hs : solanaBuiltinSyscallHandler c SYS_SOL_MEMCMP s = .cont s') :
    ∃ cu b1 off1 b2 off2 mem',
      resolveReadSlice c.vm s.mem (s.getReg 1) (s.getReg 3) = some (b1, off1) ∧
      resolveReadSlice c.vm s.mem (s.getReg 2) (s.getReg 3) = some (b2, off2) ∧
      writeGuestSlice c.vm s.mem (s.getReg 4)
        (le32Bytes (compareBytesDiffAt b1 off1 b2 off2 (s.getReg 3).toNat).toUInt32) = some mem' ∧
      s' = ({ s with cu := cu, mem := mem' } : VmState).setReg 0 0 := by
  have h1 : (SYS_SOL_MEMCMP == SYS_ABORT) = false := by decide
  have h2 : (SYS_SOL_MEMCMP == SYS_SOL_PANIC) = false := by decide
  have h3 : (SYS_SOL_MEMCMP == SYS_SOL_LOG) = false := by decide
  have h4 : (SYS_SOL_MEMCMP == SYS_SOL_LOG_64 || SYS_SOL_MEMCMP == SYS_SOL_LOG_COMPUTE_UNITS) = false := by decide
  have h5 : (SYS_SOL_MEMCMP == SYS_SOL_MEMCPY) = false := by decide
  have h6 : (SYS_SOL_MEMCMP == SYS_SOL_MEMMOVE) = false := by decide
  have h7 : (SYS_SOL_MEMCMP == SYS_SOL_MEMSET) = false := by decide
  have h8 : (SYS_SOL_MEMCMP == SYS_SOL_MEMCMP) = true := by decide
  unfold solanaBuiltinSyscallHandler at hs
  dsimp only at hs
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, Bool.false_eq_true, ↓reduceIte] at hs
  split at hs
  · cases hs
  · rename_i st1 hc
    obtain ⟨cu, rfl⟩ := consumeCu_some hc
    split at hs
    · cases hs
    · rename_i b1 off1 hr1
      split at hs
      · cases hs
      · rename_i b2 off2 hr2
        split at hs
        · cases hs
        · rename_i mem' hw
          split at hs
          · cases hs
          · injection hs with hs
            exact ⟨cu, b1, off1, b2, off2, mem', hr1, hr2, hw, hs.symm⟩

theorem builtin_log_cont (c : SyscallCfg) (h : UInt32)
    (hh : h = SYS_SOL_LOG ∨ h = SYS_SOL_LOG_64 ∨ h = SYS_SOL_LOG_COMPUTE_UNITS) (s s' : VmState)
    (hs : solanaBuiltinSyscallHandler c h s = .cont s') :
    ∃ cu, s' = ({ s with cu := cu } : VmState).setReg 0 0 := by
  rcases hh with rfl | rfl | rfl
  · have h1 : (SYS_SOL_LOG == SYS_ABORT) = false := by decide
    have h2 : (SYS_SOL_LOG == SYS_SOL_PANIC) = false := by decide
    have h3 : (SYS_SOL_LOG == SYS_SOL_LOG) = true := by decide
    unfold solanaBuiltinSyscallHandler at hs
    dsimp only at hs
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hs
    split at hs
    · cases hs
    · rename_i st1 hc
      obtain ⟨cu, rfl⟩ := consumeCu_some hc
      split at hs
      · cases hs
      · split at hs
        · cases hs
        · injection hs with hs
          exact ⟨cu, hs.symm⟩
  · have h1 : (SYS_SOL_LOG_64 == SYS_ABORT) = false := by decide
    have h2 : (SYS_SOL_LOG_64 == SYS_SOL_PANIC) = false := by decide
    have h3 : (SYS_SOL_LOG_64 == SYS_SOL_LOG) = false := by decide
    have h4 : (SYS_SOL_LOG_64 == SYS_SOL_LOG_64 || SYS_SOL_LOG_64 == SYS_SOL_LOG_COMPUTE_UNITS) = true := by decide
    unfold solanaBuiltinSyscallHandler at hs
    dsimp only at hs
    simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte] at hs
    split at hs
    · cases hs
    · rename_i st1 hc
      obtain ⟨cu, rfl⟩ := consumeCu_some hc
      injection hs with hs
      exact ⟨cu, hs.symm⟩
  · have h1 : (SYS_SOL_LOG_COMPUTE_UNITS == SYS_ABORT) = false := by decide
    have h2 : (SYS_SOL_LOG_COMPUTE_UNITS == SYS_SOL_PANIC) = false := by decide
    have h3 : (SYS_SOL_LOG_COMPUTE_UNITS == SYS_SOL_LOG) = false := by decide
    have h4 : (SYS_SOL_LOG_COMPUTE_UNITS == SYS_SOL_LOG_64 ||
        SYS_SOL_LOG_COMPUTE_UNITS == SYS_SOL_LOG_COMPUTE_UNITS) = true := by decide
    unfold solanaBuiltinSyscallHandler at hs
    dsimp only at hs
    simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte] at hs
    split at hs
    · cases hs
    · rename_i st1 hc
      obtain ⟨cu, rfl⟩ := consumeCu_some hc
      injection hs with hs
      exact ⟨cu, hs.symm⟩

/-! ## 5. The models -/

/-- New marks of a copy destination: the source marks, or clear when the source is `.rodata`. -/
def copyMarks (T : Marks) (d : SliceDst) (od : Nat) (rs : SlotLoc) (os n : Nat) : ByteArray :=
  match rs with
  | .flat .rodata => fillBytes (T.dst d) od n 0
  | _ => blitBytesSlice (T.dst d) od (T.loc rs) os n

/-- Memory after copying `n` bytes of `src` at `os` into the region `d` names, at `od`. -/
def copyData (m : GuestMem) (d : SliceDst) (od : Nat) (src : ByteArray) (os n : Nat) : GuestMem :=
  m.setSlice d (blitBytesSlice (d.region m).data od src os n)

/-- Memory after filling `n` bytes of the region `d` names, at `od`, with `v`. -/
def fillData (m : GuestMem) (d : SliceDst) (od n : Nat) (v : UInt8) : GuestMem :=
  m.setSlice d (fillBytes (d.region m).data od n v)

/-- `sol_memcpy_` and `sol_memmove_`. -/
def modelCopy (c : SyscallCfg) (t : VmState) (T : Marks) : Option (VmState × Marks) :=
  if T.reg 1 = false ∧ T.reg 2 = false ∧ T.reg 3 = false then
    if t.getReg 3 == 0 then some (t.setReg 0 0, T.setReg 0 false)
    else
      match locRAll c.vm t.mem (t.getReg 2) (t.getReg 3) with
      | none => none
      | some (rs, os) =>
        match locateWrite c.vm t.mem (t.getReg 1) (t.getReg 3) with
        | none => none
        | some (d, od) =>
          if (d.region t.mem).writable then
            some (({ t with mem := copyData t.mem d od (getLoc t.mem rs).data os (t.getReg 3).toNat }
                    : VmState).setReg 0 0,
                  (T.setDst d (copyMarks T d od rs os (t.getReg 3).toNat)).setReg 0 false)
          else none
  else none

/-- `sol_memset_`. -/
def modelSet (c : SyscallCfg) (t : VmState) (T : Marks) : Option (VmState × Marks) :=
  if T.reg 1 = false ∧ T.reg 2 = false ∧ T.reg 3 = false then
    if t.getReg 3 == 0 then some (t.setReg 0 0, T.setReg 0 false)
    else
      match locateWrite c.vm t.mem (t.getReg 1) (t.getReg 3) with
      | none => none
      | some (d, od) =>
        if (d.region t.mem).writable then
          some (({ t with mem := fillData t.mem d od (t.getReg 3).toNat (t.getReg 2).toUInt8 }
                  : VmState).setReg 0 0,
                (T.setDst d (fillBytes (T.dst d) od (t.getReg 3).toNat 0)).setReg 0 false)
        else none
  else none

/-- The four result bytes `sol_memcmp_` writes for two located ranges. -/
def cmpBytes (m : GuestMem) (r1 : SlotLoc) (o1 : Nat) (r2 : SlotLoc) (o2 n : Nat) : ByteArray :=
  le32Bytes (compareBytesDiffAt (getLoc m r1).data o1 (getLoc m r2).data o2 n).toUInt32

/-- `sol_memcmp_`. The result is unmarked when unmarked bytes settle it. -/
def modelCmp (c : SyscallCfg) (t : VmState) (T : Marks) : Option (VmState × Marks) :=
  if T.reg 1 = false ∧ T.reg 2 = false ∧ T.reg 3 = false ∧ T.reg 4 = false ∧
      (t.getReg 3 == 0) = false then
    match locRAll c.vm t.mem (t.getReg 1) (t.getReg 3) with
    | none => none
    | some (r1, o1) =>
      match locRAll c.vm t.mem (t.getReg 2) (t.getReg 3) with
      | none => none
      | some (r2, o2) =>
        match locateWrite c.vm t.mem (t.getReg 4) 4 with
        | none => none
        | some (d, od) =>
          if (d.region t.mem).writable then
            some (({ t with mem := copyData t.mem d od (cmpBytes t.mem r1 o1 r2 o2 (t.getReg 3).toNat) 0 4 }
                    : VmState).setReg 0 0,
                  (T.setDst d (fillBytes (T.dst d) od 4
                    (if cmpDecided (getLoc t.mem r1).data (getLoc t.mem r2).data (T.loc r1)
                      (T.loc r2) o1 o2 (t.getReg 3).toNat then 0 else 1))).setReg 0 false)
          else none
  else none

/-- Model of the memory and logging syscalls of `solanaBuiltinSyscallHandler c`. -/
def memStep (c : SyscallCfg) (h : UInt32) (t : VmState) (T : Marks) : Option (VmState × Marks) :=
  if h = SYS_SOL_MEMCPY ∨ h = SYS_SOL_MEMMOVE then modelCopy c t T
  else if h = SYS_SOL_MEMSET then modelSet c t T
  else if h = SYS_SOL_MEMCMP then modelCmp c t T
  else if h = SYS_SOL_LOG ∨ h = SYS_SOL_LOG_64 ∨ h = SYS_SOL_LOG_COMPUTE_UNITS then
    some (t.setReg 0 0, T.setReg 0 false)
  else none

/-- The calls that never return: `abort` and `sol_panic_`. -/
def stopsRun (h : UInt32) : Bool := h == SYS_ABORT || h == SYS_SOL_PANIC

def memModel (c : SyscallCfg) : SysModel := { step := memStep c, stops := stopsRun }

/-! ## 6. Soundness -/

theorem blitGuestSliceFrom_some (cfg : AgaveConfig) (m : GuestMem) (dst : UInt64) (src : ByteArray)
    (so : Nat) (n : UInt64) (hn : (n == 0) = false) (d : SliceDst) (od : Nat)
    (hl : locateWrite cfg m dst n = some (d, od)) (hw : (d.region m).writable = true) :
    blitGuestSliceFrom cfg m dst src so n =
      some (m.setSlice d (blitBytesSlice (d.region m).data od src so n.toNat)) := by
  unfold blitGuestSliceFrom
  simp only [hn, Bool.false_eq_true, ↓reduceIte, hl, hw]

theorem modelCopy_sound (c : SyscallCfg) (h : UInt32)
    (hh : h = SYS_SOL_MEMCPY ∨ h = SYS_SOL_MEMMOVE) (s t : VmState) (T : Marks) (t' : VmState)
    (T' : Marks) (hrel : PrefixRel T s t) (hm : modelCopy c t T = some (t', T')) (s' : VmState)
    (hs : solanaBuiltinSyscallHandler c h s = .cont s') : PrefixRel T' s' t' := by
  obtain ⟨cu, srcBuf, srcOff, mem', hr, hb, rfl⟩ := builtin_copy_cont c h hh s s' hs
  unfold modelCopy at hm
  split at hm
  rotate_left
  · cases hm
  rename_i hg
  obtain ⟨hm1, hm2, hm3⟩ := hg
  have e1 : s.getReg 1 = t.getReg 1 := hrel.regs.vals 1 hm1
  have e2 : s.getReg 2 = t.getReg 2 := hrel.regs.vals 2 hm2
  have e3 : s.getReg 3 = t.getReg 3 := hrel.regs.vals 3 hm3
  rw [e2, e3] at hr
  rw [e1, e3] at hb
  split at hm
  · rename_i hz
    injection hm with hm; injection hm with ha hb'; subst ha; subst hb'
    have hmem : mem' = s.mem := by
      unfold blitGuestSliceFrom at hb
      simp only [hz, ↓reduceIte] at hb
      injection hb with hb
      exact hb.symm
    subst hmem
    exact hrel.ret0 cu
  · rename_i hz
    have hz' : (t.getReg 3 == 0) = false := by simpa using hz
    split at hm
    · cases hm
    · rename_i rs os hlr
      split at hm
      · cases hm
      · rename_i d od hlw
        split at hm
        rotate_left
        · cases hm
        rename_i hw
        injection hm with hm; injection hm with ha hb'; subst ha; subst hb'
        rw [resolveReadSlice_eq_all c.vm s.mem _ _ hz', hrel.mem.locRAll_eq, hlr] at hr
        injection hr with hr; injection hr with hr1 hr2
        subst hr1; subst hr2
        have hlwA : locateWrite c.vm s.mem (t.getReg 1) (t.getReg 3) = some (d, od) := by
          rw [hrel.mem.locateWrite_eq]; exact hlw
        obtain ⟨hd, hbD⟩ := locateWrite_cases_all c.vm t.mem _ _ d od hlw
        have hD := hrel.mem.dstRel_all d hd
        have hwA : (d.region s.mem).writable = true := hD.writable.trans hw
        rw [blitGuestSliceFrom_some c.vm s.mem _ _ _ _ hz' d od hlwA hwA] at hb
        injection hb with hb; subst hb
        obtain ⟨hbS, hrsBound⟩ := locRAll_bound c.vm t.mem _ _ rs os hlr
        obtain ⟨hSsz, hmkS_fn, hSag⟩ := hrel.mem.srcAgree_all rs hrsBound
        refine hrel.ret0_mem cu _ (Marks.setDst_regs _ _ _) (Marks.setDst_fm _ _ _) _ _
          (hrel.mem.setSlice_all d hd _ _ _ ?_)
        have hmkD : (T.dst d).size = (d.region t.mem).data.size := hD.mkSize
        by_cases hro : rs = .flat .rodata
        · subst hro
          simp only [copyMarks]
          refine hD.blit od os (t.getReg 3).toNat _ _ _ (by rw [hSsz]; exact hbS) hbS hbD
            (fillBytes_size _ _ _ _) (fun k hk _ => hSag (os + k) (by omega) ?_) (fun i hi hr' => ?_)
          · show (ByteArray.empty).get! (os + k) = 0
            exact get!_oob _ _ (by show ¬ os + k < 0; omega)
          · show (fillBytes (T.dst d) od (t.getReg 3).toNat 0).get! i = (T.dst d).get! i
            rw [fill_get!]
            have hc : ¬ (od ≤ i ∧ i < od + (t.getReg 3).toNat ∧ i < (T.dst d).size) :=
              fun hh => hr' ⟨hh.1, hh.2.1⟩
            simp only [hc, ↓reduceIte]
        · have hcm : copyMarks T d od rs os (t.getReg 3).toNat =
              blitBytesSlice (T.dst d) od (T.loc rs) os (t.getReg 3).toNat := by
            cases rs with
            | flat rid => cases rid <;> first | rfl | exact absurd rfl hro
            | ext _ => rfl
          rw [hcm]
          have hmkS : (T.loc rs).size = (getLoc t.mem rs).data.size := hmkS_fn hro
          refine hD.blit od os (t.getReg 3).toNat _ _ _ (by rw [hSsz]; exact hbS) hbS hbD
            (blitBytesSlice_size _ _ _ _ _) (fun k hk hmk => hSag (os + k) (by omega) ?_)
            (fun i hi hr' => ?_)
          · have := blit_get! (T.dst d) od (T.loc rs) os (t.getReg 3).toNat (od + k)
              (by rw [hmkS]; exact hbS) (by rw [hmkD]; exact hbD) (by rw [hmkD]; omega)
            have hy : od ≤ od + k ∧ od + k < od + (t.getReg 3).toNat := by omega
            simp only [hy, and_self, ↓reduceIte, Nat.add_sub_cancel_left] at this
            rw [← this]; exact hmk
          · have := blit_get! (T.dst d) od (T.loc rs) os (t.getReg 3).toNat i
              (by rw [hmkS]; exact hbS) (by rw [hmkD]; exact hbD) (by rw [hmkD]; exact hi)
            simp only [hr', ↓reduceIte] at this
            exact this

theorem fill_marks_out (mk : ByteArray) (od n i : Nat) (hr : ¬ (od ≤ i ∧ i < od + n)) :
    (fillBytes mk od n 0).get! i = mk.get! i := by
  rw [fill_get!]
  have hc : ¬ (od ≤ i ∧ i < od + n ∧ i < mk.size) := fun hh => hr ⟨hh.1, hh.2.1⟩
  simp only [hc, ↓reduceIte]

theorem modelSet_sound (c : SyscallCfg) (s t : VmState) (T : Marks) (t' : VmState)
    (T' : Marks) (hrel : PrefixRel T s t) (hm : modelSet c t T = some (t', T')) (s' : VmState)
    (hs : solanaBuiltinSyscallHandler c SYS_SOL_MEMSET s = .cont s') : PrefixRel T' s' t' := by
  obtain ⟨cu, mem', hf, rfl⟩ := builtin_set_cont c s s' hs
  unfold modelSet at hm
  split at hm
  rotate_left
  · cases hm
  rename_i hg
  obtain ⟨hm1, hm2, hm3⟩ := hg
  have e1 : s.getReg 1 = t.getReg 1 := hrel.regs.vals 1 hm1
  have e2 : s.getReg 2 = t.getReg 2 := hrel.regs.vals 2 hm2
  have e3 : s.getReg 3 = t.getReg 3 := hrel.regs.vals 3 hm3
  rw [e1, e2, e3] at hf
  unfold fillGuestSlice at hf
  split at hm
  · rename_i hz
    injection hm with hm; injection hm with ha hb'; subst ha; subst hb'
    simp only [hz, ↓reduceIte] at hf
    injection hf with hf
    subst hf
    exact hrel.ret0 cu
  · rename_i hz
    have hz' : (t.getReg 3 == 0) = false := by simpa using hz
    split at hm
    · cases hm
    · rename_i d od hlw
      split at hm
      rotate_left
      · cases hm
      rename_i hw
      injection hm with hm; injection hm with ha hb'; subst ha; subst hb'
      obtain ⟨hd, hbD⟩ := locateWrite_cases_all c.vm t.mem _ _ d od hlw
      have hD := hrel.mem.dstRel_all d hd
      have hwA : (d.region s.mem).writable = true := hD.writable.trans hw
      simp only [hz', Bool.false_eq_true, ↓reduceIte, hrel.mem.locateWrite_eq, hlw, hwA] at hf
      injection hf with hf; subst hf
      refine hrel.ret0_mem cu _ (Marks.setDst_regs _ _ _) (Marks.setDst_fm _ _ _) _ _
        (hrel.mem.setSlice_all d hd _ _ _ ?_)
      exact hD.fill od _ _ _ (fillBytes_size _ _ _ _) (fun i _ hr' => fill_marks_out _ _ _ _ hr')

theorem le32Bytes_size (v : UInt32) : (le32Bytes v).size = 4 := rfl

theorem modelCmp_sound (c : SyscallCfg) (s t : VmState) (T : Marks) (t' : VmState)
    (T' : Marks) (hrel : PrefixRel T s t) (hm : modelCmp c t T = some (t', T')) (s' : VmState)
    (hs : solanaBuiltinSyscallHandler c SYS_SOL_MEMCMP s = .cont s') : PrefixRel T' s' t' := by
  obtain ⟨cu, b1, off1, b2, off2, mem', hr1, hr2, hw, rfl⟩ := builtin_cmp_cont c s s' hs
  unfold modelCmp at hm
  split at hm
  rotate_left
  · cases hm
  rename_i hg
  obtain ⟨hm1, hm2, hm3, hm4, hz⟩ := hg
  have e1 : s.getReg 1 = t.getReg 1 := hrel.regs.vals 1 hm1
  have e2 : s.getReg 2 = t.getReg 2 := hrel.regs.vals 2 hm2
  have e3 : s.getReg 3 = t.getReg 3 := hrel.regs.vals 3 hm3
  have e4 : s.getReg 4 = t.getReg 4 := hrel.regs.vals 4 hm4
  rw [e1, e3] at hr1
  rw [e2, e3] at hr2
  rw [e3, e4] at hw
  split at hm
  · cases hm
  rename_i r1 o1 hl1
  split at hm
  · cases hm
  rename_i r2 o2 hl2
  split at hm
  · cases hm
  rename_i d od hlw
  split at hm
  rotate_left
  · cases hm
  rename_i hwr
  injection hm with hm; injection hm with ha hb'; subst ha; subst hb'
  rw [resolveReadSlice_eq_all c.vm s.mem _ _ hz, hrel.mem.locRAll_eq, hl1] at hr1
  rw [resolveReadSlice_eq_all c.vm s.mem _ _ hz, hrel.mem.locRAll_eq, hl2] at hr2
  injection hr1 with hr1; injection hr1 with ha1 hb1; subst ha1; subst hb1
  injection hr2 with hr2; injection hr2 with ha2 hb2; subst ha2; subst hb2
  obtain ⟨hb1, hr1B⟩ := locRAll_bound c.vm t.mem _ _ r1 o1 hl1
  obtain ⟨hb2, hr2B⟩ := locRAll_bound c.vm t.mem _ _ r2 o2 hl2
  obtain ⟨_, _, hag1⟩ := hrel.mem.srcAgree_all r1 hr1B
  obtain ⟨_, _, hag2⟩ := hrel.mem.srcAgree_all r2 hr2B
  obtain ⟨hd, hbD⟩ := locateWrite_cases_all c.vm t.mem _ _ d od hlw
  have hD := hrel.mem.dstRel_all d hd
  have hwA : (d.region s.mem).writable = true := hD.writable.trans hwr
  have hlwA : locateWrite c.vm s.mem (t.getReg 4) 4 = some (d, od) := by
    rw [hrel.mem.locateWrite_eq]; exact hlw
  unfold writeGuestSlice at hw
  have h4a : ∀ v, ((le32Bytes v).size == 0) = false := fun _ => rfl
  have h4b : ∀ v, ¬ ((le32Bytes v).size ≥ UInt64.size) := fun v => by rw [le32Bytes_size]; decide
  simp only [h4a, Bool.false_eq_true, ↓reduceIte, h4b] at hw
  have h4c : ∀ v, UInt64.ofNat (le32Bytes v).size = 4 := fun _ => rfl
  rw [h4c, blitGuestSliceFrom_some c.vm s.mem _ _ _ 4 (by decide) d od hlwA hwA] at hw
  injection hw with hw; subst hw
  refine hrel.ret0_mem cu _ (Marks.setDst_regs _ _ _) (Marks.setDst_fm _ _ _) _ _
    (hrel.mem.setSlice_all d hd _ _ _ ?_)
  have hbD4 : od + 4 ≤ (d.region t.mem).data.size := hbD
  have hmkD : (T.dst d).size = (d.region t.mem).data.size := hD.mkSize
  refine hD.blit od 0 4 _ _ _ (Nat.le_refl 4) (Nat.le_refl 4) hbD4
    (fillBytes_size _ _ _ _) (fun k hk hmk => ?_) (fun i _ hr' => ?_)
  · split at hmk
    · rename_i hdec
      have hdiff : compareBytesDiffAt (getLoc s.mem r1).data o1 (getLoc s.mem r2).data o2
            (t.getReg 3).toNat =
          compareBytesDiffAt (getLoc t.mem r1).data o1 (getLoc t.mem r2).data o2
            (t.getReg 3).toNat :=
        compareGo_decided _ _ _ _ _ _ _ o1 o2 (fun k hk hz => hag1 (o1 + k) (by omega) hz)
          (fun k hk hz => hag2 (o2 + k) (by omega) hz) hdec
      rw [hdiff]; rfl
    · rw [fill_get!, ite_of_pos ⟨by omega, by omega, by rw [hmkD]; omega⟩] at hmk
      exact absurd hmk (by decide)
  · rw [fill_get!, ite_of_not (fun hh => hr' ⟨hh.1, hh.2.1⟩)]

/-- **The memory model is sound for the builtin handler.** -/
theorem builtin_stops (c : SyscallCfg) (h : UInt32) (s s' : VmState) (hh : stopsRun h = true) :
    solanaBuiltinSyscallHandler c h s ≠ .cont s' := by
  simp only [stopsRun, Bool.or_eq_true, beq_iff_eq] at hh
  intro hs
  unfold solanaBuiltinSyscallHandler at hs
  rcases hh with rfl | rfl
  · simp only [beq_self_eq_true, ↓reduceIte] at hs
    cases hs
  · have a1 : (SYS_SOL_PANIC == SYS_ABORT) = false := by decide
    simp only [a1, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hs
    split at hs
    · cases hs
    · split at hs <;> cases hs

theorem memModel_sound (c : SyscallCfg) :
    (memModel c).Sound (solanaBuiltinSyscallHandler c) := by
  refine ⟨?_, fun h s s' hh => builtin_stops c h s s' hh⟩
  intro h s t T t' T' hrel hm s' hs
  simp only [memModel] at hm
  unfold memStep at hm
  split at hm
  · rename_i hh
    exact modelCopy_sound c h hh s t T t' T' hrel hm s' hs
  split at hm
  · rename_i hh
    subst hh
    exact modelSet_sound c s t T t' T' hrel hm s' hs
  split at hm
  · rename_i hh
    subst hh
    exact modelCmp_sound c s t T t' T' hrel hm s' hs
  split at hm
  · rename_i hh
    injection hm with hm; injection hm with ha hb; subst ha; subst hb
    obtain ⟨cu, rfl⟩ := builtin_log_cont c h hh s s' hs
    exact hrel.ret0 cu
  · cases hm

theorem setSlice_ext_size (m : GuestMem) (d : SliceDst) (bs : ByteArray) :
    (m.setSlice d bs).extRegions.size = m.extRegions.size := by
  cases d with
  | stack | input | heap => rfl
  | ext i => exact array_set_bang_size m.extRegions i _

theorem setReg_mem_eq (s : VmState) (r : Reg) (v : UInt64) : (s.setReg r v).mem = s.mem := rfl

theorem memModel_ext_size (c : SyscallCfg) (h : UInt32) (t t' : VmState) (T T' : Marks)
    (hm : memModel c h t T = some (t', T')) :
    t'.mem.extRegions.size = t.mem.extRegions.size := by
  simp only [memModel] at hm
  unfold memStep at hm
  split at hm
  · unfold modelCopy at hm
    repeat' (split at hm)
    all_goals (cases hm <;> simp only [setReg_mem_eq, copyData, setSlice_ext_size])
  split at hm
  · unfold modelSet at hm
    repeat' (split at hm)
    all_goals (cases hm <;> simp only [setReg_mem_eq, fillData, setSlice_ext_size])
  split at hm
  · unfold modelCmp at hm
    repeat' (split at hm)
    all_goals (cases hm <;> simp only [setReg_mem_eq, copyData, setSlice_ext_size])
  split at hm
  · cases hm; rfl
  · cases hm

#trjitt_verify_axioms memModel_sound

end Trjitt.Ir.SlotSpec
