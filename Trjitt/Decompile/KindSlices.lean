-- SPDX-License-Identifier: Apache-2.0
import Lean.Elab.Term
import Trjitt.Decompile.KindCall
import Trjitt.SvmSyscalls

/-!
# Slices of two memories that differ in known places

The runtime's system calls read and write slices of guest memory. On two memories with the same regions (`SameLay`) a slice is found at
the same place, so whether it may be read or written is the same in both. What is read is the same if the slice has none of the
addresses where they differ (`MemRel`), and what is written leaves them differing there only. No frame gaps.
-/

namespace Trjitt.Decompile.Kind
open Sbpf SvmSyscalls

/-- The addresses of `n` bytes at `a`. -/
def Within (a : UInt64) (n : Nat) (x : Nat) : Prop := a.toNat ≤ x ∧ x < a.toNat + n

theorem MemRel.trans {S : Nat → Prop} {p q r : GuestMem} (h : MemRel S p q) (k : MemRel S q r) : MemRel S p r :=
  ⟨h.lay.trans k.lay, fun ix i hi hn => (h.byte ix i hi hn).trans
    (k.byte ix i (by rw [← (h.lay.reg ix).2.1]; exact hi) (by rw [← (h.lay.reg ix).1]; exact hn))⟩

/-! ## Where a slice is -/

def dix : SliceDst → RIx
  | .stack => .flat .stack
  | .input => .flat .input
  | .heap => .flat .heap
  | .ext i => .ext i

theorem region_dix (m : GuestMem) (d : SliceDst) : d.region m = regionAt m (dix d) := by cases d <;> rfl
theorem setSlice_dix (m : GuestMem) (d : SliceDst) (x : ByteArray) : m.setSlice d x = setAt m (dix d) x := by cases d <;> rfl

section
variable {cfg : AgaveConfig} (hg : cfg.enableStackFrameGaps = false)
include hg

theorem sliceOffset_flat (r : MemRegion) (v l : UInt64) : r.sliceOffset cfg v l = r.offsetOf v l := by
  unfold MemRegion.sliceOffset; simp [hg]

theorem resolve_place (m : GuestMem) (v l : UInt64) (hl : ¬ (l == 0) = true) :
    resolveReadSlice cfg m v l = (place m v l).map fun p => ((regionAt m p.1).data, p.2) := by
  unfold resolveReadSlice place
  rw [ite_eq_right hl, sliceOffset_flat hg]
  cases m.stack.offsetOf v l with
  | some o => rfl
  | none => cases m.input.offsetOf v l with
    | some o => rfl
    | none => cases m.heap.offsetOf v l with
      | some o => rfl
      | none => cases m.rodata.offsetOf v l with
        | some o => rfl
        | none => cases findExtRegionIdx m.extRegions v l <;> rfl

theorem locate_place {m : GuestMem} {v l : UInt64} {d : SliceDst} {o : Nat} (h : locateWrite cfg m v l = some (d, o)) : place m v l = some (dix d, o) := by
  unfold locateWrite at h
  unfold place
  rw [sliceOffset_flat hg] at h
  cases h1 : m.stack.offsetOf v l with
  | some o => rw [h1] at h; cases h; rfl
  | none => rw [h1] at h; cases h2 : m.input.offsetOf v l with
    | some o => rw [h2] at h; cases h; rfl
    | none => rw [h2] at h; cases h3 : m.heap.offsetOf v l with
      | some o => rw [h3] at h; cases h; rfl
      | none => rw [h3] at h; cases h4 : m.rodata.offsetOf v l with
        | some o => rw [h4] at h; cases h
        | none => rw [h4] at h; cases h5 : findExtRegionIdx m.extRegions v l with
          | none => rw [h5] at h; cases h
          | some q => rw [h5] at h; cases h; rfl

omit hg in
theorem locate_same {p g : GuestMem} (h : SameLay p g) (v l : UInt64) : locateWrite cfg p v l = locateWrite cfg g v l := by
  have e1 := h.reg (.flat .stack); have e2 := h.reg (.flat .input); have e3 := h.reg (.flat .heap); have e4 := h.reg (.flat .rodata)
  simp only [regionAt, getRegion] at e1 e2 e3 e4
  have e5 : findExtRegionIdx p.extRegions v l = findExtRegionIdx g.extRegions v l := findExt_same h.count (fun i _ => h.reg (.ext i)) v l _ 0 rfl
  simp only [locateWrite, MemRegion.sliceOffset, e1.1, e1.2.1, offsetOf_same e1, offsetOf_same e2, offsetOf_same e3, offsetOf_same e4, e5]

omit hg in
theorem region_lay {p g : GuestMem} (h : SameLay p g) (d : SliceDst) : SameReg (d.region p) (d.region g) := by
  rw [region_dix, region_dix]; exact h.reg _

omit hg in
theorem canWrite_same {p g : GuestMem} (h : SameLay p g) (v l : UInt64) : canWriteGuestSlice cfg p v l = canWriteGuestSlice cfg g v l := by
  unfold canWriteGuestSlice
  rw [locate_same h]
  cases locateWrite cfg g v l with
  | none => rfl
  | some q => dsimp only; rw [(region_lay h q.1).2.2]

omit hg in
theorem outsApart_same {p g : GuestMem} (h : SameLay p g) (v l : UInt64) : pdaOutsApart cfg p v l = pdaOutsApart cfg g v l := by
  unfold pdaOutsApart; rw [locate_same h, locate_same h]

omit hg in
theorem aligned_same {p g : GuestMem} (h : SameLay p g) (c : SyscallCfg) (v l : UInt64) (k : Nat) : hostAligned c p v l k = hostAligned c g v l k := by
  have e1 := h.reg (.flat .stack); have e2 := h.reg (.flat .input); have e3 := h.reg (.flat .heap); have e4 := h.reg (.flat .rodata)
  simp only [regionAt, getRegion] at e1 e2 e3 e4
  have e5 : findExtRegionIdx p.extRegions v l = findExtRegionIdx g.extRegions v l := findExt_same h.count (fun i _ => h.reg (.ext i)) v l _ 0 rfl
  simp only [hostAligned, hostOffset, MemRegion.sliceOffset, e1.1, e1.2.1, offsetOf_same e1, offsetOf_same e2, offsetOf_same e3, offsetOf_same e4, e5]

/-! ## Reading -/

/-- A slice of `n` bytes at `o` of both buffers. `same`: the bytes are the same, if none of them is in `S`. -/
structure Slice (S : Nat → Prop) (v : UInt64) (n : Nat) (b c : ByteArray) (o : Nat) : Prop where
  fitB : o + n ≤ b.size
  fitC : o + n ≤ c.size
  same : (∀ a, Within v n a → ¬ S a) → ∀ i, i < n → b.get! (o + i) = c.get! (o + i)

theorem resolve_two {S : Nat → Prop} {p g : GuestMem} (h : MemRel S p g) (v l : UInt64) :
    (resolveReadSlice cfg p v l = none ∧ resolveReadSlice cfg g v l = none) ∨
      ∃ b c o, resolveReadSlice cfg p v l = some (b, o) ∧ resolveReadSlice cfg g v l = some (c, o) ∧ Slice S v l.toNat b c o := by
  by_cases hl : (l == 0) = true
  · have e : l = 0 := by simpa using hl
    subst e
    exact .inr ⟨.empty, .empty, 0, rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl⟩
  · rw [resolve_place hg p v l hl, resolve_place hg g v l hl, ← place_same h.lay]
    cases hp : place p v l with
    | none => exact .inl ⟨rfl, rfl⟩
    | some q =>
      obtain ⟨ix, o⟩ := q
      obtain ⟨h1, h2, -⟩ := place_spec hp
      refine .inr ⟨_, _, o, rfl, rfl, h2, by rw [← (h.lay.reg ix).2.1]; exact h2, fun hS i hi => ?_⟩
      exact h.byte ix _ (by omega) (hS _ ⟨by omega, by omega⟩)

omit hg in
theorem extract_congr {b c : ByteArray} {o n : Nat} (hb : o + n ≤ b.size) (hc : o + n ≤ c.size) (h : ∀ i, i < n → b.get! (o + i) = c.get! (o + i)) :
    b.extract o (o + n) = c.extract o (o + n) := by
  apply ByteArray.ext_getElem
  · simp only [ByteArray.size_extract]; omega
  · intro i h1 h2
    have hi : i < n := by simp only [ByteArray.size_extract] at h1; omega
    rw [ByteArray.getElem_extract, ByteArray.getElem_extract]
    have := h i hi
    have e1 : b.get! (o + i) = b[o + i] := getElem!_pos b.data (o + i) (by show _ < b.size; omega)
    have e2 : c.get! (o + i) = c[o + i] := getElem!_pos c.data (o + i) (by show _ < c.size; omega)
    rw [← e1, ← e2, this]

theorem read_two {S : Nat → Prop} {p g : GuestMem} (h : MemRel S p g) (v l : UInt64) (hS : ∀ a, Within v l.toNat a → ¬ S a) :
    readGuestSlice cfg p v l = readGuestSlice cfg g v l := by
  unfold readGuestSlice
  rcases resolve_two hg h v l with ⟨e1, e2⟩ | ⟨b, c, o, e1, e2, hs⟩
  · rw [e1, e2]
  · rw [e1, e2]
    dsimp only
    rw [extract_congr hs.fitB hs.fitC (hs.same hS)]

/-! ## Writing -/

/-- `q` came from `p` by writes at addresses in `I`, none of them in a region that is read-only. -/
structure Wrote (I : Nat → Prop) (q p : GuestMem) : Prop where
  rel : MemRel I q p
  fixed : ∀ ix, (regionAt p ix).writable = false → (regionAt q ix).data = (regionAt p ix).data

omit hg in
theorem Wrote.refl (I : Nat → Prop) (p : GuestMem) : Wrote I p p := ⟨.refl _ _, fun _ _ => rfl⟩

omit hg in
theorem Wrote.trans {I J : Nat → Prop} {p q r : GuestMem} (h : Wrote I r q) (hI : ∀ x, I x → J x) (k : Wrote J q p) : Wrote J r p :=
  ⟨(h.rel.mono hI).trans k.rel, fun ix hw => (h.fixed ix (by rw [(k.rel.lay.reg ix).2.2]; exact hw)).trans (k.fixed ix hw)⟩

/-- A write to both: both fault, or both go on, differing where they did, and only `I` was written. -/
def BothWrite (S I : Nat → Prop) (p : GuestMem) (x y : Option GuestMem) : Prop :=
  (x = none ∧ y = none) ∨ ∃ p' g', x = some p' ∧ y = some g' ∧ MemRel S p' g' ∧ Wrote I p' p

/-- `f` puts the `n` bytes `e` at an offset. -/
def Puts (n : Nat) (e : Nat → UInt8) (f : ByteArray → Nat → ByteArray) : Prop :=
  ∀ x o, (f x o).size = x.size ∧ (o + n ≤ x.size → ∀ j, (f x o).get! j = if o ≤ j ∧ j < o + n then e (j - o) else x.get! j)

theorem store_two {S : Nat → Prop} {p g : GuestMem} (h : MemRel S p g) (v l : UInt64) {e : Nat → UInt8} {f k : ByteArray → Nat → ByteArray}
    (hf : Puts l.toNat e f) (hk : Puts l.toNat e k) :
    BothWrite S (Within v l.toNat) p
      (match locateWrite cfg p v l with
        | some (d, off) => if (d.region p).writable then some (p.setSlice d (f (d.region p).data off)) else none
        | none => none)
      (match locateWrite cfg g v l with
        | some (d, off) => if (d.region g).writable then some (g.setSlice d (k (d.region g).data off)) else none
        | none => none) := by
  rw [← locate_same h.lay]
  cases hd : locateWrite cfg p v l with
  | none => exact .inl ⟨rfl, rfl⟩
  | some q =>
    obtain ⟨d, o⟩ := q
    dsimp only
    rw [← (region_lay h.lay d).2.2]
    split
    · rename_i hwr
      obtain ⟨h1, h2, h3⟩ := place_spec (locate_place hg hd)
      simp only [region_dix, setSlice_dix] at hwr ⊢
      generalize dix d = ix at *
      have h3' : ∀ i, ix = .ext i → i < g.extRegions.size := fun i e => by rw [← h.lay.count]; exact h3 i e
      have hlp := setAt_lay h3 (hf (regionAt p ix).data o).1
      have hlg := setAt_lay h3' (hk (regionAt g ix).data o).1
      refine .inr ⟨_, _, rfl, rfl, ⟨hlp.trans (h.lay.trans hlg.symm), fun jx i hi hn => ?_⟩, ⟨⟨hlp, fun jx i hi hn => ?_⟩, fun jx hj => ?_⟩⟩
      · by_cases e : ix = jx
        · subst e
          rw [regionAt_setAt_self h3] at hi hn ⊢
          rw [regionAt_setAt_self h3']
          dsimp only at hi hn ⊢
          rw [(hf _ _).1] at hi
          rw [(hf _ _).2 h2, (hk _ _).2 (by rw [← (h.lay.reg ix).2.1]; exact h2)]
          split
          · rfl
          · exact h.byte ix i hi hn
        · rw [regionAt_setAt_ne e] at hi hn ⊢
          rw [regionAt_setAt_ne e]
          exact h.byte jx i hi hn
      · by_cases e : ix = jx
        · subst e
          rw [regionAt_setAt_self h3] at hi hn ⊢
          dsimp only at hi hn ⊢
          rw [(hf _ _).2 h2, ite_eq_right]
          rintro ⟨c1, c2⟩
          exact hn ⟨by omega, by omega⟩
        · rw [regionAt_setAt_ne e]
      · by_cases e : ix = jx
        · subst e; rw [hwr] at hj; cases hj
        · rw [regionAt_setAt_ne e]
    · exact .inl ⟨rfl, rfl⟩

omit hg in
theorem blit_get (dst : ByteArray) (o : Nat) (src : ByteArray) (so n j : Nat) (hs : so + n ≤ src.size) (hd : o + n ≤ dst.size) :
    (blitBytesSlice dst o src so n).get! j = if o ≤ j ∧ j < o + n then src.get! (so + (j - o)) else dst.get! j := by
  unfold blitBytesSlice
  rw [ite_eq_left (by simp [hs, hd])]
  have hsrc : src.data.size = src.size := rfl
  have hdst : dst.data.size = dst.size := rfl
  show (dst.data.extract 0 o ++ src.data.extract so (so + n) ++ dst.data.extract (o + min n (src.data.size - so)))[j]! = if _ then src.data[_]! else dst.data[j]!
  simp only [getElem!_def, Array.getElem?_append, Array.getElem?_extract, Array.size_append, Array.size_extract, hsrc, hdst]
  have e1 : min o dst.size - 0 = o := by omega
  have e2 : min (so + n) src.size - so = n := by omega
  have e3 : min n (src.size - so) = n := by omega
  rw [e1, e2, e3]
  by_cases h1 : j < o
  · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega), Nat.zero_add]
  · by_cases h2 : j < o + n
    · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right h2, ite_eq_right (c := _ ∧ _) (by omega)]
      by_cases h3 : j < dst.size
      · rw [ite_eq_left (by omega), show o + n + (j - (o + n)) = j by omega]
      · rw [ite_eq_right (by omega), Array.getElem?_eq_none (by omega)]

theorem blit_two {S : Nat → Prop} {p g : GuestMem} (h : MemRel S p g) (v l : UInt64) {b c : ByteArray} {o : Nat} (hb : o + l.toNat ≤ b.size) (hc : o + l.toNat ≤ c.size)
    (hs : ∀ i, i < l.toNat → b.get! (o + i) = c.get! (o + i)) :
    BothWrite S (Within v l.toNat) p (blitGuestSliceFrom cfg p v b o l) (blitGuestSliceFrom cfg g v c o l) := by
  unfold blitGuestSliceFrom
  split
  · exact .inr ⟨_, _, rfl, rfl, h, Wrote.refl _ _⟩
  · refine store_two hg h v l (e := fun i => if i < l.toNat then b.get! (o + i) else 0) (f := fun x k => blitBytesSlice x k b o l.toNat)
      (k := fun x k => blitBytesSlice x k c o l.toNat) (fun x k => ⟨blitBytesSlice_size .., fun hx j => ?_⟩) (fun x k => ⟨blitBytesSlice_size .., fun hx j => ?_⟩)
    · dsimp only
      rw [blit_get _ _ _ _ _ _ hb hx]
      split
      · rw [ite_eq_left (by omega)]
      · rfl
    · dsimp only
      rw [blit_get _ _ _ _ _ _ hc hx]
      split
      · rw [ite_eq_left (by omega), hs _ (by omega)]
      · rfl

theorem write_two {S : Nat → Prop} {p g : GuestMem} (h : MemRel S p g) (v : UInt64) (src : ByteArray) :
    BothWrite S (Within v src.size) p (writeGuestSlice cfg p v src) (writeGuestSlice cfg g v src) := by
  unfold writeGuestSlice
  split
  · exact .inr ⟨_, _, rfl, rfl, h, Wrote.refl _ _⟩
  split
  · exact .inl ⟨rfl, rfl⟩
  · rename_i hn
    have e : (UInt64.ofNat src.size).toNat = src.size := UInt64.toNat_ofNat_of_lt' (by omega)
    have := blit_two hg h v (UInt64.ofNat src.size) (b := src) (c := src) (o := 0) (by omega) (by omega) fun _ _ => rfl
    rwa [e] at this

omit hg in
theorem fill_go_get (o : Nat) (x : UInt8) : ∀ (n : Nat) (d : ByteArray), o + n ≤ d.size → ∀ j, (fillBytesSpec.go o x n d).get! j = if o ≤ j ∧ j < o + n then x else d.get! j
  | 0, d, _, j => by rw [ite_eq_right (by omega)]; rfl
  | n + 1, d, h, j => by
    rw [fillBytesSpec.go, fill_go_get o x n _ (by rw [ByteArray.size_set!]; omega)]
    by_cases e : o + n = j
    · subst e
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      exact getElem_bang_set_bang_self d.data _ _ (by show _ < d.size; omega)
    · have : (d.set! (o + n) x).get! j = d.get! j := getElem_bang_set_bang_ne d.data _ _ _ e
      rw [this]
      by_cases c : o ≤ j ∧ j < o + n
      · rw [ite_eq_left c, ite_eq_left (by omega)]
      · rw [ite_eq_right c, ite_eq_right (by omega)]

theorem fill_two {S : Nat → Prop} {p g : GuestMem} (h : MemRel S p g) (v l : UInt64) (x : UInt8) :
    BothWrite S (Within v l.toNat) p (fillGuestSlice cfg p v l x) (fillGuestSlice cfg g v l x) := by
  unfold fillGuestSlice
  split
  · exact .inr ⟨_, _, rfl, rfl, h, Wrote.refl _ _⟩
  · have hp : Puts l.toNat (fun _ => x) (fun d k => fillBytes d k l.toNat x) := fun d k => ⟨fillBytes_size .., fun hd j => fill_go_get k x _ d hd j⟩
    exact store_two hg h v l hp hp

/-! ## Tables of slices -/

/-- Entries `0 .. n` of a table at `o` of both buffers: the same addresses and lengths, and none of the slices has an address in `S`. -/
structure Table (S : Nat → Prop) (b c : ByteArray) (o n : Nat) : Prop where
  ptr : ∀ i, i < n → readU64LE b (o + i * 16) = readU64LE c (o + i * 16)
  len : ∀ i, i < n → readU64LE b (o + i * 16 + 8) = readU64LE c (o + i * 16 + 8)
  out : ∀ i, i < n → ∀ a, Within (readU64LE c (o + i * 16)) (readU64LE c (o + i * 16 + 8)).toNat a → ¬ S a

theorem table_load {m : GuestMem} (hA : Apart m) (hF : Fits m) {v l : UInt64} (hl : ¬ (l == 0) = true) {b : ByteArray} {o : Nat}
    (h : resolveReadSlice cfg m v l = some (b, o))
    {k : Nat} (hk : k + 8 ≤ l.toNat) : m.load .b8 (v + k.toUInt64) = some (readU64LE b (o + k)) := by
  rw [resolve_place hg m v l hl, Option.map_eq_some_iff] at h
  obtain ⟨⟨ix, o⟩, hp, e⟩ := h
  cases e
  obtain ⟨h1, h2, h3⟩ := place_spec hp
  have hf := hF ix
  have hv := v.toNat_lt
  have e0 : k.toUInt64.toNat = k := UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)
  have e1 : (v + k.toUInt64).toNat = v.toNat + k := by rw [UInt64.toNat_add, e0]; exact Nat.mod_eq_of_lt (by omega)
  have e8 : (MemWidth.b8.bytes).toNat = 8 := rfl
  rw [load_place, place_in hA (o := o + k) (by omega) h3 (by omega) (by omega)]
  rfl

theorem table_two {S : Nat → Prop} {p : GuestMem} (hA : (∀ a, ¬ S a) ∨ Apart p ∧ Fits p) {v n : UInt64} (hn : n.toNat * 16 < 2 ^ 64) {b c : ByteArray} {o : Nat}
    (hb : resolveReadSlice cfg p v (n * 16) = some (b, o)) (hs : Slice S v (n * 16).toNat b c o)
    (h1 : ∀ a, v.toNat ≤ a ∧ a < v.toNat + 16 * n.toNat → ¬ S a)
    (h2 : ∀ a, (∃ i x y, i < n.toNat ∧ p.load .b8 (v + (16 * i).toUInt64) = some x ∧ p.load .b8 (v + (16 * i + 8).toUInt64) = some y ∧
      x.toNat ≤ a ∧ a < x.toNat + y.toNat) → ¬ S a) :
    Table S b c o n.toNat := by
  have en : (n * 16).toNat = n.toNat * 16 := by rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt hn
  have same := hs.same fun a ha => h1 a (by unfold Within at ha; omega)
  have word : ∀ k, k + 8 ≤ n.toNat * 16 → readU64LE b (o + k) = readU64LE c (o + k) := fun k hk =>
    read_congr b c .b8 (o + k) fun i hi => by
      have : (MemWidth.b8.bytes).toNat = 8 := rfl
      rw [Nat.add_assoc]; exact same _ (by omega)
  refine ⟨fun i hi => word _ (by omega), fun i hi => word (i * 16 + 8) (by omega), fun i hi a ha => ?_⟩
  rcases hA with hA | ⟨hA, hF⟩
  · exact hA a
  refine h2 a ⟨i, _, _, hi, ?_, ?_, ha.1, ha.2⟩
  all_goals have hl : ¬ (n * 16 == 0) = true := fun e => by
              have e : n * 16 = 0 := by simpa using e
              rw [e] at en; have : (0 : UInt64).toNat = 0 := rfl; omega
  · rw [Nat.mul_comm 16 i, ← word _ (by omega)]; exact table_load hg hA hF hl hb (by omega)
  · rw [Nat.mul_comm 16 i, Nat.add_assoc, ← word _ (by omega)]; exact table_load hg hA hF hl hb (by omega)

theorem seeds_two {S : Nat → Prop} {p g : GuestMem} (h : MemRel S p g) {b c : ByteArray} {o n : Nat} (ht : Table S b c o n) :
    ∀ k i acc, i + k ≤ n → pdaSeedBytes cfg p b o k i acc = pdaSeedBytes cfg g c o k i acc
  | 0, _, _, _ => rfl
  | k + 1, i, acc, hi => by
    simp only [pdaSeedBytes, ht.ptr i (by omega), ht.len i (by omega)]
    split
    · rfl
    · rw [read_two hg h _ _ (ht.out i (by omega))]
      split
      · rfl
      · exact seeds_two h ht k (i + 1) _ (by omega)

omit hg in
theorem sum_two {S : Nat → Prop} {b c : ByteArray} {o n : Nat} (ht : Table S b c o n) : ∀ k i acc, i + k ≤ n → logDataSumLengths b o k i acc = logDataSumLengths c o k i acc
  | 0, _, _, _ => rfl
  | k + 1, i, acc, hi => by
    simp only [logDataSumLengths, ht.len i (by omega)]
    split
    · rfl
    · exact sum_two ht k (i + 1) _ (by omega)

theorem logs_two {S : Nat → Prop} {p g : GuestMem} (h : MemRel S p g) {b c : ByteArray} {o n : Nat} (ht : Table S b c o n) :
    ∀ k i, i + k ≤ n → logDataValidateSlices cfg p b o k i = logDataValidateSlices cfg g c o k i
  | 0, _, _ => rfl
  | k + 1, i, hi => by
    simp only [logDataValidateSlices, ht.ptr i (by omega), ht.len i (by omega), logs_two h ht k (i + 1) (by omega)]
    rcases resolve_two hg h (readU64LE c (o + i * 16)) (readU64LE c (o + i * 16 + 8)) with ⟨e1, e2⟩ | ⟨_, _, _, e1, e2, -⟩ <;> rw [e1, e2] <;> rfl

end

/-! ## Comparing and hashing -/

theorem compare_go_two {b c b' c' : ByteArray} : ∀ (n o o' : Nat), (∀ i, i < n → b.get! (o + i) = c.get! (o + i)) → (∀ i, i < n → b'.get! (o' + i) = c'.get! (o' + i)) →
    compareBytesDiffAt.go b b' o o' n = compareBytesDiffAt.go c c' o o' n
  | 0, _, _, _, _ => rfl
  | n + 1, o, o', h, h' => by
    have e := h 0 (by omega); have e' := h' 0 (by omega)
    rw [Nat.add_zero] at e e'
    simp only [compareBytesDiffAt.go, e, e']
    split
    · rfl
    · exact compare_go_two n _ _ (fun i hi => by rw [show o + 1 + i = o + (i + 1) by omega]; exact h _ (by omega))
        (fun i hi => by rw [show o' + 1 + i = o' + (i + 1) by omega]; exact h' _ (by omega))

/-- The same bytes from `o` up to `e`. -/
def Upto (b c : ByteArray) (o e : Nat) : Prop := ∀ x, o ≤ x → x < e → b.get! x = c.get! x

local elab "push%" : term => return Lean.mkConst (Lean.mkPrivateNameCore `Trjitt.SvmSyscalls `Trjitt.SvmSyscalls.pushSliceBytes)
local elab "blocks%" : term => return Lean.mkConst (Lean.mkPrivateNameCore `Trjitt.SvmSyscalls `Trjitt.SvmSyscalls.sha256FeedBlocks)
local elab "word%" : term => return Lean.mkConst (Lean.mkPrivateNameCore `Trjitt.SvmSyscalls `Trjitt.SvmSyscalls.readU32BE)
local elab "be%" : term => return Lean.mkConst (Lean.mkPrivateNameCore `Trjitt.SvmSyscalls `Trjitt.SvmSyscalls.pushU32BE)

theorem push_two {b c : ByteArray} : ∀ (n o : Nat) (d : ByteArray), Upto b c o (o + n) → push% d b o n = push% d c o n
  | 0, _, _, _ => rfl
  | n + 1, o, d, h => by
    show push% (d.push (b.get! o)) b (o + 1) n = push% (d.push (c.get! o)) c (o + 1) n
    rw [h o (by omega) (by omega)]
    exact push_two n _ _ fun x h1 h2 => h x (by omega) (by omega)

theorem word_two {b c : ByteArray} {o : Nat} (h : Upto b c o (o + 4)) : word% b o = word% c o := by
  show ((b.get! o).toUInt32 <<< 24) ||| ((b.get! (o + 1)).toUInt32 <<< 16) ||| ((b.get! (o + 2)).toUInt32 <<< 8) ||| (b.get! (o + 3)).toUInt32 =
    ((c.get! o).toUInt32 <<< 24) ||| ((c.get! (o + 1)).toUInt32 <<< 16) ||| ((c.get! (o + 2)).toUInt32 <<< 8) ||| (c.get! (o + 3)).toUInt32
  rw [h o (by omega) (by omega), h (o + 1) (by omega) (by omega), h (o + 2) (by omega) (by omega), h (o + 3) (by omega) (by omega)]

theorem words_two {b c : ByteArray} {o : Nat} (h : Upto b c o (o + 64)) : ∀ (n i : Nat) (w : Array UInt32), i + n = 16 →
    sha256Compress.loadW b o n i w = sha256Compress.loadW c o n i w
  | 0, _, _, _ => rfl
  | n + 1, i, w, hi => by
    simp only [sha256Compress.loadW]
    rw [word_two (b := b) (c := c) fun x h1 h2 => h x (by omega) (by omega)]
    exact words_two h n (i + 1) _ (by omega)

theorem compress_two {b c : ByteArray} {o : Nat} (h : Upto b c o (o + 64)) (s : Sha256Words) : sha256Compress s b o = sha256Compress s c o := by
  unfold sha256Compress; rw [words_two h 16 0 _ rfl]

theorem blocks_two {b c : ByteArray} : ∀ (n o : Nat) (s : Sha256Words), Upto b c o (o + 64 * n) → blocks% s b o n = blocks% s c o n
  | 0, _, _, _ => rfl
  | n + 1, o, s, h => by
    show blocks% (sha256Compress s b o) b (o + 64) n = blocks% (sha256Compress s c o) c (o + 64) n
    rw [compress_two fun x h1 h2 => h x h1 (by omega)]
    exact blocks_two n _ _ fun x h1 h2 => h x (by omega) (by omega)

theorem update_two {b c : ByteArray} {o n : Nat} (h : ∀ i, i < n → b.get! (o + i) = c.get! (o + i)) (s : Sha256State) :
    sha256UpdateSlice s b o n = sha256UpdateSlice s c o n := by
  have h : ∀ {i j}, o ≤ i → j ≤ o + n → Upto b c i j := fun hi hj x h1 h2 => by
    have := h (x - o) (by omega); rwa [show o + (x - o) = x by omega] at this
  unfold sha256UpdateSlice
  dsimp only
  split
  · rw [push_two _ _ _ (h (by omega) (by omega))]
  split
  · rw [push_two _ _ _ (h (by omega) (by omega)), blocks_two _ _ _ (h (by omega) (by omega)), push_two _ _ _ (h (by omega) (by omega))]
  · rw [blocks_two _ _ _ (h (by omega) (by omega)), push_two _ _ _ (h (by omega) (by omega))]

theorem be_size (d : ByteArray) (w : UInt32) : (be% d w).size = d.size + 4 := by
  show ((((d.push _).push _).push _).push _).size = _
  simp only [ByteArray.size_push]

theorem digest_size (s : Sha256State) : (sha256Final s).size = 32 := by
  unfold sha256Final
  dsimp only
  simp only [be_size]
  rfl

theorem sha256_size (m : ByteArray) : (sha256 m).size = 32 := digest_size _

end Trjitt.Decompile.Kind
