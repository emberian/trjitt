-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindCheck
import Trjitt.Decompile.SymStep
import Trjitt.Decompile.SymSound

/-!
# Two memories that differ in known places

A merged graph (`KindGraph.lean`) leaves out stores that nobody reads. So the memory it runs on and the program's memory have
the same regions and the same bytes, except at addresses the certificate lists. `MemRel S p g` says that of the program's
memory `p` and the graph's `g`, for a set `S` of guest addresses. Any number of accounts in regions of their own; no frame gaps.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

/-! ## Regions -/

/-- A region of guest memory: one of the four, or an account's. -/
inductive RIx where
  | flat (r : MemRegionId)
  | ext (i : Nat)
  deriving DecidableEq, Repr

def regionAt (m : GuestMem) : RIx → MemRegion
  | .flat r => getRegion m r
  | .ext i => m.extRegions[i]!

def setAt (m : GuestMem) (ix : RIx) (d : ByteArray) : GuestMem :=
  match ix with
  | .flat .stack => { m with stack := { m.stack with data := d } }
  | .flat .input => { m with input := { m.input with data := d } }
  | .flat .heap => { m with heap := { m.heap with data := d } }
  | .flat .rodata => { m with rodata := { m.rodata with data := d } }
  | .ext i => { m with extRegions := m.extRegions.set! i { m.extRegions[i]! with data := d } }

/-- Where an access of `len` bytes at `a` lands, in the order of `GuestMem.load`. -/
def place (m : GuestMem) (a len : UInt64) : Option (RIx × Nat) :=
  match m.stack.offsetOf a len with
  | some o => some (.flat .stack, o)
  | none => match m.input.offsetOf a len with
    | some o => some (.flat .input, o)
    | none => match m.heap.offsetOf a len with
      | some o => some (.flat .heap, o)
      | none => match m.rodata.offsetOf a len with
        | some o => some (.flat .rodata, o)
        | none => (findExtRegionIdx m.extRegions a len).map fun p => (.ext p.1, p.2)

theorem load_place (m : GuestMem) (w : MemWidth) (a : UInt64) :
    m.load w a = (place m a w.bytes).map fun p => readRegionBytes (regionAt m p.1) w p.2 := by
  unfold GuestMem.load place
  cases h1 : m.stack.offsetOf a w.bytes with
  | some o => cases w <;> simp [h1, regionAt, getRegion, readRegionBytes]
  | none =>
    cases h2 : m.input.offsetOf a w.bytes with
    | some o => cases w <;> simp [h1, h2, regionAt, getRegion, readRegionBytes]
    | none =>
      cases h3 : m.heap.offsetOf a w.bytes with
      | some o => cases w <;> simp [h1, h2, h3, regionAt, getRegion, readRegionBytes]
      | none =>
        cases h4 : m.rodata.offsetOf a w.bytes with
        | some o => cases w <;> simp [h1, h2, h3, h4, regionAt, getRegion, readRegionBytes]
        | none =>
          by_cases he : m.extRegions.isEmpty
          · have e : m.extRegions = #[] := by simpa using he
            cases w <;> simp [h1, h2, h3, h4, e, findExtRegionIdx, findExtRegionIdxGo]
          · have e : ¬ m.extRegions = #[] := by simpa using he
            simp only [h1, h2, h3, h4, he, Bool.false_eq_true, ↓reduceIte, loadExtRegions]
            cases h5 : findExtRegionIdx m.extRegions a w.bytes with
            | none => cases w <;> simp
            | some p => cases w <;> simp [regionAt, readRegionBytes]

/-- A store that goes through writes where a load would read. -/
theorem store_place {m m' : GuestMem} {w : MemWidth} {a v : UInt64} (h : m.store w a v = some m') :
    ∃ ix o, place m a w.bytes = some (ix, o) ∧ m' = setAt m ix (writeBytesLE (regionAt m ix).data o w v) := by
  unfold GuestMem.store at h
  unfold place
  cases h1 : m.stack.offsetOf a w.bytes with
  | some o =>
    simp only [h1] at h
    split at h
    · cases h; exact ⟨_, _, rfl, rfl⟩
    · cases h
  | none =>
    simp only [h1] at h
    cases h2 : m.input.offsetOf a w.bytes with
    | some o =>
      simp only [h2] at h
      split at h
      · cases h; exact ⟨_, _, rfl, rfl⟩
      · cases h
    | none =>
      simp only [h2] at h
      cases h3 : m.heap.offsetOf a w.bytes with
      | some o =>
        simp only [h3] at h
        split at h
        · cases h; exact ⟨_, _, rfl, rfl⟩
        · cases h
      | none =>
        simp only [h3] at h
        split at h
        · cases h
        cases h4 : m.rodata.offsetOf a w.bytes with
        | some o => simp only [h4] at h; cases h
        | none =>
          simp only [h4, storeExtRegions] at h
          split at h
          · rename_i x hx
            split at hx
            · cases hx
            cases h5 : findExtRegionIdx m.extRegions a w.bytes with
            | none => simp only [h5] at hx; cases hx
            | some p =>
              obtain ⟨i, o⟩ := p
              simp only [h5] at hx
              split at hx
              · cases hx; cases h; exact ⟨.ext i, o, rfl, rfl⟩
              · cases hx
          · cases h

theorem offsetOf_spec {r : MemRegion} {a len : UInt64} {o : Nat} (h : r.offsetOf a len = some o) :
    a.toNat = r.vaddr.toNat + o ∧ o + len.toNat ≤ r.data.size := by
  unfold MemRegion.offsetOf at h
  split at h
  · rename_i hge
    dsimp only at h
    split at h
    · rename_i hle
      cases h
      have : r.vaddr.toNat ≤ a.toNat := by simpa [UInt64.le_iff_toNat_le] using hge
      refine ⟨?_, hle⟩
      rw [UInt64.toNat_sub_of_le _ _ hge]; omega
    · cases h
  · cases h

theorem findExt_spec (exts : Array MemRegion) (a len : UInt64) : ∀ (k i o : Nat), exts.size - i = k →
    ∀ q, findExtRegionIdxGo exts a len i = some (q, o) → q < exts.size ∧ (exts[q]!).offsetOf a len = some o
  | 0, i, o, hk, q, h => by
    rw [findExtRegionIdxGo] at h
    split at h
    · omega
    · cases h
  | k + 1, i, o, hk, q, h => by
    rw [findExtRegionIdxGo] at h
    split at h
    · rename_i hi
      split at h
      · rename_i off ho
        cases h
        exact ⟨hi, by rw [getElem!_pos exts i hi]; exact ho⟩
      · exact findExt_spec exts a len k (i + 1) o (by omega) q h
    · cases h

/-- An access that lands somewhere lies in that region. -/
theorem place_spec {m : GuestMem} {a len : UInt64} {ix : RIx} {o : Nat} (h : place m a len = some (ix, o)) :
    a.toNat = (regionAt m ix).vaddr.toNat + o ∧ o + len.toNat ≤ (regionAt m ix).data.size ∧ ∀ i, ix = .ext i → i < m.extRegions.size := by
  unfold place at h
  split at h
  · rename_i o' h'; cases h; exact ⟨(offsetOf_spec h').1, (offsetOf_spec h').2, by intro i e; cases e⟩
  split at h
  · rename_i o' h'; cases h; exact ⟨(offsetOf_spec h').1, (offsetOf_spec h').2, by intro i e; cases e⟩
  split at h
  · rename_i o' h'; cases h; exact ⟨(offsetOf_spec h').1, (offsetOf_spec h').2, by intro i e; cases e⟩
  split at h
  · rename_i o' h'; cases h; exact ⟨(offsetOf_spec h').1, (offsetOf_spec h').2, by intro i e; cases e⟩
  cases h' : findExtRegionIdx m.extRegions a len with
  | none => rw [h'] at h; cases h
  | some p =>
    obtain ⟨q, o'⟩ := p
    rw [h'] at h; cases h
    obtain ⟨h1, h2⟩ := findExt_spec m.extRegions a len _ 0 o' rfl q h'
    exact ⟨(offsetOf_spec h2).1, (offsetOf_spec h2).2, by intro i e; cases e; exact h1⟩

/-! ## The same regions -/

/-- Same start, length and right to write. -/
def SameReg (r s : MemRegion) : Prop := r.vaddr = s.vaddr ∧ r.data.size = s.data.size ∧ r.writable = s.writable

structure SameLay (p g : GuestMem) : Prop where
  count : p.extRegions.size = g.extRegions.size
  reg   : ∀ ix, SameReg (regionAt p ix) (regionAt g ix)

theorem SameLay.refl (m : GuestMem) : SameLay m m := ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
theorem SameLay.symm {p g : GuestMem} (h : SameLay p g) : SameLay g p :=
  ⟨h.count.symm, fun ix => ⟨(h.reg ix).1.symm, (h.reg ix).2.1.symm, (h.reg ix).2.2.symm⟩⟩
theorem SameLay.trans {p g q : GuestMem} (h : SameLay p g) (k : SameLay g q) : SameLay p q :=
  ⟨h.count.trans k.count, fun ix => ⟨(h.reg ix).1.trans (k.reg ix).1, (h.reg ix).2.1.trans (k.reg ix).2.1, (h.reg ix).2.2.trans (k.reg ix).2.2⟩⟩

theorem offsetOf_same {r s : MemRegion} (h : SameReg r s) (a len : UInt64) : r.offsetOf a len = s.offsetOf a len := by
  simp only [MemRegion.offsetOf, h.1, h.2.1]

theorem findExt_same {x y : Array MemRegion} (hc : x.size = y.size) (h : ∀ i, i < x.size → SameReg x[i]! y[i]!) (a len : UInt64) :
    ∀ k i, x.size - i = k → findExtRegionIdxGo x a len i = findExtRegionIdxGo y a len i
  | 0, i, hk => by
    conv => lhs; rw [findExtRegionIdxGo]
    conv => rhs; rw [findExtRegionIdxGo]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  | k + 1, i, hk => by
    conv => lhs; rw [findExtRegionIdxGo]
    conv => rhs; rw [findExtRegionIdxGo]
    have hi : i < x.size := by omega
    have hj : i < y.size := by omega
    rw [dite_eq_left hi, dite_eq_left hj]
    have e := h i hi
    rw [getElem!_pos x i hi, getElem!_pos y i hj] at e
    rw [offsetOf_same e, findExt_same hc h a len k (i + 1) (by omega)]

theorem place_same {p g : GuestMem} (h : SameLay p g) (a len : UInt64) : place p a len = place g a len := by
  unfold place
  have e1 := offsetOf_same (h.reg (.flat .stack)) a len
  have e2 := offsetOf_same (h.reg (.flat .input)) a len
  have e3 := offsetOf_same (h.reg (.flat .heap)) a len
  have e4 := offsetOf_same (h.reg (.flat .rodata)) a len
  simp only [regionAt, getRegion] at e1 e2 e3 e4
  rw [e1, e2, e3, e4]
  have e5 : findExtRegionIdx p.extRegions a len = findExtRegionIdx g.extRegions a len :=
    findExt_same h.count (fun i _ => h.reg (.ext i)) a len _ 0 rfl
  rw [e5]

theorem regionAt_setAt_self {m : GuestMem} {ix : RIx} (hi : ∀ i, ix = .ext i → i < m.extRegions.size) (d : ByteArray) :
    regionAt (setAt m ix d) ix = { regionAt m ix with data := d } := by
  cases ix with
  | flat r => cases r <;> rfl
  | ext i =>
    have := hi i rfl
    simp only [setAt, regionAt]
    rw [getElem!_pos _ i (by simpa using this)]
    simp

theorem regionAt_setAt_ne {m : GuestMem} {ix jx : RIx} (h : ix ≠ jx) (d : ByteArray) : regionAt (setAt m ix d) jx = regionAt m jx := by
  cases ix with
  | flat r => cases r <;> cases jx with
    | flat s => cases s <;> first | rfl | exact absurd rfl h
    | ext j => rfl
  | ext i => cases jx with
    | flat s => cases s <;> rfl
    | ext j =>
      have hij : i ≠ j := fun e => h (by rw [e])
      simp only [setAt, regionAt]
      by_cases hj : j < m.extRegions.size
      · rw [getElem!_pos _ j (by simpa using hj), getElem!_pos _ j hj]
        simp only [Array.set!_eq_setIfInBounds]
        rw [Array.getElem_setIfInBounds_ne (h := hij)]
      · rw [getElem!_neg _ j (by simpa using hj), getElem!_neg _ j hj]

theorem setAt_lay {m : GuestMem} {ix : RIx} (hi : ∀ i, ix = .ext i → i < m.extRegions.size) {d : ByteArray} (hd : d.size = (regionAt m ix).data.size) :
    SameLay (setAt m ix d) m := by
  constructor
  · cases ix with
    | flat r => cases r <;> rfl
    | ext i => simp [setAt]
  · intro jx
    by_cases h : ix = jx
    · subst h; rw [regionAt_setAt_self hi]; exact ⟨rfl, hd, rfl⟩
    · rw [regionAt_setAt_ne h]; exact ⟨rfl, rfl, rfl⟩

/-- A store changes no region's place, length or rights. -/
theorem store_lay {m m' : GuestMem} {w : MemWidth} {a v : UInt64} (h : m.store w a v = some m') : SameLay m' m := by
  obtain ⟨ix, o, hp, rfl⟩ := store_place h
  exact setAt_lay (place_spec hp).2.2 (writeBytesLE_size _ _ _ _)

/-! ## The same bytes, but for some places -/

/-- `p` and `g` have the same regions, and the same bytes at every guest address outside `S`. -/
structure MemRel (S : Nat → Prop) (p g : GuestMem) : Prop where
  lay  : SameLay p g
  byte : ∀ ix i, i < (regionAt p ix).data.size → ¬ S ((regionAt p ix).vaddr.toNat + i) → (regionAt p ix).data.get! i = (regionAt g ix).data.get! i

theorem MemRel.refl (S : Nat → Prop) (m : GuestMem) : MemRel S m m := ⟨.refl m, fun _ _ _ _ => rfl⟩

theorem MemRel.mono {S T : Nat → Prop} {p g : GuestMem} (h : MemRel S p g) (hST : ∀ a, S a → T a) : MemRel T p g :=
  ⟨h.lay, fun ix i hi hn => h.byte ix i hi fun hs => hn (hST _ hs)⟩

theorem read_congr (b c : ByteArray) (w : MemWidth) (o : Nat) (h : ∀ i, i < w.bytes.toNat → b.get! (o + i) = c.get! (o + i)) :
    readRegionBytes ⟨0, b, false⟩ w o = readRegionBytes ⟨0, c, false⟩ w o := by
  have key : ∀ d : ByteArray, readRegionBytes ⟨0, d, false⟩ w o = readInput d w o := by intro d; cases w <;> rfl
  rw [key, key]
  apply Sym.u64_ext
  intro k hk
  rw [Sym.readInput_bit, Sym.readInput_bit]
  unfold Sym.byteBit
  by_cases hb : k < 8 * w.bytes.toNat
  · rw [h (k / 8) (by omega)]
  · simp [hb]

theorem readRegion_data (r : MemRegion) (w : MemWidth) (o : Nat) : readRegionBytes r w o = readRegionBytes ⟨0, r.data, false⟩ w o := by
  cases w <;> rfl

/-- A load that reads no place where they differ. -/
theorem MemRel.load {S : Nat → Prop} {p g : GuestMem} (h : MemRel S p g) (w : MemWidth) (a : UInt64)
    (ha : ∀ i, i < w.bytes.toNat → ¬ S (a.toNat + i)) : p.load w a = g.load w a := by
  rw [load_place, load_place, place_same h.lay]
  cases hp : place g a w.bytes with
  | none => rfl
  | some q =>
    obtain ⟨ix, o⟩ := q
    simp only [Option.map_some, Option.some.injEq]
    rw [readRegion_data (regionAt p ix), readRegion_data (regionAt g ix)]
    rw [← place_same h.lay] at hp
    obtain ⟨h1, h2, -⟩ := place_spec hp
    apply read_congr
    intro i hi
    apply h.byte ix _ (by omega)
    rw [show (regionAt p ix).vaddr.toNat + (o + i) = a.toNat + i by omega]
    exact ha i hi

/-- The program stores, the graph does not. -/
theorem MemRel.store_left {S : Nat → Prop} {p g p' : GuestMem} (h : MemRel S p g) {w : MemWidth} {a v : UInt64} (hs : p.store w a v = some p')
    (ha : ∀ i, i < w.bytes.toNat → S (a.toNat + i)) : MemRel S p' g := by
  have hl := store_lay hs
  obtain ⟨ix, o, hp, rfl⟩ := store_place hs
  obtain ⟨h1, h2, h3⟩ := place_spec hp
  refine ⟨hl.trans h.lay, fun jx i hi hn => ?_⟩
  by_cases e : ix = jx
  · subst e
    rw [regionAt_setAt_self h3] at hi hn ⊢
    dsimp only at hi hn ⊢
    rw [writeBytesLE_size] at hi
    rw [Sym.writeBytesLE_get! _ _ _ _ _ h2]
    split
    · rename_i hc
      exfalso; apply hn
      have := ha (i - o) (by omega)
      rwa [show a.toNat + (i - o) = (regionAt p ix).vaddr.toNat + i by omega] at this
    · exact h.byte ix i hi hn
  · rw [regionAt_setAt_ne e] at hi hn ⊢
    exact h.byte jx i hi hn

/-- Whether a store goes through depends on the regions only. -/
theorem store_isSome {p g : GuestMem} (h : SameLay p g) (w : MemWidth) (a v u : UInt64) : (p.store w a v).isSome = (g.store w a u).isSome := by
  have e1 := h.reg (.flat .stack); have e2 := h.reg (.flat .input); have e3 := h.reg (.flat .heap); have e4 := h.reg (.flat .rodata)
  simp only [regionAt, getRegion] at e1 e2 e3 e4
  unfold GuestMem.store
  simp only [offsetOf_same e1, offsetOf_same e2, offsetOf_same e3, offsetOf_same e4, e1.2.2, e2.2.2, e3.2.2]
  cases g.stack.offsetOf a w.bytes with
  | some o => dsimp only; split <;> rfl
  | none =>
    cases g.input.offsetOf a w.bytes with
    | some o => dsimp only; split <;> rfl
    | none =>
      cases g.heap.offsetOf a w.bytes with
      | some o => dsimp only; split <;> rfl
      | none =>
        have he : p.extRegions.isEmpty = g.extRegions.isEmpty := by
          rw [Bool.eq_iff_iff]; simp only [Array.isEmpty_iff_size_eq_zero, h.count]
        dsimp only
        rw [he]
        split
        · rfl
        rename_i hne
        cases g.rodata.offsetOf a w.bytes with
        | some o => rfl
        | none =>
          have e5 : findExtRegionIdx p.extRegions a w.bytes = findExtRegionIdx g.extRegions a w.bytes :=
            findExt_same h.count (fun i _ => h.reg (.ext i)) a _ _ 0 rfl
          simp only [storeExtRegions, he, hne, Bool.false_eq_true, ↓reduceIte, e5]
          cases hf : findExtRegionIdx g.extRegions a w.bytes with
          | none => rfl
          | some q =>
            have := (h.reg (.ext q.1)).2.2
            simp only [regionAt] at this
            cases hw : (g.extRegions[q.1]!).writable <;> simp [this, hw]

/-- Both store the same: they differ where they did. -/
theorem MemRel.store_keep {S : Nat → Prop} {p g g' : GuestMem} (h : MemRel S p g) {w : MemWidth} {a v : UInt64} (hs : g.store w a v = some g') :
    ∃ p', p.store w a v = some p' ∧ MemRel S p' g' := by
  have hsome : (p.store w a v).isSome := by rw [store_isSome h.lay w a v v, hs]; rfl
  obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨p', hp', ?_⟩
  have hlp := store_lay hp'
  have hlg := store_lay hs
  obtain ⟨ix, o, hp, rfl⟩ := store_place hp'
  obtain ⟨jx, o', hg, rfl⟩ := store_place hs
  rw [← place_same h.lay, hp] at hg
  cases hg
  obtain ⟨h1, h2, h3⟩ := place_spec hp
  have h3' : ∀ i, ix = .ext i → i < g.extRegions.size := fun i e => by rw [← h.lay.count]; exact h3 i e
  refine ⟨hlp.trans (h.lay.trans hlg.symm), fun jx i hi hn => ?_⟩
  by_cases e : ix = jx
  · subst e
    rw [regionAt_setAt_self h3] at hi hn ⊢
    rw [regionAt_setAt_self h3']
    dsimp only at hi hn ⊢
    rw [writeBytesLE_size] at hi
    rw [Sym.writeBytesLE_get! _ _ _ _ _ h2, Sym.writeBytesLE_get! _ _ _ _ _ (by rw [← (h.lay.reg ix).2.1]; exact h2)]
    split
    · rfl
    · exact h.byte ix i hi hn
  · rw [regionAt_setAt_ne e] at hi hn ⊢
    rw [regionAt_setAt_ne e]
    exact h.byte jx i hi hn

/-- No guest address is in two regions. -/
def Apart (m : GuestMem) : Prop := ∀ ix jx i j, ix ≠ jx → i < (regionAt m ix).data.size → j < (regionAt m jx).data.size →
  (regionAt m ix).vaddr.toNat + i ≠ (regionAt m jx).vaddr.toNat + j

theorem Apart.same {p g : GuestMem} (h : SameLay p g) (hp : Apart p) : Apart g := by
  intro ix jx i j e hi hj
  rw [← (h.reg ix).2.1] at hi; rw [← (h.reg jx).2.1] at hj
  rw [← (h.reg ix).1, ← (h.reg jx).1]
  exact hp ix jx i j e hi hj

/-- Both store the same. Then they also agree where it was stored. -/
theorem MemRel.store_both {S : Nat → Prop} {p g g' : GuestMem} (h : MemRel S p g) (hA : Apart p) {w : MemWidth} {a v : UInt64} (hs : g.store w a v = some g') :
    ∃ p', p.store w a v = some p' ∧ MemRel (fun x => S x ∧ ¬ (a.toNat ≤ x ∧ x < a.toNat + w.bytes.toNat)) p' g' := by
  have hsome : (p.store w a v).isSome := by rw [store_isSome h.lay w a v v, hs]; rfl
  obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨p', hp', ?_⟩
  have hlp := store_lay hp'
  have hlg := store_lay hs
  obtain ⟨ix, o, hp, rfl⟩ := store_place hp'
  obtain ⟨jx, o', hg, rfl⟩ := store_place hs
  rw [← place_same h.lay, hp] at hg
  cases hg
  obtain ⟨h1, h2, h3⟩ := place_spec hp
  have h3' : ∀ i, ix = .ext i → i < g.extRegions.size := fun i e => by rw [← h.lay.count]; exact h3 i e
  refine ⟨hlp.trans (h.lay.trans hlg.symm), fun jx i hi hn => ?_⟩
  by_cases e : ix = jx
  · subst e
    rw [regionAt_setAt_self h3] at hi hn ⊢
    rw [regionAt_setAt_self h3']
    dsimp only at hi hn ⊢
    rw [writeBytesLE_size] at hi
    rw [Sym.writeBytesLE_get! _ _ _ _ _ h2, Sym.writeBytesLE_get! _ _ _ _ _ (by rw [← (h.lay.reg ix).2.1]; exact h2)]
    split
    · rfl
    · rename_i hc
      exact h.byte ix i hi fun hS => hn ⟨hS, by omega⟩
  · rw [regionAt_setAt_ne e] at hi hn ⊢
    rw [regionAt_setAt_ne e]
    refine h.byte jx i hi fun hS => hn ⟨hS, fun hc => ?_⟩
    exact hA ix jx (o + ((regionAt p jx).vaddr.toNat + i - a.toNat)) i e (by omega) hi (by omega)

/-! ## Loads after stores, in one memory -/

/-- A load reads what was there before a store beside it. -/
theorem load_after_apart {m m' : GuestMem} {w w' : MemWidth} {a v b : UInt64} (hs : m.store w' a v = some m')
    (hd : b.toNat + w.bytes.toNat ≤ a.toNat ∨ a.toNat + w'.bytes.toNat ≤ b.toNat) : m'.load w b = m.load w b := by
  have hl := store_lay hs
  have h0 : MemRel (fun x => a.toNat ≤ x ∧ x < a.toNat + w'.bytes.toNat) m' m := (MemRel.refl _ m).store_left hs (fun i hi => ⟨by omega, by omega⟩)
  exact h0.load w b (fun i hi hc => by omega)

/-- A store changes only a region that may be written. -/
theorem store_fixed {m m' : GuestMem} {w : MemWidth} {a v : UInt64} (h : m.store w a v = some m') {jx : RIx} (hj : (regionAt m jx).writable = false) :
    (regionAt m' jx).data = (regionAt m jx).data := by
  obtain ⟨ix, o, hp, rfl⟩ := store_place h
  by_cases e : ix = jx
  · exfalso
    subst e
    unfold GuestMem.store at h
    unfold place at hp
    dsimp only at h
    split at h
    · rename_i o' h1
      rw [h1] at hp; cases hp
      rw [show m.stack.writable = false from hj] at h; cases h
    · rename_i h1
      rw [h1] at hp
      split at h
      · rename_i o' h2
        simp only [h2] at hp; cases hp
        rw [show m.input.writable = false from hj] at h; cases h
      · rename_i h2
        simp only [h2] at hp
        split at h
        · rename_i o' h3
          simp only [h3] at hp; cases hp
          rw [show m.heap.writable = false from hj] at h; cases h
        · rename_i h3
          simp only [h3] at hp
          split at h
          · cases h
          split at h
          · cases h
          · rename_i h4
            simp only [h4] at hp
            split at h
            · rename_i x hx
              unfold storeExtRegions at hx
              split at hx
              · cases hx
              cases h5 : findExtRegionIdx m.extRegions a w.bytes with
              | none => rw [h5] at hx; cases hx
              | some q =>
                rw [h5] at hx hp
                cases hp
                dsimp only at hx
                rw [show (m.extRegions[q.1]!).writable = false from hj] at hx
                cases hx
            · cases h
  · rw [regionAt_setAt_ne e]

/-- A place in a region that may be written can be stored to. -/
theorem store_at {m : GuestMem} (hro : m.rodata.writable = false) {w : MemWidth} {a v : UInt64} {ix : RIx} {o : Nat} (hp : place m a w.bytes = some (ix, o)) (hw : (regionAt m ix).writable = true) :
    ∃ m', m.store w a v = some m' := by
  unfold place at hp
  unfold GuestMem.store
  dsimp only
  split at hp
  · rename_i o' h1; cases hp
    rw [h1]; dsimp only; rw [ite_eq_left (show m.stack.writable = true from hw)]; exact ⟨_, rfl⟩
  · rename_i h1
    rw [h1]
    split at hp
    · rename_i o' h2; cases hp
      simp only [h2]; rw [ite_eq_left (show m.input.writable = true from hw)]; exact ⟨_, rfl⟩
    · rename_i h2
      simp only [h2]
      split at hp
      · rename_i o' h3; cases hp
        simp only [h3]; rw [ite_eq_left (show m.heap.writable = true from hw)]; exact ⟨_, rfl⟩
      · rename_i h3
        simp only [h3]
        split at hp
        · rename_i o' h4; cases hp
          rw [show (regionAt m (.flat .rodata)).writable = false from hro] at hw; cases hw
        · rename_i h4
          cases h5 : findExtRegionIdx m.extRegions a w.bytes with
          | none => rw [h5] at hp; cases hp
          | some q =>
            rw [h5] at hp; cases hp
            have hne : m.extRegions.isEmpty = false := by
              have := (findExt_spec m.extRegions a w.bytes _ 0 q.2 rfl q.1 h5).1
              simp only [Array.isEmpty_eq_false_iff]
              intro e; rw [e] at this; simp at this
            simp only [h4, storeExtRegions, hne, h5, Bool.false_eq_true, ↓reduceIte]
            rw [ite_eq_left (show (m.extRegions[q.1]!).writable = true from hw)]; exact ⟨_, rfl⟩

/-! ## Parts of words -/

theorem width_pos (w : MemWidth) : 0 < w.bytes.toNat := by cases w <;> decide
theorem width_le (w : MemWidth) : w.bytes.toNat ≤ 8 := by cases w <;> decide

theorem top_toNat (w : MemWidth) : (top w).toNat = 2 ^ (8 * w.bytes.toNat) - 1 := by cases w <;> rfl

theorem top_bit (w : MemWidth) (k : Nat) : (top w).toBitVec.getLsbD k = decide (k < 8 * w.bytes.toNat) := by
  have h : (top w).toBitVec.toNat = 2 ^ (8 * w.bytes.toNat) - 1 := top_toNat w
  rw [← BitVec.testBit_toNat, h, Nat.testBit_two_pow_sub_one]

theorem and_top_bit (x : UInt64) (w : MemWidth) (k : Nat) : (x &&& top w).toBitVec.getLsbD k = (decide (k < 8 * w.bytes.toNat) && x.toBitVec.getLsbD k) := by
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and, top_bit w k, Bool.and_comm]

theorem and_top_le (x : UInt64) (w : MemWidth) : x &&& top w ≤ top w := by
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_and]; exact Nat.and_le_right

theorem and_top_of_le {x : UInt64} {w : MemWidth} (h : x ≤ top w) : x &&& top w = x := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.le_iff_toNat_le, top_toNat] at h
  rw [UInt64.toNat_and, top_toNat, Nat.and_two_pow_sub_one_eq_mod]
  have : 0 < 2 ^ (8 * w.bytes.toNat) := Nat.two_pow_pos _
  exact Nat.mod_eq_of_lt (by omega)

theorem read_bit (d : ByteArray) (w : MemWidth) (o k : Nat) : (readRegionBytes ⟨0, d, false⟩ w o).toBitVec.getLsbD k = Sym.byteBit d o w.bytes.toNat k := by
  have key : readRegionBytes ⟨0, d, false⟩ w o = readInput d w o := by cases w <;> rfl
  rw [key, Sym.readInput_bit]

theorem read_le (d : ByteArray) (w : MemWidth) (o : Nat) : readRegionBytes ⟨0, d, false⟩ w o ≤ top w := by
  have : readRegionBytes ⟨0, d, false⟩ w o = readRegionBytes ⟨0, d, false⟩ w o &&& top w := by
    apply Sym.u64_ext
    intro k hk
    rw [and_top_bit _ _ _, read_bit]
    unfold Sym.byteBit
    by_cases h : k < 8 * w.bytes.toNat <;> simp [h]
  rw [this]; exact and_top_le _ _

theorem load_le {m : GuestMem} {w : MemWidth} {a v : UInt64} (h : m.load w a = some v) : v ≤ top w := by
  rw [load_place, Option.map_eq_some_iff] at h
  obtain ⟨p, -, rfl⟩ := h
  rw [readRegion_data]; exact read_le _ _ _

theorem findExt_some (exts : Array MemRegion) (a len : UInt64) (q o : Nat) (hq : q < exts.size) (ho : (exts[q]!).offsetOf a len = some o) :
    ∀ k i, q - i = k → i ≤ q → findExtRegionIdxGo exts a len i ≠ none
  | 0, i, _, hi => by
    rw [findExtRegionIdxGo, dite_eq_left (by omega)]
    have : i = q := by omega
    subst this
    rw [getElem!_pos exts i hq] at ho
    rw [ho]; simp
  | k + 1, i, hk, hi => by
    rw [findExtRegionIdxGo, dite_eq_left (by omega)]
    split
    · simp
    · exact findExt_some exts a len q o hq ho k (i + 1) (by omega) (by omega)

theorem offsetOf_some {r : MemRegion} {a len : UInt64} (h1 : r.vaddr.toNat ≤ a.toNat) (h2 : a.toNat + len.toNat ≤ r.vaddr.toNat + r.data.size) :
    r.offsetOf a len = some (a.toNat - r.vaddr.toNat) := by
  unfold MemRegion.offsetOf
  have hge : a ≥ r.vaddr := by rw [ge_iff_le, UInt64.le_iff_toNat_le]; exact h1
  rw [ite_eq_left hge]
  dsimp only
  rw [UInt64.toNat_sub_of_le _ _ hge, ite_eq_left (by omega)]

/-- A range inside a region is found there. -/
theorem place_in {m : GuestMem} (hA : Apart m) {a len : UInt64} {ix : RIx} {o : Nat} (hl : 0 < len.toNat) (hi : ∀ i, ix = .ext i → i < m.extRegions.size)
    (h1 : a.toNat = (regionAt m ix).vaddr.toNat + o) (h2 : o + len.toNat ≤ (regionAt m ix).data.size) : place m a len = some (ix, o) := by
  have ho : (regionAt m ix).offsetOf a len = some o := by rw [offsetOf_some (by omega) (by omega)]; congr 1; omega
  have hsome : place m a len ≠ none := by
    unfold place
    split
    · simp
    split
    · simp
    split
    · simp
    split
    · simp
    rename_i e1 e2 e3 e4
    cases ix with
    | flat r => cases r <;> simp only [regionAt, getRegion] at ho <;> simp_all
    | ext q =>
      have := findExt_some m.extRegions a len q o (hi q rfl) ho _ 0 rfl (Nat.zero_le _)
      simp only [ne_eq, Option.map_eq_none_iff]
      exact this
  obtain ⟨⟨jx, o'⟩, hp⟩ := Option.ne_none_iff_exists'.mp hsome
  obtain ⟨g1, g2, -⟩ := place_spec hp
  by_cases e : ix = jx
  · subst e
    rw [hp]; congr 2; omega
  · exact (hA ix jx o o' e (by omega) (by omega) (by omega)).elim

/-- No region goes past the last address. -/
def Fits (m : GuestMem) : Prop := ∀ ix, (regionAt m ix).vaddr.toNat + (regionAt m ix).data.size ≤ 2 ^ 64

theorem Fits.same {p g : GuestMem} (h : SameLay p g) (hp : Fits p) : Fits g := fun ix => by rw [← (h.reg ix).1, ← (h.reg ix).2.1]; exact hp ix

/-- No region ends where another one starts, or at the last address. -/
structure Solid (m : GuestMem) : Prop where
  gap : ∀ ix jx, ix ≠ jx → (regionAt m jx).data.size ≠ 0 → (regionAt m ix).vaddr.toNat + (regionAt m ix).data.size ≠ (regionAt m jx).vaddr.toNat
  low : ∀ ix, (regionAt m ix).vaddr.toNat + (regionAt m ix).data.size < 2 ^ 64

theorem Solid.same {p g : GuestMem} (h : SameLay p g) (hp : Solid p) : Solid g where
  gap ix jx e hj := by
    rw [← (h.reg jx).2.1] at hj
    rw [← (h.reg ix).1, ← (h.reg ix).2.1, ← (h.reg jx).1]
    exact hp.gap ix jx e hj
  low ix := by rw [← (h.reg ix).1, ← (h.reg ix).2.1]; exact hp.low ix

/-- **Part of a loaded word** is part of its value. -/
theorem load_part {m : GuestMem} (hA : Apart m) (hF : Fits m) {W w : MemWidth} {a d v : UInt64} (h : m.load W a = some v) (hd : d.toNat + w.bytes.toNat ≤ W.bytes.toNat) :
    m.load w (a + d) = some ((v >>> (8 * d.toNat).toUInt64) &&& top w) := by
  rw [load_place, Option.map_eq_some_iff] at h
  obtain ⟨⟨ix, o⟩, hp, rfl⟩ := h
  obtain ⟨g1, g2, g3⟩ := place_spec hp
  have hW := width_le W
  have hw := width_pos w
  have hov := hF ix
  have e : (a + d).toNat = a.toNat + d.toNat := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  rw [load_place, place_in hA (o := o + d.toNat) hw g3 (by omega) (by omega)]
  simp only [Option.map_some, Option.some.injEq]
  rw [readRegion_data, readRegion_data (regionAt m ix) W]
  apply Sym.u64_ext
  intro k hk
  have hs : ((8 * d.toNat).toUInt64).toNat = 8 * d.toNat := by
    show (UInt64.ofNat _).toNat = _
    exact UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)
  rw [and_top_bit _ _ _, Sym.u64_shr_bit _ _ (by rw [hs]; omega), hs, read_bit, read_bit]
  unfold Sym.byteBit
  by_cases hb : k < 8 * w.bytes.toNat
  · rw [show (8 * d.toNat + k) / 8 = d.toNat + k / 8 by omega, show (8 * d.toNat + k) % 8 = k % 8 by omega]
    simp only [hb, show 8 * d.toNat + k < 8 * W.bytes.toNat by omega, decide_true, Bool.true_and]
    rw [Nat.add_assoc]
  · simp [hb]

/-- What a store leaves where it stored. -/
theorem load_after_self {m m' : GuestMem} {w : MemWidth} {a v : UInt64} (hs : m.store w a v = some m') : m'.load w a = some (v &&& top w) := by
  have hl := store_lay hs
  obtain ⟨ix, o, hp, rfl⟩ := store_place hs
  obtain ⟨-, h2, h3⟩ := place_spec hp
  rw [load_place, place_same hl, hp]
  simp only [Option.map_some, Option.some.injEq]
  rw [regionAt_setAt_self h3, readRegion_data]
  have hw := width_le w
  apply Sym.u64_ext
  intro k hk
  rw [and_top_bit _ _ _, read_bit]
  unfold Sym.byteBit
  by_cases hb : k < 8 * w.bytes.toNat
  · rw [Sym.writeBytesLE_get! _ _ _ _ _ h2, ite_eq_left (by omega)]
    simp only [hb, decide_true, Bool.true_and]
    rw [show o + k / 8 - o = k / 8 by omega]
    have := Sym.bsel_bit v (k / 8) (k % 8) (by omega)
    simp only [show k % 8 < 8 by omega, decide_true, Bool.true_and, show 8 * (k / 8) + k % 8 = k by omega] at this
    rw [← this]
    unfold Sym.selByte
    generalize (v >>> (8 * (k / 8)).toUInt64) = z
    show (BitVec.setWidth 8 (z &&& 255).toBitVec).getLsbD (k % 8) = _
    rw [BitVec.getLsbD_setWidth]
    simp [show k % 8 < 8 by omega]
  · simp [hb]

end Trjitt.Decompile.Kind
