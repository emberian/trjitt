-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindStep
import Trjitt.Decompile.KindCode

/-!
# What the journal is worth

`Takes L m₀ ps m`: the pairs `ps` (an address, and the eight bytes that were there) take the accounts in the memory `m` back to what they were in
`m₀`, when they are put back from the last to the first. Nothing is said of the stack and the heap. `push`: a pair more, with what is at its
address now. `change`: bytes that a pair covers may change. `pop`: the last pair is put back.

`Jnl` says that the pairs lie in the journal.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

/-- The pair covers the address `x`. -/
def On (p : UInt64 × UInt64) (x : Nat) : Prop := p.1.toNat ≤ x ∧ x < p.1.toNat + 8

structure Takes (L : Lims) (m₀ : GuestMem) (ps : List (UInt64 × UInt64)) (m : GuestMem) : Prop where
  lay : SameLay m m₀
  /-- What is read-only never changed. -/
  fixed : ∀ ix, (regionAt m ix).writable = false → (regionAt m ix).data = (regionAt m₀ ix).data
  same : ∀ ix i, i < (regionAt m ix).data.size → ¬ OwnAddr L ((regionAt m ix).vaddr.toNat + i) → (∀ p ∈ ps, ¬ On p ((regionAt m ix).vaddr.toNat + i)) →
    (regionAt m ix).data.get! i = (regionAt m₀ ix).data.get! i
  /-- The first pair that covers a byte has what it was. -/
  olds : ∀ ix i, i < (regionAt m ix).data.size → ¬ OwnAddr L ((regionAt m ix).vaddr.toNat + i) → ∀ l p r, ps = l ++ p :: r → On p ((regionAt m ix).vaddr.toNat + i) →
    (∀ q ∈ l, ¬ On q ((regionAt m ix).vaddr.toNat + i)) → Sym.selByte p.2 ((regionAt m ix).vaddr.toNat + i - p.1.toNat) = (regionAt m₀ ix).data.get! i
  /-- A pair lies in one region; if that is read-only the pair has what it is. -/
  spot : ∀ p ∈ ps, ∃ ix o, place m p.1 8 = some (ix, o) ∧ ((regionAt m ix).writable = false → m₀.load .b8 p.1 = some p.2)

theorem Takes.refl (L : Lims) (m : GuestMem) : Takes L m [] m :=
  ⟨.refl m, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ l p r h => by cases l <;> simp at h, fun p hp => nomatch hp⟩

/-- The bytes of a loaded word. -/
theorem load_bytes {m : GuestMem} {a v : UInt64} (h : m.load .b8 a = some v) {ix : RIx} {o : Nat} (hp : place m a 8 = some (ix, o)) :
    ∀ i, i < 8 → (regionAt m ix).data.get! (o + i) = Sym.selByte v i := by
  intro i hi
  rw [load_place, show (MemWidth.b8.bytes) = 8 from rfl, hp] at h
  simp only [Option.map_some, Option.some.injEq] at h
  subst h
  rw [readRegion_data]
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have := Sym.bsel_bit (readRegionBytes ⟨0, (regionAt m ix).data, false⟩ .b8 o) i k hi
  rw [read_bit] at this
  unfold Sym.byteBit at this
  have e8 : (MemWidth.b8.bytes).toNat = 8 := rfl
  rw [e8, show (8 * i + k) / 8 = i by omega, show (8 * i + k) % 8 = k by omega] at this
  simp only [show 8 * i + k < 8 * 8 by omega, hk, decide_true, Bool.true_and] at this
  rw [← this]
  unfold Sym.selByte
  generalize (readRegionBytes ⟨0, (regionAt m ix).data, false⟩ .b8 o >>> (8 * i).toUInt64) = z
  show _ = (BitVec.setWidth 8 (z &&& 255).toBitVec).getLsbD k
  rw [BitVec.getLsbD_setWidth]
  simp [hk]

section
variable {L : Lims} {m₀ m m' : GuestMem} {ps : List (UInt64 × UInt64)}

/-- Two regions do not share an address: the byte at `x` is in one place. -/
theorem Apart.one (hA : Apart m) {ix jx : RIx} {i j : Nat} (hi : i < (regionAt m ix).data.size) (hj : j < (regionAt m jx).data.size)
    (h : (regionAt m ix).vaddr.toNat + i = (regionAt m jx).vaddr.toNat + j) : ix = jx ∧ i = j := by
  by_cases e : ix = jx
  · subst e; exact ⟨rfl, by omega⟩
  · exact (hA ix jx i j e hi hj h).elim

/-- Bytes that a pair covers may change, and the stack and the heap. -/
theorem Takes.change (h : Takes L m₀ ps m) {W : Nat → Prop} (hm : MemRel W m' m) (hW : ∀ x, W x → OwnAddr L x ∨ ∃ p ∈ ps, On p x)
    (hf : ∀ ix, (regionAt m ix).writable = false → (regionAt m' ix).data = (regionAt m ix).data) : Takes L m₀ ps m' := by
  have hv := fun ix => (hm.lay.reg ix).1
  have hs := fun ix => (hm.lay.reg ix).2.1
  have hw := fun ix => (hm.lay.reg ix).2.2
  refine ⟨hm.lay.trans h.lay, fun ix hx => ?_, fun ix i hi ho hp => ?_, fun ix i hi ho => ?_, fun p hp => ?_⟩
  · rw [hw] at hx; exact (hf ix hx).trans (h.fixed ix hx)
  · rw [hm.byte ix i hi fun hx => (hW _ hx).elim ho fun ⟨p, h1, h2⟩ => hp p h1 h2]
    rw [hs] at hi; rw [hv] at ho hp
    exact h.same ix i hi ho hp
  · rw [hs] at hi; rw [hv] at ho ⊢
    exact h.olds ix i hi ho
  · obtain ⟨ix, o, h1, h2⟩ := h.spot p hp
    exact ⟨ix, o, by rw [place_same hm.lay]; exact h1, by rw [hw]; exact h2⟩

/-- A pair more: an address and what is there. -/
theorem Takes.push (h : Takes L m₀ ps m) (hA : Apart m) {a v : UInt64} (hl : m.load .b8 a = some v) : Takes L m₀ (ps ++ [(a, v)]) m := by
  have hp : ∃ q, place m a 8 = some q := by
    have h' := hl
    rw [load_place, Option.map_eq_some_iff] at h'
    obtain ⟨q, hq, -⟩ := h'
    exact ⟨q, hq⟩
  obtain ⟨⟨jx, o⟩, hp⟩ := hp
  obtain ⟨g1, g2, -⟩ := place_spec hp
  have e8 : (8 : UInt64).toNat = 8 := rfl
  refine ⟨h.lay, h.fixed, fun ix i hi ho hq => h.same ix i hi ho fun p hp => hq p (List.mem_append_left _ hp), fun ix i hi ho l p r e hon hbe => ?_, fun p hq => ?_⟩
  · rcases List.append_eq_append_iff.mp e with ⟨l', rfl, e2⟩ | ⟨r', rfl, e2⟩
    · -- the new pair
      cases l' with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at e2
        obtain ⟨rfl, -⟩ := e2
        rw [List.append_nil] at hbe
        obtain ⟨h1, h2⟩ := hon
        dsimp only at h1 h2 ⊢
        obtain ⟨rfl, hio⟩ := hA.one (ix := ix) (jx := jx) (i := i) (j := (regionAt m ix).vaddr.toNat + i - (regionAt m jx).vaddr.toNat) hi (by omega) (by omega)
        have := load_bytes hl hp (i - o) (by omega)
        rw [show o + (i - o) = i by omega] at this
        rw [show (regionAt m ix).vaddr.toNat + i - a.toNat = i - o by omega, ← this]
        exact h.same ix i hi ho hbe
      | cons q l' =>
        simp only [List.cons_append, List.cons.injEq] at e2
        have := e2.2
        cases l' <;> simp at this
    · cases r' with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at e2
        obtain ⟨rfl, -⟩ := e2
        rw [List.append_nil] at e
        obtain ⟨h1, h2⟩ := hon
        dsimp only at h1 h2 ⊢
        obtain ⟨rfl, hio⟩ := hA.one (ix := ix) (jx := jx) (i := i) (j := (regionAt m ix).vaddr.toNat + i - (regionAt m jx).vaddr.toNat) hi (by omega) (by omega)
        have := load_bytes hl hp (i - o) (by omega)
        rw [show o + (i - o) = i by omega] at this
        rw [show (regionAt m ix).vaddr.toNat + i - a.toNat = i - o by omega, ← this]
        exact h.same ix i hi ho fun p hp => hbe p (by simpa using hp)
      | cons q r' =>
        simp only [List.cons_append, List.cons.injEq] at e2
        obtain ⟨rfl, -⟩ := e2
        exact h.olds ix i hi ho l p r' rfl hon hbe
  · rcases List.mem_append.mp hq with hq | hq
    · exact h.spot p hq
    · simp only [List.mem_singleton] at hq; subst hq
      refine ⟨jx, o, hp, fun hw => ?_⟩
      have e := h.fixed jx hw
      rw [load_place, show (MemWidth.b8.bytes) = 8 from rfl, hp] at hl
      rw [load_place, ← place_same h.lay, show (MemWidth.b8.bytes) = 8 from rfl, hp]
      simp only [Option.map_some] at hl ⊢
      rw [readRegion_data, ← e, ← readRegion_data]; exact hl

/-- **The last pair is put back.** -/
theorem Takes.pop {a v : UInt64} (h : Takes L m₀ (ps ++ [(a, v)]) m) (hA : Apart m) (hs : m.store .b8 a v = some m') : Takes L m₀ ps m' := by
  have hl := store_lay hs
  have hv := fun ix => (hl.reg ix).1
  have hz := fun ix => (hl.reg ix).2.1
  have hw := fun ix => (hl.reg ix).2.2
  have e8 : (MemWidth.b8.bytes).toNat = 8 := rfl
  have e8' : (8 : UInt64).toNat = 8 := rfl
  obtain ⟨jx, o, hp, -⟩ := h.spot (a, v) (by simp)
  obtain ⟨g1, g2, -⟩ := place_spec hp
  dsimp only at hp g1
  have hM : MemRel (On (a, v)) m' m := (MemRel.refl _ m).store_left hs fun i hi => ⟨by dsimp only; omega, by dsimp only; omega⟩
  refine ⟨hl.trans h.lay, fun ix hx => ?_, fun ix i hi ho hq => ?_, fun ix i hi ho l p r e => ?_, fun p hq => ?_⟩
  · rw [hw] at hx; exact (store_fixed hs hx).trans (h.fixed ix hx)
  · have hi' := hi; have ho' := ho; have hq' := hq
    rw [hz] at hi'; rw [hv] at ho' hq'
    by_cases hc : On (a, v) ((regionAt m ix).vaddr.toNat + i)
    · rw [← h.olds ix i hi' ho' ps (a, v) [] rfl hc hq']
      have h1 := hc.1; have h2 := hc.2
      dsimp only at h1 h2 ⊢
      obtain ⟨rfl, hio⟩ := hA.one (ix := ix) (jx := jx) (i := i) (j := (regionAt m ix).vaddr.toNat + i - (regionAt m jx).vaddr.toNat) hi' (by omega) (by omega)
      have hl8 := load_after_self hs
      rw [and_top_of_le (by rw [UInt64.le_iff_toNat_le]; exact Nat.le_of_lt_succ (UInt64.toNat_lt _))] at hl8
      have := load_bytes hl8 (by rw [place_same hl]; exact hp) (i - o) (by omega)
      rw [show o + (i - o) = i by omega] at this
      rw [this, show (regionAt m ix).vaddr.toNat + i - a.toNat = i - o by omega]
    · rw [hM.byte ix i hi (by rw [hv]; exact hc)]
      refine h.same ix i hi' ho' fun p hp => ?_
      rcases List.mem_append.mp hp with hp | hp
      · exact hq' p hp
      · simp only [List.mem_singleton] at hp; subst hp; exact hc
  · rw [hz] at hi; rw [hv] at ho ⊢
    exact h.olds ix i hi ho l p (r ++ [(a, v)]) (by rw [e]; simp)
  · obtain ⟨ix, o, h1, h2⟩ := h.spot p (List.mem_append_left _ hq)
    exact ⟨ix, o, by rw [place_same hl]; exact h1, by rw [hw]; exact h2⟩

/-- A word that is what the last pair says need not be written. -/
theorem Takes.skip {a v : UInt64} (h : Takes L m₀ (ps ++ [(a, v)]) m) (hA : Apart m) (hl : m.load .b8 a = some v) : Takes L m₀ ps m := by
  obtain ⟨jx, o, hp, -⟩ := h.spot (a, v) (by simp)
  obtain ⟨g1, g2, -⟩ := place_spec hp
  have e8 : (8 : UInt64).toNat = 8 := rfl
  dsimp only at hp g1
  refine ⟨h.lay, h.fixed, fun ix i hi ho hq => ?_, fun ix i hi ho l p r e => ?_, fun p hq => h.spot p (List.mem_append_left _ hq)⟩
  · by_cases hc : On (a, v) ((regionAt m ix).vaddr.toNat + i)
    · rw [← h.olds ix i hi ho ps (a, v) [] rfl hc hq]
      have h1 := hc.1; have h2 := hc.2
      dsimp only at h1 h2 ⊢
      obtain ⟨rfl, hio⟩ := hA.one (ix := ix) (jx := jx) (i := i) (j := (regionAt m ix).vaddr.toNat + i - (regionAt m jx).vaddr.toNat) hi (by omega) (by omega)
      have := load_bytes hl hp (i - o) (by omega)
      rw [show o + (i - o) = i by omega] at this
      rw [this, show (regionAt m ix).vaddr.toNat + i - a.toNat = i - o by omega]
    · refine h.same ix i hi ho fun p hp => ?_
      rcases List.mem_append.mp hp with hp | hp
      · exact hq p hp
      · simp only [List.mem_singleton] at hp; subst hp; exact hc
  · exact h.olds ix i hi ho l p (r ++ [(a, v)]) (by rw [e]; simp)

/-- With no pair left, only the stack and the heap may differ. -/
theorem Takes.done (h : Takes L m₀ [] m) : MemRel (OwnAddr L) m m₀ :=
  ⟨h.lay, fun ix i hi ho => h.same ix i hi ho fun _ hp => nomatch hp⟩

/-- A pair whose word can not be written has what is there. -/
theorem Takes.stuck {a v : UInt64} (h : Takes L m₀ (ps ++ [(a, v)]) m) (hro : m.rodata.writable = false) : (∃ m', m.store .b8 a v = some m') ∨ m.load .b8 a = some v := by
  obtain ⟨jx, o, hp, hr⟩ := h.spot (a, v) (by simp)
  cases hw : (regionAt m jx).writable with
  | true => exact .inl (store_at hro hp hw)
  | false =>
    refine .inr ?_
    have h0 := hr hw
    have e := h.fixed jx hw
    rw [load_place, ← place_same h.lay, show (MemWidth.b8.bytes) = 8 from rfl, hp] at h0
    rw [load_place, show (MemWidth.b8.bytes) = 8 from rfl, hp]
    simp only [Option.map_some] at h0 ⊢
    rw [readRegion_data, e, ← readRegion_data]; exact h0

/-! ## The pairs in memory -/

/-- The address of word `i` of the journal. -/
def Lay.at (Y : Lay) (i : Nat) : UInt64 := Y.jnl + (8 * i).toUInt64

theorem Lay.at_spec {Y : Lay} (hY : Y.wf L = true) {i : Nat} (hi : i < 2 * Y.pairs) : (Y.at i).toNat = Y.jnl.toNat + 8 * i ∧ L.own (Y.at i).toNat 8 = true := by
  unfold Lay.wf at hY
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hY
  obtain ⟨⟨⟨-, h1⟩, -, h3⟩, -⟩ := hY
  unfold Lay.jEnd at h3
  have e : (Y.at i).toNat = Y.jnl.toNat + 8 * i := by
    have hs : ((8 * i).toUInt64).toNat = 8 * i := by
      show (UInt64.ofNat _).toNat = _
      exact UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)
    rw [Lay.at, UInt64.toNat_add, hs]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨e, Lims.own_sub h1 (by omega) (by omega)⟩

theorem Lay.wf_end {Y : Lay} (hY : Y.wf L = true) : Y.jEnd < 2 ^ 64 := by
  unfold Lay.wf at hY
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hY
  exact hY.1.2.2

theorem Lay.mine {Y : Lay} (hY : Y.wf L = true) {x : Nat} (h1 : Y.jnl.toNat ≤ x) (h2 : x < Y.jEnd) : OwnAddr L x := by
  unfold Lay.wf at hY
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hY
  exact Lims.own_addr hY.1.1.2 h1 h2

/-- The journal holds the pairs `es`, and behind them nothing. A pair whose address is zero says nothing. -/
structure Jnl (L : Lims) (Y : Lay) (m₀ : GuestMem) (es : List (UInt64 × UInt64)) (m : GuestMem) : Prop where
  room : es.length ≤ Y.pairs
  held : ∀ j e, es[j]? = some e → m.load .b8 (Y.at (2 * j)) = some e.1 ∧ m.load .b8 (Y.at (2 * j + 1)) = some e.2
  free : ∀ j, es.length ≤ j → j < Y.pairs → m.load .b8 (Y.at (2 * j)) = some 0
  /-- No pair is about the journal. -/
  away : ∀ e ∈ es, e.1 ≠ 0 → e.1.toNat + 8 ≤ Y.jnl.toNat ∨ Y.jEnd ≤ e.1.toNat
  takes : Takes L m₀ (es.filter (·.1 != 0)) m

variable {Y : Lay} {es : List (UInt64 × UInt64)}

theorem Jnl.lt (h : Jnl L Y m₀ es m) {j : Nat} {e : UInt64 × UInt64} (he : es[j]? = some e) : j < Y.pairs := by
  have := (List.getElem?_eq_some_iff.mp he).1
  have := h.room
  omega

/-- Memory changes outside the journal, where a pair covers it or it is the code's own. -/
theorem Jnl.change (h : Jnl L Y m₀ es m) (hY : Y.wf L = true) {W : Nat → Prop} (hm : MemRel W m' m)
    (hW : ∀ x, W x → (x < Y.jnl.toNat ∨ Y.jEnd ≤ x) ∧ (OwnAddr L x ∨ ∃ e ∈ es, e.1 ≠ 0 ∧ On e x))
    (hf : ∀ ix, (regionAt m ix).writable = false → (regionAt m' ix).data = (regionAt m ix).data) : Jnl L Y m₀ es m' := by
  have look : ∀ i, i < 2 * Y.pairs → m'.load .b8 (Y.at i) = m.load .b8 (Y.at i) := by
    intro i hi
    refine hm.load .b8 _ fun j hj hw => ?_
    have := (hW _ hw).1
    have := (Lay.at_spec hY hi).1
    have e8 : (MemWidth.b8.bytes).toNat = 8 := rfl
    unfold Lay.jEnd at *
    omega
  refine ⟨h.room, fun j e he => ?_, fun j h1 h2 => ?_, h.away, h.takes.change hm (fun x hx => ?_) hf⟩
  · have := h.lt he
    rw [look _ (by omega), look _ (by omega)]; exact h.held j e he
  · rw [look _ (by omega)]; exact h.free j h1 h2
  · refine (hW x hx).2.imp_right fun ⟨e, h1, h2, h3⟩ => ⟨e, List.mem_filter.mpr ⟨h1, by simpa using h2⟩, h3⟩

theorem store_rel {w : MemWidth} {a v : UInt64} (hs : m.store w a v = some m') : MemRel (fun x => a.toNat ≤ x ∧ x < a.toNat + w.bytes.toNat) m' m :=
  (MemRel.refl _ m).store_left hs fun i hi => ⟨by omega, by omega⟩

/-- The second word of the next pair. -/
theorem Jnl.half (h : Jnl L Y m₀ es m) (hY : Y.wf L = true) (hk : es.length < Y.pairs) {v : UInt64} (hs : m.store .b8 (Y.at (2 * es.length + 1)) v = some m') : Jnl L Y m₀ es m' := by
  have e8 : (MemWidth.b8.bytes).toNat = 8 := rfl
  have ha := (Lay.at_spec hY (i := 2 * es.length + 1) (by omega)).1
  have look : ∀ i, i < 2 * Y.pairs → i ≠ 2 * es.length + 1 → m'.load .b8 (Y.at i) = m.load .b8 (Y.at i) := by
    intro i hi hne
    have := (Lay.at_spec hY hi).1
    exact load_after_apart hs (by omega)
  refine ⟨h.room, fun j e he => ?_, fun j h1 h2 => ?_, h.away, h.takes.change (store_rel hs) (fun x hx => .inl (Lay.mine hY (by omega) (by unfold Lay.jEnd; omega))) fun ix hx => store_fixed hs hx⟩
  · have hlt := (List.getElem?_eq_some_iff.mp he).1
    rw [look _ (by omega) (by omega), look _ (by omega) (by omega)]; exact h.held j e he
  · rw [look _ (by omega) (by omega)]; exact h.free j h1 h2

/-- The first word: from now on the pair counts. -/
theorem Jnl.full (h : Jnl L Y m₀ es m) (hY : Y.wf L = true) (hA : Apart m) (hk : es.length < Y.pairs) {a v : UInt64} (h0 : a ≠ 0) (haw : a.toNat + 8 ≤ Y.jnl.toNat ∨ Y.jEnd ≤ a.toNat)
    (hv : m.load .b8 (Y.at (2 * es.length + 1)) = some v) (hl : m.load .b8 a = some v) (hs : m.store .b8 (Y.at (2 * es.length)) a = some m') : Jnl L Y m₀ (es ++ [(a, v)]) m' := by
  have e8 : (MemWidth.b8.bytes).toNat = 8 := rfl
  have ha := (Lay.at_spec hY (i := 2 * es.length) (by omega)).1
  have look : ∀ i, i < 2 * Y.pairs → i ≠ 2 * es.length → m'.load .b8 (Y.at i) = m.load .b8 (Y.at i) := by
    intro i hi hne
    have := (Lay.at_spec hY hi).1
    exact load_after_apart hs (by omega)
  refine ⟨by simp; omega, fun j e he => ?_, fun j h1 h2 => ?_, fun e he => ?_, ?_⟩
  · rw [List.getElem?_append] at he
    split at he
    · rename_i hlt
      rw [look _ (by omega) (by omega), look _ (by omega) (by omega)]; exact h.held j e he
    · rename_i hge
      have : j = es.length := by
        have := (List.getElem?_eq_some_iff.mp he).1
        simp at this; omega
      subst this
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at he
      subst he
      refine ⟨?_, by rw [look _ (by omega) (by omega)]; exact hv⟩
      have := load_after_self hs
      rwa [and_top_of_le (by rw [UInt64.le_iff_toNat_le]; exact Nat.le_of_lt_succ (UInt64.toNat_lt _))] at this
  · simp only [List.length_append, List.length_singleton] at h1
    rw [look _ (by omega) (by omega)]; exact h.free j (by omega) h2
  · rcases List.mem_append.mp he with he | he
    · exact h.away e he
    · simp only [List.mem_singleton] at he; subst he; exact fun _ => haw
  · rw [List.filter_append, show [(a, v)].filter (fun e => e.1 != 0) = [(a, v)] by simp [h0]]
    exact (h.takes.push hA hl).change (store_rel hs) (fun x hx => .inl (Lay.mine hY (by omega) (by unfold Lay.jEnd; omega))) fun ix hx => store_fixed hs hx

/-- Pairs that were left out count as pairs that say nothing. -/
theorem Jnl.pad (h : Jnl L Y m₀ es m) (hY : Y.wf L = true) (hW : World L m) : ∀ (n : Nat), es.length + n ≤ Y.pairs → ∃ es', es'.length = es.length + n ∧ Jnl L Y m₀ es' m ∧ ∀ e ∈ es, e ∈ es'
  | 0, _ => ⟨es, rfl, h, fun _ h => h⟩
  | n + 1, hn => by
    obtain ⟨es', h1, h2, h3⟩ := Jnl.pad h hY hW n (by omega)
    have hown := (Lay.at_spec hY (i := 2 * es'.length + 1) (by omega)).2
    obtain ⟨q, hq⟩ := writable_own (v := 0) (w := .b8) hW hown
    obtain ⟨ix, o, hp, -⟩ := store_place hq
    have hv : ∃ v, m.load .b8 (Y.at (2 * es'.length + 1)) = some v := ⟨_, by rw [load_place, hp]; rfl⟩
    obtain ⟨v, hv⟩ := hv
    refine ⟨es' ++ [(0, v)], by simp; omega, ⟨by simp; omega, fun j e he => ?_, fun j g1 g2 => ?_, fun e he => ?_, ?_⟩, fun e he => List.mem_append_left _ (h3 e he)⟩
    · rw [List.getElem?_append] at he
      split at he
      · exact h2.held j e he
      · rename_i hge
        have : j = es'.length := by
          have := (List.getElem?_eq_some_iff.mp he).1
          simp at this; omega
        subst this
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at he
        subst he
        exact ⟨h2.free _ (Nat.le_refl _) (by omega), hv⟩
    · simp only [List.length_append, List.length_singleton] at g1
      exact h2.free j (by omega) g2
    · rcases List.mem_append.mp he with he | he
      · exact h2.away e he
      · simp only [List.mem_singleton] at he; subst he; exact fun h => absurd rfl h
    · rw [List.filter_append, show [((0 : UInt64), v)].filter (fun e => e.1 != 0) = [] by simp, List.append_nil]; exact h2.takes

theorem Jnl.empty (hY : Y.wf L = true) (hW : World L m) (hz : ∀ a, Y.jnl.toNat ≤ a → a < Y.jEnd → ZeroAt m a) : Jnl L Y m [] m := by
  refine ⟨Nat.zero_le _, fun j e h => by simp at h, fun j _ hj => ?_, fun e h => (nomatch h), .refl L m⟩
  obtain ⟨g1, g2⟩ := Lay.at_spec hY (i := 2 * j) (by omega)
  exact load_blank (w := .b8) hW g2 fun i hi => hz _ (by omega) (by have : (MemWidth.b8.bytes).toNat = 8 := rfl; unfold Lay.jEnd; omega)

end
end Trjitt.Decompile.Kind
