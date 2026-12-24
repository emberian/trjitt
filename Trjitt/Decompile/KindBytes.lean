-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindSlices
import Trjitt.Decompile.KindInsn

/-!
# Words side by side

A system call moves a range of bytes at once, a graph word by word. `Has`: words that are loaded one behind the other; `Stores`: words that are stored so.
Where the whole range is in one region (`place`), the words are its bytes (`Has.bytes`), and storing them is one write (`Stores.whole`).
-/

namespace Trjitt.Decompile.Kind
open Sbpf SvmSyscalls

/-- The width of some words together. -/
def total (ws : List MemWidth) : Nat := (ws.map (·.bytes.toNat)).sum

/-- Byte `i` of the words `ys`, one behind the other. -/
def byteAt : List MemWidth → List UInt64 → Nat → UInt8
  | w :: ws, y :: ys, i => if i < w.bytes.toNat then Sym.selByte y i else byteAt ws ys (i - w.bytes.toNat)
  | _, _, _ => 0

def Has (m : GuestMem) : UInt64 → List MemWidth → List UInt64 → Prop
  | _, [], [] => True
  | a, w :: ws, y :: ys => m.load w a = some y ∧ Has m (a + w.bytes) ws ys
  | _, _, _ => False

def Stores : GuestMem → UInt64 → List MemWidth → List UInt64 → GuestMem → Prop
  | m, _, [], [], q => q = m
  | m, a, w :: ws, y :: ys, q => ∃ m', m.store w a y = some m' ∧ Stores m' (a + w.bytes) ws ys q
  | _, _, _, _, _ => False

/-- Every word is somewhere. -/
def Sits (m : GuestMem) : UInt64 → List MemWidth → Prop
  | _, [] => True
  | a, w :: ws => (place m a w.bytes).isSome ∧ Sits m (a + w.bytes) ws

theorem Has.sits {m : GuestMem} : ∀ {ws : List MemWidth} {a : UInt64} {ys : List UInt64}, Has m a ws ys → Sits m a ws
  | [], _, _, _ => trivial
  | w :: ws, a, [], h => h.elim
  | w :: ws, a, y :: ys, ⟨h, g⟩ => by
    refine ⟨?_, g.sits⟩
    rw [load_place, Option.map_eq_some_iff] at h
    obtain ⟨q, hq, -⟩ := h
    rw [hq]; rfl

theorem Sits.same {m m' : GuestMem} (h : SameLay m' m) : ∀ {ws : List MemWidth} {a : UInt64}, Sits m' a ws → Sits m a ws
  | [], _, _ => trivial
  | _ :: _, _, ⟨g, k⟩ => ⟨by rw [← place_same h]; exact g, k.same h⟩

theorem Stores.lay : ∀ {ws : List MemWidth} {m q : GuestMem} {a : UInt64} {ys : List UInt64}, Stores m a ws ys q → SameLay q m
  | [], _, _, _, [], h => by cases h; exact .refl _
  | [], _, _, _, _ :: _, h => h.elim
  | _ :: _, _, _, _, [], h => h.elim
  | _ :: _, _, _, _, _ :: _, ⟨_, h, g⟩ => g.lay.trans (store_lay h)

theorem Stores.sits : ∀ {ws : List MemWidth} {m q : GuestMem} {a : UInt64} {ys : List UInt64}, Stores m a ws ys q → Sits m a ws
  | [], _, _, _, _, _ => trivial
  | _ :: _, _, _, _, [], h => h.elim
  | _ :: _, _, _, _, _ :: _, ⟨_, h, g⟩ => by
    refine ⟨?_, g.sits.same (store_lay h)⟩
    obtain ⟨ix, o, hp, -⟩ := store_place h
    rw [hp]; rfl

theorem plus_nat {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

/-- **Words side by side are in one region**, where no two regions touch. -/
theorem Sits.solid {m : GuestMem} (hA : Apart m) (hF : Fits m) (hS : Solid m) : ∀ {ws : List MemWidth} {a n : UInt64}, Sits m a ws → n.toNat = total ws → 0 < n.toNat →
    ∃ ix o, place m a n = some (ix, o)
  | [], _, n, _, hn, h0 => by simp [total] at hn; omega
  | w :: ws, a, n, ⟨h, g⟩, hn, _ => by
    obtain ⟨⟨ix, o⟩, hp⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨p1, p2, p3⟩ := place_spec hp
    have hw := width_pos w
    have hf := hF ix
    have hn' : n.toNat = w.bytes.toNat + total ws := by rw [hn]; simp [total]
    cases ws with
    | nil =>
      refine ⟨ix, o, place_in hA (by omega) p3 p1 ?_⟩
      simp [total] at hn'; omega
    | cons w' ws' =>
      have hpos : 0 < total (w' :: ws') := by have := width_pos w'; simp only [total, List.map_cons, List.sum_cons]; omega
      have hsz := n.toNat_lt
      have hk : (UInt64.ofNat (total (w' :: ws'))).toNat = total (w' :: ws') := UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)
      obtain ⟨jx, o', hq⟩ := Sits.solid hA hF hS (n := .ofNat (total (w' :: ws'))) g hk (by omega)
      obtain ⟨q1, q2, -⟩ := place_spec hq
      rw [hk] at q2
      have hfj := hF jx
      have hlow := hS.low ix
      rw [plus_nat (by omega)] at q1
      by_cases e : ix = jx
      · subst e
        exact ⟨ix, o, place_in hA (by omega) p3 p1 (by omega)⟩
      · exfalso
        by_cases hend : o + w.bytes.toNat < (regionAt m ix).data.size
        · exact hA ix jx (o + w.bytes.toNat) o' e hend (by omega) (by omega)
        · by_cases h0 : o' = 0
          · exact hS.gap ix jx e (by omega) (by omega)
          · exact hA ix jx (o + w.bytes.toNat - 1) (o' - 1) e (by omega) (by omega) (by omega)

/-! ## The bytes -/

theorem u8_ext' {x y : UInt8} (h : ∀ k, k < 8 → x.toBitVec.getLsbD k = y.toBitVec.getLsbD k) : x = y := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq h)

theorem sel_bit (v : UInt64) (i k : Nat) (hi : i < 8) (hk : k < 8) : (Sym.selByte v i).toBitVec.getLsbD k = v.toBitVec.getLsbD (8 * i + k) := by
  have := Sym.bsel_bit v i k hi
  simp only [hk, decide_true, Bool.true_and] at this
  rw [← this]
  unfold Sym.selByte
  generalize (v >>> (8 * i).toUInt64) = z
  show (BitVec.setWidth 8 (z &&& 255).toBitVec).getLsbD k = _
  rw [BitVec.getLsbD_setWidth]
  simp [hk]

/-- The bytes of a loaded word. -/
theorem word_bytes {m : GuestMem} {w : MemWidth} {a y : UInt64} {ix : RIx} {o : Nat} (h : m.load w a = some y) (hp : place m a w.bytes = some (ix, o)) {i : Nat} (hi : i < w.bytes.toNat) :
    (regionAt m ix).data.get! (o + i) = Sym.selByte y i := by
  rw [load_place, hp] at h
  simp only [Option.map_some, Option.some.injEq] at h
  subst h
  have hw := width_le w
  apply u8_ext'
  intro k hk
  rw [sel_bit _ _ _ (by omega) hk, readRegion_data, read_bit]
  unfold Sym.byteBit
  rw [show (8 * i + k) / 8 = i by omega, show (8 * i + k) % 8 = k by omega]
  simp [show 8 * i + k < 8 * w.bytes.toNat by omega]

/-- Part of a range that is in one region. -/
theorem place_part {m : GuestMem} (hA : Apart m) {a n b k : UInt64} {ix : RIx} {o d : Nat} (hp : place m a n = some (ix, o)) (hk : 0 < k.toNat) (hb : b.toNat = a.toNat + d) (hd : d + k.toNat ≤ n.toNat) :
    place m b k = some (ix, o + d) := by
  obtain ⟨p1, p2, p3⟩ := place_spec hp
  exact place_in hA hk p3 (by omega) (by omega)

theorem Has.bytes {m : GuestMem} (hA : Apart m) (hF : Fits m) : ∀ {ws : List MemWidth} {a n : UInt64} {ys : List UInt64} {ix : RIx} {o : Nat}, Has m a ws ys → n.toNat = total ws →
    place m a n = some (ix, o) → ∀ i, i < n.toNat → (regionAt m ix).data.get! (o + i) = byteAt ws ys i
  | [], _, n, _, _, _, _, hn, _, i, hi => by simp [total] at hn; omega
  | w :: ws, a, n, [], ix, o, h, _, _, _, _ => h.elim
  | w :: ws, a, n, y :: ys, ix, o, ⟨h, g⟩, hn, hp, i, hi => by
    have hw := width_pos w
    have hn' : n.toNat = w.bytes.toNat + total ws := by rw [hn]; simp [total]
    have h0 : place m a w.bytes = some (ix, o) := place_part hA hp hw (d := 0) rfl (by omega)
    unfold byteAt
    by_cases c : i < w.bytes.toNat
    · rw [ite_eq_left c]; exact word_bytes h h0 c
    · rw [ite_eq_right c]
      obtain ⟨p1, p2, -⟩ := place_spec hp
      have hf := hF ix
      have hsz := n.toNat_lt
      have hk : (UInt64.ofNat (total ws)).toNat = total ws := UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)
      -- something is left, so this is no address past the last
      have e : (a + w.bytes).toNat = a.toNat + w.bytes.toNat := plus_nat (by omega)
      have hq := place_part hA hp (b := a + w.bytes) (k := .ofNat (total ws)) (d := w.bytes.toNat) (by omega) e (by omega)
      have := Has.bytes hA hF g hk hq (i - w.bytes.toNat) (by omega)
      rw [← this]; congr 1; omega

/-- One write of `n` bytes, byte `i` of them `e i`. -/
structure Put (m : GuestMem) (ix : RIx) (o n : Nat) (e : Nat → UInt8) (q : GuestMem) : Prop where
  data : ∃ d, q = setAt m ix d ∧ d.size = (regionAt m ix).data.size ∧ ∀ j, j < d.size → d.get! j = if o ≤ j ∧ j < o + n then e (j - o) else (regionAt m ix).data.get! j

theorem bytes_ext {b c : ByteArray} (hs : b.size = c.size) (h : ∀ j, j < b.size → b.get! j = c.get! j) : b = c := by
  apply ByteArray.ext_getElem hs
  intro i h1 h2
  have := h i h1
  have e1 : b.get! i = b[i] := getElem!_pos b.data i h1
  have e2 : c.get! i = c[i] := getElem!_pos c.data i h2
  rw [← e1, ← e2, this]

/-- Such a write has one result. -/
theorem Put.one {m q q' : GuestMem} {ix : RIx} {o n : Nat} {e e' : Nat → UInt8} (h : Put m ix o n e q) (h' : Put m ix o n e' q') (he : ∀ i, i < n → e i = e' i) : q = q' := by
  obtain ⟨d, rfl, s, g⟩ := h
  obtain ⟨d', rfl, s', g'⟩ := h'
  congr 1
  refine bytes_ext (s.trans s'.symm) fun j hj => ?_
  rw [g j hj, g' j (by omega)]
  split
  · exact he _ (by omega)
  · rfl

theorem set_set (a : Array MemRegion) (i : Nat) (x y : MemRegion) : (a.set! i x).set! i y = a.set! i y := by
  simp only [Array.set!_eq_setIfInBounds]
  apply Array.ext
  · simp
  · intro j h1 h2
    by_cases e : i = j
    · subst e; simp
    · rw [Array.getElem_setIfInBounds_ne (h := e), Array.getElem_setIfInBounds_ne (h := e), Array.getElem_setIfInBounds_ne (h := e)] <;> simpa using h2

theorem set_get (a : Array MemRegion) (i : Nat) : a.set! i a[i]! = a := by
  simp only [Array.set!_eq_setIfInBounds]
  apply Array.ext
  · simp
  · intro j h1 h2
    by_cases e : i = j
    · subst e; simp only [Array.getElem_setIfInBounds_self]; exact getElem!_pos a i h2
    · rw [Array.getElem_setIfInBounds_ne (h := e)]

theorem setAt_setAt {m : GuestMem} {ix : RIx} (hi : ∀ i, ix = .ext i → i < m.extRegions.size) (d d' : ByteArray) : setAt (setAt m ix d) ix d' = setAt m ix d' := by
  cases ix with
  | flat r => cases r <;> rfl
  | ext i =>
    have h := regionAt_setAt_self hi d
    simp only [setAt, regionAt] at h ⊢
    rw [h, set_set]

theorem setAt_self (m : GuestMem) (ix : RIx) : setAt m ix (regionAt m ix).data = m := by
  cases ix with
  | flat r => cases r <;> rfl
  | ext i =>
    simp only [setAt, regionAt]
    rw [set_get]

/-- **Words stored side by side** are one write. -/
theorem Stores.whole : ∀ {ws : List MemWidth} {m q : GuestMem} {a n : UInt64} {ys : List UInt64} {ix : RIx} {o : Nat}, Apart m → Fits m → Stores m a ws ys q → n.toNat = total ws →
    place m a n = some (ix, o) → Put m ix o n.toNat (byteAt ws ys) q
  | [], m, q, a, n, [], ix, o, _, _, h, hn, hp => by
    cases h
    refine ⟨_, (setAt_self m ix).symm, rfl, fun j _ => ?_⟩
    simp only [total, List.map_nil, List.sum_nil] at hn
    rw [ite_eq_right (by omega)]
  | [], _, _, _, _, _ :: _, _, _, _, _, h, _, _ => h.elim
  | _ :: _, _, _, _, _, [], _, _, _, _, h, _, _ => h.elim
  | w :: ws, m, q, a, n, y :: ys, ix, o, hA, hF, ⟨m', h, g⟩, hn, hp => by
    have hw := width_pos w
    have hn' : n.toNat = w.bytes.toNat + total ws := by rw [hn]; simp [total]
    have h0 : place m a w.bytes = some (ix, o) := place_part hA hp hw (d := 0) rfl (by omega)
    obtain ⟨p1, p2, p3⟩ := place_spec hp
    have hl := store_lay h
    obtain ⟨jx, o', hj, rfl⟩ := store_place h
    rw [h0] at hj; cases hj
    have hs := writeBytesLE_size (regionAt m ix).data o w y
    cases ws with
    | nil =>
      cases ys with
      | cons => exact g.elim
      | nil =>
        cases g
        simp only [total, List.map_nil, List.sum_nil, Nat.add_zero] at hn'
        refine ⟨_, rfl, hs, fun j hj => ?_⟩
        rw [Sym.writeBytesLE_get! _ _ _ _ _ (by omega), hn']
        split
        · rw [byteAt, ite_eq_left (by omega)]
        · rfl
    | cons w' ws' =>
      have hpos : 0 < total (w' :: ws') := by have := width_pos w'; simp only [total, List.map_cons, List.sum_cons]; omega
      have hf := hF ix
      have hsz := n.toNat_lt
      have hk : (UInt64.ofNat (total (w' :: ws'))).toNat = total (w' :: ws') := UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)
      have e : (a + w.bytes).toNat = a.toNat + w.bytes.toNat := plus_nat (by omega)
      have hq := place_part hA hp (b := a + w.bytes) (k := .ofNat (total (w' :: ws'))) (d := w.bytes.toNat) (by omega) e (by omega)
      rw [← place_same hl] at hq
      obtain ⟨d, rfl, s, r⟩ := (Stores.whole (hA.same hl.symm) (hF.same hl.symm) g hk hq).data
      rw [regionAt_setAt_self p3] at s r
      rw [setAt_setAt p3]
      refine ⟨_, rfl, s.trans hs, fun j hj => ?_⟩
      rw [r j hj, hk]
      dsimp only
      rw [Sym.writeBytesLE_get! _ _ _ _ _ (by omega)]
      by_cases c1 : o + w.bytes.toNat ≤ j ∧ j < o + w.bytes.toNat + total (w' :: ws')
      · rw [ite_eq_left c1, ite_eq_left (by omega), byteAt, ite_eq_right (by omega)]
        congr 1; omega
      · rw [ite_eq_right c1]
        by_cases c2 : o ≤ j ∧ j < o + w.bytes.toNat
        · rw [ite_eq_left c2, ite_eq_left (by omega), byteAt, ite_eq_left (by omega)]
        · rw [ite_eq_right c2, ite_eq_right (by omega)]

/-- A store that goes through is to a region that may be written. -/
theorem store_writable {m m' : GuestMem} {w : MemWidth} {a v : UInt64} (h : m.store w a v = some m') {ix : RIx} {o : Nat} (hp : place m a w.bytes = some (ix, o)) :
    (regionAt m ix).writable = true := by
  unfold GuestMem.store at h
  unfold place at hp
  dsimp only at h
  split at h
  · rename_i o' h1
    rw [h1] at hp; cases hp
    split at h
    · assumption
    · cases h
  · rename_i h1
    rw [h1] at hp
    split at h
    · rename_i o' h2
      simp only [h2] at hp; cases hp
      split at h
      · assumption
      · cases h
    · rename_i h2
      simp only [h2] at hp
      split at h
      · rename_i o' h3
        simp only [h3] at hp; cases hp
        split at h
        · assumption
        · cases h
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
              split at hx
              · assumption
              · cases hx
          · cases h

theorem Stores.writable {m q : GuestMem} {w : MemWidth} {ws : List MemWidth} {a n : UInt64} {ys : List UInt64} {ix : RIx} {o : Nat} (hA : Apart m) (h : Stores m a (w :: ws) ys q) (hn : w.bytes.toNat ≤ n.toNat)
    (hp : place m a n = some (ix, o)) : (regionAt m ix).writable = true := by
  cases ys with
  | nil => exact h.elim
  | cons y ys =>
    obtain ⟨m', h, -⟩ := h
    exact store_writable h (place_part hA hp (width_pos w) (d := 0) rfl (by omega))

/-! ## What such a call does -/

/-- A comparison of bytes that are all the same gives zero. -/
theorem compare_same {b b' : ByteArray} : ∀ (n o o' : Nat), (∀ i, i < n → b.get! (o + i) = b'.get! (o' + i)) → compareBytesDiffAt.go b b' o o' n = 0
  | 0, _, _, _ => rfl
  | n + 1, o, o', h => by
    unfold compareBytesDiffAt.go
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    dsimp only
    rw [h0, ite_eq_right (by simp)]
    exact compare_same n (o + 1) (o' + 1) fun i hi => by have := h (i + 1) (by omega); rwa [show o + (i + 1) = o + 1 + i by omega, show o' + (i + 1) = o' + 1 + i by omega] at this

/-- Where the first bytes that differ are `k` bytes in, a comparison gives their difference. -/
theorem compare_first {b b' : ByteArray} : ∀ (k n o o' : Nat), k < n → (∀ i, i < k → b.get! (o + i) = b'.get! (o' + i)) → b.get! (o + k) ≠ b'.get! (o' + k) →
    compareBytesDiffAt.go b b' o o' n = Int32.ofUInt32 ((b.get! (o + k)).toUInt32 - (b'.get! (o' + k)).toUInt32)
  | _, 0, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | 0, n + 1, o, o', _, _, hd => by
    unfold compareBytesDiffAt.go
    simp only [Nat.add_zero] at hd ⊢
    rw [ite_eq_left (by simpa using hd)]
  | k + 1, n + 1, o, o', hk, he, hd => by
    unfold compareBytesDiffAt.go
    have h0 := he 0 (by omega)
    simp only [Nat.add_zero] at h0
    dsimp only
    rw [h0, ite_eq_right (by simp)]
    rw [compare_first k n (o + 1) (o' + 1) (by omega) (fun i hi => by have := he (i + 1) (by omega); rwa [show o + (i + 1) = o + 1 + i by omega, show o' + (i + 1) = o' + 1 + i by omega] at this)
      (by rwa [show o + 1 + k = o + (k + 1) by omega, show o' + 1 + k = o' + (k + 1) by omega])]
    rw [show o + 1 + k = o + (k + 1) by omega, show o' + 1 + k = o' + (k + 1) by omega]

/-- **What a call that moves or compares bytes does** when nothing is wrong: `m` is the memory behind it. A comparison stores what it found, in 32 bits (`d` has them): zero,
or the difference of the first two bytes that differ; at an aligned address of a region whose start on the host is known to be aligned. -/
def Moved (f : MemFn) (p : VmState) (m : GuestMem) : Prop :=
  let n := p.regs[3]!
  match f with
  | .set => ∃ ix o, place p.mem p.regs[1]! n = some (ix, o) ∧ ix ≠ .flat .rodata ∧ (regionAt p.mem ix).writable = true ∧ Put p.mem ix o n.toNat (fun _ => p.regs[2]!.toUInt8) m
  | .copy | .move => ∃ ix o jx o', place p.mem p.regs[1]! n = some (ix, o) ∧ ix ≠ .flat .rodata ∧ (regionAt p.mem ix).writable = true ∧ place p.mem p.regs[2]! n = some (jx, o') ∧
      (f = .copy → p.regs[1]!.toNat + n.toNat ≤ p.regs[2]!.toNat ∨ p.regs[2]!.toNat + n.toNat ≤ p.regs[1]!.toNat) ∧
      Put p.mem ix o n.toNat (fun i => (regionAt p.mem jx).data.get! (o' + i)) m
  | .compare => ∃ ix o jx o' d, place p.mem p.regs[1]! n = some (ix, o) ∧ place p.mem p.regs[2]! n = some (jx, o') ∧
      UInt64.toUInt32 d = (compareBytesDiffAt (regionAt p.mem ix).data o (regionAt p.mem jx).data o' n.toNat).toUInt32 ∧
      p.regs[4]!.toNat % 4 = 0 ∧ (∃ r o, (r = .stack ∨ r = .heap) ∧ place p.mem p.regs[4]! 4 = some (.flat r, o) ∧ (regionAt p.mem (.flat r)).vaddr.toNat % 4 = 0) ∧
      p.mem.store .b4 p.regs[4]! d = some m

/-! ## A store that was left out, made up for -/

theorem pay_same (σ : KSt) (w : MemWidth) (a : Vl) : (σ.pay w a).n = σ.n ∧ (σ.pay w a).units = σ.units := by unfold KSt.pay; split <;> exact ⟨rfl, rfl⟩

/-- The graph stores what the program's memory has there already. -/
theorem KRel.pay {L : Lims} {σ : KSt} {ρ : Vals} {m m' : GuestMem} {p : VmState} (hr : KRel L σ ρ m p) {w : MemWidth} {a x : Vl} (ho : σ.owes L w a x = true)
    (hs : m.store w (a.ev ρ) (x.ev ρ) = some m') : KRel L (σ.pay w a) ρ m' p := by
  unfold KSt.owes at ho
  rw [Bool.and_eq_true, beq_iff_eq] at ho
  obtain ⟨ho, hf⟩ := ho
  cases a with
  | v i c => cases ho
  | k c =>
  obtain ⟨-, hl⟩ := find_sound hr.cells hf
  change p.mem.load w c = some (x.ev ρ) at hl
  change m.store w c (x.ev ρ) = some m' at hs
  have hself := load_after_self hs
  rw [and_top_of_le (load_le hl)] at hself
  have hrest : MemRel (fun y => c.toNat ≤ y ∧ y < c.toNat + w.bytes.toNat) m' m := (MemRel.refl _ m).store_left hs fun i hi => ⟨by omega, by omega⟩
  have hlay : SameLay p.mem m' := hr.mem.lay.trans (store_lay hs).symm
  refine { hr with mem := ⟨hlay, fun ix i hi hn => ?_⟩, own := fun y hy => hr.own y (in_cut hy).1 }
  by_cases hin : c.toNat ≤ (regionAt p.mem ix).vaddr.toNat + i ∧ (regionAt p.mem ix).vaddr.toNat + i < c.toNat + w.bytes.toNat
  · have hl' := hl
    rw [load_place, Option.map_eq_some_iff] at hl'
    obtain ⟨⟨jx, o⟩, hp, -⟩ := hl'
    obtain ⟨g1, g2, -⟩ := place_spec hp
    have hix : ix = jx := Classical.byContradiction fun hne =>
      hr.world.apart ix jx i ((regionAt p.mem ix).vaddr.toNat + i - (regionAt p.mem jx).vaddr.toNat) hne hi (by omega) (by omega)
    subst hix
    have e1 := word_bytes hl hp (i := i - o) (by omega)
    have e2 := word_bytes hself (by rw [← place_same hlay]; exact hp) (i := i - o) (by omega)
    rw [show o + (i - o) = i by omega] at e1 e2
    rw [e1, e2]
  · have e := hr.mem.lay.reg ix
    have e' := hlay.reg ix
    rw [hrest.byte ix i (by rw [← e'.2.1]; exact hi) (by rw [← e'.1]; exact hin)]
    exact hr.mem.byte ix i hi fun hst => hn (cut_in hst (by omega))

end Trjitt.Decompile.Kind
