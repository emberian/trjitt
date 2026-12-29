import Trjitt.Ir.QuickFrontModel
import Trjitt.ArenaSlabs

/-! # The two tables of a host in one -/
namespace Trjitt.Ir.QuickFront.Calls
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor

/-! ## A mask of ones -/

private theorem spread {m x : Nat} {s : Nat} (h : ∀ i, x.testBit i = true ↔ ∃ t < s, m.testBit (i + t) = true) :
    ∀ i, (x ||| (x >>> s)).testBit i = true ↔ ∃ t < s + s, m.testBit (i + t) = true := fun i => by
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true, h, h]
  constructor
  · rintro (⟨t, h1, h2⟩ | ⟨t, h1, h2⟩)
    · exact ⟨t, by omega, h2⟩
    · exact ⟨s + t, by omega, by rw [← h2]; congr 1; omega⟩
  · rintro ⟨t, h1, h2⟩
    by_cases ht : t < s
    · exact .inl ⟨t, ht, h2⟩
    · exact .inr ⟨t - s, by omega, by rw [← h2]; congr 1; omega⟩

theorem maskOver_spec (m : UInt32) (h0 : m ≠ 0) (h : m.toNat < 2 ^ 26) : ∃ k, k ≤ 26 ∧ (maskOver m).toNat = 2 ^ k - 1 ∧ m.toNat < 2 ^ k := by
  have h0 : m.toNat ≠ 0 := fun e => h0 (UInt32.toNat_inj.mp e)
  have step : ∀ (x k : UInt32), k.toNat < 32 → (x ||| (x >>> k)).toNat = x.toNat ||| (x.toNat >>> k.toNat) := fun x k hk => by
    rw [UInt32.toNat_or, UInt32.toNat_shiftRight, Nat.mod_eq_of_lt hk]
  have e : (maskOver m).toNat = (let a := m.toNat ||| (m.toNat >>> 1); let a := a ||| (a >>> 2); let a := a ||| (a >>> 4); let a := a ||| (a >>> 8); a ||| (a >>> 16)) := by
    unfold maskOver
    dsimp only
    have a1 := step m 1 (by decide)
    generalize m ||| (m >>> 1) = y at a1 ⊢
    have a2 := step y 2 (by decide)
    generalize y ||| (y >>> 2) = z at a2 ⊢
    have a3 := step z 4 (by decide)
    generalize z ||| (z >>> 4) = u at a3 ⊢
    have a4 := step u 8 (by decide)
    generalize u ||| (u >>> 8) = v at a4 ⊢
    have a5 := step v 16 (by decide)
    rw [show (1 : UInt32).toNat = 1 from rfl] at a1
    rw [show (2 : UInt32).toNat = 2 from rfl] at a2
    rw [show (4 : UInt32).toNat = 4 from rfl] at a3
    rw [show (8 : UInt32).toNat = 8 from rfl] at a4
    rw [show (16 : UInt32).toNat = 16 from rfl] at a5
    exact a5.trans (by rw [a4, a3, a2, a1])
  have b0 : ∀ i, m.toNat.testBit i = true ↔ ∃ t < 1, m.toNat.testBit (i + t) = true := fun i =>
    ⟨fun h => ⟨0, by decide, h⟩, fun ⟨t, h1, h2⟩ => by obtain rfl : t = 0 := by omega
                                                       exact h2⟩
  have b := spread (spread (spread (spread (spread b0))))
  refine ⟨m.toNat.log2 + 1, ?_, ?_, Nat.lt_log2_self⟩
  · have := (Nat.log2_lt h0).mpr h; omega
  · rw [e]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff]
    refine (b i).trans ?_
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨t, -, h2⟩
      have := Nat.ge_two_pow_of_testBit h2
      have := (Nat.le_log2 h0).mpr this
      omega
    · intro hi
      have := (Nat.log2_lt h0).mpr h
      refine ⟨m.toNat.log2 - i, by omega, ?_⟩
      rw [show i + (m.toNat.log2 - i) = m.toNat.log2 by omega]
      exact Nat.testBit_log2 h0

/-! ## Cells -/

theorem pack_words (a b : UInt32) : (a.toUInt64 ||| (b.toUInt64 <<< 32)).toUInt32 = a ∧ ((a.toUInt64 ||| (b.toUInt64 <<< 32)) >>> 32).toUInt32 = b := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have e : (a.toUInt64 ||| (b.toUInt64 <<< 32)).toNat = b.toNat * 2 ^ 32 + a.toNat := by
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, show (32 : UInt64).toNat % 64 = 32 from rfl,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt ha]
  constructor
  · apply UInt32.toNat_inj.mp
    rw [UInt64.toNat_toUInt32, e]; omega
  · apply UInt32.toNat_inj.mp
    rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, e, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]; omega

def cell (tab : ByteArray) (c : Nat) : UInt64 := baReadU64LE tab (8 * c)
def keyC (e : UInt64) : UInt32 := e.toUInt32
def whatC (e : UInt64) : UInt32 := (e >>> 32).toUInt32

/-- `k` names `w` in the table. -/
def Holds (M : Nat) (tab : ByteArray) (k w : UInt32) : Prop := ∃ c < M, cell tab c ≠ 0 ∧ keyC (cell tab c) = k ∧ whatC (cell tab c) = w

/-- The number of cells is a power of two. -/
structure Mask (mask : UInt32) (M : Nat) : Prop where
  pos : 0 < M
  le  : M ≤ 2 ^ 26
  and : ∀ x : UInt32, (x &&& mask).toNat = x.toNat % M
  eq  : mask.toNat + 1 = M

/-- Every entry lies on the way of its key: the cells before it hold other keys. -/
structure Tab (mask : UInt32) (M : Nat) (tab : ByteArray) : Prop where
  size  : tab.size = 8 * (M + 1)
  chain : ∀ c < M, cell tab c ≠ 0 → ∃ j < M, c = ((cellOf mask (keyC (cell tab c))).toNat + j) % M ∧
    ∀ i < j, cell tab (((cellOf mask (keyC (cell tab c))).toNat + i) % M) ≠ 0 ∧ keyC (cell tab (((cellOf mask (keyC (cell tab c))).toNat + i) % M)) ≠ keyC (cell tab c)

variable {mask : UInt32} {M : Nat}

theorem home_lt (hm : Mask mask M) (k : UInt32) : (cellOf mask k).toNat < M := by unfold cellOf; rw [hm.and]; exact Nat.mod_lt _ hm.pos

theorem next_cell (hm : Mask mask M) {c : UInt32} (hc : c.toNat < M) : ((c + 1) &&& mask).toNat = (c.toNat + 1) % M := by
  have := hm.le
  rw [hm.and, u32_add_toNat (by show _ + 1 < _; omega)]; rfl

theorem way_next (h j : Nat) : ((h + j) % M + 1) % M = (h + (j + 1)) % M := by rw [Nat.mod_add_mod]; rfl

theorem cell_read (hm : Mask mask M) (tab : ByteArray) {c : UInt32} (hc : c.toNat ≤ M) : r64 tab (c <<< 3) = cell tab c.toNat := by
  have := hm.le
  unfold r64 cell
  rw [show (c <<< 3).toNat = 8 * c.toNat from shl3 (by omega)]

/-- How the way of `k` ends: at an empty cell or at its entry. -/
theorem way (hm : Mask mask M) {tab : ByteArray} (hole : ∃ c < M, cell tab c = 0) (k : UInt32) (h : Nat) (hh : h < M) :
    ∃ i < M, (∀ j < i, cell tab ((h + j) % M) ≠ 0 ∧ keyC (cell tab ((h + j) % M)) ≠ k) ∧ (cell tab ((h + i) % M) = 0 ∨ (cell tab ((h + i) % M) ≠ 0 ∧ keyC (cell tab ((h + i) % M)) = k)) := by
  obtain ⟨c, hc, hz⟩ := hole
  have := hm.pos
  have reach : ∃ i < M, cell tab ((h + i) % M) = 0 ∨ (cell tab ((h + i) % M) ≠ 0 ∧ keyC (cell tab ((h + i) % M)) = k) := by
    refine ⟨(c + M - h) % M, Nat.mod_lt _ hm.pos, .inl ?_⟩
    rw [Nat.add_mod_mod, show h + (c + M - h) = c + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hc]; exact hz
  obtain ⟨i, hi, hp⟩ := reach
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hx : ∃ j < i, cell tab ((h + j) % M) = 0 ∨ (cell tab ((h + j) % M) ≠ 0 ∧ keyC (cell tab ((h + j) % M)) = k)
    · obtain ⟨j, hj, hp'⟩ := hx
      exact ih j hj (by omega) hp'
    · refine ⟨i, hi, fun j hj => ?_, hp⟩
      by_cases h0 : cell tab ((h + j) % M) = 0
      · exact absurd ⟨j, hj, .inl h0⟩ hx
      · exact ⟨h0, fun hk => hx ⟨j, hj, .inr ⟨h0, hk⟩⟩⟩

theorem find_at (hm : Mask mask M) {tab : ByteArray} {k : UInt32} {h i : Nat}
    (hb : ∀ j < i, cell tab ((h + j) % M) ≠ 0 ∧ keyC (cell tab ((h + j) % M)) ≠ k)
    (hp : cell tab ((h + i) % M) = 0 ∨ (cell tab ((h + i) % M) ≠ 0 ∧ keyC (cell tab ((h + i) % M)) = k)) :
    ∀ d j fuel (c : UInt32), j + d = i → d < fuel → c.toNat = (h + j) % M →
      find tab mask k fuel c = if cell tab ((h + i) % M) = 0 then 0 else whatC (cell tab ((h + i) % M))
  | d, j, 0, c, _, hf, _ => by omega
  | 0, j, fuel + 1, c, hj, _, hc => by
    obtain rfl : j = i := by omega
    have hlt : c.toNat < M := hc ▸ Nat.mod_lt _ hm.pos
    show (if r64 tab (c <<< 3) == 0 then (0 : UInt32) else if (r64 tab (c <<< 3)).toUInt32 == k then (r64 tab (c <<< 3) >>> 32).toUInt32 else _) = _
    rw [cell_read hm tab (by omega), hc]
    rcases hp with hp | ⟨h0, hk⟩
    · rw [hp]; rfl
    · have h1 : (cell tab ((h + j) % M) == 0) = false := beq_eq_false_iff_ne.mpr h0
      have h2 : ((cell tab ((h + j) % M)).toUInt32 == k) = true := beq_iff_eq.mpr hk
      rw [h1, h2, ite_eq_right h0]; rfl
  | d + 1, j, fuel + 1, c, hj, hf, hc => by
    have hlt : c.toNat < M := hc ▸ Nat.mod_lt _ hm.pos
    show (if r64 tab (c <<< 3) == 0 then (0 : UInt32) else if (r64 tab (c <<< 3)).toUInt32 == k then _ else find tab mask k fuel ((c + 1) &&& mask)) = _
    obtain ⟨h0, hk⟩ := hb j (by omega)
    have h1 : (cell tab ((h + j) % M) == 0) = false := beq_eq_false_iff_ne.mpr h0
    have h2 : ((cell tab ((h + j) % M)).toUInt32 == k) = false := beq_eq_false_iff_ne.mpr hk
    rw [cell_read hm tab (by omega), hc, h1, h2]
    exact find_at hm hb hp d (j + 1) fuel _ (by omega) (by omega) (by rw [next_cell hm hlt, hc, way_next])

/-- What `enter` does at the end of the way. -/
def entered (keys : ByteArray) (M : Nat) (k w : UInt32) (tab : ByteArray) (c : Nat) : ByteArray :=
  if cell tab c = 0 then baWriteU64LE tab (8 * c) (k.toUInt64 ||| (w.toUInt64 <<< 32))
  else if whatC (cell tab c) < 2 || w < 2 || r32 keys ((whatC (cell tab c) - 2) * 8 + 4) == r32 keys ((w - 2) * 8 + 4) then tab
  else baWriteU64LE tab (8 * M) 1

theorem enter_at (hm : Mask mask M) {keys tab : ByteArray} {k w : UInt32} {h i : Nat}
    (hb : ∀ j < i, cell tab ((h + j) % M) ≠ 0 ∧ keyC (cell tab ((h + j) % M)) ≠ k)
    (hp : cell tab ((h + i) % M) = 0 ∨ (cell tab ((h + i) % M) ≠ 0 ∧ keyC (cell tab ((h + i) % M)) = k)) :
    ∀ d j fuel (c : UInt32), j + d = i → d < fuel → c.toNat = (h + j) % M → enter keys mask k w fuel c tab = entered keys M k w tab ((h + i) % M)
  | d, j, 0, c, _, hf, _ => by omega
  | 0, j, fuel + 1, c, hj, _, hc => by
    obtain rfl : j = i := by omega
    have hlt : c.toNat < M := hc ▸ Nat.mod_lt _ hm.pos
    have hle := hm.le
    have h8 : (c <<< 3).toNat = 8 * c.toNat := shl3 (by omega)
    have hM : (mask + 1).toNat = M := by rw [u32_add_toNat (by show mask.toNat + 1 < _; have := hm.eq; omega)]; exact hm.eq
    have h9 : ((mask + 1) <<< 3).toNat = 8 * M := by rw [← hM]; exact shl3 (by omega)
    unfold entered
    show (if r64 tab (c <<< 3) == 0 then baWriteU64LE tab (c <<< 3).toNat _ else if (r64 tab (c <<< 3)).toUInt32 == k then
      (if (r64 tab (c <<< 3) >>> 32).toUInt32 < 2 || w < 2 || r32 keys (((r64 tab (c <<< 3) >>> 32).toUInt32 - 2) * 8 + 4) == r32 keys ((w - 2) * 8 + 4) then tab
        else baWriteU64LE tab ((mask + 1) <<< 3).toNat 1) else _) = _
    rw [cell_read hm tab (by omega), h8, h9, hc]
    rcases hp with hp | ⟨h0, hk⟩
    · rw [hp]; rfl
    · have h1 : (cell tab ((h + j) % M) == 0) = false := beq_eq_false_iff_ne.mpr h0
      have h2 : ((cell tab ((h + j) % M)).toUInt32 == k) = true := beq_iff_eq.mpr hk
      rw [h1, h2, ite_eq_right h0]; rfl
  | d + 1, j, fuel + 1, c, hj, hf, hc => by
    have hlt : c.toNat < M := hc ▸ Nat.mod_lt _ hm.pos
    show (if r64 tab (c <<< 3) == 0 then _ else if (r64 tab (c <<< 3)).toUInt32 == k then _ else enter keys mask k w fuel ((c + 1) &&& mask) tab) = _
    obtain ⟨h0, hk⟩ := hb j (by omega)
    have h1 : (cell tab ((h + j) % M) == 0) = false := beq_eq_false_iff_ne.mpr h0
    have h2 : ((cell tab ((h + j) % M)).toUInt32 == k) = false := beq_eq_false_iff_ne.mpr hk
    rw [cell_read hm tab (by omega), hc, h1, h2]
    exact enter_at hm hb hp d (j + 1) fuel _ (by omega) (by omega) (by rw [next_cell hm hlt, hc, way_next])

/-! ## How many cells are used -/

def used (tab : ByteArray) (M : Nat) : Nat := (List.range M).countP fun c => cell tab c != 0

private theorem countP_change {f g : Nat → Bool} {x : Nat} (h : ∀ c, c ≠ x → f c = g c) : ∀ M,
    (List.range M).countP f ≤ (List.range M).countP g + 1 ∧ (M ≤ x → (List.range M).countP f = (List.range M).countP g)
  | 0 => ⟨by simp, fun _ => rfl⟩
  | M + 1 => by
    obtain ⟨h1, h2⟩ := countP_change h M
    simp only [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
    refine ⟨?_, fun hx => by rw [h2 (by omega), h M (by omega)]⟩
    by_cases e : M = x
    · have := h2 (by omega)
      split <;> split <;> omega
    · rw [h M e]; omega

theorem hole_of_used {tab : ByteArray} (h : used tab M < M) : ∃ c < M, cell tab c = 0 := by
  apply Classical.byContradiction
  intro hx
  have : used tab M = (List.range M).length := by
    unfold used
    rw [List.countP_eq_length]
    intro c hc
    exact bne_iff_ne.mpr fun h0 => hx ⟨c, List.mem_range.mp hc, h0⟩
  rw [List.length_range] at this
  omega

theorem cell_write {tab : ByteArray} (hs : tab.size = 8 * (M + 1)) {c : Nat} (hc : c ≤ M) (v : UInt64) (d : Nat) :
    cell (baWriteU64LE tab (8 * c) v) d = if d = c then v else cell tab d := by
  unfold cell
  split
  · rename_i h; subst h; exact baReadU64LE_write_self _ _ _ (by omega)
  · exact baReadU64LE_write_disjoint _ _ _ _ (by omega)

/-- The entry of a key is the one its way leads to. -/
theorem Tab.unique {tab : ByteArray} (T : Tab mask M tab) {k : UInt32} {i : Nat}
    (hb : ∀ j < i, cell tab (((cellOf mask k).toNat + j) % M) ≠ 0 ∧ keyC (cell tab (((cellOf mask k).toNat + j) % M)) ≠ k)
    (hp : cell tab (((cellOf mask k).toNat + i) % M) = 0 ∨ (cell tab (((cellOf mask k).toNat + i) % M) ≠ 0 ∧ keyC (cell tab (((cellOf mask k).toNat + i) % M)) = k))
    {c : Nat} (hc : c < M) (h0 : cell tab c ≠ 0) (hk : keyC (cell tab c) = k) : c = ((cellOf mask k).toNat + i) % M := by
  obtain ⟨j, hj, e, hbj⟩ := T.chain c hc h0
  rw [hk] at e hbj
  rcases Nat.lt_trichotomy j i with h | h | h
  · exact absurd hk (e ▸ (hb j h).2)
  · rw [← h]; exact e
  · obtain ⟨h1, h2⟩ := hbj i h
    rcases hp with hp | ⟨-, hp⟩
    · exact absurd hp h1
    · exact absurd hp h2

theorem find_spec (hm : Mask mask M) {tab : ByteArray} (T : Tab mask M tab) (hu : used tab M < M) (k : UInt32) {fuel : Nat} (hf : M ≤ fuel) :
    (Holds M tab k (find tab mask k fuel (cellOf mask k)) ∨ (find tab mask k fuel (cellOf mask k) = 0 ∧ ∀ w, ¬ Holds M tab k w)) := by
  obtain ⟨i, hi, hb, hp⟩ := way hm (hole_of_used hu) k _ (home_lt hm k)
  rw [find_at hm hb hp i 0 fuel _ (by omega) (by omega) (by rw [Nat.add_zero, Nat.mod_eq_of_lt (home_lt hm k)])]
  split
  · rename_i h0
    refine .inr ⟨rfl, fun w ⟨c, hc, h1, h2, _⟩ => ?_⟩
    rw [T.unique hb hp hc h1 h2] at h1
    exact h1 h0
  · rename_i h0
    exact .inl ⟨_, Nat.mod_lt _ hm.pos, h0, (hp.resolve_left h0).2, rfl⟩

theorem Tab.one {tab : ByteArray} (hm : Mask mask M) (T : Tab mask M tab) (hu : used tab M < M) {k w w' : UInt32} (h : Holds M tab k w) (h' : Holds M tab k w') : w = w' := by
  obtain ⟨i, hi, hb, hp⟩ := way hm (hole_of_used hu) k _ (home_lt hm k)
  obtain ⟨c, hc, h1, h2, h3⟩ := h
  obtain ⟨c', hc', h1', h2', h3'⟩ := h'
  rw [← h3, ← h3', T.unique hb hp hc h1 h2, T.unique hb hp hc' h1' h2']

theorem enter_spec (hm : Mask mask M) {keys tab : ByteArray} (T : Tab mask M tab) (hu : used tab M < M) (k : UInt32) {w : UInt32} (hw : w ≠ 0) :
    let tab' := enter keys mask k w (mask.toNat + 1) (cellOf mask k) tab
    Tab mask M tab' ∧ used tab' M ≤ used tab M + 1 ∧
    (∀ k' w', Holds M tab' k' w' ↔ Holds M tab k' w' ∨ (k' = k ∧ w' = w ∧ ∀ u, ¬ Holds M tab k u)) ∧
    (cell tab' M = 0 → cell tab M = 0 ∧ ∀ u, Holds M tab k u → u < 2 ∨ w < 2 ∨ r32 keys ((u - 2) * 8 + 4) = r32 keys ((w - 2) * 8 + 4)) := by
  intro tab'
  obtain ⟨i, hi, hb, hp⟩ := way hm (hole_of_used hu) k _ (home_lt hm k)
  have e : tab' = entered keys M k w tab (((cellOf mask k).toNat + i) % M) :=
    enter_at hm hb hp i 0 _ _ (by omega) (by rw [hm.eq]; exact hi) (by rw [Nat.add_zero, Nat.mod_eq_of_lt (home_lt hm k)])
  have huniq := fun {c} => T.unique (c := c) hb hp
  have hxM : ((cellOf mask k).toNat + i) % M < M := Nat.mod_lt _ hm.pos
  generalize hx : ((cellOf mask k).toNat + i) % M = x at e hp huniq hxM
  rw [e]
  unfold entered
  by_cases h0 : cell tab x = 0
  · rw [ite_eq_left h0]
    obtain ⟨pk, pw⟩ := pack_words k w
    generalize hv : k.toUInt64 ||| (w.toUInt64 <<< 32) = v at pk pw
    have v0 : v ≠ 0 := fun h => hw (by rw [← pw, h]; rfl)
    have cw := cell_write T.size (Nat.le_of_lt hxM) v
    have none : ∀ u, ¬ Holds M tab k u := fun u ⟨c, hc, h1, h2, _⟩ => h1 (huniq hc h1 h2 ▸ h0)
    refine ⟨⟨by rw [baWriteU64LE_size]; exact T.size, fun c hc hne => ?_⟩, ?_, fun k' w' => ?_, fun hz => ⟨?_, fun u h => absurd h (none u)⟩⟩
    · by_cases hcx : c = x
      · subst hcx
        have hself : cell (baWriteU64LE tab (8 * c) v) c = v := by rw [cw, ite_eq_left rfl]
        rw [hself, show keyC v = k from pk]
        refine ⟨i, hi, hx.symm, fun j hj => ?_⟩
        obtain ⟨h1, h2⟩ := hb j hj
        have : ((cellOf mask k).toNat + j) % M ≠ c := fun h => h1 (h ▸ h0)
        rw [cw, ite_eq_right this]; exact ⟨h1, h2⟩
      · rw [cw, ite_eq_right hcx] at hne ⊢
        obtain ⟨j, hj, e1, h2⟩ := T.chain c hc hne
        refine ⟨j, hj, e1, fun l hl => ?_⟩
        obtain ⟨h3, h4⟩ := h2 l hl
        have : ((cellOf mask (keyC (cell tab c))).toNat + l) % M ≠ x := fun h => h3 (h ▸ h0)
        rw [cw, ite_eq_right this]; exact ⟨h3, h4⟩
    · exact (countP_change (x := x) (fun c hc => by rw [cw, ite_eq_right hc]) M).1
    · constructor
      · rintro ⟨c, hc, h1, h2, h3⟩
        by_cases hcx : c = x
        · rw [cw, ite_eq_left hcx] at h2 h3
          exact .inr ⟨h2.symm.trans pk, h3.symm.trans pw, none⟩
        · rw [cw, ite_eq_right hcx] at h1 h2 h3
          exact .inl ⟨c, hc, h1, h2, h3⟩
      · rintro (⟨c, hc, h1, h2, h3⟩ | ⟨rfl, rfl, -⟩)
        · have : c ≠ x := fun h => h1 (h ▸ h0)
          exact ⟨c, hc, by rw [cw, ite_eq_right this]; exact h1, by rw [cw, ite_eq_right this]; exact h2, by rw [cw, ite_eq_right this]; exact h3⟩
        · exact ⟨x, hxM, by rw [cw, ite_eq_left rfl]; exact v0, by rw [cw, ite_eq_left rfl]; exact pk, by rw [cw, ite_eq_left rfl]; exact pw⟩
    · rw [cw, ite_eq_right (by omega)] at hz; exact hz
  · rw [ite_eq_right h0]
    have hkx : keyC (cell tab x) = k := (hp.resolve_left h0).2
    have hold : Holds M tab k (whatC (cell tab x)) := ⟨x, hxM, h0, hkx, rfl⟩
    have same : ∀ u, Holds M tab k u → u = whatC (cell tab x) := fun u h => T.one hm hu h hold
    split
    · rename_i hc
      refine ⟨T, by omega, fun k' w' => ⟨.inl, fun h => h.resolve_right fun h => h.2.2 _ hold⟩, fun hz => ⟨hz, fun u h => ?_⟩⟩
      rw [same u h]
      simpa only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, or_assoc] using hc
    · have cw := cell_write T.size (Nat.le_refl M) 1
      have away : ∀ c < M, cell (baWriteU64LE tab (8 * M) 1) c = cell tab c := fun c hc => by rw [cw, ite_eq_right (by omega)]
      refine ⟨⟨by rw [baWriteU64LE_size]; exact T.size, fun c hc hne => ?_⟩, ?_, fun k' w' => ?_, fun hz => ?_⟩
      · rw [away c hc] at hne ⊢
        obtain ⟨j, hj, e1, h2⟩ := T.chain c hc hne
        exact ⟨j, hj, e1, fun l hl => by rw [away _ (Nat.mod_lt _ hm.pos)]; exact h2 l hl⟩
      · exact Nat.le_succ_of_le (Nat.le_of_eq (List.countP_congr fun c hc => by rw [away c (List.mem_range.mp hc)]))
      · constructor
        · rintro ⟨c, hc, h1, h2, h3⟩
          rw [away c hc] at h1 h2 h3
          exact .inl ⟨c, hc, h1, h2, h3⟩
        · rintro (⟨c, hc, h1, h2, h3⟩ | h)
          · exact ⟨c, hc, by rw [away c hc]; exact h1, by rw [away c hc]; exact h2, by rw [away c hc]; exact h3⟩
          · exact absurd hold (h.2.2 _)
      · rw [cw, ite_eq_left rfl] at hz; cases hz

/-! ## The whole table -/

section Filled
variable (hm : Mask mask M) (keys funcs : ByteArray)

def funcKey (funcs : ByteArray) (i : Nat) : UInt32 := baReadU32LE funcs (8 * i)
def funcPc (funcs : ByteArray) (i : Nat) : UInt32 := baReadU32LE funcs (8 * i + 4)
def isKey (keys : ByteArray) (k : UInt32) : Prop := ∃ i < keys.size / 4, baReadU32LE keys (4 * i) = k

/-- What the table says after the system calls and the first `i` functions. -/
structure Fill (keys funcs : ByteArray) (mask : UInt32) (M i : Nat) (tab : ByteArray) : Prop where
  good  : Tab mask M tab
  used  : used tab M ≤ keys.size / 4 + i
  only  : ∀ k w, Holds M tab k w → (w = 1 ∧ isKey keys k) ∨ (¬ isKey keys k ∧ ∃ j < i, w.toNat = j + 2 ∧ funcKey funcs j = k)
  sys   : ∀ k, isKey keys k → Holds M tab k 1
  all   : cell tab M = 0 → ∀ j < i, ¬ isKey keys (funcKey funcs j) → ∃ l < i, Holds M tab (funcKey funcs j) (l.toUInt32 + 2) ∧ funcPc funcs l = funcPc funcs j

include hm

theorem fill_keys (hr : keys.size / 4 < M) (hk : keys.size < 2 ^ 26) : ∀ rem (i : UInt32) (tab : ByteArray), (keys.size / 4).toUInt32.toNat - i.toNat = rem → i.toNat ≤ keys.size / 4 →
    Tab mask M tab → used tab M ≤ i.toNat → (∀ k w, Holds M tab k w ↔ w = 1 ∧ ∃ j < i.toNat, baReadU32LE keys (4 * j) = k) →
    let r := enterAll keys 4 false mask (keys.size / 4).toUInt32 i tab
    Tab mask M r ∧ used r M ≤ keys.size / 4 ∧ ∀ k w, Holds M r k w ↔ w = 1 ∧ isKey keys k := by
  have hn : (keys.size / 4).toUInt32.toNat = keys.size / 4 := Nat.mod_eq_of_lt (by omega)
  intro rem
  induction rem with
  | zero =>
    intro i tab hrem hle T U H
    rw [enterAll, dite_eq_right (fun h => by have := UInt32.lt_iff_toNat_lt.mp h; omega)]
    have : i.toNat = keys.size / 4 := by omega
    rw [this] at U H
    exact ⟨T, U, H⟩
  | succ rem ih =>
    intro i tab hrem hle T U H
    have hlt : i < (keys.size / 4).toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by omega)
    have h1 : (i + 1).toNat = i.toNat + 1 := u32_add_toNat (by show i.toNat + 1 < _; omega)
    have h4 : (i * 4).toNat = 4 * i.toNat := by rw [UInt32.toNat_mul]; show i.toNat * 4 % _ = _; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [enterAll, dite_eq_left hlt]
    dsimp only
    rw [show (if (false : Bool) = true then i + 2 else 1) = (1 : UInt32) from rfl]
    obtain ⟨T', U', H', -⟩ := enter_spec hm (keys := keys) T (by omega) (r32 keys (i * 4)) (w := 1) (by decide)
    refine ih (i + 1) _ (by omega) (by omega) T' (by rw [h1]; omega) fun k w => ?_
    rw [H', H, h1]
    have hr : r32 keys (i * 4) = baReadU32LE keys (4 * i.toNat) := by unfold r32; rw [h4]
    constructor
    · rintro (⟨rfl, j, hj, e⟩ | ⟨rfl, rfl, -⟩)
      · exact ⟨rfl, j, by omega, e⟩
      · exact ⟨rfl, i.toNat, by omega, hr.symm⟩
    · rintro ⟨rfl, j, hj, e⟩
      by_cases hx : ∃ j < i.toNat, baReadU32LE keys (4 * j) = k
      · exact .inl ⟨rfl, hx⟩
      · have : j = i.toNat := by
          by_cases h : j < i.toNat
          · exact absurd ⟨j, h, e⟩ hx
          · omega
        subst this
        rw [hr, e]
        refine .inr ⟨rfl, rfl, fun u h => hx ((H k u).mp h).2⟩

theorem fill_funcs (hr : keys.size / 4 + funcs.size / 8 < M) (hf : funcs.size < 2 ^ 27) : ∀ rem (i : UInt32) (tab : ByteArray), (funcs.size / 8).toUInt32.toNat - i.toNat = rem → i.toNat ≤ funcs.size / 8 →
    Fill keys funcs mask M i.toNat tab → Fill keys funcs mask M (funcs.size / 8) (enterAll funcs 8 true mask (funcs.size / 8).toUInt32 i tab) := by
  have hn : (funcs.size / 8).toUInt32.toNat = funcs.size / 8 := Nat.mod_eq_of_lt (by omega)
  intro rem
  induction rem with
  | zero =>
    intro i tab hrem hle F
    rw [enterAll, dite_eq_right (fun h => by have := UInt32.lt_iff_toNat_lt.mp h; omega)]
    have : i.toNat = funcs.size / 8 := by omega
    exact this ▸ F
  | succ rem ih =>
    intro i tab hrem hle F
    have hlt : i < (funcs.size / 8).toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by omega)
    have h1 : (i + 1).toNat = i.toNat + 1 := u32_add_toNat (by show i.toNat + 1 < _; omega)
    have h2 : (i + 2).toNat = i.toNat + 2 := u32_add_toNat (by show i.toNat + 2 < _; omega)
    have h8 : (i * 8).toNat = 8 * i.toNat := by rw [UInt32.toNat_mul]; show i.toNat * 8 % _ = _; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have pc : ∀ (w : UInt32) (j : Nat), w.toNat = j + 2 → j < 2 ^ 27 → r32 funcs ((w - 2) * 8 + 4) = funcPc funcs j := fun w j hw hj => by
      have a1 : (w - 2).toNat = j := by rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by show 2 ≤ _; omega)), hw]; rfl
      have a2 : ((w - 2) * 8).toNat = 8 * j := by rw [UInt32.toNat_mul, a1]; show j * 8 % _ = _; rw [Nat.mod_eq_of_lt (by omega)]; omega
      unfold r32 funcPc
      rw [u32_add_toNat (by rw [a2]; show _ + 4 < _; omega), a2]; rfl
    have two : ∀ (w : UInt32) (j : Nat), w.toNat = j + 2 → ¬ w < 2 := fun w j hw h => by have := UInt32.lt_iff_toNat_lt.mp h; have : (2 : UInt32).toNat = 2 := rfl; omega
    rw [enterAll, dite_eq_left hlt]
    dsimp only
    rw [show (if (true : Bool) = true then i + 2 else 1) = i + 2 from rfl]
    have w0 : i + 2 ≠ 0 := fun h => by have := congrArg UInt32.toNat h; rw [h2] at this; cases this
    have U := F.used
    obtain ⟨T', U', H', Z'⟩ := enter_spec hm (keys := funcs) F.good (by omega) (r32 funcs (i * 8)) w0
    have hk : r32 funcs (i * 8) = funcKey funcs i.toNat := by unfold r32 funcKey; rw [h8]
    rw [hk] at H' Z' T' U'
    refine ih (i + 1) _ (by omega) (by omega) ?_
    rw [hk, h1]
    refine ⟨T', by omega, fun k w h => ?_, fun k hk => (H' _ _).mpr (.inl (F.sys k hk)), fun hz j hj hnk => ?_⟩
    · rcases (H' _ _).mp h with h | ⟨rfl, rfl, hno⟩
      · rcases F.only k w h with h | ⟨h3, j, hj, h4, h5⟩
        · exact .inl h
        · exact .inr ⟨h3, j, by omega, h4, h5⟩
      · exact .inr ⟨fun hk => hno 1 (F.sys _ hk), i.toNat, by omega, h2, rfl⟩
    · obtain ⟨z0, clash⟩ := Z' hz
      by_cases hji : j < i.toNat
      · obtain ⟨l, hl, h3, h4⟩ := F.all z0 j hji hnk
        exact ⟨l, by omega, (H' _ _).mpr (.inl h3), h4⟩
      · obtain rfl : j = i.toNat := by omega
        by_cases hx : ∃ u, Holds M tab (funcKey funcs i.toNat) u
        · obtain ⟨u, hu⟩ := hx
          rcases F.only _ u hu with ⟨-, h⟩ | ⟨-, l, hl, h3, h4⟩
          · exact absurd h hnk
          · have eu : u = l.toUInt32 + 2 := UInt32.toNat_inj.mp (by
              have : l.toUInt32.toNat = l := Nat.mod_eq_of_lt (by omega)
              rw [h3, u32_add_toNat (by rw [this]; show l + 2 < _; omega), this]; rfl)
            refine ⟨l, by omega, (H' _ _).mpr (.inl (eu ▸ hu)), ?_⟩
            rcases clash u hu with h | h | h
            · exact absurd h (two u l h3)
            · exact absurd h (two _ i.toNat h2)
            · rw [pc u l h3 (by omega), pc _ i.toNat h2 (by omega)] at h; exact h
        · refine ⟨i.toNat, by omega, (H' _ _).mpr (.inr ⟨rfl, ?_, fun u h => hx ⟨u, h⟩⟩), rfl⟩
          exact congrArg (· + 2) (UInt32.toNat_inj.mp (Nat.mod_eq_of_lt i.toNat_lt))

end Filled

/-- The table that `mark` is given. -/
theorem registry_spec (keys funcs : ByteArray) (hk : keys.size < 2 ^ 26) (hf : funcs.size < 2 ^ 27) :
    ∃ mask M, Mask mask M ∧ (registry keys funcs).size = 8 * (M + 1) ∧ keys.size / 4 + funcs.size / 8 < M ∧ Fill keys funcs mask M (funcs.size / 8) (registry keys funcs) := by
  have ha : (keys.size / 4).toUInt32.toNat = keys.size / 4 := Nat.mod_eq_of_lt (by omega)
  have hb : (funcs.size / 8).toUInt32.toNat = funcs.size / 8 := Nat.mod_eq_of_lt (by omega)
  have hsum : ((keys.size / 4).toUInt32 + (funcs.size / 8).toUInt32).toNat = keys.size / 4 + funcs.size / 8 := by
    rw [u32_add_toNat (by omega), ha, hb]
  have hdbl : (2 * ((keys.size / 4).toUInt32 + (funcs.size / 8).toUInt32) + 1).toNat = 2 * (keys.size / 4 + funcs.size / 8) + 1 := by
    have : (2 * ((keys.size / 4).toUInt32 + (funcs.size / 8).toUInt32)).toNat = 2 * (keys.size / 4 + funcs.size / 8) := by
      rw [UInt32.toNat_mul, hsum]; show 2 * _ % _ = _; exact Nat.mod_eq_of_lt (by omega)
    rw [u32_add_toNat (by rw [this]; show _ + 1 < _; omega), this]; rfl
  obtain ⟨k, hk26, hmask, hlt⟩ := maskOver_spec (2 * ((keys.size / 4).toUInt32 + (funcs.size / 8).toUInt32) + 1)
    (fun h => by have := congrArg UInt32.toNat h; rw [hdbl] at this; cases this) (by rw [hdbl]; omega)
  unfold registry
  dsimp only
  rw [hdbl] at hlt
  generalize maskOver (2 * ((keys.size / 4).toUInt32 + (funcs.size / 8).toUInt32) + 1) = mask at hmask
  have hpow : 2 ^ k ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) hk26
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hm : Mask mask (2 ^ k) := ⟨hpos, hpow, fun x => by rw [UInt32.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod], by omega⟩
  generalize 2 ^ k = M at *
  have hsz : 8 * (mask.toNat + 2) = 8 * (M + 1) := by omega
  rw [hsz]
  have zero : ∀ c, cell (zeroByteArray (8 * (M + 1))) c = 0 := fun c => ArenaSlabs.baReadU64LE_zeroByteArray _ _
  have nohold : ∀ k w, ¬ Holds M (zeroByteArray (8 * (M + 1))) k w := fun k w ⟨c, _, h, _⟩ => h (zero c)
  have T0 : Tab mask M (zeroByteArray (8 * (M + 1))) := ⟨zeroByteArray_size _, fun c _ h => absurd (zero c) h⟩
  have U0 : used (zeroByteArray (8 * (M + 1))) M ≤ (0 : UInt32).toNat := by
    unfold used
    refine Nat.le_of_eq (List.countP_eq_zero.mpr fun c _ => ?_)
    rw [zero c]; decide
  obtain ⟨T, U, H⟩ := fill_keys hm keys (by omega) hk _ 0 _ rfl (Nat.zero_le _) T0 U0 fun k w =>
    ⟨fun h => absurd h (nohold k w), fun ⟨_, j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)⟩
  have F := fill_funcs hm keys funcs (by omega) hf _ 0 (enterAll keys 4 false mask (keys.size / 4).toUInt32 0 (zeroByteArray (8 * (M + 1)))) rfl (Nat.zero_le _)
    ⟨T, U, fun k w h => .inl ((H k w).mp h), fun k h => (H k 1).mpr ⟨rfl, h⟩, fun _ j hj => absurd hj (Nat.not_lt_zero j)⟩
  exact ⟨mask, M, hm, F.good.size, by omega, F⟩

/-- **What `resolved` reads off the table.** -/
theorem registry_find (keys funcs : ByteArray) (hk : keys.size < 2 ^ 26) (hf : funcs.size < 2 ^ 27)
    (hz : baReadU64LE (registry keys funcs) ((registry keys funcs).size - 8) = 0) (key : UInt32) :
    let reg := registry keys funcs
    let what := find reg ((reg.size / 8).toUInt32 - 2) key reg.size (cellOf ((reg.size / 8).toUInt32 - 2) key)
    (what < 2 ∧ (isKey keys key ∨ ∀ j < funcs.size / 8, funcKey funcs j ≠ key)) ∨
    (¬ what < 2 ∧ ¬ isKey keys key ∧ ∃ j < funcs.size / 8, funcKey funcs j = key ∧ r32 funcs ((what - 2) * 8 + 4) = funcPc funcs j ∧
      ∀ l < funcs.size / 8, funcKey funcs l = key → funcPc funcs l = funcPc funcs j) := by
  obtain ⟨mask, M, hm, hs, hroom, F⟩ := registry_spec keys funcs hk hf
  intro reg
  have hle := hm.le
  have hpos := hm.pos
  have hmk : (reg.size / 8).toUInt32 - 2 = mask := by
    apply UInt32.toNat_inj.mp
    have he := hm.eq
    have h1 : (reg.size / 8).toUInt32.toNat = M + 1 := by
      have : reg.size / 8 = M + 1 := by show (registry keys funcs).size / 8 = _; omega
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [h1]; show 2 ≤ _; omega)), h1]
    show M + 1 - 2 = _; omega
  rw [hmk]
  have hz : cell reg M = 0 := by
    have e : (registry keys funcs).size - 8 = 8 * M := by omega
    rw [e] at hz; exact hz
  intro what
  have U := F.used
  have hfs : M ≤ reg.size := by show M ≤ (registry keys funcs).size; omega
  have all := F.all hz
  rcases find_spec hm F.good (by omega) key hfs with h | ⟨h0, hno⟩
  · have h : Holds M reg key what := h
    rcases F.only _ _ h with ⟨h1, h2⟩ | ⟨h1, j, hj, h2, h3⟩
    · exact .inl ⟨by rw [h1]; decide, .inl h2⟩
    · have hw : ¬ what < 2 := fun h => by have := UInt32.lt_iff_toNat_lt.mp h; have : (2 : UInt32).toNat = 2 := rfl; omega
      have a1 : (what - 2).toNat = j := by rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by show 2 ≤ _; omega)), h2]; rfl
      have a2 : ((what - 2) * 8).toNat = 8 * j := by rw [UInt32.toNat_mul, a1]; show j * 8 % _ = _; rw [Nat.mod_eq_of_lt (by omega)]; omega
      refine .inr ⟨hw, h1, j, hj, h3, ?_, fun l hl hkl => ?_⟩
      · unfold r32 funcPc
        rw [u32_add_toNat (by rw [a2]; show _ + 4 < _; omega), a2]; rfl
      · obtain ⟨m, hm', h4, h5⟩ := all l hl (by rw [hkl]; exact h1)
        rw [hkl] at h4
        have := congrArg UInt32.toNat (F.good.one hm (by omega) h4 h)
        have e : m.toUInt32.toNat = m := Nat.mod_eq_of_lt (by omega)
        rw [u32_add_toNat (by rw [e]; show m + 2 < _; omega), e, h2] at this
        have : m = j := by have h2 : (2 : UInt32).toNat = 2 := rfl; omega
        rw [← h5, this]
  · refine .inl ⟨by show find _ _ _ _ _ < 2; rw [h0]; decide, ?_⟩
    by_cases hsys : isKey keys key
    · exact .inl hsys
    · refine .inr fun j hj hkj => ?_
      obtain ⟨m, -, h4, -⟩ := all j hj (by rw [hkj]; exact hsys)
      rw [hkj] at h4
      exact hno _ h4

/-! ## What main's searches answer -/

open LegacyRegistry in
private theorem keys_sorted_go (keys : ByteArray) : ∀ rem i prev, isSortedSyscallKeys.go keys rem i prev = true →
    (∀ j, i ≤ j → j < i + rem → prev ≤ baReadU32LE keys (4 * j)) ∧ ∀ j l, i ≤ j → j ≤ l → l < i + rem → baReadU32LE keys (4 * j) ≤ baReadU32LE keys (4 * l)
  | 0, i, prev, _ => ⟨fun _ _ _ => by omega, fun _ _ _ _ _ => by omega⟩
  | rem + 1, i, prev, h => by
    unfold isSortedSyscallKeys.go at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hc
      have hc := UInt32.not_lt.mp hc
      obtain ⟨h1, h2⟩ := keys_sorted_go keys rem (i + 1) _ h
      refine ⟨fun j hj hl => ?_, fun j l hj hjl hl => ?_⟩
      · by_cases e : j = i
        · subst e; exact hc
        · exact UInt32.le_trans hc (h1 j (by omega) (by omega))
      · by_cases e : j = i
        · by_cases e' : l = i
          · subst e; subst e'; exact UInt32.le_refl _
          · subst e; exact h1 l (by omega) (by omega)
        · exact h2 j l (by omega) hjl (by omega)

open LegacyRegistry in
private theorem funcs_sorted_go (pairs : ByteArray) : ∀ rem i prev, isSortedFuncPairs.go pairs rem i prev = true →
    (∀ j, i ≤ j → j < i + rem → prev ≤ baReadU32LE pairs (8 * j)) ∧ ∀ j l, i ≤ j → j ≤ l → l < i + rem → baReadU32LE pairs (8 * j) ≤ baReadU32LE pairs (8 * l)
  | 0, i, prev, _ => ⟨fun _ _ _ => by omega, fun _ _ _ _ _ => by omega⟩
  | rem + 1, i, prev, h => by
    unfold isSortedFuncPairs.go at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hc
      have hc := UInt32.not_lt.mp hc
      obtain ⟨h1, h2⟩ := funcs_sorted_go pairs rem (i + 1) _ h
      refine ⟨fun j hj hl => ?_, fun j l hj hjl hl => ?_⟩
      · by_cases e : j = i
        · subst e; exact hc
        · exact UInt32.le_trans hc (h1 j (by omega) (by omega))
      · by_cases e : j = i
        · by_cases e' : l = i
          · subst e; subst e'; exact UInt32.le_refl _
          · subst e; exact h1 l (by omega) (by omega)
        · exact h2 j l (by omega) hjl (by omega)

open LegacyRegistry in
private theorem bsearch_keys (keys : ByteArray) (key : UInt32) {n : Nat}
    (hs : ∀ j l, j ≤ l → l < n → baReadU32LE keys (4 * j) ≤ baReadU32LE keys (4 * l)) : ∀ fuel lo hi, hi ≤ n → hi - lo ≤ fuel →
    bsearchSyscallKeysGo keys key fuel lo hi = false → ∀ i, lo ≤ i → i < hi → baReadU32LE keys (4 * i) ≠ key
  | 0, lo, hi, _, hf, _, i, _, _ => by omega
  | fuel + 1, lo, hi, hn, hf, h, i, h1, h2 => by
    unfold bsearchSyscallKeysGo at h
    rw [ite_eq_right (by omega)] at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hne
      have hne : baReadU32LE keys (4 * (lo + (hi - lo) / 2)) ≠ key := fun e => hne (beq_iff_eq.mpr e)
      split at h
      · rename_i hlt
        by_cases hi' : i < lo + (hi - lo) / 2 + 1
        · intro e
          have := hs i (lo + (hi - lo) / 2) (by omega) (by omega)
          rw [e] at this
          exact absurd hlt (UInt32.not_lt.mpr this)
        · exact bsearch_keys keys key hs fuel _ _ hn (by omega) h i (by omega) h2
      · rename_i hge
        by_cases hi' : i < lo + (hi - lo) / 2
        · exact bsearch_keys keys key hs fuel _ _ (by omega) (by omega) h i h1 hi'
        · intro e
          have := hs (lo + (hi - lo) / 2) i (by omega) (by omega)
          rw [e] at this
          exact hne (UInt32.le_antisymm this (UInt32.not_lt.mp hge))

open LegacyRegistry in
private theorem bsearch_funcs (pairs : ByteArray) (key : UInt32) {n : Nat}
    (hs : ∀ j l, j ≤ l → l < n → baReadU32LE pairs (8 * j) ≤ baReadU32LE pairs (8 * l)) : ∀ fuel lo hi, hi ≤ n → hi - lo ≤ fuel →
    bsearchFuncTargetGo pairs key fuel lo hi = none → ∀ i, lo ≤ i → i < hi → baReadU32LE pairs (8 * i) ≠ key
  | 0, lo, hi, _, hf, _, i, _, _ => by omega
  | fuel + 1, lo, hi, hn, hf, h, i, h1, h2 => by
    unfold bsearchFuncTargetGo at h
    rw [ite_eq_right (by omega)] at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hne
      have hne : baReadU32LE pairs (8 * (lo + (hi - lo) / 2)) ≠ key := fun e => hne (beq_iff_eq.mpr e)
      split at h
      · rename_i hlt
        by_cases hi' : i < lo + (hi - lo) / 2 + 1
        · intro e
          have := hs i (lo + (hi - lo) / 2) (by omega) (by omega)
          rw [e] at this
          exact absurd hlt (UInt32.not_lt.mpr this)
        · exact bsearch_funcs pairs key hs fuel _ _ hn (by omega) h i (by omega) h2
      · rename_i hge
        by_cases hi' : i < lo + (hi - lo) / 2
        · exact bsearch_funcs pairs key hs fuel _ _ (by omega) (by omega) h i h1 hi'
        · intro e
          have := hs (lo + (hi - lo) / 2) i (by omega) (by omega)
          rw [e] at this
          exact hne (UInt32.le_antisymm this (UInt32.not_lt.mp hge))

open LegacyRegistry in
private theorem linear_keys (keys : ByteArray) (key : UInt32) : ∀ rem i, linearSyscallKeysGo keys key rem i = true ↔ ∃ j, i ≤ j ∧ j < i + rem ∧ baReadU32LE keys (4 * j) = key
  | 0, i => by
    refine ⟨fun h => ?_, fun ⟨j, h1, h2, _⟩ => by omega⟩
    exact absurd h Bool.false_ne_true
  | rem + 1, i => by
    unfold linearSyscallKeysGo
    split
    · rename_i h; exact ⟨fun _ => ⟨i, by omega, by omega, beq_iff_eq.mp h⟩, fun _ => rfl⟩
    · rename_i h
      rw [linear_keys keys key rem (i + 1)]
      refine ⟨fun ⟨j, h1, h2, h3⟩ => ⟨j, by omega, by omega, h3⟩, fun ⟨j, h1, h2, h3⟩ => ⟨j, ?_, by omega, h3⟩⟩
      have : j ≠ i := fun e => h (beq_iff_eq.mpr (e ▸ h3))
      omega

open LegacyRegistry in
private theorem linear_funcs (pairs : ByteArray) (key : UInt32) : ∀ rem i, match linearFuncTargetGo pairs key rem i with
    | some t => ∃ j < i + rem, baReadU32LE pairs (8 * j) = key ∧ baReadU32LE pairs (8 * j + 4) = t
    | none => ∀ j, i ≤ j → j < i + rem → baReadU32LE pairs (8 * j) ≠ key
  | 0, i => fun _ _ _ => by omega
  | rem + 1, i => by
    unfold linearFuncTargetGo
    split
    · rename_i t h
      split at h
      · rename_i hk; injection h with h; exact ⟨i, by omega, beq_iff_eq.mp hk, h⟩
      · have := linear_funcs pairs key rem (i + 1)
        rw [h] at this
        obtain ⟨j, h1, h2⟩ := this
        exact ⟨j, by omega, h2⟩
    · rename_i h
      split at h
      · cases h
      · rename_i hk
        have := linear_funcs pairs key rem (i + 1)
        rw [h] at this
        intro j h1 h2
        by_cases e : j = i
        · subst e; exact fun e => hk (beq_iff_eq.mpr e)
        · exact this j (by omega) (by omega)

open LegacyRegistry in
theorem hasSyscallKey_iff (keys : ByteArray) (key : UInt32) : hasSyscallKey keys (isSortedSyscallKeys keys) key = true ↔ isKey keys key := by
  unfold hasSyscallKey
  split
  · rename_i hs
    constructor
    · intro h; exact bsearchSyscallKeys_sound keys key h
    · rintro ⟨i, hi, e⟩
      have order : ∀ j l, j ≤ l → l < keys.size / 4 → baReadU32LE keys (4 * j) ≤ baReadU32LE keys (4 * l) := by
        intro j l hjl hl
        unfold isSortedSyscallKeys at hs
        dsimp only at hs
        split at hs
        · obtain rfl : j = l := by omega
          exact UInt32.le_refl _
        · obtain ⟨h1, h2⟩ := keys_sorted_go keys _ _ _ hs
          by_cases hj : j = 0
          · subst hj
            by_cases hl0 : l = 0
            · subst hl0; exact UInt32.le_refl _
            · exact h1 l (by omega) (by omega)
          · exact h2 j l (by omega) hjl (by omega)
      cases h : bsearchSyscallKeys keys key with
      | true => rfl
      | false => exact absurd e (bsearch_keys keys key order _ _ _ (Nat.le_refl _) (Nat.sub_le _ _) h i (Nat.zero_le _) hi)
  · rw [linear_keys]
    exact ⟨fun ⟨j, _, h, e⟩ => ⟨j, by omega, e⟩, fun ⟨j, h, e⟩ => ⟨j, Nat.zero_le _, by omega, e⟩⟩

open LegacyRegistry in
theorem lookupFuncTarget_spec (pairs : ByteArray) (key : UInt32) : match lookupFuncTarget pairs (isSortedFuncPairs pairs) key with
    | some t => ∃ j < pairs.size / 8, funcKey pairs j = key ∧ funcPc pairs j = t
    | none => ∀ j < pairs.size / 8, funcKey pairs j ≠ key := by
  unfold lookupFuncTarget
  by_cases hs : isSortedFuncPairs pairs = true
  · rw [ite_eq_left hs]
    have order : ∀ j l, j ≤ l → l < pairs.size / 8 → baReadU32LE pairs (8 * j) ≤ baReadU32LE pairs (8 * l) := by
      intro j l hjl hl
      unfold isSortedFuncPairs at hs
      dsimp only at hs
      split at hs
      · obtain rfl : j = l := by omega
        exact UInt32.le_refl _
      · obtain ⟨h1, h2⟩ := funcs_sorted_go pairs _ _ _ hs
        by_cases hj : j = 0
        · subst hj
          by_cases hl0 : l = 0
          · subst hl0; exact UInt32.le_refl _
          · exact h1 l (by omega) (by omega)
        · exact h2 j l (by omega) hjl (by omega)
    cases h : bsearchFuncTarget pairs key with
    | some t => exact bsearchFuncTarget_sound pairs key t h
    | none => exact fun i hi => bsearch_funcs pairs key order _ _ _ (Nat.le_refl _) (Nat.sub_le _ _) h i (Nat.zero_le _) hi
  · rw [ite_eq_right hs]
    have := linear_funcs pairs key (pairs.size / 8) 0
    cases h : linearFuncTargetGo pairs key (pairs.size / 8) 0 with
    | some t => rw [h] at this; obtain ⟨j, h1, h2⟩ := this; exact ⟨j, by omega, h2⟩
    | none => rw [h] at this; exact fun j hj => this j (Nat.zero_le _) (by omega)

#trjitt_verify_axioms registry_find
#trjitt_verify_axioms hasSyscallKey_iff
#trjitt_verify_axioms lookupFuncTarget_spec

end Trjitt.Ir.QuickFront.Calls
