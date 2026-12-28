import Trjitt.Backend.X64PcTableLabel
import Trjitt.Backend.X64LazyLinkProofs
import Trjitt.Backend.X64CallTable

/-!
# The contents of the pc table

`pcTable_entry`: in the bytes `pcTablePhase` appends, slot `pc` leads through its group's cell, and the
group's tail when the value does not fit the cell, to the value the driver wrote for it. `compiled_pcEntry`
reads the same in the relaxed image, as the lookup of `callReg` does (`PcEntry`): the value itself for a
slot without a block, and the distance from the table to the block's code for a block's first slot.
-/

namespace Trjitt.Backend.X64DriverTotal
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Backend Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64BranchSites
open Trjitt.Emit.X64Encoder (byteToU8)
open Trjitt.Backend.X64DriverTotal (land)

/-- `forIn_range_idx` for a loop that starts at `a`. -/
theorem forIn_range_from {β : Type} (P : Nat → β → Prop) (a n : Nat) (init : β)
    (f : Nat → β → Id (ForInStep β)) (h0 : P 0 init)
    (hf : ∀ k s, k < n → P k s → ∃ s', f (a + k) s = pure (.yield s') ∧ P (k + 1) s') :
    P n (forIn [a:a + n] init f : Id β).run := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have key : ∀ (m k : Nat) (s : β), k + m = n → P k s →
      P n (forIn (List.range' (a + k) m) s f : Id β).run := by
    intro m
    induction m with
    | zero =>
      intro k s hk h
      have e : k = n := by omega
      subst e; exact h
    | succ m ih =>
      intro k s hk h
      obtain ⟨s', h1, h2⟩ := hf k s (by omega) h
      rw [List.range'_succ, List.forIn_cons, h1]
      exact ih (k + 1) s' (by omega) h2
  have := key n 0 init (by omega) h0
  simpa [Std.Legacy.Range.size] using this

/-- A loop over an array that always goes on, with an invariant that knows how far it is. -/
theorem forIn_array_idx {α β : Type} [Inhabited α] (P : Nat → β → Prop) (l : Array α) (init : β)
    (f : α → β → Id (ForInStep β)) (h0 : P 0 init)
    (hf : ∀ k s, k < l.size → P k s → ∃ s', f l[k]! s = pure (.yield s') ∧ P (k + 1) s') :
    P l.size (forIn l init f : Id β).run := by
  rw [← Array.forIn_toList]
  have key : ∀ (m k : Nat) (s : β), k + m = l.size → P k s →
      P l.size (forIn (l.toList.drop k) s f : Id β).run := by
    intro m
    induction m with
    | zero =>
      intro k s hk h
      rw [List.drop_eq_nil_of_le (by simp; omega)]
      have e : k = l.size := by omega
      subst e; exact h
    | succ m ih =>
      intro k s hk h
      have hlt : k < l.toList.length := by simp; omega
      obtain ⟨s', h1, h2⟩ := hf k s (by omega) h
      rw [List.drop_eq_getElem_cons hlt, List.forIn_cons]
      have eg : l.toList[k] = l[k]! := by rw [getElem!_pos l k (by omega)]; simp
      rw [eg, h1]
      exact ih (k + 1) s' (by omega) h2
  simpa using key l.size 0 init (by omega) h0

/-! ## Bytes that stay -/

/-- `bs` stands at byte `o` of `c`, and no fixup recorded after the first `F` touches it. -/
structure Raw (F : Nat) (c : CodeBuf) (o : Nat) (bs : List UInt8) : Prop where
  at_  : CodeBuf.SliceAt c.bytes o bs
  free : ∀ i, F ≤ i → i < c.fixups.size → c.fixups[i]!.1.toNat + 4 ≤ o ∨ o + bs.length ≤ c.fixups[i]!.1.toNat

/-- `c'` is `c` with bytes appended; the fixups it adds lie in them and belong to table entries. -/
structure App (c c' : CodeBuf) : Prop where
  bytes : CodeBuf.IsPrefix c.bytes c'.bytes
  count : c.fixups.size ≤ c'.fixups.size
  same  : ∀ i, i < c.fixups.size → c'.fixups[i]! = c.fixups[i]!
  new   : ∀ i, c.fixups.size ≤ i → i < c'.fixups.size → c'.fixups[i]!.2.2 = fixupKindPcTableEntry ∧
    c.bytes.size ≤ c'.fixups[i]!.1.toNat ∧ c'.fixups[i]!.1.toNat + 4 ≤ c'.bytes.size

theorem App.refl (c : CodeBuf) : App c c :=
  ⟨.refl _, Nat.le_refl _, fun _ _ => rfl, fun _ h1 h2 => absurd h2 (by omega)⟩

theorem App.trans {a b c : CodeBuf} (h : App a b) (h' : App b c) : App a c := by
  refine ⟨h.bytes.trans h'.bytes, Nat.le_trans h.count h'.count, fun i hi => ?_, fun i h1 h2 => ?_⟩
  · rw [h'.same i (Nat.lt_of_lt_of_le hi h.count), h.same i hi]
  · have s1 := h.bytes.1
    have s2 := h'.bytes.1
    by_cases hi : i < b.fixups.size
    · obtain ⟨k1, k2, k3⟩ := h.new i h1 hi
      rw [h'.same i hi]; exact ⟨k1, k2, by omega⟩
    · obtain ⟨k1, k2, k3⟩ := h'.new i (by omega) h2
      exact ⟨k1, by omega, k3⟩

theorem Raw.mono {F : Nat} {c c' : CodeBuf} {o : Nat} {bs : List UInt8} (h : Raw F c o bs) (ha : App c c') :
    Raw F c' o bs := by
  refine ⟨CodeBuf.sliceAt_mono ha.bytes h.at_, fun i h1 h2 => ?_⟩
  by_cases hi : i < c.fixups.size
  · rw [ha.same i hi]; exact h.free i h1 hi
  · have h3 := (ha.new i (by omega) h2).2.1
    have h4 := h.at_.1
    exact .inr (by omega)

theorem app_of_pure {c c' : CodeBuf} (hb : CodeBuf.IsPrefix c.bytes c'.bytes) (hf : c'.fixups = c.fixups) : App c c' :=
  ⟨hb, by rw [hf]; exact Nat.le_refl _, fun _ _ => by rw [hf], fun _ h1 h2 => by rw [hf] at h2; omega⟩

theorem app_u16 (c : CodeBuf) (v : UInt16) : App c (c.emitU16LE v) :=
  app_of_pure (CodeBuf.isPrefix_emitU16LE c v) (by rcases c with ⟨_, _, _⟩; rfl)

theorem app_u32 (c : CodeBuf) (v : UInt32) : App c (c.emitU32LE v) :=
  app_of_pure (CodeBuf.isPrefix_emitU32LE c v) (by rcases c with ⟨_, _, _⟩; rfl)

theorem size_u16 (c : CodeBuf) (v : UInt16) : (c.emitU16LE v).bytes.size = c.bytes.size + 2 := by
  have h := (CodeBuf.sliceAt_emitU16LE c v)
  rcases c with ⟨b, _, _⟩
  show (CodeBuf.pushPair b _ _).size = _
  simp [CodeBuf.pushPair, ByteArray.size_push]

theorem size_u32 (c : CodeBuf) (v : UInt32) : (c.emitU32LE v).bytes.size = c.bytes.size + 4 := by
  unfold CodeBuf.emitU32LE
  simp [CodeBuf.appendWord_eq_pushWord, CodeBuf.pushWord, ByteArray.size_push]

/-- A table entry: four bytes and their fixup. -/
theorem app_entry (c : CodeBuf) (id : UInt32) (hS : c.bytes.size + 4 < 2 ^ 32) :
    App c (emitPcTableFixup c id) ∧ (emitPcTableFixup c id).bytes.size = c.bytes.size + 4 ∧
    c.fixups.size < (emitPcTableFixup c id).fixups.size ∧
    (emitPcTableFixup c id).fixups[c.fixups.size]! = (c.bytes.size.toUInt32, id, fixupKindPcTableEntry) := by
  have hsz : (emitPcTableFixup c id).bytes.size = c.bytes.size + 4 := emitRel32Fixup_size c id fixupKindPcTableEntry
  have hfx : (emitPcTableFixup c id).fixups =
      c.fixups.push (c.bytes.size.toUInt32, id, fixupKindPcTableEntry) := emitRel32Fixup_fixups _ _ _
  have hn : c.bytes.size.toUInt32.toNat = c.bytes.size := toUInt32_toNat_of_lt (by omega)
  have hp : CodeBuf.IsPrefix c.bytes (emitPcTableFixup c id).bytes := by
    unfold emitPcTableFixup CodeBuf.emitRel32Fixup
    exact CodeBuf.isPrefix_emitU32LE c 0
  refine ⟨⟨hp, by rw [hfx, Array.size_push]; omega, fun i hi => by rw [hfx]; exact push_get!_lt _ _ hi, fun i h1 h2 => ?_⟩,
    hsz, by rw [hfx, Array.size_push]; omega, by rw [hfx]; exact push_get!_eq _ _⟩
  rw [hfx, Array.size_push] at h2
  have e : i = c.fixups.size := by omega
  subst e
  rw [hfx, push_get!_eq]
  exact ⟨rfl, by rw [hn]; exact Nat.le_refl _, by rw [hn, hsz]; exact Nat.le_refl _⟩

/-- The driver's write into the directory, which is in front of `lo`. -/
theorem write_dir (c : CodeBuf) (at_ : Nat) (v : UInt32) (h : at_ + 4 ≤ c.bytes.size) :
    let c' := c.withBytes fun bytes => Trjitt.FastByteSlab.baWriteU32LE bytes at_ v
    c'.bytes.size = c.bytes.size ∧ c'.fixups = c.fixups ∧ CodeBuf.SliceAt c'.bytes at_ (CodeBuf.u32LEBytes v) ∧
    ∀ o bs, CodeBuf.SliceAt c.bytes o bs → (o + bs.length ≤ at_ ∨ at_ + 4 ≤ o) → CodeBuf.SliceAt c'.bytes o bs := by
  rcases c with ⟨b, _, _⟩
  have hsz := Trjitt.FastByteSlab.baWriteU32LE_size b at_ v
  refine ⟨hsz, rfl, ?_, fun o bs h1 h2 => ⟨?_, fun i hi => ?_⟩⟩
  · show CodeBuf.SliceAt (Trjitt.FastByteSlab.baWriteU32LE b at_ v) _ _
    rw [_root_.Trjitt.Backend.X64Lazy.baWriteU32LE_eq_patchU32LE b at_ v h]
    exact CodeBuf.sliceAt_patchU32LE_self b at_ v h
  · show _ ≤ (Trjitt.FastByteSlab.baWriteU32LE b at_ v).size
    rw [hsz]; exact h1.1
  · show (Trjitt.FastByteSlab.baWriteU32LE b at_ v).get! _ = _
    rw [Trjitt.FastByteSlab.baWriteU32LE_get!_out _ _ _ _ (by omega)]
    exact h1.2 i hi

/-! ## Cells -/

/-- A value a 16-bit cell holds itself. -/
abbrev fitsCell (v : UInt32) : Bool := v >= 0x40000000 && v < 0x4000ff00

/-- The word at `o`: the value, or a fixup to the label the value names. -/
def TailWord (F : Nat) (c : CodeBuf) (o : Nat) (v : UInt32) : Prop :=
  if v >= 0x40000000 then Raw F c o (CodeBuf.u32LEBytes v)
  else o + 4 ≤ c.bytes.size ∧ ∃ k, F ≤ k ∧ k < c.fixups.size ∧ c.fixups[k]! = (o.toUInt32, v, fixupKindPcTableEntry)

theorem TailWord.mono {F : Nat} {c c' : CodeBuf} {o : Nat} {v : UInt32} (h : TailWord F c o v) (ha : App c c') : TailWord F c' o v := by
  unfold TailWord at h ⊢
  split at h
  · rename_i hv; rw [ite_eq_left hv]; exact h.mono ha
  · rename_i hv; rw [ite_eq_right hv]
    obtain ⟨h0, k, h1, h2, h3⟩ := h
    exact ⟨Nat.le_trans h0 ha.bytes.1, k, h1, Nat.lt_of_lt_of_le h2 ha.count, by rw [ha.same k h2, h3]⟩

/-- Slot `j` of the group whose cells start at `s0`: the cell, and the tail word it names. `tl` is the group's
    tail so far. -/
def CellOk (F : Nat) (c : CodeBuf) (s0 j : Nat) (v : UInt32) (tl : Array UInt32) : Prop :=
  (fitsCell v = true ∧ Raw F c (s0 + 2 * j) (CodeBuf.u16LEBytes v.toUInt16)) ∨
  (fitsCell v = false ∧ ∃ t, t < tl.size ∧ tl[t]! = v ∧ Raw F c (s0 + 2 * j) (CodeBuf.u16LEBytes (0xff00 + t.toUInt16)))

/-- Every fixup after the first `F` belongs to a table entry and lies in `[lo, size)`. -/
def Within (F lo : Nat) (c : CodeBuf) : Prop :=
  ∀ i, F ≤ i → i < c.fixups.size → lo ≤ c.fixups[i]!.1.toNat ∧ c.fixups[i]!.1.toNat + 4 ≤ c.bytes.size ∧
    c.fixups[i]!.2.2 = fixupKindPcTableEntry

theorem Within.app {F lo : Nat} {c c' : CodeBuf} (h : Within F lo c) (ha : App c c') (hlo : lo ≤ c.bytes.size) :
    Within F lo c' := by
  intro i h1 h2
  have hs := ha.bytes.1
  by_cases hi : i < c.fixups.size
  · rw [ha.same i hi]; obtain ⟨k1, k2, k3⟩ := h i h1 hi; exact ⟨k1, by omega, k3⟩
  · obtain ⟨k3, k1, k2⟩ := ha.new i (by omega) h2; exact ⟨by omega, k2, k3⟩

/-- Bytes just appended, without a fixup. -/
theorem raw_append {F lo : Nat} {c c' : CodeBuf} {bs : List UInt8} (h : Within F lo c) (hf : c'.fixups = c.fixups)
    (hs : CodeBuf.SliceAt c'.bytes c.bytes.size bs) : Raw F c' c.bytes.size bs :=
  ⟨hs, fun i h1 h2 => by rw [hf] at h2 ⊢; exact .inl (h i h1 h2).2.1⟩

theorem CellOk.mono {F s0 j : Nat} {c c' : CodeBuf} {v : UInt32} {tl tl' : Array UInt32} (h : CellOk F c s0 j v tl)
    (ha : App c c') (hz : tl.size ≤ tl'.size) (ht : ∀ t, t < tl.size → tl'[t]! = tl[t]!) : CellOk F c' s0 j v tl' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, t, h2, h3, h4⟩
  · exact .inl ⟨h1, h2.mono ha⟩
  · exact .inr ⟨h1, t, Nat.lt_of_lt_of_le h2 hz, by rw [ht t h2, h3], h4.mono ha⟩

/-! ## One group -/

/-- The cells of a group, written from `c1` on. -/
def cellsLoop (val : Nat → UInt32) (g : Nat) (c1 : CodeBuf) : CodeBuf × Array UInt32 := Id.run do
  let mut cb := c1
  let mut tail : Array UInt32 := #[]
  for pc in [g*256 : g*256+256] do
    let value := val pc
    if value >= 0x40000000 && value < 0x4000ff00 then
      cb := cb.emitU16LE value.toUInt16
    else
      cb := cb.emitU16LE (0xff00 + tail.size.toUInt16)
      tail := tail.push value
  return (cb, tail)

/-- The group's tail. -/
def tailLoop (tl : Array UInt32) (c2 : CodeBuf) : CodeBuf := Id.run do
  let mut cb := c2
  for value in tl do
    cb := if value >= 0x40000000 then cb.emitU32LE value else emitPcTableFixup cb value
  return cb

theorem cells_spec (F lo : Nat) (val : Nat → UInt32) (g : Nat) (c1 : CodeBuf) (hW : Within F lo c1) :
    App c1 (cellsLoop val g c1).1 ∧ (cellsLoop val g c1).1.fixups = c1.fixups ∧
    (cellsLoop val g c1).1.bytes.size = c1.bytes.size + 512 ∧ (cellsLoop val g c1).2.size ≤ 256 ∧
    ∀ j, j < 256 → CellOk F (cellsLoop val g c1).1 c1.bytes.size j (val (g * 256 + j)) (cellsLoop val g c1).2 := by
  let P : Nat → CodeBuf × Array UInt32 → Prop := fun k r => App c1 r.1 ∧ r.1.fixups = c1.fixups ∧
    r.1.bytes.size = c1.bytes.size + 2 * k ∧ r.2.size ≤ k ∧
    ∀ j, j < k → CellOk F r.1 c1.bytes.size j (val (g * 256 + j)) r.2
  have key : P 256 (cellsLoop val g c1) := by
    unfold cellsLoop
    simp only [Id.run_bind, Id.run_pure]
    refine forIn_range_from P (g * 256) 256 (c1, #[]) _
      ⟨.refl _, rfl, by simp, Nat.le_refl _, fun j h => absurd h (by omega)⟩ ?_
    rintro k ⟨c, tl⟩ hk ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    have hWc : Within F (min lo c1.bytes.size) c := by
      intro i i1 i2
      rw [h2] at i2 ⊢
      obtain ⟨k1, k2, k3⟩ := hW i i1 i2
      exact ⟨by omega, by omega, k3⟩
    by_cases hv : fitsCell (val (g * 256 + k)) = true
    · refine ⟨(c.emitU16LE (val (g * 256 + k)).toUInt16, tl), by simp only [fitsCell] at hv; simp only [hv, ↓reduceIte], ?_⟩
      have ha := app_u16 c (val (g * 256 + k)).toUInt16
      have hf : (c.emitU16LE (val (g * 256 + k)).toUInt16).fixups = c.fixups := by rcases c with ⟨_, _, _⟩; rfl
      refine ⟨h1.trans ha, hf.trans h2, by rw [size_u16, h3]; omega, Nat.le_succ_of_le h4, fun j hj => ?_⟩
      by_cases hj' : j < k
      · exact (h5 j hj').mono ha (Nat.le_refl _) fun _ _ => rfl
      · have e : j = k := by omega
        subst e
        exact .inl ⟨hv, by rw [← h3]; exact raw_append hWc hf (CodeBuf.sliceAt_emitU16LE _ _)⟩
    · have hv' : fitsCell (val (g * 256 + k)) = false := by simpa using hv
      refine ⟨(c.emitU16LE (0xff00 + tl.size.toUInt16), tl.push (val (g * 256 + k))), by
        simp only [fitsCell] at hv'; simp only [hv', Bool.false_eq_true, ↓reduceIte], ?_⟩
      have ha := app_u16 c (0xff00 + tl.size.toUInt16)
      have hf : (c.emitU16LE (0xff00 + tl.size.toUInt16)).fixups = c.fixups := by rcases c with ⟨_, _, _⟩; rfl
      refine ⟨h1.trans ha, hf.trans h2, by rw [size_u16, h3]; omega, by rw [Array.size_push]; omega, fun j hj => ?_⟩
      by_cases hj' : j < k
      · exact (h5 j hj').mono ha (by rw [Array.size_push]; omega) fun t ht => push_get!_lt _ _ ht
      · have e : j = k := by omega
        subst e
        exact .inr ⟨hv', tl.size, by rw [Array.size_push]; omega, push_get!_eq _ _, by
          rw [← h3]; exact raw_append hWc hf (CodeBuf.sliceAt_emitU16LE _ _)⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := key
  exact ⟨k1, k2, k3, k4, k5⟩

theorem tail_spec (F lo : Nat) (tl : Array UInt32) (c2 : CodeBuf) (hF : F ≤ c2.fixups.size) (hW : Within F lo c2)
    (hlo : lo ≤ c2.bytes.size) (hS : c2.bytes.size + 4 * tl.size < 2 ^ 32) :
    App c2 (tailLoop tl c2) ∧ (tailLoop tl c2).bytes.size = c2.bytes.size + 4 * tl.size ∧
    ∀ t, t < tl.size → TailWord F (tailLoop tl c2) (c2.bytes.size + 4 * t) tl[t]! := by
  let P : Nat → CodeBuf → Prop := fun k c => App c2 c ∧ c.bytes.size = c2.bytes.size + 4 * k ∧
    ∀ t, t < k → TailWord F c (c2.bytes.size + 4 * t) tl[t]!
  have key : P tl.size (tailLoop tl c2) := by
    unfold tailLoop
    simp only [Id.run_bind, Id.run_pure]
    refine forIn_array_idx P tl c2 _ ⟨.refl _, rfl, fun j h => absurd h (by omega)⟩ ?_
    rintro k c hk ⟨h1, h2, h3⟩
    refine ⟨_, rfl, ?_⟩
    have hWc := hW.app h1 hlo
    by_cases hv : tl[k]! >= 0x40000000
    · simp only [hv, ↓reduceIte]
      have ha := app_u32 c tl[k]!
      have hf : (c.emitU32LE tl[k]!).fixups = c.fixups := by rcases c with ⟨_, _, _⟩; rfl
      refine ⟨h1.trans ha, by rw [size_u32, h2]; omega, fun t ht => ?_⟩
      by_cases ht' : t < k
      · exact (h3 t ht').mono ha
      · have e : t = k := by omega
        subst e
        unfold TailWord
        rw [ite_eq_left hv, ← h2]
        exact raw_append hWc hf (CodeBuf.sliceAt_emitU32LE _ _)
    · simp only [hv, ↓reduceIte]
      obtain ⟨ha, hz, hlt, hfx⟩ := app_entry c tl[k]! (by omega)
      refine ⟨h1.trans ha, by rw [hz, h2]; omega, fun t ht => ?_⟩
      by_cases ht' : t < k
      · exact (h3 t ht').mono ha
      · have e : t = k := by omega
        subst e
        unfold TailWord
        rw [ite_eq_right hv, ← h2]
        exact ⟨by rw [hz]; exact Nat.le_refl _, _, Nat.le_trans hF h1.count, hlt, hfx⟩
  exact key

/-- The tail only appends. -/
theorem tail_grow (tl : Array UInt32) (c2 : CodeBuf) :
    c2.bytes.size ≤ (tailLoop tl c2).bytes.size ∧ c2.fixups.size ≤ (tailLoop tl c2).fixups.size := by
  unfold tailLoop
  simp only [Id.run_bind, Id.run_pure]
  refine forIn_array_inv (fun c : CodeBuf => c2.bytes.size ≤ c.bytes.size ∧ c2.fixups.size ≤ c.fixups.size) tl c2 _
    ⟨Nat.le_refl _, Nat.le_refl _⟩ ?_
  rintro v c ⟨h1, h2⟩
  show c2.bytes.size ≤ (if v >= 0x40000000 then c.emitU32LE v else emitPcTableFixup c v).bytes.size ∧
    c2.fixups.size ≤ (if v >= 0x40000000 then c.emitU32LE v else emitPcTableFixup c v).fixups.size
  split
  · have hf : (c.emitU32LE v).fixups = c.fixups := by rcases c with ⟨_, _, _⟩; rfl
    exact ⟨by rw [size_u32]; omega, by rw [hf]; exact h2⟩
  · have hz : (emitPcTableFixup c v).bytes.size = c.bytes.size + 4 := emitRel32Fixup_size c v fixupKindPcTableEntry
    have hfx : (emitPcTableFixup c v).fixups = c.fixups.push (c.bytes.size.toUInt32, v, fixupKindPcTableEntry) :=
      emitRel32Fixup_fixups _ _ _
    exact ⟨by rw [hz]; omega, by rw [hfx, Array.size_push]; omega⟩

/-! ## The table -/

/-- Slot `j` of the group that starts `grp` bytes into the table at `B`. -/
def SlotAt (F : Nat) (c : CodeBuf) (B grp j : Nat) (v : UInt32) : Prop :=
  (fitsCell v = true ∧ Raw F c (B + grp + 2 * j) (CodeBuf.u16LEBytes v.toUInt16)) ∨
  (fitsCell v = false ∧ ∃ t, t < 256 ∧ Raw F c (B + grp + 2 * j) (CodeBuf.u16LEBytes (0xff00 + t.toUInt16)) ∧
    TailWord F c (B + grp + 512 + 4 * t) v)

/-- Group `k` of a table with `G` groups. -/
def GroupAt (F : Nat) (c : CodeBuf) (B G k : Nat) (val : Nat → UInt32) : Prop :=
  ∃ grp, 4 * G ≤ grp ∧ B + grp ≤ c.bytes.size ∧ Raw F c (B + 4 * k) (CodeBuf.u32LEBytes grp.toUInt32) ∧
    ∀ j, j < 256 → SlotAt F c B grp j (val (k * 256 + j))

theorem GroupAt.mono {F B G k : Nat} {c c' : CodeBuf} {val : Nat → UInt32} (h : GroupAt F c B G k val) (ha : App c c') :
    GroupAt F c' B G k val := by
  obtain ⟨grp, h1, h2, h3, h4⟩ := h
  refine ⟨grp, h1, Nat.le_trans h2 ha.bytes.1, h3.mono ha, fun j hj => ?_⟩
  rcases h4 j hj with ⟨k1, k2⟩ | ⟨k1, t, k2, k3, k4⟩
  · exact .inl ⟨k1, k2.mono ha⟩
  · exact .inr ⟨k1, t, k2, k3.mono ha, k4.mono ha⟩

/-- A write into another directory word leaves a group alone. -/
theorem GroupAt.write {F B G k g : Nat} {c : CodeBuf} {val : Nat → UInt32} {v : UInt32} (h : GroupAt F c B G k val)
    (hg : g < G) (hk : k < g) (hz : B + 4 * G ≤ c.bytes.size) :
    GroupAt F (c.withBytes fun bytes => Trjitt.FastByteSlab.baWriteU32LE bytes (B + 4 * g) v) B G k val := by
  obtain ⟨hs, hf, -, hkeep⟩ := write_dir c (B + 4 * g) v (by omega)
  generalize c.withBytes (fun bytes => Trjitt.FastByteSlab.baWriteU32LE bytes (B + 4 * g) v) = c' at hs hf hkeep
  have raw : ∀ {o bs}, Raw F c o bs → (o + bs.length ≤ B + 4 * g ∨ B + 4 * g + 4 ≤ o) → Raw F c' o bs :=
    fun h hd => ⟨hkeep _ _ h.at_ hd, by rw [hf]; exact h.free⟩
  obtain ⟨grp, h1, h2, h3, h4⟩ := h
  refine ⟨grp, h1, by omega, raw h3 (.inl (by show B + 4 * k + 4 ≤ _; omega)), fun j hj => ?_⟩
  rcases h4 j hj with ⟨k1, k2⟩ | ⟨k1, t, k2, k3, k4⟩
  · exact .inl ⟨k1, raw k2 (.inr (by omega))⟩
  · refine .inr ⟨k1, t, k2, raw k3 (.inr (by omega)), ?_⟩
    unfold TailWord at k4 ⊢
    split at k4
    · rename_i hv; rw [ite_eq_left hv]; exact raw k4 (.inr (by omega))
    · rename_i hv; rw [ite_eq_right hv, hf, hs]; exact k4

/-- The value the driver writes for slot `pc`; `doors` are the labels of the blocks' entries. -/
def pcValue (ir : PackedIrProg) (inp : X64Stream.Input) (doors : Array UInt32) (emptyOff : UInt32) (mids : Array UInt32) (pc : Nat) : UInt32 :=
  let entry := if pc < inp.targets.size then inp.targets[pc]! else 0
  if entry == 0 then 0x40000000 ||| emptyOff
  else if entry < X64Stream.midBase then
    let id := entry-1
    (if id < inp.headers.size then doors[id]! else pc.toUInt32) &&& 0x3fffffff
  else
    let p := entry - X64Stream.midBase
    0x40000000 ||| (if p < mids.size then mids[p]! else emptyOff)

/-- **What the table phase appends**: every slot of every group leads to its value. -/
theorem pcTable_groups (ir : PackedIrProg) (inp : X64Stream.Input) (doors : Array UInt32) (emptyOff : UInt32) (mids : Array UInt32) (st : EmitState)
    (hcr : inp.info.hasCallReg = true) (hF : CodeBufFixupsWf st.cb)
    (hS : (pcTablePhase ir inp doors emptyOff mids st).cb.bytes.size < 2 ^ 31) :
    Within st.cb.fixups.size (st.cb.bytes.size + 4 * ((ir.numSlots + 255) / 256)) (pcTablePhase ir inp doors emptyOff mids st).cb ∧
    ∀ k, k < (ir.numSlots + 255) / 256 →
      GroupAt st.cb.fixups.size (pcTablePhase ir inp doors emptyOff mids st).cb st.cb.bytes.size ((ir.numSlots + 255) / 256) k
        (pcValue ir inp doors emptyOff mids) := by
  revert hS
  unfold pcTablePhase
  dsimp only
  simp only [hcr, ↓reduceIte]
  rw [X64LayoutProofs.withCb_cb, markTargetHere_cb]
  generalize st.cb = b at hF ⊢
  simp only [Id.run_bind, Id.run_pure]
  let F := b.fixups.size
  let B := b.bytes.size
  let G := (ir.numSlots + 255) / 256
  let P : Nat → CodeBuf → Prop := fun g c => B + 4 * G ≤ c.bytes.size ∧ F ≤ c.fixups.size ∧
    (c.bytes.size < 2 ^ 31 → Within F (B + 4 * G) c ∧ ∀ k, k < g → GroupAt F c B G k (pcValue ir inp doors emptyOff mids))
  suffices key : ∀ c, P G c → c.bytes.size < 2 ^ 31 → Within F (B + 4 * G) c ∧
      ∀ k, k < G → GroupAt F c B G k (pcValue ir inp doors emptyOff mids) by
    intro hS
    refine key _ (forIn_range_idx P G _ _ ?_ ?_) hS
    · have hf : (b.emitByteArray (Trjitt.ElfReloc.zeroByteArray (4 * G))).fixups = b.fixups := by rcases b with ⟨_, _, _⟩; rfl
      refine ⟨?_, by rw [hf]; exact Nat.le_refl _, fun _ => ⟨fun i h1 h2 => ?_, fun k h => absurd h (by omega)⟩⟩
      · show b.bytes.size + 4 * G ≤ (b.bytes ++ _).size
        rw [ByteArray.size_append, Trjitt.ElfReloc.zeroByteArray_size]; exact Nat.le_refl _
      · rw [hf] at h2; exact absurd h2 (by omega)
    · rintro g c hg ⟨h1, h2, h3⟩
      -- one group
      let c1 := c.withBytes fun bytes => Trjitt.FastByteSlab.baWriteU32LE bytes (B + 4 * g) (c.bytes.size - B).toUInt32
      let r := cellsLoop (pcValue ir inp doors emptyOff mids) g c1
      refine ⟨tailLoop r.2 r.1, rfl, ?_⟩
      obtain ⟨w1, w2, w3, -⟩ := write_dir c (B + 4 * g) (c.bytes.size - B).toUInt32 (by omega)
      have w1 : c1.bytes.size = c.bytes.size := w1
      have w2 : c1.fixups = c.fixups := w2
      obtain ⟨a1, a2, a3, a4, -⟩ := cells_spec c1.fixups.size 0 (pcValue ir inp doors emptyOff mids) g c1
        (fun i i1 i2 => absurd i2 (by omega))
      obtain ⟨t1, t2⟩ := tail_grow r.2 r.1
      have a3 : r.1.bytes.size = c1.bytes.size + 512 := a3
      have a2 : r.1.fixups = c1.fixups := a2
      refine ⟨by omega, by rw [a2, w2] at t2; omega, fun hS => ?_⟩
      obtain ⟨hW, hG⟩ := h3 (by omega)
      have hW1 : Within F (B + 4 * G) c1 := fun i i1 i2 => by rw [w2] at i2 ⊢; rw [w1]; exact hW i i1 i2
      obtain ⟨b1, -, -, b4, b5⟩ := cells_spec F (B + 4 * G) (pcValue ir inp doors emptyOff mids) g c1 hW1
      have hW2 : Within F (B + 4 * G) r.1 := hW1.app b1 (by omega)
      have b4 : r.2.size ≤ 256 := b4
      obtain ⟨d1, d2, d3⟩ := tail_spec F (B + 4 * G) r.2 r.1 (by rw [a2, w2]; exact h2) hW2 (by omega) (by omega)
      refine ⟨hW2.app d1 (by omega), fun k hk => ?_⟩
      by_cases hk' : k < g
      · exact ((hG k hk').write hg hk' h1).mono (b1.trans d1)
      · have e : k = g := by omega
        subst e
        have hBc : B + (c.bytes.size - B) = c.bytes.size := by omega
        refine ⟨c.bytes.size - B, by omega, by omega, Raw.mono ⟨w3, fun i i1 i2 => ?_⟩ (b1.trans d1), fun j hj => ?_⟩
        · have h9 : B + 4 * G ≤ c1.fixups[i]!.1.toNat := (hW1 i i1 i2).1
          have h8 : B + 4 * k + 4 ≤ c1.fixups[i]!.1.toNat := Nat.le_trans (by omega) h9
          exact .inr h8
        · unfold SlotAt
          rw [hBc]
          rcases b5 j hj with ⟨m1, m2⟩ | ⟨m1, t, m2, m3, m4⟩
          · exact .inl ⟨m1, by rw [← w1]; exact m2.mono d1⟩
          · refine .inr ⟨m1, t, Nat.lt_of_lt_of_le m2 b4, by rw [← w1]; exact m4.mono d1, ?_⟩
            have := d3 t m2
            rw [m3, a3, w1] at this
            exact this
  exact fun c h hS => h.2.2 hS

/-! ## In the relaxed image -/

theorem bytes4 (v : UInt32) : (ZellicX86.toBytesLE v.toBitVec 4).map byteToU8 = CodeBuf.u32LEBytes v := by
  rw [← X64Lazy.le32_map_byteToU8]
  congr 1

theorem bytes2 (v : UInt16) : (ZellicX86.toBytesLE v.toBitVec 2).map byteToU8 = CodeBuf.u16LEBytes v := by
  simp only [ZellicX86.toBytesLE, List.range, List.range.loop, List.map_cons, List.map_nil, CodeBuf.u16LEBytes,
    List.cons.injEq, and_true]
  constructor
  · apply UInt8.toNat_inj.mp
    show (BitVec.setWidth 8 (v.toBitVec >>> (8 * 0))).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, UInt16.toNat_toUInt8]; rfl
  · apply UInt8.toNat_inj.mp
    show (BitVec.setWidth 8 (v.toBitVec >>> (8 * 1))).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, UInt16.toNat_toUInt8, UInt16.toNat_shiftRight]; rfl

section Final

variable {b c cb : CodeBuf} {offs : Array UInt32} {ptid : UInt32} {lo : Nat}

/-- Behind the last branch relaxation can shorten, offsets move together. -/
theorem table_rigid (hw : CodeBufFixupsWf b) (ext : X64Ext b cb) (hc : c.bytes = cb.bytes ∧ c.fixups = cb.fixups)
    (wf : X64RelaxFixupsWf cb) (hW : Within b.fixups.size lo c) {o : Nat} (ho : b.bytes.size ≤ o) :
    x64RemapOff cb offs o = x64RemapOff cb offs b.bytes.size + (o - b.bytes.size) := by
  have hS : x64SavedUpTo cb offs o = x64SavedUpTo cb offs b.bytes.size := by
    refine savedUpTo_congr cb offs fun i hi => ?_
    by_cases h1 : i < b.fixups.size
    · left
      have := wf_inBounds hw h1
      rw [(ext.same i h1).1]
      exact ⟨this, by omega⟩
    · right; right
      have hk := (hW i (by omega) (by rw [hc.2]; exact hi)).2.2
      rw [hc.2] at hk
      exact saved_zero_of_kind offs (by rw [hk]; decide) (by rw [hk]; decide)
  have h2 := x64SavedUpTo_le_self wf offs b.bytes.size
  unfold x64RemapOff
  rw [hS]
  omega

/-- Bytes without a fixup are the image's. -/
theorem raw_final (hw : CodeBufFixupsWf b) (ext : X64Ext b cb) (hc : c.bytes = cb.bytes ∧ c.fixups = cb.fixups)
    (wf : X64RelaxFixupsWf cb) (hW : Within b.fixups.size lo c) {o : Nat} {bs : List UInt8} (ho : b.bytes.size ≤ o)
    (h : Raw b.fixups.size c o bs) :
    CodeBuf.SliceAt (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs b.bytes.size + (o - b.bytes.size)) bs := by
  rw [← table_rigid (offs := offs) hw ext hc wf hW ho]
  refine finalizeX64CodeBuf_pure_x64BytesAt wf (by have := h.at_; rwa [hc.1] at this) fun i hi => ?_
  by_cases h1 : i < b.fixups.size
  · left
    have := wf_inBounds hw h1
    rw [(ext.same i h1).1]; omega
  · have hi' : i < c.fixups.size := by rw [hc.2]; exact hi
    have hk := (hW i (by omega) hi').2.2
    have hf := h.free i (by omega) hi'
    rw [hc.2] at hk hf
    have hs : x64FixupSpanStart cb.fixups[i]! = cb.fixups[i]!.1.toNat := by
      unfold x64FixupSpanStart; rw [hk]; rfl
    rw [hs]; exact hf

end Final

section Compiled

variable {ir : PackedIrProg} {plan : MachPlan}

/-- The value the driver wrote for slot `pc` of a compiled program: `0x40000000 + i` for a landing whose
    cold words start at reference `i`, and the label of the block's entry otherwise. -/
abbrev tableValue (ir : PackedIrProg) (plan : MachPlan) (pc : Nat) : UInt32 :=
  pcValue ir (drvInp plan) (sDoors ir (drvInp plan)).2 (sMid ir (drvInp plan)).2.1 (sMid ir (drvInp plan)).2.2 pc

/-- **The pc table of a compiled program**, as an indirect call reads it. A value of `0x40000000` or more is
    read back up to the marker bits; any other names a target id, and the entry is the distance from the
    table to that id's code. -/
theorem compiled_pcEntry (h : DriverFits ir plan) (hcr : plan.hasCallReg = true) {pc : Nat} (hpc : pc < ir.numSlots) :
    (tableValue ir plan pc ≥ 0x40000000 → ∃ e, X64OpSimCall.PcEntry (compileX64 ir plan).code (finalAt ir plan (ir.numSlots + 7)) pc e ∧
      ((fitsCell (tableValue ir plan pc) = true ∧ e = (tableValue ir plan pc).toUInt16.toBitVec.setWidth 32) ∨
        e = (tableValue ir plan pc).toBitVec)) ∧
    (¬ tableValue ir plan pc ≥ 0x40000000 → (tableValue ir plan pc).toNat < (compileX64CodeBuf ir plan).2.size →
      X64OpSimCall.PcEntry (compileX64 ir plan).code (finalAt ir plan (ir.numSlots + 7)) pc
        (Int32.ofInt ((finalAt ir plan (tableValue ir plan pc).toNat : Int) - (finalAt ir plan (ir.numSlots + 7) : Int))).toBitVec) := by
  have L := compiled_pcTable h hcr (by omega)
  have hS : (sEnd ir (drvInp plan)).cb.bytes.size < 2 ^ 31 := by rw [← (compiled_cb ir plan).1]; exact h.bytes
  obtain ⟨hW, hG⟩ := pcTable_groups ir (drvInp plan) (sDoors ir (drvInp plan)).2 (sMid ir (drvInp plan)).2.1 (sMid ir (drvInp plan)).2.2
    (sPool ir (drvInp plan)) hcr L.wf hS
  have wf := wf_compiled h
  have xb : X64Ext (sPool ir (drvInp plan)).cb (compileX64CodeBuf ir plan).1 := by
    have hk := skip_fault ir (drvInp plan)
    exact ext_compiled h L.wf (r_end ir (drvInp plan) (fixedIds_lt h) hk).tab.cb
  have hcc : (sEnd ir (drvInp plan)).cb.bytes = (compileX64CodeBuf ir plan).1.bytes ∧
      (sEnd ir (drvInp plan)).cb.fixups = (compileX64CodeBuf ir plan).1.fixups :=
    ⟨(compiled_cb ir plan).1.symm, (compiled_cb ir plan).2.symm⟩
  have hT : finalAt ir plan (ir.numSlots + 7) = x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      (sPool ir (drvInp plan)).cb.bytes.size := by unfold finalAt; rw [L.offset]
  have hid : (mkFixedTargets ir.numSlots).pcTable.toNat = ir.numSlots + 7 :=
    toUInt32_toNat_of_lt (by have := fixedIds_lt h; unfold fixedIds at this; omega)
  obtain ⟨grp, g1, g2, g3, g4⟩ := hG (pc / 256) (by omega)
  have hj : pc % 256 < 256 := Nat.mod_lt _ (by decide)
  have g4 := g4 (pc % 256) hj
  rw [show pc / 256 * 256 + pc % 256 = pc by omega] at g4
  have epc : pcValue ir (drvInp plan) (sDoors ir (drvInp plan)).2 (sMid ir (drvInp plan)).2.1 (sMid ir (drvInp plan)).2.2 pc = tableValue ir plan pc := rfl
  rw [epc] at g4
  have read := fun {o : Nat} {bs : List UInt8} (ho : (sPool ir (drvInp plan)).cb.bytes.size ≤ o) hr =>
    raw_final (offs := (compileX64CodeBuf ir plan).2) (ptid := (mkFixedTargets ir.numSlots).pcTable) L.wf xb hcc wf hW
      (o := o) (bs := bs) ho hr
  have hgrp : grp < 2 ^ 31 := by
    have : (pcTablePhase ir (drvInp plan) (sDoors ir (drvInp plan)).2 (sMid ir (drvInp plan)).2.1 (sMid ir (drvInp plan)).2.2 (sPool ir (drvInp plan))).cb.bytes.size < 2 ^ 31 := hS
    omega
  have dir := read (by omega) g3
  rw [← hT, show (sPool ir (drvInp plan)).cb.bytes.size + 4 * (pc / 256) - (sPool ir (drvInp plan)).cb.bytes.size =
    4 * (pc / 256) by omega, ← bytes4] at dir
  have cell : ∀ x : UInt16, Raw (sPool ir (drvInp plan)).cb.fixups.size (sEnd ir (drvInp plan)).cb
      ((sPool ir (drvInp plan)).cb.bytes.size + grp + 2 * (pc % 256)) (CodeBuf.u16LEBytes x) →
      CodeBuf.SliceAt (compileX64 ir plan).code (finalAt ir plan (ir.numSlots + 7) + grp + 2 * (pc % 256))
        ((ZellicX86.toBytesLE x.toBitVec 2).map byteToU8) := by
    intro x hx
    have := read (by omega) hx
    rw [← hT, show (sPool ir (drvInp plan)).cb.bytes.size + grp + 2 * (pc % 256) - (sPool ir (drvInp plan)).cb.bytes.size =
      grp + 2 * (pc % 256) by omega, ← Nat.add_assoc] at this
    rw [bytes2]; exact this
  generalize tableValue ir plan pc = v at g4 ⊢
  have large : ∀ t, t < 256 → (0xff00 + t.toUInt16 : UInt16).toBitVec.toNat = 0xff00 + t := by
    intro t ht
    show (0xff00 + t.toUInt16 : UInt16).toNat = _
    rw [UInt16.toNat_add, show (0xff00 : UInt16).toNat = 0xff00 from rfl, show t.toUInt16.toNat = t % 65536 from rfl]
    omega
  constructor
  · intro hv
    rcases g4 with ⟨k1, k2⟩ | ⟨k1, t, k2, k3, k4⟩
    · refine ⟨_, ⟨grp, v.toUInt16.toBitVec, hgrp, dir, cell _ k2, .inl ⟨?_, rfl⟩⟩, .inl ⟨k1, rfl⟩⟩
      have k1' : v ≥ 0x40000000 ∧ v < 0x4000ff00 := by simpa [fitsCell] using k1
      have a1 : 0x40000000 ≤ v.toNat := UInt32.le_iff_toNat_le.mp k1'.1
      have a2 : v.toNat < 0x4000ff00 := UInt32.lt_iff_toNat_lt.mp k1'.2
      show v.toUInt16.toNat < _
      rw [UInt32.toNat_toUInt16]
      omega
    · unfold TailWord at k4
      rw [ite_eq_left hv] at k4
      have w := read (by omega) k4
      refine ⟨v.toBitVec, ⟨grp, _, hgrp, dir, cell _ k3, .inr ⟨by rw [large t k2]; omega, ?_⟩⟩, .inr rfl⟩
      rw [large t k2, bytes4, show finalAt ir plan (ir.numSlots + 7) + grp + 512 + 4 * (0xff00 + t - 0xff00) =
        finalAt ir plan (ir.numSlots + 7) + ((sPool ir (drvInp plan)).cb.bytes.size + grp + 512 + 4 * t -
          (sPool ir (drvInp plan)).cb.bytes.size) by omega, hT]
      exact w
  · intro hv hlt
    rcases g4 with ⟨k1, -⟩ | ⟨k1, t, k2, k3, k4⟩
    · exact absurd (by simpa [fitsCell] using k1 : v ≥ 0x40000000 ∧ v < 0x4000ff00).1 hv
    · unfold TailWord at k4
      rw [ite_eq_right hv] at k4
      obtain ⟨i0, k, i1, i2, i3⟩ := k4
      have hoB : ((sPool ir (drvInp plan)).cb.bytes.size + grp + 512 + 4 * t).toUInt32.toNat =
          (sPool ir (drvInp plan)).cb.bytes.size + grp + 512 + 4 * t := by
        have i0' : _ ≤ (sEnd ir (drvInp plan)).cb.bytes.size := i0
        exact toUInt32_toNat_of_lt (by omega)
      have i2' : k < (compileX64CodeBuf ir plan).1.fixups.size := by rw [← hcc.2]; exact i2
      have i3' := i3
      rw [show (pcTablePhase ir (drvInp plan) (sDoors ir (drvInp plan)).2 (sMid ir (drvInp plan)).2.1 (sMid ir (drvInp plan)).2.2
        (sPool ir (drvInp plan))).cb.fixups = (compileX64CodeBuf ir plan).1.fixups from hcc.2] at i3'
      have w := finalizeX64CodeBuf_pcTable_x64BytesAt (targetOffs := (compileX64CodeBuf ir plan).2)
        (pcTableTargetId := (mkFixedTargets ir.numSlots).pcTable) wf i2' i3' hlt (compiled_valid h _ hlt).1
        (by rw [hid]; exact L.lt) (by rw [hid]; exact L.valid.1)
      dsimp only at w
      rw [hoB, hid, table_rigid L.wf xb hcc wf hW (by omega), ← hT] at w
      refine ⟨grp, _, hgrp, dir, cell _ k3, .inr ⟨by rw [large t k2]; omega, ?_⟩⟩
      rw [large t k2, show finalAt ir plan (ir.numSlots + 7) + grp + 512 + 4 * (0xff00 + t - 0xff00) =
        finalAt ir plan (ir.numSlots + 7) + ((sPool ir (drvInp plan)).cb.bytes.size + grp + 512 + 4 * t -
          (sPool ir (drvInp plan)).cb.bytes.size) by omega]
      have e4 := bytes4 (Int32.ofInt ((finalAt ir plan v.toNat : Int) - (finalAt ir plan (ir.numSlots + 7) : Int))).toUInt32
      exact e4 ▸ w

/-- **A block's first slot in the table**: the entry has its sign bit set, and added to the table's address it is
    the address of the block's code. These are the two facts `callReg_live` asks for a leader. -/
theorem compiled_pcEntry_leader (h : DriverFits ir plan) (hcr : plan.hasCallReg = true) {pc : Nat} (hpc : pc < ir.numSlots)
    (hv : ¬ tableValue ir plan pc ≥ 0x40000000) (hs : (tableValue ir plan pc).toNat < ir.numSlots)
    (hlt : finalAt ir plan (tableValue ir plan pc).toNat < finalAt ir plan (ir.numSlots + 7)) (base : ZellicX86.Addr) :
    ∃ e, X64OpSimCall.PcEntry (compileX64 ir plan).code (finalAt ir plan (ir.numSlots + 7)) pc e ∧ e.msb = true ∧
      e.signExtend 64 + base.add (finalAt ir plan (ir.numSlots + 7)) =
        base.add (finalAt ir plan (tableValue ir plan pc).toNat) := by
  have L := compiled_pcTable h hcr (by omega)
  have hT : finalAt ir plan (ir.numSlots + 7) < 2 ^ 31 := Nat.lt_trans L.inside h.image
  have hid : (tableValue ir plan pc).toNat < (compileX64CodeBuf ir plan).2.size := by
    have := L.lt
    omega
  refine ⟨_, (compiled_pcEntry h hcr hpc).2 hv hid, ?_, ?_⟩
  · generalize finalAt ir plan (tableValue ir plan pc).toNat = K at hlt
    generalize finalAt ir plan (ir.numSlots + 7) = T at hlt hT
    rw [BitVec.msb_eq_toInt]
    show decide ((Int32.ofInt ((K : Int) - (T : Int))).toInt < 0) = true
    rw [Int32.toInt_ofInt_of_le (by omega) (by omega)]
    exact decide_eq_true (by omega)
  · rw [BitVec.add_comm]
    exact Trjitt.Emit.X64Stepper.rel32_target_exact base _ _ hT (by omega)

end Compiled


#trjitt_verify_axioms pcTable_groups
#trjitt_verify_axioms compiled_pcEntry
#trjitt_verify_axioms compiled_pcEntry_leader

end Trjitt.Backend.X64DriverTotal
