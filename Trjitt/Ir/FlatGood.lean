-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatWalks
import Trjitt.Ir.FlatWords

/-! # `walks` as a whole -/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Backend.Reach (Strides HeadsWf)

/-- What one operation adds to the flags. -/
def flagStep (fl : ProgFlags) : IrOpView → ProgFlags
  | .callImm _ => { fl with hasCallImm := true }
  | .callReg _ => { fl with hasCallReg := true }
  | .macroOp _ _ _ _ _ _ _ _ _ _ | .fusedCmpBranch _ _ _ _ _ _ _ _ _ => { fl with hasMacroOp := true }
  | _ => fl

theorem flagLoop_step (p : PackedIrProg) (r i : Nat) (fl : ProgFlags) : scanProgFlagsLoop p (r + 1) i fl = scanProgFlagsLoop p r (i + 1) (flagStep fl (p.getSlot i)) := by
  show scanProgFlagsLoop p r (i + 1) _ = _
  congr 1

theorem flagStep_macro (fl : ProgFlags) {op : IrOpView} (h : tagNo op ≤ 27) : (flagStep fl op).hasMacroOp = fl.hasMacroOp := by
  cases op <;> first | rfl | exact absurd h (by simp only [tagNo]; decide)

theorem flagStep_none (fl : ProgFlags) {op : IrOpView} (h : tagNo op ≤ 27) (hc : op.isCall = false) : flagStep fl op = fl := by
  cases op <;> first | rfl | exact absurd h (by simp only [tagNo]; decide) | cases hc

theorem flags_of_flow {p' p : PackedIrProg} (f : FlowEq p' p) (hs : ∀ q < p.numSlots, tagNo (p.getSlot q) ≤ 27) :
    scanProgFlags p' = scanProgFlags p ∧ (scanProgFlags p).hasMacroOp = false := by
  have loop : ∀ rem i fl, i + rem ≤ p.numSlots → fl.hasMacroOp = false → scanProgFlagsLoop p' rem i fl = scanProgFlagsLoop p rem i fl ∧ (scanProgFlagsLoop p rem i fl).hasMacroOp = false := by
    intro rem
    induction rem with
    | zero => intro i fl _ h; exact ⟨rfl, h⟩
    | succ r ih =>
      intro i fl hi hm
      have t0 := hs i (by omega)
      have e : flagStep fl (p'.getSlot i) = flagStep fl (p.getSlot i) := by
        cases hc : (p.getSlot i).isCall with
        | true => rw [(f.at_ i).call (.inr hc)]
        | false => rw [flagStep_none fl t0 hc, flagStep_none fl ((f.at_ i).top t0) ((f.isCall i).trans hc)]
      rw [flagLoop_step, flagLoop_step, e]
      exact ih (i + 1) _ (by omega) ((flagStep_macro fl t0).trans hm)
  unfold scanProgFlags
  rw [f.hdr.numSlots_eq]
  exact loop p.numSlots 0 {} (by omega) rfl

theorem Plain.tagNo_le {p : PackedIrProg} (h : Plain 27 p) (q : Nat) (hq : q < p.numSlots) : tagNo (p.getSlot q) ≤ 27 := by
  have a := h.tags q hq
  rw [(h.at_ q hq).tag] at a
  exact UInt8.le_iff_toNat_le.mpr (by have := UInt32.le_iff_toNat_le.mp a; rwa [UInt8.toNat_toUInt32] at this)

/-- The leaders of the input among the bytes that `walks` starts from. -/
theorem copy_extract (l : ByteArray) (z : ByteArray) (h : l.size ≤ z.size) : (l.copySlice 0 z 0 l.size).extract 0 l.size = l ∧ (l.copySlice 0 z 0 l.size).size = z.size := by
  have h : l.data.size ≤ z.data.size := h
  have e : (l.copySlice 0 z 0 l.size).data = z.data.extract 0 0 ++ l.data.extract 0 (0 + l.data.size) ++ z.data.extract (0 + min l.data.size (l.data.size - 0)) z.data.size := rfl
  constructor
  · apply ByteArray.ext
    rw [ByteArray.data_extract, e]
    show Array.extract _ 0 l.data.size = l.data
    apply Array.ext
    · simp only [Array.size_extract, Array.size_append]; omega
    · intro i h1 h2
      rw [Array.getElem_extract, Array.getElem_append_left (by simp only [Array.size_extract, Array.size_append]; omega)]
      simp
  · show (l.copySlice 0 z 0 l.size).data.size = z.data.size
    rw [e]; simp only [Array.size_extract, Array.size_append]; omega

theorem sizeOf_set {n : Nat} (hn : n < 2 ^ 27) : (setSize n.toUInt32).toNat = (n + 63) / 64 * 8 := by
  have e : n.toUInt32.toNat = n := Nat.mod_eq_of_lt (by omega)
  show (HShiftLeft.hShiftLeft (HShiftRight.hShiftRight (n.toUInt32 + 63) (6 : UInt32)) (3 : UInt32)).toNat = _
  rw [UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight, SlabCursor.u32_add_toNat (k := 63) (by rw [e]; show n + 63 < _; omega), e]
  show ((n + 63) >>> 6) <<< 3 % 2 ^ 32 = _
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega

theorem fresh_size (n k : UInt32) (h : n.toNat + 8 * k.toNat < 2 ^ 32) (hk : k.toNat < 2 ^ 29) : (fresh n k).size = n.toNat + 8 * k.toNat := by
  unfold fresh
  rw [zeroByteArray_size]
  have e : (HShiftLeft.hShiftLeft k (3 : UInt32)).toNat = 8 * k.toNat := by
    rw [UInt32.toNat_shiftLeft]; show k.toNat <<< 3 % 2 ^ 32 = _; rw [Nat.shiftLeft_eq]; omega
  show (n + HShiftLeft.hShiftLeft k (3 : UInt32)).toNat = _
  rw [SlabCursor.u32_add_toNat (by rw [e]; exact h), e]

/-! ## The stages behind the table -/

/-- What `tables_ok` says of the program `q` with its public entries. -/
structure Tabled (q : PackedIrProg) (t : Tables) : Prop where
  blocks : Blocks q t.B t.nb.toNat
  links  : Links q t.B t.H t.nb.toNat
  clear  : Clear t.B t.nb.toNat 0xF8
  le     : t.nb.toNat ≤ q.numSlots
  main   : t.main = none32 ∨ t.main.toNat < t.nb.toNat

/-- Bit 3 of the last word may change, nothing else. -/
structure Marks3 (B' B : ByteArray) (nb : Nat) : Prop where
  size : B'.size = B.size
  rest : ∀ b < nb, ∀ k, k % 4 = 0 → k ≤ 24 → wordOf B' b k = wordOf B b k
  last : ∀ b < nb, wordOf B' b 28 &&& 0xFFFFFFF7 = wordOf B b 28 &&& 0xFFFFFFF7

theorem Marks3.trans {a b c : ByteArray} {nb : Nat} (h : Marks3 a b nb) (k : Marks3 b c nb) : Marks3 a c nb :=
  ⟨h.size.trans k.size, fun x hx j h1 h2 => (h.rest x hx j h1 h2).trans (k.rest x hx j h1 h2), fun x hx => (h.last x hx).trans (k.last x hx)⟩

theorem mask_or8 (x : UInt32) : (x ||| 8) &&& 0xFFFFFFF7 = x &&& 0xFFFFFFF7 := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have k : ∀ j : Fin 32, ((8#32).getLsbD j.val && (0xFFFFFFF7#32).getLsbD j.val) = false := by decide
  have k := k ⟨i, hi⟩
  show ((x.toBitVec ||| 8#32) &&& 0xFFFFFFF7#32).getLsbD i = (x.toBitVec &&& 0xFFFFFFF7#32).getLsbD i
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_and, Bool.and_or_distrib_right, k, Bool.or_false]

theorem entered_marks {q : PackedIrProg} {t : Tables} (h : Tabled q t) (hq : q.numSlots < 2 ^ 27) : Marks3 (entered t).B t.B t.nb.toNat := by
  unfold entered
  split
  · exact ⟨rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  · rename_i hm
    have hm : t.main.toNat < t.nb.toNat := h.main.resolve_left fun e => hm (by rw [e]; rfl)
    have hs := h.blocks.size
    have hle := h.le
    have hb : t.main.toNat < 2 ^ 27 := by omega
    refine ⟨size_put .., fun b _ k h4 hk => wordOf_put_ne t.B _ hb (by decide) (by decide) b k (by omega) h4 (.inr (by show k ≠ 28; omega)), fun b hb' => ?_⟩
    have e := wordOf_put (k := 28) t.B (fld t.B t.main 28 ||| 8) hb (by decide) (by decide) (by omega) b 28 (by decide) (by decide)
    show wordOf (put t.B t.main 28 (fld t.B t.main 28 ||| 8)) b 28 &&& _ = _
    rw [e]
    split
    · rename_i h1; rw [mask_or8, fld_eq t.B hb (by decide), h1.1]; rfl
    · rfl

theorem Marks3.same {B' B : ByteArray} {nb : Nat} (h : Marks3 B' B nb) : SameTable B' B nb :=
  ⟨h.size, fun b hb => ⟨h.rest b hb 0 rfl (by decide), h.rest b hb 4 rfl (by decide)⟩, fun b hb => and_of_mask (h.last b hb) (by decide)⟩

theorem SameTable.trans {a b c : ByteArray} {nb : Nat} (h : SameTable a b nb) (k : SameTable b c nb) : SameTable a c nb :=
  ⟨h.size.trans k.size, fun x hx => ⟨(h.ends x hx).1.trans (k.ends x hx).1, (h.ends x hx).2.trans (k.ends x hx).2⟩, fun x hx => (h.flags x hx).trans (k.flags x hx)⟩

theorem Clear.sub {B : ByteArray} {nb : Nat} {m k : UInt32} (h : Clear B nb m) (hk : k &&& m = k) : Clear B nb k := fun b hb => by
  have := and_of_mask (a := wordOf B b 28) (b := 0) (m := m) (k := k) (by rw [h b hb, UInt32.zero_and]) hk
  rw [this, UInt32.zero_and]

theorem exit_mask {p : PackedIrProg} {flags : UInt32} (h : FlagsOk p flags) : (if (flags &&& 3 != 0) = true then (0x3F : UInt8) else 1).toUInt16 = exitMask p := by
  unfold exitMask
  have hc := h.calls
  by_cases e : flags &&& 3 = 0
  · have : (scanProgFlags p).hasIntCalls = false := by cases x : (scanProgFlags p).hasIntCalls with | false => rfl | true => exact absurd e (hc.mpr x)
    rw [this, e]; rfl
  · rw [hc.mp e, ite_eq_left (by simpa using e)]; rfl

/-- `D` depends on the starts and the low bits of the last words alone. -/
theorem degrees_same (B' B : ByteArray) (nb : UInt32) (hnb : nb.toNat < 2 ^ 27) (h : SameTable B' B nb.toNat) : ∀ (k : Nat) (b x y : UInt32) (D : ByteArray), nb.toNat - b.toNat = k →
    (degrees B' nb b x D).D = (degrees B nb b y D).D := by
  intro k
  induction k with
  | zero =>
    intro b x y D hk
    have hge : ¬ b < nb := fun e => by have := UInt32.lt_iff_toNat_lt.mp e; omega
    rw [degrees.eq_def B' nb b x D, degrees.eq_def B nb b y D, ite_eq_right hge, ite_eq_right hge]
  | succ k ih =>
    intro b x y D hk
    have hlt : b < nb := UInt32.lt_iff_toNat_lt.mpr (by omega)
    have hb : b.toNat < nb.toNat := by omega
    have e28 := h.flags _ hb
    have w0 : fld B' b 0 = fld B b 0 := by rw [fld_eq _ (by omega) (by decide), fld_eq _ (by omega) (by decide)]; exact (h.ends _ hb).1
    have w3 : fld B' b 28 &&& 3 = fld B b 28 &&& 3 := by rw [fld_eq _ (by omega) (by decide), fld_eq _ (by omega) (by decide)]; exact and_of_mask e28 (by decide)
    have w4 : fld B' b 28 &&& 4 = fld B b 28 &&& 4 := by rw [fld_eq _ (by omega) (by decide), fld_eq _ (by omega) (by decide)]; exact and_of_mask e28 (by decide)
    rw [degrees.eq_def B' nb b x D, degrees.eq_def B nb b y D, ite_eq_left hlt, ite_eq_left hlt]
    dsimp only
    rw [w0, w3, w4]
    exact ih _ _ _ _ (by rw [succ_nat (by omega)]; omega)

theorem withSlots_twice (p : PackedIrProg) (a b : ByteArray) : withSlots (withSlots p a) b = withSlots p b := rfl

/-- Everything behind the table. `q`: the program with its public entries. -/
theorem rest_good (q : PackedIrProg) (h : Plain 19 q) (hsm : q.numSlots < 2 ^ 24) (hb : q.leaders.numBits = q.numSlots ∧ q.leaders.bytes.size = (q.numSlots + 7) / 8) (first : Starts) (hf : FlagsOk q first.flags)
    (t : Tables) (ht : Tabled q t) (d : Order) (hd : Marks3 d.B t.B t.nb.toNat) :
    let m := rear q.version q.cfg q.entryPc q.numSlots.toUInt32 q.slots q.leaders.bytes first.flags t d
    Good { q with slots := m.s, leaders := ⟨q.numSlots, m.lead⟩ } q := by
  intro m
  let n := q.numSlots.toUInt32
  let C : Ctx := { order := d.order, nb := t.nb, least := (FusedPipeline.frameMin q.version q.cfg).toInt32.toUInt32, manual := q.version.manualStackFrameBump, r10Win := !q.cfg.enableStackFrameGaps
                   swap := q.version.swapSubImm, callx := first.flags &&& 2 != 0 }
  have hC : CtxOf q t.nb.toNat C := ⟨rfl, rfl, rfl, rfl, rfl, fun hx => by simpa [C] using hf.callx.mpr hx⟩
  let f := forward C 0 0 0 0 0 0 0 0 0 q.slots (fresh 144 5) (ByteArray.emptyWithCapacity 65536) .empty d.B
  let T := effects.push (if first.flags &&& 3 != 0 then 0x3F else 1)
  let r := backward f.s T d.order t.nb t.nb 0 0 0 (fresh (n <<< 1) 6) (ByteArray.emptyWithCapacity 4096) f.B 0
  let g := degrees r.B t.nb 0 0xFFFFFFFF (fresh (n + 16) 7)
  let s := chains r.B t.nb 0 0 0 0 0 false f.s
  let L := if g.seen &&& 128 == 0 then allLive r.L else settle s T t.H t.nb 0xFFFFFFFF 0 r.wait r.B r.L
  let s' := bury r.dead L (r.dead.size.toUInt32 >>> 3) s
  have hm : m = macros { L, D := g.D, n, swap := q.version.swapSubImm, pqr := q.version.enablePqr, callx := first.flags &&& 2 != 0 } arms q.entryPc.toUInt32 0 (slot s' 0) s' q.leaders.bytes := rfl
  have hsame := hd.same
  have hblk : Blocks q d.B t.nb.toNat := ht.blocks.same (fun b hb => ⟨hd.rest b hb 20 rfl (by decide), hd.rest b hb 24 rfl (by decide)⟩) hsame
  have hclr : Clear d.B t.nb.toNat 0xF0 := fun b hb => by
    have := and_of_mask (hd.last b hb) (k := 0xF0) (by decide)
    rw [this]; exact ht.clear.sub (by decide) b hb
  obtain ⟨F, fT, fC⟩ := forward_ok q h hsm d.B t.nb hblk hclr C hC (ByteArray.emptyWithCapacity 65536) rfl
  -- after `forward`
  let p1 := withSlots q f.s
  have f1 : FlowEq p1 q := F.flow h.slots
  have h1 : Plain 27 p1 := h.up.of_flow f1 F.plain
  have o1 : Outline p1 f.B t.nb.toNat := (f1.blocks h.at_ (fun q hq => F.plain q hq) hblk).outline.same_table fT
  have l1 : Links p1 f.B t.H t.nb.toNat := (f1.links (ht.links.same hsame)).same fT
  obtain ⟨g1, m1⟩ := flags_of_flow f1 h.up.tagNo_le
  have x1 : (if (first.flags &&& 3 != 0) = true then (0x3F : UInt8) else 1).toUInt16 = exitMask p1 := by
    rw [exit_mask hf]; unfold exitMask; rw [g1]
  have m1' : (scanProgFlags p1).hasMacroOp = false := by rw [g1]; exact m1
  -- the table that `backward` leaves, whatever the slots behind it
  have c0 : Chained p1 p1.slots := ⟨WinReindexRel.refl p1, h1.at_⟩
  have rT : SameTable r.B f.B t.nb.toNat := (live_ok p1 h1 m1' f.B t.H d.order t.nb o1 l1 fC _ x1 (ByteArray.emptyWithCapacity 4096) rfl p1.slots c0).1
  have hc : Chained p1 s := chains_ok p1 h1 r.B t.nb (o1.same_table rT)
  obtain ⟨-, hL2, hbur⟩ := live_ok p1 h1 m1' f.B t.H d.order t.nb o1 l1 fC _ x1 (ByteArray.emptyWithCapacity 4096) rfl s hc
  let p2 := withSlots p1 s
  let p3 := withSlots p2 s'
  have f2 : FlowEq p2 p1 := hc.flow
  have h2 : Plain 27 p2 := h1.of_flow f2 hc.plain
  have f3 : FlowEq p3 p2 := hbur.flow h2.slots
  have h3 : Plain 27 p3 := h2.of_flow f3 hbur.plain
  have f31 := f3.trans (f2.trans f1)
  obtain ⟨-, m3⟩ := flags_of_flow (p' := p3) (p := p3) ⟨ProgHeaderEq.refl _, fun _ => .refl _⟩ h3.tagNo_le
  have hD : WaysIn p3 g.D := by
    have w := (degrees_ok q h.up d.B t.nb hblk 0xFFFFFFFF).1
    have e : g.D = (degrees d.B t.nb 0 0xFFFFFFFF (fresh (n + 16) 7)).D := degrees_same _ _ _ (by have := ht.le; have := h.lt; omega) (rT.trans fT) _ 0 _ _ _ rfl
    rw [e]; exact f31.waysIn w
  have hx : ((first.flags &&& 2 != 0) = true ↔ HasCallx p3) := by
    rw [f31.hasCallx, ← hf.callx]; simp
  have hw : ∀ x < p3.numSlots, ∀ ws wr b m n, p3.getSlot x ≠ .checkedWindow ws wr b m n := fun x hx ws wr b m n e => by
    refine (f31.at_ x).win ?_ (by rw [e]; rfl)
    have t := h.tags x hx
    rw [(h.at_ x hx).tag] at t
    intro e; rw [e] at t; exact absurd t (by decide)
  have hfin : Fused p3 L m.s m.lead := by
    have k := macros_ok p3 h3 m3 hw L hL2.size (fun x hx => ?_) hbur.live { L, D := g.D, n, swap := q.version.swapSubImm, pqr := q.version.enablePqr, callx := first.flags &&& 2 != 0 }
      ⟨rfl, rfl, rfl, rfl, hx⟩ hD hb
    · rw [hm]; exact k
    · by_cases hlt : x < p2.numSlots
      · exact hL2.mask x hlt
      · rw [hL2.over x (Nat.le_of_not_lt hlt) hx]
        unfold getSlotLive
        rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact fun e => hlt e.1)]; rfl
  have k : Kept p3 q := hbur.kept.trans (hc.kept.trans F.kept)
  exact {
    hdr := hfin.header.trans k.hdr
    entry := k.entry
    wf := fun w => hfin.wf (k.wf w)
    opWf := fun w => hfin.opWf (k.opWf w)
    ir := fun w => by
      obtain ⟨w3, fr⟩ := k.ir w (h.fresh w)
      exact (hfin.kept fun x hx => fr x hx).2 w3
    sound := fun sys hs fuel vm e => (hfin.sound sys hs fuel vm (e.transport k.entry)).trans (k.sound sys hs fuel vm e) }

end Trjitt.Ir.FlatOptimizer
