-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatLiveReindex

/-!
# From the empty table to the final one

`final_ok`: what `backward`, `degrees` and `settle` (or `allLive`) leave: a table within which every slot's step lies, and a list that holds every dead definition of it unless everything is live.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Live

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Ir.DeadStoreAndCopyDce (deadAt pureDefDst)

local macro_rules | `($x <<< $y) => `(ShiftLeft.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(ShiftRight.shiftRight $x $y)

/-! ## The last word of every block -/

theorem degrees_seen (B : ByteArray) (nb : UInt32) (hn : nb.toNat < 2 ^ 27) : ∀ (m : Nat) (b seen : UInt32) (D : ByteArray), nb.toNat - b.toNat = m →
    has (degrees B nb b seen D).seen 7 = true → has seen 7 = true ∧ ∀ c, b.toNat ≤ c → c < nb.toNat → has (wordOf B c 28) 7 = true := by
  intro m
  induction m with
  | zero =>
    intro b seen D e h
    unfold degrees at h
    rw [ite_eq_right (by rw [UInt32.lt_iff_toNat_lt]; omega)] at h
    exact ⟨h, fun c h1 h2 => by omega⟩
  | succ m ih =>
    intro b seen D e h
    unfold degrees at h
    have hb : b.toNat < nb.toNat := by omega
    rw [ite_eq_left (UInt32.lt_iff_toNat_lt.mpr hb)] at h
    have h1 : (b + 1).toNat = b.toNat + 1 := succ_nat (by omega)
    obtain ⟨k1, k2⟩ := ih (b + 1) _ _ (by omega) h
    rw [has_and, fld_eq B (by omega) (by decide), Bool.and_eq_true] at k1
    refine ⟨k1.1, fun c c1 c2 => ?_⟩
    by_cases ec : c = b.toNat
    · rw [ec]; exact k1.2
    · exact k2 c (by omega) c2

/-! ## Everything live -/

theorem get_ofFn (n : Nat) (f : Fin n → UInt8) (i : Nat) (h : i < n) : (ByteArray.mk (Array.ofFn f)).get! i = f ⟨i, h⟩ := by
  show (Array.ofFn f)[i]! = _
  rw [getElem!_pos _ _ (by rw [Array.size_ofFn]; exact h), Array.getElem_ofFn]
theorem size_allLive (L : ByteArray) : (allLive L).size = L.size := by unfold allLive; exact Array.size_ofFn
theorem allLive_val {L : ByteArray} {n : Nat} (h : L.size = 2 * n + 48) (k : Nat) : lv (allLive L) k = if k < n then 0x7FF else 0 := by
  unfold lv baReadU16LE
  rw [size_allLive]
  by_cases hs : 2 * k + 2 ≤ L.size
  · rw [ite_eq_left hs]; unfold allLive
    rw [get_ofFn _ _ _ (by omega), get_ofFn _ _ _ (by omega)]; dsimp only
    by_cases hk : k < n
    · rw [ite_eq_left hk, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; decide
    · rw [ite_eq_right hk, ite_eq_left (by omega), ite_eq_left (by omega)]; decide
  · rw [ite_eq_right hs, ite_eq_right (by omega)]; rfl
theorem allLive_shape {L : ByteArray} {n : Nat} (h : L.size = 2 * n + 48) : Shape n (allLive L) where
  size := (size_allLive L).trans h
  over k hk := by rw [allLive_val h, ite_eq_right (by omega)]
  small k := by rw [allLive_val h]; split <;> decide

/-! ## The empty table -/

theorem fresh_size {n : UInt32} (h : n.toNat < 2 ^ 27) : (fresh (n <<< 1) 6).size = 2 * n.toNat + 48 := by
  have : (n <<< 1).toNat = 2 * n.toNat := by rw [dbl_nat, Nat.mod_eq_of_lt (by omega)]
  rw [size_fresh _ _ (by rw [this]; show _ + 8 * 6 < _; omega), this]; rfl
theorem fresh_val (a b : UInt32) (k : Nat) : lv (fresh a b) k = 0 := by
  unfold lv baReadU16LE; rw [get_fresh, get_fresh]; split <;> rfl

section
variable {p : PackedIrProg} (h : Plain 27 p) {x : UInt8} {B H : ByteArray} {nb : UInt32} (o : Outline p B nb.toNat) (hw : Clear B nb.toNat 0xC0)
include h o hw

theorem Back.start {dead0 : ByteArray} (h0 : dead0.size = 0) : Back p x B nb.toNat (fresh (p.numSlots.toUInt32 <<< 1) 6) dead0 B 0 [] [] := by
  have hN := o.count h.lt
  have hn := num_nat h.toSized
  have clr : ∀ b < nb.toNat, has (wordOf B b 28) 6 = false ∧ has (wordOf B b 28) 7 = false := fun b hb => by
    have e := hw b hb
    have k : ∀ r, has (wordOf B b 28) r = true → has 0xC0 r = true → False := fun r h1 h2 => by
      have := congrArg (has · r) e
      simp only [has_and, h1, h2, has_zero, Bool.and_self] at this; cases this
    exact ⟨Bool.eq_false_iff.mpr fun c => k 6 c (by decide), Bool.eq_false_iff.mpr fun c => k 7 c (by decide)⟩
  have no : ∀ b < nb.toNat, has (wordOf B b 28) 7 = true → False := fun b hb e => by rw [(clr b hb).2] at e; cases e
  refine ⟨⟨⟨?_, fun k _ => fresh_val _ _ k, fun k => by rw [fresh_val]; decide⟩, fun q _ => ?_⟩, .refl _ _, .nil h0, .nil, ⟨.nil, .nil, fun _ h => absurd h List.not_mem_nil, fun b hb => ?_⟩,
    fun _ h => absurd h List.not_mem_nil, fun _ _ _ k _ _ => fresh_val _ _ k, fun b hb e => (no b hb e).elim, fun b hb e => (no b hb e).elim, fun b hb e => (no b hb e).elim, fun _ h => absurd h List.not_mem_nil⟩
  · rw [fresh_size (by rw [hn]; exact h.lt), hn]
  · rw [fresh_val]; intro r hr; rw [has_zero] at hr; cases hr
  · rw [(clr b hb).1]; exact ⟨fun h => absurd h (by decide), fun h => absurd h List.not_mem_nil⟩

/-- **The final table**, for the program after `chains`. -/
theorem final_ok (hl : Links p B H nb.toNat) (order : ByteArray) {dead0 : ByteArray} (h0 : dead0.size = 0) (D : ByteArray) {s : ByteArray} (hs : Chained p s) :
    let r := backward p.slots (effects.push x) order nb nb 0 0 0 (fresh (p.numSlots.toUInt32 <<< 1) 6) dead0 B 0
    let d := degrees r.B nb 0 0xFFFFFFFF D
    let L := if d.seen &&& 128 == 0 then allLive r.L else settle s (effects.push x) H nb 0xFFFFFFFF 0 r.wait r.B r.L
    SameTable r.B B nb.toNat ∧ Shape p.numSlots L ∧ (∀ k : UInt32, k.toNat < p.numSlots → Sat s (effects.push x) p.numSlots L k) ∧
      ∃ ds, Lists r.dead ds ∧ ds.Nodup ∧ (∀ q ∈ ds, q.toNat < p.numSlots ∧ (pureDefDst ((withSlots p s).getSlot q.toNat)).toNat < 10) ∧
        ((∀ k : UInt32, k.toNat < p.numSlots → Dead (withSlots p s) L k.toNat → k ∈ ds) ∨ ∀ k < p.numSlots, lv L k = 0x7FF) := by
  obtain ⟨ds, ws, g⟩ := backward_ok h o (x := x) order nb.toNat nb _ dead0 B 0 [] [] rfl (Back.start h o hw h0)
  dsimp only at g ⊢
  generalize backward p.slots (effects.push x) order nb nb 0 0 0 (fresh (p.numSlots.toUInt32 <<< 1) 6) dead0 B 0 = r at g ⊢
  have mem : ∀ q ∈ ds, q.toNat < p.numSlots ∧ (pureDefDst ((withSlots p s).getSlot q.toNat)).toNat < 10 := fun q hq => by
    rw [reindex_pure (hs.rel.slotRel q.toNat)]
    obtain ⟨a, b, hb, _, _, k2⟩ := g.mem q hq
    have := o.below hb; exact ⟨by omega, a⟩
  have all : ∀ L' : ByteArray, L'.size = 2 * p.numSlots + 48 → Shape p.numSlots (allLive L') ∧ (∀ k : UInt32, k.toNat < p.numSlots → Sat s (effects.push x) p.numSlots (allLive L') k) ∧
      ∀ k < p.numSlots, lv (allLive L') k = 0x7FF := fun L' hs => by
    refine ⟨allLive_shape hs, fun k hk => ?_, fun k hk => by rw [allLive_val hs, ite_eq_left hk]⟩
    unfold Sat; rw [allLive_val hs, ite_eq_left hk]
    intro r hr
    have := (small_iff _).mp (stepF_small s (effects.push x) k (tab_small (allLive L') p.numSlots) (exit_small h x)) r
    rw [has_all]
    by_cases h11 : r < 11
    · exact decide_eq_true h11
    · rw [this (by omega)] at hr; cases hr
  refine ⟨g.same, ?_⟩
  split
  · obtain ⟨a1, a2, a3⟩ := all r.L g.fine.size
    exact ⟨a1, a2, ds, g.lists, g.nodup, mem, .inr a3⟩
  · rename_i hseen
    have hs7 : has (degrees r.B nb 0 0xFFFFFFFF D).seen 7 = true := by rw [← test128]; simpa using hseen
    have marked := (degrees_seen r.B nb (o.count h.lt) _ 0 _ D rfl hs7).2
    have hP := chained_plain h hs
    have oP := Outline.chained h hs o
    have g2 : Round (withSlots p s) x B H nb.toNat r.L r.L r.B r.wait 0 ws :=
      ⟨g.fine.chained h hs, .refl _, g.same, g.waits, fun b hb k k1 k2 => (g.sat b hb (marked b (Nat.zero_le _) hb) k k1 k2).imp (Sat.chained h hs (by have := o.below hb; omega)) fun ⟨a, b⟩ => ⟨a, .inl b⟩⟩
    rcases settle_ok hP oP (hs.flow.links hl) r.L _ 0xFFFFFFFF 0 r.wait r.B r.L ws rfl g2 with ⟨L', hs, e⟩ | ⟨f, le, sat⟩
    · rw [e]; obtain ⟨a1, a2, a3⟩ := all L' hs
      exact ⟨a1, a2, ds, g.lists, g.nodup, mem, .inr a3⟩
    · refine ⟨f.toShape, sat, ds, g.lists, g.nodup, mem, .inl fun k hk hd => ?_⟩
      obtain ⟨b, hb, k1, k2⟩ := o.cover hk
      exact g.dead b hb (marked b (Nat.zero_le _) hb) k k1 k2 ((Dead.chained hs).mp (hd.before le))

end

/-! ## The equations of `LiveOk` -/

/-- What one operation adds to the flags of a program. -/
def flagOf (op : IrOpView) (fl : ProgFlags) : ProgFlags :=
  match op with
  | .callImm _ => { fl with hasCallImm := true }
  | .callReg _ => { fl with hasCallReg := true }
  | .macroOp _ _ _ _ _ _ _ _ _ _ | .fusedCmpBranch _ _ _ _ _ _ _ _ _ => { fl with hasMacroOp := true }
  | _ => fl
theorem scan_loop {p' p : PackedIrProg} (n : Nat) (h : ∀ q < n, ∀ fl, flagOf (p'.getSlot q) fl = flagOf (p.getSlot q) fl) :
    ∀ rem i fl, i + rem ≤ n → scanProgFlagsLoop p' rem i fl = scanProgFlagsLoop p rem i fl
  | 0, _, _, _ => rfl
  | rem + 1, i, fl, hi => by
    show scanProgFlagsLoop p' rem (i + 1) (flagOf (p'.getSlot i) fl) = scanProgFlagsLoop p rem (i + 1) (flagOf (p.getSlot i) fl)
    rw [h i (by omega), scan_loop n h rem _ _ (by omega)]
theorem scan_eq {p' p : PackedIrProg} (hn : p'.numSlots = p.numSlots) (h : ∀ q < p.numSlots, ∀ fl, flagOf (p'.getSlot q) fl = flagOf (p.getSlot q) fl) : scanProgFlags p' = scanProgFlags p := by
  unfold scanProgFlags; rw [hn]; exact scan_loop p.numSlots h _ _ _ (by omega)
theorem exit_congr {p' p : PackedIrProg} (h : scanProgFlags p' = scanProgFlags p) : exitMask p' = exitMask p := by unfold exitMask; rw [h]

/-- `slotLiveReq` with the operation as an argument. -/
def reqOp (n : Nat) (ex : UInt16) (L : ByteArray) (pc : Nat) (op : IrOpView) : UInt16 :=
  let (u, d) := liveSlotUseDef ex op
  let outM : UInt16 := match op with
    | .empty | .exit => 0
    | .ja off => getSlotLive L n (jumpTargetPc pc off)
    | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off => getSlotLive L n (jumpTargetPc pc off) ||| getSlotLive L n (pc + 1)
    | .callImm tgt => getSlotLive L n tgt.toNat
    | .callSyscall _ | .callReg _ | .fusedCmpBranch _ _ _ _ _ _ _ _ _ | .macroOp _ _ _ _ _ _ _ _ _ _ => allRegsMask
    | _ => getSlotLive L n (pc + op.slotSpan)
  (u ||| (outM &&& ~~~d)) &&& allRegsMask
theorem req_eq (p : PackedIrProg) (ex : UInt16) (L : ByteArray) (pc : Nat) : slotLiveReq p ex L pc = reqOp p.numSlots ex L pc (p.getSlot pc) := rfl
theorem liveOk_of {p : PackedIrProg} (h : Plain 27 p) (hm : (scanProgFlags p).hasMacroOp = false) {x : UInt8} (hx : x.toUInt16 = exitMask p) {L : ByteArray} (hs : Shape p.numSlots L)
    (sat : ∀ k : UInt32, k.toNat < p.numSlots → Sat p.slots (effects.push x) p.numSlots L k) : LiveOk p L := by
  have hn := h.lt
  have key : ∀ q : UInt32, q.toNat < p.numSlots → Sub (stepF p.slots (effects.push x) (tab L p.numSlots) q) (tab L p.numSlots q) := fun q hq => by
    rw [tab_eq hs q, ite_eq_left hq]; exact sat q hq
  refine ⟨by have := hs.size; omega, fun q hq => ?_, fun q h1 h2 => ?_, fun q hq => ?_⟩
  · have e : q.toUInt32.toNat = q := nat_u32 (by omega)
    rw [liveAt_low _ _ (by omega), e, live_eq hs, ite_eq_left hq]
  · have e : q.toUInt32.toNat = q := nat_u32 (by omega)
    rw [liveAt_low _ _ (by omega), e]; exact hs.over q h1
  · have e : q.toUInt32.toNat = q := nat_u32 (by omega)
    have := solved_slot h (q := q.toUInt32) (by omega) hm hx key
    rw [e] at this; exact this

end Trjitt.Ir.FlatOptimizer.Live
