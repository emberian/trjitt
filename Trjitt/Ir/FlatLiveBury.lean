-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatLiveEnd
import Trjitt.Ir.FlatLiveSound

/-!
# Dead definitions become `nop`s

`buried_ok`: `bury` over a list that names pure definitions, and every dead one of them unless everything is live.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Live

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Ir.IrOpView (byte2)
open Trjitt.Ir.DeadStoreAndCopyDce (deadAt pureDefDst isPureAlu64Op isPureAlu32Op)

local macro_rules | `($x <<< $y) => `(ShiftLeft.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(ShiftRight.shiftRight $x $y)

/-- The two words of slot `q`. -/
def words (s : ByteArray) (q : Nat) : UInt64 × UInt64 := (baReadU64LE s (16 * q), baReadU64LE s (16 * q + 8))
def putSlot (s : ByteArray) (q : UInt32) (a b : UInt64) : ByteArray := w64 (w64 s (q <<< 4) a) ((q <<< 4) + 8) b
theorem size_putSlot (s : ByteArray) (q : UInt32) (a b : UInt64) : (putSlot s q a b).size = s.size := by unfold putSlot; rw [size_w64, size_w64]
theorem words_putSlot (s : ByteArray) (q : UInt32) (a b : UInt64) (hq : q.toNat < 2 ^ 27) (hs : 16 * q.toNat + 16 ≤ s.size) (k : Nat) :
    words (putSlot s q a b) k = if k = q.toNat then (a, b) else words s k := by
  have e1 : (q <<< 4).toNat = 16 * q.toNat := shl4 (by omega)
  have e2 : ((q <<< 4) + 8).toNat = 16 * q.toNat + 8 := by rw [SlabCursor.u32_add_toNat (k := 8) (by rw [e1]; show _ + 8 < _; omega), e1]; rfl
  unfold words putSlot w64; rw [e1, e2]
  split
  · rename_i e; subst e
    rw [baReadU64LE_write_disjoint _ _ _ _ (by omega), baReadU64LE_write_self _ _ _ (by omega), baReadU64LE_write_self _ _ _ (by rw [baWriteU64LE_size]; omega)]
  · rw [baReadU64LE_write_disjoint _ _ _ _ (by omega), baReadU64LE_write_disjoint _ _ _ _ (by omega), baReadU64LE_write_disjoint _ _ _ _ (by omega), baReadU64LE_write_disjoint _ _ _ _ (by omega)]
theorem raw_words (p : PackedIrProg) {s : ByteArray} (h : s.size = 16 * p.numSlots) {q : Nat} (hq : q < p.numSlots) : (withSlots p s).getSlotRaw q = words s q := raw_eq (withSlots p s) q (by show _ ≤ s.size; omega)

theorem pure_dst (op : IrOpView) (h : (pureDefDst op).toNat < 10) : dstOf op.encodeSlot.1 = (pureDefDst op).toUInt32 := by
  have key : ∀ (d : UInt8) (b : Bool), byte2 op.encodeSlot.1 = d → (pureDefDst op = if (b && decide (d.toNat < 10)) = true then d else 0xFF) → dstOf op.encodeSlot.1 = (pureDefDst op).toUInt32 := fun d b hd hp => by
    rw [dst_eq, hd]; rw [hp] at h ⊢; split at h
    · rename_i hc; rw [ite_eq_left hc]
    · exact absurd h (by decide)
  cases op with
  | alu64Imm a d | alu64Reg a d => exact key d (isPureAlu64Op a) (by simp only [IrOpView.encodeSlot, IrOpView.byte2_packLo]) rfl
  | alu32Imm a d | alu32Reg a d => exact key d (isPureAlu32Op a) (by simp only [IrOpView.encodeSlot, IrOpView.byte2_packLo]) rfl
  | endian k d => exact key d true (by simp only [IrOpView.encodeSlot, IrOpView.byte2_packLo]) (by simp only [pureDefDst, Bool.true_and, decide_eq_true_eq])
  | _ => exact absurd h (by simp only [pureDefDst]; decide)

theorem bury_step (dead L : ByteArray) (k : UInt32) (s : ByteArray) (hk : ¬ k = 0) (q : UInt32) (hq : r32 dead ((k - 1) <<< 3) = q) :
    bury dead L k s = if (liveAt L (q + 1) &&& bitR (dstOf (r64 s (q <<< 4))) == 0) = true then bury dead L (k - 1) (putSlot s q 0x0113 0) else bury dead L (k - 1) s := by
  subst hq
  conv => lhs; unfold bury
  rw [dite_eq_right hk]; rfl

section
variable {P : PackedIrProg} (hP : P.slots.size = 16 * P.numSlots) (hn : P.numSlots < 2 ^ 27) (hc : ∀ q < P.numSlots, PlainAt P q) {L dead : ByteArray} {ds : List UInt32} (hl : Lists dead ds)
  (hd : ds.Nodup) (hp : ∀ q ∈ ds, q.toNat < P.numSlots ∧ (pureDefDst (P.getSlot q.toNat)).toNat < 10)
include hP hn hc hl hd hp

theorem bury_walk : ∀ (m : Nat) (k : UInt32) (s : ByteArray), k.toNat = m → m ≤ ds.length → s.size = P.slots.size → (∀ i (h : i < ds.length), i < m → words s ds[i].toNat = words P.slots ds[i].toNat) →
    let r := bury dead L k s
    r.size = P.slots.size ∧ (∀ q < P.numSlots, words r q = words s q ∨ (words r q = (0x0113, 0) ∧ Dead P L q)) ∧
      ∀ i (h : i < ds.length), i < m → Dead P L ds[i].toNat → words r ds[i].toNat = (0x0113, 0) := by
  intro m
  induction m with
  | zero =>
    intro k s e _ hs _
    unfold bury; rw [dite_eq_left (UInt32.toNat_inj.mp e)]
    exact ⟨hs, fun _ _ => .inl rfl, fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro k s e hm hs hsame
    have hk : ¬ k = 0 := fun e0 => by rw [e0] at e; cases e
    have hj : (k - 1).toNat = m := by rw [pred_nat (by omega)]; omega
    have hlen : ds.length ≤ P.numSlots := nodup32_below _ _ hd fun a ha => (hp a ha).1
    have hread : r32 dead ((k - 1) <<< 3) = ds[m] := by
      show baReadU32LE dead ((k - 1) <<< 3).toNat = _
      rw [shl3 (by omega), hj]; exact hl.at_ m (by omega)
    obtain ⟨hqn, hpure⟩ := hp ds[m] (List.getElem_mem _)
    have distinct : ∀ i (h : i < ds.length), i < m → ds[i].toNat ≠ ds[m].toNat := fun i h him he => by
      exact List.pairwise_iff_getElem.mp hd i m h (by omega) him (UInt32.toNat_inj.mp he)
    dsimp only
    rw [bury_step _ _ _ _ hk _ hread]
    have hlo : dstOf (r64 s (ds[m] <<< 4)) = (pureDefDst (P.getSlot ds[m].toNat)).toUInt32 := by
      have e1 : r64 s (ds[m] <<< 4) = (words s ds[m].toNat).1 := by unfold r64 words; rw [shl4 (by omega)]
      have e2 : words P.slots ds[m].toNat = P.getSlotRaw ds[m].toNat := (raw_eq P _ (by omega)).symm
      rw [e1, hsame m (by omega) (by omega), e2, ← (hc _ hqn).code, pure_dst _ hpure]
    have hdead : (liveAt L (ds[m] + 1) &&& bitR (dstOf (r64 s (ds[m] <<< 4))) == 0) = true ↔ Dead P L ds[m].toNat := by
      have e1 : (ds[m] + 1).toNat = ds[m].toNat + 1 := succ_nat (by omega)
      rw [hlo, and_bit_zero _ _ (by rw [UInt8.toNat_toUInt32]; omega), liveAt_low _ _ (by omega), e1, UInt8.toNat_toUInt32, Bool.not_eq_true']
      exact ⟨fun h => ⟨hpure, h⟩, fun h => h.2⟩
    split
    · rename_i hcond
      have hw := words_putSlot s ds[m] 0x0113 0 (by omega) (by omega)
      obtain ⟨r1, r2, r3⟩ := ih (k - 1) (putSlot s ds[m] 0x0113 0) hj (by omega) ((size_putSlot ..).trans hs) fun i h him => by
        rw [hw, ite_eq_right (distinct i h him)]; exact hsame i h (by omega)
      have here : words (bury dead L (k - 1) (putSlot s ds[m] 0x0113 0)) ds[m].toNat = (0x0113, 0) := by
        rcases r2 _ hqn with e | ⟨e, _⟩
        · rw [e, hw, ite_eq_left rfl]
        · exact e
      refine ⟨r1, fun q hq => ?_, fun i h him hdi => ?_⟩
      · by_cases eq : q = ds[m].toNat
        · rw [eq]; exact .inr ⟨here, hdead.mp hcond⟩
        · have := r2 q hq; rwa [hw, ite_eq_right eq] at this
      · by_cases ei : i = m
        · subst ei; exact here
        · exact r3 i h (by omega) hdi
    · rename_i hcond
      obtain ⟨r1, r2, r3⟩ := ih (k - 1) s hj (by omega) hs fun i h him => hsame i h (by omega)
      refine ⟨r1, r2, fun i h him hdi => ?_⟩
      by_cases ei : i = m
      · subst ei; exact absurd (hdead.mpr hdi) hcond
      · exact r3 i h (by omega) hdi

theorem buried_ok (hm : (scanProgFlags P).hasMacroOp = false) (hs : Shape P.numSlots L) (hok : LiveOk P L)
    (hall : (∀ k : UInt32, k.toNat < P.numSlots → Dead P L k.toNat → k ∈ ds) ∨ ∀ k < P.numSlots, lv L k = 0x7FF) :
    Buried P L (bury dead L (dead.size.toUInt32 >>> 3) P.slots) := by
  have hlen : ds.length ≤ P.numSlots := nodup32_below _ _ hd fun a ha => (hp a ha).1
  have hk : (dead.size.toUInt32 >>> 3).toNat = ds.length := by
    show (HShiftRight.hShiftRight dead.size.toUInt32 (3 : UInt32)).toNat = _
    rw [UInt32.toNat_shiftRight, nat_u32 (by rw [hl.size]; omega), hl.size, show (3 : UInt32).toNat % 32 = 3 from rfl, Nat.shiftRight_eq_div_pow]; omega
  obtain ⟨r1, r2, r3⟩ := bury_walk hP hn hc hl hd hp (L := L) ds.length (dead.size.toUInt32 >>> 3) P.slots hk (Nat.le_refl _) rfl fun _ _ _ => rfl
  generalize bury dead L (dead.size.toUInt32 >>> 3) P.slots = r at r1 r2 r3 ⊢
  have hr : r.size = 16 * P.numSlots := r1.trans hP
  have raw : ∀ q < P.numSlots, words P.slots q = P.getSlotRaw q := fun q hq => (raw_eq P q (by omega)).symm
  have nopSlot : ∀ q < P.numSlots, words r q = (0x0113, 0) → (withSlots P r).getSlotRaw q = (0x0113, 0) ∧ (withSlots P r).getSlot q = .nop 1 := fun q hq e => by
    have e1 := (raw_words P hr hq).trans e
    exact ⟨e1, by unfold PackedIrProg.getSlot; rw [e1]; decide⟩
  have same : ∀ q < P.numSlots, words r q = words P.slots q → (withSlots P r).getSlotRaw q = P.getSlotRaw q ∧ (withSlots P r).getSlot q = P.getSlot q := fun q hq e => by
    have e1 := (raw_words P hr hq).trans (e.trans (raw q hq))
    exact ⟨e1, by unfold PackedIrProg.getSlot; rw [e1]⟩
  have slots : ∀ q < P.numSlots, (withSlots P r).getSlot q = P.getSlot q ∨ (deadAt P L q = true ∧ (withSlots P r).getSlot q = .nop 1) := fun q hq => by
    rcases r2 q hq with e | ⟨e, d⟩
    · exact .inl (same q hq e).2
    · exact .inr ⟨(dead_iff hs q).mpr d, (nopSlot q hq e).2⟩
  have pure_flag : ∀ op : IrOpView, (pureDefDst op).toNat < 10 → ∀ fl, flagOf (.nop 1) fl = flagOf op fl := fun op h fl => by
    cases op <;> first | rfl | exact absurd h (by simp only [pureDefDst]; decide)
  have isPure : ∀ q, deadAt P L q = true → (pureDefDst (P.getSlot q)).toNat < 10 := fun q h => ((dead_iff hs q).mp h).1
  have flags : scanProgFlags (withSlots P r) = scanProgFlags P := scan_eq rfl fun q hq fl => by
    rcases slots q hq with e | ⟨d, e⟩
    · rw [e]
    · rw [e]; exact pure_flag _ (isPure q d) fl
  have out : ∀ q, P.numSlots ≤ q → (withSlots P r).getSlot q = .empty ∧ P.getSlot q = .empty := fun q hq => ⟨slot_out (p := withSlots P r) hr hq, slot_out hP hq⟩
  -- a slot that needs more than the table gives was dead, and is a `nop` now
  have fine : ∀ q < P.numSlots, ((withSlots P r).getSlot q = P.getSlot q ∧ maskSub (slotLiveReq P (exitMask P) L q) (getSlotLive L P.numSlots q)) ∨
      (deadAt P L q = true ∧ (withSlots P r).getSlot q = .nop 1 ∧ maskSub (getSlotLive L P.numSlots (q + 1)) (getSlotLive L P.numSlots q)) := fun q hq => by
    have sol := hok.sol q hq
    by_cases hdq : deadAt P L q = true
    · rw [ite_eq_left hdq] at sol
      rcases slots q hq with e | ⟨_, e⟩
      · rcases hall with hall | hall
        · exfalso
          have e32 : q.toUInt32.toNat = q := nat_u32 (by omega)
          have hin := hall q.toUInt32 (by omega) (by rw [e32]; exact (dead_iff hs q).mp hdq)
          obtain ⟨i, hi, ei⟩ := List.getElem_of_mem hin
          have := r3 i hi hi (by rw [ei, e32]; exact (dead_iff hs q).mp hdq)
          rw [ei, e32] at this
          have hnop := (nopSlot q hq this).2
          have hp := isPure q hdq
          rw [← e, hnop] at hp; exact absurd hp (by decide)
        · refine .inl ⟨e, maskSub_of fun b hb => ?_⟩
          rw [live_eq hs, ite_eq_left hq, hall q hq, has_all]
          rw [req_eq] at hb
          unfold reqOp at hb; dsimp only at hb
          rw [has_u32, has16_and, has16_all, Bool.and_eq_true] at hb; exact hb.2
      · exact .inr ⟨hdq, e, sol⟩
    · rw [ite_eq_right hdq] at sol
      rcases slots q hq with e | ⟨d, _⟩
      · exact .inl ⟨e, sol⟩
      · exact absurd d hdq
  refine ⟨r1, slots, fun q hq => ?_, fun q hq => ?_, ?_⟩
  · rcases r2 q hq with e | ⟨e, _⟩
    · obtain ⟨e1, e2⟩ := same q hq e
      exact ⟨by rw [e1, e2]; exact (hc q hq).code, by rw [e1]; exact (hc q hq).regs⟩
    · obtain ⟨e1, e2⟩ := nopSlot q hq e
      exact ⟨by rw [e1, e2]; decide, .inr (by rw [e1]; decide)⟩
  · rw [exit_congr flags]
    rcases fine q hq with ⟨e, m⟩ | ⟨_, e, m⟩
    · rw [req_eq, e]; exact m
    · rw [req_eq, e]
      refine maskSub_trans (b := getSlotLive L P.numSlots (q + 1)) (maskSub_of fun b hb => ?_) m
      have hb : has (((0 : UInt16) ||| (getSlotLive L P.numSlots (q + 1) &&& ~~~0)) &&& allRegsMask).toUInt32 b = true := hb
      rw [req_has, has16_zero, Bool.false_or, Bool.not_false, Bool.and_true, Bool.and_eq_true] at hb
      rw [has_u32]; exact hb.2
  · intro sys hsys fuel vm hentry
    refine dead_sound (p2 := withSlots P r) (withSlots_hdr P r1) hm (fun q => ?_) fine sys hsys fuel vm hentry
    by_cases hq : q < P.numSlots
    · rcases slots q hq with e | ⟨d, e⟩
      · rw [e]
      · rw [e]; have := isPure q d
        revert this; generalize P.getSlot q = op; intro this
        cases op <;> first | rfl | exact absurd this (by simp only [pureDefDst]; decide)
    · rw [(out q (by omega)).1, (out q (by omega)).2]

end

/-! ## The goal -/

/-- **Part C.** `p` is the program after `forward`, `s` its slots after `chains`. -/
theorem live_ok (p : PackedIrProg) (h : Plain 27 p) (hm : (scanProgFlags p).hasMacroOp = false) (B H order : ByteArray) (nb : UInt32) (hb : Outline p B nb.toNat) (hl : Links p B H nb.toNat)
    (hw : Clear B nb.toNat 0xC0) (exit : UInt8) (hx : exit.toUInt16 = exitMask p) (dead0 : ByteArray) (h0 : dead0.size = 0) (s : ByteArray) (hs : Chained p s) :
    let T := effects.push exit
    let r := backward p.slots T order nb nb 0 0 0 (fresh (HShiftLeft.hShiftLeft p.numSlots.toUInt32 (1 : UInt32)) 6) dead0 B 0
    let d := degrees r.B nb 0 0xFFFFFFFF (fresh (p.numSlots.toUInt32 + 16) 7)
    let L := if d.seen &&& 128 == 0 then allLive r.L else settle s T H nb 0xFFFFFFFF 0 r.wait r.B r.L
    SameTable r.B B nb.toNat ∧ LiveOk (withSlots p s) L ∧ Buried (withSlots p s) L (bury r.dead L (HShiftRight.hShiftRight r.dead.size.toUInt32 (3 : UInt32)) s) := by
  intro T r d L
  obtain ⟨a, b, c, ds, hds, nd, mem, all⟩ := final_ok h hb hw (x := exit) hl order h0 (fresh (p.numSlots.toUInt32 + 16) 7) hs
  have hP := chained_plain h hs
  have flags : scanProgFlags (withSlots p s) = scanProgFlags p := scan_eq rfl fun q _ fl => by
    rcases hs.rel.slotRel q with e | ⟨_, _, _, _, _, _, _, _, _, e1, e2⟩ | ⟨_, _, _, _, _, _, _, _, _, e1, e2⟩ | ⟨_, _, _, _, _, _, _, _, _, e1, e2⟩
    · rw [e]
    all_goals rw [e1, e2]; rfl
  have hm' : (scanProgFlags (withSlots p s)).hasMacroOp = false := by rw [flags]; exact hm
  have ok : LiveOk (withSlots p s) L := liveOk_of hP hm' (by rw [exit_congr flags]; exact hx) b c
  exact ⟨a, ok, buried_ok (P := withSlots p s) hP.slots hP.lt hP.at_ hds nd mem hm' b ok all⟩

#trjitt_verify_axioms live_ok

end Trjitt.Ir.FlatOptimizer.Live
