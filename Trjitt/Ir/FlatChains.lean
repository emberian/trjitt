-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatLiveBury
import Trjitt.Tactics.OpenPrivate

/-!
# Chains of compared loads

`chains` changes the window and the distance of window loads, and nothing else (`Rebased`). `loadAt` accepts no other operation, and the slots of a group that is open are such loads.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Live

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Ir.IrOpView (byte0 byte1 byte2 byte3 packLo)

local macro_rules | `($x <<< $y) => `(ShiftLeft.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(ShiftRight.shiftRight $x $y)

open_private Trjitt.Ir.IrOpView.packLo_getLsbD from Trjitt.Ir.PackedCodec

/-! ## The word -/

theorem load_word (a b c d : UInt8) (o e : UInt16) (ws : UInt32) (hw : ws.toNat < 2) (n : UInt32) (hn : n.toNat < 65536) :
    ((packLo a b c d o e &&& 0x0000FFFFFFFFFEFF) ||| (ws <<< 8).toUInt64 ||| (n.toUInt64 <<< 48)) = packLo a ((b &&& 0xFE) ||| ws.toUInt8) c d o n.toUInt16 := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have pk := @packLo_getLsbD
  have mask : ∀ k : Fin 64, (0x0000FFFFFFFFFEFF : UInt64).toBitVec.getLsbD k.val = (decide (k.val < 48) && !decide (k.val = 8)) := by decide
  have wbit : (ws <<< 8).toUInt64.toBitVec.getLsbD i = (decide (i = 8) && decide (ws.toNat = 1)) := by
    have : ws = 0 ∨ ws = 1 := by
      rcases Nat.lt_or_ge ws.toNat 1 with h | h
      · exact .inl (UInt32.toNat_inj.mp (by show _ = 0; omega))
      · exact .inr (UInt32.toNat_inj.mp (by show _ = 1; omega))
    have key0 : ∀ k : Fin 64, ((0 : UInt32) <<< 8).toUInt64.toBitVec.getLsbD k.val = (decide (k.val = 8) && decide ((0 : UInt32).toNat = 1)) := by decide
    have key1 : ∀ k : Fin 64, ((1 : UInt32) <<< 8).toUInt64.toBitVec.getLsbD k.val = (decide (k.val = 8) && decide ((1 : UInt32).toNat = 1)) := by decide
    rcases this with e | e <;> rw [e]
    · exact key0 ⟨i, hi⟩
    · exact key1 ⟨i, hi⟩
  have nbit : (n.toUInt64 <<< 48).toBitVec.getLsbD i = (decide (48 ≤ i) && Nat.testBit n.toNat (i - 48)) := by
    show Nat.testBit (HShiftLeft.hShiftLeft n.toUInt64 (48 : UInt64)).toNat i = _
    rw [UInt64.toNat_shiftLeft, show (48 : UInt64).toNat % 64 = 48 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, UInt32.toNat_toUInt64, decide_eq_true hi, Bool.true_and]
  have b1 : ∀ j, j < 8 → ((b &&& 0xFE) ||| ws.toUInt8).toBitVec.getLsbD j = if j = 0 then decide (ws.toNat = 1) else b.toBitVec.getLsbD j := fun j hj => by
    have m : ∀ k : Fin 8, (0xFE : UInt8).toBitVec.getLsbD k.val = !decide (k.val = 0) := by decide
    have : ws = 0 ∨ ws = 1 := by
      rcases Nat.lt_or_ge ws.toNat 1 with h | h
      · exact .inl (UInt32.toNat_inj.mp (by show _ = 0; omega))
      · exact .inr (UInt32.toNat_inj.mp (by show _ = 1; omega))
    have w : ws.toUInt8.toBitVec.getLsbD j = (decide (j = 0) && decide (ws.toNat = 1)) := by
      have key0 : ∀ k : Fin 8, (0 : UInt32).toUInt8.toBitVec.getLsbD k.val = (decide (k.val = 0) && decide ((0 : UInt32).toNat = 1)) := by decide
      have key1 : ∀ k : Fin 8, (1 : UInt32).toUInt8.toBitVec.getLsbD k.val = (decide (k.val = 0) && decide ((1 : UInt32).toNat = 1)) := by decide
      rcases this with e | e <;> rw [e]
      · exact key0 ⟨j, hj⟩
      · exact key1 ⟨j, hj⟩
    rw [UInt8.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_and, BitVec.getLsbD_and, m ⟨j, hj⟩, w]
    by_cases h0 : j = 0 <;> simp [h0]
  have n16 : ∀ j, j < 16 → n.toUInt16.toBitVec.getLsbD j = Nat.testBit n.toNat j := fun j hj => by
    show Nat.testBit n.toUInt16.toNat j = _
    rw [UInt32.toNat_toUInt16, Nat.mod_eq_of_lt hn]
  rw [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_and, BitVec.getLsbD_and, wbit, nbit, mask ⟨i, hi⟩, pk _ _ _ _ _ _ i hi, pk _ _ _ _ _ _ i hi]
  dsimp only
  by_cases h1 : i < 8
  · simp [h1, show i < 48 by omega, show i ≠ 8 by omega, show ¬ 48 ≤ i by omega]
  by_cases h2 : i < 16
  · rw [b1 _ (by omega)]
    by_cases h8 : i = 8
    · subst h8; simp
    · simp [h1, h2, h8, show i < 48 by omega, show ¬ 48 ≤ i by omega, show ¬ i - 8 = 0 by omega]
  by_cases h3 : i < 24
  · simp [h1, h2, h3, show i < 48 by omega, show i ≠ 8 by omega, show ¬ 48 ≤ i by omega]
  by_cases h4 : i < 32
  · simp [h1, h2, h3, h4, show i < 48 by omega, show i ≠ 8 by omega, show ¬ 48 ≤ i by omega]
  by_cases h5 : i < 48
  · simp [h1, h2, h3, h4, h5, show i ≠ 8 by omega, show ¬ 48 ≤ i by omega]
  · rw [n16 _ (by omega)]; simp [h1, h2, h3, h4, h5, show i ≠ 8 by omega, show 48 ≤ i by omega]

/-- Registers below 16 leave the upper half of their bytes empty. -/
theorem regs_of (lo : UInt64) (h2 : (byte2 lo).toNat < 16) (h3 : (byte3 lo).toNat < 16) : lo &&& 0xF0F00000 = 0 := by
  rw [(byte_nat lo).2.2.1] at h2; rw [(byte_nat lo).2.2.2] at h3
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_testBit]
  have low : ∀ (x j : Nat), x < 16 → 4 ≤ j → Nat.testBit x j = false := fun x j hx hj => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (n := 2) (by decide) hj))
  have m : ∀ k, Nat.testBit 0xF0F00000 k = true → (20 ≤ k ∧ k < 24) ∨ (28 ≤ k ∧ k < 32) := fun k hk => by
    by_cases hlt : k < 32
    · have : ∀ k : Fin 32, Nat.testBit 0xF0F00000 k.val = true → (20 ≤ k.val ∧ k.val < 24) ∨ (28 ≤ k.val ∧ k.val < 32) := by decide
      exact this ⟨k, hlt⟩ hk
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 0xF0F00000 < 2 ^ 32 by decide) (Nat.pow_le_pow_right (n := 2) (by decide) (by omega)))] at hk; cases hk
  cases hk : Nat.testBit (0xF0F00000 : UInt64).toNat k
  · exact Bool.and_false _
  · rw [Bool.and_true]
    rcases m k hk with hr | hr
    · have := low _ (k - 16) h2 (by omega)
      rw [show lo.toNat / 65536 % 256 = lo.toNat / 2 ^ 16 % 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true (by omega), Bool.true_and, Nat.sub_add_cancel (by omega)] at this
      exact this
    · have := low _ (k - 24) h3 (by omega)
      rw [show lo.toNat / 16777216 % 256 = lo.toNat / 2 ^ 24 % 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true (by omega), Bool.true_and, Nat.sub_add_cancel (by omega)] at this
      exact this

/-! ## The slots -/

def IsLoad (p : PackedIrProg) (q : UInt32) : Prop := q.toNat < p.numSlots ∧ ∃ ws w d b o e, p.getSlot q.toNat = .fastWinLoad ws w d b o e

/-- `s` is the slots of `p` with other windows and distances for some window loads. -/
structure Rebased (p : PackedIrProg) (s : ByteArray) : Prop where
  size : s.size = p.slots.size
  at_  : ∀ q < p.numSlots, words s q = words p.slots q ∨ ∃ ws1 ws w d b o e1 e, ws.toNat < 2 ∧ p.getSlot q = .fastWinLoad ws1 w d b o e1 ∧ words s q = (IrOpView.fastWinLoad ws w d b o e).encodeSlot

section
variable {p : PackedIrProg} (h : Plain 27 p)
include h

theorem p_words {q : Nat} (hq : q < p.numSlots) : words p.slots q = (p.getSlot q).encodeSlot := by
  have := h.slots
  rw [(h.at_ q hq).code]; exact (raw_eq p q (by omega)).symm
theorem lo_words {s : ByteArray} {q : UInt32} (hq : q.toNat < p.numSlots) : r64 s (q <<< 4) = (words s q.toNat).1 := by
  have := h.lt
  unfold r64 words; rw [shl4 (by omega)]

theorem Rebased.same : Rebased p p.slots := ⟨rfl, fun _ _ => .inl rfl⟩
/-- Slot `q` is a window load in both. -/
theorem Rebased.load {s : ByteArray} (r : Rebased p s) {q : UInt32} (hl : IsLoad p q) :
    ∃ ws1 ws w d b o e1 e, p.getSlot q.toNat = .fastWinLoad ws1 w d b o e1 ∧ words s q.toNat = (IrOpView.fastWinLoad ws w d b o e).encodeSlot := by
  obtain ⟨hq, ws, w, d, b, o, e, hg⟩ := hl
  rcases r.at_ _ hq with he | ⟨ws1, ws', w', d', b', o', e1, e', _, h1, h2⟩
  · exact ⟨ws, ws, w, d, b, o, e, e, hg, by rw [he, p_words h hq, hg]⟩
  · exact ⟨ws1, ws', w', d', b', o', e1, e', h1, h2⟩

theorem Rebased.one {s : ByteArray} (r : Rebased p s) {q : UInt32} (hl : IsLoad p q) (first : UInt64) (ws : UInt32) (hw : ws.toNat < 2) : Rebased p (rebase s q first ws) := by
  have hq := hl.1
  have hlt := h.lt; have hsz := h.slots; have hrs := r.size
  obtain ⟨ws1, ws0, w, d, b, o, e1, e0, h1, h2⟩ := r.load h hl
  obtain ⟨n, hn, hr⟩ : ∃ n : UInt32, n.toNat < 65536 ∧ rebase s q first ws =
      w64 s (q <<< 4) ((r64 s (q <<< 4) &&& 0x0000FFFFFFFFFEFF) ||| (ws <<< 8).toUInt64 ||| (n.toUInt64 <<< 48)) := by
    refine ⟨(offOf (r64 s (q <<< 4)) - first.toUInt32) &&& 0xFFFF, ?_, rfl⟩
    rw [UInt32.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [hr, lo_words h hq, h2]
  have e : (IrOpView.fastWinLoad ws0 w d b o e0).encodeSlot.1 = packLo 25 ((ws0 &&& (1 : UInt8)) ||| (memWidthToU8 w <<< (1 : UInt8))) d b o.toUInt16 e0 := rfl
  rw [e, load_word _ _ _ _ _ _ ws hw n hn]
  have flag : ((ws0 &&& (1 : UInt8)) ||| (memWidthToU8 w <<< (1 : UInt8))) &&& 0xFE ||| ws.toUInt8 = (ws.toUInt8 &&& (1 : UInt8)) ||| (memWidthToU8 w <<< (1 : UInt8)) := by
    have h0 : ∀ a : UInt8, ∀ w : MemWidth, ((a &&& (1 : UInt8)) ||| (memWidthToU8 w <<< (1 : UInt8))) &&& 0xFE = memWidthToU8 w <<< (1 : UInt8) := fun a w => by
      revert a; refine SlabCursor.u8_all ?_; cases w <;> decide +kernel
    have hc : ws = 0 ∨ ws = 1 := by
      rcases Nat.lt_or_ge ws.toNat 1 with h | h
      · exact .inl (UInt32.toNat_inj.mp (by show _ = 0; omega))
      · exact .inr (UInt32.toNat_inj.mp (by show _ = 1; omega))
    rw [h0]; rcases hc with e | e <;> rw [e] <;> cases w <;> decide
  rw [flag]
  have wr : ∀ v k, words (w64 s (q <<< 4) v) k = if k = q.toNat then (v, (words s k).2) else words s k := fun v k => by
    unfold words w64; rw [shl4 (by omega)]
    split
    · rename_i ek; subst ek
      rw [baReadU64LE_write_self _ _ _ (by omega), baReadU64LE_write_disjoint _ _ _ _ (by omega)]
    · rw [baReadU64LE_write_disjoint _ _ _ _ (by omega), baReadU64LE_write_disjoint _ _ _ _ (by omega)]
  refine ⟨(size_w64 ..).trans hrs, fun k hk => ?_⟩
  rw [wr]
  split
  · rename_i ek; subst ek
    refine .inr ⟨ws1, ws.toUInt8, w, d, b, o, e1, n.toUInt16, ?_, h1, ?_⟩
    · rw [UInt32.toNat_toUInt8]; omega
    · rw [h2]; rfl
  · exact r.at_ k hk

theorem Rebased.two {s : ByteArray} (r : Rebased p s) {q : UInt32} (hl : IsLoad p q) (a b : UInt64) (hb : b ≠ 0 → IsLoad p (q + 1)) : Rebased p (rebase2 s q a b) := by
  unfold rebase2; dsimp only
  split
  · exact r.one h hl a 0 (by decide)
  · rename_i hc; exact (r.one h hl a 0 (by decide)).one h (hb fun e => hc (by rw [e]; rfl)) b 1 (by decide)

/-- `loadAt` finds window loads only. -/
theorem loadAt_load {s : ByteArray} (r : Rebased p s) {q : UInt32} (hq : q.toNat < p.numSlots) (hl : loadAt s q ≠ 0) : IsLoad p q := by
  have htag : (tagOf (r64 s (q <<< 4))).toNat = 25 := by
    unfold loadAt at hl; dsimp only at hl
    split at hl
    · rename_i hc
      have hc := congrArg (· &&& (0xFF : UInt64)) (eq_of_beq hc)
      rw [UInt64.and_assoc] at hc
      have := congrArg UInt64.toNat hc
      rw [UInt64.toNat_and, show ((0xFFFF0000000000FF : UInt64) &&& 0xFF).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
      rw [tag_nat, (byte_nat _).1]; exact this
    · exact absurd rfl hl
  refine ⟨hq, ?_⟩
  rcases r.at_ _ hq with he | ⟨ws1, ws, w, d, b, o, e1, e, _, h1, _⟩
  · rw [lo_words h hq, he, p_words h hq, tag_code, UInt8.toNat_toUInt32] at htag
    revert htag; generalize p.getSlot q.toNat = op
    cases op with
    | fastWinLoad ws w d b o e => exact fun _ => ⟨ws, w, d, b, o, e, rfl⟩
    | _ => exact fun ht => absurd ht (by simp only [tagNo]; decide)
  · exact ⟨ws1, w, d, b, o, e1, h1⟩

variable {B : ByteArray} {nb : UInt32} (o : Outline p B nb.toNat)
include o

theorem chains_walk : ∀ (m : Nat) (b next gpc : UInt32) (ga gb : UInt64) (linked : Bool) (s : ByteArray), nb.toNat - b.toNat = m → Rebased p s →
    (next ≠ 0 → IsLoad p gpc ∧ (gb ≠ 0 → IsLoad p (gpc + 1))) → Rebased p (chains B nb b next gpc ga gb linked s) := by
  intro m
  induction m with
  | zero =>
    intro b next gpc ga gb linked s e r _
    unfold chains; rw [ite_eq_right (by rw [UInt32.lt_iff_toNat_lt]; omega)]; exact r
  | succ m ih =>
    intro b next gpc ga gb linked s e r hg
    have hb : b.toNat < nb.toNat := by omega
    have hN := o.count h.lt
    have hj : nb.toNat - (b + 1).toNat = m := by rw [succ_nat (by omega)]; omega
    unfold chains; rw [ite_eq_left (UInt32.lt_iff_toNat_lt.mpr hb)]; dsimp only
    have f4 : (fld B b 4).toNat = stop B b.toNat := by rw [fld_eq B (by omega) (by decide)]; rfl
    have hbl := o.below hb; have hlt := o.lt _ hb; have hn := h.lt
    have hq : (fld B b 4 - 1).toNat + 1 = stop B b.toNat := by rw [pred_nat (by omega)]; omega
    generalize fld B b 4 - 1 = q at hq
    split
    · generalize hy : (if (q == 0) = true then (0 : UInt64) else loadAt s (q - 1)) = y
      split
      · exact ih _ _ _ _ _ _ _ hj r hg
      · rename_i hy0
        have hy0 : y ≠ 0 := fun e => hy0 (by rw [e]; rfl)
        have hq0 : ¬ (q == 0) = true := fun c => hy0 (by rw [← hy, ite_eq_left c])
        rw [ite_eq_right hq0] at hy
        have q0 : 0 < q.toNat := Nat.pos_of_ne_zero fun e0 => hq0 (by rw [show q = 0 from UInt32.toNat_inj.mp e0]; rfl)
        have q1 : (q - 1).toNat = q.toNat - 1 := pred_nat q0
        have ly : IsLoad p (q - 1) := loadAt_load h r (by omega) (by rw [hy]; exact hy0)
        -- the group that ends here: its first slot is a load, and so is the second one if it has two
        generalize hx : (if q < 2 then (0 : UInt64) else loadAt s (q - 2)) = x
        have lx : x ≠ 0 → IsLoad p (q - 2) ∧ q - 2 + 1 = q - 1 := fun hne => by
          rw [← hx] at hne
          split at hne
          · exact absurd rfl hne
          · rename_i h2
            have h2 : 2 ≤ q.toNat := by have := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp h2); exact this
            have e2 : (q - 2).toNat = q.toNat - 2 := UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr h2)
            exact ⟨loadAt_load h r (by omega) hne, UInt32.toNat_inj.mp (by rw [succ_nat (by omega), e2, q1]; omega)⟩
        obtain ⟨two, htwo⟩ : ∃ two, (x != 0 && x >>> 32 != y >>> 32) = two := ⟨_, rfl⟩
        rw [htwo]
        have group : IsLoad p (if two = true then q - 2 else q - 1) ∧ ((if two = true then y else 0) ≠ 0 → IsLoad p ((if two = true then q - 2 else q - 1) + 1)) := by
          cases two
          · exact ⟨ly, fun hc => absurd rfl hc⟩
          · rw [Bool.and_eq_true] at htwo
            obtain ⟨a, e⟩ := lx (by simpa using htwo.1)
            exact ⟨a, fun _ => by show IsLoad p (q - 2 + 1); rw [e]; exact ly⟩
        generalize (if two = true then q - 2 else q - 1) = pc at group ⊢
        generalize (if two = true then y else 0) = c at group ⊢
        generalize (if two = true then x else y) = a
        rcases Bool.eq_false_or_eq_true (next != 0 && pc == next && fitsG ga a && (if (gb == 0) = true then c == 0 else c != 0 && fitsG gb c)) with hc | hc
        · rw [ite_eq_left hc]
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
          obtain ⟨⟨⟨c1, _⟩, _⟩, c4⟩ := hc
          have hg := hg (by simpa using c1)
          have r1 : Rebased p (if linked = true then s else rebase2 s gpc ga gb) := by
            split
            · exact r
            · exact r.two h hg.1 _ _ hg.2
          refine ih _ _ _ _ _ _ _ hj (r1.two h group.1 _ _ fun hne => group.2 ?_) fun _ => hg
          rw [ite_eq_right (by simpa using hne), Bool.and_eq_true] at c4
          simpa using c4.1
        · rw [ite_eq_right (by rw [hc]; decide)]; exact ih _ _ _ _ _ _ _ hj r fun _ => group
    · exact ih _ _ _ _ _ _ _ hj r hg

/-- **Part C.** `chains` moves windows. -/
theorem chains_ok : Chained p (chains B nb 0 0 0 0 0 false p.slots) := by
  have r := chains_walk h o _ 0 0 0 0 0 false p.slots rfl (Rebased.same h) fun hc => absurd rfl hc
  generalize chains B nb 0 0 0 0 0 false p.slots = s at r ⊢
  have hr : s.size = 16 * p.numSlots := r.size.trans h.slots
  have raw := fun q (hq : q < p.numSlots) => raw_words p hr hq
  have slot : ∀ q < p.numSlots, WinReindexSlotRel ((withSlots p s).getSlot q) (p.getSlot q) ∧ PlainAt (withSlots p s) q := fun q hq => by
    have hp := h.at_ q hq
    rcases r.at_ q hq with he | ⟨ws1, ws, w, d, b, o, e1, e, hw, h1, h2⟩
    · have e1 : (withSlots p s).getSlotRaw q = p.getSlotRaw q := by rw [raw q hq, he, p_words h hq, hp.code]
      have e2 : (withSlots p s).getSlot q = p.getSlot q := by unfold PackedIrProg.getSlot; rw [e1]
      exact ⟨.inl e2, by rw [e1, e2]; exact hp.code, by rw [e1]; exact hp.regs⟩
    · have e2 : (withSlots p s).getSlot q = .fastWinLoad ws w d b o e := by
        unfold PackedIrProg.getSlot; rw [raw q hq, h2]; exact IrOpView.decodeSlot_encodeSlot _ (show (IrOpView.fastWinLoad ws w d b o e).WellFormed from hw)
      refine ⟨.inr (.inl ⟨ws, ws1, w, d, b, o, e, e1, hw, h1, e2⟩), by rw [raw q hq, h2, e2], .inr ?_⟩
      have hsm := regs_small hp (by rw [hp.tag, h1]; simp only [tagNo]; decide)
      rw [← hp.code, h1] at hsm
      rw [raw q hq, h2]
      refine regs_of _ ?_ ?_
      · have := hsm.1; simp only [IrOpView.encodeSlot, IrOpView.byte2_packLo] at this ⊢; exact this
      · have := hsm.2; simp only [IrOpView.encodeSlot, IrOpView.byte3_packLo] at this ⊢; exact this
  exact ⟨⟨withSlots_hdr p r.size, fun q => by
    by_cases hq : q < p.numSlots
    · exact (slot q hq).1
    · rw [slot_out (p := withSlots p s) hr (show p.numSlots ≤ q by omega), slot_out h.slots (by omega)]; exact .inl rfl⟩, fun q hq => (slot q hq).2⟩

end

#trjitt_verify_axioms chains_ok

end Trjitt.Ir.FlatOptimizer.Live
