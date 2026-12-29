-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatLiveEffects
import Trjitt.Ir.FlatFlow

/-!
# A step gives an operation what it needs

`need_step`: `slotLiveReq` of a slot is within `stepF`, and a definition is passed over exactly where `deadAt` holds.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Live

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Ir.IrOpView (byte0 byte1 byte2 byte3 regBit)
open Trjitt.Ir.DeadStoreAndCopyDce (deadAt pureDefDst)

local macro_rules | `($x <<< $y) => `(ShiftLeft.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(ShiftRight.shiftRight $x $y)

/-! ## Masks of 16 bits -/

def has16 (x : UInt16) (r : Nat) : Bool := x.toBitVec.getLsbD r
theorem has_u32 (x : UInt16) (r : Nat) : has x.toUInt32 r = has16 x r := by
  show Nat.testBit x.toUInt32.toNat r = Nat.testBit x.toNat r
  rw [UInt16.toNat_toUInt32]
theorem maskSub_of {a b : UInt16} (h : Sub a.toUInt32 b.toUInt32) : maskSub a b := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  have := h i
  rw [has_u32, has_u32] at this
  rw [UInt16.toBitVec_and, BitVec.getLsbD_and]
  unfold has16 at this
  cases ha : a.toBitVec.getLsbD i
  · rfl
  · rw [this ha]; rfl
theorem has16_or (x y : UInt16) (r : Nat) : has16 (x ||| y) r = (has16 x r || has16 y r) := by simp [has16]
theorem has16_and (x y : UInt16) (r : Nat) : has16 (x &&& y) r = (has16 x r && has16 y r) := by simp [has16]
theorem has16_not (x : UInt16) (r : Nat) (h : r < 16) : has16 (~~~x) r = !has16 x r := by simp [has16, h]
theorem has16_zero (r : Nat) : has16 0 r = false := by simp [has16]
theorem has16_lit (x : UInt16) (f : Nat → Bool) (h : ∀ k : Fin 16, has16 x k.val = f k.val) (h' : ∀ r, 16 ≤ r → f r = false) (r : Nat) : has16 x r = f r := by
  by_cases hr : r < 16
  · exact h ⟨r, hr⟩
  · rw [h' r (by omega)]; exact BitVec.getLsbD_of_ge _ _ (by omega)
theorem has16_all (r : Nat) : has16 0x07FF r = decide (r < 11) := has16_lit _ (fun r => decide (r < 11)) (by decide) (fun r h => decide_eq_false (by omega)) r
theorem has16_callee (r : Nat) : has16 0x07C0 r = (decide (6 ≤ r) && decide (r < 11)) :=
  has16_lit _ (fun r => decide (6 ≤ r) && decide (r < 11)) (by decide) (fun r h => by simp only [decide_eq_false (p := r < 11) (by omega), Bool.and_false]) r
theorem has16_reg (d : UInt8) (r : Nat) : has16 (regBit d) r = (decide (r = d.toNat) && decide (r < 11)) := by
  by_cases h : d.toNat < 11
  · have key : ∀ d : Fin 11, ∀ k : Fin 16, has16 (regBit d.val.toUInt8) k.val = (decide (k.val = d.val) && decide (k.val < 11)) := by decide
    have := key ⟨d.toNat, h⟩
    rw [show d.toNat.toUInt8 = d by apply UInt8.toNat_inj.mp; exact UInt8.toNat_ofNat_of_lt d.toNat_lt] at this
    exact has16_lit _ (fun r => decide (r = d.toNat) && decide (r < 11)) this (fun r hr => by simp only [decide_eq_false (p := r < 11) (by omega), Bool.and_false]) r
  · rw [show regBit d = 0 from ite_eq_right h, has16_zero]
    by_cases e : r = d.toNat
    · rw [decide_eq_false (p := r < 11) (by omega), Bool.and_false]
    · rw [decide_eq_false e, Bool.false_and]

/-- One requirement, bit by bit. -/
theorem req_has (u o d : UInt16) (r : Nat) : has ((u ||| (o &&& ~~~d)) &&& allRegsMask).toUInt32 r = (decide (r < 11) && (has16 u r || (has16 o r && !has16 d r))) := by
  rw [has_u32, has16_and, has16_all, Bool.and_comm]
  by_cases h : r < 11
  · rw [has16_or, has16_and, has16_not _ _ (by omega)]
  · rw [decide_eq_false h, Bool.false_and, Bool.false_and]

/-! ## A step, bit by bit -/

theorem lift16 (e : UInt32) (r : Nat) : has ((e &&& 16) <<< 6) r = (e &&& 16 != 0 && decide (r = 10)) := by
  have h : e &&& 16 = 0 ∨ e &&& 16 = 16 := by
    cases h : has e 4
    · left; apply ext; intro r
      have key : has 16 r = decide (r = 4) := has_bitR 4 (by decide) r
      rw [has_and, key, has_zero]
      by_cases e4 : r = 4
      · rw [e4, h]; rfl
      · rw [decide_eq_false e4, Bool.and_false]
    · right; apply ext; intro r
      have key : has 16 r = decide (r = 4) := has_bitR 4 (by decide) r
      rw [has_and, key]
      by_cases e4 : r = 4
      · rw [e4, h]; rfl
      · rw [decide_eq_false e4, Bool.and_false]
  rcases h with h | h <;> rw [h]
  · exact has_zero r
  · exact has_bitR 10 (by decide) r
theorem through_has (e : UInt8) (lo : UInt64) (x : UInt32) (r : Nat) (hd : (dstOf lo).toNat < 32) (hs : (srcOf lo).toNat < 32) :
    has (through e lo x) r = (decide (r < 11) && ((has x r && !(e.toUInt32 &&& 4 != 0 && decide (r = (dstOf lo).toNat))) || (e.toUInt32 &&& 1 != 0 && decide (r = (dstOf lo).toNat)) ||
      (e.toUInt32 &&& 2 != 0 && decide (r = (srcOf lo).toNat)) || (e.toUInt32 &&& 16 != 0 && decide (r = 10)))) := by
  unfold through; dsimp only
  have pick : ∀ (c : Bool) (d : UInt32), d.toNat < 32 → has (if c = true then bitR d else 0) r = (c && decide (r = d.toNat)) := fun c d h => by
    cases c
    · exact has_zero r
    · exact (has_bitR d h r).trans (Bool.true_and _).symm
  rw [has_and, has_or, has_or, has_or, has_and, has_not, pick _ _ hd, pick _ _ hd, pick _ _ hs, lift16, has_all, Bool.and_comm]
  by_cases h : r < 11
  · rw [decide_eq_true (show r < 32 by omega), Bool.true_and]
  · rw [decide_eq_false h, Bool.false_and, Bool.false_and]

/-! ## The operation of a slot -/

/-- The registers of a slot that is no `callx`. -/
theorem regs_small {p : PackedIrProg} {q : Nat} (h : PlainAt p q) (ht : (tagOf (p.getSlotRaw q).1).toNat ≠ 17) :
    (byte2 (p.getSlotRaw q).1).toNat < 16 ∧ (byte3 (p.getSlotRaw q).1).toNat < 16 := by
  have h := h.regs.resolve_left fun e => ht (by rw [e]; rfl)
  generalize (p.getSlotRaw q).1 = lo at h
  have bit : ∀ k, Nat.testBit 0xF0F00000 k = true → Nat.testBit lo.toNat k = false := fun k hk => by
    have := congrArg (fun x : UInt64 => Nat.testBit x.toNat k) h
    rw [UInt64.toNat_and, Nat.testBit_and, show (0xF0F00000 : UInt64).toNat = 0xF0F00000 from rfl, hk, Bool.and_true] at this
    rw [this]; exact Nat.zero_testBit k
  rw [(byte_nat lo).2.2.1, (byte_nat lo).2.2.2]
  constructor
  · refine Nat.lt_pow_two_of_testBit (n := 4) _ fun i hi => ?_
    rw [show lo.toNat / 65536 % 256 = lo.toNat / 2 ^ 16 % 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases h8 : i < 8
    · rw [bit (i + 16) (by have : ∀ k : Fin 8, 4 ≤ k.val → Nat.testBit 0xF0F00000 (k.val + 16) = true := by decide
                           exact this ⟨i, h8⟩ hi), Bool.and_false]
    · rw [decide_eq_false h8, Bool.false_and]
  · refine Nat.lt_pow_two_of_testBit (n := 4) _ fun i hi => ?_
    rw [show lo.toNat / 16777216 % 256 = lo.toNat / 2 ^ 24 % 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases h8 : i < 8
    · rw [bit (i + 24) (by have : ∀ k : Fin 8, 4 ≤ k.val → Nat.testBit 0xF0F00000 (k.val + 24) = true := by decide
                           exact this ⟨i, h8⟩ hi), Bool.and_false]
    · rw [decide_eq_false h8, Bool.false_and]

/-- The effect of an operation. -/
def effOp : IrOpView → UInt8
  | .alu64Imm a .. => effectOf 1 (aluOpToU8 a).toNat
  | .alu64Reg a .. => effectOf 2 (aluOpToU8 a).toNat
  | .alu32Imm a .. => effectOf 3 (aluOpToU8 a).toNat
  | .alu32Reg a .. => effectOf 4 (aluOpToU8 a).toNat
  | op => effectOf (tagNo op).toNat 0
theorem eff_op (x : UInt8) (op : IrOpView) (h : tagNo op ≤ 27) : eff (effects.push x) op.encodeSlot.1 = effOp op := by
  rw [eff_eq]
  cases op with
  | alu64Imm a | alu64Reg a | alu32Imm a | alu32Reg a =>
    simp only [IrOpView.encodeSlot, IrOpView.byte0_packLo, IrOpView.byte1_packLo]; cases a <;> rfl
  | empty => rfl
  | fusedCmpBranch | macroOp => exact absurd h (by simp only [tagNo]; decide)
  | _ => simp only [IrOpView.encodeSlot, IrOpView.byte0_packLo]; rfl

/-- `dst < 10` of a pure definition, as the walks read it. -/
theorem skips_eq (op : IrOpView) (h : tagNo op ≤ 27) (e : UInt32) :
    skips (effOp op) op.encodeSlot.1 e = (decide ((pureDefDst op).toNat < 10) && !has e (pureDefDst op).toNat) := by
  have key : ∀ (d : UInt8) (b : Bool), dstOf op.encodeSlot.1 = d.toUInt32 → (effOp op &&& 8 != 0) = b → (pureDefDst op = if (b && decide (d.toNat < 10)) = true then d else 0xFF) →
      skips (effOp op) op.encodeSlot.1 e = (decide ((pureDefDst op).toNat < 10) && !has e (pureDefDst op).toNat) := fun d b hd hb hp => by
    unfold skips; rw [hp, hd, hb]
    have e10 : decide (d.toUInt32 < 10) = decide (d.toNat < 10) := by
      rw [decide_eq_decide, UInt32.lt_iff_toNat_lt, UInt8.toNat_toUInt32]; rfl
    rw [e10]
    cases b
    · rfl
    · by_cases h10 : d.toNat < 10
      · rw [and_bit_zero _ _ (by rw [UInt8.toNat_toUInt32]; omega), UInt8.toNat_toUInt32]
        simp only [decide_eq_true h10, Bool.true_and, Bool.and_true, ite_true]
      · simp only [decide_eq_false h10, Bool.and_false, Bool.false_eq_true, ite_false]; rfl
  have none : (effOp op &&& 8 != 0) = false → pureDefDst op = 0xFF → skips (effOp op) op.encodeSlot.1 e = (decide ((pureDefDst op).toNat < 10) && !has e (pureDefDst op).toNat) := fun hb hp => by
    unfold skips; rw [hp, hb]; rfl
  cases op with
  | alu64Imm a d | alu64Reg a d => exact key d (DeadStoreAndCopyDce.isPureAlu64Op a) (by rw [dst_eq]; simp only [IrOpView.encodeSlot, IrOpView.byte2_packLo]) (by simp only [effOp]; cases a <;> decide) rfl
  | alu32Imm a d | alu32Reg a d => exact key d (DeadStoreAndCopyDce.isPureAlu32Op a) (by rw [dst_eq]; simp only [IrOpView.encodeSlot, IrOpView.byte2_packLo]) (by simp only [effOp]; cases a <;> decide) rfl
  | endian k d => exact key d true (by rw [dst_eq]; simp only [IrOpView.encodeSlot, IrOpView.byte2_packLo]) (by simp only [effOp, tagNo]; decide) (by simp only [pureDefDst, Bool.true_and, decide_eq_true_eq])
  | fusedCmpBranch | macroOp => exact absurd h (by simp only [tagNo]; decide)
  | _ => exact none (by simp only [effOp, tagNo]; decide) rfl

/-! ## The requirement of a slot -/

/-- What is live in front of each slot, as `getSlotLive` reads it. -/
def tab (L : ByteArray) (n : Nat) (t : UInt32) : UInt32 := (getSlotLive L n t.toNat).toUInt32

theorem and_one (t : UInt8) : (t.toUInt32 &&& 1 == 1) = (t &&& 1 == 1) := by
  revert t; exact SlabCursor.u8_all (by decide +kernel)

/-- What an effect says of an operation with registers `d` and `s`: all it reads, and nothing it does not write. -/
structure Fits (x : UInt16) (op : IrOpView) (r : Nat) : Prop where
  reads  : has16 (liveSlotUseDef x op).1 r = true → ((effOp op).toUInt32 &&& 1 != 0 && decide (r = (byte2 op.encodeSlot.1).toNat)) = true ∨
    ((effOp op).toUInt32 &&& 2 != 0 && decide (r = (byte3 op.encodeSlot.1).toNat)) = true ∨ ((effOp op).toUInt32 &&& 16 != 0 && decide (r = 10)) = true
  writes : ((effOp op).toUInt32 &&& 4 != 0 && decide (r = (byte2 op.encodeSlot.1).toNat)) = true → has16 (liveSlotUseDef x op).2 r = true

theorem Fits.of {x : UInt16} {op : IrOpView} {r : Nat} (e : UInt8) (b1 b2 b4 b16 : Bool) (d s : UInt8) (he : effOp op = e) (hd : byte2 op.encodeSlot.1 = d) (hs : byte3 op.encodeSlot.1 = s)
    (hb : (e.toUInt32 &&& 1 != 0, e.toUInt32 &&& 2 != 0, e.toUInt32 &&& 4 != 0, e.toUInt32 &&& 16 != 0) = (b1, b2, b4, b16))
    (h1 : has16 (liveSlotUseDef x op).1 r = true → (b1 && decide (r = d.toNat)) = true ∨ (b2 && decide (r = s.toNat)) = true ∨ (b16 && decide (r = 10)) = true)
    (h2 : (b4 && decide (r = d.toNat)) = true → has16 (liveSlotUseDef x op).2 r = true) : Fits x op r := by
  injection hb with e1 hb; injection hb with e2 hb; injection hb with e4 e16
  exact ⟨by rw [he, hd, hs, e1, e2, e16]; exact h1, by rw [he, hd, e4]; exact h2⟩

theorem is_mov (a : AluOp) : (a == .mov) = decide (a = .mov) := by cases a <;> rfl
theorem is_neg (a : AluOp) : (a == .neg) = decide (a = .neg) := by cases a <;> rfl
local macro "regs" : tactic => `(tactic| simp only [IrOpView.encodeSlot, IrOpView.byte2_packLo, IrOpView.byte3_packLo])
/-- One effect with its bits, for an operation whose words and masks are at hand. -/
local macro "fits " e:term:max b1:term:max b2:term:max b4:term:max b16:term:max d:term:max s:term:max h:ident : tactic =>
  `(tactic| (refine Fits.of $e $b1 $b2 $b4 $b16 $d $s ?_ ?_ ?_ ?_ ?_ ?_
             · simp only [effOp, tagNo] <;> decide
             · regs
             · regs
             · decide
             · simp [liveSlotUseDef, is_mov, is_neg, has16_or, has16_reg, has16_zero, $h:ident] <;> omega
             · simp [liveSlotUseDef, is_mov, is_neg, has16_or, has16_reg, has16_zero, $h:ident] <;> omega))

theorem fits_op (x : UInt16) (op : IrOpView) (ht : tagNo op ≤ 27) (hi : ¬ (10 ≤ (tagNo op).toNat ∧ (tagNo op).toNat ≤ 18)) (h0 : op ≠ .empty) (r : Nat) (hr : r < 11) : Fits x op r := by
  cases op with
  | empty => exact absurd rfl h0
  | alu64Imm a d i | alu32Imm a d i => cases a <;> first | fits 12 false false true false d 0 hr | fits 5 true false true false d 0 hr | fits 13 true false true false d 0 hr
  | alu64Reg a d s | alu32Reg a d s =>
    cases a <;> first | fits 14 false true true false d s hr | fits 13 true false true false d s hr | fits 7 true true true false d s hr | fits 15 true true true false d s hr
  | endian k d => fits 13 true false true false d 0 hr
  | lddw d v => fits 4 false false true false d 0 hr
  | ldx w d s o => fits 6 false true true false d s hr
  | stx w d s o => fits 3 true true false false d s hr
  | stImm w d o i => fits 1 true false false false d 0 hr
  | nop c => fits 0 false false false false 0 0 hr
  | frameBump v => fits 16 false false false true 0 0 hr
  | fastFrameLoad w d o => fits 20 false false true true d 0 hr
  | fastFrameStoreReg w s o => fits 17 true false false true s 0 hr
  | fastFrameStoreImm w o i => fits 16 false false false true 0 0 hr
  | checkedWindow ws wr b m n => fits 1 true false false false b 0 hr
  | fastWinLoad ws w d b o l => fits 6 false true true false d b hr
  | fastWinStoreReg ws w b s o l => fits 3 true true false false b s hr
  | fastWinStoreImm ws w b o l i => fits 1 true false false false b 0 hr
  | fusedCmpBranch | macroOp => exact absurd ht (by simp only [tagNo]; decide)
  | _ => exact absurd ⟨by simp only [tagNo]; decide, by simp only [tagNo]; decide⟩ hi

/-- An operation that goes on to the next slot. -/
theorem need_inside (x : UInt16) (op : IrOpView) (hr : (byte2 op.encodeSlot.1).toNat < 16 ∧ (byte3 op.encodeSlot.1).toNat < 16) (hf : ∀ r < 11, Fits x op r)
    (o : UInt16) (y : UInt32) (hy : Sub o.toUInt32 y) :
    Sub (((liveSlotUseDef x op).1 ||| (o &&& ~~~(liveSlotUseDef x op).2)) &&& allRegsMask).toUInt32 (through (effOp op) op.encodeSlot.1 y) := by
  intro r hr'
  refine through_mono _ _ hy r ?_
  rw [req_has, Bool.and_eq_true, decide_eq_true_eq] at hr'
  obtain ⟨h11, h⟩ := hr'
  rw [through_has _ _ _ _ (by rw [dst_eq, UInt8.toNat_toUInt32]; omega) (by rw [src_eq, UInt8.toNat_toUInt32]; omega), dst_eq, src_eq, UInt8.toNat_toUInt32, UInt8.toNat_toUInt32, has_u32,
    decide_eq_true h11, Bool.true_and]
  have f := hf r h11
  simp only [Bool.or_eq_true]
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · rcases f.reads h with k | k | k
    · exact .inl (.inl (.inr k))
    · exact .inl (.inr k)
    · exact .inr k
  · rw [Bool.and_eq_true] at h
    refine .inl (.inl (.inl ?_))
    rw [h.1, Bool.true_and, Bool.not_eq_true']
    cases hw : ((effOp op).toUInt32 &&& 4 != 0 && decide (r = (byte2 op.encodeSlot.1).toNat))
    · rfl
    · have := f.writes hw; rw [this] at h; exact absurd h.2 (by decide)

end Trjitt.Ir.FlatOptimizer.Live
