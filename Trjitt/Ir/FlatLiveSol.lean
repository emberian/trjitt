-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatLiveSpec

/-!
# A table that no step changes is a solution

`sol_of_step`: if every step is within the table, the table satisfies the equations of `LiveOk.sol`.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Live

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Ir.IrOpView (byte0 byte1 byte2 byte3 regBit)
open Trjitt.Ir.DeadStoreAndCopyDce (deadAt pureDefDst)

local macro_rules | `($x <<< $y) => `(ShiftLeft.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(ShiftRight.shiftRight $x $y)

theorem live_has (L : ByteArray) (n q r : Nat) (h : has16 (getSlotLive L n q) r = true) : r < 11 := by
  unfold getSlotLive at h
  split at h
  · rw [has16_and, has16_all, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  · rw [has16_zero] at h; cases h
theorem tab_small (L : ByteArray) (n : Nat) (t : UInt32) : (tab L n t).toNat < 2048 := by
  rw [small_iff]; intro r hr
  unfold tab; rw [has_u32]
  cases h : has16 (getSlotLive L n t.toNat) r
  · rfl
  · have := live_has _ _ _ _ h; omega
theorem and_reg_zero (m : UInt16) (d : UInt8) (h : d.toNat < 11) : (m &&& regBit d == 0) = !has16 m d.toNat := by
  cases hx : has16 m d.toNat
  · show _ = true
    rw [beq_iff_eq]; apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro r _
    show has16 _ r = has16 0 r
    rw [has16_and, has16_reg, has16_zero]
    by_cases e : r = d.toNat
    · rw [e, hx]; rfl
    · rw [decide_eq_false e, Bool.false_and, Bool.and_false]
  · show _ = false
    rw [beq_eq_false_iff_ne]; intro e
    have := congrArg (has16 · d.toNat) e
    simp only [has16_and, has16_reg, has16_zero, hx, decide_true, decide_eq_true h, Bool.and_self] at this
    cases this

theorem deadAt_eq (p : PackedIrProg) (L : ByteArray) (q : Nat) :
    deadAt p L q = (decide ((pureDefDst (p.getSlot q)).toNat < 10) && !has (getSlotLive L p.numSlots (q + 1)).toUInt32 (pureDefDst (p.getSlot q)).toNat) := by
  unfold deadAt
  by_cases h : (pureDefDst (p.getSlot q)).toNat < 10
  · rw [and_reg_zero _ _ (by omega), has_u32]
  · rw [decide_eq_false h, Bool.false_and, Bool.false_and]

/-! ### The step of a branch, a call, an exit -/

section
variable (s E : ByteArray) (f : UInt32 → UInt32) (pc out : UInt32) (lo : UInt64)
theorem endF_ja (h : tagOf lo = 10) : endF s E f pc out lo = f (target pc lo) := by unfold endF; rw [h]; rfl
theorem endF_imm (h : tagOf lo = 11 ∨ tagOf lo = 13) : endF s E f pc out lo = (f (target pc lo) ||| out ||| bitR (dstOf lo) ||| 0) &&& 0x7FF := by
  unfold endF; rcases h with h | h <;> rw [h, ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide)]
theorem endF_reg (h : tagOf lo = 12 ∨ tagOf lo = 14) : endF s E f pc out lo = (f (target pc lo) ||| out ||| bitR (dstOf lo) ||| bitR (srcOf lo)) &&& 0x7FF := by
  unfold endF; rcases h with h | h <;> rw [h, ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide)]
theorem endF_call (h : tagOf lo = 15) : endF s E f pc out lo = if noCallee s (calleeOf s pc) then 0x7FF else 0x7C0 ||| f (calleeOf s pc) := by
  unfold endF; rw [h, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
theorem endF_exit (h : tagOf lo = 18) : endF s E f pc out lo = (r8 E 1024).toUInt32 := by
  unfold endF; rw [h, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
theorem endF_all (h : tagOf lo = 16 ∨ tagOf lo = 17) : endF s E f pc out lo = 0x7FF := by
  unfold endF; rcases h with h | h <;> rw [h, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
end

section
variable {p : PackedIrProg} (h : Plain 27 p) {q : UInt32} (hq : q.toNat < p.numSlots)
include h hq

theorem lo_code : r64 p.slots (q <<< 4) = (p.getSlot q.toNat).encodeSlot.1 := by
  rw [lo_eq h.toSized hq, ← (h.at_ _ hq).code]
theorem hi_code : r64 p.slots ((q <<< 4) + 8) = (p.getSlot q.toNat).encodeSlot.2 := by
  rw [hi_eq h.toSized hq, ← (h.at_ _ hq).code]
theorem tag_op : tagOf (r64 p.slots (q <<< 4)) = (tagNo (p.getSlot q.toNat)).toUInt32 := by rw [lo_code h hq, tag_code]
theorem tag_op_nat : (tagOf (r64 p.slots (q <<< 4))).toNat = (tagNo (p.getSlot q.toNat)).toNat := by rw [tag_op h hq, UInt8.toNat_toUInt32]
theorem tag_le : tagOf (r64 p.slots (q <<< 4)) ≤ 27 := by rw [lo_eq h.toSized hq]; exact h.tags _ hq
theorem tagNo_le : tagNo (p.getSlot q.toNat) ≤ 27 := by
  have := UInt32.le_iff_toNat_le.mp (tag_le h hq)
  rw [tag_op_nat h hq] at this; exact UInt8.le_iff_toNat_le.mpr this
theorem next_nat : (q + 1).toNat = q.toNat + 1 := succ_nat (by have := h.lt; omega)

/-- A slot that goes on to the next one, by its operation. -/
theorem step_inside (x : UInt8) (f : UInt32 → UInt32) (hi : ¬ (10 ≤ (tagNo (p.getSlot q.toNat)).toNat ∧ (tagNo (p.getSlot q.toNat)).toNat ≤ 18)) :
    stepF p.slots (effects.push x) f q = inside (effOp (p.getSlot q.toNat)) (p.getSlot q.toNat).encodeSlot.1 (f (q + 1)) := by
  rw [stepF_inside _ _ _ _ (tag_le h hq) (by rw [tag_op_nat h hq]; exact hi), lo_code h hq, eff_op _ _ (tagNo_le h hq)]
theorem step_end (x : UInt8) (f : UInt32 → UInt32) (hi : 10 ≤ (tagNo (p.getSlot q.toNat)).toNat ∧ (tagNo (p.getSlot q.toNat)).toNat ≤ 18) :
    stepF p.slots (effects.push x) f q = endF p.slots (effects.push x) f q (f (q + 1)) (p.getSlot q.toNat).encodeSlot.1 := by
  unfold stepF; dsimp only
  rw [ite_eq_right (fun e => (eff_end x _ (tag_le h hq)).mp e (by rw [tag_op_nat h hq]; exact hi)), lo_code h hq]

theorem target_nat (off : Int16) (ho : offOf (p.getSlot q.toNat).encodeSlot.1 = off.toInt32.toUInt32) : (target q (p.getSlot q.toNat).encodeSlot.1).toNat = jumpTargetPc q.toNat off := by
  rw [← SlabCursor.jumpU32_eq (by have := h.lt; omega) off]
  unfold target SlabCursor.jumpU32; rw [ho]

/-- The part of a requirement that a slot asks of the table it is in. -/
theorem solved_slot (hm : (scanProgFlags p).hasMacroOp = false) {x : UInt8} {ex : UInt16} (hx : x.toUInt16 = ex) {L : ByteArray}
    (hs : ∀ q : UInt32, q.toNat < p.numSlots → Sub (stepF p.slots (effects.push x) (tab L p.numSlots) q) (tab L p.numSlots q)) :
    if deadAt p L q.toNat then maskSub (getSlotLive L p.numSlots (q.toNat + 1)) (getSlotLive L p.numSlots q.toNat)
    else maskSub (slotLiveReq p ex L q.toNat) (getSlotLive L p.numSlots q.toNat) := by
  have hn := next_nat h hq
  have htab : ∀ {k : Nat} {t : UInt32}, t.toNat = k → tab L p.numSlots t = (getSlotLive L p.numSlots k).toUInt32 := fun e => by unfold tab; rw [e]
  have h0 := hs q hq
  rw [deadAt_eq]
  by_cases hi : 10 ≤ (tagNo (p.getSlot q.toNat)).toNat ∧ (tagNo (p.getSlot q.toNat)).toNat ≤ 18
  · rw [step_end h hq x _ hi] at h0
    have hd : pureDefDst (p.getSlot q.toNat) = 0xFF := by
      revert hi; generalize p.getSlot q.toNat = op
      cases op <;> first | exact fun _ => rfl | exact fun hi => absurd hi (by simp only [tagNo]; decide)
    rw [hd, ite_eq_right (by rw [show decide ((0xFF : UInt8).toNat < 10) = false from rfl, Bool.false_and]; decide)]
    apply maskSub_of; refine .trans ?_ h0
    have ht := tag_code (p.getSlot q.toNat)
    have hc : calleeOf p.slots q = (p.getSlot q.toNat).encodeSlot.2.toUInt32 := by unfold calleeOf; rw [hi_code h hq]
    have tn := fun off => target_nat h hq off
    have hsmall := regs_small (h.at_ _ hq)
    rw [← (h.at_ _ hq).code, tag_code, UInt8.toNat_toUInt32] at hsmall
    unfold slotLiveReq
    generalize p.getSlot q.toNat = op at hi tn hsmall ht hc ⊢
    have off_eq : ∀ (a b c d : UInt8) (off : Int16), offOf (IrOpView.packLo a b c d off.toUInt16 0) = off.toInt32.toUInt32 := fun a b c d off => by
      show (Int16.ofUInt16 (IrOpView.half2 _)).toInt32.toUInt32 = _; rw [IrOpView.half2_packLo]
    have imm : ∀ (off : Int16) (d : UInt8) (b : UInt8) (y : UInt32) (o : UInt16) (r : Nat), d.toNat < 32 →
        has ((regBit d ||| ((getSlotLive L p.numSlots (jumpTargetPc q.toNat off) ||| getSlotLive L p.numSlots (q.toNat + 1)) &&& ~~~0)) &&& allRegsMask).toUInt32 r = true →
        has (((getSlotLive L p.numSlots (jumpTargetPc q.toNat off)).toUInt32 ||| (getSlotLive L p.numSlots (q.toNat + 1)).toUInt32 ||| bitR d.toUInt32 ||| y) &&& 0x7FF) r = true := by
      intro off d b y o r hd
      rw [req_has, has_and, has_or, has_or, has_or, has16_or, has16_reg, has_u32, has_u32, has16_zero, has_all, has_bitR _ (by rw [UInt8.toNat_toUInt32]; exact hd), UInt8.toNat_toUInt32]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_false]
      rintro ⟨h11, ⟨h1, _⟩ | ⟨h1 | h1, _⟩⟩ <;> exact ⟨by simp [h1], h11⟩
    have reg : ∀ (off : Int16) (d s : UInt8) (r : Nat), d.toNat < 32 → s.toNat < 32 →
        has ((regBit d ||| regBit s ||| ((getSlotLive L p.numSlots (jumpTargetPc q.toNat off) ||| getSlotLive L p.numSlots (q.toNat + 1)) &&& ~~~0)) &&& allRegsMask).toUInt32 r = true →
        has (((getSlotLive L p.numSlots (jumpTargetPc q.toNat off)).toUInt32 ||| (getSlotLive L p.numSlots (q.toNat + 1)).toUInt32 ||| bitR d.toUInt32 ||| bitR s.toUInt32) &&& 0x7FF) r = true := by
      intro off d s r hd hs
      rw [req_has, has_and, has_or, has_or, has_or, has16_or, has16_or, has16_reg, has16_reg, has_u32, has_u32, has16_zero, has_all, has_bitR _ (by rw [UInt8.toNat_toUInt32]; exact hd),
        has_bitR _ (by rw [UInt8.toNat_toUInt32]; exact hs), UInt8.toNat_toUInt32, UInt8.toNat_toUInt32]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_false]
      rintro ⟨h11, (⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1 | h1, _⟩⟩ <;> exact ⟨by simp [h1], h11⟩
    have all : ∀ (u o d : UInt16), Sub ((u ||| (o &&& ~~~d)) &&& allRegsMask).toUInt32 0x7FF := fun u o d r hr => by
      rw [req_has, Bool.and_eq_true] at hr; rw [has_all]; exact hr.1
    cases op with
    | ja off =>
      rw [endF_ja _ _ _ _ _ _ ht, htab (tn off (off_eq ..))]
      intro r hr
      replace hr : has (((0 : UInt16) ||| (getSlotLive L p.numSlots (jumpTargetPc q.toNat off) &&& ~~~0)) &&& allRegsMask).toUInt32 r = true := hr
      rw [req_has, has16_zero, Bool.false_or, Bool.not_false, Bool.and_true, Bool.and_eq_true] at hr
      rw [has_u32]; exact hr.2
    | jcc64Imm c d off i | jcc32Imm c d off i =>
      rw [endF_imm _ _ _ _ _ _ (by first | exact .inl ht | exact .inr ht), dst_eq, htab (tn off (off_eq ..)), htab hn]
      have hd := (hsmall (by simp only [tagNo]; decide)).1
      simp only [IrOpView.encodeSlot, IrOpView.byte2_packLo] at hd ⊢
      exact fun r => imm off d 0 _ 0 r (by omega)
    | jcc64Reg c d s off | jcc32Reg c d s off =>
      rw [endF_reg _ _ _ _ _ _ (by first | exact .inl ht | exact .inr ht), dst_eq, src_eq, htab (tn off (off_eq ..)), htab hn]
      have hd := hsmall (by simp only [tagNo]; decide)
      simp only [IrOpView.encodeSlot, IrOpView.byte2_packLo, IrOpView.byte3_packLo] at hd ⊢
      exact fun r => reg off d s r (by omega) (by omega)
    | callImm c =>
      rw [endF_call _ _ _ _ _ _ ht, hc, show (IrOpView.callImm c).encodeSlot.2.toUInt32 = c from IrOpView.word0_packHi c 0]
      split
      · exact all calleeSavedMask (getSlotLive L p.numSlots c.toNat) 0
      · intro r hr
        replace hr : has ((calleeSavedMask ||| (getSlotLive L p.numSlots c.toNat &&& ~~~0)) &&& allRegsMask).toUInt32 r = true := hr
        rw [req_has, has16_zero, has16_callee, Bool.not_false, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true] at hr
        rw [has_or, has_callee, htab rfl, has_u32, Bool.or_eq_true]; exact hr.2
    | callSyscall c | callReg r => rw [endF_all _ _ _ _ _ _ (by first | exact .inl ht | exact .inr ht)]; exact all allRegsMask allRegsMask 0
    | exit =>
      rw [endF_exit _ _ _ _ _ _ ht, exit_eq]
      intro r hr
      replace hr : has ((ex ||| (0 &&& ~~~allRegsMask)) &&& allRegsMask).toUInt32 r = true := hr
      rw [req_has, has16_zero, Bool.false_and, Bool.or_false, Bool.and_eq_true, ← hx, ← has_u32] at hr
      have e : x.toUInt16.toUInt32 = x.toUInt32 := by apply UInt32.toNat_inj.mp; simp
      rw [← e]; exact hr.2
    | _ => exact absurd hi (by simp only [tagNo]; decide)
  · rw [step_inside h hq x _ hi, htab hn] at h0
    unfold inside at h0; rw [skips_eq _ (tagNo_le h hq)] at h0
    split
    · rename_i hd; rw [ite_eq_left hd] at h0; exact maskSub_of h0
    · rename_i hd; rw [ite_eq_right hd] at h0
      apply maskSub_of; refine .trans ?_ h0
      by_cases he : p.getSlot q.toNat = .empty
      · intro r hr
        unfold slotLiveReq at hr; rw [he] at hr
        replace hr : has (((0 : UInt16) ||| (0 &&& ~~~allRegsMask)) &&& allRegsMask).toUInt32 r = true := hr
        rw [req_has, has16_zero, Bool.false_and, Bool.or_false, Bool.and_false] at hr; cases hr
      have hsmall := regs_small (h.at_ _ hq) (by rw [← (h.at_ _ hq).code, tag_code, UInt8.toNat_toUInt32]; omega)
      rw [← (h.at_ _ hq).code] at hsmall
      have need := need_inside ex (p.getSlot q.toNat) hsmall (fits_op ex _ (tagNo_le h hq) hi he)
      by_cases hw : ∃ d v, p.getSlot q.toNat = .lddw d v
      · obtain ⟨d, v, hw⟩ := hw
        obtain ⟨hq1, he1⟩ := h.wide _ hq d v hw
        rw [← hn] at hq1 he1
        have h1 := hs (q + 1) hq1
        rw [step_inside h hq1 x _ (by rw [he1]; decide), he1, htab (k := q.toNat + 2) (by rw [next_nat h hq1, hn]), htab hn] at h1
        unfold slotLiveReq
        refine .trans (y := _) (fun r hr => ?_) (need (getSlotLive L p.numSlots (q.toNat + 2)) _ (.trans ?_ h1))
        · rw [hw] at hr ⊢; exact hr
        · unfold inside; split
          · exact .refl _
          · intro r hr
            rw [through_has _ _ _ _ (by decide) (by decide), hr]
            rw [has_u32] at hr
            rw [decide_eq_true (live_has _ _ _ _ hr)]; rfl
      · have hm := scanProgFlags_noMacroOp hm hq
        refine .trans (y := _) (fun r hr => ?_) (need (getSlotLive L p.numSlots (q.toNat + 1)) _ (.refl _))
        unfold slotLiveReq at hr
        revert hi he hw hm hr
        generalize p.getSlot q.toNat = op
        intro hi he hw hm hr
        cases op <;> first | exact hr | exact absurd rfl he | exact absurd ⟨_, _, rfl⟩ hw | exact absurd rfl (hm.1 _ _ _ _ _ _ _ _ _ _) | exact absurd rfl (hm.2 _ _ _ _ _ _ _ _ _) |
          exact absurd (by simp only [tagNo]; decide) hi

end

end Trjitt.Ir.FlatOptimizer.Live
