-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatLiveSol

/-!
# The table of liveness while it grows

`Fine`: the table never says more than one more step would (`low`). So a step only adds (`Fine.write`), and what is dead at the end was dead all along.
`Sat`: a slot's step is within the table. It can only be lost by a change at a slot that it asks (`Sat.congr`).
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Live

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Ir.DeadStoreAndCopyDce (deadAt pureDefDst)

local macro_rules | `($x <<< $y) => `(ShiftLeft.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(ShiftRight.shiftRight $x $y)

/-! ## Reads and writes -/

/-- What is live in front of slot `k`. -/
def lv (L : ByteArray) (k : Nat) : UInt32 := (baReadU16LE L (2 * k)).toUInt32
def wr (L : ByteArray) (pc v : UInt32) : ByteArray := w16 L (pc <<< 1) v.toUInt16

theorem dbl_nat (t : UInt32) : (t <<< 1).toNat = 2 * (t.toNat % 2 ^ 31) := by
  show (HShiftLeft.hShiftLeft t (1 : UInt32)).toNat = _
  rw [UInt32.toNat_shiftLeft, show (1 : UInt32).toNat % 32 = 1 from rfl, Nat.shiftLeft_eq]; omega
theorem liveAt_eq (L : ByteArray) (t : UInt32) : liveAt L t = lv L (t.toNat % 2 ^ 31) := by
  unfold liveAt r16 lv; rw [dbl_nat]
theorem liveAt_low (L : ByteArray) (t : UInt32) (h : t.toNat < 2 ^ 31) : liveAt L t = lv L t.toNat := by rw [liveAt_eq, Nat.mod_eq_of_lt h]
theorem size_wr (L : ByteArray) (pc v : UInt32) : (wr L pc v).size = L.size := baWriteU16LE_size ..
theorem lv_wr (L : ByteArray) (pc v : UInt32) (h : pc.toNat < 2 ^ 27) (hs : 2 * pc.toNat + 2 ≤ L.size) (hv : v.toNat < 2048) (k : Nat) :
    lv (wr L pc v) k = if k = pc.toNat then v else lv L k := by
  unfold lv wr w16
  rw [dbl_nat, Nat.mod_eq_of_lt (by omega)]
  split
  · rename_i e; rw [e, baReadU16LE_write_self _ _ _ hs]
    apply UInt32.toNat_inj.mp; rw [UInt16.toNat_toUInt32, UInt32.toNat_toUInt16]; omega
  · rw [baReadU16LE_write_disjoint _ _ _ _ (by omega)]

/-! ## A table that grows -/

/-- `L` is a table for `n` slots. -/
structure Shape (n : Nat) (L : ByteArray) : Prop where
  size  : L.size = 2 * n + 48
  over  : ∀ k, n ≤ k → lv L k = 0
  small : ∀ k, (lv L k).toNat < 2048
/-- No slot of the table says more than one more step for the code `s` would. -/
structure Fine (s E : ByteArray) (n : Nat) (L : ByteArray) : Prop extends Shape n L where
  low   : ∀ q : UInt32, q.toNat < n → Sub (lv L q.toNat) (stepF s E (liveAt L) q)

def Le (L L' : ByteArray) : Prop := ∀ k, Sub (lv L k) (lv L' k)
theorem Le.refl (L : ByteArray) : Le L L := fun _ => .refl _
theorem Le.trans {A B C : ByteArray} (h : Le A B) (k : Le B C) : Le A C := fun i => (h i).trans (k i)

section
variable {s E : ByteArray} {n : Nat} {L : ByteArray}

theorem Fine.liveSmall (h : Fine s E n L) (t : UInt32) : (liveAt L t).toNat < 2048 := by rw [liveAt_eq]; exact h.small _
theorem Le.live {L' : ByteArray} (h : Le L L') (t : UInt32) : Sub (liveAt L t) (liveAt L' t) := by rw [liveAt_eq, liveAt_eq]; exact h _

theorem live_eq (h : Shape n L) (q : Nat) : (getSlotLive L n q).toUInt32 = if q < n then lv L q else 0 := by
  have hs := h.size
  unfold getSlotLive
  split
  · rename_i hq
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hq
    rw [ite_eq_left hq.1]
    have e : readU16LE L (2 * q) = baReadU16LE L (2 * q) := by unfold readU16LE baReadU16LE; rw [ite_eq_left hq.2]
    rw [e]; apply ext; intro r
    have hsm := (small_iff _).mp (h.small q) r
    unfold lv at hsm ⊢
    rw [has_u32] at hsm ⊢; rw [has_u32, has16_and, has16_all]
    by_cases hr : r < 11
    · rw [decide_eq_true hr, Bool.and_true]
    · rw [hsm (by omega), Bool.false_and]
  · rename_i hq
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hq
    rw [ite_eq_right (fun hc => hq ⟨hc, by omega⟩)]; rfl
theorem tab_eq (h : Shape n L) (t : UInt32) : tab L n t = if t.toNat < n then lv L t.toNat else 0 := live_eq h _
theorem tab_live (h : Shape n L) (hn : n < 2 ^ 27) (t : UInt32) : Sub (tab L n t) (liveAt L t) := by
  rw [tab_eq h]; split
  · rw [liveAt_low _ _ (by omega)]; exact .refl _
  · intro r hr; rw [has_zero] at hr; cases hr

/-- One step written into the table. -/
theorem Fine.write (h : Fine s E n L) (hn : n < 2 ^ 27) (hE : (r8 E 1024).toNat < 2048) {pc : UInt32} (hp : pc.toNat < n) :
    let L' := wr L pc (stepF s E (liveAt L) pc)
    Fine s E n L' ∧ Le L L' ∧ (∀ k, lv L' k = if k = pc.toNat then stepF s E (liveAt L) pc else lv L k) := by
  intro L'
  have hv := stepF_small s E pc h.liveSmall hE
  have hs := h.size
  have e := lv_wr L pc _ (by omega) (by omega) hv
  have le : Le L L' := fun k => by
    show Sub _ (lv (wr ..) k); rw [e]; split
    · rename_i ek; rw [ek]; exact h.low pc hp
    · exact .refl _
  refine ⟨⟨⟨(size_wr ..).trans hs, fun k hk => ?_, fun k => ?_⟩, fun q hq => ?_⟩, le, e⟩
  · show lv (wr ..) k = 0; rw [e, ite_eq_right (by omega)]; exact h.over k hk
  · show (lv (wr ..) k).toNat < _; rw [e]; split
    · exact hv
    · exact h.small k
  · have m := stepF_mono s E q le.live h.liveSmall
    show Sub (lv (wr ..) q.toNat) _; rw [e]; split
    · rename_i ek; rw [UInt32.toNat_inj.mp ek] at m ⊢; exact m
    · exact (h.low q hq).trans m

/-- The step of slot `q` is within the table. -/
def Sat (s E : ByteArray) (n : Nat) (L : ByteArray) (q : UInt32) : Prop := Sub (stepF s E (tab L n) q) (lv L q.toNat)

/-- What slot `q` asks for. -/
def Asks (s : ByteArray) (q t : UInt32) : Prop :=
  (Falls (r64 s (q <<< 4)) ∧ t = q + 1) ∨ (Jumps (r64 s (q <<< 4)) ∧ t = target q (r64 s (q <<< 4))) ∨
    ((tagOf (r64 s (q <<< 4))).toNat = 15 ∧ noCallee s (calleeOf s q) = false ∧ t = calleeOf s q)

theorem step_agree {x : UInt8} {L' : ByteArray} {q : UInt32} (h : Fine s (effects.push x) n L) (h' : Fine s (effects.push x) n L') (ht : tagOf (r64 s (q <<< 4)) ≤ 27)
    (ha : ∀ t, Asks s q t → t.toNat < n → lv L' t.toNat = lv L t.toNat) : stepF s (effects.push x) (tab L' n) q = stepF s (effects.push x) (tab L n) q := by
  have key : ∀ t, Asks s q t → tab L' n t = tab L n t := fun t a => by
    rw [tab_eq h.toShape, tab_eq h'.toShape]; split
    · rename_i hlt; exact ha t a hlt
    · rfl
  exact stepF_congr s x q ht (fun f => key _ (.inl ⟨f, rfl⟩)) (fun j => key _ (.inr (.inl ⟨j, rfl⟩))) (fun e c => key _ (.inr (.inr ⟨e, c, rfl⟩)))

theorem Sat.congr {x : UInt8} {L' : ByteArray} {q : UInt32} (hs : Sat s (effects.push x) n L q) (h : Fine s (effects.push x) n L) (h' : Fine s (effects.push x) n L')
    (ht : tagOf (r64 s (q <<< 4)) ≤ 27) (hq : lv L' q.toNat = lv L q.toNat) (ha : ∀ t, Asks s q t → t.toNat < n → lv L' t.toNat = lv L t.toNat) : Sat s (effects.push x) n L' q := by
  unfold Sat; rw [step_agree h h' ht ha, hq]; exact hs

/-- A value that is the step of the table before. -/
theorem Sat.of_step {x : UInt8} {L' : ByteArray} {q : UInt32} (h : Fine s (effects.push x) n L) (h' : Fine s (effects.push x) n L') (hn : n < 2 ^ 27)
    (ht : tagOf (r64 s (q <<< 4)) ≤ 27) (hq : lv L' q.toNat = stepF s (effects.push x) (liveAt L) q) (ha : ∀ t, Asks s q t → t.toNat < n → lv L' t.toNat = lv L t.toNat) :
    Sat s (effects.push x) n L' q := by
  unfold Sat; rw [step_agree h h' ht ha, hq]
  exact stepF_mono _ _ _ (tab_live h.toShape hn) (tab_small L n)

end

/-! ## What a slot asks for is a way out of it -/

section
variable {p : PackedIrProg} (h : Plain 27 p) {q : UInt32} (hq : q.toNat < p.numSlots)
include h hq

theorem asks_flow {t : UInt32} (ha : Asks p.slots q t) (ht : t.toNat < p.numSlots) :
    (t.toNat = q.toNat + 1 ∧ (p.getSlot q.toNat).isBlockTerminator = false) ∨ ((p.getSlot q.toNat).isBlockTerminator = true ∧ HasFlowEdge p q.toNat t.toNat) ∨
      (∃ c, p.getSlot q.toNat = .callImm c ∧ c.toNat = t.toNat ∧ p.getSlot c.toNat ≠ .empty) := by
  have hn := next_nat h hq
  have tn := fun off => target_nat h hq off
  have hc : calleeOf p.slots q = (p.getSlot q.toNat).encodeSlot.2.toUInt32 := by unfold calleeOf; rw [hi_code h hq]
  have tl := tagNo_le h hq
  have off_eq : ∀ (a b c d : UInt8) (off : Int16), offOf (IrOpView.packLo a b c d off.toUInt16 0) = off.toInt32.toUInt32 := fun a b c d off => by
    show (Int16.ofUInt16 (IrOpView.half2 _)).toInt32.toUInt32 = _; rw [IrOpView.half2_packLo]
  unfold Asks Falls Jumps at ha
  rw [tag_op_nat h hq, lo_code h hq] at ha
  unfold HasFlowEdge
  generalize p.getSlot q.toNat = op at ha tn hc tl ⊢
  have call : ∀ c, op = .callImm c → t = calleeOf p.slots q → noCallee p.slots (calleeOf p.slots q) = false → ∃ c, op = .callImm c ∧ c.toNat = t.toNat ∧ p.getSlot c.toNat ≠ .empty := fun c e et nc => by
    refine ⟨c, e, ?_⟩
    have ec : calleeOf p.slots q = c := by rw [hc, e]; exact IrOpView.word0_packHi c 0
    rw [ec] at et nc; refine ⟨by rw [et], fun he => ?_⟩
    have hlt : c.toNat < p.numSlots := by rw [← et]; exact ht
    have := h.lt; have hsz := h.slots
    unfold noCallee at nc
    rw [tag_op h hlt, he, shl4 (by omega), decide_eq_true (by omega)] at nc; cases nc
  cases op with
  | ja off =>
    rcases ha with ⟨f, _⟩ | ⟨_, e⟩ | ⟨e, _⟩
    · exact absurd f (by simp only [tagNo]; decide)
    · exact .inr (.inl ⟨rfl, by rw [e, tn off (off_eq ..)]⟩)
    · exact absurd e (by simp only [tagNo]; decide)
  | jcc64Imm c d off i | jcc32Imm c d off i | jcc64Reg c d s off | jcc32Reg c d s off =>
    rcases ha with ⟨_, e⟩ | ⟨_, e⟩ | ⟨e, _⟩
    · exact .inr (.inl ⟨rfl, .inr (by rw [e, hn])⟩)
    · exact .inr (.inl ⟨rfl, .inl (by rw [e, tn off (off_eq ..)])⟩)
    · exact absurd e (by simp only [tagNo]; decide)
  | callImm c =>
    rcases ha with ⟨f, _⟩ | ⟨f, _⟩ | ⟨_, nc, e⟩
    · exact absurd f (by simp only [tagNo]; decide)
    · exact absurd f (by simp only [tagNo]; decide)
    · exact .inr (.inr (call c rfl e nc))
  | callSyscall | callReg | exit =>
    rcases ha with ⟨f, _⟩ | ⟨f, _⟩ | ⟨f, _⟩ <;> exact absurd f (by simp only [tagNo]; decide)
  | fusedCmpBranch | macroOp => exact absurd tl (by simp only [tagNo]; decide)
  | _ =>
    rcases ha with ⟨_, e⟩ | ⟨f, _⟩ | ⟨e, _⟩
    · exact .inl ⟨by rw [e, hn], rfl⟩
    · exact absurd f (by simp only [tagNo]; decide)
    · exact absurd e (by simp only [tagNo]; decide)

end

end Trjitt.Ir.FlatOptimizer.Live
