import Trjitt.Ir.QuickFrontTextRun

/-! # The program of a text that the first walk lets pass -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Trjitt.Ir.QuickFront.Text
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor FastFrontend
open Trjitt.Backend.X64Lazy (bitSet_test_set)

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.StackAliasFold.barrierLoop Trjitt.Ir.StackAliasFold.barrierLoop_eq Trjitt.Ir.StackAliasFold.scanBarriersLoop Trjitt.Ir.StackAliasFold.buildBarriers from Trjitt.Ir.StackAliasFold
open_private Trjitt.Ir.FastFrontend.slotTag Trjitt.Ir.FastFrontend.slotTag_eq Trjitt.Ir.FastFrontend.readU64LE_tag Trjitt.Ir.FastFrontend.callFlagsLoop_all from Trjitt.Ir.FastFrontend
open_private Trjitt.Ir.FastFrontend.set_numBits Trjitt.Ir.FastFrontend.Right Trjitt.Ir.FastFrontend.branchTo_lt from Trjitt.Ir.FrontWalk

/-! ## Bits below `n` -/

def tb (b : ByteArray) (q : Nat) : Bool := (⟨0, b⟩ : BitSet).test q

theorem tb_eq (n : Nat) (b : ByteArray) (q : Nat) : (⟨n, b⟩ : BitSet).test q = tb b q := rfl

theorem setU32_size (b : ByteArray) (i : UInt32) : (setU32 b i).size = b.size := by
  have := congrArg (fun s : BitSet => s.bytes.size) (setU32_eq 0 b i)
  exact this.trans (BitSet.size_set _ _)

theorem tb_set {b : ByteArray} {n q : Nat} (hb : n ≤ 8 * b.size) (hq : q < n) (i : UInt32) : tb (setU32 b i) q = (decide (q = i.toNat) || tb b q) := by
  unfold tb
  rw [setU32_eq]
  by_cases h : i.toNat / 8 < b.size
  · exact bitSet_test_set _ _ _ h
  · have ne : i.toNat ≠ q := by omega
    rw [BitSet.test_set_ne _ _ _ ne, decide_eq_false (Ne.symm ne), Bool.false_or]

/-- The same marks at the slots of the text. -/
structure Agree (n : Nat) (a b : ByteArray) : Prop where
  size : a.size = b.size
  room : n ≤ 8 * b.size
  bits : ∀ q < n, tb a q = tb b q

theorem Agree.set {n : Nat} {a b : ByteArray} (h : Agree n a b) (i : UInt32) : Agree n (setU32 a i) (setU32 b i) :=
  ⟨by rw [setU32_size, setU32_size, h.size], by rw [setU32_size]; exact h.room, fun q hq => by
    rw [tb_set (by rw [h.size]; exact h.room) hq, tb_set h.room hq, h.bits q hq]⟩

theorem Agree.out {n : Nat} {a b : ByteArray} (h : Agree n a b) (i : UInt32) (hi : n ≤ i.toNat) : Agree n (setU32 a i) b :=
  ⟨by rw [setU32_size, h.size], h.room, fun q hq => by
    rw [tb_set (by rw [h.size]; exact h.room) hq, h.bits q hq, decide_eq_false (by omega), Bool.false_or]⟩

theorem Agree.next {a b : ByteArray} {n pc : UInt32} (h : Agree n.toNat a b) (hp : (pc + 1).toNat = pc.toNat + 1) : Agree n.toNat (setU32 a (pc + 1)) (nextIn n pc b) := by
  unfold nextIn
  split
  · exact h.set _
  · rename_i g
    exact h.out _ (UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp g))

/-! ## Barriers and flags, slot by slot -/

def f1 (fl : UInt32) : Bool := fl &&& 1 != 0
def f2 (fl : UInt32) : Bool := fl &&& 2 != 0
def f4 (fl : UInt32) : Bool := fl &&& 4 != 0

theorem or_bit (a b m : UInt32) : ((a ||| b) &&& m != 0) = ((a &&& m != 0) || (b &&& m != 0)) := by
  have e : (a ||| b) &&& m = (a &&& m) ||| (b &&& m) := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or, Bool.and_or_distrib_right]
  rw [e]
  have z : ∀ x y : UInt32, x ||| y = 0 ↔ x = 0 ∧ y = 0 := fun x y => by
    constructor
    · intro h
      have h := congrArg UInt32.toNat h
      rw [UInt32.toNat_or, show (0 : UInt32).toNat = 0 from rfl, Nat.or_eq_zero_iff] at h
      exact ⟨UInt32.toNat_inj.mp h.1, UInt32.toNat_inj.mp h.2⟩
    · rintro ⟨rfl, rfl⟩; rfl
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, z, Decidable.not_and_iff_not_or_not]

theorem flags_out (x : UInt64 × UInt64) (fl : UInt32) :
    f1 (flOut x fl) = (f1 fl || (IrOpView.byte0 x.1 == 15) || (IrOpView.byte0 x.1 == 17)) ∧ f2 (flOut x fl) = (f2 fl || (IrOpView.byte0 x.1 == 16)) ∧
      f4 (flOut x fl) = (f4 fl || (IrOpView.byte0 x.1 == 17)) := by
  unfold flOut f1 f2 f4
  dsimp only
  generalize IrOpView.byte0 x.1 = t
  by_cases h15 : t = 15
  · subst h15
    rw [ite_eq_left rfl, or_bit, or_bit, or_bit]
    exact ⟨by rw [show ((1 : UInt32) &&& 1 != 0) = true from by decide]; simp, by rw [show ((1 : UInt32) &&& 2 != 0) = false from by decide]; simp,
      by rw [show ((1 : UInt32) &&& 4 != 0) = false from by decide]; simp⟩
  by_cases h16 : t = 16
  · subst h16
    rw [ite_eq_right h15, ite_eq_left rfl, or_bit, or_bit, or_bit]
    exact ⟨by rw [show ((2 : UInt32) &&& 1 != 0) = false from by decide]; simp, by rw [show ((2 : UInt32) &&& 2 != 0) = true from by decide]; simp,
      by rw [show ((2 : UInt32) &&& 4 != 0) = false from by decide]; simp⟩
  by_cases h17 : t = 17
  · subst h17
    rw [ite_eq_right h15, ite_eq_right h16, ite_eq_left rfl, or_bit, or_bit, or_bit]
    exact ⟨by rw [show ((5 : UInt32) &&& 1 != 0) = true from by decide]; simp, by rw [show ((5 : UInt32) &&& 2 != 0) = false from by decide]; simp,
      by rw [show ((5 : UInt32) &&& 4 != 0) = true from by decide]; simp⟩
  · rw [ite_eq_right h15, ite_eq_right h16, ite_eq_right h17]
    rw [beq_eq_false_iff_ne.mpr h15, beq_eq_false_iff_ne.mpr h16, beq_eq_false_iff_ne.mpr h17]
    simp only [Bool.or_false, and_self]

theorem flags_step (p : PackedIrProg) (rem pc : Nat) (a b c : Bool) :
    callFlagsLoop p (rem + 1) pc a b c = callFlagsLoop p rem (pc + 1) (a || (slotTag p pc == 15) || (slotTag p pc == 17)) (b || (slotTag p pc == 16)) (c || (slotTag p pc == 17)) := by
  conv => lhs; unfold callFlagsLoop
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    simp only [Bool.true_or]
    exact (callFlagsLoop_all p _ _).symm
  · rfl

/-- One slot of `barrierLoop`, for the tags of the lift. An `lddw` has an empty slot behind it. -/
theorem barrier_step {S bits barr T : ByteArray} {n pc : UInt32} {perm hcr : Bool} {x : UInt64 × UInt64} (hlt : pc < n) (hn : n.toNat < 2 ^ 27) (hS : S.size = 16 * n.toNat)
    (hlo : baReadU64LE S (16 * pc.toNat) = x.1) (hhi : baReadU64LE S (16 * pc.toNat + 8) = x.2)
    (sok : StepOk perm T n pc x)
    (h6 : IrOpView.byte0 x.1 = 6 → pc.toNat + 1 < n.toNat ∧ baReadU64LE S (16 * (pc.toNat + 1)) = 0) (ag : Agree n.toNat bits barr) :
    ∃ bits', barrierLoop S n pc bits hcr false = barrierLoop S n (pc + 1) bits' (hcr || (IrOpView.byte0 x.1 == 17)) false ∧ Agree n.toNat bits' (barrOut n pc x barr) := by
  have hpc := UInt32.lt_iff_toNat_lt.mp hlt
  have pos : (pc <<< 4).toNat = 16 * pc.toNat := u32_shl4_toNat (by omega)
  have p1 : (pc + 1).toNat = pc.toNat + 1 := u32_add_toNat (by show pc.toNat + 1 < 2 ^ 32; omega)
  have word : baReadU32LE S (16 * pc.toNat + 8) = IrOpView.word0 x.2 := by
    rw [← hhi]; unfold baReadU64LE
    rw [ite_eq_left (by omega : 16 * pc.toNat + 8 + 8 ≤ S.size)]
    exact (IrOpView.word0_packHi _ _).symm
  rw [barrierLoop, dite_eq_left hlt]
  unfold barrOut
  dsimp only
  rw [pos, hlo, word]
  have hT : ∀ t, IrOpView.byte0 x.1 = t → tgtOf pc x = if t == 15 then IrOpView.word0 x.2 else branchTo pc (Int16.ofUInt16 (IrOpView.half2 x.1)) := fun t e => by unfold tgtOf; rw [e]
  have le := sok.le
  have tg := sok.tgt
  generalize IrOpView.byte0 x.1 = tag at *
  rcases u8_all (P := fun t => t ≤ 18 → (t < 10 ∧ t ≠ 6) ∨ t = 6 ∨ (10 ≤ t ∧ t < 15) ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18) (by decide +kernel) tag le with
    ⟨g, g6⟩ | rfl | ⟨g1, g2⟩ | rfl | rfl | rfl | rfl
  · obtain ⟨a1, a2⟩ := u8_all (P := fun t => t < 10 → t ≠ 6 → (t < 28 && t - 10 ≥ 8 && t != 6) = true ∧ (t == 17) = false) (by decide +kernel) tag g g6
    rw [ite_eq_left a1, ite_eq_left g, a2, Bool.or_false]
    exact ⟨bits, rfl, ag⟩
  · obtain ⟨h1, h2⟩ := h6 rfl
    refine ⟨bits, ?_, ag⟩
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
      ite_eq_left (by omega : 16 * pc.toNat + 16 + 16 ≤ S.size), show 16 * pc.toNat + 16 = 16 * (pc.toNat + 1) by omega, h2]
    rw [show (IrOpView.byte0 0 == 0) = true by decide, ite_eq_left rfl, show ((6 : UInt8) == 17) = false by decide, Bool.or_false]
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := u8_all (P := fun t => 10 ≤ t → t < 15 → ¬ (t < 28 && t - 10 ≥ 8 && t != 6) = true ∧ t - 10 < 5 ∧ ¬ t < 10 ∧ t ≠ 18 ∧ ¬ t ≥ 16 ∧ (t == 15) = false ∧ (t == 17) = false)
      (by decide +kernel) tag g1 g2
    have hT := hT _ rfl
    rw [a6, ite_eq_right Bool.false_ne_true] at hT
    obtain ⟨h1, -⟩ | ⟨-, h1, -⟩ := tg g1 (UInt8.not_le.mp a5)
    · refine ⟨_, by rw [ite_eq_right a1, ite_eq_left a2, a7, Bool.or_false], ?_⟩
      rw [ite_eq_right a3, ite_eq_right a4, ite_eq_right a5, ite_eq_left h1]
      have : jumpU32 pc (Int16.ofUInt16 (IrOpView.half2 x.1)) = tgtOf pc x := by
        rw [hT] at h1 ⊢
        have h1 := UInt32.lt_iff_toNat_lt.mp h1
        unfold jumpU32
        dsimp only
        refine ite_eq_right ?_
        intro g
        have g := UInt32.le_iff_toNat_le.mp g
        have : (0x80000000 : UInt32).toNat = 2 ^ 31 := rfl
        change _ < _ at h1
        have : (pc + 1 + (Int16.ofUInt16 (IrOpView.half2 x.1)).toInt32.toUInt32).toNat < n.toNat := h1
        omega
      rw [this]; exact ag.set _
    · rw [h1] at a6; exact absurd a6 (by decide)
  · refine ⟨_, by rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), show ((15 : UInt8) == 17) = false by decide, Bool.or_false], ?_⟩
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    have hT := hT _ rfl
    rw [show ((15 : UInt8) == 15) = true by decide, ite_eq_left rfl] at hT
    rw [hT]
    split
    · exact ag.set _
    · rename_i g; exact ag.out _ (UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp g))
  · exact ⟨_, by rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), show ((16 : UInt8) == 17) = false by decide, Bool.or_false], ag.next p1⟩
  · exact ⟨_, by rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), show ((17 : UInt8) == 17) = true by decide, Bool.or_true], ag.next p1⟩
  · exact ⟨bits, by rw [show ((18 : UInt8) == 17) = false by decide, Bool.or_false]; rfl, ag⟩

/-! ## The whole walk -/

/-- What holds of the marks before slot `pc`: they are instructions, or `pc`, and a barrier is a leader. -/
structure Inv (n : Nat) (T l b : ByteArray) (pc : Nat) : Prop where
  rooml : n ≤ 8 * l.size
  roomb : n ≤ 8 * b.size
  op    : ∀ q < n, tb l q = true → opcT T q ≠ 0 ∨ q = pc
  sub   : ∀ q < n, tb b q = true → tb l q = true

theorem Inv.on {n : Nat} {T l b : ByteArray} {pc pc' : Nat} (h : Inv n T l b pc) (hop : opcT T pc ≠ 0) : Inv n T l b pc' :=
  ⟨h.rooml, h.roomb, fun q hq t => .inl ((h.op q hq t).elim id fun e => e ▸ hop), h.sub⟩

theorem nextIn_size (n pc : UInt32) (b : ByteArray) : (nextIn n pc b).size = b.size := by unfold nextIn; split <;> simp [setU32_size]

theorem tb_next {b : ByteArray} {n pc : UInt32} {q : Nat} (hb : n.toNat ≤ 8 * b.size) (hq : q < n.toNat) (hp : (pc + 1).toNat = pc.toNat + 1) :
    tb (nextIn n pc b) q = (decide (q = pc.toNat + 1) || tb b q) := by
  unfold nextIn
  split
  · rw [tb_set hb hq, hp]
  · rename_i g
    have := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp g)
    rw [decide_eq_false (by omega), Bool.false_or]

theorem Inv.next {T l b : ByteArray} {n pc : UInt32} {perm : Bool} {x : UInt64 × UInt64} (h : Inv n.toNat T l b pc.toNat) (hop : opcT T pc.toNat ≠ 0) (sok : StepOk perm T n pc x)
    (hp : (pc + 1).toNat = pc.toNat + 1) : Inv n.toNat T (leadOut n pc x l) (barrOut n pc x b) (pc.toNat + 1) := by
  have h' : Inv n.toNat T l b (pc.toNat + 1) := h.on hop
  -- a target first, then the slot behind
  have tgt : tgtOf pc x < n → opcT T (tgtOf pc x).toNat ≠ 0 → Inv n.toNat T (setU32 l (tgtOf pc x)) (setU32 b (tgtOf pc x)) (pc.toNat + 1) := fun _ h2 =>
    ⟨by rw [setU32_size]; exact h.rooml, by rw [setU32_size]; exact h.roomb, fun q hq t => by
      rw [tb_set h.rooml hq, Bool.or_eq_true, decide_eq_true_eq] at t
      exact t.elim (fun e => .inl (e ▸ h2)) (h'.op q hq), fun q hq t => by
      rw [tb_set h.roomb hq, Bool.or_eq_true, decide_eq_true_eq] at t
      rw [tb_set h.rooml hq, Bool.or_eq_true, decide_eq_true_eq]
      exact t.imp id (h.sub q hq)⟩
  have left : ∀ {l b}, Inv n.toNat T l b (pc.toNat + 1) → Inv n.toNat T (nextIn n pc l) b (pc.toNat + 1) := fun h =>
    ⟨by rw [nextIn_size]; exact h.rooml, h.roomb, fun q hq t => by
      rw [tb_next h.rooml hq hp, Bool.or_eq_true, decide_eq_true_eq] at t
      exact t.elim .inr (h.op q hq), fun q hq t => by
      rw [tb_next h.rooml hq hp, Bool.or_eq_true]; exact .inr (h.sub q hq t)⟩
  have both : Inv n.toNat T (nextIn n pc l) (nextIn n pc b) (pc.toNat + 1) :=
    ⟨(left h').rooml, by rw [nextIn_size]; exact h.roomb, (left h').op, fun q hq t => by
      rw [tb_next h.roomb hq hp, Bool.or_eq_true] at t
      rw [tb_next h.rooml hq hp, Bool.or_eq_true]; exact t.imp id (h.sub q hq)⟩
  have tg := sok.tgt
  unfold leadOut barrOut
  dsimp only
  by_cases a : IrOpView.byte0 x.1 < 10
  · rw [ite_eq_left a, ite_eq_left a]; exact h'
  rw [ite_eq_right a, ite_eq_right a]
  by_cases a18 : IrOpView.byte0 x.1 = 18
  · rw [a18, ite_eq_left (by decide), ite_eq_left rfl]; exact left h'
  rw [ite_eq_right a18]
  by_cases a16 : IrOpView.byte0 x.1 ≥ 16
  · rw [ite_eq_left a16, ite_eq_left a16]; exact both
  rw [ite_eq_right a16, ite_eq_right a16]
  rcases tg (UInt8.not_lt.mp a) (UInt8.not_le.mp a16) with ⟨g1, g2⟩ | ⟨g1, -⟩
  · rw [ite_eq_left g1, ite_eq_left g1]; exact left (tgt g1 g2)
  · rw [ite_eq_right g1, ite_eq_right g1]; exact left h'

theorem out_size (n pc : UInt32) (x : UInt64 × UInt64) (l : ByteArray) : (leadOut n pc x l).size = l.size := by
  unfold leadOut; dsimp only
  repeat' split
  all_goals simp only [nextIn_size, setU32_size]

theorem mark_marks {ver : Version} {reg funcs : ByteArray} {hg} {n : UInt32} {hn : n.toNat < 2 ^ 27} {T : ByteArray} {ht : T.size = 8 * n.toNat} {S : ByteArray} (hS : S.size = 16 * n.toNat)
    (hw : ∀ q < n.toNat, (baReadU64LE S (16 * q), baReadU64LE S (16 * q + 8)) = slot0 ver T n.toNat q) (p : PackedIrProg) (hp : p.slots = S) (rem : Nat) :
    ∀ (pc fl : UInt32) (lead barr bits : ByteArray) (r : Marks), n.toNat - pc.toNat = rem → pc.toNat ≤ n.toNat →
      mark ver true reg funcs (Trjitt.Backend.X64Lazy.classes ver) hg n hn pc fl T lead barr ht = r → r.fine = true → Agree n.toNat bits barr →
      (∃ b, barrierLoop S n pc bits (f4 fl) false = (b, f4 r.flags, false) ∧ Agree n.toNat b r.barr) ∧
      callFlagsLoop p (n.toNat - pc.toNat) pc.toNat (f1 fl) (f2 fl) (f4 fl) = (f1 r.flags, f2 r.flags, f4 r.flags) ∧
      (Inv n.toNat T lead barr pc.toNat → Inv n.toNat T r.lead r.barr n.toNat) ∧ r.lead.size = lead.size ∧ (∀ q < n.toNat, n.toNat ≤ 8 * lead.size → tb lead q = true → tb r.lead q = true) := by
  have tagOf : ∀ q < n.toNat, slotTag p q = IrOpView.byte0 (slot0 ver T n.toNat q).1 := fun q hq => by
    rw [slotTag_eq, readU64LE_tag p (by rw [hp]; omega), hp, ← hw q hq]
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pc fl lead barr bits r hrem hle h hr ag
    by_cases hlt : pc < n
    · have hpc := UInt32.lt_iff_toNat_lt.mp hlt
      obtain ⟨a, sok, h⟩ := mark_step hlt h hr
      obtain ⟨hop, -⟩ := fine_of a
      have hx := hw pc.toNat hpc
      have ht0 := tagOf pc.toNat hpc
      have six : cls ver (opcT T pc.toNat) = 8 → IrOpView.byte0 (slot0 ver T n.toNat pc.toNat).1 = 6 := fun h8 => by rw [slot0_eq]; exact (slot_tag a.endi).2.2.2.1 h8
      have six' : IrOpView.byte0 (slot0 ver T n.toNat pc.toNat).1 = 6 → cls ver (opcT T pc.toNat) = 8 := fun h6 => by
        rw [slot0_eq] at h6
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := @slot_tag ver (opcT T pc.toNat) (regsT T pc.toNat &&& 15) (regsT T pc.toNat ▷ 4) (offT T pc.toNat) (immT T pc.toNat) (immT T (pc.toNat + 1))
          n.toNat.toUInt32 (pc.toNat.toUInt32 + 1 + immT T pc.toNat) a.endi
        rw [h6] at g1 g2 g3 g5 g6
        have hk := a.known
        have k11 := (cls_ok ver (opcT T pc.toNat)).1
        generalize cls ver (opcT T pc.toNat) = k at *
        rcases u8_all (P := fun k => k ≤ 11 → k ≠ 0 → k = 1 ∨ k = 2 ∨ (k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 9 ∨ k = 10) ∨ k = 7 ∨ k = 8 ∨ k = 11) (by decide +kernel) k k11 hk with
          e | e | e | e | e | e
        · have g6 := g6 e; split at g6
          · exact absurd g6.1 (by decide)
          · exact absurd g6 (by decide)
        · exact absurd (g5 e) (by decide)
        · exact absurd rfl (g1 e).2
        · exact absurd (g2 e).1 (by decide)
        · exact e
        · exact absurd (g3 e) (by decide)
      have p1 : (pc + 1).toNat = pc.toNat + 1 := u32_add_toNat (by show pc.toNat + 1 < 2 ^ 32; omega)
      have flags := flags_out (slot0 ver T n.toNat pc.toNat) fl
      have h6 : IrOpView.byte0 (slot0 ver T n.toNat pc.toNat).1 = 6 → pc.toNat + 1 < n.toNat ∧ baReadU64LE S (16 * (pc.toNat + 1)) = 0 := fun g => by
        obtain ⟨w1, w2⟩ := a.wide (six' g)
        have := hw (pc.toNat + 1) w1
        rw [slot0_zero w2] at this
        exact ⟨w1, (Prod.mk.inj this).1⟩
      obtain ⟨bits', b1, b2⟩ := barrier_step (x := slot0 ver T n.toNat pc.toNat) (bits := bits) (hcr := f4 fl) hlt hn hS (congrArg Prod.fst hx) (congrArg Prod.snd hx) sok h6 ag
      have mono : ∀ q < n.toNat, n.toNat ≤ 8 * lead.size → tb lead q = true → tb (leadOut n pc (slot0 ver T n.toNat pc.toNat) lead) q = true := fun q hq hm t => by
        have nx : ∀ {b : ByteArray}, n.toNat ≤ 8 * b.size → tb b q = true → tb (nextIn n pc b) q = true := fun hb t => by rw [tb_next hb hq p1, t, Bool.or_true]
        unfold leadOut
        dsimp only
        repeat' split
        · exact t
        · exact nx hm t
        · exact nx (by rw [setU32_size]; exact hm) (by rw [tb_set hm hq, t, Bool.or_true])
        · exact nx hm t
      by_cases h8 : cls ver (opcT T pc.toNat) = 8
      · rw [ite_eq_left h8] at h
        obtain ⟨w1, w2⟩ := a.wide h8
        have p2 : (pc + 2).toNat = pc.toNat + 2 := u32_add_toNat (by show pc.toNat + 2 < 2 ^ 32; omega)
        have p12 : pc + 1 + 1 = pc + 2 := by rw [UInt32.add_assoc]; rfl
        have tag := six h8
        have lo : IrOpView.byte0 (slot0 ver T n.toNat pc.toNat).1 ≤ 9 := by rw [tag]; decide
        obtain ⟨-, o1, o2, o3⟩ := out_low (perm := false) (T := T) (n := n) (pc := pc) lead barr fl lo
        rw [o1, o2, o3] at h
        rw [o2] at b2
        have hlt1 : pc + 1 < n := UInt32.lt_iff_toNat_lt.mpr (by omega)
        have z := hw (pc.toNat + 1) w1
        rw [slot0_zero w2] at z
        have lo0 : IrOpView.byte0 ((0, 0) : UInt64 × UInt64).1 ≤ 9 := by decide
        obtain ⟨s0, -, o2', -⟩ := out_low (perm := false) (T := T) (n := n) (pc := pc + 1) lead barr fl lo0
        obtain ⟨bits2, c1, c2⟩ := barrier_step (bits := bits') (hcr := f4 fl) hlt1 hn hS (by rw [p1]; exact (Prod.mk.inj z).1) (by rw [p1]; exact (Prod.mk.inj z).2) s0
          (fun g => absurd g (by decide)) b2
        rw [o2'] at c2
        rw [tag, show ((6 : UInt8) == 17) = false by decide, Bool.or_false] at b1
        rw [show (IrOpView.byte0 ((0, 0) : UInt64 × UInt64).1 == 17) = false by decide, Bool.or_false, p12] at c1
        obtain ⟨⟨b, d1, d2⟩, d3, d4, d5, d6⟩ := ih (n.toNat - (pc + 2).toNat) (by omega) (pc + 2) fl lead barr bits2 r rfl (by omega) h hr c2
        refine ⟨⟨b, by rw [b1, c1, d1], d2⟩, ?_, fun i => d4 (i.on hop), d5, d6⟩
        have t1 := tagOf (pc.toNat + 1) w1
        rw [slot0_zero w2] at t1
        rw [show n.toNat - pc.toNat = (n.toNat - (pc + 2).toNat) + 1 + 1 by omega, flags_step, flags_step, ht0, tag, t1]
        rw [p2] at d3 ⊢
        rw [← d3]
        simp only [show ((6 : UInt8) == 15) = false by decide, show ((6 : UInt8) == 16) = false by decide, show ((6 : UInt8) == 17) = false by decide,
          show (IrOpView.byte0 (0 : UInt64) == 15) = false by decide, show (IrOpView.byte0 (0 : UInt64) == 16) = false by decide, show (IrOpView.byte0 (0 : UInt64) == 17) = false by decide,
          Bool.or_false]
      · rw [ite_eq_right h8] at h
        obtain ⟨⟨b, d1, d2⟩, d3, d4, d5, d6⟩ := ih (n.toNat - (pc + 1).toNat) (by omega) (pc + 1) _ _ _ bits' r rfl (by omega) h hr b2
        refine ⟨⟨b, by rw [b1, ← flags.2.2, d1], d2⟩, ?_, fun i => d4 (by rw [p1]; exact i.next hop sok p1), d5.trans (out_size _ _ _ _), fun q hq hm t =>
          d6 q hq (by rw [out_size]; exact hm) (mono q hq hm t)⟩
        rw [show n.toNat - pc.toNat = (n.toNat - (pc + 1).toNat) + 1 by omega, flags_step, ht0, ← flags.1, ← flags.2.1, ← flags.2.2, ← d3, p1]
    · have hge : n.toNat ≤ pc.toNat := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp hlt)
      rw [mark, dite_eq_right hlt] at h
      subst h
      refine ⟨⟨bits, by rw [barrierLoop, dite_eq_right hlt], ag⟩, by rw [show n.toNat - pc.toNat = 0 by omega]; rfl, fun i => ?_, rfl, fun _ _ _ t => t⟩
      rw [show n.toNat = pc.toNat by omega] at i ⊢; exact i

/-! ## The program -/

theorem read_eq {b : ByteArray} {o : Nat} (h : o + 8 ≤ b.size) : readU64LE b o = baReadU64LE b o := by
  rw [readU64LE_eq_fast]; exact ite_eq_left h

theorem mark_lifted {ver : Version} (cfg : AgaveConfig) {reg funcs : ByteArray} {hg} {n : UInt32} {hn : n.toNat < 2 ^ 27} {T : ByteArray} {ht : T.size = 8 * n.toNat} {entry : Nat}
    {r : Marks} (small : n.toNat < 2 ^ 25) (he : entry < n.toNat)
    (h : mark ver true reg funcs (Trjitt.Backend.X64Lazy.classes ver) hg n hn 0 0 T (((BitSet.empty n.toNat).set 0).set entry).bytes (((BitSet.empty n.toNat).set 0).set entry).bytes ht = r)
    (hr : r.fine = true) (hop : opcOr T entry.toUInt32 ≠ 0) :
    r.text = T ∧ r.stop = n ∧ ∃ p, Lifted ver cfg T n.toNat entry r.lead r.barr r.flags p := by
  have en : entry.toUInt32.toNat = entry := toUInt32_toNat (by omega)
  have hop : opcT T entry ≠ 0 := by
    have : opcOr T entry.toUInt32 = opcT T entry := by
      unfold opcOr; rw [byteAt_text (UInt32.lt_iff_toNat_lt.mpr (by rw [en]; exact he)) hn ht, en]
    rwa [this] at hop
  have hz : (zeroByteArray (16 * n.toNat)).size = 16 * n.toNat := zeroByteArray_size _
  obtain ⟨r1, r2, S, R, hS, words⟩ := mark_right (n.toNat - (0 : UInt32).toNat) 0 0 _ _ (zeroByteArray (16 * n.toNat)) r rfl (Nat.zero_le _) h hr hz
    (fun q _ _ => ⟨readU64LE_zeroByteArray _ _, readU64LE_zeroByteArray _ _⟩)
  have hw : ∀ q < n.toNat, (baReadU64LE S (16 * q), baReadU64LE S (16 * q + 8)) = slot0 ver T n.toNat q := fun q hq => by
    rw [← (words q (Nat.zero_le _) hq).1, read_eq (by omega), read_eq (by omega)]
  have e0 : (((BitSet.empty n.toNat).set 0).set entry).bytes.size = (n.toNat + 7) / 8 := by
    rw [BitSet.size_set, BitSet.size_set]; exact zeroByteArray_size _
  have hbs : (⟨n.toNat, (((BitSet.empty n.toNat).set 0).set entry).bytes⟩ : BitSet) = ((BitSet.empty n.toNat).set 0).set entry := by
    have : (((BitSet.empty n.toNat).set 0).set entry).numBits = n.toNat := by rw [set_numBits, set_numBits]; rfl
    cases hb : ((BitSet.empty n.toNat).set 0).set entry
    rw [hb] at this
    rw [← this]
  have t0 : ∀ q < n.toNat, tb (((BitSet.empty n.toNat).set 0).set entry).bytes q = (decide (q = entry) || (decide (q = 0) || false)) := fun q hq => by
    have z : ((BitSet.empty n.toNat).set 0).bytes.size = (n.toNat + 7) / 8 := by rw [BitSet.size_set]; exact zeroByteArray_size _
    have z' : (BitSet.empty n.toNat).bytes.size = (n.toNat + 7) / 8 := zeroByteArray_size _
    rw [← tb_eq n.toNat, hbs, bitSet_test_set _ _ _ (by rw [z]; omega), bitSet_test_set _ _ _ (by rw [z']; omega)]
    rw [bitSet_test_empty]
  have ag : Agree n.toNat (((BitSet.empty n.toNat).set 0).set entry).bytes (((BitSet.empty n.toNat).set 0).set entry).bytes := ⟨rfl, by rw [e0]; omega, fun _ _ => rfl⟩
  let p : PackedIrProg := ⟨ver, cfg, entry, n.toNat, S, ⟨n.toNat, r.lead⟩, T⟩
  obtain ⟨⟨b, b1, b2⟩, fl, inv, ls, mono⟩ := mark_marks hS hw p rfl (n.toNat - (0 : UInt32).toNat) 0 0 _ _ _ r rfl (Nat.zero_le _) h hr ag
  have op0 : opcT T 0 ≠ 0 := by
    have hlt : (0 : UInt32) < n := UInt32.lt_iff_toNat_lt.mpr (by show 0 < _; omega)
    exact (fine_of (mark_step hlt h hr).1).1
  have inv := inv ⟨by rw [e0]; omega, by rw [e0]; omega, fun q hq t => by
    rw [t0 q hq] at t
    simp only [Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at t
    rcases t with rfl | rfl
    · exact .inl hop
    · exact .inl op0, fun _ _ t => t⟩
  refine ⟨r1, r2, p, ?_, ht, small, he, ⟨S, rfl, hS, hw⟩, fun q hq => (words q (Nat.zero_le _) hq).2, ?_, ?_, ?_, ?_, ?_, inv.sub⟩
  · -- the verifier's own two passes
    obtain ⟨d, f, m⟩ := R
    have m := m n.toNat (fun q hq => f q (Nat.zero_le _) hq)
    rw [hbs] at m
    have d : verifyRawDecodeLoop ver T n.toNat 0 (zeroByteArray (16 * n.toNat)) ver.staticSyscalls = .ok S := d
    have m : verifyRawMarkLeadersLoopExact n.toNat S ver.staticSyscalls n.toNat 0 (((BitSet.empty n.toNat).set 0).set entry) = .ok ⟨n.toNat, r.lead⟩ := m
    have e1 : (T.size == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have e8 : (T.size % 8 != 0) = false := by rw [show T.size % 8 = 0 by omega]; rfl
    rw [verifyAndLiftPacked_eq_verifyRawToPackedExact]
    unfold verifyRawToPackedExact
    rw [ite_eq_left (by omega : T.size / 8 < 2 ^ 32), show T.size / 8 = n.toNat by omega]
    simp only [e1, e8, Bool.false_eq_true, ↓reduceIte, show ¬ entry ≥ n.toNat by omega, d, m, bind, Except.bind, pure, Except.pure]
    rfl
  · rw [ls, BitSet.size_set, BitSet.size_set]
  · refine ⟨b, ?_, b2.size, b2.bits⟩
    have e := barrierLoop_eq p n.toNat n (by omega) hS (n.toNat - (0 : UInt32).toNat) 0 (((BitSet.empty n.toNat).set 0).set entry).bytes false false rfl
    dsimp only at e
    rw [hbs] at e
    unfold buildBarriers
    refine Eq.trans e.symm ?_
    have b1 : barrierLoop S n 0 (((BitSet.empty n.toNat).set 0).set entry).bytes false false = (b, f4 r.flags, false) := b1
    show ((⟨n.toNat, (barrierLoop S n 0 _ false false).1⟩ : BitSet), (barrierLoop S n 0 _ false false).2.1, (barrierLoop S n 0 _ false false).2.2) = _
    rw [b1]; rfl
  · have fl : callFlagsLoop p n.toNat 0 false false false = (f1 r.flags, f2 r.flags, f4 r.flags) := fl
    unfold buildCallFlagsCfg
    show (match callFlagsLoop p n.toNat 0 false false false with | (hInt, hSys, hCReg) => _) = _
    rw [fl]; rfl
  · exact mono 0 (by omega) (by rw [e0]; omega) (by rw [t0 0 (by omega)]; simp)
  · exact fun q hq t => (inv.op q hq t).resolve_right (by omega)

#trjitt_verify_axioms mark_marks
#trjitt_verify_axioms mark_lifted
#trjitt_verify_axioms barrier_step
#trjitt_verify_axioms flags_step
#trjitt_verify_axioms flags_out
end Trjitt.Ir.QuickFront.Text
