import Trjitt.Ir.QuickFrontAccess

/-! # Additions to copies of `r10`, and accesses, in main's fold -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.StackAliasFold.Rep Trjitt.Ir.StackAliasFold.Rep.mask Trjitt.Ir.StackAliasFold.foldBaseOff
  Trjitt.Ir.StackAliasFold.liveM Trjitt.Ir.StackAliasFold.bit10 from Trjitt.Ir.StackAliasFold

theorem copies_id {m : UInt64} {d : UInt8} (hd : d < 10) (hb : bit m d.toUInt64 = true) : (copies m d).toUInt16 = m.toUInt16 := by
  rw [copies16 m hd]
  rw [bit16 m hd] at hb
  unfold liveM at hb
  have hp : ∃ k, k < 16 ∧ (bit10 d).toNat = 2 ^ k := by
    refine ⟨d.toNat, ?_, ?_⟩
    · have := UInt8.lt_iff_toNat_lt.mp hd; have e : (10 : UInt8).toNat = 10 := rfl; omega
    · exact u8_all (P := fun d => d < 10 → (bit10 d).toNat = 2 ^ d.toNat) (by decide +kernel) d hd
  obtain ⟨k, _, hk⟩ := hp
  have hb' : m.toUInt16.toNat.testBit k = true := by
    apply Classical.byContradiction
    intro hf
    refine (bne_iff_ne.mp hb) (UInt16.toNat_inj.mp ?_)
    rw [UInt16.toNat_and, hk]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, show (0 : UInt16).toNat = 0 from rfl, Nat.zero_testBit]
    by_cases h : k = i
    · subst h; rw [Bool.eq_false_iff.mpr hf, Bool.false_and]
    · simp [h]
  apply UInt16.toNat_inj.mp
  rw [UInt16.toNat_or, hk]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases h : k = i
  · subst h; rw [hb', Bool.true_or]
  · simp [h]

/-- `add` or `sub` of a constant to a register, as main's fold steps. -/
def addStep (e : AliasEnv) (d : UInt8) (down : Bool) (i : Int) : Option IrOpView × UInt8 × AliasEnv :=
  if (e.mask == 0) = true then (none, 1, e) else
    match e.get? d with
    | some x =>
      let s : Int := if down then x.toInt - i else x.toInt + i
      if (decide (-65536 ≤ s) && decide (s ≤ 65536)) = true then (none, 1, e.set d (Int32.ofInt s)) else (none, 1, e.kill d)
    | none => (none, 1, e.kill d)

section
variable {ver : Version} {T : ByteArray} {n q : Nat} {m : UInt64} {t : ByteArray} {e : AliasEnv} {a : Bool}

local notation "opc" => opcT T q
local notation "dst" => (regsT T q &&& 15)
local notation "src" => (regsT T q ▷ 4)

theorem step_bump (hk : opc = 0x07) (hd : dst = 10) :
    stepAliasOp ver a e (op0 ver T n q) = (none, 1, .empty) := by
  rw [op_imm .add (.inl ⟨hk, rfl⟩), hd]; rfl

/-- `down`: a subtraction. -/
theorem step_add (down : Bool) (hk : (down = false ∧ kindE ver opc = 9) ∨ (down = true ∧ kindE ver opc = 10)) (hr : RelA m t e) (hd : dst < 10) (ht : 40 ≤ t.size) :
    (stepAliasOp ver a e (op0 ver T n q)).1 = none ∧ (stepAliasOp ver a e (op0 ver T n q)).2.1 = 1 ∧
      (let x := moved t (dst).toUInt32 down (immT T q)
       if bit m (dst).toUInt64 = true ∧ x ≠ 0x80000000 then RelA m (w32 t ((dst).toUInt32 ◁ 2) x) (nxt (stepAliasOp ver a e (op0 ver T n q)))
       else RelA (kill m (dst).toUInt64) t (nxt (stepAliasOp ver a e (op0 ver T n q)))) := by
  have K := kindOk ver opc
  have hmv := moved_eq t (dst).toUInt32 down (immT T q)
  have hg := get_rel hr hd
  -- the step in one form for both
  have hx : stepAliasOp ver a e (op0 ver T n q) = addStep e dst down (Int32.ofUInt32 (immT T q)).toInt := by
    unfold addStep
    rcases hk with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
    · rw [op_imm .add (.inl ⟨K.k9.mp hk, rfl⟩)]
      unfold stepAliasOp
      simp only [not10 hd, Bool.false_eq_true, ↓reduceIte]
      cases e.get? dst <;> rfl
    · obtain ⟨h1, h2⟩ := K.k10 hk
      rw [op_imm .sub (.inr (.inl ⟨h1, hk, rfl⟩))]
      unfold stepAliasOp
      simp only [not10 hd, h2, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      cases e.get? dst <;> rfl
  rw [hx]
  unfold addStep
  dsimp only at hmv ⊢
  by_cases hz : (e.mask == 0) = true
  · have h1 : m.toUInt16 = 0 := by rw [← Rep.mask hr]; exact beq_iff_eq.mp hz
    have hb : bit m (dst).toUInt64 = false := by rw [bit16 m hd, h1]; unfold liveM; rw [show (0 : UInt16) &&& _ = 0 from UInt16.zero_and]; rfl
    simp only [hz, hb, Bool.false_eq_true, false_and, ↓reduceIte]
    exact ⟨by trivial, by trivial, rel_none hr hz hd⟩
  · rw [ite_eq_right hz, hg]
    cases hb : bit m (dst).toUInt64
    · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
      exact ⟨by trivial, by trivial, rel_kill hr hd⟩
    · simp only [↓reduceIte, true_and]
      by_cases hs : (decide (-65536 ≤ (if down = true then (Int32.ofUInt32 (r32 t ((dst).toUInt32 ◁ 2))).toInt - (Int32.ofUInt32 (immT T q)).toInt
          else (Int32.ofUInt32 (r32 t ((dst).toUInt32 ◁ 2))).toInt + (Int32.ofUInt32 (immT T q)).toInt)) &&
          decide ((if down = true then (Int32.ofUInt32 (r32 t ((dst).toUInt32 ◁ 2))).toInt - (Int32.ofUInt32 (immT T q)).toInt
          else (Int32.ofUInt32 (r32 t ((dst).toUInt32 ◁ 2))).toInt + (Int32.ofUInt32 (immT T q)).toInt) ≤ 65536)) = true
      · rw [ite_eq_left hs] at hmv
        rw [ite_eq_left hs, ite_eq_left hmv.1]
        refine ⟨rfl, rfl, ?_⟩
        show RelA m _ (e.set dst (Int32.ofInt _))
        rw [← hmv.2]
        exact rel_mask (rel_set hr ht hd _) (copies_id hd hb).symm
      · rw [ite_eq_right hs] at hmv
        rw [ite_eq_right hs, ite_eq_right (not_not_intro hmv)]
        exact ⟨rfl, rfl, rel_kill hr hd⟩

end
end Trjitt.Ir.QuickFront.Fuse
