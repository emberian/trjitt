import Trjitt.Ir.QuickFrontFold

/-! # From slot to slot in main's fold -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.StackAliasFold.isEntryBarrier Trjitt.Ir.StackAliasFold.nextAliasPair Trjitt.Ir.StackAliasFold.callxEntry Trjitt.Ir.StackAliasFold.entryU32
  Trjitt.Ir.StackAliasFold.entryU32_eq from Trjitt.Ir.StackAliasFold

set_option quotPrecheck false

section
variable {ver : Version} {cfg : AgaveConfig} {T : ByteArray} {n entry : Nat} {lead barr slots : ByteArray}

local notation "PP" => srcProg ver cfg T n entry lead slots
local notation "BB" => (⟨n, barr⟩ : BitSet)
local notation "LL" => (⟨n, lead⟩ : BitSet)

theorem Src.entryOk (P : Src ver cfg T n entry lead barr slots) {q : Nat} (h : q < n) (h0 : opcT T q ≠ 0) : entryOf ver (opcT T q) ≠ 0 := (P.fine q h).entry h0
theorem Src.src10 (P : Src ver cfg T n entry lead barr slots) {q : Nat} (h : q < n) (h0 : opcT T q ≠ 0) : (regsT T q ▷ 4) ≤ 10 := (P.fine q h).src.resolve_right h0

theorem step_empty (a : Bool) (e : AliasEnv) (h : opcT T q = 0) : stepAliasOp ver a e (op0 ver T n q) = (none, 0, .empty) := by
  have : op0 ver T n q = .empty := by unfold op0 slot0; simp only [h, ↓reduceIte]; rfl
  rw [this]; rfl

/-- Only an `lddw` hands on an environment to the slot behind the next. -/
theorem kind2 (P : Src ver cfg T n entry lead barr slots) (a : Bool) (e : AliasEnv) {q : Nat} (h : q < n) (h2 : (stepAliasOp ver a e (op0 ver T n q)).2.1 = 2) : opcT T q = 0x18 := by
  apply Classical.byContradiction
  intro hne
  by_cases h0 : opcT T q = 0
  · rw [step_empty a e h0] at h2; exact absurd h2 (by decide)
  have K := kindOk ver (opcT T q)
  have he := P.entryOk h h0
  have hs := P.src10 h h0
  -- the environment does not matter for the kind of step
  have cases17 : ∀ k : UInt8, k ≤ 16 → k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 :=
    u8_all (by decide +kernel)
  have two : ∀ op : IrOpView, (∀ d x, op ≠ .lddw d x) → (stepAliasOp ver a e op).2.1 ≠ 2 := by
    intro op hop
    unfold stepAliasOp
    split <;> (try dsimp only) <;> repeat' split
    all_goals first | exact (show (0 : UInt8) ≠ 2 by decide) | exact (show (1 : UInt8) ≠ 2 by decide) | exact absurd rfl (hop _ _)
  refine two _ ?_ h2
  intro d x e'
  rcases cases17 _ K.le16 with k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k
  · unfold op0 at e'; rw [slot_load h0 he k] at e'; unfold IrOpView.decodeSlot at e'; simp only [IrOpView.byte0_packLo] at e'; cases e'
  · unfold op0 at e'; rw [slot_store h0 he k] at e'; unfold IrOpView.decodeSlot at e'; simp only [IrOpView.byte0_packLo] at e'; cases e'
  · unfold op0 at e'; rw [slot_storeImm h0 he k] at e'; unfold IrOpView.decodeSlot at e'; simp only [IrOpView.byte0_packLo] at e'; cases e'
  · rcases op_kind3 (n := n) h0 k with ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at e' <;> cases e'
  · rcases op_kind4 (n := n) h0 k with ⟨_, _, _, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at e' <;> cases e'
  · rcases op_kind5 (n := n) h0 k with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at e' <;> cases e'
  · rcases op_kind6 (n := n) h0 k with ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ <;> rw [e] at e' <;> cases e'
  · rcases op_kind7 (n := n) h0 k with ⟨_, e⟩ | e <;> rw [e] at e' <;> cases e'
  · rw [op_kind8 (K.k8.mp k)] at e'; cases e'
  · rw [op_imm .add (.inl ⟨K.k9.mp k, rfl⟩)] at e'; cases e'
  · rw [op_imm .sub (.inr (.inl ⟨(K.k10 k).1, k, rfl⟩))] at e'; cases e'
  · rw [op_imm .lsh (.inr (.inr (.inl ⟨K.k11.mp k, rfl⟩)))] at e'; cases e'
  · rw [op_imm .rsh (.inr (.inr (.inr ⟨K.k12.mp k, rfl⟩)))] at e'; cases e'
  · rw [op_call (K.k13.mp k)] at e'; split at e' <;> cases e'
  · exact hne (K.k14.mp k)
  · obtain ⟨_, e⟩ := op_callx (ver := ver) (n := n) (K.k15.mp k); rw [e] at e'; cases e'
  · obtain ⟨_, e⟩ := op_endian (n := n) h0 k; rw [e] at e'; cases e'

/-- The step of slot `q`, in the environment with which the fold reads it. -/
def stepAt (ver : Version) (cfg : AgaveConfig) (T : ByteArray) (n entry : Nat) (lead barr slots : ByteArray) (hcr : Bool) (q : Nat) : Option IrOpView × UInt8 × AliasEnv :=
  stepAliasOp ver (!hcr) (curAt (srcProg ver cfg T n entry lead slots) ⟨n, barr⟩ hcr q) (op0 ver T n q)

theorem env_succ (P : Src ver cfg T n entry lead barr slots) (hcr : Bool) {q : Nat} (h : q < n) :
    envAt PP BB hcr (q + 1) = nextAliasPair (stepAt ver cfg T n entry lead barr slots hcr q).2.1 (stepAt ver cfg T n entry lead barr slots hcr q).2.2 (envAt PP BB hcr q).2 := by
  rw [envAt]; dsimp only; rw [P.op h]; rfl

/-- At an instruction no environment waits for the slot behind. -/
theorem fresh (P : Src ver cfg T n entry lead barr slots) (hcr : Bool) : ∀ {q : Nat}, q ≤ n → (q < n → opcT T q ≠ 0) → (envAt PP BB hcr q).2 = .empty
  | 0, _, _ => rfl
  | q + 1, h, h0 => by
    rw [env_succ P hcr (by omega)]
    unfold nextAliasPair
    dsimp only
    split
    · rename_i h2
      have := kind2 P _ _ (by omega) (beq_iff_eq.mp h2)
      obtain ⟨h3, h4⟩ := (P.fine q (by omega)).wide this
      exact absurd h4 (h0 h3)
    · rfl

theorem env_next (P : Src ver cfg T n entry lead barr slots) (hcr : Bool) {q : Nat} (h : q < n) (h0 : opcT T q ≠ 0) (h2 : (stepAt ver cfg T n entry lead barr slots hcr q).2.1 ≠ 2) :
    (envAt PP BB hcr (q + 1)).1 = nxt (stepAt ver cfg T n entry lead barr slots hcr q) := by
  rw [env_succ P hcr h, fresh P hcr (Nat.le_of_lt h) fun _ => h0]
  unfold nextAliasPair nxt
  dsimp only
  have k012 : ∀ op, (stepAliasOp ver (!hcr) (curAt PP BB hcr q) op).2.1 = 0 ∨ (stepAliasOp ver (!hcr) (curAt PP BB hcr q) op).2.1 = 1 ∨ (stepAliasOp ver (!hcr) (curAt PP BB hcr q) op).2.1 = 2 := by
    intro op
    unfold stepAliasOp
    split <;> (try dsimp only) <;> repeat' split
    all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
  rcases k012 (op0 ver T n q) with k | k | k
  · have k : (stepAt ver cfg T n entry lead barr slots hcr q).2.1 = 0 := k
    rw [k]; rfl
  · have k : (stepAt ver cfg T n entry lead barr slots hcr q).2.1 = 1 := k
    rw [k]; rfl
  · exact absurd k h2

/-- Behind an `lddw` and its second half. -/
theorem env_wide (P : Src ver cfg T n entry lead barr slots) (hcr : Bool) {q : Nat} (h : q + 1 < n) (h0 : opcT T q ≠ 0) (h1 : opcT T (q + 1) = 0)
    (h2 : (stepAt ver cfg T n entry lead barr slots hcr q).2.1 = 2) :
    (envAt PP BB hcr (q + 2)).1 = (stepAt ver cfg T n entry lead barr slots hcr q).2.2 := by
  rw [env_succ P hcr h]
  have e : stepAt ver cfg T n entry lead barr slots hcr (q + 1) = (none, 0, .empty) := step_empty _ _ h1
  rw [e, env_succ P hcr (by omega)]
  unfold nextAliasPair
  dsimp only
  rw [h2]; rfl

/-- The barriers of `lower`: only leaders matter, and in a program with `callx` each of them. -/
theorem cur_eq (P : Src ver cfg T n entry lead barr slots) (hcr : Bool) {q : Nat} (h : q < n) (h0 : opcT T q ≠ 0) :
    curAt PP BB hcr q = if BitSet.test LL q = true ∧ bitAt (if hcr then lead else barr) q.toUInt32 = true then .empty else (envAt PP BB hcr q).1 := by
  have hq : q.toUInt32.toNat = q := toUInt32_toNat (by have := P.small; omega)
  have hb := entryU32_eq PP BB hcr q.toUInt32
  rw [hq] at hb
  unfold curAt
  rw [← hb]
  unfold entryU32
  rw [testU32_eq, hq, bitAt_eq n, hq]
  have hs := P.sub q h
  cases hcr with
  | false =>
    simp only [Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hB : BitSet.test BB q = true
    · rw [ite_eq_left hB, ite_eq_left ⟨hs hB, hB⟩]
    · rw [ite_eq_right hB, ite_eq_right (fun h => hB h.2)]
  | true =>
    simp only [Bool.true_and, ↓reduceIte]
    by_cases hL : BitSet.test LL q = true
    · have h1 : (BitSet.test BB q || callxEntry LL T q) = true := by unfold callxEntry; rw [hL]; simp
      split
      · split <;> first | rfl | (rename_i h2; exact absurd ⟨hL, hL⟩ h2)
      · rename_i h2; exact absurd h1 h2
    · have hr : (if BitSet.test LL q = true ∧ BitSet.test LL q = true then AliasEnv.empty else (envAt PP BB true q).1) = (envAt PP BB true q).1 := ite_eq_right fun h => hL h.1
      rw [hr]
      split
      · rename_i hc
        have hB : BitSet.test BB q = false := Bool.eq_false_iff.mpr fun h => hL (hs h)
        unfold callxEntry at hc
        have hc : (BitSet.test BB q || (BitSet.test LL q || (decide (0 < q) && (if 8 * (q - 1) < T.size then (T.get! (8 * (q - 1)) == 0x85 || T.get! (8 * (q - 1)) == 0x8d) else false)))) = true := hc
        rw [hB, Bool.eq_false_iff.mpr hL, Bool.false_or, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
        rw [Nat.add_sub_cancel, ite_eq_left (by rw [P.size]; omega), Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hc
        have hop : opcT T q = 0x85 ∨ opcT T q = 0x8d := hc.2
        have hq0 : opcT T q ≠ 0 := by rcases hop with h | h <;> rw [h] <;> decide
        have hst : (stepAt ver cfg T n entry lead barr slots true q).2.1 = 0 := by
          unfold stepAt
          rcases hop with h | h
          · rw [op_call h]; split <;> rfl
          · obtain ⟨_, e⟩ := op_callx (ver := ver) (n := n) (q := q) h; rw [e]; rfl
        rw [env_next P true (by omega) hq0 (by rw [hst]; decide)]
        unfold nxt; rw [hst]; rfl
      · rfl

end
end Trjitt.Ir.QuickFront.Fuse
