import Trjitt.Ir.OperandWfPasses

/-!
# The slots behind a paired access or a pubkey comparison (`Trjitt.Ir.MacroTails`)

`winLoadPair64`, `winStorePair64` and `pubkeyEqBranch` take the base register and the offset of their accesses from the slots behind
them, which still hold the operations they were fused from. `IrOpView.operandOk` looks at one slot and cannot say that those slots
fit. `TailsWf` says it. Without it a native backend is wrong: it finds no window check to emit in front of the accesses.

Fusion is the only pass that writes these macros. `optimizePackedFusedFull_tails` and `optimizePackedQuick_tails` prove `TailsWf` of
what both pipelines make of a program without them, which every lifted program is (`noTails_lifted`).
-/

namespace Trjitt.Ir

open Trjitt.Sbpf
open Trjitt.Ir.FusedPipeline
open Trjitt.Ir.DeadStoreAndCopyDce

/-! ## 1. The predicate -/

/-- Macros that read the slots behind them. -/
def IrOpView.readsTail : IrOpView → Bool
  | .macroOp .winLoadPair64 .. | .macroOp .winStorePair64 .. | .macroOp .pubkeyEqBranch .. => true
  | _ => false

/-- The slots behind the operation `op` at `pc` are the ones it was fused from. -/
def TailOk (ir : PackedIrProg) (pc : Nat) : IrOpView → Prop
  | .macroOp .winLoadPair64 sp ct ca ws d1 d2 _ a0 _ => (sp = 2 ∧ ct = 2 ∧ ca = 2) ∧
      ∃ (base : Reg) (off : Int16) (d : UInt16), ir.getSlot (pc + 1) = .fastWinLoad ws .b8 d2 base off d ∧ (d1 ≠ base ∧ d1 ≠ d2) ∧
        -32760 ≤ off.toInt ∧ d.toNat = a0.toNat + 8
  | .macroOp .winStorePair64 sp ct ca ws _ s2 _ a0 _ => (sp = 2 ∧ ct = 2 ∧ ca = 2) ∧
      ∃ (base : Reg) (off : Int16) (d : UInt16), ir.getSlot (pc + 1) = .fastWinStoreReg ws .b8 base s2 off d ∧
        -32760 ≤ off.toInt ∧ d.toNat = a0.toNat + 8
  | .macroOp .pubkeyEqBranch sp ct ca wa wb _ _ _ _ => (sp = 16 ∧ ct = 0 ∧ ca = 0 ∧ wa ≠ wb) ∧
      ∃ (a b tA tB x y tA' : Reg) (oa ob : Int16) (da db : UInt16),
        ir.getSlot (pc + 1) = .fastWinLoad wb .b8 tB b ob db ∧ ir.getSlot (pc + 2) = .alu64Reg .xor x y ∧
        ir.getSlot (pc + 3) = .fastWinLoad wa .b8 tA' a oa da ∧ BothOrders tA tB x y ∧ tB ≠ tA ∧
        (tA ≠ a ∧ tA ≠ b ∧ tB ≠ a ∧ tB ≠ b) ∧ -32760 ≤ oa.toInt
  | _ => True

/-- **Every macro that reads the slots behind it finds the accesses it was fused from.** -/
def TailsWf (ir : PackedIrProg) : Prop := ∀ pc, pc < ir.numSlots → TailOk ir pc (ir.getSlot pc)

/-- No slot holds such a macro. -/
def NoTails (ir : PackedIrProg) : Prop := ∀ pc, pc < ir.numSlots → (ir.getSlot pc).readsTail = false

theorem TailOk.of_not {ir : PackedIrProg} {pc : Nat} {op : IrOpView} (h : op.readsTail = false) : TailOk ir pc op := by
  cases op with
  | macroOp k => cases k <;> first | trivial | cases h
  | _ => trivial

theorem NoTails.wf {ir : PackedIrProg} (h : NoTails ir) : TailsWf ir := fun pc hpc => .of_not (h pc hpc)

/-- How far a macro reads. -/
def IrOpView.tailLen : IrOpView → Nat
  | .macroOp .winLoadPair64 .. | .macroOp .winStorePair64 .. => 2
  | .macroOp .pubkeyEqBranch .. => 16
  | _ => 1

/-- It depends on nothing but the slots it reads. -/
theorem TailOk.congr {p q : PackedIrProg} {pc : Nat} {op : IrOpView} (h : TailOk p pc op)
    (e : ∀ k, 1 ≤ k → k < op.tailLen → q.getSlot (pc + k) = p.getSlot (pc + k)) : TailOk q pc op := by
  cases op with
  | macroOp k _ _ _ _ _ _ _ _ _ =>
    cases k with
    | winLoadPair64 | winStorePair64 =>
      unfold TailOk at h ⊢
      rw [e 1 (by decide) (by simp [IrOpView.tailLen])]; exact h
    | pubkeyEqBranch =>
      unfold TailOk at h ⊢
      rw [e 1 (by decide) (by simp [IrOpView.tailLen]), e 2 (by decide) (by simp [IrOpView.tailLen]), e 3 (by decide) (by simp [IrOpView.tailLen])]
      exact h
    | _ => trivial
  | _ => trivial

/-! ## 2. What a rule writes -/

/-- The operation of a rule fits the slots of the input behind it, and the rule covers them. -/
def RuleTail {p : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} {pc : Nat} (r : CertifiedSpanRule p fl m live pc) : Prop :=
  TailOk p pc r.op2 ∧ r.op2.tailLen ≤ r.span

section
variable {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} {pc : Nat} {win : WinExpect × WinExpect}
  {hw : win = winSpecAt p1 pc} {r : CertifiedSpanRule p1 fl m live pc}

theorem off_lo {a b : Int16} (h : b.toInt = a.toInt + 8) : -32760 ≤ b.toInt := by
  have := a.le_toInt
  omega

theorem matchWinLoadPair64_tail (h : matchWinLoadPair64 p1 fl m live pc win hw = some r) : RuleTail r := by
  unfold matchWinLoadPair64 at h
  peel
  all_goals
    split_ands
    have hs := ‹p1.getSlot (pc + 1) = _›
    subst_vars
    exact ⟨⟨⟨rfl, rfl, rfl⟩, _, _, _, hs, ⟨by assumption, by assumption⟩, off_lo (by assumption), by rw [UInt16.toNat_toUInt32]; assumption⟩,
      Nat.le_refl _⟩

theorem matchWinStorePair64_tail (h : matchWinStorePair64 p1 fl m live pc win hw = some r) : RuleTail r := by
  unfold matchWinStorePair64 at h
  peel
  all_goals
    split_ands
    have hs := ‹p1.getSlot (pc + 1) = _›
    subst_vars
    exact ⟨⟨⟨rfl, rfl, rfl⟩, _, _, _, hs, off_lo (by assumption), by rw [UInt16.toNat_toUInt32]; assumption⟩, Nat.le_refl _⟩
set_option maxHeartbeats 1000000 in
theorem matchPubkeyEqBranch_tail (h : matchPubkeyEqBranch p1 fl m live pc win hw = some r) : RuleTail r := by
  unfold matchPubkeyEqBranch at h
  peel
  all_goals
    have h1 := ‹p1.getSlot (pc + 1) = _›
    have h2 := ‹p1.getSlot (pc + 2) = _›
    have h3 := ‹p1.getSlot (pc + 3) = _›
    split_ands
    subst_vars
    exact ⟨⟨⟨rfl, rfl, rfl, by assumption⟩, _, _, _, _, _, _, _, _, _, _, _, h1, h2, h3, by assumption, by assumption,
      ⟨by assumption, by assumption, by assumption, by assumption⟩, off_lo (by assumption)⟩, Nat.le_refl _⟩

theorem matchRot64Imm_tail (h : matchRot64Imm p1 fl m live pc = some r) : RuleTail r := by
  unfold matchRot64Imm at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _⟩

theorem matchRot32Imm_tail (h : matchRot32Imm p1 fl m live pc = some r) : RuleTail r := by
  unfold matchRot32Imm at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _⟩

theorem matchSatSub64_tail {flow : ExactFlow} (h : matchSatSub64 p1 fl m live flow pc = some r) : RuleTail r := by
  unfold matchSatSub64 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _⟩

theorem matchUMin64_tail {flow : ExactFlow} (h : matchUMin64 p1 fl m live flow pc = some r) : RuleTail r := by
  unfold matchUMin64 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _⟩

theorem matchUMax64_tail {flow : ExactFlow} (h : matchUMax64 p1 fl m live flow pc = some r) : RuleTail r := by
  unfold matchUMax64 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _⟩

theorem matchCsel64_tail {flow : ExactFlow} (h : matchCsel64 p1 fl m live flow pc = some r) : RuleTail r := by
  unfold matchCsel64 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _⟩

theorem matchZextShift64_tail (h : matchZextShift64 p1 fl m live pc = some r) : RuleTail r := by
  unfold matchZextShift64 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _⟩

theorem matchSextShift64_tail (h : matchSextShift64 p1 fl m live pc = some r) : RuleTail r := by
  unfold matchSextShift64 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _⟩

theorem matchUbfx64_tail (h : matchUbfx64 p1 fl m live pc = some r) : RuleTail r := by
  unfold matchUbfx64 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _⟩

theorem matchShiftAdd64_tail (h : matchShiftAdd64 p1 fl m live pc = some r) : RuleTail r := by
  unfold matchShiftAdd64 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _⟩

theorem matchLeaImm64_tail (h : matchLeaImm64 p1 fl m live pc = some r) : RuleTail r := by
  unfold matchLeaImm64 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _⟩

theorem matchBoolCset64_tail {flow : ExactFlow} (h : matchBoolCset64 p1 fl m live flow pc = some r) : RuleTail r := by
  unfold matchBoolCset64 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _⟩

theorem matchU128Add_tail {flow : ExactFlow} (h : matchU128Add p1 fl m live flow pc = some r) : RuleTail r := by
  unfold matchU128Add at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _⟩

theorem matchU128Sub_tail {flow : ExactFlow} (h : matchU128Sub p1 fl m live flow pc = some r) : RuleTail r := by
  unfold matchU128Sub at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _⟩

theorem matchFusedCmpBranch_tail (h : matchFusedCmpBranch p1 fl m live pc = some r) : RuleTail r := by
  unfold matchFusedCmpBranch at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _⟩

theorem matchConstUdiv64_tail (h : matchConstUdiv64 p1 fl m live pc = some r) : RuleTail r := by
  unfold matchConstUdiv64 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _⟩

theorem matchConstUdiv32_tail (h : matchConstUdiv32 p1 fl m live pc = some r) : RuleTail r := by
  unfold matchConstUdiv32 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _⟩

set_option hygiene false in
/-- Send `h : dispatcher = some r` to the lemma of the rule that produced `r`. -/
macro "tail_of_rule" : tactic => `(tactic|
  repeat' (first
    | (injection h; done)
    | (guard_lhs_head Trjitt.Ir.matchPubkeyEqBranch; exact matchPubkeyEqBranch_tail h)
    | (guard_lhs_head Trjitt.Ir.matchWinLoadPair64; exact matchWinLoadPair64_tail h)
    | (guard_lhs_head Trjitt.Ir.matchWinStorePair64; exact matchWinStorePair64_tail h)
    | (guard_lhs_head Trjitt.Ir.matchRot64Imm; exact matchRot64Imm_tail h)
    | (guard_lhs_head Trjitt.Ir.matchRot32Imm; exact matchRot32Imm_tail h)
    | (guard_lhs_head Trjitt.Ir.matchSatSub64; exact matchSatSub64_tail h)
    | (guard_lhs_head Trjitt.Ir.matchUMin64; exact matchUMin64_tail h)
    | (guard_lhs_head Trjitt.Ir.matchUMax64; exact matchUMax64_tail h)
    | (guard_lhs_head Trjitt.Ir.matchCsel64; exact matchCsel64_tail h)
    | (guard_lhs_head Trjitt.Ir.matchZextShift64; exact matchZextShift64_tail h)
    | (guard_lhs_head Trjitt.Ir.matchSextShift64; exact matchSextShift64_tail h)
    | (guard_lhs_head Trjitt.Ir.matchUbfx64; exact matchUbfx64_tail h)
    | (guard_lhs_head Trjitt.Ir.matchShiftAdd64; exact matchShiftAdd64_tail h)
    | (guard_lhs_head Trjitt.Ir.matchLeaImm64; exact matchLeaImm64_tail h)
    | (guard_lhs_head Trjitt.Ir.matchBoolCset64; exact matchBoolCset64_tail h)
    | (guard_lhs_head Trjitt.Ir.matchU128Add; exact matchU128Add_tail h)
    | (guard_lhs_head Trjitt.Ir.matchU128Sub; exact matchU128Sub_tail h)
    | (guard_lhs_head Trjitt.Ir.matchFusedCmpBranch; exact matchFusedCmpBranch_tail h)
    | (guard_lhs_head Trjitt.Ir.matchConstUdiv64; exact matchConstUdiv64_tail h)
    | (guard_lhs_head Trjitt.Ir.matchConstUdiv32; exact matchConstUdiv32_tail h)
    | (guard_lhs_head Trjitt.Ir.orElseCert
       have h' := orElseCert_eq_some h; clear h; rcases h' with h | h)
    | whnf_lhs))

theorem scanCandidate_tail {flow : ExactFlow} (h : scanCandidate p1 fl m live flow pc win hw = some r) : RuleTail r := by
  unfold scanCandidate at h
  split at h
  all_goals tail_of_rule

theorem scanMacroAt_tail {flow : ExactFlow} (h : scanMacroAt p1 fl m live flow pc win hw = some r) : RuleTail r := by
  unfold scanMacroAt at h
  have h' := Option.bind_eq_some_iff.mp h
  clear h
  obtain ⟨r0, hr0, h⟩ := h'
  have hok := scanCandidate_tail hr0
  try whnf_lhs
  repeat' (first
    | (injection h; done)
    | (injection h with h; subst h; exact hok)
    | (split at h))

end

/-! ## 3. The pass -/

theorem tailLen_one {op : IrOpView} (h : op.readsTail = false) : op.tailLen = 1 := by
  cases op with
  | macroOp k => cases k <;> first | rfl | cases h
  | _ => rfl

theorem getSlot_out {p : PackedIrProg} (hsz : p.slots.size = 16 * p.numSlots) {q : Nat} (h : p.numSlots ≤ q) : p.getSlot q = .empty := by
  unfold PackedIrProg.getSlot PackedIrProg.getSlotRaw
  dsimp only
  rw [ite_eq_right (by omega)]
  rfl

/-- The scanner goes from left to right and never comes back to a slot a macro reads. -/
theorem scannerLoop_tails (p : PackedIrProg) (fl : ProgFlags) (m : UInt16) (live : ByteArray) (flow : ExactFlow)
    (hsz : p.slots.size = 16 * p.numSlots) (hno : ∀ q, (p.getSlot q).readsTail = false) : ∀ fuel pc winSt hw p2,
      p2.slots.size = p.slots.size → (∀ q, pc ≤ q → p2.getSlot q = p.getSlot q) →
      (∀ q, q < pc → TailOk p2 q (p2.getSlot q) ∧ q + (p2.getSlot q).tailLen ≤ pc) → ∀ q,
      TailOk (applyCertifiedScannerLoop p fl m live (scanMacroAt p fl m live flow) fuel pc winSt hw p2) q
        ((applyCertifiedScannerLoop p fl m live (scanMacroAt p fl m live flow) fuel pc winSt hw p2).getSlot q) := by
  have done : ∀ {pc : Nat} {p2 : PackedIrProg}, (∀ q, pc ≤ q → p2.getSlot q = p.getSlot q) →
      (∀ q, q < pc → TailOk p2 q (p2.getSlot q) ∧ q + (p2.getSlot q).tailLen ≤ pc) → ∀ q, TailOk p2 q (p2.getSlot q) := fun {pc p2} hT hB q => by
    by_cases h : q < pc
    · exact (hB q h).1
    · exact .of_not (by rw [hT q (by omega)]; exact hno q)
  intro fuel
  induction fuel with
  | zero => intro pc winSt hw p2 _ hT hB; unfold applyCertifiedScannerLoop; exact done hT hB
  | succ fuel ih =>
    intro pc winSt hw p2 hs hT hB
    unfold applyCertifiedScannerLoop
    split
    · exact done hT hB
    rename_i hlt
    cases hm : scanMacroAt p fl m live flow pc winSt.1 (by rw [hw]; rfl) with
    | none =>
      dsimp only
      refine ih (pc + 1) _ _ p2 hs (fun q hq => hT q (by omega)) fun q hq => ?_
      by_cases e : q = pc
      · subst e
        have := hno q
        rw [hT q (Nat.le_refl _)]
        exact ⟨.of_not this, by rw [tailLen_one this]; exact Nat.le_refl _⟩
      · obtain ⟨h1, h2⟩ := hB q (by omega)
        exact ⟨h1, by omega⟩
    | some r =>
      dsimp only
      obtain ⟨ht, hl⟩ := scanMacroAt_tail hm
      generalize hp' : p2.setSlot pc r.op2 = p'
      have hself : p'.getSlot pc = r.op2 := by
        rw [← hp']; exact PackedIrProg.getSlot_setSlot_self p2 pc r.op2 (by rw [hs, hsz]; omega) r.op2_wf
      have hne : ∀ q, q ≠ pc → p'.getSlot q = p2.getSlot q := fun q hq => by
        rw [← hp']; exact PackedIrProg.getSlot_setSlot_ne p2 pc q r.op2 (Ne.symm hq)
      have hS : p'.slots.size = p.slots.size := by rw [← hp', PackedIrProg.setSlot_slots_size]; exact hs
      generalize hp'' : (if r.clrInteriorLeaders = true then
          { p' with leaders := clearLeadersSpan p.entryPc p'.leaders pc (r.span - 1) } else p') = p''
      have gs : ∀ q, p''.getSlot q = p'.getSlot q := fun q => by rw [← hp'']; split <;> rfl
      refine ih (pc + r.span) _ _ p'' (by rw [← hp'']; split <;> exact hS) (fun q hq => ?_) fun q hq => ?_
      · have := r.span_pos
        rw [gs, hne q (by omega)]; exact hT q (by omega)
      · by_cases e : q = pc
        · subst e
          rw [gs, hself]
          exact ⟨ht.congr fun k h1 _ => by rw [gs, hne _ (by omega)]; exact hT _ (by omega), by omega⟩
        · rw [gs, hne q e]
          by_cases h : q < pc
          · obtain ⟨h1, h2⟩ := hB q h
            exact ⟨h1.congr fun k _ hk => by rw [gs, hne _ (by omega)], by omega⟩
          · have := hno q
            rw [hT q (by omega)]
            exact ⟨.of_not this, by rw [tailLen_one this]; omega⟩

/-- **Fusion writes no macro whose slots do not fit it.** -/
theorem macroAndBranchFusionPass_tails (p : PackedIrProg) (hwf : PackedIrWf p) (h : NoTails p) : TailsWf (macroAndBranchFusionPass.run p) := by
  have hno : ∀ q, (p.getSlot q).readsTail = false := fun q => by
    by_cases hq : q < p.numSlots
    · exact h q hq
    · rw [getSlot_out hwf.slotsSize (by omega)]; rfl
  have key : ∀ flow : ExactFlow, ∀ q, ∀ out, out = (if p.slots.size = 16 * p.numSlots then
        applyCertifiedScannerWithFlags (fun p1 fl1 exitMask live => scanMacroAt p1 fl1 exitMask live flow) p (scanProgFlags p) rfl
      else p) → TailOk out q (out.getSlot q) := fun flow q out ho => by
    split at ho
    · unfold applyCertifiedScannerWithFlags at ho
      split at ho
      · subst ho; exact .of_not (hno q)
      · subst ho
        exact scannerLoop_tails p _ _ _ flow hwf.slotsSize hno _ _ _ _ p rfl (fun _ _ => rfl) (fun _ h => absurd h (Nat.not_lt_zero _)) q
    · subst ho; exact .of_not (hno q)
  exact fun q _ => key _ q _ rfl

/-! ## 4. Both pipelines -/

theorem forwardSlotRel_readsTail {op' op : IrOpView} (h : ForwardSlotRel op' op) (ho : op.readsTail = false) : op'.readsTail = false := by
  obtain ⟨a, b, c, h1, h2, h3, h4⟩ := h
  have ha : a.readsTail = false := by cases h1 <;> first | exact ho | rfl
  have hb : b.readsTail = false := by cases h2 <;> first | exact ha | rfl
  have hc : c.readsTail = false := by cases h3 <;> first | exact hb | rfl
  cases h4 <;> first | exact hc | rfl

theorem fusedFrameWinSlotRel_readsTail {op' op : IrOpView} (h : FusedFrameWinSlotRel op' op) (ho : op.readsTail = false) : op'.readsTail = false := by
  rcases h with rfl | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ <;> first | exact ho | rfl

theorem winReindexSlotRel_readsTail {op' op : IrOpView} (h : WinReindexSlotRel op' op) (ho : op.readsTail = false) : op'.readsTail = false := by
  rcases h with rfl | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ <;>
    first | exact ho | rfl

theorem optimizePackedQuick_noTails (p : PackedIrProg) (h : NoTails p) : NoTails (optimizePackedQuick.run p) := fun q hq => by
  have hq : q < p.numSlots := by rw [optimizePackedQuick_numSlots_eq p] at hq; exact hq
  obtain ⟨mid, h1, h2⟩ := optimizePackedQuick_slotRel p q hq
  exact fusedFrameWinSlotRel_readsTail h2 (forwardSlotRel_readsTail h1 (h q hq))

theorem chainWindowPass_noTails (p : PackedIrProg) (h : NoTails p) : NoTails (chainWindowPass.run p) := fun q hq => by
  have hq : q < p.numSlots := by rw [(chainWindowPass_rel p).hdr.numSlots_eq] at hq; exact hq
  exact winReindexSlotRel_readsTail ((chainWindowPass_rel p).slotRel q) (h q hq)

theorem deadDefElimPass_noTails (p : PackedIrProg) (h : NoTails p) : NoTails (deadDefElimPass.run p) := fun q hq => by
  have hq : q < p.numSlots := by
    have e : (deadDefElimPass.run p).numSlots = p.numSlots := (deadDef_structure p).1.numSlots_eq
    omega
  change ((runDeadDefElim p).getSlot q).readsTail = false
  rcases runDeadDefElim_slot p q with e | e
  · rw [e]; exact h q hq
  · rw [e]; rfl

/-- **The quick pipeline writes no such macro.** -/
theorem optimizePackedQuick_tails (p : PackedIrProg) (h : NoTails p) : TailsWf (optimizePackedQuick.run p) :=
  (optimizePackedQuick_noTails p h).wf

/-- **The full pipeline writes them only over accesses that fit.** -/
theorem optimizePackedFusedFull_tails (p : PackedIrProg) (hwf : PackedIrWf p) (h : NoTails p) : TailsWf (optimizePackedFusedFull.run p) := by
  rw [optimizePackedFusedFull_run_eq]
  have w := DirectEntries.specialize.wf p hwf
  have h : NoTails (DirectEntries.specialize.run p) := fun q hq => h q hq
  generalize DirectEntries.specialize.run p = p at w h ⊢
  have w := optimizePackedQuick.wf p w
  have h := optimizePackedQuick_noTails p h
  generalize optimizePackedQuick.run p = p at w h ⊢
  have w := chainWindowPass.wf p w
  have h := chainWindowPass_noTails p h
  generalize chainWindowPass.run p = p at w h ⊢
  have w := deadDefElimPass.wf p w
  have h := deadDefElimPass_noTails p h
  generalize deadDefElimPass.run p = p at w h ⊢
  have w := deadDefElimPass.wf p w
  have h := deadDefElimPass_noTails p h
  generalize deadDefElimPass.run p = p at w h ⊢
  exact macroAndBranchFusionPass_tails p w h

theorem ofInsn_readsTail (i : Insn) : (IrOpView.ofInsn i).readsTail = false := by cases i <;> rfl

/-- **A lifted program holds none of these macros.** -/
theorem noTails_lifted (prog : VerifiedProgram) (raw : ByteArray) : NoTails (liftVerifiedProgramWithRaw prog raw) := fun q hq => by
  rw [liftVerifiedProgramWithRaw_getSlot prog raw q hq]
  split
  · rfl
  · exact ofInsn_readsTail _

-- The statements below compare programs the optimizer returns. Unfolding a stage would make Lean evaluate it.
attribute [local irreducible] optimizePackedFusedFull optimizePackedQuick

/-- **The fully optimized IR of a verified program.** -/
theorem verifyProgramWithConfig_optimized_tails (ver : Version) (text : ByteArray) (entryPc : Nat) (cfg : AgaveConfig) (prog : VerifiedProgram)
    (h : verifyProgramWithConfig ver text entryPc cfg = .ok prog) :
    TailsWf (optimizePackedFusedFull.run (liftVerifiedProgramWithRaw prog text)) :=
  optimizePackedFusedFull_tails _ (verifyProgramWithConfig_liftWithRaw_wf ver text entryPc cfg prog h) (noTails_lifted prog text)

/-- The quick preset. -/
theorem verifyProgramWithConfig_quick_tails (prog : VerifiedProgram) (text : ByteArray) :
    TailsWf (optimizePackedQuick.run (liftVerifiedProgramWithRaw prog text)) :=
  optimizePackedQuick_tails _ (noTails_lifted prog text)

/-! ## 5. The operands alone do not say it -/

/-- `winLoadPair64` in front of a `nop`, then `exit`. -/
def barePair : PackedIrProg :=
  let ops : List IrOpView := [.macroOp .winLoadPair64 2 2 2 0 1 2 0 0 0, .nop 1, .exit]
  { version := .v0, cfg := .forVersion .v0, entryPc := 0, numSlots := 3
    slots := ops.foldl (fun b op => writeU64LE (writeU64LE (b ++ ⟨Array.replicate 16 0⟩) b.size op.encodeSlot.1) (b.size + 8) op.encodeSlot.2) .empty
    leaders := (BitSet.empty 3).set 0
    rawText := ⟨Array.replicate 24 0⟩ }

/-- **Its operands are admissible and its tail does not fit.** -/
theorem barePair_operands : OperandWf barePair ∧ ¬ TailsWf barePair := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have h := h 0 (by decide)
  rw [show barePair.getSlot 0 = .macroOp .winLoadPair64 2 2 2 0 1 2 0 0 0 by decide +kernel] at h
  obtain ⟨-, base, off, d, h, -⟩ := h
  rw [show barePair.getSlot (0 + 1) = .nop 1 by decide +kernel] at h
  cases h

#trjitt_verify_axioms macroAndBranchFusionPass_tails
#trjitt_verify_axioms optimizePackedQuick_tails
#trjitt_verify_axioms optimizePackedFusedFull_tails
#trjitt_verify_axioms verifyProgramWithConfig_optimized_tails
#trjitt_verify_axioms verifyProgramWithConfig_quick_tails
#trjitt_verify_axioms barePair_operands

end Trjitt.Ir
