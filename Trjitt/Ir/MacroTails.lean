import Trjitt.Ir.OperandWfPasses
import Trjitt.Ir.TailsWf

/-!
# The optimizer keeps the slots a macro reads (`Trjitt.Ir.MacroTails`)

Fusion is the only pass that writes macros. `optimizePackedFusedFull_shape` and `optimizePackedQuick_shape` prove `TailsWf`, and that every operation
fits its slots (`IrOpView.fits`), of what both pipelines make of a program with nothing fused (`Fresh`), which every lifted program is (`fresh_lifted`).
-/

namespace Trjitt.Ir

open Trjitt.Sbpf
open Trjitt.Ir.FusedPipeline
open Trjitt.Ir.DeadStoreAndCopyDce

/-! ## 2. What a rule writes -/

/-- The operation of a rule fits its slots and the input's behind it, and the rule covers them. -/
def RuleTail {p : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} {pc : Nat} (r : CertifiedSpanRule p fl m live pc) : Prop :=
  TailOk p pc r.op2 ∧ r.op2.tailLen ≤ r.span ∧ r.op2.fits = true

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
      Nat.le_refl _, rfl⟩

theorem matchWinStorePair64_tail (h : matchWinStorePair64 p1 fl m live pc win hw = some r) : RuleTail r := by
  unfold matchWinStorePair64 at h
  peel
  all_goals
    split_ands
    have hs := ‹p1.getSlot (pc + 1) = _›
    subst_vars
    exact ⟨⟨⟨rfl, rfl, rfl⟩, _, _, _, hs, off_lo (by assumption), by rw [UInt16.toNat_toUInt32]; assumption⟩, Nat.le_refl _, rfl⟩

theorem dst_ne {a b d s x : Reg} (h : BothOrders a b d s) (h1 : a ≠ x) (h2 : b ≠ x) : d ≠ x := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption

/-- A register written by arithmetic on temporaries is one of them. -/
syntax "temp_ne" : tactic
macro_rules | `(tactic| temp_ne) => `(tactic| first | assumption | (refine dst_ne (by assumption) ?_ ?_ <;> temp_ne))

theorem pk_load {a b t base : Reg} {oa ob : Int} {k : Nat} {ws : UInt8} {off : Int16} {d : UInt16} {r : Bool} {i : Nat} (hk : pkWord k = some (r, i))
    (h1 : t ≠ a) (h2 : t ≠ b) (h3 : base = if r then b else a) (h4 : off.toInt = (if r then ob else oa) + (8 * i : Nat)) :
    pkSlotOk a b oa ob k (.fastWinLoad ws .b8 t base off d) = true := by
  unfold pkSlotOk
  simp only [hk, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

theorem pk_alu {a b x y : Reg} {oa ob : Int} {k : Nat} {op : AluOp} (hk : pkWord k = none ∧ k < 15) (ho : op = .xor ∨ op = .or)
    (h1 : x ≠ a) (h2 : x ≠ b) : pkSlotOk a b oa ob k (.alu64Reg op x y) = true := by
  rcases ho with rfl | rfl <;> simp [pkSlotOk, hk.1, hk.2, h1, h2]

set_option maxHeartbeats 1000000 in
theorem matchPubkeyEqBranch_tail (h : matchPubkeyEqBranch p1 fl m live pc win hw = some r) : RuleTail r := by
  unfold matchPubkeyEqBranch at h
  peel
  all_goals
    have h1 := ‹p1.getSlot (pc + 1) = _›
    have h2 := ‹p1.getSlot (pc + 2) = _›
    have h3 := ‹p1.getSlot (pc + 3) = _›
    have h4 := ‹p1.getSlot (pc + 4) = _›
    have h5 := ‹p1.getSlot (pc + 5) = _›
    have h6 := ‹p1.getSlot (pc + 6) = _›
    have h7 := ‹p1.getSlot (pc + 7) = _›
    have h8 := ‹p1.getSlot (pc + 8) = _›
    have h9 := ‹p1.getSlot (pc + 9) = _›
    have h10 := ‹p1.getSlot (pc + 10) = _›
    have h11 := ‹p1.getSlot (pc + 11) = _›
    have h12 := ‹p1.getSlot (pc + 12) = _›
    have h13 := ‹p1.getSlot (pc + 13) = _›
    have h14 := ‹p1.getSlot (pc + 14) = _›
    have h15 := ‹p1.getSlot (pc + 15) = _›
    split_ands
    subst_vars
    refine ⟨⟨⟨rfl, rfl, rfl, by assumption⟩, _, _, _, _, _, _, _, _, _, _, _, h1, h2, h3, by assumption, by assumption,
      ⟨by assumption, by assumption, by assumption, by assumption⟩, off_lo (by assumption), fun k k1 k2 => ?_⟩, Nat.le_refl _, rfl⟩
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    · rw [h1]; exact pk_load (r := true) (i := 0) rfl (by assumption) (by assumption) rfl (by simp)
    · rw [h2]; exact pk_alu ⟨rfl, by decide⟩ (by simp) (by temp_ne) (by temp_ne)
    · rw [h3]; exact pk_load (r := false) (i := 1) rfl (by assumption) (by assumption) rfl (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    · rw [h4]; exact pk_load (r := true) (i := 1) rfl (by assumption) (by assumption) rfl (by simp only [↓reduceIte]; omega)
    · rw [h5]; exact pk_alu ⟨rfl, by decide⟩ (by simp) (by temp_ne) (by temp_ne)
    · rw [h6]; exact pk_alu ⟨rfl, by decide⟩ (by simp) (by temp_ne) (by temp_ne)
    · rw [h7]; exact pk_load (r := false) (i := 2) rfl (by assumption) (by assumption) rfl (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    · rw [h8]; exact pk_load (r := true) (i := 2) rfl (by assumption) (by assumption) rfl (by simp only [↓reduceIte]; omega)
    · rw [h9]; exact pk_alu ⟨rfl, by decide⟩ (by simp) (by temp_ne) (by temp_ne)
    · rw [h10]; exact pk_alu ⟨rfl, by decide⟩ (by simp) (by temp_ne) (by temp_ne)
    · rw [h11]; exact pk_load (r := false) (i := 3) rfl (by assumption) (by assumption) rfl (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    · rw [h12]; exact pk_load (r := true) (i := 3) rfl (by assumption) (by assumption) rfl (by simp only [↓reduceIte]; omega)
    · rw [h13]; exact pk_alu ⟨rfl, by decide⟩ (by simp) (by temp_ne) (by temp_ne)
    · rw [h14]; exact pk_alu ⟨rfl, by decide⟩ (by simp) (by temp_ne) (by temp_ne)
    · rw [h15]; rfl

theorem matchRot64Imm_tail (h : matchRot64Imm p1 fl m live pc = some r) : RuleTail r := by
  unfold matchRot64Imm at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _, rfl⟩

theorem matchRot32Imm_tail (h : matchRot32Imm p1 fl m live pc = some r) : RuleTail r := by
  unfold matchRot32Imm at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _, rfl⟩

theorem matchSatSub64_tail {flow : ExactFlow} (h : matchSatSub64 p1 fl m live flow pc = some r) : RuleTail r := by
  unfold matchSatSub64 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _, rfl⟩

theorem matchUMin64_tail {flow : ExactFlow} (h : matchUMin64 p1 fl m live flow pc = some r) : RuleTail r := by
  unfold matchUMin64 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _, rfl⟩

theorem matchUMax64_tail {flow : ExactFlow} (h : matchUMax64 p1 fl m live flow pc = some r) : RuleTail r := by
  unfold matchUMax64 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _, rfl⟩

theorem matchCsel64_tail {flow : ExactFlow} (h : matchCsel64 p1 fl m live flow pc = some r) : RuleTail r := by
  unfold matchCsel64 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _, rfl⟩

theorem matchZextShift64_tail (h : matchZextShift64 p1 fl m live pc = some r) : RuleTail r := by
  unfold matchZextShift64 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _, rfl⟩

theorem matchSextShift64_tail (h : matchSextShift64 p1 fl m live pc = some r) : RuleTail r := by
  unfold matchSextShift64 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _, rfl⟩

theorem matchUbfx64_tail (h : matchUbfx64 p1 fl m live pc = some r) : RuleTail r := by
  unfold matchUbfx64 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _, rfl⟩

theorem matchShiftAdd64_tail (h : matchShiftAdd64 p1 fl m live pc = some r) : RuleTail r := by
  unfold matchShiftAdd64 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _, rfl⟩

theorem matchLeaImm64_tail (h : matchLeaImm64 p1 fl m live pc = some r) : RuleTail r := by
  unfold matchLeaImm64 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _, rfl⟩

theorem matchBoolCset64_tail {flow : ExactFlow} (h : matchBoolCset64 p1 fl m live flow pc = some r) : RuleTail r := by
  unfold matchBoolCset64 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _, rfl⟩

theorem matchU128Add_tail {flow : ExactFlow} (h : matchU128Add p1 fl m live flow pc = some r) : RuleTail r := by
  unfold matchU128Add at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _, rfl⟩

theorem matchU128Sub_tail {flow : ExactFlow} (h : matchU128Sub p1 fl m live flow pc = some r) : RuleTail r := by
  unfold matchU128Sub at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _, rfl⟩

theorem matchFusedCmpBranch_tail (h : matchFusedCmpBranch p1 fl m live pc = some r) : RuleTail r := by
  unfold matchFusedCmpBranch at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _, rfl⟩

theorem matchConstUdiv64_tail (h : matchConstUdiv64 p1 fl m live pc = some r) : RuleTail r := by
  unfold matchConstUdiv64 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _, rfl⟩

theorem matchConstUdiv32_tail (h : matchConstUdiv32 p1 fl m live pc = some r) : RuleTail r := by
  unfold matchConstUdiv32 at h
  peel
  all_goals exact ⟨trivial, CertifiedSpanRule.span_pos _, rfl⟩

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

/-- An operation of a program with nothing fused. -/
abbrev FreshOp (op : IrOpView) : Prop := op.readsTail = false ∧ op.fits = true

/-- An operation that finds its tail and fits its slots. -/
abbrev Shaped (ir : PackedIrProg) (q : Nat) : Prop := TailOk ir q (ir.getSlot q) ∧ (ir.getSlot q).fits = true

/-- The scanner goes from left to right and never comes back to a slot a macro reads. -/
theorem scannerLoop_tails (p : PackedIrProg) (fl : ProgFlags) (m : UInt16) (live : ByteArray) (flow : ExactFlow)
    (hsz : p.slots.size = 16 * p.numSlots) (hno : ∀ q, FreshOp (p.getSlot q)) : ∀ fuel pc winSt hw p2,
      p2.slots.size = p.slots.size → (∀ q, pc ≤ q → p2.getSlot q = p.getSlot q) →
      (∀ q, q < pc → Shaped p2 q ∧ q + (p2.getSlot q).tailLen ≤ pc) → ∀ q,
      Shaped (applyCertifiedScannerLoop p fl m live (scanMacroAt p fl m live flow) fuel pc winSt hw p2) q := by
  have old : ∀ {p2 : PackedIrProg} {q : Nat}, p2.getSlot q = p.getSlot q → Shaped p2 q ∧ (p2.getSlot q).tailLen = 1 := fun {p2 q} e => by
    obtain ⟨h1, h2⟩ := hno q
    unfold Shaped
    rw [e]
    exact ⟨⟨.of_not h1, h2⟩, tailLen_one h1⟩
  have done : ∀ {pc : Nat} {p2 : PackedIrProg}, (∀ q, pc ≤ q → p2.getSlot q = p.getSlot q) →
      (∀ q, q < pc → Shaped p2 q ∧ q + (p2.getSlot q).tailLen ≤ pc) → ∀ q, Shaped p2 q := fun {pc p2} hT hB q => by
    by_cases h : q < pc
    · exact (hB q h).1
    · exact (old (hT q (by omega))).1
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
        obtain ⟨h1, h2⟩ := old (hT q (Nat.le_refl _))
        exact ⟨h1, by omega⟩
      · obtain ⟨h1, h2⟩ := hB q (by omega)
        exact ⟨h1, by omega⟩
    | some r =>
      dsimp only
      obtain ⟨ht, hl, hf⟩ := scanMacroAt_tail hm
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
          have e1 : p''.getSlot q = r.op2 := (gs q).trans hself
          unfold Shaped
          rw [e1]
          exact ⟨⟨ht.congr fun k h1 _ => by rw [gs, hne _ (by omega)]; exact hT _ (by omega), hf⟩, by omega⟩
        · have e1 : p''.getSlot q = p2.getSlot q := (gs q).trans (hne q e)
          by_cases h : q < pc
          · obtain ⟨⟨h1, h2⟩, h3⟩ := hB q h
            unfold Shaped
            rw [e1]
            exact ⟨⟨h1.congr fun k _ hk => by rw [gs, hne _ (by omega)], h2⟩, by omega⟩
          · obtain ⟨h1, h2⟩ := old (p2 := p'') (e1.trans (hT q (by omega)))
            exact ⟨h1, by omega⟩

/-- **Fusion writes no macro whose slots do not fit it.** -/
theorem macroAndBranchFusionPass_shape (p : PackedIrProg) (hwf : PackedIrWf p) (h : Fresh p) : ∀ q, Shaped (macroAndBranchFusionPass.run p) q := by
  have hno : ∀ q, FreshOp (p.getSlot q) := fun q => by
    by_cases hq : q < p.numSlots
    · exact h q hq
    · rw [getSlot_out hwf.slotsSize (by omega)]; exact ⟨rfl, rfl⟩
  have key : ∀ flow : ExactFlow, ∀ q, ∀ out, out = (if p.slots.size = 16 * p.numSlots then
        applyCertifiedScannerWithFlags (fun p1 fl1 exitMask live => scanMacroAt p1 fl1 exitMask live flow) p (scanProgFlags p) rfl
      else p) → Shaped out q := fun flow q out ho => by
    split at ho
    · unfold applyCertifiedScannerWithFlags at ho
      split at ho
      · subst ho; exact ⟨.of_not (hno q).1, (hno q).2⟩
      · subst ho
        exact scannerLoop_tails p _ _ _ flow hwf.slotsSize hno _ _ _ _ p rfl (fun _ _ => rfl) (fun _ h => absurd h (Nat.not_lt_zero _)) q
    · subst ho; exact ⟨.of_not (hno q).1, (hno q).2⟩
  exact fun q => key _ q _ rfl

/-! ## 4. Both pipelines -/

theorem forwardSlotRel_fresh {op' op : IrOpView} (h : ForwardSlotRel op' op) (ho : FreshOp op) : FreshOp op' := by
  obtain ⟨a, b, c, h1, h2, h3, h4⟩ := h
  have ha : FreshOp a := by cases h1 <;> first | exact ho | exact ⟨rfl, rfl⟩
  have hb : FreshOp b := by cases h2 <;> first | exact ha | exact ⟨rfl, rfl⟩
  have hc : FreshOp c := by cases h3 <;> first | exact hb | exact ⟨rfl, rfl⟩
  cases h4 <;> first | exact hc | exact ⟨rfl, rfl⟩

theorem fusedFrameWinSlotRel_fresh {op' op : IrOpView} (h : FusedFrameWinSlotRel op' op) (ho : FreshOp op) : FreshOp op' := by
  rcases h with rfl | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ <;> first | exact ho | exact ⟨rfl, rfl⟩

theorem winReindexSlotRel_fresh {op' op : IrOpView} (h : WinReindexSlotRel op' op) (ho : FreshOp op) : FreshOp op' := by
  rcases h with rfl | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ <;>
    first | exact ho | exact ⟨rfl, rfl⟩

theorem optimizePackedForwardWin_fresh (p : PackedIrProg) (h : Fresh p) : Fresh (optimizePackedForwardWin.run p) := fun q hq => by
  have hq : q < p.numSlots := by rw [optimizePackedForwardWin_numSlots_eq p] at hq; exact hq
  obtain ⟨mid, h1, h2⟩ := optimizePackedForwardWin_slotRel p q hq
  exact fusedFrameWinSlotRel_fresh h2 (forwardSlotRel_fresh h1 (h q hq))

theorem optimizePackedQuick_fresh (p : PackedIrProg) (h : Fresh p) : Fresh (optimizePackedQuick.run p) := fun q hq => by
  have hq : q < p.numSlots := by rw [optimizePackedQuick_numSlots_eq p] at hq; exact hq
  obtain ⟨mid, h1, h2⟩ := optimizePackedQuick_slotRel p q hq
  exact fusedFrameWinSlotRel_fresh h2 (forwardSlotRel_fresh h1 (h q hq))

theorem chainWindowPass_fresh (p : PackedIrProg) (h : Fresh p) : Fresh (chainWindowPass.run p) := fun q hq => by
  have hq : q < p.numSlots := by rw [(chainWindowPass_rel p).hdr.numSlots_eq] at hq; exact hq
  exact winReindexSlotRel_fresh ((chainWindowPass_rel p).slotRel q) (h q hq)

theorem deadDefElimPass_fresh (p : PackedIrProg) (h : Fresh p) : Fresh (deadDefElimPass.run p) := fun q hq => by
  have hq : q < p.numSlots := by
    have e : (deadDefElimPass.run p).numSlots = p.numSlots := (deadDef_structure p).1.numSlots_eq
    omega
  change FreshOp ((runDeadDefElim p).getSlot q)
  rcases runDeadDefElim_slot p q with e | e
  · rw [e]; exact h q hq
  · rw [e]; exact ⟨rfl, rfl⟩

/-- **The quick pipeline fuses nothing.** -/
theorem optimizePackedQuick_shape (p : PackedIrProg) (h : Fresh p) : ∀ q, q < p.numSlots → Shaped (optimizePackedQuick.run p) q := fun q hq => by
  have := optimizePackedQuick_fresh p h q (by rw [optimizePackedQuick_numSlots_eq p]; exact hq)
  exact ⟨.of_not this.1, this.2⟩

/-- **The full pipeline writes macros only over the accesses they read.** -/
theorem optimizePackedFusedFull_shape (p : PackedIrProg) (hwf : PackedIrWf p) (h : Fresh p) : ∀ q, Shaped (optimizePackedFusedFull.run p) q := by
  rw [optimizePackedFusedFull_run_eq]
  have w := DirectEntries.specialize.wf p hwf
  have h : Fresh (DirectEntries.specialize.run p) := fun q hq => h q hq
  generalize DirectEntries.specialize.run p = p at w h ⊢
  have w := IntrinsicCollapse.intrinsicCollapsePass.wf p w
  have h := IntrinsicCollapse.intrinsicCollapsePass_fresh p h
  generalize IntrinsicCollapse.intrinsicCollapsePass.run p = p at w h ⊢
  have w := LeafInline.leafInlinePass.wf p w
  have h := LeafInline.leafInlinePass_fresh p h
  generalize LeafInline.leafInlinePass.run p = p at w h ⊢
  have w := StackAliasFold.stackAliasFoldPass.wf p w
  have h := StackAliasFold.stackAliasFoldPass_fresh p h
  generalize StackAliasFold.stackAliasFoldPass.run p = p at w h ⊢
  have w := optimizePackedForwardWin.wf p w
  have h := optimizePackedForwardWin_fresh p h
  generalize optimizePackedForwardWin.run p = p at w h ⊢
  have w := chainWindowPass.wf p w
  have h := chainWindowPass_fresh p h
  generalize chainWindowPass.run p = p at w h ⊢
  have w := deadDefElimPass.wf p w
  have h := deadDefElimPass_fresh p h
  generalize deadDefElimPass.run p = p at w h ⊢
  exact macroAndBranchFusionPass_shape p w h

theorem ofInsn_fresh (i : Insn) : FreshOp (IrOpView.ofInsn i) := by cases i <;> exact ⟨rfl, rfl⟩

/-- **In a lifted program nothing is fused.** -/
theorem fresh_lifted (prog : VerifiedProgram) (raw : ByteArray) : Fresh (liftVerifiedProgramWithRaw prog raw) := fun q hq => by
  rw [liftVerifiedProgramWithRaw_getSlot prog raw q hq]
  split
  · exact ⟨rfl, rfl⟩
  · exact ofInsn_fresh _

theorem fresh_liftVerifiedProgram (prog : VerifiedProgram) : Fresh (liftVerifiedProgram prog) := fun q hq => by
  rw [liftVerifiedProgram_getSlot prog q hq]
  split
  · exact ⟨rfl, rfl⟩
  · exact ofInsn_fresh _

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

#trjitt_verify_axioms optimizePackedQuick_shape
#trjitt_verify_axioms optimizePackedFusedFull_shape
#trjitt_verify_axioms fresh_lifted
#trjitt_verify_axioms barePair_operands

end Trjitt.Ir
