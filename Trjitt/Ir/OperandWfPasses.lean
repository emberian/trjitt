import Trjitt.AxiomGate
import Trjitt.Ir.OperandWf
import Trjitt.Ir.FusedPipeline

/-!
# The optimizer preserves operand well-formedness (`Trjitt.Ir.OperandWfPasses`)

`OperandWf` holds of freshly lifted verified programs
(`verifyProgramWithConfig_liftWithRaw_operandWf`). The native backends consume the optimized
program, so the invariant has to survive `FusedPipeline.optimizePackedFusedFull`. Each of its
six stages rewrites single slots; a stage preserves `OperandWf` because it keeps `version` and
`numSlots` and every slot it writes is operand-well-formed whenever the slot it read was.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf
open Trjitt.Ir.FusedPipeline
open Trjitt.Ir.DeadStoreAndCopyDce

/-! ## 1. Transport along a slot-wise rewrite -/

/-- A program with the same `version` and `numSlots` whose slots are operand-well-formed
    wherever the corresponding input slot was is operand-well-formed. -/
theorem OperandWf.of_slots {p' p : PackedIrProg} (hv : p'.version = p.version)
    (hn : p'.numSlots = p.numSlots)
    (hs : ∀ q, q < p.numSlots → (p.getSlot q).operandOk p.version p.numSlots q = true →
      (p'.getSlot q).operandOk p.version p.numSlots q = true)
    (h : OperandWf p) : OperandWf p' := by
  intro pc hpc
  rw [hv, hn]
  rw [hn] at hpc
  exact hs pc hpc (h pc hpc)

theorem rregOk_of_lt {r : Reg} (h : r.toNat < 11) : rregOk r = true := by
  simp only [rregOk, decide_eq_true_eq]; exact h

theorem wregOk_of_lt {r : Reg} (h : r.toNat < 10) : wregOk r = true := by
  simp only [wregOk, decide_eq_true_eq]; exact h

theorem winSlotOk_of_lt {ws : UInt8} (h : ws.toNat < 2) : winSlotOk ws = true := by
  simp only [winSlotOk, decide_eq_true_eq]; exact h

theorem rregOk_of_regSub {r' r : Reg} (h : RegSub r' r) (hr : rregOk r = true) :
    rregOk r' = true := by
  rcases h with rfl | h
  · exact hr
  · exact rregOk_of_lt h

/-! ## 2. The slot relations of the forward transducer, the lowering pass and window chaining -/

theorem copySlotRel_operandOk {op' op : IrOpView} (h : CopySlotRel op' op) (ver : Version)
    (n pc : Nat) (hok : op.operandOk ver n pc = true) : op'.operandOk ver n pc = true := by
  cases h with
  | refl => exact hok
  | alu64Reg aop dst src r hr =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨⟨hok.1.1, rregOk_of_regSub hr hok.1.2⟩, hok.2⟩
  | alu32Reg aop dst src r hr =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨⟨hok.1.1, rregOk_of_regSub hr hok.1.2⟩, hok.2⟩
  | jcc64Imm c dst off imm r hr =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨rregOk_of_regSub hr hok.1, hok.2⟩
  | jcc64Reg c dst src off r1 r2 h1 h2 =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨⟨rregOk_of_regSub h1 hok.1.1, rregOk_of_regSub h2 hok.1.2⟩, hok.2⟩
  | jcc32Imm c dst off imm r hr =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨rregOk_of_regSub hr hok.1, hok.2⟩
  | jcc32Reg c dst src off r1 r2 h1 h2 =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨⟨rregOk_of_regSub h1 hok.1.1, rregOk_of_regSub h2 hok.1.2⟩, hok.2⟩
  | ldx w dst src off r hr =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨hok.1, rregOk_of_regSub hr hok.2⟩
  | stx w dst src off r1 r2 h1 h2 =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨rregOk_of_regSub h1 hok.1, rregOk_of_regSub h2 hok.2⟩
  | stImm w dst off imm r hr =>
    simp only [IrOpView.operandOk] at hok ⊢
    exact rregOk_of_regSub hr hok
  | fastFrameStoreReg w src off r hr =>
    simp only [IrOpView.operandOk] at hok ⊢
    exact rregOk_of_regSub hr hok
  | fastWinStoreReg ws w base src off d r hr =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨hok.1, rregOk_of_regSub hr hok.2⟩

theorem originSlotRel_operandOk {op' op : IrOpView} (h : OriginSlotRel op' op) (ver : Version)
    (n pc : Nat) (hok : op.operandOk ver n pc = true) : op'.operandOk ver n pc = true := by
  cases h with
  | refl => exact hok
  | ldx w dst src off r off' hr =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨hok.1, rregOk_of_lt hr⟩
  | stx w dst src off r off' hr =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨rregOk_of_lt hr, hok.2⟩
  | stImm w dst off imm r off' hr =>
    simp only [IrOpView.operandOk] at hok ⊢
    exact rregOk_of_lt hr

theorem spillSlotRel_operandOk {op' op : IrOpView} (h : SpillSlotRel op' op) (ver : Version)
    (n pc : Nat) (hok : op.operandOk ver n pc = true) : op'.operandOk ver n pc = true := by
  cases h with
  | refl => exact hok
  | ldx dst off r hr =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨⟨hok.1, rregOk_of_lt hr⟩, rfl⟩
  | fastFrameLoad dst off r hr =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨⟨hok, rregOk_of_lt hr⟩, rfl⟩

theorem redStoreSlotRel_operandOk {op' op : IrOpView} (h : RedStoreSlotRel op' op)
    (ver : Version) (n pc : Nat) (hok : op.operandOk ver n pc = true) :
    op'.operandOk ver n pc = true := by
  cases h with
  | refl => exact hok
  | stx src off => rfl
  | fastFrameStoreReg src off => rfl

theorem forwardSlotRel_operandOk {op' op : IrOpView} (h : ForwardSlotRel op' op) (ver : Version)
    (n pc : Nat) (hok : op.operandOk ver n pc = true) : op'.operandOk ver n pc = true := by
  obtain ⟨a, b, c, h1, h2, h3, h4⟩ := h
  exact redStoreSlotRel_operandOk h4 ver n pc (spillSlotRel_operandOk h3 ver n pc
    (originSlotRel_operandOk h2 ver n pc (copySlotRel_operandOk h1 ver n pc hok)))

theorem fusedFrameWinSlotRel_operandOk {op' op : IrOpView} (h : FusedFrameWinSlotRel op' op)
    (ver : Version) (n pc : Nat) (hok : op.operandOk ver n pc = true) :
    op'.operandOk ver n pc = true := by
  rcases h with rfl | ⟨w, dst, off, rfl, rfl⟩ | ⟨w, src, off, rfl, rfl⟩ |
    ⟨w, off, imm, rfl, rfl⟩ | ⟨delta, rfl, rfl⟩ |
    ⟨ws, w, dst, base, off, delta, hws, rfl, rfl⟩ |
    ⟨ws, w, base, src, off, delta, hws, rfl, rfl⟩ |
    ⟨ws, w, base, off, delta, imm, hws, rfl, rfl⟩
  · exact hok
  · simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact hok.1
  · simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact hok.2
  · rfl
  · rfl
  · simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨⟨winSlotOk_of_lt hws, hok.1⟩, hok.2⟩
  · simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨⟨winSlotOk_of_lt hws, hok.1⟩, hok.2⟩
  · simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨winSlotOk_of_lt hws, hok⟩

theorem winReindexSlotRel_operandOk {op' op : IrOpView} (h : WinReindexSlotRel op' op)
    (ver : Version) (n pc : Nat) (hok : op.operandOk ver n pc = true) :
    op'.operandOk ver n pc = true := by
  rcases h with rfl | ⟨ws2, ws1, w, dst, base, off, d2, d1, hws, rfl, rfl⟩ |
    ⟨ws2, ws1, w, base, src, off, d2, d1, hws, rfl, rfl⟩ |
    ⟨ws2, ws1, w, base, off, d2, d1, imm, hws, rfl, rfl⟩
  · exact hok
  · simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨⟨winSlotOk_of_lt hws, hok.1.2⟩, hok.2⟩
  · simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨⟨winSlotOk_of_lt hws, hok.1.2⟩, hok.2⟩
  · simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨winSlotOk_of_lt hws, hok.2⟩

/-! ## 3. Stages 1 to 5: entry specialization, forward walk and lowering, window chaining,
       dead-definition elimination (twice) -/

/-- Stage 1 (`DirectEntries.specialize`) replaces only the leader set. -/
theorem directEntries_operandWf (p : PackedIrProg) (h : OperandWf p) :
    OperandWf (DirectEntries.specialize.run p) :=
  fun pc hpc => h pc hpc

/-- Stage 2 of `OptPreset.full` (`optimizePackedForwardWin`): copy propagation, affine-origin
    propagation, spill forwarding and redundant frame-store elimination in one forward walk, then
    frame and window lowering. -/
theorem optimizePackedForwardWin_operandWf (p : PackedIrProg) (h : OperandWf p) :
    OperandWf (optimizePackedForwardWin.run p) :=
  OperandWf.of_slots (optimizePackedForwardWin_version_eq p) (optimizePackedForwardWin_numSlots_eq p)
    (fun q hq hok => by
      obtain ⟨mid, hfwd, hlow⟩ := optimizePackedForwardWin_slotRel p q hq
      exact fusedFrameWinSlotRel_operandOk hlow _ _ _ (forwardSlotRel_operandOk hfwd _ _ _ hok)) h

/-- Quick preset (`optimizePackedQuick`): single-pass linear stack-alias fold, frame/window lowering,
    and liveness-free macro fusion. -/
theorem optimizePackedQuick_operandWf (p : PackedIrProg) (h : OperandWf p) :
    OperandWf (optimizePackedQuick.run p) := by
  rcases optimizePackedQuick_decomp p with ⟨pMid, barr, hhdr, hrel, _, heq⟩ | ⟨hhdr, hrel⟩
  · rw [heq]
    have hMid : OperandWf pMid :=
      OperandWf.of_slots hhdr.version_eq hhdr.numSlots_eq
        (fun q hq hok => by
          obtain ⟨mid, hfwd, hlow⟩ := hrel q hq
          exact fusedFrameWinSlotRel_operandOk hlow _ _ _ (forwardSlotRel_operandOk hfwd _ _ _ hok)) h
    exact QuickMacroFusion.runWithBarriers_operandWf pMid barr hMid
  · exact OperandWf.of_slots hhdr.version_eq hhdr.numSlots_eq
      (fun q hq hok => by
        obtain ⟨mid, hfwd, hlow⟩ := hrel q hq
        exact fusedFrameWinSlotRel_operandOk hlow _ _ _ (forwardSlotRel_operandOk hfwd _ _ _ hok)) h

/-- Stage 3 (`chainWindowPass`) changes only window indices and deltas. -/
theorem chainWindowPass_operandWf (p : PackedIrProg) (h : OperandWf p) :
    OperandWf (chainWindowPass.run p) :=
  OperandWf.of_slots (chainWindowPass_rel p).hdr.version_eq (chainWindowPass_rel p).hdr.numSlots_eq
    (fun q _ hok => winReindexSlotRel_operandOk ((chainWindowPass_rel p).slotRel q) _ _ _ hok) h

/-- Stage 4 (`deadDefElimPass`) replaces dead pure definitions by `.nop 1`. -/
theorem deadDefElimPass_operandWf (p : PackedIrProg) (h : OperandWf p) :
    OperandWf (deadDefElimPass.run p) :=
  OperandWf.of_slots (p' := runDeadDefElim p) (deadDef_structure p).1.version_eq
    (deadDef_structure p).1.numSlots_eq
    (fun q _ hok => by
      rcases runDeadDefElim_slot p q with hq | hq
      · rw [hq]; exact hok
      · rw [hq]; rfl) h

/-! ## 4. Stage 5: what the certified scanner leaves in a slot -/

/-- A slot of the scanner's output: the input op, or the op of a rule the scanner returned at
    that slot. -/
def ScannedSlot (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16) (live : ByteArray)
    (scanAt : CertifiedScanner p1 fl exitMask live) (p2 : PackedIrProg) (q : Nat) : Prop :=
  p2.getSlot q = p1.getSlot q ∨
    ∃ (win : WinExpect × WinExpect) (hw : win = winSpecAt p1 q)
      (r : CertifiedSpanRule p1 fl exitMask live q),
      scanAt q win hw = some r ∧ p2.getSlot q = r.op2

theorem applyCertifiedScannerLoop_scanned (p1 : PackedIrProg) (fl : ProgFlags)
    (exitMask : UInt16) (live : ByteArray) (scanAt : CertifiedScanner p1 fl exitMask live)
    (hsz1 : p1.slots.size = 16 * p1.numSlots) :
    ∀ fuel pc winSt hWinSt p2,
      p2.slots.size = p1.slots.size → p2.version = p1.version → p2.numSlots = p1.numSlots →
      (∀ q, ScannedSlot p1 fl exitMask live scanAt p2 q) →
      (applyCertifiedScannerLoop p1 fl exitMask live scanAt fuel pc winSt hWinSt p2).version =
          p1.version ∧
      (applyCertifiedScannerLoop p1 fl exitMask live scanAt fuel pc winSt hWinSt p2).numSlots =
          p1.numSlots ∧
      ∀ q, ScannedSlot p1 fl exitMask live scanAt
        (applyCertifiedScannerLoop p1 fl exitMask live scanAt fuel pc winSt hWinSt p2) q
  | 0, pc, _, _, p2, _, hv, hn, hq => by
    unfold applyCertifiedScannerLoop
    exact ⟨hv, hn, hq⟩
  | fuel + 1, pc, winSt, hWinSt, p2, hs, hv, hn, hq => by
    unfold applyCertifiedScannerLoop
    by_cases hdone : pc ≥ p1.numSlots
    · simp only [hdone, ↓reduceIte]
      exact ⟨hv, hn, hq⟩
    · simp only [hdone, ↓reduceIte]
      have hpcLt : pc < p1.numSlots := by omega
      cases hm : scanAt pc winSt.1 (by rw [hWinSt]; rfl) with
      | none =>
        dsimp only
        exact applyCertifiedScannerLoop_scanned p1 fl exitMask live scanAt hsz1
          fuel (pc + 1) (winScanStep p1 pc winSt) (by rw [hWinSt]; rfl) p2 hs hv hn hq
      | some r =>
        dsimp only
        let p2' := p2.setSlot pc r.op2
        let p2'' :=
          if r.clrInteriorLeaders then
            { p2' with leaders := clearLeadersSpan p1.entryPc p2'.leaders pc (r.span - 1) }
          else p2'
        have hget : ∀ q, p2''.getSlot q = p2'.getSlot q := fun q => by
          dsimp only [p2'']; split <;> rfl
        have hs'' : p2''.slots.size = p1.slots.size := by
          have hs' : p2'.slots.size = p2.slots.size := PackedIrProg.setSlot_slots_size p2 pc r.op2
          dsimp only [p2'']; split <;> exact hs'.trans hs
        have hv'' : p2''.version = p1.version := by
          dsimp only [p2'', p2']; split <;> (rw [PackedIrProg.setSlot_version]; exact hv)
        have hn'' : p2''.numSlots = p1.numSlots := by
          dsimp only [p2'', p2']; split <;> (rw [PackedIrProg.setSlot_numSlots]; exact hn)
        have hq'' : ∀ q, ScannedSlot p1 fl exitMask live scanAt p2'' q := fun q => by
          unfold ScannedSlot
          rw [hget q]
          by_cases heq : q = pc
          · subst heq
            have hself : p2'.getSlot q = r.op2 :=
              PackedIrProg.getSlot_setSlot_self p2 q r.op2 (by rw [hs, hsz1]; omega) r.op2_wf
            exact Or.inr ⟨winSt.1, _, r, hm, hself⟩
          · have hne : p2'.getSlot q = p2.getSlot q :=
              PackedIrProg.getSlot_setSlot_ne p2 pc q r.op2 (Ne.symm heq)
            rw [hne]
            exact hq q
        exact applyCertifiedScannerLoop_scanned p1 fl exitMask live scanAt hsz1
          fuel (pc + r.span) (winScanAdvance p1 r.span pc winSt)
          (by rw [hWinSt, winScanAdvance_eq]) p2'' hs'' hv'' hn'' hq''

theorem applyCertifiedScannerWithFlags_scanned
    (mkScanner : (p : PackedIrProg) → (fl : ProgFlags) → (exitMask : UInt16) →
      (live : ByteArray) → CertifiedScanner p fl exitMask live)
    (p : PackedIrProg) (fl : ProgFlags) (hfl : fl = scanProgFlags p)
    (hsz : p.slots.size = 16 * p.numSlots) :
    (applyCertifiedScannerWithFlags mkScanner p fl hfl).version = p.version ∧
    (applyCertifiedScannerWithFlags mkScanner p fl hfl).numSlots = p.numSlots ∧
    ∀ q, (applyCertifiedScannerWithFlags mkScanner p fl hfl).getSlot q = p.getSlot q ∨
      ∃ (exitMask : UInt16) (live : ByteArray) (win : WinExpect × WinExpect)
        (hw : win = winSpecAt p q) (r : CertifiedSpanRule p fl exitMask live q),
        mkScanner p fl exitMask live q win hw = some r ∧
        (applyCertifiedScannerWithFlags mkScanner p fl hfl).getSlot q = r.op2 := by
  unfold applyCertifiedScannerWithFlags
  split
  · exact ⟨rfl, rfl, fun _ => Or.inl rfl⟩
  · have h := applyCertifiedScannerLoop_scanned p fl (computeVerifiedLiveness p fl).1
      (computeVerifiedLiveness p fl).2
      (mkScanner p fl (computeVerifiedLiveness p fl).1 (computeVerifiedLiveness p fl).2)
      hsz p.numSlots 0 ((.empty, .empty), (.empty, .empty)) rfl p rfl rfl rfl
      (fun _ => Or.inl rfl)
    refine ⟨h.1, h.2.1, fun q => ?_⟩
    rcases h.2.2 q with h1 | ⟨win, hw, r, hr, hg⟩
    · exact Or.inl h1
    · exact Or.inr ⟨_, _, win, hw, r, hr, hg⟩

/-- A slot of the macro-fusion output: the input op, or the op of a rule `scanMacroAt`
    returned at that slot. -/
def MacroScanned (p out : PackedIrProg) : Prop :=
  out.version = p.version ∧ out.numSlots = p.numSlots ∧
  ∀ q, out.getSlot q = p.getSlot q ∨
    ∃ (fl : ProgFlags) (exitMask : UInt16) (live : ByteArray) (flow : ExactFlow)
      (win : WinExpect × WinExpect) (hw : win = winSpecAt p q)
      (r : CertifiedSpanRule p fl exitMask live q),
      scanMacroAt p fl exitMask live flow q win hw = some r ∧ out.getSlot q = r.op2

theorem runMacroAndBranchFusion_scanned (p : PackedIrProg) :
    MacroScanned p (runMacroAndBranchFusion p) := by
  have key : ∀ flow : ExactFlow, MacroScanned p
      (if p.slots.size = 16 * p.numSlots then
        applyCertifiedScannerWithFlags
          (fun p1 fl1 exitMask live => scanMacroAt p1 fl1 exitMask live flow) p (scanProgFlags p) rfl
      else p) := by
    intro flow
    split
    · rename_i hsz
      obtain ⟨hv, hn, hq⟩ := applyCertifiedScannerWithFlags_scanned
        (fun p1 fl1 exitMask live => scanMacroAt p1 fl1 exitMask live flow) p (scanProgFlags p) rfl hsz
      refine ⟨hv, hn, fun q => ?_⟩
      rcases hq q with h1 | ⟨m, live, win, hw, r, hr, hg⟩
      · exact Or.inl h1
      · exact Or.inr ⟨_, m, live, flow, win, hw, r, hr, hg⟩
    · exact ⟨rfl, rfl, fun _ => Or.inl rfl⟩
  exact key _

/-! ## 5. Stage 6: every macro and branch-fusion rule builds an operand-well-formed op -/

theorem orElseCert_eq_some {α : Type} {a : Option α} {b : Unit → Option α} {r : α}
    (h : orElseCert a b = some r) : a = some r ∨ b () = some r := by
  cases a with
  | none => exact Or.inr h
  | some v => exact Or.inl h

/-- An expression below its leading `let`s, metadata and head beta-redexes. -/
private partial def stripLets : Lean.Expr → Lean.Expr
  | .letE _ _ _ b _ => stripLets b
  | .mdata _ b => stripLets b
  | e => let e' := e.headBeta; if e' == e then e else stripLets e'

open Lean Elab Tactic Meta in
/-- Succeeds when the hypothesis `h` is an equation whose left side, below leading `let`s, is
    an application of the given constant. -/
elab "guard_lhs_head " c:ident : tactic => withMainContext do
  let some d := (← getLCtx).findFromUserName? `h | throwError "no hypothesis h"
  let ty ← instantiateMVars d.type
  let some (_, lhs, _) := ty.eq? | throwError "not an equation"
  let n ← realizeGlobalConstNoOverloadWithInfo c
  unless (stripLets lhs).getAppFn.isConstOf n do
    throwError "head mismatch"

open Lean Elab Tactic Meta in
/-- Succeeds when the type of the hypothesis `x` is an application of the given constant. -/
elab "guard_x_head " c:ident : tactic => withMainContext do
  let some d := (← getLCtx).findFromUserName? `x | throwError "no hypothesis x"
  let ty ← whnfR (← instantiateMVars d.type)
  let n ← realizeGlobalConstNoOverloadWithInfo c
  unless ty.getAppFn.isConstOf n do
    throwError "head mismatch"

open Lean Elab Tactic Meta in
/-- Reduce the left side of the equation `h` to weak head normal form without unfolding
    definitions: beta, `let`, and matches on constructors. Fails when that changes nothing. -/
elab "whnf_lhs" : tactic => withMainContext do
  let some d := (← getLCtx).findFromUserName? `h | throwError "no hypothesis h"
  let ty ← instantiateMVars d.type
  let some (_, lhs, rhs) := ty.eq? | throwError "not an equation"
  let lhs' ← whnfCore lhs
  if lhs' == lhs then throwError "already in weak head normal form"
  let g ← (← getMainGoal).changeLocalDecl d.fvarId (← mkEq lhs' rhs)
  replaceMainGoal [g]

set_option hygiene false in
/-- Decompose `h : matcher = some r` into one goal per successful path of the matcher, with
    every guard fact in context and `r` replaced by the certificate that path builds. -/
macro "peel" : tactic => `(tactic|
  repeat' (first
    | (injection h; done)
    | (injection h with h; subst h)
    | ((first | guard_lhs_head Option.bind | guard_lhs_head Bind.bind)
       have h' := Option.bind_eq_some_iff.mp h
       clear h
       obtain ⟨x, -, h⟩ := h'
       repeat (first
         | (guard_x_head PSigma; obtain ⟨_, x⟩ := x)
         | (guard_x_head PLift; obtain ⟨_⟩ := x))
       try whnf_lhs)
    | (guard_lhs_head Trjitt.Ir.orElseCert
       have h' := orElseCert_eq_some h; clear h; rcases h' with h | h)
    | whnf_lhs
    | (split at h)))

open Lean Elab Tactic Meta in
/-- Split every hypothesis that is syntactically a conjunction. -/
elab "split_ands" : tactic => do
  let rec go (fuel : Nat) (g : MVarId) : TacticM MVarId := do
    match fuel with
    | 0 => return g
    | fuel + 1 =>
      let found ← g.withContext do
        (← getLCtx).findDeclM? fun d => do
          if d.isImplementationDetail then return none
          if (← instantiateMVars d.type).isAppOfArity ``And 2 then return some d.fvarId
          return none
      match found with
      | none => return g
      | some fv =>
        let gs ← g.cases fv
        if h : 0 < gs.size then go fuel gs[0].mvarId else return g
  let g ← go 256 (← getMainGoal)
  replaceMainGoal [g]

theorem decodeMacroCu_zero : decodeMacroCu 0 = 16 := rfl
theorem decodeMacroCu_one : decodeMacroCu 1 = 1 := rfl
theorem decodeMacroCu_two : decodeMacroCu 2 = 2 := rfl
theorem decodeMacroCu_three : decodeMacroCu 3 = 3 := rfl
theorem decodeMacroCu_four : decodeMacroCu 4 = 4 := rfl
theorem decodeMacroCu_five : decodeMacroCu 5 = 5 := rfl
theorem macroSpan_one : macroSpan 1 = 1 := rfl
theorem macroSpan_two : macroSpan 2 = 2 := rfl
theorem macroSpan_three : macroSpan 3 = 3 := rfl
theorem macroSpan_four : macroSpan 4 = 4 := rfl
theorem macroSpan_five : macroSpan 5 = 5 := rfl
theorem macroSpan_sixteen : macroSpan 16 = 16 := rfl

/-- Expose the op of the certificate in the goal and split `operandOk` into its conjuncts.
    The Boolean conjuncts become propositions before the cost and span literals are
    evaluated, so that no `Decidable` instance is left behind a rewritten proposition. -/
macro "op_conjuncts" : tactic => `(tactic|
  (dsimp only [mkCertPureChain, mkCertPureDiamond, mkCertPure2Out, mkCertPureMacro1,
     mkCertFusedCmpBranch, mkCertWinLoadPair64, mkCertWinStorePair64, mkCertPubkeyEqBranch]
   simp only [IrOpView.operandOk, macroOperandOk, macroArgsOk, wregOk, rregOk, winSlotOk,
     Bool.and_eq_true, decide_eq_true_eq]
   try simp only [decodeMacroCu_zero, decodeMacroCu_one, decodeMacroCu_two,
     decodeMacroCu_three, decodeMacroCu_four, decodeMacroCu_five, macroSpan_one,
     macroSpan_two, macroSpan_three, macroSpan_four, macroSpan_five, macroSpan_sixteen]
   repeat' apply And.intro))

/-- Close a register-range, span, cost or distinctness conjunct from the guard facts. -/
macro "leaf" : tactic => `(tactic|
  first
    | with_reducible exact True.intro
    | with_reducible rfl
    | decide
    | (split_ands; first | (with_reducible assumption) | omega)
    | (with_reducible refine bne_iff_ne.mpr ?_
       split_ands
       with_reducible assumption)
    | (split_ands; rw [(csel64_arg0_unpack _ _ _).2.2]; first | omega | decide)
    | (simp only [Bool.or_eq_true, decide_eq_true_eq]; right;
       first | omega | (rw [(csel64_arg0_unpack _ _ _).2.2]; omega)))

theorem small_toUInt32 {k : Nat} (h : k < 2 ^ 32) : k.toUInt32.toNat = k := UInt32.toNat_ofNat_of_lt h

/-- Close a bound on a constant a rule computed from the guarded shift amounts. -/
macro "const_leaf" : tactic => `(tactic|
  first
    | leaf
    | (split_ands
       first
         | (rw [small_toUInt32 (by omega)]; omega)
         | (rw [small_toUInt32 (by omega), small_toUInt32 (by omega)]; omega)
         | (split <;> (rw [small_toUInt32 (by omega)]; omega))
         | (split <;> (try split) <;> decide)))

theorem isFlagAluOp_aluTraps {aop : AluOp} (h : isFlagAluOp aop = true) : aluTraps aop = false := by
  cases aop <;> first | rfl | exact absurd h (by decide)

theorem isFlagAluOp_alu32OpOk {aop : AluOp} (h : isFlagAluOp aop = true) :
    alu32OpOk aop = true := by
  cases aop <;> first | rfl | exact absurd h (by decide)

theorem isFlagAluOp_alu64RegOpOk {aop : AluOp} (h : isFlagAluOp aop = true) :
    alu64RegOpOk aop = true := by
  cases aop <;> first | rfl | exact absurd h (by decide)

theorem uint16_toUInt32_toUInt16 (x : UInt16) : x.toUInt32.toUInt16 = x := by
  apply UInt16.toNat_inj.mp
  rw [UInt32.toNat_toUInt16, UInt16.toNat_toUInt32]
  exact Nat.mod_eq_of_lt x.toNat_lt

theorem int16_mk_toUInt16 (x : Int16) : (⟨x.toUInt16⟩ : Int16) = x := rfl

theorem matchRot64Imm_operandOk {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {r : CertifiedSpanRule p1 fl m live pc}
    (_hwf : OperandWf p1) (h : matchRot64Imm p1 fl m live pc = some r) :
    r.op2.operandOk p1.version p1.numSlots pc = true := by
  unfold matchRot64Imm at h
  peel
  all_goals (op_conjuncts <;> const_leaf)

theorem matchRot32Imm_operandOk {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {r : CertifiedSpanRule p1 fl m live pc}
    (_hwf : OperandWf p1) (h : matchRot32Imm p1 fl m live pc = some r) :
    r.op2.operandOk p1.version p1.numSlots pc = true := by
  unfold matchRot32Imm at h
  peel
  all_goals (op_conjuncts <;> const_leaf)

theorem matchSextShift64_operandOk {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {r : CertifiedSpanRule p1 fl m live pc}
    (_hwf : OperandWf p1) (h : matchSextShift64 p1 fl m live pc = some r) :
    r.op2.operandOk p1.version p1.numSlots pc = true := by
  unfold matchSextShift64 at h
  peel
  all_goals (op_conjuncts <;> const_leaf)

theorem matchUbfx64_operandOk {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {r : CertifiedSpanRule p1 fl m live pc}
    (_hwf : OperandWf p1) (h : matchUbfx64 p1 fl m live pc = some r) :
    r.op2.operandOk p1.version p1.numSlots pc = true := by
  unfold matchUbfx64 at h
  peel
  all_goals (op_conjuncts <;> const_leaf)

theorem matchShiftAdd64_operandOk {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {r : CertifiedSpanRule p1 fl m live pc}
    (_hwf : OperandWf p1) (h : matchShiftAdd64 p1 fl m live pc = some r) :
    r.op2.operandOk p1.version p1.numSlots pc = true := by
  unfold matchShiftAdd64 at h
  peel
  all_goals (op_conjuncts <;> const_leaf)

theorem matchLeaImm64_operandOk {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {r : CertifiedSpanRule p1 fl m live pc}
    (_hwf : OperandWf p1) (h : matchLeaImm64 p1 fl m live pc = some r) :
    r.op2.operandOk p1.version p1.numSlots pc = true := by
  unfold matchLeaImm64 at h
  peel
  all_goals (op_conjuncts <;> leaf)

theorem matchConstUdiv64_operandOk {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {r : CertifiedSpanRule p1 fl m live pc}
    (_hwf : OperandWf p1) (h : matchConstUdiv64 p1 fl m live pc = some r) :
    r.op2.operandOk p1.version p1.numSlots pc = true := by
  unfold matchConstUdiv64 at h
  peel
  all_goals (op_conjuncts <;> leaf)

theorem matchConstUdiv32_operandOk {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {r : CertifiedSpanRule p1 fl m live pc}
    (_hwf : OperandWf p1) (h : matchConstUdiv32 p1 fl m live pc = some r) :
    r.op2.operandOk p1.version p1.numSlots pc = true := by
  unfold matchConstUdiv32 at h
  peel
  all_goals (op_conjuncts <;> leaf)

theorem matchZextShift64_operandOk {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {r : CertifiedSpanRule p1 fl m live pc}
    (_hwf : OperandWf p1) (h : matchZextShift64 p1 fl m live pc = some r) :
    r.op2.operandOk p1.version p1.numSlots pc = true := by
  unfold matchZextShift64 at h
  peel
  all_goals op_conjuncts
  all_goals first | leaf | (split <;> (try split) <;> decide)

set_option maxHeartbeats 1000000 in
/-- Rule 18 keeps the ALU op class of its first slot and the branch target of its second. -/
theorem matchFusedCmpBranch_operandOk {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {r : CertifiedSpanRule p1 fl m live pc}
    (hwf : OperandWf p1) (h : matchFusedCmpBranch p1 fl m live pc = some r) :
    r.op2.operandOk p1.version p1.numSlots pc = true := by
  unfold matchFusedCmpBranch at h
  peel
  all_goals op_conjuncts
  all_goals split_ands
  all_goals first
    | with_reducible exact True.intro
    | with_reducible assumption
    | omega
    | (have hj := hwf (pc + 1) (by omega)
       rw [‹p1.getSlot (pc + 1) = _›] at hj
       simp only [IrOpView.operandOk, Bool.and_eq_true] at hj
       exact hj.2)
    | (rw [isFlagAluOp_aluTraps ‹isFlagAluOp _ = true›]; rfl)
    | (simp [isFlagAluOp_alu32OpOk ‹isFlagAluOp _ = true›,
        isFlagAluOp_alu64RegOpOk ‹isFlagAluOp _ = true›] <;> omega)

set_option maxHeartbeats 1000000 in
theorem matchU128Add_operandOk {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {flow : ExactFlow} {r : CertifiedSpanRule p1 fl m live pc}
    (_hwf : OperandWf p1) (h : matchU128Add p1 fl m live flow pc = some r) :
    r.op2.operandOk p1.version p1.numSlots pc = true := by
  unfold matchU128Add at h
  peel
  all_goals (op_conjuncts <;> leaf)

set_option maxHeartbeats 1000000 in
theorem matchU128Sub_operandOk {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {flow : ExactFlow} {r : CertifiedSpanRule p1 fl m live pc}
    (_hwf : OperandWf p1) (h : matchU128Sub p1 fl m live flow pc = some r) :
    r.op2.operandOk p1.version p1.numSlots pc = true := by
  unfold matchU128Sub at h
  peel
  all_goals (op_conjuncts <;> leaf)

theorem matchSatSub64_operandOk {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {flow : ExactFlow} {r : CertifiedSpanRule p1 fl m live pc}
    (_hwf : OperandWf p1) (h : matchSatSub64 p1 fl m live flow pc = some r) :
    r.op2.operandOk p1.version p1.numSlots pc = true := by
  unfold matchSatSub64 at h
  peel
  all_goals (op_conjuncts <;> leaf)

theorem matchUMin64_operandOk {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {flow : ExactFlow} {r : CertifiedSpanRule p1 fl m live pc}
    (_hwf : OperandWf p1) (h : matchUMin64 p1 fl m live flow pc = some r) :
    r.op2.operandOk p1.version p1.numSlots pc = true := by
  unfold matchUMin64 at h
  peel
  all_goals (op_conjuncts <;> leaf)

theorem matchUMax64_operandOk {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {flow : ExactFlow} {r : CertifiedSpanRule p1 fl m live pc}
    (_hwf : OperandWf p1) (h : matchUMax64 p1 fl m live flow pc = some r) :
    r.op2.operandOk p1.version p1.numSlots pc = true := by
  unfold matchUMax64 at h
  peel
  all_goals (op_conjuncts <;> leaf)

theorem matchBoolCset64_operandOk {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {flow : ExactFlow} {r : CertifiedSpanRule p1 fl m live pc}
    (_hwf : OperandWf p1) (h : matchBoolCset64 p1 fl m live flow pc = some r) :
    r.op2.operandOk p1.version p1.numSlots pc = true := by
  unfold matchBoolCset64 at h
  peel
  all_goals (op_conjuncts <;> leaf)

theorem matchCsel64_operandOk {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {flow : ExactFlow} {r : CertifiedSpanRule p1 fl m live pc}
    (_hwf : OperandWf p1) (h : matchCsel64 p1 fl m live flow pc = some r) :
    r.op2.operandOk p1.version p1.numSlots pc = true := by
  unfold matchCsel64 at h
  peel
  all_goals (op_conjuncts <;> leaf)

theorem matchWinLoadPair64_operandOk {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {win : WinExpect × WinExpect}
    {hw : win = winSpecAt p1 pc} {r : CertifiedSpanRule p1 fl m live pc}
    (_hwf : OperandWf p1) (h : matchWinLoadPair64 p1 fl m live pc win hw = some r) :
    r.op2.operandOk p1.version p1.numSlots pc = true := by
  unfold matchWinLoadPair64 at h
  peel
  all_goals (op_conjuncts <;> leaf)

theorem matchWinStorePair64_operandOk {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {win : WinExpect × WinExpect}
    {hw : win = winSpecAt p1 pc} {r : CertifiedSpanRule p1 fl m live pc}
    (_hwf : OperandWf p1) (h : matchWinStorePair64 p1 fl m live pc win hw = some r) :
    r.op2.operandOk p1.version p1.numSlots pc = true := by
  unfold matchWinStorePair64 at h
  peel
  all_goals (op_conjuncts <;> leaf)

set_option maxHeartbeats 1000000 in
/-- Rule 1 keeps the branch target of its sixteenth slot. -/
theorem matchPubkeyEqBranch_operandOk {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {win : WinExpect × WinExpect}
    {hw : win = winSpecAt p1 pc} {r : CertifiedSpanRule p1 fl m live pc}
    (hwf : OperandWf p1) (h : matchPubkeyEqBranch p1 fl m live pc win hw = some r) :
    r.op2.operandOk p1.version p1.numSlots pc = true := by
  unfold matchPubkeyEqBranch at h
  peel
  all_goals op_conjuncts
  all_goals first
    | leaf
    | (have hj := hwf (pc + 15) (by omega)
       rw [‹p1.getSlot (pc + 15) = _›] at hj
       simp only [IrOpView.operandOk, Bool.and_eq_true, jumpOk, decide_eq_true_eq] at hj
       simp only [jumpTargetPc] at hj
       simp only [uint16_toUInt32_toUInt16, int16_mk_toUInt16]
       omega)

set_option hygiene false in
/-- Send `h : dispatcher = some r` to the lemma of the rule that produced `r`. -/
macro "dispatch_rule" : tactic => `(tactic|
  repeat' (first
    | (injection h; done)
    | (guard_lhs_head Trjitt.Ir.matchPubkeyEqBranch; exact matchPubkeyEqBranch_operandOk hwf h)
    | (guard_lhs_head Trjitt.Ir.matchWinLoadPair64; exact matchWinLoadPair64_operandOk hwf h)
    | (guard_lhs_head Trjitt.Ir.matchWinStorePair64; exact matchWinStorePair64_operandOk hwf h)
    | (guard_lhs_head Trjitt.Ir.matchRot64Imm; exact matchRot64Imm_operandOk hwf h)
    | (guard_lhs_head Trjitt.Ir.matchRot32Imm; exact matchRot32Imm_operandOk hwf h)
    | (guard_lhs_head Trjitt.Ir.matchSatSub64; exact matchSatSub64_operandOk hwf h)
    | (guard_lhs_head Trjitt.Ir.matchUMin64; exact matchUMin64_operandOk hwf h)
    | (guard_lhs_head Trjitt.Ir.matchUMax64; exact matchUMax64_operandOk hwf h)
    | (guard_lhs_head Trjitt.Ir.matchCsel64; exact matchCsel64_operandOk hwf h)
    | (guard_lhs_head Trjitt.Ir.matchZextShift64; exact matchZextShift64_operandOk hwf h)
    | (guard_lhs_head Trjitt.Ir.matchSextShift64; exact matchSextShift64_operandOk hwf h)
    | (guard_lhs_head Trjitt.Ir.matchUbfx64; exact matchUbfx64_operandOk hwf h)
    | (guard_lhs_head Trjitt.Ir.matchShiftAdd64; exact matchShiftAdd64_operandOk hwf h)
    | (guard_lhs_head Trjitt.Ir.matchLeaImm64; exact matchLeaImm64_operandOk hwf h)
    | (guard_lhs_head Trjitt.Ir.matchBoolCset64; exact matchBoolCset64_operandOk hwf h)
    | (guard_lhs_head Trjitt.Ir.matchU128Add; exact matchU128Add_operandOk hwf h)
    | (guard_lhs_head Trjitt.Ir.matchU128Sub; exact matchU128Sub_operandOk hwf h)
    | (guard_lhs_head Trjitt.Ir.matchFusedCmpBranch; exact matchFusedCmpBranch_operandOk hwf h)
    | (guard_lhs_head Trjitt.Ir.matchConstUdiv64; exact matchConstUdiv64_operandOk hwf h)
    | (guard_lhs_head Trjitt.Ir.matchConstUdiv32; exact matchConstUdiv32_operandOk hwf h)
    | (guard_lhs_head Trjitt.Ir.orElseCert
       have h' := orElseCert_eq_some h; clear h; rcases h' with h | h)
    | whnf_lhs))

theorem scanCandidate_operandOk {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16}
    {live : ByteArray} {flow : ExactFlow} {pc : Nat} {win : WinExpect × WinExpect}
    {hw : win = winSpecAt p1 pc} {r : CertifiedSpanRule p1 fl m live pc}
    (hwf : OperandWf p1) (h : scanCandidate p1 fl m live flow pc win hw = some r) :
    r.op2.operandOk p1.version p1.numSlots pc = true := by
  unfold scanCandidate at h
  split at h
  all_goals dispatch_rule

/-- Every op the macro and branch-fusion scanner writes into an operand-well-formed program
    is operand-well-formed at its slot. -/
theorem scanMacroAt_operandOk {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16}
    {live : ByteArray} {flow : ExactFlow} {pc : Nat} {win : WinExpect × WinExpect}
    {hw : win = winSpecAt p1 pc} {r : CertifiedSpanRule p1 fl m live pc}
    (hwf : OperandWf p1) (h : scanMacroAt p1 fl m live flow pc win hw = some r) :
    r.op2.operandOk p1.version p1.numSlots pc = true := by
  unfold scanMacroAt at h
  have h' := Option.bind_eq_some_iff.mp h
  clear h
  obtain ⟨r0, hr0, h⟩ := h'
  have hok := scanCandidate_operandOk hwf hr0
  try whnf_lhs
  repeat' (first
    | (injection h; done)
    | (injection h with h; subst h; exact hok)
    | (split at h))

/-- Stage 5 (`macroAndBranchFusionPass`): the 19 macro kinds and `.fusedCmpBranch`. -/
theorem macroAndBranchFusionPass_operandWf (p : PackedIrProg) (h : OperandWf p) :
    OperandWf (macroAndBranchFusionPass.run p) := by
  obtain ⟨hv, hn, hq⟩ := runMacroAndBranchFusion_scanned p
  exact OperandWf.of_slots (p' := runMacroAndBranchFusion p) hv hn (fun q _ hok => by
    rcases hq q with h1 | ⟨fl, m, live, flow, win, hw, r, hr, hg⟩
    · rw [h1]; exact hok
    · rw [hg]; exact scanMacroAt_operandOk h hr) h

/-! ## 6. The production pipeline -/

/-- **The full optimizer preserves operand well-formedness.** -/
theorem optimizePackedFusedFull_operandWf (p : PackedIrProg) (h : OperandWf p) :
    OperandWf (optimizePackedFusedFull.run p) := by
  rw [optimizePackedFusedFull_run_eq]
  exact macroAndBranchFusionPass_operandWf _ (deadDefElimPass_operandWf _ (chainWindowPass_operandWf _
    (optimizePackedForwardWin_operandWf _ (directEntries_operandWf _ h))))

/-- **Optimized IR of a verified program is operand-well-formed.** -/
theorem verifyProgramWithConfig_optimized_operandWf (ver : Version) (text : ByteArray)
    (entryPc : Nat) (cfg : AgaveConfig) (prog : VerifiedProgram)
    (h : verifyProgramWithConfig ver text entryPc cfg = .ok prog) :
    OperandWf (optimizePackedFusedFull.run (liftVerifiedProgramWithRaw prog text)) :=
  optimizePackedFusedFull_operandWf _
    (verifyProgramWithConfig_liftWithRaw_operandWf ver text entryPc cfg prog h)

/-- The quick preset. -/
theorem verifyProgramWithConfig_quick_operandWf (ver : Version) (text : ByteArray)
    (entryPc : Nat) (cfg : AgaveConfig) (prog : VerifiedProgram)
    (h : verifyProgramWithConfig ver text entryPc cfg = .ok prog) :
    OperandWf ((VerifiedPackedPass.compose DirectEntries.splitBlocks FusedPipeline.optimizePackedQuick).run (liftVerifiedProgramWithRaw prog text)) :=
  optimizePackedQuick_operandWf (DirectEntries.splitBlocks.run _)
    fun pc hpc => verifyProgramWithConfig_liftWithRaw_operandWf ver text entryPc cfg prog h pc hpc

#trjitt_verify_axioms optimizePackedQuick_operandWf
#trjitt_verify_axioms chainWindowPass_operandWf
#trjitt_verify_axioms deadDefElimPass_operandWf
#trjitt_verify_axioms runMacroAndBranchFusion_scanned
#trjitt_verify_axioms scanMacroAt_operandOk
#trjitt_verify_axioms macroAndBranchFusionPass_operandWf
#trjitt_verify_axioms optimizePackedFusedFull_operandWf
#trjitt_verify_axioms verifyProgramWithConfig_optimized_operandWf
#trjitt_verify_axioms verifyProgramWithConfig_quick_operandWf

end Trjitt.Ir
