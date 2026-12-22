import Trjitt.Ir.FrameBoundsPasses
import Trjitt.Ir.OpHeadsFusion
import Trjitt.Ir.TargetIrWf

/-!
# Verified programs are what the backends assume (`Trjitt.Ir.TargetIrWfPasses`)

`TargetIrWf` holds of every lifted verified program of at most 64 MiB, and both pipelines
preserve it. The operand and frame halves are `OperandWfPasses` and `FrameBoundsPasses`. Here:
no stage introduces a `callx`, so the condition on `rawText` carries over. `heads` is `OpHeadsPasses` and
`OpHeadsFusion`.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf
open Trjitt.Ir.FusedPipeline
open Trjitt.Ir.DeadStoreAndCopyDce

def IrOpView.isCallReg : IrOpView → Bool
  | .callReg _ => true
  | _ => false

/-! ## 1. The certified scanner writes no `callx` -/

theorem matchPubkeyEqBranch_notCallReg {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {win : WinExpect × WinExpect}
    {hw : win = winSpecAt p1 pc} {r : CertifiedSpanRule p1 fl m live pc}
    (h : matchPubkeyEqBranch p1 fl m live pc win hw = some r) :
    r.op2.isCallReg = false := by
  unfold matchPubkeyEqBranch at h
  peel
  all_goals rfl

theorem matchWinLoadPair64_notCallReg {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {win : WinExpect × WinExpect}
    {hw : win = winSpecAt p1 pc} {r : CertifiedSpanRule p1 fl m live pc}
    (h : matchWinLoadPair64 p1 fl m live pc win hw = some r) :
    r.op2.isCallReg = false := by
  unfold matchWinLoadPair64 at h
  peel
  all_goals rfl

theorem matchWinStorePair64_notCallReg {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {win : WinExpect × WinExpect}
    {hw : win = winSpecAt p1 pc} {r : CertifiedSpanRule p1 fl m live pc}
    (h : matchWinStorePair64 p1 fl m live pc win hw = some r) :
    r.op2.isCallReg = false := by
  unfold matchWinStorePair64 at h
  peel
  all_goals rfl

theorem matchRot64Imm_notCallReg {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {r : CertifiedSpanRule p1 fl m live pc}
    (h : matchRot64Imm p1 fl m live pc = some r) :
    r.op2.isCallReg = false := by
  unfold matchRot64Imm at h
  peel
  all_goals rfl

theorem matchRot32Imm_notCallReg {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {r : CertifiedSpanRule p1 fl m live pc}
    (h : matchRot32Imm p1 fl m live pc = some r) :
    r.op2.isCallReg = false := by
  unfold matchRot32Imm at h
  peel
  all_goals rfl

theorem matchSatSub64_notCallReg {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {flow : ExactFlow} {r : CertifiedSpanRule p1 fl m live pc}
    (h : matchSatSub64 p1 fl m live flow pc = some r) :
    r.op2.isCallReg = false := by
  unfold matchSatSub64 at h
  peel
  all_goals rfl

theorem matchUMin64_notCallReg {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {flow : ExactFlow} {r : CertifiedSpanRule p1 fl m live pc}
    (h : matchUMin64 p1 fl m live flow pc = some r) :
    r.op2.isCallReg = false := by
  unfold matchUMin64 at h
  peel
  all_goals rfl

theorem matchUMax64_notCallReg {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {flow : ExactFlow} {r : CertifiedSpanRule p1 fl m live pc}
    (h : matchUMax64 p1 fl m live flow pc = some r) :
    r.op2.isCallReg = false := by
  unfold matchUMax64 at h
  peel
  all_goals rfl

theorem matchCsel64_notCallReg {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {flow : ExactFlow} {r : CertifiedSpanRule p1 fl m live pc}
    (h : matchCsel64 p1 fl m live flow pc = some r) :
    r.op2.isCallReg = false := by
  unfold matchCsel64 at h
  peel
  all_goals rfl

theorem matchZextShift64_notCallReg {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {r : CertifiedSpanRule p1 fl m live pc}
    (h : matchZextShift64 p1 fl m live pc = some r) :
    r.op2.isCallReg = false := by
  unfold matchZextShift64 at h
  peel
  all_goals rfl

theorem matchSextShift64_notCallReg {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {r : CertifiedSpanRule p1 fl m live pc}
    (h : matchSextShift64 p1 fl m live pc = some r) :
    r.op2.isCallReg = false := by
  unfold matchSextShift64 at h
  peel
  all_goals rfl

theorem matchUbfx64_notCallReg {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {r : CertifiedSpanRule p1 fl m live pc}
    (h : matchUbfx64 p1 fl m live pc = some r) :
    r.op2.isCallReg = false := by
  unfold matchUbfx64 at h
  peel
  all_goals rfl

theorem matchShiftAdd64_notCallReg {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {r : CertifiedSpanRule p1 fl m live pc}
    (h : matchShiftAdd64 p1 fl m live pc = some r) :
    r.op2.isCallReg = false := by
  unfold matchShiftAdd64 at h
  peel
  all_goals rfl

theorem matchLeaImm64_notCallReg {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {r : CertifiedSpanRule p1 fl m live pc}
    (h : matchLeaImm64 p1 fl m live pc = some r) :
    r.op2.isCallReg = false := by
  unfold matchLeaImm64 at h
  peel
  all_goals rfl

theorem matchBoolCset64_notCallReg {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {flow : ExactFlow} {r : CertifiedSpanRule p1 fl m live pc}
    (h : matchBoolCset64 p1 fl m live flow pc = some r) :
    r.op2.isCallReg = false := by
  unfold matchBoolCset64 at h
  peel
  all_goals rfl

theorem matchU128Add_notCallReg {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {flow : ExactFlow} {r : CertifiedSpanRule p1 fl m live pc}
    (h : matchU128Add p1 fl m live flow pc = some r) :
    r.op2.isCallReg = false := by
  unfold matchU128Add at h
  peel
  all_goals rfl

theorem matchU128Sub_notCallReg {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {flow : ExactFlow} {r : CertifiedSpanRule p1 fl m live pc}
    (h : matchU128Sub p1 fl m live flow pc = some r) :
    r.op2.isCallReg = false := by
  unfold matchU128Sub at h
  peel
  all_goals rfl

theorem matchFusedCmpBranch_notCallReg {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {r : CertifiedSpanRule p1 fl m live pc}
    (h : matchFusedCmpBranch p1 fl m live pc = some r) :
    r.op2.isCallReg = false := by
  unfold matchFusedCmpBranch at h
  peel
  all_goals rfl

theorem matchConstUdiv64_notCallReg {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {r : CertifiedSpanRule p1 fl m live pc}
    (h : matchConstUdiv64 p1 fl m live pc = some r) :
    r.op2.isCallReg = false := by
  unfold matchConstUdiv64 at h
  peel
  all_goals rfl

theorem matchConstUdiv32_notCallReg {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray}
    {pc : Nat} {r : CertifiedSpanRule p1 fl m live pc}
    (h : matchConstUdiv32 p1 fl m live pc = some r) :
    r.op2.isCallReg = false := by
  unfold matchConstUdiv32 at h
  peel
  all_goals rfl

set_option hygiene false in
/-- Send `h : dispatcher = some r` to the lemma of the rule that produced `r`. -/
macro "dispatch_notCallReg" : tactic => `(tactic|
  repeat' (first
    | (injection h; done)
    | (guard_lhs_head Trjitt.Ir.matchPubkeyEqBranch; exact matchPubkeyEqBranch_notCallReg h)
    | (guard_lhs_head Trjitt.Ir.matchWinLoadPair64; exact matchWinLoadPair64_notCallReg h)
    | (guard_lhs_head Trjitt.Ir.matchWinStorePair64; exact matchWinStorePair64_notCallReg h)
    | (guard_lhs_head Trjitt.Ir.matchRot64Imm; exact matchRot64Imm_notCallReg h)
    | (guard_lhs_head Trjitt.Ir.matchRot32Imm; exact matchRot32Imm_notCallReg h)
    | (guard_lhs_head Trjitt.Ir.matchSatSub64; exact matchSatSub64_notCallReg h)
    | (guard_lhs_head Trjitt.Ir.matchUMin64; exact matchUMin64_notCallReg h)
    | (guard_lhs_head Trjitt.Ir.matchUMax64; exact matchUMax64_notCallReg h)
    | (guard_lhs_head Trjitt.Ir.matchCsel64; exact matchCsel64_notCallReg h)
    | (guard_lhs_head Trjitt.Ir.matchZextShift64; exact matchZextShift64_notCallReg h)
    | (guard_lhs_head Trjitt.Ir.matchSextShift64; exact matchSextShift64_notCallReg h)
    | (guard_lhs_head Trjitt.Ir.matchUbfx64; exact matchUbfx64_notCallReg h)
    | (guard_lhs_head Trjitt.Ir.matchShiftAdd64; exact matchShiftAdd64_notCallReg h)
    | (guard_lhs_head Trjitt.Ir.matchLeaImm64; exact matchLeaImm64_notCallReg h)
    | (guard_lhs_head Trjitt.Ir.matchBoolCset64; exact matchBoolCset64_notCallReg h)
    | (guard_lhs_head Trjitt.Ir.matchU128Add; exact matchU128Add_notCallReg h)
    | (guard_lhs_head Trjitt.Ir.matchU128Sub; exact matchU128Sub_notCallReg h)
    | (guard_lhs_head Trjitt.Ir.matchFusedCmpBranch; exact matchFusedCmpBranch_notCallReg h)
    | (guard_lhs_head Trjitt.Ir.matchConstUdiv64; exact matchConstUdiv64_notCallReg h)
    | (guard_lhs_head Trjitt.Ir.matchConstUdiv32; exact matchConstUdiv32_notCallReg h)
    | (guard_lhs_head Trjitt.Ir.orElseCert
       have h' := orElseCert_eq_some h; clear h; rcases h' with h | h)
    | whnf_lhs))

theorem scanCandidate_notCallReg {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16}
    {live : ByteArray} {flow : ExactFlow} {pc : Nat} {win : WinExpect × WinExpect}
    {hw : win = winSpecAt p1 pc} {r : CertifiedSpanRule p1 fl m live pc}
    (h : scanCandidate p1 fl m live flow pc win hw = some r) : r.op2.isCallReg = false := by
  unfold scanCandidate at h
  split at h
  all_goals dispatch_notCallReg

theorem scanMacroAt_notCallReg {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16}
    {live : ByteArray} {flow : ExactFlow} {pc : Nat} {win : WinExpect × WinExpect}
    {hw : win = winSpecAt p1 pc} {r : CertifiedSpanRule p1 fl m live pc}
    (h : scanMacroAt p1 fl m live flow pc win hw = some r) : r.op2.isCallReg = false := by
  unfold scanMacroAt at h
  have h' := Option.bind_eq_some_iff.mp h
  clear h
  obtain ⟨r0, hr0, h⟩ := h'
  have hok := scanCandidate_notCallReg hr0
  try whnf_lhs
  repeat' (first
    | (injection h; done)
    | (injection h with h; subst h; exact hok)
    | (split at h))

/-! ## 2. No stage introduces a `callx` -/

/-- Every `callx` of `p'` is one of `p`. -/
def KeepsCallReg (p' p : PackedIrProg) : Prop :=
  ∀ q, q < p.numSlots → (p'.getSlot q).isCallReg = true → (p.getSlot q).isCallReg = true

theorem KeepsCallReg.trans {a b c : PackedIrProg} (h : KeepsCallReg a b) (h' : KeepsCallReg b c)
    (hn : b.numSlots = c.numSlots) : KeepsCallReg a c :=
  fun q hq ha => h' q hq (h q (hn ▸ hq) ha)

theorem forwardSlotRel_callReg {op' op : IrOpView} (h : ForwardSlotRel op' op)
    (hc : op'.isCallReg = true) : op.isCallReg = true := by
  obtain ⟨a, b, c, h1, h2, h3, h4⟩ := h
  have h3' : c.isCallReg = true := by cases h4 <;> first | exact hc | cases hc
  have h2' : b.isCallReg = true := by cases h3 <;> first | exact h3' | cases h3'
  have h1' : a.isCallReg = true := by cases h2 <;> first | exact h2' | cases h2'
  cases h1 <;> first | exact h1' | cases h1'

theorem fusedFrameWinSlotRel_callReg {op' op : IrOpView} (h : FusedFrameWinSlotRel op' op)
    (hc : op'.isCallReg = true) : op.isCallReg = true := by
  rcases h with rfl | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩
  · exact hc
  all_goals cases hc

theorem winReindexSlotRel_callReg {op' op : IrOpView} (h : WinReindexSlotRel op' op)
    (hc : op'.isCallReg = true) : op.isCallReg = true := by
  rcases h with rfl | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
  · exact hc
  all_goals cases hc

theorem optimizePackedQuick_keepsCallReg (p : PackedIrProg) :
    KeepsCallReg (optimizePackedQuick.run p) p := fun q hq hc => by
  obtain ⟨mid, hfwd, hlow⟩ := optimizePackedQuick_slotRel p q hq
  exact forwardSlotRel_callReg hfwd (fusedFrameWinSlotRel_callReg hlow hc)

theorem directEntries_keepsCallReg (p : PackedIrProg) :
    KeepsCallReg (DirectEntries.specialize.run p) p := fun _ _ hc => hc

theorem chainWindowPass_keepsCallReg (p : PackedIrProg) :
    KeepsCallReg (chainWindowPass.run p) p := fun q _ hc =>
  winReindexSlotRel_callReg ((chainWindowPass_rel p).slotRel q) hc

theorem deadDefElimPass_keepsCallReg (p : PackedIrProg) :
    KeepsCallReg (deadDefElimPass.run p) p := fun q _ hc => by
  change ((runDeadDefElim p).getSlot q).isCallReg = true at hc
  rcases runDeadDefElim_slot p q with hq | hq
  · rwa [hq] at hc
  · rw [hq] at hc; cases hc

theorem macroAndBranchFusionPass_keepsCallReg (p : PackedIrProg) :
    KeepsCallReg (macroAndBranchFusionPass.run p) p := fun q _ hc => by
  change ((runMacroAndBranchFusion p).getSlot q).isCallReg = true at hc
  rcases (runMacroAndBranchFusion_scanned p).2.2 q with h1 | ⟨_, _, _, _, _, _, r, hr, hg⟩
  · rwa [h1] at hc
  · rw [hg, scanMacroAt_notCallReg hr] at hc; cases hc

theorem directEntries_numSlots (p : PackedIrProg) :
    (DirectEntries.specialize.run p).numSlots = p.numSlots := rfl

theorem deadDefElimPass_numSlots (p : PackedIrProg) :
    (deadDefElimPass.run p).numSlots = p.numSlots := (deadDef_structure p).1.numSlots_eq

-- The statements below compare programs the optimizer returns. Unfolding a stage would make Lean
-- evaluate it.
attribute [local irreducible] optimizePackedFusedFull macroAndBranchFusionPass deadDefElimPass
  chainWindowPass optimizePackedQuick DirectEntries.specialize KeepsCallReg

theorem optimizePackedFusedFull_keepsCallReg (p : PackedIrProg) :
    KeepsCallReg (optimizePackedFusedFull.run p) p := by
  have n1 := (optimizePackedQuick_numSlots_eq (DirectEntries.specialize.run p))
  have n2 := (chainWindowPass_rel (optimizePackedQuick.run (DirectEntries.specialize.run p))).hdr.numSlots_eq
  have h0 := directEntries_keepsCallReg p
  have h1 := (optimizePackedQuick_keepsCallReg _).trans h0 (directEntries_numSlots p)
  have h2 := (chainWindowPass_keepsCallReg _).trans h1 (n1.trans (directEntries_numSlots p))
  have n3 := n2.trans (n1.trans (directEntries_numSlots p))
  have h3 := (deadDefElimPass_keepsCallReg _).trans h2 n3
  have n4 := (deadDefElimPass_numSlots _).trans n3
  have h4 := (deadDefElimPass_keepsCallReg _).trans h3 n4
  have n5 := (deadDefElimPass_numSlots _).trans n4
  exact (optimizePackedFusedFull_run_eq p).symm ▸
    (macroAndBranchFusionPass_keepsCallReg _).trans h4 n5

/-! ## 3. Both pipelines -/

/-- A pass that keeps the header, the slot-wise contracts and every `callx` keeps `TargetIrWf`. -/
theorem TargetIrWf.of_pass {p' p : PackedIrProg} (h : TargetIrWf p) (hh : SameHeader p' p)
    (hwf : PackedIrWf p') (hop : OperandWf p')
    (hfr : ∀ q, q < p.numSlots → FrameOpOk p.version p.cfg (p'.getSlot q))
    (hcr : ∀ q, q < p.numSlots → (p'.getSlot q).isCallReg = true → (p.getSlot q).isCallReg = true)
    (hent : (p'.getSlot p'.entryPc == .empty) = (p.getSlot p.entryPc == .empty))
    (hhd : Backend.Reach.HeadsWf p → Backend.Reach.HeadsWf p') : TargetIrWf p' := by
  obtain ⟨hv, hc, hn, hr⟩ := hh
  exact {
    toPackedIrWf := hwf
    operands := hop
    frames := fun q hq => by rw [hv, hc]; exact hfr q (hn ▸ hq)
    rawOps := fun ⟨pc, r, hpc, hs⟩ => by
      rw [hv, hn, hr]
      refine h.rawOps ?_
      have := hcr pc (hn ▸ hpc) (by rw [hs]; rfl)
      cases ho : p.getSlot pc with
      | callReg r' => exact ⟨pc, r', hn ▸ hpc, ho⟩
      | _ => rw [ho] at this; cases this
    heads := fun he => hhd (h.heads (hent ▸ he))
    slots_lt := hn ▸ h.slots_lt
    noGaps := by rw [hc]; exact h.noGaps
    callDepth_lt := hc ▸ h.callDepth_lt
    frameSize_lt := hc ▸ h.frameSize_lt }

/-- The quick pipeline preserves `TargetIrWf`. -/
theorem optimizePackedQuick_targetIrWf (p : PackedIrProg) (h : TargetIrWf p) :
    TargetIrWf (optimizePackedQuick.run p) :=
  h.of_pass (.of_hdr (optimizePackedQuick_hdr p)) (optimizePackedQuick.wf p h.toPackedIrWf)
    (optimizePackedQuick_operandWf p h.operands)
    (fun q hq => optimizePackedQuick_frameOps p q hq (h.frames q hq))
    (by have := optimizePackedQuick_keepsCallReg p; unfold KeepsCallReg at this; exact this)
    (by rw [optimizePackedQuick.entryPc_eq]; exact (optimizePackedQuick_flow p _ h.entryLt).empty)
    (optimizePackedQuick_heads p h.toPackedIrWf)

/-- The full pipeline preserves `TargetIrWf`. -/
theorem optimizePackedFusedFull_targetIrWf (p : PackedIrProg) (h : TargetIrWf p) :
    TargetIrWf (optimizePackedFusedFull.run p) :=
  h.of_pass (optimizePackedFusedFull_header p) (optimizePackedFusedFull.wf p h.toPackedIrWf)
    (optimizePackedFusedFull_operandWf p h.operands)
    (fun q hq => optimizePackedFusedFull_frameOps p q hq (h.frames q hq))
    (by have := optimizePackedFusedFull_keepsCallReg p; unfold KeepsCallReg at this; exact this)
    (by rw [optimizePackedFusedFull.entryPc_eq]; exact optimizePackedFusedFull_empty p h.toPackedIrWf h.entryLt)
    (optimizePackedFusedFull_heads p h.toPackedIrWf h.numSlots_lt)

/-! ## 4. Lifted verified programs -/

/-- **A verified program of at most 64 MiB lifts to `TargetIrWf` (`verifyProgramWithConfig`).** -/
theorem verifyProgramWithConfig_targetIrWf (ver : Version) (text : ByteArray) (entryPc : Nat)
    (cfg : AgaveConfig) (hcfg : TargetConfigWf cfg) (prog : VerifiedProgram)
    (h : verifyProgramWithConfig ver text entryPc cfg = .ok prog) (hsz : text.size / 8 < 2 ^ 23) :
    TargetIrWf (liftVerifiedProgramWithRaw prog text) := by
  obtain ⟨hv, hc, hn, hraw⟩ := verifyProgramWithConfig_raw_operandOk h
  exact {
    toPackedIrWf := verifyProgramWithConfig_liftWithRaw_wf ver text entryPc cfg prog h
    operands := verifyProgramWithConfig_liftWithRaw_operandWf ver text entryPc cfg prog h
    frames := fun q hq => liftVerifiedProgramWithRaw_frameOps prog text q hq
    rawOps := fun _ q insn hq hd => by
      change decodeAtWithMode prog.version text q prog.version.staticSyscalls = .ok insn at hd
      change (IrOpView.ofInsn insn).operandOk prog.version prog.numSlots q = true
      have hq' : q < prog.numSlots := hq
      rw [hv] at hd
      rw [hv, hn]
      exact hraw q insn (hn ▸ hq') hd
    heads := fun he => verifyProgramWithConfig_heads ver text entryPc cfg prog h fun e => by
      have he : ((liftVerifiedProgramWithRaw prog text).getSlot prog.entryPc == .empty) = false := he
      rw [e] at he; cases he
    slots_lt := by show prog.numSlots < _; rw [hn]; exact hsz
    noGaps := by show prog.cfg.enableStackFrameGaps = _; rw [hc]; exact hcfg.noGaps
    callDepth_lt := by show prog.cfg.maxCallDepth < _; rw [hc]; exact hcfg.callDepth_lt
    frameSize_lt := by show prog.cfg.stackFrameSize < _; rw [hc]; exact hcfg.frameSize_lt }

/-- **A verified program of at most 64 MiB lifts to `TargetIrWf` (`verifyProgram`).** -/
theorem verifyProgram_targetIrWf (ver : Version) (text : ByteArray) (entryPc : Nat)
    (prog : VerifiedProgram) (h : verifyProgram ver text entryPc = .ok prog)
    (hsz : text.size / 8 < 2 ^ 23) : TargetIrWf (liftVerifiedProgramWithRaw prog text) := by
  obtain ⟨hv, hc, hn, hraw⟩ := verifyProgram_raw_operandOk h
  have hcfg := targetConfigWf_forVersion ver
  exact {
    toPackedIrWf := verifyProgram_liftWithRaw_wf ver text entryPc prog h
    operands := verifyProgram_liftWithRaw_operandWf ver text entryPc prog h
    frames := fun q hq => liftVerifiedProgramWithRaw_frameOps prog text q hq
    rawOps := fun _ q insn hq hd => by
      change decodeAtWithMode prog.version text q prog.version.staticSyscalls = .ok insn at hd
      change (IrOpView.ofInsn insn).operandOk prog.version prog.numSlots q = true
      have hq' : q < prog.numSlots := hq
      rw [hv] at hd
      rw [hv, hn]
      exact hraw q insn (hn ▸ hq') hd
    heads := fun _ => verifyProgram_heads ver text entryPc prog h
    slots_lt := by show prog.numSlots < _; rw [hn]; exact hsz
    noGaps := by show prog.cfg.enableStackFrameGaps = _; rw [hc]; exact hcfg.noGaps
    callDepth_lt := by show prog.cfg.maxCallDepth < _; rw [hc]; exact hcfg.callDepth_lt
    frameSize_lt := by show prog.cfg.stackFrameSize < _; rw [hc]; exact hcfg.frameSize_lt }

#trjitt_verify_axioms scanMacroAt_notCallReg
#trjitt_verify_axioms optimizePackedQuick_targetIrWf
#trjitt_verify_axioms optimizePackedFusedFull_targetIrWf
#trjitt_verify_axioms verifyProgramWithConfig_targetIrWf
#trjitt_verify_axioms verifyProgram_targetIrWf

end Trjitt.Ir
