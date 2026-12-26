import Trjitt.AxiomGate
import Trjitt.Ir.FrameBounds
import Trjitt.Ir.OperandWfPasses

/-!
# The optimizer's unchecked frame accesses are in bounds (`Trjitt.Ir.FrameBoundsPasses`)

`FrameSafe` (`Trjitt.Ir.FrameBounds`) of the optimized program, for both pipelines the native
backends consume, starting from what the verifier accepts. `optimized_manualFrames_noFastFrame`
is the v1/v2 side: those versions get no unchecked frame access at all.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf
open Trjitt.Ir.FusedPipeline
open Trjitt.Ir.DeadStoreAndCopyDce

/-! ## 1. Frame operations through the pipeline -/

private theorem winReindexSlotRel_frameOp {op' op : IrOpView} (h : WinReindexSlotRel op' op)
    {ver : Version} {cfg : AgaveConfig} (hf : FrameOpOk ver cfg op) : FrameOpOk ver cfg op' := by
  rcases h with rfl | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩
  · exact hf
  all_goals trivial

/-- A v1 or v2 program keeps every stack access checked: neither pipeline emits a `.fastFrame*`
    op for it. -/
theorem manualFrames_noFastFrame {ver : Version} {cfg : AgaveConfig} {op : IrOpView}
    (hm : ver.manualStackFrameBump = true) (h : FrameOpOk ver cfg op) :
    op.isFrameOp = false ∨ ∃ delta, op = .frameBump delta := by
  cases op with
  | frameBump d => exact Or.inr ⟨d, rfl⟩
  | fastFrameLoad _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _ =>
    exact absurd (hm.symm.trans h.1) (by decide)
  | _ => exact Or.inl rfl

private theorem frameOpOk_nop {ver : Version} {cfg : AgaveConfig} : FrameOpOk ver cfg (.nop 1) :=
  trivial

private theorem frameOpOk_empty {ver : Version} {cfg : AgaveConfig} : FrameOpOk ver cfg .empty :=
  trivial

-- From here on `FrameOpOk` is applied to slots of optimized programs. Unfolding it would make
-- Lean evaluate the optimizer.
attribute [local irreducible] FrameOpOk

private theorem chain_frameOp {ver : Version} {cfg : AgaveConfig} {q : Nat} (r : PackedIrProg)
    (h : FrameOpOk ver cfg (r.getSlot q)) :
    FrameOpOk ver cfg ((chainWindowPass.run r).getSlot q) :=
  winReindexSlotRel_frameOp ((chainWindowPass_rel r).slotRel q) h

private theorem dead_frameOp {ver : Version} {cfg : AgaveConfig} {q : Nat} (r : PackedIrProg)
    (h : FrameOpOk ver cfg (r.getSlot q)) :
    FrameOpOk ver cfg ((deadDefElimPass.run r).getSlot q) := by
  change FrameOpOk ver cfg ((runDeadDefElim r).getSlot q)
  rcases runDeadDefElim_slot r q with e | e
  · rw [e]; exact h
  · rw [e]; exact frameOpOk_nop

private theorem macro_frameOp {ver : Version} {cfg : AgaveConfig} {q : Nat} (r : PackedIrProg)
    (h : FrameOpOk ver cfg (r.getSlot q)) :
    FrameOpOk ver cfg ((macroAndBranchFusionPass.run r).getSlot q) := by
  change FrameOpOk ver cfg ((runMacroAndBranchFusion r).getSlot q)
  rcases (runMacroAndBranchFusion_scanned r).2.2 q with e | ⟨_, _, _, _, _, _, c, _, e⟩
  · rw [e]; exact h
  · rw [e]; exact .of_not_frameOp c.op2_notFrame

private theorem spec_forwardWin_frameOp (p : PackedIrProg) (q : Nat) (hq : q < p.numSlots)
    (h : FrameOpOk p.version p.cfg (p.getSlot q)) :
    FrameOpOk p.version p.cfg
      ((optimizePackedForwardWin.run
        (StackAliasFold.stackAliasFoldPass.run
          (LeafInline.leafInlinePass.run
            (IntrinsicCollapse.intrinsicCollapsePass.run
              (DirectEntries.specialize.run p))))).getSlot q) := by
  let p0 := DirectEntries.specialize.run p
  have h0 : FrameOpOk p.version p.cfg (p0.getSlot q) := h
  have hdr1 := IntrinsicCollapse.intrinsicCollapsePass_hdr p0
  have h1 : FrameOpOk p.version p.cfg ((IntrinsicCollapse.intrinsicCollapsePass.run p0).getSlot q) :=
    IntrinsicCollapse.intrinsicCollapsePass_frameOps p0 q hq h0
  let p1 := IntrinsicCollapse.intrinsicCollapsePass.run p0
  have hq1 : q < p1.numSlots := by rw [hdr1.numSlots_eq]; exact hq
  have hdr2 := LeafInline.leafInlinePass_hdr p1
  have h2 : FrameOpOk p.version p.cfg ((LeafInline.leafInlinePass.run p1).getSlot q) := by
    have := LeafInline.leafInlinePass_frameOps p1 q hq1 (by rw [hdr1.version_eq, hdr1.cfg_eq]; exact h1)
    rwa [hdr1.version_eq, hdr1.cfg_eq] at this
  let p2 := LeafInline.leafInlinePass.run p1
  have hq2 : q < p2.numSlots := by rw [hdr2.numSlots_eq]; exact hq1
  have hdr3 := StackAliasFold.stackAliasFoldPass_hdr p2
  have h3 : FrameOpOk p.version p.cfg ((StackAliasFold.stackAliasFoldPass.run p2).getSlot q) := by
    have := StackAliasFold.stackAliasFoldPass_frameOps p2 q
      (by rw [hdr2.version_eq, hdr1.version_eq, hdr2.cfg_eq, hdr1.cfg_eq]; exact h2)
    rwa [hdr2.version_eq, hdr1.version_eq, hdr2.cfg_eq, hdr1.cfg_eq] at this
  let p3 := StackAliasFold.stackAliasFoldPass.run p2
  have hq3 : q < p3.numSlots := by rw [hdr3.numSlots_eq]; exact hq2
  have h4 := optimizePackedForwardWin_frameOps p3 q hq3
    (by rw [hdr3.version_eq, hdr2.version_eq, hdr1.version_eq, hdr3.cfg_eq, hdr2.cfg_eq, hdr1.cfg_eq]; exact h3)
  rwa [hdr3.version_eq, hdr2.version_eq, hdr1.version_eq, hdr3.cfg_eq, hdr2.cfg_eq, hdr1.cfg_eq] at h4

theorem optimizePackedFusedFull_frameOps (p : PackedIrProg) (q : Nat) (hq : q < p.numSlots)
    (h : FrameOpOk p.version p.cfg (p.getSlot q)) :
    FrameOpOk p.version p.cfg ((optimizePackedFusedFull.run p).getSlot q) := by
  rw [optimizePackedFusedFull_run_eq]
  exact macro_frameOp _ (dead_frameOp _ (chain_frameOp _ (spec_forwardWin_frameOp p q hq h)))

theorem liftVerifiedProgramWithRaw_frameOps (prog : VerifiedProgram) (raw : ByteArray) (q : Nat)
    (hq : q < prog.numSlots) :
    FrameOpOk prog.version prog.cfg ((liftVerifiedProgramWithRaw prog raw).getSlot q) := by
  rw [liftVerifiedProgramWithRaw_getSlot prog raw q hq]
  split
  · exact frameOpOk_empty
  · exact .of_not_frameOp (ofInsn_isFrameOp _)

/-! ## 2. The instructions a mid-block `callx` can run -/

private theorem decode_lddw_tail {ver : Version} {text : ByteArray} {pc : Nat} {perm : Bool}
    {insn i2 : Insn} (h : decodeAtWithMode ver text pc perm = .ok insn) (hs : insn.slots ≠ 1) :
    decodeAtWithMode ver text (pc + 1) perm ≠ .ok i2 := by
  unfold decodeAtWithMode at h
  cases hr : readRawWord text pc with
  | none => simp [hr, throw, throwThe, MonadExceptOf.throw] at h
  | some w =>
    simp only [hr, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    by_cases h18 : w.opc = 0x18
    · simp only [h18] at h
      split at h
      · cases h
      · cases hr2 : readRawWord text (pc + 1) with
        | none => simp [hr2] at h
        | some w2 =>
          simp only [hr2] at h
          split at h
          · cases h
          · rename_i h0
            have h0' : w2.opc = 0 := by simpa using h0
            unfold decodeAtWithMode
            simp only [hr2, h0', bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
            exact fun he => by cases he
    · exfalso
      split at h
      all_goals (try contradiction)
      all_goals (repeat' (split at h))
      all_goals first
        | (cases h; done)
        | (cases h; exact hs rfl)

/-- Every slot that decodes at all, in a mode `perm'` that accepts whatever the verifier's mode
    `perm` accepts, was recorded by the verifier's decode loop. -/
private theorem verifyDecodeLoop_none (ver : Version) (text : ByteArray) (perm perm' : Bool)
    (hmono : ∀ q i, decodeAtWithMode ver text q perm = .ok i →
      decodeAtWithMode ver text q perm' = .ok i) :
    ∀ rem pc insns insns', text.size / 8 - pc = rem → insns.size = text.size / 8 →
      (∀ q insn, q < pc → insns[q]! = none → decodeAtWithMode ver text q perm' ≠ .ok insn) →
      verifyDecodeLoopWithMode ver text (text.size / 8) pc insns perm = .ok insns' →
      ∀ q insn, q < text.size / 8 → insns'[q]! = none →
        decodeAtWithMode ver text q perm' ≠ .ok insn := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pc insns insns' hrem hsz hprev hloop
    rw [verifyDecodeLoopWithMode] at hloop
    split at hloop
    · rename_i hlt
      cases hdec : decodeAtWithMode ver text pc perm with
      | error _ => rw [hdec] at hloop; cases hloop
      | ok insn =>
        rw [hdec] at hloop; dsimp only at hloop
        cases hraw : readRawWord text pc with
        | none => rw [hraw] at hloop; cases hloop
        | some w =>
          rw [hraw] at hloop; dsimp only at hloop
          cases hreg : checkRegistersRaw ver pc w insn with
          | error _ => rw [hreg] at hloop; cases hloop
          | ok _ =>
            rw [hreg] at hloop; dsimp only at hloop
            cases hchk : checkInsnStaticWithMode ver pc (text.size / 8) insn perm with
            | error _ => rw [hchk] at hloop; cases hloop
            | ok _ =>
              rw [hchk] at hloop; dsimp only at hloop
              have hpos := insn.slots_pos
              have hle : insn.slots ≤ 2 := by cases insn <;> simp [Insn.slots]
              refine ih (text.size / 8 - (pc + insn.slots)) (by omega)
                (pc + insn.slots) (insns.set! pc (some insn)) insns' rfl
                (by rw [array_set_bang_size]; exact hsz) (fun q i2 hq hget => ?_) hloop
              by_cases hqp : q = pc
              · subst hqp
                rw [getElem_bang_set_bang_self _ q (some insn) (by omega)] at hget
                cases hget
              · rw [getElem_bang_set_bang_ne _ pc q (some insn) (Ne.symm hqp)] at hget
                by_cases hqlt : q < pc
                · exact hprev q i2 hqlt hget
                · have hq1 : q = pc + 1 := by omega
                  subst hq1
                  exact decode_lddw_tail (hmono _ _ hdec) (by omega)
    · injection hloop with heq; subst heq
      intro q insn hq hget
      exact hprev q insn (by omega) hget

theorem verifyProgramWithConfig_raw_operandOk {ver : Version} {text : ByteArray} {entryPc : Nat}
    {cfg : AgaveConfig} {prog : VerifiedProgram}
    (h : verifyProgramWithConfig ver text entryPc cfg = .ok prog) :
    prog.version = ver ∧ prog.cfg = cfg ∧ prog.numSlots = text.size / 8 ∧
    ∀ q insn, q < text.size / 8 → decodeAtWithMode ver text q ver.staticSyscalls = .ok insn →
      (IrOpView.ofInsn insn).operandOk ver (text.size / 8) q = true := by
  dsimp only [verifyProgramWithConfig, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hdec : verifyDecodeLoopWithMode ver text (text.size / 8) 0
      (Array.replicate (text.size / 8) none) ver.staticSyscalls with
  | error e => rw [hdec] at h; cases h
  | ok insns =>
    rw [hdec] at h; dsimp only at h
    cases hmk : verifyMarkLeadersLoopWithMode (text.size / 8) insns ver.staticSyscalls
        (text.size / 8) 0 (((Array.replicate (text.size / 8) false).set! 0 true).set! entryPc true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp
      refine ⟨rfl, rfl, rfl, fun q insn hq hd => ?_⟩
      cases hq' : insns[q]! with
      | none =>
        exact absurd hd (verifyDecodeLoop_none ver text _ ver.staticSyscalls (fun _ _ h => h) _ 0 _ insns rfl (by simp)
          (fun _ _ hlt => by omega) hdec q insn hq hq')
      | some i2 =>
        obtain ⟨h1, h2⟩ := verifyDecodeLoopWithMode_all_checked ver text ver.staticSyscalls insns
          hdec q i2 hq hq'
        have he : i2 = insn := by rw [hd] at h1; injection h1 with h1; exact h1.symm
        subst he
        exact operandOk_ofInsn ver text q ver.staticSyscalls i2 h1 h2

/-- The same facts for `verifyProgram`, whose decoder is the strict one. -/
theorem verifyProgram_raw_operandOk {ver : Version} {text : ByteArray} {entryPc : Nat}
    {prog : VerifiedProgram} (h : verifyProgram ver text entryPc = .ok prog) :
    prog.version = ver ∧ prog.cfg = .forVersion ver ∧ prog.numSlots = text.size / 8 ∧
    ∀ q insn, q < text.size / 8 → decodeAtWithMode ver text q ver.staticSyscalls = .ok insn →
      (IrOpView.ofInsn insn).operandOk ver (text.size / 8) q = true := by
  dsimp only [verifyProgram, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hdec : verifyDecodeLoop ver text (text.size / 8) 0
      (Array.replicate (text.size / 8) none) with
  | error e => rw [hdec] at h; cases h
  | ok insns =>
    rw [hdec] at h; dsimp only at h
    split at h; · cases h
    cases hmk : verifyMarkLeadersLoop (text.size / 8) insns (text.size / 8) 0
        (((Array.replicate (text.size / 8) false).set! 0 true).set! entryPc true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp
      refine ⟨rfl, rfl, rfl, fun q insn hq hd => ?_⟩
      have hdec' : verifyDecodeLoopWithMode ver text (text.size / 8) 0
          (Array.replicate (text.size / 8) none) false = .ok insns := hdec
      cases hq' : insns[q]! with
      | none =>
        exact absurd hd (verifyDecodeLoop_none ver text false ver.staticSyscalls
          (decodeAtWithMode_mono_permissive ver text) _ 0 _ insns rfl (by simp)
          (fun _ _ hlt => by omega) hdec' q insn hq hq')
      | some i =>
        obtain ⟨h1, h2⟩ := verifyDecodeLoopWithMode_all_checked ver text false insns hdec' q i hq hq'
        have e : insn = i := by
          rw [decodeAtWithMode_mono_permissive ver text q i h1] at hd
          injection hd with hd
          exact hd.symm
        rw [e]
        exact operandOk_ofInsn ver text q false i h1 h2

/-! ## 3. `FrameSafe` of the optimized program -/

private theorem applyCertifiedScannerLoop_cfg (p1 : PackedIrProg) (fl : ProgFlags)
    (exitMask : UInt16) (live : ByteArray) (scanAt : CertifiedScanner p1 fl exitMask live) :
    ∀ fuel pc winSt hWinSt p2,
      (applyCertifiedScannerLoop p1 fl exitMask live scanAt fuel pc winSt hWinSt p2).cfg = p2.cfg ∧
      (applyCertifiedScannerLoop p1 fl exitMask live scanAt fuel pc winSt hWinSt p2).rawText = p2.rawText
  | 0, _, _, _, p2 => by unfold applyCertifiedScannerLoop; exact ⟨rfl, rfl⟩
  | fuel + 1, pc, winSt, hWinSt, p2 => by
    unfold applyCertifiedScannerLoop
    split
    · exact ⟨rfl, rfl⟩
    · split
      · rename_i r _
        have ih := applyCertifiedScannerLoop_cfg p1 fl exitMask live scanAt fuel (pc + r.span)
          (winScanAdvance p1 r.span pc winSt) (by rw [hWinSt, winScanAdvance_eq])
          (if r.clrInteriorLeaders then
            { p2.setSlot pc r.op2 with
              leaders := clearLeadersSpan p1.entryPc (p2.setSlot pc r.op2).leaders pc (r.span - 1) }
          else p2.setSlot pc r.op2)
        refine ⟨ih.1.trans ?_, ih.2.trans ?_⟩
        · split <;> exact PackedIrProg.setSlot_cfg _ _ _
        · split <;> exact PackedIrProg.setSlot_rawText _ _ _
      · exact applyCertifiedScannerLoop_cfg p1 fl exitMask live scanAt fuel (pc + 1) _ _ p2

private theorem runMacroAndBranchFusion_cfg (p : PackedIrProg) :
    (runMacroAndBranchFusion p).cfg = p.cfg ∧ (runMacroAndBranchFusion p).rawText = p.rawText := by
  have key : ∀ flow : ExactFlow, ∀ out, out = (if p.slots.size = 16 * p.numSlots then
        applyCertifiedScannerWithFlags
          (fun p1 fl1 exitMask live => scanMacroAt p1 fl1 exitMask live flow) p (scanProgFlags p) rfl
      else p) → out.cfg = p.cfg ∧ out.rawText = p.rawText := by
    intro flow out ho
    subst ho
    split
    · unfold applyCertifiedScannerWithFlags
      split
      · exact ⟨rfl, rfl⟩
      · exact applyCertifiedScannerLoop_cfg _ _ _ _ _ _ _ _ _ _
    · exact ⟨rfl, rfl⟩
  exact key _ _ rfl

/-- `version`, `cfg`, `numSlots` and `rawText` are those of the input program. -/
def SameHeader (p' p : PackedIrProg) : Prop :=
  p'.version = p.version ∧ p'.cfg = p.cfg ∧ p'.numSlots = p.numSlots ∧ p'.rawText = p.rawText

theorem SameHeader.of_hdr {p' p : PackedIrProg} (h : ProgHeaderEq p' p) : SameHeader p' p :=
  ⟨h.version_eq, h.cfg_eq, h.numSlots_eq, h.rawText_eq⟩

theorem SameHeader.trans {a b c : PackedIrProg} (h : SameHeader a b) (h' : SameHeader b c) :
    SameHeader a c :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

private theorem dead_header (r : PackedIrProg) : SameHeader (deadDefElimPass.run r) r := by
  change SameHeader (runDeadDefElim r) r
  exact .of_hdr (deadDef_structure r).1

theorem runMacroAndBranchFusion_header (r : PackedIrProg) : SameHeader (macroAndBranchFusionPass.run r) r := by
  change SameHeader (runMacroAndBranchFusion r) r
  exact ⟨(runMacroAndBranchFusion_scanned r).1, (runMacroAndBranchFusion_cfg r).1,
    (runMacroAndBranchFusion_scanned r).2.1, (runMacroAndBranchFusion_cfg r).2⟩

private theorem spec_header (p : PackedIrProg) : SameHeader (DirectEntries.specialize.run p) p :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem optimizePackedFusedFull_header (p : PackedIrProg) :
    SameHeader (optimizePackedFusedFull.run p) p := by
  rw [optimizePackedFusedFull_run_eq]
  exact (runMacroAndBranchFusion_header _).trans ((dead_header _).trans
    ((SameHeader.of_hdr (chainWindowPass_rel _).hdr).trans
      ((SameHeader.of_hdr (optimizePackedForwardWin_hdr _)).trans
        ((SameHeader.of_hdr (StackAliasFold.stackAliasFoldPass_hdr _)).trans
          ((SameHeader.of_hdr (LeafInline.leafInlinePass_hdr _)).trans
            ((SameHeader.of_hdr (IntrinsicCollapse.intrinsicCollapsePass_hdr _)).trans
              (spec_header p)))))))

private theorem frameSafe_of_header {ver : Version} {text : ByteArray} {entryPc : Nat}
    {cfg : AgaveConfig} {prog : VerifiedProgram}
    (h : verifyProgramWithConfig ver text entryPc cfg = .ok prog)
    (hver : ver.manualStackFrameBump = false) {p : PackedIrProg}
    (hh : SameHeader p (liftVerifiedProgramWithRaw prog text)) (hok : OperandWf p)
    (hf : ∀ q, q < prog.numSlots → FrameOpOk prog.version prog.cfg (p.getSlot q)) : FrameSafe p := by
  obtain ⟨hv, hc, hn, hraw⟩ := verifyProgramWithConfig_raw_operandOk h
  have e1 : p.version = ver := hh.1.trans hv
  have e2 : p.cfg = prog.cfg := hh.2.1
  have e3 : p.numSlots = prog.numSlots := hh.2.2.1
  have e4 : p.rawText = text := hh.2.2.2
  refine ⟨by rw [e1]; exact hver, hok, fun q hq => ?_, fun _ q insn hq hd => ?_⟩
  · rw [e1, e2, ← hv]; exact hf q (e3 ▸ hq)
  · rw [e1, e4] at hd
    rw [e1, e3, hn]
    exact hraw q insn (by omega) hd

/-- **Full pipeline.** Every unchecked frame access of an optimized v0 or v3 program is bounded by
    `frameAccess_in_stack`. -/
theorem optimizedFull_frameSafe {ver : Version} {text : ByteArray} {entryPc : Nat}
    {cfg : AgaveConfig} {prog : VerifiedProgram}
    (h : verifyProgramWithConfig ver text entryPc cfg = .ok prog)
    (hver : ver.manualStackFrameBump = false) :
    FrameSafe (optimizePackedFusedFull.run (liftVerifiedProgramWithRaw prog text)) :=
  frameSafe_of_header h hver (optimizePackedFusedFull_header _)
    (verifyProgramWithConfig_optimized_operandWf ver text entryPc cfg prog h)
    (fun q hq => optimizePackedFusedFull_frameOps (liftVerifiedProgramWithRaw prog text) q hq
      (liftVerifiedProgramWithRaw_frameOps prog text q hq))

/-- **Quick pipeline.** -/
theorem optimizedQuick_frameSafe {ver : Version} {text : ByteArray} {entryPc : Nat}
    {cfg : AgaveConfig} {prog : VerifiedProgram}
    (h : verifyProgramWithConfig ver text entryPc cfg = .ok prog)
    (hver : ver.manualStackFrameBump = false) :
    FrameSafe (optimizePackedQuick.run (liftVerifiedProgramWithRaw prog text)) :=
  frameSafe_of_header h hver (.of_hdr (optimizePackedQuick_hdr _))
    (verifyProgramWithConfig_quick_operandWf ver text entryPc cfg prog h)
    (fun q hq => optimizePackedQuick_frameOps (liftVerifiedProgramWithRaw prog text) q hq
      (liftVerifiedProgramWithRaw_frameOps prog text q hq))

/-- **v1 and v2.** Neither pipeline leaves an unchecked frame access in the program: every op of
    the output is outside the frame set, except `.frameBump`, which touches no memory. -/
theorem optimized_manualFrames_checked {ver : Version} {text : ByteArray} {entryPc : Nat}
    {cfg : AgaveConfig} {prog : VerifiedProgram}
    (h : verifyProgramWithConfig ver text entryPc cfg = .ok prog)
    (hver : ver.manualStackFrameBump = true) (q : Nat) (hq : q < prog.numSlots) :
    (((optimizePackedFusedFull.run (liftVerifiedProgramWithRaw prog text)).getSlot q).isFrameOp = false ∨
      ∃ d, (optimizePackedFusedFull.run (liftVerifiedProgramWithRaw prog text)).getSlot q = .frameBump d) ∧
    (((optimizePackedQuick.run (liftVerifiedProgramWithRaw prog text)).getSlot q).isFrameOp = false ∨
      ∃ d, (optimizePackedQuick.run (liftVerifiedProgramWithRaw prog text)).getSlot q = .frameBump d) := by
  have hm : prog.version.manualStackFrameBump = true := by
    rw [(verifyProgramWithConfig_raw_operandOk h).1]; exact hver
  have hl := liftVerifiedProgramWithRaw_frameOps prog text q hq
  have h1 : FrameOpOk prog.version prog.cfg _ :=
    optimizePackedFusedFull_frameOps (liftVerifiedProgramWithRaw prog text) q hq hl
  have h2 : FrameOpOk prog.version prog.cfg _ :=
    optimizePackedQuick_frameOps (liftVerifiedProgramWithRaw prog text) q hq hl
  exact ⟨manualFrames_noFastFrame hm h1, manualFrames_noFastFrame hm h2⟩

#trjitt_verify_axioms optimizedFull_frameSafe
#trjitt_verify_axioms optimizedQuick_frameSafe
#trjitt_verify_axioms optimized_manualFrames_checked

end Trjitt.Ir
