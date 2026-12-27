import Trjitt.Ir.MacroTails
import Trjitt.Ir.FrameBoundsPasses
import Trjitt.Ir.OpHeadsFusion
import Trjitt.Ir.TargetIrWf
import Trjitt.Ir.OptPreset
import Trjitt.Ir.MacroTails
import Trjitt.VerifierPasses

/-!
# Verified programs are what the backends assume (`Trjitt.Ir.TargetIrWfPasses`)

`TargetIrWf` holds of every lifted verified program of at most 64 MiB, and both pipelines
preserve it. The operand and frame halves are `OperandWfPasses` and `FrameBoundsPasses`. Here:
every stage keeps the calls in their slots and `TextWf` (`KeepsCalls`), so the conditions on `rawText` carry over. `heads` is
`OpHeadsPasses` and `OpHeadsFusion`.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf
open Trjitt.Ir.FusedPipeline
open Trjitt.Ir.DeadStoreAndCopyDce

/-! ## 1. What a stage keeps for indirect calls -/

/-- The program has an indirect call. -/
def HasCallx (p : PackedIrProg) : Prop := ∃ pc r, pc < p.numSlots ∧ p.getSlot pc = .callReg r

/-- **What a stage from `p` to `p'` keeps**: every call and syscall in its slot, no new ones, and `TextWf`. -/
structure KeepsCalls (p' p : PackedIrProg) : Prop where
  num   : p'.numSlots = p.numSlots
  calls : ∀ q, q < p.numSlots → (p'.getSlot q).isCall = true ∨ (p.getSlot q).isCall = true → p'.getSlot q = p.getSlot q
  text  : HasCallx p → TextWf p → TextWf p'

theorem KeepsCalls.callx {p' p : PackedIrProg} (h : KeepsCalls p' p) : HasCallx p' ↔ HasCallx p :=
  ⟨fun ⟨pc, r, hpc, hs⟩ => ⟨pc, r, h.num ▸ hpc, (h.calls pc (h.num ▸ hpc) (.inl (by rw [hs]; rfl))).symm.trans hs⟩,
    fun ⟨pc, r, hpc, hs⟩ => ⟨pc, r, h.num.symm ▸ hpc, (h.calls pc hpc (.inr (by rw [hs]; rfl))).trans hs⟩⟩

theorem KeepsCalls.trans {a b c : PackedIrProg} (h : KeepsCalls a b) (k : KeepsCalls b c) : KeepsCalls a c where
  num := h.num.trans k.num
  calls := fun q hq hc => by
    have hq' : q < b.numSlots := k.num.symm ▸ hq
    rcases hc with hc | hc
    · have e := h.calls q hq' (.inl hc)
      exact e.trans (k.calls q hq (.inl (e ▸ hc)))
    · have e := k.calls q hq (.inr hc)
      exact (h.calls q hq' (.inr (by rw [e]; exact hc))).trans e
  text := fun hc T => h.text (k.callx.mpr hc) (k.text hc T)

theorem ne_empty {op : IrOpView} : (op == .empty) = false ↔ op ≠ .empty :=
  ⟨fun h e => by (rw [e] at h; cases h), fun h => Bool.eq_false_iff.mpr fun e => h (eq_empty e)⟩

/-- A stage that keeps the header, the calls and the block starts, and whose operations start where operations started. -/
theorem KeepsCalls.of_leaders {p' p : PackedIrProg} (hh : SameHeader p' p)
    (calls : ∀ q, q < p.numSlots → (p'.getSlot q).isCall = true ∨ (p.getSlot q).isCall = true → p'.getSlot q = p.getSlot q)
    (hl : HasCallx p → p'.leaders = p.leaders) (he : ∀ q, q < p.numSlots → (p'.getSlot q == .empty) = (p.getSlot q == .empty))
    (down : ∀ q, q < p.numSlots → Backend.Reach.Strides p' 0 q → Backend.Reach.Strides p 0 q) : KeepsCalls p' p := by
  obtain ⟨hv, -, hn, hr⟩ := hh
  refine ⟨hn, calls, fun hc T => ?_⟩
  have ha : ∀ q, afterB p' q = afterB p q := fun q => by unfold afterB PackedIrProg.isLeader; rw [hn, hl hc]
  refine ⟨fun pc hpc hs => ?_, fun pc hpc hs => ?_, fun pc hpc hs i hi => ?_, fun pc hpc hs h hi => ?_⟩ <;> rw [hn] at hpc
  · rw [← ne_empty, he pc hpc, ne_empty]; exact T.walk pc hpc (down pc hpc hs)
  · rw [ha]; exact T.calls pc hpc (by rw [← calls pc hpc (.inl hs)]; exact hs)
  · rw [hv, hr] at hi
    have := T.words pc hpc (by rw [← he pc hpc]; exact hs) i hi
    unfold flowB at this ⊢
    simpa only [ha] using this
  · rw [hv, hr] at hi
    obtain ⟨q, hq, h', e⟩ := T.sys pc hpc (by rw [← he pc hpc]; exact hs) h hi
    exact ⟨q, hn.symm ▸ hq, h', (calls q hq (.inr (by rw [e]; rfl))).trans e⟩

/-- A stage that rewrites slots one by one. -/
theorem KeepsCalls.of_slots {p' p : PackedIrProg} (hh : ProgHeaderEq p' p) (hs : ∀ q, q < p.numSlots → FlowSub (p'.getSlot q) (p.getSlot q))
    (calls : ∀ q, q < p.numSlots → (p'.getSlot q).isCall = true ∨ (p.getSlot q).isCall = true → p'.getSlot q = p.getSlot q) : KeepsCalls p' p :=
  .of_leaders (.of_hdr hh) calls (fun _ => hh.leaders_eq) (fun q hq => (hs q hq).empty)
    fun q hq h => h.congr fun j hj => (hs j (by omega)).stride.symm

/-! ## 2. The stages -/

theorem forwardSlotRel_calls {op' op : IrOpView} (h : ForwardSlotRel op' op) (hc : op'.isCall = true ∨ op.isCall = true) : op' = op := by
  obtain ⟨a, b, c, h1, h2, h3, h4⟩ := h
  have k4 : op' = c ∨ (op'.isCall = false ∧ c.isCall = false) := by cases h4 <;> first | exact .inl rfl | exact .inr ⟨rfl, rfl⟩
  have k3 : c = b ∨ (c.isCall = false ∧ b.isCall = false) := by cases h3 <;> first | exact .inl rfl | exact .inr ⟨rfl, rfl⟩
  have k2 : b = a ∨ (b.isCall = false ∧ a.isCall = false) := by cases h2 <;> first | exact .inl rfl | exact .inr ⟨rfl, rfl⟩
  have k1 : a = op ∨ (a.isCall = false ∧ op.isCall = false) := by cases h1 <;> first | exact .inl rfl | exact .inr ⟨rfl, rfl⟩
  have tr : ∀ {x y z : IrOpView}, (x = y ∨ (x.isCall = false ∧ y.isCall = false)) → (y = z ∨ (y.isCall = false ∧ z.isCall = false)) →
      (x = z ∨ (x.isCall = false ∧ z.isCall = false)) := by
    rintro x y z (rfl | ⟨h1, h2⟩) (rfl | ⟨h3, h4⟩)
    · exact .inl rfl
    · exact .inr ⟨h3, h4⟩
    · exact .inr ⟨h1, h2⟩
    · exact .inr ⟨h1, h4⟩
  refine (tr k4 (tr k3 (tr k2 k1))).resolve_right fun ⟨h1, h2⟩ => ?_
  rcases hc with hc | hc
  · rw [h1] at hc; cases hc
  · rw [h2] at hc; cases hc

theorem fusedFrameWinSlotRel_calls {op' op : IrOpView} (h : FusedFrameWinSlotRel op' op) (hc : op'.isCall = true ∨ op.isCall = true) : op' = op := by
  rcases h with rfl | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩
  · rfl
  all_goals rcases hc with hc | hc <;> cases hc

theorem winReindexSlotRel_calls {op' op : IrOpView} (h : WinReindexSlotRel op' op) (hc : op'.isCall = true ∨ op.isCall = true) : op' = op := by
  rcases h with rfl | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩
  · rfl
  all_goals rcases hc with hc | hc <;> cases hc

theorem optimizePackedForwardWin_calls (p : PackedIrProg) : KeepsCalls (optimizePackedForwardWin.run p) p :=
  .of_slots (optimizePackedForwardWin_hdr p) (optimizePackedForwardWin_flow p) fun q hq hc => by
    obtain ⟨mid, h1, h2⟩ := optimizePackedForwardWin_slotRel p q hq
    rcases hc with hc | hc
    · have e := fusedFrameWinSlotRel_calls h2 (.inl hc)
      exact e.trans (forwardSlotRel_calls h1 (.inl (e ▸ hc)))
    · have e := forwardSlotRel_calls h1 (.inr hc)
      exact (fusedFrameWinSlotRel_calls h2 (.inr (by rw [e]; exact hc))).trans e

theorem quickMacro_calls (p : PackedIrProg) (barr : BitSet) :
    KeepsCalls (QuickMacroFusion.runWithBarriers p barr) p := by
  have hout := QuickMacroFusion.runWithBarriers_out p barr
  refine .of_leaders (.of_hdr hout.hdr) (fun q _ hc => ?_) (fun _ => hout.hdr.leaders_eq)
    (fun q _ => hout.emptyEq q) (fun q _ h => QuickMacroFusion.runWithBarriers_down p barr h (.refl _))
  rcases hout.slots q with he | ⟨_, _, hspec⟩
  · exact he
  · rcases hc with hc | hc
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, hm⟩ := hspec.op_isMacro
      rw [hm] at hc; cases hc
    · have hu := (hspec.orig_unit 0 (by rcases hspec.span_cases with rfl | rfl <;> omega)).2.1
      rw [Nat.add_zero] at hu
      cases hop : p.getSlot q <;> rw [hop] at hc hu <;>
        first | (cases hc; done) | exact absurd rfl (hu.1 _) | exact absurd rfl (hu.2.1 _) | exact absurd rfl (hu.2.2 _)

theorem optimizePackedQuick_calls (p : PackedIrProg) : KeepsCalls (optimizePackedQuick.run p) p := by
  rcases optimizePackedQuick_decomp p with ⟨pMid, barr, hhdr, hrel, _, heq⟩ | ⟨hhdr, hrel⟩
  · rw [heq]
    have hMid : KeepsCalls pMid p :=
      .of_slots hhdr
        (fun q hq => by obtain ⟨mid, h1, h2⟩ := hrel q hq; exact (fusedFrameWinSlotRel_flow h2).trans (forwardSlotRel_flow h1))
        (fun q hq hc => by
          obtain ⟨mid, h1, h2⟩ := hrel q hq
          rcases hc with hc | hc
          · have e := fusedFrameWinSlotRel_calls h2 (.inl hc)
            exact e.trans (forwardSlotRel_calls h1 (.inl (e ▸ hc)))
          · have e := forwardSlotRel_calls h1 (.inr hc)
            exact (fusedFrameWinSlotRel_calls h2 (.inr (by rw [e]; exact hc))).trans e)
    exact (quickMacro_calls pMid barr).trans hMid
  · exact .of_slots hhdr
      (fun q hq => by obtain ⟨mid, h1, h2⟩ := hrel q hq; exact (fusedFrameWinSlotRel_flow h2).trans (forwardSlotRel_flow h1))
      (fun q hq hc => by
        obtain ⟨mid, h1, h2⟩ := hrel q hq
        rcases hc with hc | hc
        · have e := fusedFrameWinSlotRel_calls h2 (.inl hc)
          exact e.trans (forwardSlotRel_calls h1 (.inl (e ▸ hc)))
        · have e := forwardSlotRel_calls h1 (.inr hc)
          exact (fusedFrameWinSlotRel_calls h2 (.inr (by rw [e]; exact hc))).trans e)

theorem chainWindowPass_calls (p : PackedIrProg) : KeepsCalls (chainWindowPass.run p) p :=
  .of_slots (chainWindowPass_rel p).hdr (fun q _ => chainWindowPass_flow p q) fun q _ => winReindexSlotRel_calls ((chainWindowPass_rel p).slotRel q)

theorem deadDefElimPass_calls (p : PackedIrProg) : KeepsCalls (deadDefElimPass.run p) p :=
  .of_slots (deadDef_structure p).1 (fun q _ => deadDefElimPass_flow p q) fun q _ hc => by
    change (((runDeadDefElim p).getSlot q).isCall = true ∨ _) at hc
    change (runDeadDefElim p).getSlot q = p.getSlot q
    rcases runDeadDefElim_pure p q with h | ⟨h, hd⟩
    · exact h
    · rw [h] at hc
      rcases hc with hc | hc
      · cases hc
      · generalize p.getSlot q = op at hd hc
        cases op <;> first | (cases hc; done) | exact absurd hd (show ¬ (0xFF : UInt8).toNat < 10 by decide)

/-- The scanner's flag says whether there is an indirect call. -/
theorem scanProgFlags_callx {p : PackedIrProg} (h : HasCallx p) : (scanProgFlags p).hasCallReg = true := by
  obtain ⟨pc, r, hpc, hs⟩ := h
  cases hf : (scanProgFlags p).hasCallReg with
  | true => rfl
  | false => exact absurd hs (scanProgFlags_noCallReg hf hpc r)

theorem macroAndBranchFusionPass_calls (p : PackedIrProg) (hwf : PackedIrWf p) : KeepsCalls (macroAndBranchFusionPass.run p) p := by
  change KeepsCalls (runMacroAndBranchFusion p) p
  rcases runMacroAndBranchFusion_flow p hwf with h | ⟨flow, -, S⟩
  · rw [h]; exact ⟨rfl, fun _ _ _ => rfl, fun _ T => T⟩
  · refine .of_leaders (runMacroAndBranchFusion_header p) (fun q _ hc => ?_) (fun hc => S.keep (scanProgFlags_callx hc)) (fun q _ => S.empty q) fun q _ h => S.down h (.refl _)
    refine (S.slots q).resolve_right fun ⟨n, G⟩ => ?_
    obtain ⟨d, G, -⟩ := G.span
    obtain ⟨h1, h2⟩ := G.noCall
    rcases hc with hc | hc
    · rw [h1] at hc; cases hc
    · rw [h2] at hc; cases hc

/-! ### The choice of entries for indirect calls -/

/-- The scan keeps marks and marks the slot behind every call. -/
theorem scan_marks (p : PackedIrProg) : ∀ (n pc : Nat) (bs : BitSet) {out : BitSet}, DirectEntries.scan p n pc bs = some out →
    (∀ i, bs.test i = true → out.test i = true) ∧
    ∀ q, pc ≤ q → q < pc + n → (p.getSlot q).isCall = true → (q + 1) / 8 < bs.bytes.size → out.test (q + 1) = true
  | 0, _, _, _, h => by injection h with h; rw [h]; exact ⟨fun _ h => h, fun q h1 h2 => by omega⟩
  | n + 1, pc, bs, out, h => by
    have cand : ∀ (b : BitSet) (t : Nat) {i : Nat}, b.test i = true → (DirectEntries.markCandidate p b t).test i = true := fun b t i h => by
      unfold DirectEntries.markCandidate; split
      · exact BitSet.test_set_mono _ _ _ h
      · exact h
    have step : ∃ bs', DirectEntries.scan p n (pc + 1) bs' = some out ∧ bs'.bytes.size = bs.bytes.size ∧ (∀ i, bs.test i = true → bs'.test i = true) ∧
        ((p.getSlot pc).isCall = true → (pc + 1) / 8 < bs.bytes.size → bs'.test (pc + 1) = true) := by
      rw [DirectEntries.scan] at h
      split at h
      · refine ⟨_, h, ?_, fun i hi => ?_, fun hc hsz => ?_⟩
        · dsimp only
          split <;> (repeat' split) <;> simp only [BitSet.size_set, DirectEntries.markCandidate_size]
        · dsimp only
          split <;> (repeat' split) <;> first
            | exact hi
            | exact BitSet.test_set_mono _ _ _ hi
            | exact cand _ _ hi
            | exact BitSet.test_set_mono _ _ _ (BitSet.test_set_mono _ _ _ hi)
            | exact BitSet.test_set_mono _ _ _ (cand _ _ hi)
        · revert hc
          generalize p.getSlot pc = op
          intro hc
          cases op <;> first
            | (cases hc; done)
            | (dsimp only; exact BitSet.test_set_self _ _ hsz)
            | (dsimp only; exact BitSet.test_set_self _ _ (by rw [DirectEntries.markCandidate_size]; exact hsz))
      · cases h
    obtain ⟨bs', s1, s2, s3, s4⟩ := step
    obtain ⟨r1, r2⟩ := scan_marks p n (pc + 1) bs' s1
    refine ⟨fun i hi => r1 i (s3 i hi), fun q h1 h2 h3 h4 => ?_⟩
    by_cases e : q = pc
    · subst e; exact r1 _ (s4 h3 h4)
    · exact r2 q (by omega) (by omega) h3 (s2 ▸ h4)

/-- More block starts keep the calls. -/
theorem KeepsCalls.of_more (p : PackedIrProg) (bs : BitSet) (h : ∀ i, p.leaders.test i = true → bs.test i = true) : KeepsCalls { p with leaders := bs } p := by
  refine ⟨rfl, fun _ _ _ => rfl, fun _ T => ?_⟩
  have after : ∀ q, afterB p q = true → afterB { p with leaders := bs } q = true := fun q hq => by
    unfold afterB at hq ⊢
    exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp hq).imp_right (h q))
  refine ⟨fun pc hpc hs => T.walk pc hpc (hs.congr fun _ _ => rfl), fun q hq hc => after _ (T.calls q hq hc), fun pc hpc he i hi => ?_, T.sys⟩
  have hw := T.words pc hpc he i hi
  cases i with
  | callImm t => exact Bool.and_eq_true_iff.mpr ((Bool.and_eq_true_iff.mp hw).imp_right (after _))
  | callReg | callSyscall => exact after _ hw
  | _ => exact hw

theorem splitBlocks_calls (p : PackedIrProg) : KeepsCalls (DirectEntries.splitBlocks.run p) p := .of_more p _ fun _ => DirectEntries.splitSet_mono p _

theorem entrySet_calls (p : PackedIrProg) : KeepsCalls { p with leaders := DirectEntries.entrySet p } p := by
  refine ⟨rfl, fun _ _ _ => rfl, fun _ T => ?_⟩
  have key : DirectEntries.entrySet p = p.leaders ∨ ∃ bs, DirectEntries.scan p p.numSlots 0 (BitSet.empty p.numSlots) = some bs ∧
      DirectEntries.entrySet p = (bs.set 0).set p.entryPc := by
    unfold DirectEntries.entrySet
    split
    · split
      · rename_i bs he
        split
        · exact .inr ⟨bs, he, rfl⟩
        · exact .inl rfl
      · exact .inl rfl
    · exact .inl rfl
  rcases key with h | ⟨bs, hs, h⟩
  · have : { p with leaders := DirectEntries.entrySet p } = p := by rw [h]
    rw [this]; exact T
  have after : ∀ q, q < p.numSlots → (p.getSlot q).isCall = true → afterB ({ p with leaders := DirectEntries.entrySet p }) (q + 1) = true := fun q hq hc => by
    unfold afterB
    by_cases e : q + 1 = p.numSlots
    · dsimp only; rw [decide_eq_true e]; rfl
    · have : ({ p with leaders := DirectEntries.entrySet p }).isLeader (q + 1) = true := by
        show (DirectEntries.entrySet p).test (q + 1) = true
        rw [h]
        refine BitSet.test_set_mono _ _ _ (BitSet.test_set_mono _ _ _ ((scan_marks p _ _ _ hs).2 q (Nat.zero_le _) (by omega) hc ?_))
        show _ < (zeroByteArray _).size
        rw [zeroByteArray_size]; omega
      rw [this, Bool.or_true]
  refine ⟨fun pc hpc hs => T.walk pc hpc (hs.congr fun _ _ => rfl), after, fun pc hpc he i hi => ?_, T.sys⟩
  have hw := T.words pc hpc he i hi
  have ha := DirectEntries.scan_ok p bs _ _ _ hs pc (Nat.zero_le _) (by have : pc < p.numSlots := hpc; omega)
  have hd : DirectEntries.decoded p pc = .ok i := hi
  have he : (p.getSlot pc == .empty) = false := he
  unfold DirectEntries.agrees at ha
  rw [he, hd] at ha
  have ha : p.getSlot pc = IrOpView.ofInsn i := by simpa using ha
  cases i with
  | callImm t =>
    have hw : (decide (t < 2 ^ 32) && afterB p (pc + 1)) = true := hw
    show (decide (t < 2 ^ 32) && afterB _ (pc + 1)) = true
    rw [(Bool.and_eq_true_iff.mp hw).1, Bool.true_and]; exact after pc hpc (by rw [ha]; rfl)
  | callReg | callSyscall => exact after pc hpc (by rw [ha]; rfl)
  | _ => exact hw

theorem directEntries_calls (p : PackedIrProg) : KeepsCalls (DirectEntries.specialize.run p) p :=
  (KeepsCalls.of_more { p with leaders := DirectEntries.entrySet p } (DirectEntries.landingSet p) fun _ => DirectEntries.splitSet_mono p _).trans (entrySet_calls p)

private theorem stackAliasSlotRel_calls {op' op : IrOpView}
    (h : StackAliasFold.StackAliasSlotRel op' op) (hc : op'.isCall = true ∨ op.isCall = true) :
    op' = op := by
  cases h with
  | refl => rfl
  | ldx _ _ _ _ _ | stx _ _ _ _ _ | stImm _ _ _ _ _ =>
    rcases hc with hc | hc <;> cases hc

theorem stackAliasFold_calls (p : PackedIrProg) :
    KeepsCalls (StackAliasFold.stackAliasFoldPass.run p) p :=
  .of_slots (StackAliasFold.stackAliasFoldPass_hdr p) (stackAliasFold_flow p) fun q _ hc =>
    stackAliasSlotRel_calls (StackAliasFold.stackAliasFoldPass_slotRel p q) hc

/-- **The full pipeline keeps the calls and `TextWf`.** -/
theorem optimizePackedFusedFull_calls (p : PackedIrProg) (hwf : PackedIrWf p) : KeepsCalls (optimizePackedFusedFull.run p) p := by
  rw [optimizePackedFusedFull_run_eq]
  have w1 := DirectEntries.specialize.wf p hwf
  have h1 := directEntries_calls p
  generalize DirectEntries.specialize.run p = p1 at w1 h1 ⊢
  have w2 := optimizePackedForwardWin.wf p1 w1
  have h2 := (optimizePackedForwardWin_calls p1).trans h1
  generalize optimizePackedForwardWin.run p1 = p2 at w2 h2 ⊢
  have w3 := chainWindowPass.wf p2 w2
  have h3 := (chainWindowPass_calls p2).trans h2
  generalize chainWindowPass.run p2 = p3 at w3 h3 ⊢
  have w4 := deadDefElimPass.wf p3 w3
  have h4 := (deadDefElimPass_calls p3).trans h3
  generalize deadDefElimPass.run p3 = p4 at w4 h4 ⊢
  exact (macroAndBranchFusionPass_calls p4 w4).trans h4

/-! ## 3. Both pipelines -/

-- The statements below compare programs the optimizer returns. Unfolding a stage would make Lean
-- evaluate it.
attribute [local irreducible] optimizePackedFusedFull macroAndBranchFusionPass deadDefElimPass
  chainWindowPass optimizePackedForwardWin optimizePackedQuick DirectEntries.specialize
  StackAliasFold.stackAliasFoldPass

/-- A pass that keeps the header, the slot-wise contracts and every `callx` keeps `TargetIrWf`. -/
theorem TargetIrWf.of_pass {p' p : PackedIrProg} (h : TargetIrWf p) (hh : SameHeader p' p)
    (hwf : PackedIrWf p') (hop : OperandWf p') (hsh : ∀ q, q < p.numSlots → Shaped p' q)
    (hfr : ∀ q, q < p.numSlots → FrameOpOk p.version p.cfg (p'.getSlot q))
    (hcr : KeepsCalls p' p)
    (hent : (p'.getSlot p'.entryPc == .empty) = (p.getSlot p.entryPc == .empty))
    (hhd : Backend.Reach.HeadsWf p → Backend.Reach.HeadsWf p') : TargetIrWf p' := by
  obtain ⟨hv, hc, hn, hr⟩ := hh
  exact {
    toPackedIrWf := hwf
    operands := hop
    tails := fun q hq => (hsh q (hn ▸ hq)).1
    fits := fun q hq => (hsh q (hn ▸ hq)).2
    frames := fun q hq => by rw [hv, hc]; exact hfr q (hn ▸ hq)
    rawOps := fun hx => by rw [hv, hn, hr]; exact h.rawOps (hcr.callx.mp hx)
    text := fun hx => hcr.text (hcr.callx.mp hx) (h.text (hcr.callx.mp hx))
    heads := fun he => hhd (h.heads (hent ▸ he))
    slots_lt := hn ▸ h.slots_lt
    noGaps := by rw [hc]; exact h.noGaps
    callDepth_pos := hc ▸ h.callDepth_pos
    callDepth_lt := hc ▸ h.callDepth_lt
    frameSize_lt := hc ▸ h.frameSize_lt }

/-- With fixed frames, unchecked frame accesses are safe in every program a backend compiles. -/
theorem TargetIrWf.frameSafe {p : PackedIrProg} (h : TargetIrWf p) (hv : p.version.manualStackFrameBump = false) : FrameSafe p :=
  ⟨hv, h.operands, h.frames, h.rawOps⟩

/-- The quick pipeline preserves `TargetIrWf` of a program with nothing fused. -/
theorem optimizePackedQuick_targetIrWf (p : PackedIrProg) (h : TargetIrWf p) (hn : Fresh p) :
    TargetIrWf (optimizePackedQuick.run p) :=
  h.of_pass (.of_hdr (optimizePackedQuick_hdr p)) (optimizePackedQuick.wf p h.toPackedIrWf)
    (optimizePackedQuick_operandWf p h.operands) (optimizePackedQuick_shape p hn)
    (fun q hq => optimizePackedQuick_frameOps p q (h.frames q hq))
    (optimizePackedQuick_calls p)
    (by rw [optimizePackedQuick.entryPc_eq]; exact optimizePackedQuick_empty p _ h.entryLt)
    (optimizePackedQuick_heads p h.toPackedIrWf)

theorem splitBlocks_targetIrWf (p : PackedIrProg) (h : TargetIrWf p) : TargetIrWf (DirectEntries.splitBlocks.run p) :=
  h.of_pass ⟨rfl, rfl, rfl, rfl⟩ (DirectEntries.splitBlocks.wf p h.toPackedIrWf) (fun q hq => h.operands q hq)
    (fun q hq => ⟨h.tails q hq, h.fits q hq⟩) h.frames (splitBlocks_calls p) rfl (splitBlocks_heads p h.toPackedIrWf)

/-- The full pipeline preserves `TargetIrWf` of a program with nothing fused. -/
theorem optimizePackedFusedFull_targetIrWf (p : PackedIrProg) (h : TargetIrWf p) (hn : Fresh p) :
    TargetIrWf (optimizePackedFusedFull.run p) :=
  h.of_pass (optimizePackedFusedFull_header p) (optimizePackedFusedFull.wf p h.toPackedIrWf)
    (optimizePackedFusedFull_operandWf p h.operands) (fun q _ => optimizePackedFusedFull_shape p h.toPackedIrWf hn q)
    (fun q hq => optimizePackedFusedFull_frameOps p q hq (h.frames q hq))
    (optimizePackedFusedFull_calls p h.toPackedIrWf)
    (by rw [optimizePackedFusedFull.entryPc_eq]; exact optimizePackedFusedFull_empty p h.toPackedIrWf h.entryLt)
    (optimizePackedFusedFull_heads p h.toPackedIrWf h.numSlots_lt)

/-- **What a host can choose is `TargetIrWf`**, for a program with nothing fused. -/
theorem optPreset_targetIrWf (o : OptPreset) (p : PackedIrProg) (h : TargetIrWf p) (hn : Fresh p) : TargetIrWf (o.pass.run p) := by
  cases o with
  | full => exact optimizePackedFusedFull_targetIrWf p h hn
  | quick => exact optimizePackedQuick_targetIrWf _ (splitBlocks_targetIrWf p h) fun q hq => hn q hq

/-- Either pipeline keeps the header. -/
theorem OptPreset.header (o : OptPreset) (p : PackedIrProg) : SameHeader (o.pass.run p) p ∧ (o.pass.run p).entryPc = p.entryPc := by
  refine ⟨?_, o.pass.entryPc_eq p⟩
  cases o with
  | full => exact optimizePackedFusedFull_header p
  | quick =>
    have hh := SameHeader.of_hdr (optimizePackedQuick_hdr (DirectEntries.splitBlocks.run p))
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2⟩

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
    tails := (fresh_lifted prog text).tails
    fits := fun q hq => (fresh_lifted prog text q hq).2
    frames := fun q hq => liftVerifiedProgramWithRaw_frameOps prog text q hq
    rawOps := fun _ q insn hq hd => by
      change decodeAtWithMode prog.version text q prog.version.staticSyscalls = .ok insn at hd
      change (IrOpView.ofInsn insn).operandOk prog.version prog.numSlots q = true
      have hq' : q < prog.numSlots := hq
      rw [hv] at hd
      rw [hv, hn]
      exact hraw q insn (hn ▸ hq') hd
    text := fun _ => verifyProgramWithConfig_textWf h hsz
    heads := fun he => verifyProgramWithConfig_heads ver text entryPc cfg prog h fun e => by
      have he : ((liftVerifiedProgramWithRaw prog text).getSlot prog.entryPc == .empty) = false := he
      rw [e] at he; cases he
    slots_lt := by show prog.numSlots < _; rw [hn]; exact hsz
    noGaps := by show prog.cfg.enableStackFrameGaps = _; rw [hc]; exact hcfg.noGaps
    callDepth_pos := by show 0 < prog.cfg.maxCallDepth; rw [hc]; exact hcfg.callDepth_pos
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
    tails := (fresh_lifted prog text).tails
    fits := fun q hq => (fresh_lifted prog text q hq).2
    frames := fun q hq => liftVerifiedProgramWithRaw_frameOps prog text q hq
    rawOps := fun _ q insn hq hd => by
      change decodeAtWithMode prog.version text q prog.version.staticSyscalls = .ok insn at hd
      change (IrOpView.ofInsn insn).operandOk prog.version prog.numSlots q = true
      have hq' : q < prog.numSlots := hq
      rw [hv] at hd
      rw [hv, hn]
      exact hraw q insn (hn ▸ hq') hd
    text := fun _ => verifyProgram_textWf h hsz
    heads := fun _ => verifyProgram_heads ver text entryPc prog h
    slots_lt := by show prog.numSlots < _; rw [hn]; exact hsz
    noGaps := by show prog.cfg.enableStackFrameGaps = _; rw [hc]; exact hcfg.noGaps
    callDepth_pos := by show 0 < prog.cfg.maxCallDepth; rw [hc]; exact hcfg.callDepth_pos
    callDepth_lt := by show prog.cfg.maxCallDepth < _; rw [hc]; exact hcfg.callDepth_lt
    frameSize_lt := by show prog.cfg.stackFrameSize < _; rw [hc]; exact hcfg.frameSize_lt }

#trjitt_verify_axioms optimizePackedQuick_calls
#trjitt_verify_axioms optimizePackedFusedFull_calls
#trjitt_verify_axioms optPreset_targetIrWf
#trjitt_verify_axioms verifyProgramWithConfig_targetIrWf
#trjitt_verify_axioms verifyProgram_targetIrWf

end Trjitt.Ir
