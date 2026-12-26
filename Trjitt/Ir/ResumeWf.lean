-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.SlotSpecFast
import Trjitt.Ir.TargetIrWfPasses

/-!
# A program entered behind a prefix is one the backends compile correctly

`SlotSpecFast.pruneResumeBase P pc` is the program a host runs behind a skipped prefix: `P` entered at `pc`, with the slots nobody
reaches from there overwritten. Here it is `TargetIrWf` and `Fresh` whenever `P` is, so both pipelines and both backends take it.
-/

namespace Trjitt.Ir.SlotSpecFast

open Trjitt.Sbpf Trjitt.Backend.Reach
open Trjitt.Ir.SlotSpec Trjitt.Ir.SlotSpecialize

/-- Entered elsewhere. -/
theorem resumeBase_targetIrWf {P : PackedIrProg} (h : TargetIrWf P) (F : HeadsWf P)
    (hag : ∀ i, i < P.numSlots → DirectEntries.agrees P i = true) {pc : Nat} (hpc : pc < P.numSlots) :
    TargetIrWf (resumeBase P pc) := by
  have hb := F.bits
  have K : KeepsCalls { P with leaders := P.leaders.set pc } P := .of_more P (P.leaders.set pc) fun _ => BitSet.test_set_mono P.leaders pc _
  have hself : (resumeBase P pc).isLeader pc = true := BitSet.test_set_self P.leaders pc (by omega)
  exact {
    slotsSize := h.slotsSize
    rawSize := h.rawSize
    entryLt := hpc
    entryLead := hself
    operands := h.operands
    tails := h.tails
    fits := h.fits
    frames := h.frames
    rawOps := h.rawOps
    text := fun hx =>
      have T := K.text hx (h.text hx)
      ⟨fun q hq hs => T.walk q hq (hs.congr fun _ _ => rfl), T.calls, T.words, T.sys⟩
    heads := fun he => .of_edges (by show _ ≤ (P.leaders.set pc).bytes.size; rw [BitSet.size_set]; exact hb)
      (fun _ => (strides_of_agrees hag pc hpc (ne_empty.mp he)).congr fun _ _ => rfl)
      (fun i hi hl => by
        rcases test_set_cases (hl : (P.leaders.set pc).test i = true) with rfl | hl
        · exact (strides_of_agrees hag i hpc (ne_empty.mp he)).congr fun _ _ => rfl
        · exact (F.leader hi hl).congr fun _ _ => rfl)
      (fun q i hq hlt ht hm hi => (F.lands (hq.congr fun _ _ => rfl) hlt ht hm hi).congr fun _ _ => rfl)
    slots_lt := h.slots_lt
    noGaps := h.noGaps
    callDepth_pos := h.callDepth_pos
    callDepth_lt := h.callDepth_lt
    frameSize_lt := h.frameSize_lt }

theorem plain_fresh {op : IrOpView} (h : isPlainNoCallxOp op = true) : op.readsTail = false ∧ op.fits = true := by
  cases op <;> first | exact ⟨rfl, rfl⟩ | cases h

theorem plain_not_callx {op : IrOpView} (h : isPlainNoCallxOp op = true) (r : Reg) : op ≠ .callReg r := by
  rintro rfl; cases h

theorem plain_frameOk {op : IrOpView} (h : isPlainNoCallxOp op = true) (ver : Version) (cfg : AgaveConfig) : FrameOpOk ver cfg op := by
  cases op <;> first | trivial | cases h

/-- What the two certificates say of a slot of the pruned program. -/
theorem pruned_slot {B : PackedIrProg} {ns : ByteArray} {L S : BitSet} (hc : certifyResumePrune B ns L S = true)
    (hs : certifyShape B ns L S = true) {pc : Nat} (hpc : pc < B.numSlots) :
    ((({ B with slots := ns, leaders := L } : PackedIrProg).getSlot pc = B.getSlot pc ∧ isPlainNoCallxOp (B.getSlot pc) = true) ∨
      (({ B with slots := ns, leaders := L } : PackedIrProg).getSlot pc = .exit ∧ (B.getSlot pc).slotStride = 1 ∧ B.getSlot pc ≠ .empty)) ∧
    (L.test pc = true → B.isLeader pc = true) := by
  simp only [certifyResumePrune, Bool.and_eq_true] at hc
  simp only [certifyShape, Bool.and_eq_true] at hs
  have h1 := allBelow_spec _ _ hc.2 pc hpc
  have h2 := allBelow_spec _ _ hs.2 pc hpc
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h1 h2
  refine ⟨?_, fun hl => h2.1.resolve_left (by rw [hl]; exact Bool.noConfusion)⟩
  rcases h2.2 with (hS | ⟨⟨e, k⟩, ne⟩) | ⟨e, p⟩
  · obtain ⟨⟨e, p⟩, -⟩ := h1.resolve_left (by rw [hS]; exact Bool.noConfusion)
    exact .inl ⟨getSlot_eq_of_raw _ _ pc e, p⟩
  · refine .inr ⟨?_, k, ne_empty.mp ne⟩
    unfold PackedIrProg.getSlot
    rw [e]
    decide
  · exact .inl ⟨getSlot_eq_of_raw _ _ pc e, p⟩

/-- **The program behind a prefix is one the backends must compile correctly**, and nothing in it is fused. -/
theorem pruneResumeBase_targetIrWf {P : PackedIrProg} (h : TargetIrWf P) (hf : Fresh P) (F : HeadsWf P)
    (hag : ∀ i, i < P.numSlots → DirectEntries.agrees P i = true) {pc : Nat} (hpc : pc < P.numSlots) :
    TargetIrWf (pruneResumeBase P pc) ∧ Fresh (pruneResumeBase P pc) := by
  have hB := resumeBase_targetIrWf h F hag hpc
  have wf := pruneResumeBase_wf P pc hB.toPackedIrWf
  have fB : Fresh (resumeBase P pc) := hf
  rcases pruneResumeBase_cases P pc with e | ⟨ns, L, S, hc, hs, e⟩
  · rw [e]; exact ⟨hB, fB⟩
  rw [e] at wf ⊢
  clear e
  generalize resumeBase P pc = B at *
  have slot := fun q hq => (pruned_slot hc hs (pc := q) hq).1
  have plain : ∀ q, q < B.numSlots → isPlainNoCallxOp (({ B with slots := ns, leaders := L } : PackedIrProg).getSlot q) = true := fun q hq => by
    rcases slot q hq with ⟨e, p⟩ | ⟨e, -⟩ <;> rw [e]
    · exact p
    · rfl
  have stride : ∀ q, q < B.numSlots → (({ B with slots := ns, leaders := L } : PackedIrProg).getSlot q).slotStride = (B.getSlot q).slotStride := fun q hq => by
    rcases slot q hq with ⟨e, -⟩ | ⟨e, k, -⟩ <;> rw [e]
    rw [k]; rfl
  have empty : ∀ q, q < B.numSlots → (({ B with slots := ns, leaders := L } : PackedIrProg).getSlot q == .empty) = (B.getSlot q == .empty) := fun q hq => by
    rcases slot q hq with ⟨e, -⟩ | ⟨e, -, ne⟩ <;> rw [e]
    rw [ne_empty.mpr ne]; rfl
  have noCallx : ¬ HasCallx ({ B with slots := ns, leaders := L } : PackedIrProg) := fun ⟨q, r, hq, e⟩ => plain_not_callx (plain q hq) r e
  refine ⟨?_, fun q hq => plain_fresh (plain q hq)⟩
  exact {
    toPackedIrWf := wf
    operands := fun q hq => by
      rcases slot q hq with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · exact hB.operands q hq
      · rfl
    tails := fun q hq => .of_not (plain_fresh (plain q hq)).1
    fits := fun q hq => (plain_fresh (plain q hq)).2
    frames := fun q hq => plain_frameOk (plain q hq) _ _
    rawOps := fun hx => absurd hx noCallx
    text := fun hx => absurd hx noCallx
    heads := fun he => by
      have F := hB.heads (by rw [← empty _ hB.entryLt]; exact he)
      have up : ∀ {i}, i < B.numSlots → Strides B 0 i → Strides ({ B with slots := ns, leaders := L } : PackedIrProg) 0 i := fun hi k =>
        k.congr fun j hj => stride j (by omega)
      refine .of_edges ?_ (fun hn => up hn (F.entry hn)) (fun i hi hl => up hi (F.leader hi ((pruned_slot hc hs hi).2 hl))) fun q i hq hlt ht hm hi => ?_
      · simp only [certifyShape, Bool.and_eq_true, decide_eq_true_eq] at hs
        exact hs.1
      · rcases slot q hlt with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at ht hm
        · have hq' : q < B.numSlots := hlt
          exact up hi (F.lands (hq.congr fun j hj => (stride j (by omega)).symm) hlt ht (mem_starts_congr empty hi hm) hi)
        · cases hm
    slots_lt := hB.slots_lt
    noGaps := hB.noGaps
    callDepth_pos := hB.callDepth_pos
    callDepth_lt := hB.callDepth_lt
    frameSize_lt := hB.frameSize_lt }

#trjitt_verify_axioms resumeBase_targetIrWf
#trjitt_verify_axioms pruneResumeBase_targetIrWf

end Trjitt.Ir.SlotSpecFast
