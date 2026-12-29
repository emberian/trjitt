-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatParts

/-!
# Each stage of the flat optimizer keeps what the back ends ask for

`Kept p' p`: the runs agree, and `TargetIrWf` with `Fresh` goes from `p` to `p'`. One lemma for each stage but the last.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf
open Trjitt.Ir.DeadStoreAndCopyDce (deadAt pureDefDst)
open Trjitt.Ir.FusedPipeline (ForwardSlotRel FusedFrameWinSlotRel)

/-- `p'` may stand for `p` in front of a back end. -/
structure Kept (p' p : PackedIrProg) : Prop where
  hdr   : SameHeader p' p
  entry : p'.entryPc = p.entryPc
  wf    : PackedIrWf p → PackedIrWf p'
  opWf  : OperandWf p → OperandWf p'
  ir    : TargetIrWf p → Fresh p → TargetIrWf p' ∧ Fresh p'
  sound : ∀ (sys : SyscallHandler), SyscallPcWf sys → ∀ (fuel : Nat) (vm : VmState), EntryState p vm →
    OutcomeObsEq (packedSemantics.runFuel p' sys fuel vm) (packedSemantics.runFuel p sys fuel vm)

theorem Kept.trans {a b c : PackedIrProg} (h : Kept a b) (k : Kept b c) : Kept a c where
  hdr := h.hdr.trans k.hdr
  entry := h.entry.trans k.entry
  wf w := h.wf (k.wf w)
  opWf w := h.opWf (k.opWf w)
  ir t f := let ⟨t', f'⟩ := k.ir t f; h.ir t' f'
  sound sys hs fuel vm he := (h.sound sys hs fuel vm (he.transport k.entry)).trans (k.sound sys hs fuel vm he)

/-- What a rewrite of single slots has to keep of each. -/
structure SlotKept (ver : Version) (cfg : AgaveConfig) (n q : Nat) (op' op : IrOpView) : Prop where
  operand : op.operandOk ver n q = true → op'.operandOk ver n q = true
  fresh   : op.readsTail = false ∧ op.fits = true → op'.readsTail = false ∧ op'.fits = true
  frame   : FrameOpOk ver cfg op → FrameOpOk ver cfg op'
  call    : op'.isCall = true ∨ op.isCall = true → op' = op
  flow    : FlowSub op' op
  empty   : (op' == .empty) = (op == .empty)

theorem Kept.of_slots {p' p : PackedIrProg} (hh : ProgHeaderEq p' p) (hs : ∀ q < p.numSlots, SlotKept p.version p.cfg p.numSlots q (p'.getSlot q) (p.getSlot q))
    (sound : ∀ (sys : SyscallHandler), SyscallPcWf sys → ∀ (fuel : Nat) (vm : VmState), EntryState p vm →
      OutcomeObsEq (packedSemantics.runFuel p' sys fuel vm) (packedSemantics.runFuel p sys fuel vm)) : Kept p' p where
  hdr := .of_hdr hh
  entry := hh.entryPc_eq
  wf := hh.wf
  opWf w := OperandWf.of_slots hh.version_eq hh.numSlots_eq (fun q hq => (hs q hq).operand) w
  ir t f := by
    have f' : Fresh p' := fun q hq => (hs q (hh.numSlots_eq ▸ hq)).fresh (f q (hh.numSlots_eq ▸ hq))
    refine ⟨t.of_pass (.of_hdr hh) (hh.wf t.toPackedIrWf) (OperandWf.of_slots hh.version_eq hh.numSlots_eq (fun q hq => (hs q hq).operand) t.operands)
      (fun q hq => ?_) (fun q hq => (hs q hq).frame (t.frames q hq)) (.of_slots hh (fun q hq => (hs q hq).flow) fun q hq => (hs q hq).call)
      (by rw [hh.entryPc_eq]; exact (hs _ t.entryLt).empty) fun F => F.of_hdr t.toPackedIrWf hh fun q hq => (hs q hq).flow, f'⟩
    have hq' : q < p'.numSlots := hh.numSlots_eq.symm ▸ hq
    exact ⟨.of_not (f' q hq').1, (f' q hq').2⟩
  sound := sound

theorem withSlots_hdr (p : PackedIrProg) {s : ByteArray} (h : s.size = p.slots.size) : ProgHeaderEq (withSlots p s) p := ⟨rfl, rfl, rfl, rfl, rfl, rfl, h⟩

theorem Forwarded.kept {p : PackedIrProg} {s : ByteArray} (h : Forwarded p s) : Kept (withSlots p s) p :=
  .of_slots (withSlots_hdr p h.size) (fun q hq => by
    obtain ⟨mid, h1, h2⟩ := h.slots q hq
    exact {
      operand := fun ok => fusedFrameWinSlotRel_operandOk h1 _ _ _ (forwardSlotRel_operandOk h2 _ _ _ ok)
      fresh := fun f => fusedFrameWinSlotRel_fresh h1 (forwardSlotRel_fresh h2 f)
      frame := fun _ => h.frames q hq
      call := fun hc => by
        have e1 : (withSlots p s).getSlot q = mid := by
          rcases hc with hc | hc
          · exact fusedFrameWinSlotRel_calls h1 (.inl hc)
          · exact fusedFrameWinSlotRel_calls h1 (.inr (by rw [forwardSlotRel_calls h2 (.inr hc)]; exact hc))
        exact e1.trans (forwardSlotRel_calls h2 (hc.imp_left fun h => e1 ▸ h))
      flow := (fusedFrameWinSlotRel_flow h1).trans (forwardSlotRel_flow h2)
      empty := ((fusedFrameWinSlotRel_flow h1).trans (forwardSlotRel_flow h2)).empty }) h.sound

theorem Chained.kept {p : PackedIrProg} {s : ByteArray} (h : Chained p s) : Kept (withSlots p s) p :=
  .of_slots h.rel.hdr (fun q _ => {
      operand := fun ok => winReindexSlotRel_operandOk (h.rel.slotRel q) _ _ _ ok
      fresh := fun f => winReindexSlotRel_fresh (h.rel.slotRel q) f
      frame := fun f => by
        rcases h.rel.slotRel q with e | ⟨_, _, _, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, _, _, e⟩ <;> rw [e] <;> first | exact f | trivial
      call := winReindexSlotRel_calls (h.rel.slotRel q)
      flow := winReindexSlotRel_flow (h.rel.slotRel q)
      empty := (winReindexSlotRel_flow (h.rel.slotRel q)).empty }) fun sys _ fuel vm _ => winReindexRel_sound h.rel sys fuel vm

theorem nop_flow {op : IrOpView} (h : (pureDefDst op).toNat < 10) : FlowSub (.nop 1) op := by
  cases op <;> first | exact ⟨rfl, rfl, fun h => by cases h⟩ | simp [pureDefDst] at h

theorem Buried.kept {p : PackedIrProg} {L s : ByteArray} (h : Buried p L s) : Kept (withSlots p s) p :=
  .of_slots (withSlots_hdr p h.size) (fun q hq => by
    rcases h.slots q hq with e | ⟨hd, e⟩
    rotate_left
    · have hd : (pureDefDst (p.getSlot q)).toNat < 10 := by
        unfold deadAt at hd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1
      have hf := nop_flow hd
      rw [e]
      exact { operand := fun _ => rfl, fresh := fun _ => ⟨rfl, rfl⟩, frame := fun _ => trivial, flow := hf, empty := hf.empty
              call := fun hc => by
                rcases hc with hc | hc
                · cases hc
                · generalize p.getSlot q = op at hd hc; cases op with
                  | callImm | callSyscall | callReg => exact absurd hd (by simp [pureDefDst])
                  | _ => cases hc }
    · rw [e]; exact ⟨id, id, id, fun _ => rfl, .refl _, rfl⟩) h.sound

theorem Fused.kept {p : PackedIrProg} {L s lead : ByteArray} (h : Fused p L s lead) (hq : ∀ q < p.numSlots, FreshOp (p.getSlot q)) :
    SameHeader { p with slots := s, leaders := ⟨p.numSlots, lead⟩ } p ∧ (TargetIrWf p → TargetIrWf { p with slots := s, leaders := ⟨p.numSlots, lead⟩ }) :=
  ⟨h.header, fun t => t.of_pass h.header (h.wf t.toPackedIrWf) (h.opWf t.operands) (h.shape hq) (fun q hq => h.frames q hq (t.frames q hq)) h.calls (h.empty _) h.heads⟩

/-! ## The public entries of a program whose slots are its text's -/

open Trjitt.Backend.Reach (Strides HeadsWf)

/-- Other leaders for a program whose slots are its text's: any are sound, and a back end can take them if they start operations and stand behind every call. -/
theorem lead_kept (p : PackedIrProg) (l : ByteArray) (ha : ∀ q < p.numSlots, DirectEntries.agrees p q = true) (hs : (p.numSlots + 7) / 8 ≤ l.size)
    (he : (withLead p l).isLeader p.entryPc = true)
    (hb : HasCallx p → ∀ q, q + 1 < p.numSlots → (p.getSlot q).isCall = true → (withLead p l).isLeader (q + 1) = true)
    (hh : HeadsWf p → ∀ q < p.numSlots, (withLead p l).isLeader q = true → Strides p 0 q) : Kept (withLead p l) p := by
  have wf : PackedIrWf p → PackedIrWf (withLead p l) := fun w => ⟨w.slotsSize, w.rawSize, w.entryLt, he⟩
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, wf, fun w q hq => w q hq, fun t f => ⟨?_, f⟩, fun sys _ fuel vm _ => DirectEntries.run_eq p sys _ ha fuel vm⟩
  refine t.of_pass ⟨rfl, rfl, rfl, rfl⟩ (wf t.toPackedIrWf) (fun q hq => t.operands q hq) (fun q hq => ⟨t.tails q hq, t.fits q hq⟩) t.frames ⟨rfl, fun _ _ _ => rfl, fun hx T => ?_⟩ rfl
    fun F => F.of_slots (p' := withLead p l) t.toPackedIrWf rfl rfl hs (hh F) fun q _ => .refl _
  have after : ∀ q, q < p.numSlots → (p.getSlot q).isCall = true → afterB (withLead p l) (q + 1) = true := fun q hq hc => by
    unfold afterB
    by_cases e : q + 1 = p.numSlots
    · dsimp only; rw [decide_eq_true e]; rfl
    · rw [hb hx q (by omega) hc, Bool.or_true]
  refine ⟨fun pc hpc hs => T.walk pc hpc (hs.congr fun _ _ => rfl), after, fun pc hpc he i hi => ?_, T.sys⟩
  have hw := T.words pc hpc he i hi
  have ha := ha pc hpc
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

end Trjitt.Ir.FlatOptimizer
