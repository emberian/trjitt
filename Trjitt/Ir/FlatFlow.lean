-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatStages

/-!
# What the stages leave as it is: branches, calls, second halves

`SameFlow op' op`: control goes the same ways out of both, and one is a call, a branch or an exit exactly when the other is. So the table of blocks of one program is one of the other.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Ir.DeadStoreAndCopyDce (deadAt pureDefDst)
open Trjitt.Ir.FusedPipeline (ForwardSlotRel FusedFrameWinSlotRel hasFlowEdgeOp)

/-! ## The tag of an operation -/

/-- The first byte of an operation's code. -/
def tagNo : IrOpView → UInt8
  | .empty => 0 | .alu64Imm .. => 1 | .alu64Reg .. => 2 | .alu32Imm .. => 3 | .alu32Reg .. => 4 | .endian .. => 5 | .lddw .. => 6 | .ldx .. => 7 | .stx .. => 8 | .stImm .. => 9
  | .ja .. => 10 | .jcc64Imm .. => 11 | .jcc64Reg .. => 12 | .jcc32Imm .. => 13 | .jcc32Reg .. => 14 | .callImm .. => 15 | .callSyscall .. => 16 | .callReg .. => 17 | .exit => 18
  | .nop .. => 19 | .frameBump .. => 20 | .fastFrameLoad .. => 21 | .fastFrameStoreReg .. => 22 | .fastFrameStoreImm .. => 23 | .checkedWindow .. => 24 | .fastWinLoad .. => 25
  | .fastWinStoreReg .. => 26 | .fastWinStoreImm .. => 27 | .fusedCmpBranch .. => 28 | .macroOp .. => 29

theorem tagOf_byte0 (lo : UInt64) : tagOf lo = (IrOpView.byte0 lo).toUInt32 := by
  unfold tagOf IrOpView.byte0
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, UInt64.toNat_toUInt32, UInt8.toNat_toUInt32, UInt64.toNat_toUInt8]
  show (lo.toNat % 2 ^ 32) &&& 255 = lo.toNat % 2 ^ 8
  rw [Nat.and_two_pow_sub_one_eq_mod (lo.toNat % 2 ^ 32) 8]; omega

theorem tag_code (op : IrOpView) : tagOf op.encodeSlot.1 = (tagNo op).toUInt32 := by
  rw [tagOf_byte0]
  cases op <;> first | rfl | (simp only [IrOpView.encodeSlot, IrOpView.byte0_packLo]; rfl)

theorem PlainAt.tag {p : PackedIrProg} {q : Nat} (h : PlainAt p q) : tagOf (p.getSlotRaw q).1 = (tagNo (p.getSlot q)).toUInt32 := by
  rw [← h.code]; exact tag_code _

theorem Plain.fresh {p : PackedIrProg} (h : Plain 19 p) (t : TargetIrWf p) : Fresh p := fun q hq => by
  refine ⟨?_, t.fits q hq⟩
  have ht := h.tags q hq
  rw [(h.at_ q hq).tag] at ht
  generalize p.getSlot q = op at ht
  cases op <;> first | rfl | exact absurd ht (by simp only [tagNo]; decide)

/-! ## Same ways out -/

structure SameFlow (op' op : IrOpView) : Prop where
  edges : ∀ q t, hasFlowEdgeOp op' q t ↔ hasFlowEdgeOp op q t
  term  : op'.isBlockTerminator = op.isBlockTerminator
  empty : op' = .empty ↔ op = .empty
  /-- Tags of branches, calls and exits. -/
  kind  : ∀ k : UInt8, 10 ≤ k → k ≤ 18 → (tagNo op' = k ↔ tagNo op = k)
  call  : op'.isCall = true ∨ op.isCall = true → op' = op
  wide  : ∀ d v, op' = .lddw d v ↔ op = .lddw d v
  top   : tagNo op ≤ 27 → tagNo op' ≤ 27
  /-- No window is opened. -/
  win   : tagNo op ≠ 24 → tagNo op' ≠ 24

theorem SameFlow.refl (op : IrOpView) : SameFlow op op := ⟨fun _ _ => .rfl, rfl, .rfl, fun _ _ _ => .rfl, fun _ => rfl, fun _ _ => .rfl, id, id⟩
theorem SameFlow.trans {a b c : IrOpView} (h : SameFlow a b) (k : SameFlow b c) : SameFlow a c where
  edges q t := (h.edges q t).trans (k.edges q t)
  term := h.term.trans k.term
  empty := h.empty.trans k.empty
  kind i h1 h2 := (h.kind i h1 h2).trans (k.kind i h1 h2)
  call hc := by
    rcases hc with hc | hc
    · have e := h.call (.inl hc); exact e.trans (k.call (.inl (e ▸ hc)))
    · have e := k.call (.inr hc); exact (h.call (.inr (by rw [e]; exact hc))).trans e
  wide d v := (h.wide d v).trans (k.wide d v)
  top t := h.top (k.top t)
  win t := h.win (k.win t)

/-- Two operations that go on to the next slot. -/
theorem sameFlow_next {a b : IrOpView} (ha : ∀ q t, hasFlowEdgeOp a q t ↔ t = q + 1) (hb : ∀ q t, hasFlowEdgeOp b q t ↔ t = q + 1)
    (h : a.isBlockTerminator = false ∧ b.isBlockTerminator = false ∧ a.isCall = false ∧ b.isCall = false)
    (ta : (tagNo a < 10 ∨ 18 < tagNo a) ∧ tagNo a ≠ 0 ∧ tagNo a ≤ 27 ∧ tagNo a ≠ 24) (tb : (tagNo b < 10 ∨ 18 < tagNo b) ∧ tagNo b ≠ 0) : SameFlow a b where
  edges q t := (ha q t).trans (hb q t).symm
  term := h.1.trans h.2.1.symm
  empty := ⟨fun e => absurd (by rw [e]; rfl) ta.2.1, fun e => absurd (by rw [e]; rfl) tb.2⟩
  kind k h1 h2 := by
    have no : ∀ x : UInt8, (x < 10 ∨ 18 < x) → x ≠ k := fun x hx e => by
      subst e; rw [UInt8.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt] at hx; rw [UInt8.le_iff_toNat_le] at h1 h2
      have : (10 : UInt8).toNat = 10 := rfl
      have : (18 : UInt8).toNat = 18 := rfl
      omega
    exact ⟨fun e => absurd e (no _ ta.1), fun e => absurd e (no _ tb.1)⟩
  call hc := by rw [h.2.2.1, h.2.2.2] at hc; rcases hc with h | h <;> cases h
  wide d v := ⟨fun e => absurd ((ha 0 2).mp (by rw [e]; rfl)) (by decide), fun e => absurd ((hb 0 2).mp (by rw [e]; rfl)) (by decide)⟩
  top _ := ta.2.2.1
  win _ := ta.2.2.2

local macro "next_ops" : tactic =>
  `(tactic| exact sameFlow_next (fun _ _ => .rfl) (fun _ _ => .rfl) ⟨rfl, rfl, rfl, rfl⟩ ⟨by simp only [tagNo]; decide, by simp only [tagNo]; decide, by simp only [tagNo]; decide, by simp only [tagNo]; decide⟩
    ⟨by simp only [tagNo]; decide, by simp only [tagNo]; decide⟩)

theorem sameFlow_jcc {a b : IrOpView} (he : ∀ q t, hasFlowEdgeOp a q t ↔ hasFlowEdgeOp b q t) (ht : a.isBlockTerminator = b.isBlockTerminator) (hn : tagNo a = tagNo b)
    (h0 : tagNo a ≠ 0) (hw : tagNo a ≠ 6) (hc : a.isCall = false ∧ b.isCall = false) : SameFlow a b where
  edges := he
  term := ht
  empty := ⟨fun e => absurd (by rw [e]; rfl) h0, fun e => absurd (by rw [hn, e]; rfl) h0⟩
  kind k _ _ := by rw [hn]
  call h := by rw [hc.1, hc.2] at h; rcases h with h | h <;> cases h
  wide d v := ⟨fun e => by rw [e] at hw; exact absurd rfl hw, fun e => by rw [hn, e] at hw; exact absurd rfl hw⟩
  top := by rw [hn]; exact id
  win := by rw [hn]; exact id

theorem forward_flow {op' op : IrOpView} (h : ForwardSlotRel op' op) : SameFlow op' op := by
  obtain ⟨a, b, c, h1, h2, h3, h4⟩ := h
  refine .trans (b := c) ?_ (.trans (b := b) ?_ (.trans (b := a) ?_ ?_))
  · cases h4 <;> first | exact .refl _ | next_ops
  · cases h3 <;> first | exact .refl _ | next_ops
  · cases h2 <;> first | exact .refl _ | next_ops
  · cases h1 <;> first | exact .refl _ | next_ops | exact sameFlow_jcc (fun _ _ => .rfl) rfl rfl (by simp only [tagNo]; decide) (by simp only [tagNo]; decide) ⟨rfl, rfl⟩

theorem lowered_flow {op' op : IrOpView} (h : FusedFrameWinSlotRel op' op) : SameFlow op' op := by
  rcases h with rfl | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ <;> first | exact .refl _ | next_ops

theorem reindex_flow {op' op : IrOpView} (h : WinReindexSlotRel op' op) : SameFlow op' op := by
  rcases h with rfl | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ <;> first | exact .refl _ | next_ops

theorem dead_flow {op : IrOpView} (h : (pureDefDst op).toNat < 10) : SameFlow (.nop 1) op := by
  cases op with
  | alu64Imm | alu64Reg | alu32Imm | alu32Reg | endian => next_ops
  | _ => exact absurd h (by simp [pureDefDst])

/-! ## Two programs with the same ways out -/

/-- `p'` has the header of `p`, and slot by slot the same ways out. -/
structure FlowEq (p' p : PackedIrProg) : Prop where
  hdr : ProgHeaderEq p' p
  at_ : ∀ q, SameFlow (p'.getSlot q) (p.getSlot q)

theorem slot_out {p : PackedIrProg} (h : p.slots.size = 16 * p.numSlots) {q : Nat} (hq : p.numSlots ≤ q) : p.getSlot q = .empty := by
  unfold PackedIrProg.getSlot PackedIrProg.getSlotRaw
  rw [ite_eq_right (by omega)]; rfl

theorem FlowEq.of {p' p : PackedIrProg} (h : ProgHeaderEq p' p) (hs : p.slots.size = 16 * p.numSlots) (ha : ∀ q < p.numSlots, SameFlow (p'.getSlot q) (p.getSlot q)) : FlowEq p' p :=
  ⟨h, fun q => if hq : q < p.numSlots then ha q hq else by
    rw [slot_out hs (by omega), slot_out (by rw [h.slotsSz_eq, hs, h.numSlots_eq]) (by rw [h.numSlots_eq]; omega)]; exact .refl _⟩

theorem FlowEq.trans {a b c : PackedIrProg} (h : FlowEq a b) (k : FlowEq b c) : FlowEq a c :=
  ⟨⟨h.hdr.version_eq.trans k.hdr.version_eq, h.hdr.cfg_eq.trans k.hdr.cfg_eq, h.hdr.entryPc_eq.trans k.hdr.entryPc_eq, h.hdr.numSlots_eq.trans k.hdr.numSlots_eq,
    h.hdr.leaders_eq.trans k.hdr.leaders_eq, h.hdr.rawText_eq.trans k.hdr.rawText_eq, h.hdr.slotsSz_eq.trans k.hdr.slotsSz_eq⟩, fun q => (h.at_ q).trans (k.at_ q)⟩

section
variable {p' p : PackedIrProg} (h : FlowEq p' p)
include h

theorem FlowEq.edge (q t : Nat) : HasFlowEdge p' q t ↔ HasFlowEdge p q t := (h.at_ q).edges q t
theorem FlowEq.callee (q : Nat) (c : UInt32) : p'.getSlot q = .callImm c ↔ p.getSlot q = .callImm c :=
  ⟨fun e => ((h.at_ q).call (.inl (by rw [e]; rfl))).symm.trans e, fun e => ((h.at_ q).call (.inr (by rw [e]; rfl))).trans e⟩
theorem FlowEq.callReg (q : Nat) (r : Reg) : p'.getSlot q = .callReg r ↔ p.getSlot q = .callReg r :=
  ⟨fun e => ((h.at_ q).call (.inl (by rw [e]; rfl))).symm.trans e, fun e => ((h.at_ q).call (.inr (by rw [e]; rfl))).trans e⟩
theorem FlowEq.isCall (q : Nat) : (p'.getSlot q).isCall = (p.getSlot q).isCall := by
  have := (h.at_ q).call
  cases h1 : (p'.getSlot q).isCall <;> cases h2 : (p.getSlot q).isCall <;> first | rfl | (have e := this (by first | exact .inl h1 | exact .inr h2); rw [e, h2] at h1; cases h1)
theorem FlowEq.hasCallx : HasCallx p' ↔ HasCallx p := by
  unfold HasCallx; rw [h.hdr.numSlots_eq]; simp only [h.callReg]
theorem FlowEq.returns (q : Nat) : Returns p' q ↔ Returns p q := by
  unfold Returns rawTextIsCallOpcode
  rw [h.isCall, h.hasCallx, h.hdr.rawText_eq, ne_eq, ne_eq, (h.at_ q).empty]
theorem FlowEq.free (t : Nat) : Free p t → Free p' t := fun f =>
  ⟨h.hdr.entryPc_eq ▸ f.entry, fun q e r => f.behind q e ((h.returns q).mp r), fun ne q hq c e => f.callee (fun e => ne ((h.at_ t).empty.mpr e)) q (h.hdr.numSlots_eq ▸ hq) c ((h.callee q c).mp e)⟩

theorem FlowEq.blocks (pl : ∀ q < p.numSlots, PlainAt p q) (pl' : ∀ q < p.numSlots, PlainAt p' q) {B : ByteArray} {nb : Nat} (b : Blocks p B nb) : Blocks p' B nb := by
  have hn := h.hdr.numSlots_eq
  have hl : ∀ q, p'.isLeader q = p.isLeader q := fun q => by unfold PackedIrProg.isLeader; rw [h.hdr.leaders_eq]
  have below : ∀ a < nb, stop B a ≤ p.numSlots := by
    have key : ∀ k a, nb - a = k → a < nb → stop B a ≤ p.numSlots := by
      intro k
      induction k with
      | zero => intro a e h; omega
      | succ k ih =>
        intro a e ha
        by_cases hlast : a + 1 < nb
        · have h1 := ih (a + 1) (by omega) hlast
          have h2 := b.lt (a + 1) hlast
          have h3 := b.next a hlast
          omega
        · have : a = nb - 1 := by omega
          subst this; rw [b.last]; exact Nat.le_refl _
    exact fun a ha => key _ a rfl ha
  refine ⟨b.pos, b.size, b.zero, b.lt, b.next, hn ▸ b.last, fun a ha d v e => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, b.from_⟩
  · exact b.whole a ha d v (((h.at_ _).wide d v).mp e)
  · intro q hq hr
    refine b.leaves q (hn ▸ hq) (hr.imp (fun t => ?_) (h.returns q).mp)
    rw [← (h.at_ q).term]; exact t
  · intro q hq t ht hr e
    exact b.jumps q (hn ▸ hq) t (hn ▸ ht) (by rw [← (h.at_ q).term]; exact hr) ((h.edge q t).mp e)
  · intro q hq c e hc hne
    exact b.callee q (hn ▸ hq) c ((h.callee q c).mp e) (hn ▸ hc) fun e => hne ((h.at_ _).empty.mpr e)
  · rw [h.hdr.entryPc_eq]; exact b.entry
  · intro t ht e; exact b.lead t (hn ▸ ht) (hl t ▸ e)
  · intro a ha k h1 h2
    have hq : stop B a - 1 < p.numSlots := by have := below a ha; have := b.lt a ha; omega
    rw [b.tag a ha k h1 h2, (pl _ hq).tag, (pl' _ hq).tag]
    have key := (h.at_ (stop B a - 1)).kind k.toUInt8
    have hk : k.toNat < 256 := by have := UInt32.le_iff_toNat_le.mp h2; have : (18 : UInt32).toNat = 18 := rfl; omega
    have e : ∀ x : UInt8, x.toUInt32 = k ↔ x = k.toUInt8 := fun x => by
      rw [← UInt32.toNat_inj, ← UInt8.toNat_inj, UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, Nat.mod_eq_of_lt hk]
    have k1 : 10 ≤ k.toUInt8 := by rw [UInt8.le_iff_toNat_le, UInt32.toNat_toUInt8, Nat.mod_eq_of_lt hk]; exact UInt32.le_iff_toNat_le.mp h1
    have k2 : k.toUInt8 ≤ 18 := by rw [UInt8.le_iff_toNat_le, UInt32.toNat_toUInt8, Nat.mod_eq_of_lt hk]; exact UInt32.le_iff_toNat_le.mp h2
    rw [e, e]; exact (key k1 k2).symm
  · intro a ha e; exact b.pub a ha (hl _ ▸ e)
  · intro a ha hd
    obtain ⟨f, i⟩ := b.into a ha hd
    refine ⟨h.free _ f, fun q hq e => ?_⟩
    obtain ⟨x, hx, he, hw⟩ := i q (hn ▸ hq) ((h.edge q _).mp e)
    exact ⟨x, hx, he.imp_right fun ⟨e1, e2⟩ => ⟨e1, (h.at_ _).empty.mpr e2⟩, hw⟩

theorem FlowEq.links {B H : ByteArray} {nb : Nat} (l : Links p B H nb) : Links p' B H nb := fun b hb t ht hc =>
  l b hb t ht (hc.imp (fun ⟨h1, h2, h3⟩ => ⟨(h.at_ _).term ▸ h1, (h.edge _ _).mp h2, h3⟩) fun ⟨c, e, hc⟩ => ⟨c, (h.callee _ c).mp e, hc⟩)

theorem FlowEq.waysIn {D : ByteArray} (w : WaysIn p D) : WaysIn p' D := by
  have hn := h.hdr.numSlots_eq
  have hl : ∀ q, p'.isLeader q = p.isLeader q := fun q => by unfold PackedIrProg.isLeader; rw [h.hdr.leaders_eq]
  refine ⟨hn ▸ w.size, fun q hq => w.over q (hn ▸ hq), fun q hq h0 e => w.lead q (hn ▸ hq) h0 (hl q ▸ e), fun q hq h0 e => ?_, fun q hq h0 e => ?_⟩
  · obtain ⟨f, u⟩ := w.one q (hn ▸ hq) h0 e
    exact ⟨h.free q f, fun a ha b hb e1 e2 => u a (hn ▸ ha) b (hn ▸ hb) ((h.edge _ _).mp e1) ((h.edge _ _).mp e2)⟩
  · obtain ⟨f, u⟩ := w.two q (hn ▸ hq) h0 e
    exact ⟨h.free q f, fun a ha b hb c hc e1 e2 e3 => u a (hn ▸ ha) b (hn ▸ hb) c (hn ▸ hc) ((h.edge _ _).mp e1) ((h.edge _ _).mp e2) ((h.edge _ _).mp e3)⟩

end

theorem Forwarded.flow {p : PackedIrProg} {s : ByteArray} (h : Forwarded p s) (hs : p.slots.size = 16 * p.numSlots) : FlowEq (withSlots p s) p :=
  .of (withSlots_hdr p h.size) hs fun q hq => let ⟨_, h1, h2⟩ := h.slots q hq; (lowered_flow h1).trans (forward_flow h2)
theorem Chained.flow {p : PackedIrProg} {s : ByteArray} (h : Chained p s) : FlowEq (withSlots p s) p := ⟨h.rel.hdr, fun q => reindex_flow (h.rel.slotRel q)⟩
theorem Buried.flow {p : PackedIrProg} {L s : ByteArray} (h : Buried p L s) (hs : p.slots.size = 16 * p.numSlots) : FlowEq (withSlots p s) p :=
  .of (withSlots_hdr p h.size) hs fun q hq => by
    rcases h.slots q hq with e | ⟨hd, e⟩ <;> rw [e]
    rotate_left
    · unfold deadAt at hd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      exact dead_flow hd.1
    · exact .refl _

end Trjitt.Ir.FlatOptimizer
