import Trjitt.Backend.MachPlanKinds
import Trjitt.Backend.PlanFlow
import Trjitt.Backend.WindowEdges
import Trjitt.Backend.PlainProg
import Trjitt.Backend.PlannedTable

/-!
# What the planner guarantees of every program

`plannedIrWf`: the plan `buildMachPlan` makes of a well-formed program, for every configuration and block order. No target enters. A backend's
simulation takes its facts about slices, window checks and the edges between blocks from here.
-/

set_option autoImplicit false

namespace Trjitt.Backend.PlannedIr

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.PlanFlow Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.Reach
open Trjitt.Backend.MachPlanWindowProofs

variable {ir : PackedIrProg}

/-! ## 1. A window access -/

/-- A window check the backends can encode. -/
structure GuardOk (g : Access) : Prop where
  slot  : g.ws = 0 ∨ g.ws = 1
  base  : g.base.toNat < 11
  pos   : 0 < g.span.toNat
  small : g.span.toNat < 2 ^ 31

theorem GuardOk.of {g : Access} (h1 : g.ws = 0 ∨ g.ws = 1) (h2 : g.base.toNat < 11) (h : 0 < g.span.toNat ∧ g.span.toNat < 2 ^ 31) : GuardOk g := ⟨h1, h2, h.1, h.2⟩

theorem win_slot {w : UInt8} (h : winSlotOk w = true) : w = 0 ∨ w = 1 := by
  have h : w.toNat < 2 := by simpa [winSlotOk] using h
  exact (by omega : w.toNat = 0 ∨ w.toNat = 1).imp (UInt8.toNat_inj.mp ·) (UInt8.toNat_inj.mp ·)

theorem reg_lt {r : Reg} (h : rregOk r = true) : r.toNat < 11 := by simpa [rregOk] using h

theorem span_ok {d b : Nat} (hd : d < 65536) (hb : 0 < b ∧ b ≤ 32) : 0 < ((d + b).toUInt32).toNat ∧ ((d + b).toUInt32).toNat < 2 ^ 31 := by
  have : ((d + b).toUInt32).toNat = d + b := by
    change (d + b) % 4294967296 = _
    exact Nat.mod_eq_of_lt (by omega)
  omega

theorem readProbeSpan_ok {slots : ByteArray} {pc : Nat} {dst base : Reg} {lo : Int32}
    {need : UInt32} (h : 0 < need.toNat ∧ need.toNat < 2 ^ 31) :
    0 < (readProbeSpan slots pc dst base lo need).toNat ∧
      (readProbeSpan slots pc dst base lo need).toNat < 2 ^ 31 := by
  obtain ⟨le, eq | bound⟩ := readProbeSpan_bounds slots pc dst base lo need
  · rw [eq]; exact h
  · have := UInt32.le_iff_toNat_le.mp le
    omega

#trjitt_verify_axioms readProbeSpan_ok

theorem width_pos (w : MemWidth) : 0 < w.bytes.toNat ∧ w.bytes.toNat ≤ 32 := by cases w <;> decide

theorem slot_lt (hw : PackedIrWf ir) {q : Nat} (h : ir.getSlot q ≠ .empty) : q < ir.numSlots :=
  Classical.byContradiction fun hn => h (X64PlannerCover.getSlot_ge hw (Nat.le_of_not_lt hn))

/-- **What the planner reads of a window access** is a check the backends can encode. -/
theorem access_ok (wf : TargetIrWf ir) {q : Nat} (hq : q < ir.numSlots) (ha : (ir.getSlot q).isAccess = true) :
    ∃ x, winInfo ir q = some x ∧ GuardOk x ∧ carries (ir.getSlot q) = true ∧ branches (ir.getSlot q) = false := by
  have hw := wf.operands q hq
  have hf := wf.fits q hq
  have T := wf.tails q hq
  generalize hop : ir.getSlot q = op at *
  cases op with
  | checkedWindow => cases hf
  | fastWinLoad ws w d base off dl =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    have s := span_ok dl.toNat_lt (width_pos w)
    exact ⟨_, winInfo_load hop, .of (win_slot hw.1.1) (reg_lt hw.2) (readProbeSpan_ok s), rfl, rfl⟩
  | fastWinStoreReg ws w base src off dl =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    have s := span_ok dl.toNat_lt (width_pos w)
    exact ⟨_, winInfo_storeReg hop, ⟨win_slot hw.1.1, reg_lt hw.1.2, s.1, s.2⟩, rfl, rfl⟩
  | fastWinStoreImm ws w base off dl imm =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    have s := span_ok dl.toNat_lt (width_pos w)
    exact ⟨_, winInfo_storeImm hop, ⟨win_slot hw.1, reg_lt hw.2, s.1, s.2⟩, rfl, rfl⟩
  | macroOp k =>
    cases k <;> first | (cases ha; done) | skip
    · obtain ⟨-, base, off, d, h1, -⟩ := T
      have hb := wf.operands (q + 1) (slot_lt wf.toPackedIrWf (by rw [h1]; simp))
      rw [h1] at hb
      simp only [IrOpView.operandOk, macroOperandOk, Bool.and_eq_true] at hw hb
      exact ⟨_, winInfo_loadPair hop h1, .of (win_slot hw.1.1.1.1.1) (reg_lt hb.2) (span_ok (UInt16.toNat_lt _) (by decide)), rfl, rfl⟩
    · obtain ⟨-, base, off, d, h1, -⟩ := T
      have hb := wf.operands (q + 1) (slot_lt wf.toPackedIrWf (by rw [h1]; simp))
      rw [h1] at hb
      simp only [IrOpView.operandOk, macroOperandOk, Bool.and_eq_true] at hw hb
      exact ⟨_, winInfo_storePair hop h1, .of (win_slot hw.1.1.1.1.1) (reg_lt hb.1.2) (span_ok (UInt16.toNat_lt _) (by decide)), rfl, rfl⟩
  | _ => cases ha

theorem access_of_info {q : Nat} {x : Access} (h : winInfo ir q = some x) : (ir.getSlot q).isAccess = true := by
  cases ha : (ir.getSlot q).isAccess with
  | true => rfl
  | false => rw [(noAccess_of ha).2] at h; cases h

theorem no_access (wf : TargetIrWf ir) {q : Nat} (hq : q < ir.numSlots) (h : winInfo ir q = none) : (ir.getSlot q).isAccess = false :=
  Bool.eq_false_iff.mpr fun ha => by obtain ⟨x, hx, -⟩ := access_ok wf hq ha; rw [h] at hx; cases hx

/-! ## 2. Slices -/

/-- The slices of a block, in the ranges the walk goes over. -/
theorem chain_ranges {endPc : UInt32} : ∀ {cur : Nat} {cu : UInt32} {l : List MachSlice}, SliceChain ir endPc.toNat endPc cur cu l →
    Strides ir cur endPc.toNat → ∀ sl ∈ l, cur ≤ sl.startPc.toNat ∧ sl.startPc.toNat < sl.endPc.toNat ∧ sl.endPc.toNat ≤ endPc.toNat ∧
      Strides ir cur sl.startPc.toNat ∧ Strides ir sl.startPc.toNat sl.endPc.toNat := by
  intro cur cu l h
  induction h with
  | nil => intro _ sl h; cases h
  | @cons cur j n cu sl rest hcur hj hrun hs he hcb hn hk hrest ih =>
    intro hstr
    have hj' := hrun.end_le hstr
    have hend : sl.endPc.toNat = j := by
      rw [he]
      by_cases hlt : j < endPc.toNat
      · exact sliceEnd_toNat_lt hlt
      · rw [sliceEnd_ge (by omega)]; omega
    have hstart : sl.startPc.toNat = cur := by rw [hs]; exact toNat_toUInt32_of_lt hcur
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨by omega, by omega, by omega, by rw [hstart]; exact .refl _, by rw [hstart, hend]; exact hrun.strides⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by rw [hend]; exact hrun.strides.tail hstr hj') x hx
      exact ⟨by omega, h2, h3, by rw [hend] at h4; exact hrun.strides.trans h4, h5⟩

theorem cover_direct {s e : Nat} {gs : List Access} (C : Cover (directView ir) s e gs) : Cover ir s e gs := fun j x h1 h2 h3 => by
  have to : ∀ {a b}, Strides ir a b → Strides (directView ir) a b := fun h => MachPlanSliceProofs.Strides.congr (ir := directView ir) (ir' := ir) (fun _ => rfl) h
  obtain ⟨g, hg, hi, hf⟩ := C j x (to h1) h2 h3
  exact ⟨g, hg, hi, fun i h4 h5 => hf i (to h4) h5⟩

/-- **What is known of slice `sl` of block `b`.** -/
structure SliceWf (ir : PackedIrProg) (b : MachBlock) (sl : MachSlice) : Prop where
  lt     : sl.startPc.toNat < sl.endPc.toNat
  walk   : Strides ir sl.startPc.toNat sl.endPc.toNat
  from_  : Strides ir b.startPc.toNat sl.startPc.toNat
  le     : sl.endPc.toNat ≤ b.endPc.toNat
  num    : sl.endPc.toNat ≤ ir.numSlots
  /-- Plain without a window access, a pubkey comparison, or accesses behind the checks they need. -/
  kind   : Kind ir sl
  /-- Every access lies in a check of its slice, whose base register nothing in front of it writes. -/
  cover  : Cover ir sl.startPc.toNat sl.endPc.toNat (guardsOfKind sl.kind) ∨ sl.kind = .plain

theorem slice_wf (wf : TargetIrWf ir) (F : HeadsWf ir) (cfg : CfgSummary) {b : MachBlock} (hb : b ∈ (buildMachPlan ir cfg).blocks.toList) {sl : MachSlice}
    (hsl : sl ∈ b.slices.toList) : SliceWf ir b sl := by
  have B := planned_bounds ir cfg wf.numSlots_lt b hb
  obtain ⟨-, r2, r3, r4, r5⟩ := chain_ranges (buildMachPlan_blockSlices ir cfg b hb).chain (B.strides F wf.operands) sl hsl
  have hle := B.le
  refine ⟨r2, r5, r4, r3, by omega, planned_kinds ir cfg (fun b' hb' pc _ h2 => wf.fits pc (Nat.lt_of_lt_of_le h2 (planned_bounds ir cfg wf.numSlots_lt b' hb').le)) b hb sl hsl, ?_⟩
  have C := (buildMachPlan_covered ir cfg b hb sl hsl).1
  unfold MachPlanWindowProofs.Covered at C
  cases hk : sl.kind with
  | plain => exact .inr rfl
  | guarded1 | guarded2 => rw [hk] at C; exact .inl (cover_direct C)

/-- A slice made for a pubkey comparison is one. -/
theorem key_slot (wf : TargetIrWf ir) {q : Nat} (hq : q < ir.numSlots) {id : UInt32} {k : SliceKind} (h : pubkeySliceRaw? ir q id (rawLoAt ir q) = some k) :
    ∃ wa wb r2 r3 a0 a1 a b w3 t3 oa da w1 t1 ob db, ir.getSlot q = .macroOp .pubkeyEqBranch 16 0 0 wa wb r2 r3 a0 a1 ∧ ir.getSlot (q + 3) = .fastWinLoad w3 .b8 t3 a oa da ∧
      ir.getSlot (q + 1) = .fastWinLoad w1 .b8 t1 b ob db ∧ wa ≠ wb ∧
      k = .guarded2 (spanGuard id wa false a oa 8 a0.toUInt16 32) (spanGuard id wb false b ob 0 (a0 >>> 16).toUInt16 32) := by
  have T := wf.tails q hq
  have hk : (ir.getSlot q).isKey = true := by
    unfold pubkeySliceRaw? at h
    split at h
    · rename_i hc
      rw [Bool.and_eq_true, decide_eq_true_eq] at hc
      show (IrOpView.decodeSlot (ir.getSlotRaw q).1 _).isKey = true
      rw [← rawLoAt_eq, decodeSlot_macro _ _ hc.1, kind_pubkey hc.2]; rfl
    · cases h
  generalize hop : ir.getSlot q = op at hk T
  cases op with
  | macroOp k' sp ct ca wa wb r2 r3 a0 a1 =>
    cases k' <;> first | (cases hk; done) | skip
    obtain ⟨⟨rfl, rfl, rfl, hne⟩, a, b, tA, tB, x, y, tA', oa, ob, da, db, e1, -, e3, -⟩ := T
    rw [pubkey_guards (id := id) hop e3 e1] at h
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, e3, e1, hne, (Option.some.inj h).symm⟩
  | _ => cases hk

/-- **A slice without checks compares no keys**: the planner tries the first slot, and cuts in front of any other. -/
theorem plain_no_key (wf : TargetIrWf ir) {sl : MachSlice} (head : ∀ id, pubkeySliceRaw? ir sl.startPc.toNat id (rawLoAt ir sl.startPc.toNat) = none) {q : Nat} (hq : q < ir.numSlots) (h1 : Strides ir sl.startPc.toNat q)
    (inner : sl.startPc.toNat < q → NoKey ir q) : (ir.getSlot q).isKey = false := by
  refine Bool.eq_false_iff.mpr fun hk => ?_
  have T := wf.tails q hq
  generalize hop : ir.getSlot q = op at hk T
  cases op with
  | macroOp k sp ct ca wa wb r2 r3 a0 a1 =>
    cases k <;> first | (cases hk; done) | skip
    by_cases e : q = sl.startPc.toNat
    · subst e
      obtain ⟨-, a, b, _, _, _, _, _, _, _, _, _, e1, -, e3, -⟩ := T
      have := head 0
      rw [pubkey_guards (id := 0) hop e3 e1] at this; cases this
    · exact (inner (by have := h1.le; omega)).slot hop
  | _ => cases hk

/-- **The checks of a slice**: encodable, through different window registers. -/
theorem guards_ok (wf : TargetIrWf ir) {b : MachBlock} {sl : MachSlice} (S : SliceWf ir b sl) :
    (∀ g ∈ guardsOfKind sl.kind, GuardOk g) ∧ (guardsOfKind sl.kind).Pairwise fun x y => x.ws ≠ y.ws := by
  have hnum := S.num
  have hlt := S.lt
  cases S.kind with
  | plain hk => rw [hk]; exact ⟨fun _ h => (nomatch h), .nil⟩
  | guarded hk head M =>
    refine ⟨fun g hg => ?_, M.differ⟩
    obtain ⟨q, x, -, h2, h3, h4, h5, h6⟩ := M.source g hg
    obtain ⟨y, hy, k, -⟩ := access_ok wf (show q < ir.numSlots by omega) (access_of_info h3)
    rw [h3] at hy; cases hy
    exact ⟨h4 ▸ k.slot, h5 ▸ k.base, h6 ▸ k.pos, h6 ▸ k.small⟩
  | key id hk =>
    obtain ⟨wa, wb, r2, r3, a0, a1, a, b', w3, t3, oa, da, w1, t1, ob, db, hop, e3, e1, hne, hk'⟩ := key_slot wf (by omega) hk
    have hw := wf.operands _ (show sl.startPc.toNat < ir.numSlots by omega)
    have ha := wf.operands _ (slot_lt wf.toPackedIrWf (by rw [e3]; simp))
    have hb := wf.operands _ (slot_lt wf.toPackedIrWf (by rw [e1]; simp))
    rw [hop] at hw; rw [e3] at ha; rw [e1] at hb
    simp only [IrOpView.operandOk, macroOperandOk, Bool.and_eq_true] at hw ha hb
    have G0 := spanGuard_covers id wa false a oa 8 a0.toUInt16 32 (by decide) (by decide)
    have G1 := spanGuard_covers id wb false b' ob 0 (a0 >>> 16).toUInt16 32 (by decide) (by decide)
    dsimp only at G0 G1
    have l0 := a0.toUInt16.toNat_lt
    have l1 := (a0 >>> 16).toUInt16.toNat_lt
    rw [hk']
    generalize spanGuard id wa false a oa 8 a0.toUInt16 32 = g0 at G0 ⊢
    generalize spanGuard id wb false b' ob 0 (a0 >>> 16).toUInt16 32 = g1 at G1 ⊢
    obtain ⟨b0, s0, -, -, z0⟩ := G0
    obtain ⟨b1, s1, -, -, z1⟩ := G1
    refine ⟨fun g hg => ?_, List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_singleton ..⟩⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨by show g0.winSlot = 0 ∨ g0.winSlot = 1; rw [s0]; exact win_slot hw.1.1.1, by show g0.baseReg.toNat < 11; rw [b0]; exact reg_lt ha.2, by show 0 < g0.span.toNat; omega, by show g0.span.toNat < _; omega⟩
      · rw [List.mem_singleton.mp hg]
        exact ⟨by show g1.winSlot = 0 ∨ g1.winSlot = 1; rw [s1]; exact win_slot hw.1.1.2, by show g1.baseReg.toNat < 11; rw [b1]; exact reg_lt hb.2, by show 0 < g1.span.toNat; omega, by show g1.span.toNat < _; omega⟩
    · rw [List.mem_singleton.mp hy]; show g0.winSlot ≠ g1.winSlot; rw [s0, s1]; exact hne

/-! ## 3. The plan -/

/-- **What the planner guarantees**, whatever the target. -/
structure PlannedIrWf (ir : PackedIrProg) (plan : MachPlan) : Prop where
  /-- Operands, the slots behind a macro, and costs of every operation. -/
  ops    : TargetIrWf ir
  slices : ∀ b ∈ plan.blocks.toList, ∀ sl ∈ b.slices.toList, SliceWf ir b sl
  guards : ∀ b ∈ plan.blocks.toList, ∀ sl ∈ b.slices.toList, (∀ g ∈ guardsOfKind sl.kind, GuardOk g) ∧ (guardsOfKind sl.kind).Pairwise fun x y => x.ws ≠ y.ws
  /-- A block hands its checks on only to the block behind it, over a conditional branch behind checked loads. -/
  edges  : ∀ i, i < plan.blocks.size → (WindowEdges.plan ir plan.blocks)[i]!.reuseNext = true → i + 1 < plan.blocks.size ∧
    WindowEdges.Edge ir plan.blocks[i]! plan.blocks[i + 1]! (WindowEdges.plan ir plan.blocks)[i + 1]!.kind (WindowEdges.plan ir plan.blocks)[i]!.kind
  /-- With an indirect call the walk from the entry met (`CallxLive`): the table, and the text behind it. A call returns to a block start. -/
  indirect : plan.hasCallReg = true ∧ Reach.mask ir (FastFrontend.buildBlockBoundsCfg ir) = none → TableWf ir plan ∧ TextWf ir

/-- **Every plan has them**, for every configuration and block order. -/
theorem plannedIrWf (wf : TargetIrWf ir) (entry : (ir.getSlot ir.entryPc == .empty) = false) (cfg : CfgSummary) (flags : CallFlagsWf ir { cfg with rpoOrder := #[] }) :
    PlannedIrWf ir (buildMachPlan ir cfg) where
  ops := wf
  slices := fun _ hb _ hsl => slice_wf wf (wf.heads entry) cfg hb hsl
  guards := fun _ hb _ hsl => guards_ok wf (slice_wf wf (wf.heads entry) cfg hb hsl)
  edges := fun i hi h => (WindowEdges.plan_reuse ir _ i hi h).imp_right WindowEdges.edge_spec
  indirect := fun ⟨hcr, live⟩ => by
    have T : TextWf ir := wf.text (by obtain ⟨q, hq, r, hr⟩ := flags.callReg_iff.mp hcr; exact ⟨q, r, hq, hr⟩)
    have hn := wf.slots_lt
    refine ⟨tableWf ir cfg wf.toPackedIrWf (by omega) hcr (fun pc h1 h2 => ?_) live, T⟩
    have h := T.walk pc h1 ((wf.heads entry).leader h1 h2)
    cases ho : ir.getSlot pc <;> first | rfl | exact absurd ho h

#trjitt_verify_axioms access_ok
#trjitt_verify_axioms slice_wf
#trjitt_verify_axioms plannedIrWf

end Trjitt.Backend.PlannedIr
