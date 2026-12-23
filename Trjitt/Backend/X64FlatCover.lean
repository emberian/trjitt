import Trjitt.Backend.X64PlainCover
import Trjitt.Backend.X64MacroTotal
import Trjitt.Backend.X64PubkeyCover
import Trjitt.Backend.MachPlanFlat
import Trjitt.Backend.X64LoopSuperblockStep
import Trjitt.Ir.LowerWf

/-!
# A program with its memory operations written out is covered

`Flat`: no operation control reaches is a window access, and no slot goes through the frame pointer unchecked. `flat_of_lower`: writing every
memory operation out leaves such a program. `covered_of_flat`: the planner then makes plain slices and the slices of key comparisons, the vector
plan keeps nothing, and every block passes what the simulation asks, for a guest that can pay for it and for one that cannot.
-/

namespace Trjitt.Backend.X64FlatCover

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.PlanFlow Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ReturnSites Trjitt.Backend.X64Emit
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64CoverCheck Trjitt.Backend.X64ColdBroke Trjitt.Backend.X64ProgramSim
open Trjitt.Backend.X64PlannerCover Trjitt.Backend.X64PubkeyCover Trjitt.Backend.X64XmmPlanProofs
open Trjitt.Backend.MachPlanWindowProofs (KeyOrPlain noAccess_of flat_kinds pubkey_guards)

/-! ## 1. The program -/

/-- No operation is a window access, and no slot an unchecked frame access. -/
structure Flat (ir : PackedIrProg) : Prop where
  ops    : ∀ pc, pc < ir.numSlots → Strides ir 0 pc → (ir.getSlot pc).isAccess = false
  frames : ∀ pc, (ir.getSlot pc).isFrame = false

section Lower
variable {p : PackedIrProg}

/-- Two operations do not overlap. -/
theorem apart {a b : Nat} (ha : Strides p 0 a) (hb : Strides p 0 b) (h : a < b) : a + (p.getSlot a).slotStride ≤ b := by
  cases ha.tail hb (Nat.le_of_lt h) with
  | refl => omega
  | step h => exact h.le

theorem key_stride (ht : TailsWf p) {a : Nat} (ha : a < p.numSlots) (hk : (p.getSlot a).isKey = true) : (p.getSlot a).slotStride = 16 := by
  have T := ht a ha
  generalize p.getSlot a = op at T hk ⊢
  cases op with
  | macroOp k => cases k <;> first | (cases hk; done) | (obtain ⟨⟨rfl, -⟩, -⟩ := T; rfl)
  | _ => cases hk

/-- What the comparison at `a` reads behind it is a window load. -/
theorem key_tail (ht : TailsWf p) {a : Nat} (ha : a < p.numSlots) (hk : (p.getSlot a).isKey = true) :
    (p.getSlot (a + 1)).isFrame = false ∧ (p.getSlot (a + 3)).isFrame = false := by
  have T := ht a ha
  generalize p.getSlot a = op at T hk
  cases op with
  | macroOp k =>
    cases k <;> first | (cases hk; done) | skip
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, e1, -, e3, -⟩ := T
    rw [e1, e3]; exact ⟨rfl, rfl⟩
  | _ => cases hk

/-- A slot is held back by a live comparison only. -/
theorem held_by {pc : Nat} (h : heldBack p (headSet p) (fun _ => true) pc = true) :
    ∃ a, (p.getSlot a).isKey = true ∧ (headSet p).test a = true ∧ (pc = a + 1 ∨ pc = a + 3) := by
  simp only [heldBack, Bool.and_self, Bool.not_true, Bool.and_false, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨pc - 1, h3, h2, .inl (by omega)⟩
  · exact ⟨pc - 3, h3, h2, .inr (by omega)⟩

theorem key_lt (hw : PackedIrWf p) {a : Nat} (hk : (p.getSlot a).isKey = true) : a < p.numSlots :=
  Nat.lt_of_not_le fun h => by rw [getSlot_out hw.slotsSize h] at hk; cases hk

/-- Behind a live comparison no operation starts before its last slot. -/
theorem not_held (hw : PackedIrWf p) (ht : TailsWf p) {pc : Nat} (hs : Strides p 0 pc ∨ ∃ j, pc = j + 1 ∧ Strides p 0 j ∧ (p.getSlot j).isPair = true) :
    heldBack p (headSet p) (fun _ => true) pc = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  obtain ⟨a, hk, ht', hpc⟩ := held_by h
  have ha := key_lt hw hk
  have hsa := (headSet_iff ha).mp ht'
  have h16 := key_stride ht ha hk
  rcases hs with hs | ⟨j, rfl, hs, hp⟩
  · have := apart hsa hs (by omega); omega
  · by_cases e : a = j
    · subst e
      revert hk hp; cases p.getSlot a with
      | macroOp k => cases k <;> first | (intro h _; cases h; done) | (intro _ h; cases h; done)
      | _ => exact fun h _ => by cases h
    · have := apart hsa hs (by omega); omega

theorem lowerOp_flat {op : IrOpView} (hf : op.fits = true) (hp : op.isPair = false) : (lowerOp op).isAccess = false := by
  cases op with
  | macroOp k => cases k <;> first | rfl | cases hp
  | checkedWindow => cases hf
  | _ => rfl

/-- **Every memory operation written out.** -/
theorem flat_of_lower (h : TargetIrWf p) : Flat (lowerIr p true fun _ => true) := by
  have hw := h.toPackedIrWf
  have ht := h.tails
  have H := lowerIr_hdr (deep := true) (pick := fun _ => true) hw.slotsSize
  have S := lowerIr_slot (deep := true) (pick := fun _ => true) hw.slotsSize
  refine ⟨fun pc hpc hs => ?_, fun pc => ?_⟩
  · rw [H.num] at hpc
    have hs' : Strides p 0 pc ∨ ∃ j, pc = j + 1 ∧ Strides p 0 j ∧ (p.getSlot j).isPair = true :=
      (strides_down hw ht hs (.refl _)).imp id fun ⟨j, e, h1, h2, _⟩ => ⟨j, e, h1, h2⟩
    have hh := not_held hw ht hs'
    rw [S]
    cases hp : (p.getSlot pc).isPair with
    | true =>
      cases slot_case (deep := true) (pick := fun _ => true) hw.slotsSize ht pc with
      | loads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f0 | stores _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f0 => rw [f0]; rfl
      | single _ hn => rw [hp] at hn; cases hn
      | dead h => rw [h]; rfl
      | same e =>
        exfalso
        have T := ht pc hpc
        unfold lowerAt at e
        generalize hop : p.getSlot pc = op at T hp e
        cases op with
        | macroOp k =>
          cases k <;> first | (cases hp; done) | skip
          · obtain ⟨-, b, off, d, e1, -⟩ := T
            simp [IrOpView.isKey, IrOpView.isPair, e1] at e
          · obtain ⟨-, b, off, d, e1, -⟩ := T
            simp [IrOpView.isKey, IrOpView.isPair, e1] at e
        | _ => cases hp
    | false =>
      unfold lowerAt
      split
      · rfl
      · rw [ite_eq_right (by rw [hp]; decide), hh]
        simp only [Bool.not_true, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        exact lowerOp_flat (h.fits pc hpc) hp
  · rw [S]
    unfold lowerAt
    split
    · rfl
    split
    · rename_i hp
      simp only [Bool.and_self, ↓reduceIte]
      split
      · rfl
      · rfl
      · rename_i hop _ _
        revert hp; cases p.getSlot pc with
        | macroOp => exact fun _ => rfl
        | _ => exact fun h => by cases h
    · cases hh : heldBack p (headSet p) (fun _ => true) pc with
      | false =>
        simp only [Bool.not_true, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        cases p.getSlot pc <;> rfl
      | true =>
        simp only [Bool.true_or, Bool.or_true, ↓reduceIte]
        obtain ⟨a, hk, -, rfl | rfl⟩ := held_by hh
        · exact (key_tail ht (key_lt hw hk) hk).1
        · exact (key_tail ht (key_lt hw hk) hk).2

end Lower

/-! ## 2. The plan -/

theorem allBelow_of {p : Nat → Bool} : ∀ n, (∀ i, i < n → p i = true) → X64Xmm.allBelow p n = true
  | 0, _ => rfl
  | n + 1, h => by rw [X64Xmm.allBelow, h n (Nat.lt_succ_self _), allBelow_of n fun i hi => h i (by omega)]; rfl

section Planned
variable {ir : PackedIrProg} {cfg : CfgSummary}

/-- A slice of the plan: plain, with no comparison among its operations, or a comparison. -/
def KindOf (ir : PackedIrProg) (sl : MachSlice) : Prop :=
  (sl.kind = .plain ∧ ∀ q, Strides ir sl.startPc.toNat q → q < sl.endPc.toNat → (ir.getSlot q).isKey = false) ∨
    (sl.kind ≠ .plain ∧ ∃ ws ws' r2 r3 a0 a1, ir.getSlot sl.startPc.toNat = .macroOp .pubkeyEqBranch 16 0 0 ws ws' r2 r3 a0 a1)

theorem key_is {op : IrOpView} (h : op.isKey = true) : ∃ sp ct ca r0 r1 r2 r3 a0 a1, op = .macroOp .pubkeyEqBranch sp ct ca r0 r1 r2 r3 a0 a1 := by
  cases op with
  | macroOp k => cases k <;> first | (cases h; done) | exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  | _ => cases h

theorem flat_slices (wf : TargetIrWf ir) (F : Reach.HeadsWf ir) (P : Flat ir) {b : MachBlock} (hb : b ∈ (buildMachPlan ir cfg).blocks.toList) :
    ∀ sl ∈ b.slices.toList, KindOf ir sl := by
  intro sl hsl
  have B := planned_bounds ir cfg wf.numSlots_lt b hb
  obtain ⟨r1, r2, r3, -, -⟩ := chain_ranges (buildMachPlan_blockSlices ir cfg b hb).chain (B.strides F wf.operands) sl hsl
  have hn : sl.startPc.toNat < ir.numSlots := by have := B.le; omega
  have K := flat_kinds ir cfg (fun b hb pc hs hlt => by
    have B := planned_bounds ir cfg wf.numSlots_lt b hb
    exact noAccess_of (P.ops pc (Nat.lt_of_lt_of_le hlt B.le) ((B.aligned F).trans hs))) b hb sl hsl
  -- a comparison at the first slot has its slice
  have first : (ir.getSlot sl.startPc.toNat).isKey = true → ∃ g g', ∀ id, ∃ x y, pubkeySliceRaw? ir sl.startPc.toNat id (rawLoAt ir sl.startPc.toNat) = some (.guarded2 x y) ∧
      g = x.baseReg ∧ g' = y.baseReg := fun hk => by
    obtain ⟨sp, ct, ca, r0, r1, r2, r3, a0, a1, hop⟩ := key_is hk
    have T := wf.tails _ hn
    rw [hop] at T
    obtain ⟨-, a, b, _, _, _, _, _, _, _, _, _, e1, -, e3, -⟩ := T
    exact ⟨a, b, fun id => ⟨_, _, pubkey_guards (id := id) hop e3 e1, rfl, rfl⟩⟩
  rcases K with ⟨h1, h2, h3⟩ | ⟨id, h1⟩
  · refine .inl ⟨h1, fun q hq hlt => Bool.eq_false_iff.mpr fun hk => ?_⟩
    by_cases e : q = sl.startPc.toNat
    · rw [e] at hk
      obtain ⟨_, _, h⟩ := first hk
      obtain ⟨_, _, h, -⟩ := h 0
      rw [h2 0] at h; cases h
    · obtain ⟨_, _, _, _, _, _, _, _, _, hop⟩ := key_is hk
      exact (h3 q hq (by have := hq.le; omega) hlt).slot hop
  · refine .inr ⟨fun h => ?_, ?_⟩
    · rw [h] at h1
      unfold pubkeySliceRaw? at h1
      split at h1
      · dsimp only at h1; split at h1 <;> cases h1
      · cases h1
    · cases hk : (ir.getSlot sl.startPc.toNat).isKey with
      | true =>
        obtain ⟨sp, ct, ca, r0, r1, r2, r3, a0, a1, hop⟩ := key_is hk
        have T := wf.tails _ hn
        rw [hop] at T
        obtain ⟨rfl, rfl, rfl, -⟩ := T.1
        exact ⟨_, _, _, _, _, _, hop⟩
      | false =>
        exfalso
        unfold pubkeySliceRaw? at h1
        split at h1
        · rename_i hc
          rw [Bool.and_eq_true, decide_eq_true_eq] at hc
          have e : ir.getSlot sl.startPc.toNat = IrOpView.decodeSlot (ir.getSlotRaw sl.startPc.toNat).1 (ir.getSlotRaw sl.startPc.toNat).2 := rfl
          rw [← rawLoAt_eq, decodeSlot_macro _ _ hc.1, MachPlanWindowProofs.kind_pubkey hc.2] at e
          rw [e] at hk; cases hk
        · cases h1

/-- The slices the layout sees. -/
theorem local_slices (wf : TargetIrWf ir) (F : Reach.HeadsWf ir) (P : Flat ir) (i : Nat) :
    ∀ sl ∈ ((drvInp (buildMachPlan ir cfg)).block i).slices.toList, KindOf ir sl ∧ sl.startPc.toNat < sl.endPc.toNat := by
  by_cases hi : i < (buildMachPlan ir cfg).blocks.size
  · have hm := Array.getElem_mem_toList hi
    rw [← getElem!_pos _ i hi] at hm
    have B := planned_bounds ir cfg wf.numSlots_lt _ hm
    intro sl hsl
    rcases planned_slices (ir := ir) (cfg := cfg) hi with ⟨h, -⟩ | h
    · rw [h] at hsl; cases hsl
    · rw [h] at hsl
      obtain ⟨sl', h', rfl⟩ := List.mem_map.mp hsl
      obtain ⟨-, r2, -⟩ := chain_ranges (buildMachPlan_blockSlices ir cfg _ hm).chain (B.strides F wf.operands) sl' h'
      refine ⟨?_, r2⟩
      rcases flat_slices wf F P hm sl' h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨(localSlice_kind_plain sl').mpr h1, h2⟩
      · exact .inr ⟨fun h => h1 ((localSlice_kind_plain sl').mp h), h2⟩
  · have : (drvInp (buildMachPlan ir cfg)).block i = default := by
      show ((buildMachPlan ir cfg).blocks[i]?.map X64Stream.localBlock).getD default = default
      rw [Array.getElem?_eq_none (by omega)]; rfl
    rw [this]; exact fun _ h => by cases h

/-- **The vector plan keeps nothing.** -/
theorem flat_hint (wf : TargetIrWf ir) (F : Reach.HeadsWf ir) (P : Flat ir) (pc : Nat) :
    X64Xmm.hint (drvXmm ir (drvInp (buildMachPlan ir cfg))) pc = {} := by
  refine planFor_idle ?_ pc
  unfold X64Xmm.idle
  rw [Bool.and_eq_true]
  refine ⟨allBelow_of _ fun i _ => ?_, allBelow_of _ fun q _ => ?_⟩
  · refine Array.all_eq_true.mpr fun k hk => ?_
    rcases (local_slices (cfg := cfg) wf F P i _ (Array.getElem_mem_toList hk)).1 with ⟨h, -⟩ | ⟨-, _, _, _, _, _, _, h⟩
    · rw [h]
    · rw [h]; cases (((drvInp (buildMachPlan ir cfg)).block i).slices[k]).kind <;> rfl
  · have := P.frames q
    revert this; cases ir.getSlot q <;> first | exact fun _ => rfl | exact fun h => by cases h

/-- No block hands a window check on. -/
theorem flat_edge (wf : TargetIrWf ir) (F : Reach.HeadsWf ir) (P : Flat ir) (i : Nat) (c : MachBlock) (k : SliceKind) :
    WindowEdges.edge? ir ((drvInp (buildMachPlan ir cfg)).block i) c k = none := by
  cases he : WindowEdges.edge? ir ((drvInp (buildMachPlan ir cfg)).block i) c k with
  | none => rfl
  | some k' =>
    exfalso
    obtain ⟨-, h1, -, h2, -⟩ := WindowEdges.edge_coverage he
    have L := local_slices (cfg := cfg) wf F P i
    generalize ((drvInp (buildMachPlan ir cfg)).block i).slices = xs at h1 h2 L
    by_cases hk : 0 < xs.size
    · obtain ⟨l1, l2⟩ := L _ (Array.getElem_mem_toList hk)
      rw [← getElem!_pos xs 0 hk] at l1 l2
      rcases l1 with ⟨l1, -⟩ | ⟨-, _, _, _, _, _, _, l1⟩
      · rw [l1] at h1; cases k' <;> cases h1
      · obtain ⟨n, hn⟩ : ∃ n, xs[0]!.endPc.toNat - xs[0]!.startPc.toNat = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
        rw [hn, WindowEdges.cleanLoads, l1] at h2; cases h2
    · rw [getElem!_neg xs 0 hk] at h1; cases k' <;> cases h1

theorem edges_none {inp : X64Stream.Input} (he : ∀ (j : Nat) (c : MachBlock) (k : SliceKind), WindowEdges.edge? ir (inp.block j) c k = none) (i : Nat) :
    (drvEdges ir inp)[i]!.reuseNext = false := by
  have h0 : ∀ i : Nat, (Array.replicate inp.headers.size (⟨.plain, false⟩ : WindowEdges.Entry))[i]!.reuseNext = false := fun i => by
    by_cases hi : i < inp.headers.size
    · rw [getElem!_pos _ i (by simpa using hi), Array.getElem_replicate]
    · rw [getElem!_neg _ i (by simpa using hi)]; rfl
  let Q : Array WindowEdges.Entry × Option MachBlock → Prop := fun b => ∀ i : Nat, b.1[i]!.reuseNext = false
  show (streamEdges ir inp.headers inp.block)[i]!.reuseNext = _
  unfold streamEdges
  dsimp only [Id.run, bind, pure]
  rw [range_forIn]
  refine forIn_inv _ Q (fun a b hb => ?_) _ _ h0 i
  split
  · refine ⟨_, rfl, fun i => ?_⟩
    have hn : (b.2.bind fun c => WindowEdges.edge? ir (inp.block (inp.headers.size - 1 - a)) c b.1[inp.headers.size - 1 - a + 1]!.kind) = none := by
      cases b.2 with
      | none => rfl
      | some c => exact he _ _ _
    dsimp only
    rw [hn]
    by_cases e : inp.headers.size - 1 - a = i
    · by_cases hs : i < b.1.size
      · rw [e, getElem_bang_set_bang_self _ _ _ hs]; rfl
      · rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds_eq_of_size_le (by omega)]; exact hb i
    · rw [getElem_bang_set_bang_ne _ _ _ _ e]; exact hb i
  · exact ⟨_, rfl, hb⟩

/-- Every operation of a chain of slices is in one of them. -/
theorem chain_mem {endPc : UInt32} : ∀ {cur : Nat} {cu : UInt32} {l : List MachSlice}, SliceChain ir endPc.toNat endPc cur cu l →
    (∀ sl, l.getLast? = some sl → sl.endPc = endPc) → l ≠ [] → Strides ir cur endPc.toNat → ∀ q, Strides ir cur q → q < endPc.toNat →
    ∃ sl ∈ l, Strides ir sl.startPc.toNat q ∧ q < sl.endPc.toNat := by
  intro cur cu l h
  induction h with
  | nil => exact fun _ h => absurd rfl h
  | @cons cur j n cu sl rest hcur hj hrun hs he hcb hn hk hrest ih =>
    intro hlast _ hstr q hq hlt
    have hj' := hrun.end_le hstr
    have hend : sl.endPc.toNat = j := by
      rw [he]
      by_cases hlt : j < endPc.toNat
      · exact sliceEnd_toNat_lt hlt
      · rw [sliceEnd_ge (by omega)]; omega
    have hstart : sl.startPc.toNat = cur := by rw [hs]; exact toNat_toUInt32_of_lt hcur
    by_cases hc : q < sl.endPc.toNat
    · exact ⟨sl, List.mem_cons_self, by rw [hstart]; exact hq, hc⟩
    by_cases hr : rest = []
    · subst hr
      have := congrArg UInt32.toNat (hlast sl rfl)
      omega
    obtain ⟨x, h1, h2⟩ := ih (fun x hx => hlast x (by
        rw [List.getLast?_cons]; cases hr : rest.getLast? with
        | none => rw [hr] at hx; cases hx
        | some y => rw [hr] at hx; exact hx)) hr (by rw [hend]; exact hrun.strides.tail hstr hj') q
      (by rw [hend]; exact hrun.strides.tail hq (by omega)) hlt
    exact ⟨x, List.mem_cons_of_mem _ h1, h2⟩

/-- An operation of the program that is no comparison is an ordinary slot. -/
theorem flat_slot (wf : TargetIrWf ir) (F : Reach.HeadsWf ir) (P : Flat ir) {fast : Bool} (safe : fast = true → Trjitt.Ir.FrameSafe ir) {q : Nat}
    (hq : q < ir.numSlots) (hs : Strides ir 0 q) (hk : (ir.getSlot q).isKey = false) : SlotQ ir (buildMachPlan ir cfg) fast q (ir.getSlot q) := by
  have hw := wf.operands q hq
  refine ⟨slotB_sound hw ?_, .inl (certs_of_hint (flat_hint wf F P) _)⟩
  have ha := P.ops q hq hs
  have hf := P.frames q
  have hfr := wf.frames q hq
  generalize drvXmm ir (drvInp (buildMachPlan ir cfg)) = xmm
  generalize ir.getSlot q = op at hw hk ha hf hfr
  cases op with
  | alu64Imm op d imm =>
    have hw : (wregOk d || (d == 10 && op == .add && ir.version.manualStackFrameBump)) = true := hw
    show (wregOk d || (!fast && (op == .add && d == 10))) = true
    cases hf : fast with
    | true => rw [(safe hf).fixed, Bool.and_false, Bool.or_false] at hw; rw [hw]; rfl
    | false =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_false, Bool.true_and] at hw ⊢
      exact hw.imp id fun h => ⟨h.1.2, h.1.1⟩
  | frameBump d =>
    show (!fast) = true
    cases hf : fast with
    | false => rfl
    | true => exact absurd ((safe hf).fixed.symm.trans hfr) (by decide)
  | macroOp k => exact X64MacroTotal.slotB_macro_total (by cases k <;> first | rfl | exact absurd (show true = false from ha) (by decide) | exact absurd (show true = false from hk) (by decide)) hw
  | _ => first | exact absurd (show true = false from ha) (by decide) | exact absurd (show true = false from hf) (by decide) | rfl

/-! ## 3. Every block -/

/-- **A flat program is covered**, blocks the guest cannot pay for included. -/
theorem covered_of_flat (wf : TargetIrWf ir) (canon : CanonicalPlanWf packedSemantics ir (buildMachPlan ir cfg))
    (P : Flat ir) (entry : (ir.getSlot ir.entryPc == .empty) = false) (fits : DriverFits ir (buildMachPlan ir cfg)) {fast : Bool}
    (safe : fast = true → Trjitt.Ir.FrameSafe ir) (mid : CallxLive ir (buildMachPlan ir cfg) → MidOk ir (buildMachPlan ir cfg)) :
    Covered ir (buildMachPlan ir cfg) fast ∧ ∀ i, i < (buildMachPlan ir cfg).blocks.size → ColdOk ir (buildMachPlan ir cfg) i := by
  have F := wf.heads entry
  have hint := flat_hint (cfg := cfg) wf F P
  have certs := certs_of_hint hint
  have hands := edges_none (ir := ir) (inp := drvInp (buildMachPlan ir cfg)) (flat_edge wf F P)
  have route : ∀ k, routedAt ir (drvInp (buildMachPlan ir cfg)) k = false := fun k => by unfold routedAt; rw [hands]; rfl
  have takes : ∀ k, takesB ir (buildMachPlan ir cfg) k = false := fun k => by unfold takesB; rw [route]; exact Bool.and_false _
  have key : ∀ i, i < (buildMachPlan ir cfg).blocks.size → BlockOk ir (buildMachPlan ir cfg) fast i ∧ ColdOk ir (buildMachPlan ir cfg) i := by
    intro i hi
    have hm := Array.getElem_mem_toList hi
    rw [← getElem!_pos _ i hi] at hm
    have B := planned_bounds ir cfg wf.numSlots_lt _ hm
    have hle := B.le
    have str := B.strides F wf.operands
    have BS := buildMachPlan_blockSlices ir cfg _ hm
    have eb := ofPlan_block (buildMachPlan ir cfg) i hi
    have eS : ((drvInp (buildMachPlan ir cfg)).block i).startPc = (buildMachPlan ir cfg).blocks[i]!.startPc := by rw [eb]; rfl
    have eE : ((drvInp (buildMachPlan ir cfg)).block i).endPc = (buildMachPlan ir cfg).blocks[i]!.endPc := by rw [eb]; rfl
    have ok : ∀ q, Strides ir (buildMachPlan ir cfg).blocks[i]!.startPc.toNat q → q < (buildMachPlan ir cfg).blocks[i]!.endPc.toNat →
        (ir.getSlot q).isKey = false → SlotQ ir (buildMachPlan ir cfg) fast q (ir.getSlot q) := fun q h1 h2 hk =>
      flat_slot wf F P safe (by omega) ((B.aligned F).trans h1) hk
    refine ⟨⟨?_, ?_, fun c hc => (by rw [certs] at hc; cases hc), fun q h1 h2 => ⟨?_, fun _ w dst off e => ?_⟩⟩, X64MacroTotal.coldOk_of_targetIrWf wf hle str⟩
    · -- a loop the emitter unrolls has no comparison
      cases hl : loopOf ir (buildMachPlan ir cfg) i with
      | none => exact .inl rfl
      | some p =>
        right
        have chain := (LoopSuperblock.select_spec hl).1.chain
        rw [eS, eE] at chain
        have nokey : ∀ q, Strides ir (buildMachPlan ir cfg).blocks[i]!.startPc.toNat q → q < (buildMachPlan ir cfg).blocks[i]!.endPc.toNat →
            (ir.getSlot q).isKey = false := fun q h1 h2 => by
          have := chain_ops chain h1 h2
          revert this
          cases ir.getSlot q with
          | macroOp k => rintro (h | ⟨_, h⟩) <;> cases h
          | _ => exact fun _ => rfl
        refine ⟨?_, hot_none (takes i), route i, fun q h1 h2 => (ok q h1 h2 (nokey q h1 h2)).1, certs _, certs _⟩
        unfold kindAt
        rw [hands]
        unfold WindowEdges.firstKind
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · rfl
        · rename_i hne
          rcases planned_slices (ir := ir) (cfg := cfg) hi with ⟨h, -⟩ | h
          · exact absurd (Array.isEmpty_iff.mpr (Array.toList_eq_nil_iff.mp h)) hne
          have ch := BS.chain
          have L := local_slices (cfg := cfg) wf F P i
          cases hs : (buildMachPlan ir cfg).blocks[i]!.slices.toList with
          | nil => exact absurd hs BS.nonempty
          | cons x l =>
            rw [hs] at h ch
            have ex : ((drvInp (buildMachPlan ir cfg)).block i).slices[0]! = X64Stream.localSlice x := by
              rw [← Array.getElem!_toList, h]; rfl
            rw [ex]
            have hx : x.startPc.toNat = (buildMachPlan ir cfg).blocks[i]!.startPc.toNat := by
              cases ch with
              | cons hcur _ _ hs => rw [hs]; exact toNat_toUInt32_of_lt hcur
            rcases (L (X64Stream.localSlice x) (by rw [h]; exact List.mem_cons_self)).1 with ⟨k, -⟩ | ⟨-, _, _, _, _, _, _, k⟩
            · exact k
            · have := nokey _ (.refl _) B.lt
              rw [← hx] at this
              rw [show (X64Stream.localSlice x).startPc = x.startPc from rfl] at k
              rw [k] at this; cases this
    · -- its slices
      cases hne : ((drvInp (buildMachPlan ir cfg)).block i).slices.isEmpty with
      | true =>
        refine .inl ⟨rfl, fun q h1 h2 => .inl (ok q h1 h2 ?_)⟩
        have hall := (planned_slices (ir := ir) (cfg := cfg) hi).resolve_right fun h => by
          rw [Array.isEmpty_iff.mp hne] at h
          exact BS.nonempty (List.map_eq_nil_iff.mp h.symm)
        obtain ⟨sl, h3, h4, h5⟩ := chain_mem BS.chain BS.last BS.nonempty str q h1 h2
        rcases flat_slices wf F P hm sl h3 with ⟨-, h⟩ | ⟨h, -⟩
        · exact h q h4 h5
        · exact absurd (hall.2 sl h3) h
      | false =>
        refine .inr ⟨rfl, slices_partition_of_plan ir cfg wf F hi hne fun sl hsl => ?_⟩
        obtain ⟨r1, r2, r3, r4, r5⟩ := chain_ranges BS.chain str sl hsl
        rcases flat_slices wf F P hm sl hsl with ⟨hk, hq⟩ | ⟨-, _, _, _, _, _, _, hop⟩
        · refine .plain ?_ fun q h1 h2 => .inl (ok q (r4.trans h1) (Nat.lt_of_lt_of_le h2 r3) (hq q h1 h2))
          -- the first slice has the kind of its block
          have hp := (localSlice_kind_plain sl).mpr hk
          unfold slKind
          split
          · rename_i he
            have he : sl.startPc = (buildMachPlan ir cfg).blocks[i]!.startPc := (beq_iff_eq.mp he).trans eS
            have h := (planned_slices (ir := ir) (cfg := cfg) hi).resolve_left fun h => by
              rw [Array.toList_eq_nil_iff.mp h.1] at hne; cases hne
            unfold kindAt
            rw [hands]
            unfold WindowEdges.firstKind
            rw [hne]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have ho := chain_order BS.chain str
            cases hs : (buildMachPlan ir cfg).blocks[i]!.slices.toList with
            | nil => exact absurd hs BS.nonempty
            | cons x l =>
              have ex : ((drvInp (buildMachPlan ir cfg)).block i).slices[0]! = X64Stream.localSlice x := by
                rw [← Array.getElem!_toList, h, hs]; rfl
              rw [ex]
              rw [hs] at hsl ho
              rcases List.mem_cons.mp hsl with rfl | hl
              · exact hp
              · exfalso
                have a1 := (List.pairwise_cons.mp ho).1 sl hl
                obtain ⟨a2, a3, -⟩ := chain_ranges BS.chain str x (by rw [hs]; exact List.mem_cons_self)
                rw [he] at a1; omega
          · exact hp
        · exact sliceB_sound wf.toPackedIrWf wf.operands (Nat.le_trans r3 hle)
            (planned_pubkey wf F hi hsl hop (by unfold hintAt; rw [hint]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩) (hands i) (takes i))
    · cases ir.getSlot q with
      | macroOp k sp =>
        show (if sp.toNat == 0 then 1 else sp.toNat) = _
        exact X64Native.span_eq k sp _ _ _ _ _ _ _ _
      | _ => rfl
    · have := P.frames q; rw [e] at this; cases this
  exact ⟨⟨wf, canon, entry, fits, by unfold clearAt; rw [hint], safe, fun i hi => (key i hi).1, mid⟩, fun i hi => (key i hi).2⟩

end Planned

/-! ## 4. Why an idle program gets no vector plan

`if key == a … else if key == b …`: the second comparison checks the same window as the first, and `X64Xmm.plan` would serve it from a register. The
simulation has no certificate behind a comparison to justify that. -/

/-- A comparison of the keys at `[a]` and `[b]`, falling through if they differ. -/
def keyOps (a b : Reg) : List IrOpView :=
  let ld (t r : Reg) (off : Int16) : IrOpView := .fastWinLoad 0 .b8 t r off 0
  [.macroOp .pubkeyEqBranch 16 0 0 0 1 0 0 0 0, ld 5 b 0, .alu64Reg .xor 4 5, ld 4 a 8, ld 5 b 8, .alu64Reg .xor 4 5, .alu64Reg .or 6 4,
    ld 4 a 16, ld 5 b 16, .alu64Reg .xor 4 5, .alu64Reg .or 6 4, ld 4 a 24, ld 5 b 24, .alu64Reg .xor 4 5, .alu64Reg .or 6 4, .jcc64Imm .eq 6 0 0]

def chainIr : PackedIrProg := X64XmmProofs.frameTestIr (keyOps 1 2 ++ keyOps 1 3 ++ [.exit])

/-- The two blocks, as the planner makes them. -/
def chainBlock (i : Nat) : MachBlock :=
  let s : UInt32 := (16 * i).toUInt32
  { blockId := i.toUInt32, startPc := s, endPc := s + 16, blockMaxCu := 16, liveIn := 0, liveOut := 0,
    slices := #[⟨s, s + 16, 0, 16, .guarded2 (spanGuard 0 0 false 1 8 8 0 32)
      (spanGuard 0 1 false (if i == 0 then 2 else 3) 0 0 0 32)⟩] }

theorem chain_hint : (X64Xmm.hint (X64Xmm.plan chainIr 2 chainBlock #[⟨.plain, false⟩, ⟨.plain, false⟩]) 16).first.xmm = 7 ∧
    (X64Xmm.hint (X64Xmm.planFor chainIr 2 chainBlock #[⟨.plain, false⟩, ⟨.plain, false⟩]) 16).first.xmm = 0 := by decide +kernel

#trjitt_verify_axioms chain_hint
#trjitt_verify_axioms flat_of_lower
#trjitt_verify_axioms flat_slices
#trjitt_verify_axioms flat_hint
#trjitt_verify_axioms covered_of_flat

end Trjitt.Backend.X64FlatCover
