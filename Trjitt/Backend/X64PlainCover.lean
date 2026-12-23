import Trjitt.Backend.X64PlannerCover
import Trjitt.Backend.X64XmmLiveProofs

/-!
# Every unoptimized program is covered

`covered_of_plain`: a program whose slots hold plain instructions passes everything the simulation asks of its blocks. Its slices are
plain, the vector planner has nothing to keep, and the cold stepper takes every block. Short loops the emitter unrolls are blocks like
any other here.
-/

namespace Trjitt.Backend.X64PlannerCover

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.PlanFlow Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ReturnSites
open Trjitt.Backend.X64ColdCompiled (TargetsOk)
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64CoverCheck Trjitt.Backend.X64ColdBroke Trjitt.Backend.ColdOp Trjitt.Backend.X64ProgramSim

open Trjitt.Backend.X64Emit (streamEdges)
open Trjitt.Backend.X64XmmPlanProofs
open Trjitt.Backend.X64XmmLiveProofs (sliceHead_plain)

/-- **A program the optimizer has not touched**: every slot holds an instruction or is the second one of an `lddw`. -/
structure Plain (ir : PackedIrProg) : Prop where
  slots : ∀ pc, pc < ir.numSlots → ir.getSlot pc = .empty ∨ ∃ i, ir.getSlot pc = .ofInsn i
  /-- Whole operations lead from slot 0 to instructions only. -/
  walk  : ∀ pc, pc < ir.numSlots → Reach.Strides ir 0 pc → ir.getSlot pc ≠ .empty

theorem getSlot_ge {ir : PackedIrProg} (wf : PackedIrWf ir) {pc : Nat} (h : ir.numSlots ≤ pc) : ir.getSlot pc = .empty := by
  unfold PackedIrProg.getSlot
  rw [PackedIrProg.getSlotRaw_eq_fast]
  unfold PackedIrProg.getSlotRawFast
  have := wf.slotsSize
  dsimp only
  rw [ite_eq_right (by omega)]
  rfl

theorem Plain.slot {ir : PackedIrProg} (P : Plain ir) (wf : PackedIrWf ir) (pc : Nat) : ir.getSlot pc = .empty ∨ ∃ i, ir.getSlot pc = .ofInsn i := by
  by_cases h : pc < ir.numSlots
  · exact P.slots pc h
  · exact .inl (getSlot_ge wf (by omega))

/-- The tag of an instruction is below those of window operations and macros. -/
theorem Plain.tag {ir : PackedIrProg} (P : Plain ir) (wf : PackedIrWf ir) (pc : Nat) : ¬ 24 ≤ machSlotTag ir pc := by
  intro h
  have hs := P.slot wf pc
  unfold machSlotTag at h
  unfold PackedIrProg.getSlot at hs
  revert h hs
  generalize ir.getSlotRaw pc = r
  intro h hs
  dsimp only at hs
  unfold IrOpView.decodeSlot at hs
  split at hs
  all_goals first
    | (rename_i e; rw [e] at h; exact absurd h (by decide))
    | (rcases hs with hs | ⟨i, hs⟩
       · cases hs
       · cases i <;> cases hs)

/-- Every slice of a planned block is plain. -/
theorem Plain.kinds {ir : PackedIrProg} (P : Plain ir) (wf : PackedIrWf ir) (cfg : CfgSummary) {b : MachBlock}
    (hb : b ∈ (buildMachPlan ir cfg).blocks.toList) : ∀ sl ∈ b.slices.toList, sl.kind = .plain := by
  intro sl hsl
  have S := buildMachPlan_blockSlices ir cfg b hb
  obtain ⟨si, hsi, e⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hsl)
  obtain ⟨j, N, n, hf⟩ := S.slice si hsi
  rw [getElem!_pos _ si hsi, e] at hf
  refine Classical.byContradiction fun hk => P.tag wf _ (hf.kind hk)

theorem Plain.localKind {ir : PackedIrProg} (P : Plain ir) (wf : PackedIrWf ir) (cfg : CfgSummary) (i k : Nat) :
    (((drvInp (buildMachPlan ir cfg)).block i).slices[k]!).kind = .plain := by
  by_cases hi : i < (buildMachPlan ir cfg).blocks.size
  · have hm := Array.getElem_mem_toList hi
    have hall : ∀ sl ∈ ((buildMachPlan ir cfg).blocks[i]!.slices.map X64Stream.localSlice).toList, sl.kind = .plain := by
      intro sl hsl
      rw [Array.toList_map] at hsl
      obtain ⟨sl', h1, rfl⟩ := List.mem_map.mp hsl
      rw [getElem!_pos _ i hi] at h1
      exact (localSlice_kind_plain sl').mpr (P.kinds wf cfg hm sl' h1)
    rw [ofPlan_block _ i hi]
    have key : ∀ xs : Array MachSlice, (∀ sl ∈ xs.toList, sl.kind = .plain) → (xs[k]!).kind = .plain := fun xs h => by
      by_cases hk : k < xs.size
      · rw [getElem!_pos _ k hk]; exact h _ (Array.getElem_mem_toList hk)
      · rw [getElem!_neg _ k hk]; rfl
    rcases compactSlices_cases (buildMachPlan ir cfg).blocks[i]!.startPc (buildMachPlan ir cfg).blocks[i]!.endPc
      ((buildMachPlan ir cfg).blocks[i]!.slices.map X64Stream.localSlice) with h | ⟨h, -⟩
    · show ((X64Stream.compactSlices _ _ _)[k]!).kind = _
      rw [h]; exact key _ hall
    · show ((X64Stream.compactSlices _ _ _)[k]!).kind = _
      rw [h]; exact key _ (fun _ hx => by cases hx)
  · have : (drvInp (buildMachPlan ir cfg)).block i = default := by
      show ((buildMachPlan ir cfg).blocks[i]?.map X64Stream.localBlock).getD default = default
      rw [Array.getElem?_eq_none (by omega)]; rfl
    rw [this, getElem!_neg _ k (by exact Nat.not_lt_zero k)]; rfl

theorem forIn_inv {α β : Type} (f : α → β → Id (ForInStep β)) (P : β → Prop)
    (h : ∀ a b, P b → ∃ b', f a b = pure (.yield b') ∧ P b') : ∀ (l : List α) (b : β), P b → P (forIn l b f : Id β)
  | [], _, hb => hb
  | a :: l, b, hb => by
    obtain ⟨b', e, hb'⟩ := h a b hb
    rw [List.forIn_cons, e]
    exact forIn_inv f P h l b' hb'

theorem edge_none {ir : PackedIrProg} {p c : MachBlock} {k : SliceKind} (h : (p.slices[0]!).kind = .plain) : WindowEdges.edge? ir p c k = none := by
  cases he : WindowEdges.edge? ir p c k with
  | none => rfl
  | some k' =>
    have := (WindowEdges.edge_coverage he).2.1
    rw [h] at this
    cases k' <;> cases this

/-- No block shares a window check with the next one, and every block starts with a plain slice. -/
theorem Plain.edges {ir : PackedIrProg} (P : Plain ir) (wf : PackedIrWf ir) (cfg : CfgSummary) (i : Nat) :
    (drvEdges ir (drvInp (buildMachPlan ir cfg)))[i]! = (⟨.plain, false⟩ : WindowEdges.Entry) := by
  have hk := P.localKind wf cfg
  generalize drvInp (buildMachPlan ir cfg) = inp at hk ⊢
  have h0 : ∀ i : Nat, (Array.replicate inp.headers.size (⟨.plain, false⟩ : WindowEdges.Entry))[i]! = (⟨.plain, false⟩ : WindowEdges.Entry) := fun i => by
    by_cases hi : i < inp.headers.size
    · rw [getElem!_pos _ i (by simpa using hi), Array.getElem_replicate]
    · rw [getElem!_neg _ i (by simpa using hi)]; rfl
  have hf : ∀ j, WindowEdges.firstKind (inp.block j) = .plain := fun j => by
    unfold WindowEdges.firstKind
    split
    · rfl
    · exact hk j 0
  let Q : Array WindowEdges.Entry × Option MachBlock → Prop := fun b => ∀ i : Nat, b.1[i]! = (⟨.plain, false⟩ : WindowEdges.Entry)
  show (streamEdges ir inp.headers inp.block)[i]! = _
  unfold streamEdges
  dsimp only [Id.run, bind, pure]
  rw [range_forIn]
  refine forIn_inv _ Q (fun a b hb => ?_) _ _ h0 i
  split
  · refine ⟨_, rfl, fun i => ?_⟩
    have hn : (b.2.bind fun c => WindowEdges.edge? ir (inp.block (inp.headers.size - 1 - a)) c b.1[inp.headers.size - 1 - a + 1]!.kind) = none := by
      cases b.2 with
      | none => rfl
      | some c => exact edge_none (hk _ 0)
    dsimp only
    rw [hn, hf]
    by_cases e : inp.headers.size - 1 - a = i
    · by_cases hs : i < b.1.size
      · rw [e, getElem_bang_set_bang_self _ _ _ hs]; rfl
      · rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds_eq_of_size_le (by omega)]; exact hb i
    · rw [getElem_bang_set_bang_ne _ _ _ _ e]; exact hb i
  · exact ⟨_, rfl, hb⟩

theorem sliceOf_plain {b : MachBlock} (h : ∀ k : Nat, (b.slices[k]!).kind = .plain) (k : Nat) : (sliceOf b k).kind = .plain := by
  unfold sliceOf
  split
  · rfl
  · exact h k

/-- **The vector plan of plain slices without unchecked frame loads is empty.** -/
theorem xmm_plain (ir : PackedIrProg) (n : Nat) (get : Nat → MachBlock) (edges : Array WindowEdges.Entry)
    (hk : ∀ (i k : Nat), ((get i).slices[k]!).kind = .plain) (hop : ∀ pc w d off, ir.getSlot pc ≠ .fastFrameLoad w d off) (pc : Nat) :
    X64Xmm.hint (X64Xmm.plan ir n get edges) pc = {} := by
  have hd : ∀ k : Nat, ((default : MachBlock).slices[k]!).kind = .plain := fun k => by
    rw [getElem!_neg _ k (by exact Nat.not_lt_zero k)]; rfl
  have hblock : ∀ (b : MachBlock), (∀ k : Nat, (b.slices[k]!).kind = .plain) → ∀ s : X64Xmm.State, (X64Xmm.block ir b s).hints = s.hints := by
    intro b hb s
    rw [block_eq]
    refine foldl_preserve (sliceStep ir b) (fun x => x.1.hints = s.hints) _ (fun x si _ hx => ?_) _ rfl
    have hr := fun frames => scanFuel_inv (scanStop (sliceOf b si).endPc.toNat) (scanStep ir b si) (fun y => y.1.hints = s.hints)
      (fun y hy _ => by
        rcases scanStep_state ir b si y with e | ⟨d, off, _, e, -⟩
        · rw [e]; exact hy
        · exact absurd e (hop _ _ _ _)) ((sliceOf b si).endPc.toNat - (sliceOf b si).startPc.toNat)
      (sliceHead ir b (sliceOf b si) x.1, frames, x.2.2, 0, (sliceOf b si).startPc.toNat)
      (by rw [sliceHead_plain _ _ _ _ (sliceOf_plain hb si)]; exact hx)
    unfold sliceStep
    dsimp only
    repeat' split
    all_goals exact hr _
  rw [plan_eq]
  have key := foldl_preserve (planStep ir n get edges)
    (fun x => (∀ k, X64Xmm.hint x.1.hints k = {}) ∧ ∀ k : Nat, (((x.2.2.getD default).slices[k]!).kind = .plain)) (List.range' 0 n)
    (fun x i _ hx => by
      refine ⟨?_, ?_⟩
      · unfold planStep
        dsimp only
        split
        · exact hx.1
        · rw [hblock _ hx.2]
          unfold enterBlock
          repeat' split
          all_goals exact hx.1
      · unfold planStep
        dsimp only
        split
        · exact hk _
        · exact hd) (planInit ir n get) ⟨fun k => hint_replicate _ k, by
      unfold planInit
      dsimp only
      split
      · exact hk _
      · exact hd⟩
  exact key.1 pc

/-- An idle program keeps nothing in vector registers. -/
theorem planFor_idle {ir : PackedIrProg} {n : Nat} {get : Nat → MachBlock} {edges : Array WindowEdges.Entry} (h : X64Xmm.idle ir n get = true) (pc : Nat) :
    X64Xmm.hint (X64Xmm.planFor ir n get edges) pc = {} := by
  unfold X64Xmm.planFor
  rw [ite_eq_left h]; exact hint_replicate _ _

theorem Plain.hint {ir : PackedIrProg} (P : Plain ir) (wf : PackedIrWf ir) (cfg : CfgSummary) (pc : Nat) :
    X64Xmm.hint (drvXmm ir (drvInp (buildMachPlan ir cfg))) pc = {} :=
  by
    cases h : X64Xmm.idle ir (drvInp (buildMachPlan ir cfg)).headers.size (drvInp (buildMachPlan ir cfg)).block with
    | true => exact planFor_idle h pc
    | false =>
      show X64Xmm.hint (X64Xmm.planFor _ _ _ _) pc = _
      unfold X64Xmm.planFor
      rw [ite_eq_right (by rw [h]; decide)]
      exact xmm_plain ir _ _ _ (P.localKind wf cfg) (fun q w d off h => by
        rcases P.slot wf q with e | ⟨i, e⟩ <;> rw [e] at h
        · cases h
        · cases i <;> cases h) pc

/-- Nothing is claimed of the vector registers anywhere, if nothing is kept in them. -/
theorem certs_of_hint {ir : PackedIrProg} {plan : MachPlan} (hint : ∀ pc, X64Xmm.hint (drvXmm ir (drvInp plan)) pc = {}) (pc : Nat) : certsAt ir plan pc = [] := by
  have h : ((drvXmm ir (drvInp plan)).all fun h => h.save0 == 0 && h.save1 == 0 && h.frame == 0) = true := by
    refine Array.all_eq_true.mpr fun k hk => ?_
    have := hint k
    unfold X64Xmm.hint at this
    rw [dif_pos hk] at this
    rw [this]; rfl
  unfold certsAt certTable
  dsimp only
  rw [ite_eq_left h]
  rfl

theorem Plain.certs {ir : PackedIrProg} (P : Plain ir) (wf : PackedIrWf ir) (cfg : CfgSummary) (pc : Nat) :
    certsAt ir (buildMachPlan ir cfg) pc = [] := certs_of_hint (P.hint wf cfg) pc

theorem ofInsn_meta (i : Insn) : (IrOpView.ofInsn i).slotStride = (IrOpView.ofInsn i).slotSpan ∧ (IrOpView.ofInsn i).maxCu = 1 ∧
    unitSlot (.ofInsn i) = true ∧ IrOpView.ofInsn i ≠ .empty ∧ ∀ w d off, IrOpView.ofInsn i ≠ .fastFrameLoad w d off := by
  cases i <;> exact ⟨rfl, rfl, rfl, (fun h => nomatch h), (fun _ _ _ h => nomatch h)⟩

/-- **Every unoptimized program is covered**, blocks the guest cannot pay for included. -/
theorem covered_of_plain {ir : PackedIrProg} {cfg : CfgSummary} (wf : TargetIrWf ir) (canon : CanonicalPlanWf packedSemantics ir (buildMachPlan ir cfg))
    (P : Plain ir) (entry : (ir.getSlot ir.entryPc == .empty) = false) (fits : DriverFits ir (buildMachPlan ir cfg)) {fast : Bool}
    (safe : fast = true → Trjitt.Ir.FrameSafe ir) (mid : CallxLive ir (buildMachPlan ir cfg) → MidOk ir (buildMachPlan ir cfg)) :
    X64ProgramSim.Covered ir (buildMachPlan ir cfg) fast ∧
      ∀ i, i < (buildMachPlan ir cfg).blocks.size → ColdOk ir (buildMachPlan ir cfg) i := by
  have F := wf.heads entry
  have wf0 := wf.toPackedIrWf
  have hkind : ∀ i, kindAt ir (drvInp (buildMachPlan ir cfg)) i = .plain := fun i => by
    unfold kindAt
    rw [P.edges wf0 cfg i]
    unfold WindowEdges.firstKind
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · exact P.localKind wf0 cfg i 0
  have key : ∀ i, i < (buildMachPlan ir cfg).blocks.size → BlockOk ir (buildMachPlan ir cfg) fast i ∧ ColdOk ir (buildMachPlan ir cfg) i := by
    intro i hi
    have hm := Array.getElem_mem_toList hi
    rw [← getElem!_pos _ i hi] at hm
    have B := planned_bounds ir cfg wf.numSlots_lt _ hm
    have hle := B.le
    have hn := wf.slots_lt
    have hcost := (buildMachPlan_cu_toNat ir cfg _ hm (by have := (buildMachPlan_blockCuSum_le ir cfg _ hm).2.2.2; omega)).1
    have insn : ∀ q, Strides ir (buildMachPlan ir cfg).blocks[i]!.startPc.toNat q → q < (buildMachPlan ir cfg).blocks[i]!.endPc.toNat →
        ∃ x, ir.getSlot q = .ofInsn x := fun q h1 h2 =>
      (P.slots q (by omega)).resolve_left (P.walk q (by omega) ((B.aligned F).trans h1))
    have ok : ∀ q, Strides ir (buildMachPlan ir cfg).blocks[i]!.startPc.toNat q → q < (buildMachPlan ir cfg).blocks[i]!.endPc.toNat →
        SlotQ ir (buildMachPlan ir cfg) fast q (ir.getSlot q) := fun q h1 h2 => by
      have hw := wf.operands q (by omega)
      refine ⟨slotB_sound hw ?_, .inl (P.certs wf0 cfg _)⟩
      obtain ⟨x, e⟩ := insn q h1 h2
      rw [e] at hw ⊢
      cases x with
      | alu64Imm op d imm =>
        have hw : (wregOk d || (d == 10 && op == .add && ir.version.manualStackFrameBump)) = true := hw
        show (wregOk d || (!fast && (op == .add && d == 10))) = true
        cases hf : fast with
        | true => rw [(safe hf).fixed, Bool.and_false, Bool.or_false] at hw; rw [hw]; rfl
        | false =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_false, Bool.true_and] at hw ⊢
          exact hw.imp id fun h => ⟨h.1.2, h.1.1⟩
      | _ => rfl
    refine ⟨⟨?_, ?_, fun c hc => (by rw [P.certs wf0 cfg] at hc; cases hc), fun q h1 h2 => ?_⟩, .inr (.inl ⟨fun pc h1 h2 => ?_, ?_⟩)⟩
    · have hr : ∀ k, routedAt ir (drvInp (buildMachPlan ir cfg)) k = false := fun k => by
        unfold routedAt; rw [P.edges wf0 cfg k]; rfl
      exact .inr ⟨hkind i, hot_none (by unfold takesB; rw [hr]; exact Bool.and_false _), hr i, fun q h1 h2 => (ok q h1 h2).1, P.certs wf0 cfg _, P.certs wf0 cfg _⟩
    · cases hne : ((drvInp (buildMachPlan ir cfg)).block i).slices.isEmpty with
      | true => exact .inl ⟨rfl, fun q h1 h2 => .inl (ok q h1 h2)⟩
      | false =>
        refine .inr ⟨rfl, slices_partition_of_plan ir cfg wf F hi hne fun sl hsl => .plain ?_ fun q h1 h2 => ?_⟩
        · have hp := (localSlice_kind_plain sl).mpr (P.kinds wf0 cfg hm sl hsl)
          unfold slKind
          split
          · exact hkind i
          · exact hp
        · have hc := buildMachPlan_slice_cu_eq ir cfg _ hm sl hsl
          obtain ⟨si, hsi, e⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hsl)
          have hs := (buildMachPlan_blockSlices ir cfg _ hm).start_strides si hsi
          rw [getElem!_pos _ si hsi, e] at hs
          have h2 : q < sl.endPc.toNat := h2
          exact .inl (ok q (hs.trans h1) (by omega))
    · obtain ⟨x, e⟩ := insn q h1 h2
      obtain ⟨m1, -, -, -, m5⟩ := ofInsn_meta x
      rw [e]; exact ⟨m1, fun _ => m5⟩
    · rcases P.slots pc (by omega) with e | ⟨x, e⟩
      · refine .inl ?_; rw [e]; rfl
      · refine .inl ?_; rw [e]; exact (ofInsn_meta x).2.2.1
    · rw [hcost]
      refine Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr (.inl (replays_of_units _ _ fun q h1 h2 => ?_)), coldTakes_of_targetIrWf wf.operands F B fun q h1 h2 => ?_⟩
      · rcases P.slots q (by omega) with e | ⟨x, e⟩ <;> rw [e]
        · rfl
        · exact (ofInsn_meta x).2.2.1
      · obtain ⟨x, e⟩ := insn q h1 h2
        obtain ⟨-, m2, m3, m4, -⟩ := ofInsn_meta x
        rw [e]; exact ⟨m3, m4, m2⟩
  exact ⟨⟨wf, canon, entry, fits, by unfold clearAt; rw [P.hint wf0 cfg], safe, fun i hi => (key i hi).1, mid⟩, fun i hi => (key i hi).2⟩

#trjitt_verify_axioms xmm_plain
#trjitt_verify_axioms covered_of_plain

end Trjitt.Backend.X64PlannerCover
