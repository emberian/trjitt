-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64MacroTotal
import Trjitt.Backend.PlannedIr
import Trjitt.Backend.X64PlannedCover
import Trjitt.Backend.Arm64ImageFits

/-!
# Every planned program is covered on ARM64

`slices_of_planned`: what the planner puts into a slice is what the simulation runs, behind window checks or without any. So no block of a program is ever checked (`covered_of_planned`). A comparison of two keys at once is
excepted.
-/

namespace Trjitt.Backend.Arm64PlannedCover

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.PlanFlow Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.Reach
open Trjitt.Backend.MachPlanWindowProofs
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64CoverCheck
open Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64OpSimDiv Trjitt.Backend.Arm64OpSimBranch Trjitt.Backend.Arm64OpSimMacro
open Trjitt.Backend.Arm64OpSimFrame (frameSlot bumpOf)
open Trjitt.Backend.X64MacroTotal (inRegs)
open Trjitt.Tactics.FrameSpec

set_option autoImplicit false

variable {ir : PackedIrProg}

/-! ## 1. Slots -/

theorem frame_fits {F : Nat} {v : Version} {w : MemWidth} {off : Int16} (h : v.manualStackFrameBump = false ∧ -(F : Int) ≤ off.toInt ∧ off.toInt + (w.bytes.toNat : Int) ≤ 0) :
    FrameGuest.frameFits F w off = true := by
  unfold FrameGuest.frameFits
  rw [decide_eq_true h.2.1, decide_eq_true h.2.2]; rfl

/-- **An ordinary slot**: neither a window access nor a comparison of keys. -/
theorem plain_slot (wf : TargetIrWf ir) {q : Nat} (hq : q < ir.numSlots) (ha : (ir.getSlot q).isAccess = false) (hk : (ir.getSlot q).isKey = false) :
    slotB ir.cfg.stackFrameSize (ir.getSlot q) = true := by
  have hw := wf.operands q hq
  have hf := wf.frames q hq
  generalize ir.getSlot q = op at *
  cases op with
  | alu64Imm op d imm =>
    unfold slotB aluSlot divSlot bumpOf
    dsimp only
    cases (d == 10) <;> cases op <;> rfl
  | alu64Reg op | alu32Imm op | alu32Reg op => cases op <;> rfl
  | fastFrameLoad w d off =>
    have h := frame_fits hf
    simp only [slotB, frameSlot, h, Bool.or_true, Bool.true_or]
  | fastFrameStoreReg w d off =>
    have h := frame_fits hf
    simp only [slotB, frameSlot, h, Bool.or_true, Bool.true_or]
  | fastFrameStoreImm w off imm =>
    have h := frame_fits hf
    simp only [slotB, frameSlot, h, Bool.or_true, Bool.true_or]
  | macroOp k => exact slotB_macro_total (by cases k <;> first | rfl | (cases ha; done) | (cases hk; done)) hw
  | fusedCmpBranch w32 im op =>
    have ht : aluTraps op = false := by
      simp only [IrOpView.operandOk, Bool.and_eq_true, Bool.not_eq_true'] at hw
      exact hw.1.1.1.1.1
    cases op <;> first | (cases ht; done) | simp [slotB, branchSlot, trapFree]
  | _ => first | rfl | cases ha

/-- **An operation the planner puts behind a check** that is no window access itself. -/
theorem carried_slot (wf : TargetIrWf ir) {gs : List WindowGuardPlan} {q : Nat} (hq : q < ir.numSlots) (hc : carries (ir.getSlot q) = true) (hb : branches (ir.getSlot q) = false)
    (ha : (ir.getSlot q).isAccess = false) : heldSlot ir.cfg.stackFrameSize gs (ir.getSlot q) = true := by
  have hw := wf.operands q hq
  have hf := wf.frames q hq
  generalize ir.getSlot q = op at *
  cases op with
  | alu64Imm op d imm =>
    have hd : (d == 10) = false := by simpa [carries] using hc
    have hw : wregOk d = true := by
      simp only [IrOpView.operandOk, Bool.or_eq_true, Bool.and_eq_true] at hw
      exact hw.resolve_right fun h => by rw [h.1.1] at hd; cases hd
    unfold heldSlot aluSlot divSlot
    rw [hd]
    cases op <;> simp [trapFree]
  | alu64Reg op | alu32Imm op | alu32Reg op => cases op <;> simp [heldSlot, aluSlot, divSlot, trapFree]
  | ldx => simp [heldSlot, loadSlot]
  | endian | lddw => simp [heldSlot, aluSlot]
  | nop => simp [heldSlot, macroSlot]
  | fastFrameLoad w d off => simp only [heldSlot, frameSlot, frame_fits hf, Bool.or_true, Bool.true_or]
  | fastFrameStoreReg w d off => simp only [heldSlot, frameSlot, frame_fits hf, Bool.or_true, Bool.true_or]
  | fastFrameStoreImm w off imm => simp only [heldSlot, frameSlot, frame_fits hf, Bool.or_true, Bool.true_or]
  | macroOp k sp ct ca r0 r1 r2 r3 a0 a1 =>
    have hr : inRegs k = true := by cases k <;> first | rfl | (cases ha; done) | (cases hc; done)
    have h := slotB_macro_total (F := ir.cfg.stackFrameSize) hr hw
    have hn : wideSlot (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) = false := by cases k <;> first | rfl | (cases hc; done)
    have h : macroSlot (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) = true ∨ condSlot (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) = true := by
      simpa [slotB, aluSlot, divSlot, branchSlot, memSlot, frameSlot, bumpOf, hn] using h
    rcases h with h | h <;> simp [heldSlot, h]
  | _ => first | (cases hb; done) | (cases hc; done) | (cases ha; done)

/-! ## 2. Slices -/

theorem guards_same (k : SliceKind) : X64BlockRun.guardsOf k = Arm64Driver.guardsOf k := by cases k <;> rfl

/-- **What the planner puts behind checks** is what the simulation runs there. -/
theorem held_ok (wf : TargetIrWf ir) {sl : MachSlice} {k : SliceKind} (T : X64PlannedCover.Held ir sl k) (hn : sl.endPc.toNat ≤ ir.numSlots) {q : Nat} (h1 : Strides ir sl.startPc.toNat q)
    (h2 : q < sl.endPc.toNat) : HeldOk ir (Arm64Driver.guardsOf k) q sl.endPc.toNat (ir.getSlot q) := by
  refine ⟨?_, fun h g hg => T.bases g (by rw [guards_same]; exact hg) q h1 h⟩
  obtain ⟨o1, o2⟩ := T.ops q h1 h2
  cases ha : (ir.getSlot q).isAccess with
  | false => exact .inl (carried_slot wf (by omega) o1 o2 ha)
  | true =>
    have A := T.access default q h1 h2 ha
    rw [guards_same] at A
    generalize hop : ir.getSlot q = op at A ha
    have win : ∀ {g : WindowGuardPlan}, g ∈ Arm64Driver.guardsOf k → winB g op = true → heldSlot ir.cfg.stackFrameSize (Arm64Driver.guardsOf k) op = true := fun hg h => by
      simp only [heldSlot, show ((Arm64Driver.guardsOf k).any fun g => winB g op) = true from List.any_eq_true.mpr ⟨_, hg, h⟩, Bool.or_true, Bool.true_or]
    cases A with
    | load g hg w d off delta ho hs => exact .inl (win hg (by simp [winB, ho, hs]))
    | storeReg g hg w r hr off delta ho hs hw => exact .inl (win hg (by simp [winB, ho, hs, hw]))
    | storeImm g hg w off delta imm ho hs hw => exact .inl (win hg (by simp [winB, ho, hs, hw]))
    | pair hn g hg d1 d2 r3 ws t a0 a1 off delta hin ho hs hd =>
      right
      unfold pairHeld
      rw [hop, hin]
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hd, List.any_eq_true.mpr ⟨g, hg, by simp [ho, hs]⟩⟩
    | storePair hn g hg r1 r2 h1 h2 r3 ws t a0 a1 off delta hin ho hs hd _ hw =>
      right
      unfold pairHeld
      rw [hop, hin]
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hd, List.any_eq_true.mpr ⟨g, hg, by simp [ho, hs, hw]⟩⟩
    | window => have := wf.fits q (by omega); rw [hop] at this; cases this
    | alu h => cases h <;> cases ha
    | fusedOp h => cases h <;> cases ha
    | fork h => cases h <;> cases ha
    | quot h => cases h <;> cases ha
    | _ => cases ha

/-- A block that hands nothing on is entered through the checks of its own first slice. -/
theorem plan_first (bs : Array MachBlock) {i : Nat} (hi : i < bs.size) (h : (WindowEdges.plan ir bs)[i]!.reuseNext = false) : (WindowEdges.plan ir bs)[i]!.kind = WindowEdges.firstKind bs[i]! := by
  have key : ∃ f : Nat → Array WindowEdges.Entry → Array WindowEdges.Entry, (∀ out, f 0 out = out) ∧
      (∀ i out, f (i + 1) out = f i (out.set! i
        (let next := if i + 1 < bs.size then WindowEdges.edge? ir bs[i]! bs[i + 1]! out[i + 1]!.kind else none
         ⟨next.getD (WindowEdges.firstKind bs[i]!), next.isSome⟩))) ∧
      WindowEdges.plan ir bs = f bs.size (Array.replicate bs.size default) := ⟨_, fun _ => rfl, fun _ _ => rfl, rfl⟩
  obtain ⟨f, f0, fs, e⟩ := key
  rw [e] at h ⊢
  revert h
  suffices ∀ n (out : Array WindowEdges.Entry), n ≤ bs.size → out.size = bs.size → (∀ j : Nat, n ≤ j → j < bs.size → out[j]!.reuseNext = false → out[j]!.kind = WindowEdges.firstKind bs[j]!) →
      ∀ j : Nat, j < bs.size → (f n out)[j]!.reuseNext = false → (f n out)[j]!.kind = WindowEdges.firstKind bs[j]! from
    this _ _ (Nat.le_refl _) (Array.size_replicate ..) (fun j h1 h2 => by omega) i hi
  intro n
  induction n with
  | zero => intro out _ _ h1 j hj; rw [f0]; exact h1 j (Nat.zero_le _) hj
  | succ n ih =>
    intro out hn hs h1 j hj
    rw [fs]
    refine ih _ (by omega) (by simp [hs]) (fun k h2 h3 => ?_) j hj
    by_cases e : n = k
    · subst e
      rw [getElem_bang_set_bang_self _ _ _ (by omega)]
      dsimp only
      intro h
      rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
      rw [h]; rfl
    · rw [getElem_bang_set_bang_ne _ _ _ _ e]; exact h1 k (by omega) h3

/-- **The checks the driver writes in front of the first slice** are the planner's, or wider ones in front of the same loads. -/
theorem first_kind (bs : Array MachBlock) {i : Nat} (hi : i < bs.size) : (WindowEdges.plan ir bs)[i]!.kind = WindowEdges.firstKind bs[i]! ∨
    ∃ req, WindowEdges.Edge ir bs[i]! bs[i + 1]! req (WindowEdges.plan ir bs)[i]!.kind := by
  cases h : (WindowEdges.plan ir bs)[i]!.reuseNext with
  | true => exact .inr ⟨_, WindowEdges.edge_spec (WindowEdges.plan_reuse ir bs i hi h).2⟩
  | false => exact .inl (plan_first bs hi h)

/-- The planner's entry of a leader is its block. -/
theorem tableOk_of_targets {plan : MachPlan} (T : X64ColdCompiled.TargetsOk ir plan) (small : (Arm64Driver.fin ir plan).1.bytes.size < 2 ^ 31) : TableOk ir plan := by
  have hsz := (X64PlannerCover.targets_size plan).symm.trans T.size
  refine ⟨fun pc hpc hl => ?_, small⟩
  obtain ⟨id, hid, h1, h2, h3, -⟩ := T.leader pc hpc hl
  rw [ofPlan_headers_size] at hid
  rw [ofPlan_block _ id hid] at h3
  have h3 : plan.blocks[id]!.startPc.toNat = pc := h3
  rw [X64PlannerCover.targets_at _ (by omega)] at h1
  refine ⟨by omega, ?_⟩
  revert h1
  cases plan.callxTable[pc]! with
  | invalidTarget => intro h1; exact absurd (show 0 = id + 1 from h1) (by omega)
  | directLeader bid =>
    intro h1
    have h1 : bid.toNat + 1 = id + 1 := h1
    obtain rfl : bid.toNat = id := by omega
    exact ⟨bid, rfl, hid, h3⟩
  | coldMidBlock q c => intro h1; have h1 : X64Stream.midBase + q.toNat = id + 1 := h1; omega

section
variable {cfg : CfgSummary}

/-- **Every slice of a planned block** is one the simulation runs. -/
theorem slices_of_planned (wf : TargetIrWf ir) (F : HeadsWf ir) (nokey : ∀ q, q < ir.numSlots → (ir.getSlot q).isKey = false) {i k : Nat} (hi : i < (buildMachPlan ir cfg).blocks.size)
    (hk : k < (buildMachPlan ir cfg).blocks[i]!.slices.size) : SliceFit ir (buildMachPlan ir cfg) i k := by
  have hsl : (buildMachPlan ir cfg).blocks[i]!.slices[k]! ∈ (buildMachPlan ir cfg).blocks[i]!.slices.toList := by
    rw [getElem!_pos _ k hk]; exact Array.getElem_mem_toList hk
  have A := X64PlannedCover.slice_at wf F hi hsl
  obtain ⟨e1, e2, -⟩ := sliceAt_fields (ir := ir) (plan := buildMachPlan ir cfg) i k
  -- the checks in front of it
  have kinds : (Arm64Driver.sliceAt ir (buildMachPlan ir cfg) i k).kind = (buildMachPlan ir cfg).blocks[i]!.slices[k]!.kind ∨
      ∃ req, k = 0 ∧ WindowEdges.Edge ir (buildMachPlan ir cfg).blocks[i]! (buildMachPlan ir cfg).blocks[i + 1]! req (Arm64Driver.sliceAt ir (buildMachPlan ir cfg) i k).kind := by
    unfold Arm64Driver.sliceAt
    split
    · rename_i h0
      have h0 : k = 0 := by simpa using h0
      subst h0
      rcases first_kind (ir := ir) (buildMachPlan ir cfg).blocks hi with e | ⟨req, E⟩
      · left
        show (WindowEdges.plan ir (buildMachPlan ir cfg).blocks)[i]!.kind = _
        rw [e]; unfold WindowEdges.firstKind; rw [if_neg (by simpa [Array.isEmpty_iff_size_eq_zero] using Nat.ne_of_gt hk)]
      · exact .inr ⟨req, rfl, E⟩
    · exact .inl rfl
  have es : startAt ir (buildMachPlan ir cfg) i k = (buildMachPlan ir cfg).blocks[i]!.slices[k]!.startPc.toNat := congrArg UInt32.toNat e1
  have ez : stopAt ir (buildMachPlan ir cfg) i k = (buildMachPlan ir cfg).blocks[i]!.slices[k]!.endPc.toNat := congrArg UInt32.toNat e2
  have hc : checks ir (buildMachPlan ir cfg) i k = Arm64Driver.guardsOf (Arm64Driver.sliceAt ir (buildMachPlan ir cfg) i k).kind := rfl
  generalize (Arm64Driver.sliceAt ir (buildMachPlan ir cfg) i k).kind = knd at kinds hc
  generalize hsle : (buildMachPlan ir cfg).blocks[i]!.slices[k]! = sl at *
  have hnum := A.num
  cases A.kind with
  | key id hk' =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e, -⟩ := PlannedIr.key_slot wf (show sl.startPc.toNat < ir.numSlots by have := A.lt; omega) hk'
    have := nokey _ (show sl.startPc.toNat < ir.numSlots by have := A.lt; omega)
    rw [e] at this; cases this
  | plain hk' head ops =>
    have ek : knd = .plain := by
      rcases kinds with e | ⟨req, h0, E⟩
      · exact e.trans hk'
      · subst h0
        have := E.covers
        rw [hsle, hk'] at this
        cases knd <;> cases this
    rw [ek] at hc
    refine ⟨fun _ q h1 h2 => ?_, fun h => absurd hc h, fun g hg => (by rw [hc] at hg; cases hg), fun g h e => (by rw [hc] at e; cases e)⟩
    rw [es] at h1
    rw [ez] at h2
    exact slotB_sound (plain_slot wf (by omega) (PlannedIr.no_access wf (by omega) (ops q h1 h2).1) (nokey q (by omega)))
  | guarded hk' head made =>
    have T0 : X64PlannedCover.Held ir sl sl.kind := X64PlannedCover.held_of wf A.lt hnum rfl A.cover hk' head made
    have T : X64PlannedCover.Held ir sl knd ∧ knd ≠ .plain := by
      rcases kinds with e | ⟨req, h0, E⟩
      · rw [e]; exact ⟨T0, hk'⟩
      · subst h0
        have c := E.covers
        have l := E.loads
        rw [hsle] at c l
        exact ⟨X64PlannedCover.held_wide T0 c E.ok l, (X64PlannedCover.eligible_ok E.ok).1⟩
    obtain ⟨T, hne⟩ := T
    have hcn : checks ir (buildMachPlan ir cfg) i k ≠ [] := by rw [hc]; cases knd <;> first | exact absurd rfl hne | exact fun h => by cases h
    refine ⟨fun h => absurd h hcn, fun _ q h1 h2 => ?_, fun g hg => ?_, fun g h e => ?_⟩
    · rw [es] at h1
      rw [ez] at h2 ⊢
      rw [hc]
      exact held_ok wf T hnum h1 h2
    · rw [hc] at hg
      have := T.good g (by rw [guards_same]; exact hg)
      exact ⟨this.2.1, this.2.2.1⟩
    · rw [hc] at e
      have hd := T.differ
      cases knd with
      | guarded2 a b =>
        cases e
        have h1 := (T.good g (by rw [guards_same]; exact List.mem_cons_self)).1
        have h2 := (T.good h (by rw [guards_same]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _))).1
        have h3 := hd _ _ rfl
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at h3 ⊢ <;> first | exact absurd rfl h3 | decide
      | _ => cases e

/-- **Every planned program is covered**, once its branches reach. -/
theorem covered_of_planned (wf : TargetIrWf ir) (flags : CallFlagsWf ir { cfg with rpoOrder := #[] }) (canon : LaidPlanWf packedSemantics ir (buildMachPlan ir cfg))
    (entry : (ir.getSlot ir.entryPc == .empty) = false) (nokey : ∀ q, q < ir.numSlots → (ir.getSlot q).isKey = false) (small : (Arm64Driver.fin ir (buildMachPlan ir cfg)).1.bytes.size < 2 ^ 31)
    (ids : (Arm64Driver.fin ir (buildMachPlan ir cfg)).2.size < 2 ^ 32) (reach : Arm64Relocation.relocOk (Arm64Driver.fin ir (buildMachPlan ir cfg)).1 (Arm64Driver.fin ir (buildMachPlan ir cfg)).2 = true) :
    Covered ir (buildMachPlan ir cfg) := by
  have F := wf.heads entry
  have fits : Arm64Driver.Fits ir (buildMachPlan ir cfg) := ⟨Nat.lt_trans small (by decide), ids⟩
  obtain ⟨h8, h9⟩ := planned_entry wf canon (by have := fits.blocks; omega)
  exact {
    wf, canon, fits, reloc := reach
    start := entry
    frames := fun hF => ⟨hF.fixed wf, wf.operands, wf.frames, wf.rawOps⟩
    table := fun hc => tableOk_of_targets (X64PlannedCover.mid_of_planned wf flags entry hc).targets small
    slices := fun i hi k hk => slices_of_planned wf F nokey hi hk
    entry := ⟨_, h8, h9, by unfold Arm64Driver.entryTgt; rw [ite_eq_right (by rw [entry]; decide), ite_eq_left h8]; exact (UInt32.ofNat_toNat ..).symm⟩ }

end

theorem output_fits {plan : MachPlan} (h : outputB ir plan = true) : (Arm64Driver.fin ir plan).1.bytes.size < 2 ^ 31 ∧ (Arm64Driver.fin ir plan).2.size < 2 ^ 32 ∧
    Arm64Relocation.relocOk (Arm64Driver.fin ir plan).1 (Arm64Driver.fin ir plan).2 = true := by
  rw [output_eq] at h
  simp only [outputOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩

/-- **The same for any plan of the planner**, in the order of any hint. -/
theorem covered_of_laid {plan : MachPlan} (wf : TargetIrWf ir) (canon : LaidPlanWf packedSemantics ir plan) (entry : (ir.getSlot ir.entryPc == .empty) = false)
    (nokey : ∀ q, q < ir.numSlots → (ir.getSlot q).isKey = false) (h : outputB ir plan = true) : Covered ir plan := by
  obtain ⟨h1, h2, h3⟩ := output_fits h
  obtain ⟨cfgS, flags, e⟩ := canon.laid_eq
  subst e
  exact covered_of_planned wf flags canon entry nokey h1 h2 h3

theorem keyFree_sound (h : Arm64TargetCompile.keyFree ir = true) : ∀ q, q < ir.numSlots → (ir.getSlot q).isKey = false := fun q hq => by
  have := X64CoverCheck.rangeAll_sound _ _ h q (Nat.zero_le _) (by omega)
  simpa using this

/-- An unoptimized program has nothing fused. -/
theorem plain_keyless (P : X64PlannerCover.Plain ir) : ∀ q, q < ir.numSlots → (ir.getSlot q).isKey = false := fun q hq => by
  rcases P.slots q hq with e | ⟨x, e⟩ <;> rw [e]
  · rfl
  · cases x <;> rfl

#trjitt_verify_axioms slices_of_planned
#trjitt_verify_axioms covered_of_planned
#trjitt_verify_axioms covered_of_laid

end Trjitt.Backend.Arm64PlannedCover
