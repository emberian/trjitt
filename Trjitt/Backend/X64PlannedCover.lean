import Trjitt.Backend.X64PlannedSlots
import Trjitt.Backend.X64LoopSuperblockStep
import Trjitt.Ir.TargetIrWfPasses

/-!
# Every planned program is covered

`covered_of_planned`: the plan `buildMachPlan` makes of a well-formed program, laid out in any order, has everything the simulation of the x86-64 backend asks for.
-/

namespace Trjitt.Backend.X64PlannedCover

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.PlanFlow Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.Reach
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64Emit Trjitt.Backend.X64EmitOps Trjitt.Backend.FrameGuest Trjitt.Backend.X64ReturnSites
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64CoverCheck Trjitt.Backend.X64ColdBroke Trjitt.Backend.X64ProgramSim Trjitt.Backend.ColdOp
open Trjitt.Backend.X64PlannedSlices Trjitt.Backend.X64PlannerCover
open Trjitt.Backend.MachPlanWindowProofs
open Trjitt.Backend.X64Xmm (SlotRule HeadRule SliceRule guardList KindFits)
open Trjitt.Backend.X64Safe (fastOf)

variable {ir : PackedIrProg}

/-! ## 1. What the slicer puts into a guarded slice -/

theorem win_slot {w : UInt8} (h : winSlotOk w = true) : w = 0 ∨ w = 1 := by
  have h : w.toNat < 2 := by simpa [winSlotOk] using h
  rcases (by omega : w.toNat = 0 ∨ w.toNat = 1) with h | h
  · exact .inl (UInt8.toNat_inj.mp h)
  · exact .inr (UInt8.toNat_inj.mp h)

theorem reg_lt {r : Reg} (h : rregOk r = true) : r.toNat < 11 := by simpa [rregOk] using h

theorem span_ok {d b : Nat} (hd : d < 65536) (hb : 0 < b ∧ b ≤ 32) : 0 < ((d + b).toUInt32).toNat ∧ ((d + b).toUInt32).toNat < 2 ^ 31 := by
  have : ((d + b).toUInt32).toNat = d + b := by
    change (d + b) % 4294967296 = _
    exact Nat.mod_eq_of_lt (by omega)
  omega

theorem width_pos (w : MemWidth) : 0 < w.bytes.toNat ∧ w.bytes.toNat ≤ 32 := by cases w <;> decide

/-- What the planner reads of a window access. -/
theorem access_info (wf : TargetIrWf ir) {q : Nat} (hq : q < ir.numSlots) (ha : (ir.getSlot q).isAccess = true) :
    ∃ x, winInfo ir q = some x ∧ (x.ws = 0 ∨ x.ws = 1) ∧ x.base.toNat < 11 ∧ (0 < x.span.toNat ∧ x.span.toNat < 2 ^ 31) ∧ (x.wr = true → writesWin (ir.getSlot q) = true) ∧
      carries (ir.getSlot q) = true ∧ branches (ir.getSlot q) = false := by
  have hw := wf.operands q hq
  have hf := wf.fits q hq
  have T := wf.tails q hq
  generalize hop : ir.getSlot q = op at *
  cases op with
  | checkedWindow => cases hf
  | fastWinLoad ws w d base off dl =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    exact ⟨_, winInfo_load hop, win_slot hw.1.1, reg_lt hw.2, span_ok dl.toNat_lt (width_pos w), (fun h => nomatch h), rfl, rfl⟩
  | fastWinStoreReg ws w base src off dl =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    exact ⟨_, winInfo_storeReg hop, win_slot hw.1.1, reg_lt hw.1.2, span_ok dl.toNat_lt (width_pos w), fun _ => rfl, rfl, rfl⟩
  | fastWinStoreImm ws w base off dl imm =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    exact ⟨_, winInfo_storeImm hop, win_slot hw.1, reg_lt hw.2, span_ok dl.toNat_lt (width_pos w), fun _ => rfl, rfl, rfl⟩
  | macroOp k =>
    cases k <;> first | (cases ha; done) | skip
    · obtain ⟨-, base, off, d, h1, -⟩ := T
      have hb := base_ok wf.toPackedIrWf wf.operands h1
      simp only [IrOpView.operandOk, macroOperandOk, Bool.and_eq_true] at hw
      exact ⟨_, winInfo_loadPair hop h1, win_slot hw.1.1.1.1.1, reg_lt hb, span_ok (UInt16.toNat_lt _) (by decide), (fun h => nomatch h), rfl, rfl⟩
    · obtain ⟨-, base, off, d, h1, -⟩ := T
      have hb : rregOk base = true := by
        have := wf.operands (q + 1) (X64ColdMacro.slot_ne_lt wf.toPackedIrWf (by rw [h1]; simp))
        rw [h1] at this
        simp only [IrOpView.operandOk, Bool.and_eq_true] at this
        exact this.1.2
      simp only [IrOpView.operandOk, macroOperandOk, Bool.and_eq_true] at hw
      exact ⟨_, winInfo_storePair hop h1, win_slot hw.1.1.1.1.1, reg_lt hb, span_ok (UInt16.toNat_lt _) (by decide), fun _ => rfl, rfl, rfl⟩
  | _ => cases ha

theorem access_of_info {q : Nat} {x : Access} (h : winInfo ir q = some x) : (ir.getSlot q).isAccess = true := by
  cases ha : (ir.getSlot q).isAccess with
  | true => rfl
  | false => rw [(noAccess_of ha).2] at h; cases h

theorem no_access (wf : TargetIrWf ir) {q : Nat} (hq : q < ir.numSlots) (h : winInfo ir q = none) : (ir.getSlot q).isAccess = false :=
  Bool.eq_false_iff.mpr fun ha => by obtain ⟨x, hx, -⟩ := access_info wf hq ha; rw [h] at hx; cases hx

theorem kind_list (k : SliceKind) : guardsOfKind k = (guardsOf k).map ofPlan := by cases k <;> rfl

/-- **An access inside the guards of its slice.** -/
theorem access_op (wf : TargetIrWf ir) {xmm : X64Xmm.Plan} {gs : List WindowGuardPlan} {s e q : Nat} (C : Cover ir s e (gs.map ofPlan)) (h1 : Strides ir s q) (h2 : q < e)
    (hq : q < ir.numSlots) (ha : (ir.getSlot q).isAccess = true) : GuardedOp ir (fastOf ir) ir.cfg.stackFrameSize xmm gs q (ir.getSlot q) := by
  have hw := wf.operands q hq
  have hf := wf.fits q hq
  have T := wf.tails q hq
  have small : ∀ {off : Int16}, -32760 ≤ off.toInt → (Int16.ofInt (off.toInt - 8)).toInt = off.toInt - 8 := fun {off} h => by
    have h1 : off.toInt < 2 ^ 15 := Int16.toInt_lt off
    exact Int16.toInt_ofInt_of_le (by omega) (by omega)
  generalize hop : ir.getSlot q = op at *
  cases op with
  | checkedWindow => cases hf
  | fastWinLoad ws w d base off dl =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨g', G⟩ := cover_load C h1 h2 hop
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp G.mem
    obtain ⟨f, rfl⟩ := fin_reg hw.1.2
    have e1 := G.slot; have e2 := G.reg; have e3 := G.at_; have e4 := G.fits
    change g.winSlot = ws at e1; change g.baseReg = base at e2
    subst e1; subst e2
    exact .load g hg w f off dl e3 e4
  | fastWinStoreReg ws w base src off dl =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨g', G⟩ := cover_storeReg C h1 h2 hop
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp G.mem
    have e1 := G.slot; have e2 := G.reg; have e3 := G.at_; have e4 := G.fits; have e5 := G.perm rfl
    change g.winSlot = ws at e1; change g.baseReg = base at e2
    subst e1; subst e2
    exact .storeReg g hg w src (reg_lt hw.2) off dl e3 e4 e5
  | fastWinStoreImm ws w base off dl imm =>
    obtain ⟨g', G⟩ := cover_storeImm C h1 h2 hop
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp G.mem
    have e1 := G.slot; have e2 := G.reg; have e3 := G.at_; have e4 := G.fits; have e5 := G.perm rfl
    change g.winSlot = ws at e1; change g.baseReg = base at e2
    subst e1; subst e2
    exact .storeImm g hg w off dl imm e3 e4 e5
  | macroOp k sp ct ca ws r1 r2 r3 a0 a1 =>
    cases k <;> first | (cases ha; done) | skip
    · obtain ⟨⟨rfl, rfl, rfl⟩, base, off, d, h3, -, -, hd⟩ := T
      obtain ⟨g', G⟩ := cover_loadPair C h1 h2 hop h3
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp G.mem
      simp only [IrOpView.operandOk, macroOperandOk, Bool.and_eq_true] at hw
      obtain ⟨d1, rfl⟩ := fin_reg hw.1.1.1.1.2
      obtain ⟨d2, rfl⟩ := fin_reg hw.1.1.1.2
      have hlt := d.toNat_lt
      have ea : a0.toUInt16.toNat = a0.toNat := by rw [UInt32.toNat_toUInt16]; exact Nat.mod_eq_of_lt (by omega)
      have e1 := G.slot; have e2 := G.reg; have e3 := G.at_; have e4 := G.fits
      rw [ea] at e3 e4
      change g.winSlot = ws at e1; change g.baseReg = base at e2; change g.minOff.toInt + _ = _ at e3
      subst e1; subst e2
      exact .pair (X64Native.windowless wf) g hg d1 d2 _ _ _ _ _ _ _ h3 (by omega) e4 (by omega)
    · obtain ⟨⟨rfl, rfl, rfl⟩, base, off, d, h3, hlo, hd⟩ := T
      obtain ⟨g', G⟩ := cover_storePair C h1 h2 hop h3
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp G.mem
      simp only [IrOpView.operandOk, macroOperandOk, Bool.and_eq_true] at hw
      have hlt := d.toNat_lt
      have ea : a0.toUInt16.toNat = a0.toNat := by rw [UInt32.toNat_toUInt16]; exact Nat.mod_eq_of_lt (by omega)
      have e1 := G.slot; have e2 := G.reg; have e3 := G.at_; have e4 := G.fits; have e5 := G.perm rfl
      rw [ea] at e3 e4
      change g.winSlot = ws at e1; change g.baseReg = base at e2; change g.minOff.toInt + _ = _ at e3
      subst e1; subst e2
      exact .storePair (X64Native.windowless wf) g hg _ _ (reg_lt hw.1.1.1.1.2) (reg_lt hw.1.1.1.2) _ _ _ _ _ _ _ h3 (by omega) e4 (by omega) (small hlo) e5
  | _ => cases ha

/-- The planner's test of a register against an operation. -/
theorem mask_free {q : Nat} {r : Reg} (hb : branches (ir.getSlot q) = false) (hr : r.toNat < 11) (h : hasReg (defMask (rawLoAt ir q)) r = false) :
    (ir.getSlot q).defRegMask &&& IrOpView.regBit r = 0 := by
  have h28 : (IrOpView.byte0 (rawLoAt ir q) == 28) = false := Bool.eq_false_iff.mpr fun h' => by
    have h' := beq_iff_eq.mp h'
    change branches (IrOpView.decodeSlot (ir.getSlotRaw q).1 _) = _ at hb
    rw [← rawLoAt_eq] at hb
    unfold IrOpView.decodeSlot at hb
    simp only [h'] at hb
    cases hb
  rw [defMask_slot h28] at h
  change (decide (r.toNat < 11) && ((ir.getSlot q).defRegMask &&& ((1 : UInt16) <<< r.toUInt16)) != 0) = false at h
  rw [decide_eq_true hr, Bool.true_and, bne_eq_false_iff_eq] at h
  unfold IrOpView.regBit
  first
    | exact h
    | (rw [ite_eq_left (by simpa using hr)]; exact h)
    | (rw [ite_eq_left hr]; exact h)

/-- **A guarded slice of the planner holds what the simulation can run behind its guards.** -/
theorem held_of (wf : TargetIrWf ir) {sl : MachSlice} (hlt : sl.startPc.toNat < sl.endPc.toNat) (hn : sl.endPc.toNat ≤ ir.numSlots) {k : SliceKind} (e : guardsOfKind k = guardsOfKind sl.kind)
    (C : Covered ir sl) (hk : sl.kind ≠ .plain) (head : (winInfo ir sl.startPc.toNat).isSome = true) (M : Made ir sl.startPc.toNat sl.endPc.toNat (guardsOfKind sl.kind)) : Held ir sl k := by
  obtain ⟨x0, hx0⟩ := Option.isSome_iff_exists.mp head
  have ha0 := access_of_info hx0
  have C' : Cover ir sl.startPc.toNat sl.endPc.toNat ((guardsOf k).map ofPlan) := by
    rw [← kind_list, e]
    unfold MachPlanWindowProofs.Covered at C
    cases hk' : sl.kind with
    | plain => exact absurd hk' hk
    | guarded1 | guarded2 => rw [hk'] at C; exact C
  rw [← e, kind_list] at M
  have ops : ∀ q, Strides ir sl.startPc.toNat q → q < sl.endPc.toNat → carries (ir.getSlot q) = true ∧ branches (ir.getSlot q) = false := fun q h1 h2 => by
    by_cases hq : q = sl.startPc.toNat
    · obtain ⟨-, -, -, -, -, -, h⟩ := access_info wf (show q < ir.numSlots by omega) (by rw [hq]; exact ha0)
      exact h
    · exact M.inner q h1 (by have := h1.le; omega) h2
  have good : ∀ g ∈ guardsOf k, (g.winSlot = 0 ∨ g.winSlot = 1) ∧ g.baseReg.toNat < 11 ∧ 0 < g.span.toNat ∧ g.span.toNat < 2 ^ 31 := fun g hg => by
    obtain ⟨q, x, h1, h2, h3, h4, h5, h6⟩ := M.source (ofPlan g) (List.mem_map_of_mem hg)
    obtain ⟨y, hy, k1, k2, k3, -⟩ := access_info wf (show q < ir.numSlots by omega) (access_of_info h3)
    rw [h3] at hy; cases hy
    change x.ws = g.winSlot at h4; change x.base = g.baseReg at h5; change x.span = g.span at h6
    rw [← h4, ← h5, ← h6]; exact ⟨k1, k2, k3⟩
  refine ⟨ops, fun xmm q h1 h2 ha => access_op wf C' h1 h2 (by omega) ha, ha0, fun g hg q h1 h2 => ?_, good, fun a b hk' => ?_, fun g hk' hw => ?_⟩
  · exact mask_free (ops q h1 (by omega)).2 (good g hg).2.1 (M.bases (ofPlan g) (List.mem_map_of_mem hg) q h1 h2)
  · have := M.differ
    rw [hk'] at this
    exact (List.pairwise_cons.mp this).1 (ofPlan b) (List.mem_singleton_self _)
  · obtain ⟨q, x, h1, h2, h3, h4⟩ := M.writes (ofPlan g) (by rw [hk']; exact List.mem_singleton_self _) hw
    obtain ⟨y, hy, -, -, -, k4, -⟩ := access_info wf (show q < ir.numSlots by omega) (access_of_info h3)
    rw [h3] at hy; cases hy
    exact ⟨q, h1, h2, k4 h4⟩

/-! ## 2. Checks handed from block to block -/

theorem loads_at {k : SliceKind} : ∀ {n pc : Nat}, WindowEdges.cleanLoads ir k pc n = true → ∀ q, pc ≤ q → q < pc + n →
    ∃ ws w d b o dl, ir.getSlot q = .fastWinLoad ws w d b o dl ∧ d.toNat < 10 ∧ WindowEdges.preservesBase k d = true
  | 0, _, _ => fun q h1 h2 => by omega
  | n + 1, pc, h => fun q h1 h2 => by
    unfold WindowEdges.cleanLoads at h
    split at h
    · rename_i hop
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases e : q = pc
      · rw [e]; exact ⟨_, _, _, _, _, _, hop, h.1.1, h.1.2⟩
      · exact loads_at h.2 q (by omega) (by omega)
    · cases h

theorem small_ok {g : WindowGuardPlan} (h : WindowEdges.small g = true) : g.clobbersHostReg = false ∧ g.writable = false ∧ g.baseReg.toNat < 11 ∧ 0 < g.span.toNat ∧ g.span.toNat ≤ 128 := by
  unfold WindowEdges.small at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, UInt32.lt_iff_toNat_lt.mp h.1.2, UInt32.le_iff_toNat_le.mp h.2⟩

theorem eligible_ok {k : SliceKind} (h : WindowEdges.eligible k = true) : k ≠ .plain ∧ (∀ g ∈ guardsOf k, WindowEdges.small g = true) ∧ ∀ a b, k = .guarded2 a b → a.winSlot ≠ b.winSlot := by
  cases k with
  | plain => cases h
  | guarded1 a => exact ⟨(fun h => nomatch h), fun g hg => by rw [List.mem_singleton.mp hg]; exact h, (fun _ _ h => nomatch h)⟩
  | guarded2 a b =>
    unfold WindowEdges.eligible at h
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    refine ⟨(fun h => nomatch h), fun g hg => ?_, fun _ _ e => by cases e; exact h.2⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact h.1.1
    · rw [List.mem_singleton.mp hg]; exact h.1.2

/-- Each guard of `k'` lies in one of `k`. -/
theorem covers_ok {k k' : SliceKind} (h : WindowEdges.coversSlice k k' = true) : ∀ g ∈ guardsOf k', ∃ f ∈ guardsOf k, f.winSlot = g.winSlot ∧ f.baseReg = g.baseReg ∧
    f.minOff = g.minOff ∧ f.writable = g.writable ∧ g.span.toNat ≤ f.span.toNat := by
  have one : ∀ {a b : WindowGuardPlan}, WindowEdges.covers a b = true → a.winSlot = b.winSlot ∧ a.baseReg = b.baseReg ∧ a.minOff = b.minOff ∧ a.writable = b.writable ∧ b.span.toNat ≤ a.span.toNat := fun h => by
    unfold WindowEdges.covers at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, UInt32.le_iff_toNat_le.mp h.2⟩
  cases k with
  | plain => cases h
  | guarded1 a =>
    cases k' with
    | guarded1 b => exact fun g hg => by rw [List.mem_singleton.mp hg]; exact ⟨a, List.mem_singleton_self _, one h⟩
    | _ => cases h
  | guarded2 a c =>
    cases k' with
    | guarded2 b d =>
      have h := Bool.and_eq_true_iff.mp h
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨a, List.mem_cons_self, one h.1⟩
      · rw [List.mem_singleton.mp hg]; exact ⟨c, List.mem_cons_of_mem _ (List.mem_singleton_self _), one h.2⟩
    | _ => cases h

/-- The same the other way round. -/
theorem covers_back {k k' : SliceKind} (h : WindowEdges.coversSlice k k' = true) : ∀ f ∈ guardsOf k, ∃ g ∈ guardsOf k', f.winSlot = g.winSlot := by
  have one : ∀ {a b : WindowGuardPlan}, WindowEdges.covers a b = true → a.winSlot = b.winSlot := fun h => by
    unfold WindowEdges.covers at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1.1
  cases k with
  | plain => exact fun _ h => by cases h
  | guarded1 a =>
    cases k' with
    | guarded1 b => exact fun g hg => by rw [List.mem_singleton.mp hg]; exact ⟨b, List.mem_singleton_self _, one h⟩
    | _ => cases h
  | guarded2 a c =>
    cases k' with
    | guarded2 b d =>
      have h := Bool.and_eq_true_iff.mp h
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨b, List.mem_cons_self, one h.1⟩
      · rw [List.mem_singleton.mp hg]; exact ⟨d, List.mem_cons_of_mem _ (List.mem_singleton_self _), one h.2⟩
    | _ => cases h

theorem bits_apart : ∀ a : Fin 10, ∀ b : Fin 11, a.val ≠ b.val → IrOpView.regBit a.val.toUInt8 &&& IrOpView.regBit b.val.toUInt8 = 0 := by decide

theorem keeps_base {k : SliceKind} {d : Reg} (h : WindowEdges.preservesBase k d = true) : ∀ g ∈ guardsOf k, d ≠ g.baseReg := by
  cases k with
  | plain => exact fun _ h => by cases h
  | guarded1 a => exact fun g hg => by rw [List.mem_singleton.mp hg]; exact bne_iff_ne.mp h
  | guarded2 a b =>
    have h := Bool.and_eq_true_iff.mp h
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact bne_iff_ne.mp h.1
    · rw [List.mem_singleton.mp hg]; exact bne_iff_ne.mp h.2

/-- Loads that write no base register, behind `k`. -/
theorem loads_free {k : SliceKind} {s e : Nat} (h : WindowEdges.cleanLoads ir k s (e - s) = true) (hs : ∀ g ∈ guardsOf k, g.baseReg.toNat < 11) {q : Nat} (h1 : s ≤ q) (h2 : q < e) :
    ∀ g ∈ guardsOf k, (ir.getSlot q).defRegMask &&& IrOpView.regBit g.baseReg = 0 := fun g hg => by
  obtain ⟨ws, w, d, b, o, dl, hop, hd, hp⟩ := loads_at h q h1 (by omega)
  rw [hop]
  have hb := hs g hg
  have hne := keeps_base hp g hg
  have := bits_apart ⟨d.toNat, hd⟩ ⟨g.baseReg.toNat, hb⟩ fun e => hne (UInt8.toNat_inj.mp e)
  have e1 : ∀ r : Reg, r.toNat.toUInt8 = r := fun r => UInt8.toNat_inj.mp (by simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt r.toNat_lt])
  rw [show (⟨d.toNat, hd⟩ : Fin 10).val.toUInt8 = d from e1 d, show (⟨g.baseReg.toNat, hb⟩ : Fin 11).val.toUInt8 = g.baseReg from e1 _] at this
  exact this

/-- **A slice of checked loads behind wider guards.** -/
theorem held_wide {sl : MachSlice} {k0 k : SliceKind} (T : Held ir sl k0) (hc : WindowEdges.coversSlice k k0 = true) (he : WindowEdges.eligible k = true)
    (hl : WindowEdges.cleanLoads ir k sl.startPc.toNat (sl.endPc.toNat - sl.startPc.toNat) = true) : Held ir sl k := by
  obtain ⟨-, e1, e2⟩ := eligible_ok he
  have ws : ∀ f ∈ guardsOf k, f.winSlot = 0 ∨ f.winSlot = 1 := fun f hf => by
    obtain ⟨g, hg, e⟩ := covers_back hc f hf
    rw [e]; exact (T.good g hg).1
  refine ⟨T.ops, fun xmm q h1 h2 ha => ?_, T.head, fun g hg q h1 h2 => ?_, fun g hg => ?_, e2, fun g hk hw => ?_⟩
  · obtain ⟨ws, w, d, b, o, dl, hop, -⟩ := loads_at hl q h1.le (by have := h1.le; omega)
    have A := T.access xmm q h1 h2 ha
    rw [hop] at A ⊢
    cases A with
    | load g hg =>
      obtain ⟨f, hf, f1, f2, f3, -, f5⟩ := covers_ok hc g hg
      rw [← f1, ← f2]
      exact .load f hf _ _ _ _ (by rw [f3]; assumption) (Nat.le_trans (by assumption) f5)
    | alu h => cases h
    | fusedOp h => cases h
    | fork h => cases h
    | quot h => cases h
  · have := (ir.getSlot q).slotStride_pos
    exact loads_free hl (fun g hg => (small_ok (e1 g hg)).2.2.1) h1.le (by omega) g hg
  · obtain ⟨-, -, s3, s4, s5⟩ := small_ok (e1 g hg)
    exact ⟨ws g hg, s3, s4, by omega⟩
  · have := (small_ok (e1 g (by rw [hk]; exact List.mem_singleton_self _))).2.1
    rw [this] at hw; cases hw

/-! ## 3. The plan -/

section Planned
variable {cfg : CfgSummary}

/-- The rule of a slice the vector plan says nothing about. -/
theorem quiet_slice {plan : MachPlan} {blk : MachBlock} {sl : MachSlice} (hn : ∀ q, sl.startPc.toNat ≤ q → q < sl.endPc.toNat → hintAt ir plan q = {} ∧ certsAt ir plan q = [])
    (hlt : sl.startPc.toNat < sl.endPc.toNat) (hs : Strides ir sl.startPc.toNat sl.endPc.toNat) (he : certsAt ir plan sl.endPc.toNat = []) :
    SliceRule ir (Kept ir) blk sl (hintAt ir plan) (certsAt ir plan) [] [] := by
  obtain ⟨h0, c0⟩ := hn _ (Nat.le_refl _) hlt
  have after : ∀ q, Strides ir sl.startPc.toNat q → q < sl.endPc.toNat → certsAt ir plan (q + (ir.getSlot q).slotStride) = [] := fun q h1 h2 => by
    have := strides_first (h1.tail hs (Nat.le_of_lt h2)) h2
    have := h1.le
    by_cases e : q + (ir.getSlot q).slotStride = sl.endPc.toNat
    · rw [e]; exact he
    · exact (hn _ (by omega) (by omega)).2
  exact
    { guards := by rw [h0]; exact ⟨fun _ _ => .inl rfl, fun _ _ => .inl rfl, .inl rfl, .inl rfl, .inl rfl, fun _ h => by cases h⟩
      slots := fun q h1 h2 => ⟨[], by
          rw [(hn q h1.le h2).1, (hn q h1.le h2).2]
          exact ⟨.inl rfl, (fun _ h => by cases h), (fun _ h => by cases h), .inl rfl⟩, by rw [after q h1 h2]; exact fun _ h => h, fun _ _ _ _ _ h => h⟩
      probe := fun _ _ _ _ _ h => by cases h
      single := fun _ _ _ _ _ h => by cases h
      last := by rw [he]; exact fun _ h => h
      clears := by rw [h0]; rfl
      loads := by rw [h0]; rfl
      copies := fun _ _ h => by cases h
      wins := fun _ _ _ _ _ h => by cases h
      one := fun _ h => by cases h }

/-- Slices of a chain, as the vector plan walks them. -/
theorem chain_row {endPc : UInt32} : ∀ {cur : Nat} {cu : UInt32} {l : List MachSlice}, SliceChain ir endPc.toNat endPc cur cu l →
    (∀ sl, l.getLast? = some sl → sl.endPc = endPc) → (l = [] → cur = endPc.toNat) → Strides ir cur endPc.toNat →
    X64Xmm.Row ir cur endPc.toNat (l.map X64Stream.localSlice) := by
  intro cur cu l h
  induction h with
  | nil cur cu => intro _ hn _; rw [hn rfl]; exact .nil _
  | @cons cur j n cu sl rest hcur hj hrun hs he hcb hn hk hrest ih =>
    intro hlast _ hstr
    have hj' := hrun.end_le hstr
    have hend : sl.endPc.toNat = j := by
      rw [he]
      by_cases hlt : j < endPc.toNat
      · exact sliceEnd_toNat_lt hlt
      · rw [sliceEnd_ge (by omega)]; omega
    have hstart : sl.startPc.toNat = cur := by rw [hs]; exact toNat_toUInt32_of_lt hcur
    have hR := ih (fun x hx => hlast x (by
        rw [List.getLast?_cons]; cases hr : rest.getLast? with
        | none => rw [hr] at hx; cases hx
        | some y => rw [hr] at hx; exact hx))
      (fun hr => by subst hr; exact congrArg UInt32.toNat (hlast sl rfl)) (by rw [hend]; exact hrun.strides.tail hstr hj')
    exact .cons hstart (by show _ < sl.endPc.toNat; omega) (by show Strides ir cur sl.endPc.toNat; rw [hend]; exact hrun.strides) hR

/-- What is known of slice `sl` of planned block `i`. -/
structure SliceAt (ir : PackedIrProg) (cfg : CfgSummary) (i : Nat) (sl : MachSlice) : Prop where
  kind  : MachPlanWindowProofs.Kind ir sl
  cover : Covered ir sl
  lt    : sl.startPc.toNat < sl.endPc.toNat
  walk  : Strides ir sl.startPc.toNat sl.endPc.toNat
  le    : sl.endPc.toNat ≤ (buildMachPlan ir cfg).blocks[i]!.endPc.toNat
  num   : sl.endPc.toNat ≤ ir.numSlots
  from_ : Strides ir (buildMachPlan ir cfg).blocks[i]!.startPc.toNat sl.startPc.toNat

theorem cover_direct {s e : Nat} {gs : List Access} (C : Cover (directView ir) s e gs) : Cover ir s e gs := fun j x h1 h2 h3 => by
  have to : ∀ {a b}, Strides ir a b → Strides (directView ir) a b := fun h => MachPlanSliceProofs.Strides.congr (ir := directView ir) (ir' := ir) (fun _ => rfl) h
  obtain ⟨g, hg, hi, hf⟩ := C j x (to h1) h2 h3
  exact ⟨g, hg, hi, fun i h4 h5 => hf i (to h4) h5⟩

theorem covered_direct {sl : MachSlice} (C : MachPlanWindowProofs.Covered (directView ir) sl) : MachPlanWindowProofs.Covered ir sl := by
  unfold MachPlanWindowProofs.Covered at C ⊢
  split <;> rename_i h <;> rw [h] at C
  · trivial
  · exact cover_direct C
  · exact cover_direct C

theorem slice_at (wf : TargetIrWf ir) (F : HeadsWf ir) {i : Nat} (hi : i < (buildMachPlan ir cfg).blocks.size) {sl : MachSlice}
    (hsl : sl ∈ (buildMachPlan ir cfg).blocks[i]!.slices.toList) : SliceAt ir cfg i sl := by
  have hm := Array.getElem_mem_toList hi
  rw [← getElem!_pos _ i hi] at hm
  have B := planned_bounds ir cfg wf.numSlots_lt _ hm
  have S := buildMachPlan_blockSlices ir cfg _ hm
  have str := B.strides F wf.operands
  obtain ⟨r1, r2, r3, r4, r5⟩ := chain_ranges S.chain str sl hsl
  have hle := B.le
  refine ⟨planned_kinds ir cfg (fun b hb pc h1 h2 => ?_) _ hm sl hsl, covered_direct (buildMachPlan_covered ir cfg _ hm sl hsl).1, r2, r5, r3, by omega, r4⟩
  have B' := planned_bounds ir cfg wf.numSlots_lt b hb
  exact wf.fits pc (Nat.lt_of_lt_of_le h2 B'.le)

theorem local_guards (sl : MachSlice) : guardsOfKind (X64Stream.localSlice sl).kind = guardsOfKind sl.kind := by
  unfold X64Stream.localSlice
  cases sl.kind <;> rfl

theorem local_plain {sl : MachSlice} : (X64Stream.localSlice sl).kind = .plain ↔ sl.kind = .plain := by
  unfold X64Stream.localSlice
  cases sl.kind <;> constructor <;> intro h <;> first | rfl | (cases h; done)

/-- What a guarded slice holds, behind the guards of its copy in the layout. -/
theorem SliceAt.held (wf : TargetIrWf ir) {i : Nat} {sl : MachSlice} (A : SliceAt ir cfg i sl) (hk : sl.kind ≠ .plain) (head : (winInfo ir sl.startPc.toNat).isSome = true)
    (M : Made ir sl.startPc.toNat sl.endPc.toNat (guardsOfKind sl.kind)) : Held ir (X64Stream.localSlice sl) (X64Stream.localSlice sl).kind := by
  have := held_of wf A.lt A.num (local_guards sl) A.cover hk head M
  exact ⟨this.ops, this.access, this.head, this.bases, this.good, this.differ, this.writes⟩

/-- A slice made for a comparison is one. -/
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

/-- The slices of the layout are those of the plan, or stand for plain ones. -/
theorem laid (wf : TargetIrWf ir) (F : HeadsWf ir) : X64Xmm.Laid ir (drvInp (buildMachPlan ir cfg)).headers.size (drvInp (buildMachPlan ir cfg)).block := by
  have hsz : (drvInp (buildMachPlan ir cfg)).headers.size = (buildMachPlan ir cfg).blocks.size := ofPlan_headers_size _
  have at_ : ∀ i, i < (buildMachPlan ir cfg).blocks.size → ((drvInp (buildMachPlan ir cfg)).block i).startPc = (buildMachPlan ir cfg).blocks[i]!.startPc ∧
      ((drvInp (buildMachPlan ir cfg)).block i).endPc = (buildMachPlan ir cfg).blocks[i]!.endPc := fun i hi => by
    rw [show (drvInp (buildMachPlan ir cfg)).block i = _ from ofPlan_block _ i hi]; exact ⟨rfl, rfl⟩
  have facts : ∀ i, i < (buildMachPlan ir cfg).blocks.size → Bounds ir (buildMachPlan ir cfg).blocks[i]!.startPc.toNat (buildMachPlan ir cfg).blocks[i]!.endPc.toNat ∧
      BlockSlices ir (buildMachPlan ir cfg).blocks[i]! := fun i hi => by
    have hm := Array.getElem_mem_toList hi
    rw [← getElem!_pos _ i hi] at hm
    exact ⟨planned_bounds ir cfg wf.numSlots_lt _ hm, buildMachPlan_blockSlices ir cfg _ hm⟩
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi sl hsl => ?_, fun i j hi hj hne => ofPlan_blocks_disjoint ir cfg wf.numSlots_lt hne hi hj⟩
  all_goals
    rw [hsz] at hi
    obtain ⟨e1, e2⟩ := at_ i hi
    obtain ⟨B, S⟩ := facts i hi
  · rw [e1, e2]
    unfold X64Xmm.slicesOf
    split
    · exact .cons (congrArg UInt32.toNat e1) (by show _ < ((drvInp (buildMachPlan ir cfg)).block i).endPc.toNat; rw [e2]; exact B.lt)
        (by show Strides ir _ ((drvInp (buildMachPlan ir cfg)).block i).endPc.toNat; rw [e2]; exact B.strides F wf.operands) (by
          show X64Xmm.Row ir ((drvInp (buildMachPlan ir cfg)).block i).endPc.toNat _ []; rw [e2]; exact .nil _)
    · rename_i hne
      have h := (planned_slices (ir := ir) (cfg := cfg) hi).resolve_left fun h => hne (Array.isEmpty_iff.mpr (Array.toList_eq_nil_iff.mp h.1))
      rw [h]
      exact chain_row S.chain S.last (fun h => absurd h S.nonempty) (B.strides F wf.operands)
  · rw [e1, e2]; exact B.lt
  · rw [e2]; exact B.le
  · unfold X64Xmm.slicesOf at hsl
    split at hsl
    · rw [List.mem_singleton.mp hsl]; trivial
    · rename_i hne
      have h := (planned_slices (ir := ir) (cfg := cfg) hi).resolve_left fun h => hne (Array.isEmpty_iff.mpr (Array.toList_eq_nil_iff.mp h.1))
      rw [h] at hsl
      obtain ⟨sl', h', rfl⟩ := List.mem_map.mp hsl
      have A := slice_at wf F hi h'
      cases A.kind with
      | plain hk => rw [local_plain.mpr hk]; trivial
      | key id hk =>
        obtain ⟨wa, wb, r2, r3, a0, a1, a, b, w3, t3, oa, da, w1, t1, ob, db, hop, e3, e4, hne', hk'⟩ := key_slot wf (by have := A.lt; have := A.num; omega) hk
        have hw := operands_pubkey wf.operands (by have := A.lt; have := A.num; omega) hop
        have fit : ∀ {w : UInt8}, w.toNat < 2 → w = 0 ∨ w = 1 := fun h => win_slot (by simpa [winSlotOk] using h)
        unfold X64Stream.localSlice
        rw [hk']
        exact ⟨fit hw.1, fit hw.2, hne'⟩
      | guarded hk head made =>
        have T := A.held wf hk head made
        generalize (X64Stream.localSlice sl').kind = k at T
        cases k with
        | plain => trivial
        | guarded1 g => exact (T.good g (List.mem_singleton_self _)).1
        | guarded2 a b => exact ⟨(T.good a List.mem_cons_self).1, (T.good b (List.mem_cons_of_mem _ (List.mem_singleton_self _))).1, T.differ a b rfl⟩

/-- What the vector plan says of block `i`. -/
theorem view (wf : TargetIrWf ir) (F : HeadsWf ir) {i : Nat} (hi : i < (buildMachPlan ir cfg).blocks.size) :
    X64Xmm.BlockView ir (Kept ir) (drvEdges ir (drvInp (buildMachPlan ir cfg))) i ((drvInp (buildMachPlan ir cfg)).block i) (hintAt ir (buildMachPlan ir cfg)) (certsAt ir (buildMachPlan ir cfg)) :=
  X64Xmm.plan_view (laid wf F) (fun _ _ _ hq h => kept_of wf hq h) (by rw [show (drvInp (buildMachPlan ir cfg)).headers.size = _ from ofPlan_headers_size _]; exact hi)

/-- A block the vector plan leaves out: it hands checks on, or takes them, or is a loop the emitter unrolls. -/
theorem apart_iff {plan : MachPlan} {i : Nat} : X64Xmm.apart ir (drvEdges ir (drvInp plan)) i ((drvInp plan).block i) = true ↔
    (drvEdges ir (drvInp plan))[i]!.reuseNext = true ∨ (0 < i ∧ (drvEdges ir (drvInp plan))[i - 1]!.reuseNext = true) ∨
      (LoopSuperblock.select? ir ((drvInp plan).block i) (drvEdges ir (drvInp plan))[i]!.kind none).isSome = true := by
  unfold X64Xmm.apart
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc]

/-- Its first slice has the kind the table of edges says. -/
theorem kind_at {plan : MachPlan} {i : Nat} (h : (drvEdges ir (drvInp plan))[i]!.reuseNext = false) : kindAt ir (drvInp plan) i = WindowEdges.firstKind ((drvInp plan).block i) := by
  unfold kindAt; rw [h]; rfl

/-- One that takes checks starts with the slice the edge speaks of. -/
theorem kind_taken {plan : MachPlan} {i : Nat} {k : SliceKind} (E : WindowEdges.Edge ir ((drvInp plan).block i) ((drvInp plan).block (i + 1)) (drvEdges ir (drvInp plan))[i + 1]!.kind k) :
    kindAt ir (drvInp plan) (i + 1) = (drvEdges ir (drvInp plan))[i + 1]!.kind := by
  unfold kindAt
  cases h : (drvEdges ir (drvInp plan))[i + 1]!.reuseNext with
  | true => rfl
  | false =>
    rcases (edges_all ir (drvInp plan) (i + 1)).2 h with e | e
    · exact absurd e (eligible_ok E.okReq).1
    · exact e.symm

theorem routed_reuse {plan : MachPlan} {i : Nat} (h : routedAt ir (drvInp plan) i = true) : (drvEdges ir (drvInp plan))[i]!.reuseNext = true := by
  unfold routedAt at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

theorem takes_reuse {plan : MachPlan} {i : Nat} (h : takesB ir plan i = true) : 0 < i ∧ (drvEdges ir (drvInp plan))[i - 1]!.reuseNext = true := by
  unfold takesB at h
  rw [Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨by omega, routed_reuse h.2⟩

theorem cond_jcc (wf : TargetIrWf ir) {q : Nat} (hq : q < ir.numSlots) (h : WindowEdges.isConditional (ir.getSlot q) = true) :
    (∃ off, X64BlockRun.JccOp (ir.getSlot q) off) ∧ (ir.getSlot q).maxCu = 1 := by
  have hw := wf.operands q hq
  revert h hw
  cases ir.getSlot q <;> intro h hw <;> first
    | (cases h; done)
    | (simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
       first
         | exact ⟨⟨_, .imm64 _ _ _ _ (reg_lt hw.1)⟩, rfl⟩
         | exact ⟨⟨_, .imm32 _ _ _ _ (reg_lt hw.1)⟩, rfl⟩
         | exact ⟨⟨_, .reg64 _ _ _ _ (reg_lt hw.1.1) (reg_lt hw.1.2)⟩, rfl⟩
         | exact ⟨⟨_, .reg32 _ _ _ _ (reg_lt hw.1.1) (reg_lt hw.1.2)⟩, rfl⟩)

/-- **One slice of a planned block is covered.** -/
theorem slice_ok (wf : TargetIrWf ir) (F : HeadsWf ir) {i : Nat} (hi : i < (buildMachPlan ir cfg).blocks.size)
    (hne : ((drvInp (buildMachPlan ir cfg)).block i).slices.isEmpty = false) {sl : MachSlice} (hsl : sl ∈ (buildMachPlan ir cfg).blocks[i]!.slices.toList) :
    SliceOk ir (buildMachPlan ir cfg) i (fastOf ir) (SlotQ ir (buildMachPlan ir cfg) (fastOf ir)) (X64Stream.localSlice sl) := by
  have A := slice_at wf F hi hsl
  have V := view (cfg := cfg) wf F hi
  have hm := Array.getElem_mem_toList hi
  rw [← getElem!_pos _ i hi] at hm
  have B := planned_bounds ir cfg wf.numSlots_lt _ hm
  have S := buildMachPlan_blockSlices ir cfg _ hm
  have str := B.strides F wf.operands
  have hle := B.le
  have hcost := (buildMachPlan_cu_toNat ir cfg _ hm (by have := (buildMachPlan_blockCuSum_le ir cfg _ hm).2.2.2; have := wf.slots_lt; omega)).1
  have eb := ofPlan_block (buildMachPlan ir cfg) i hi
  have eS : ((drvInp (buildMachPlan ir cfg)).block i).startPc = (buildMachPlan ir cfg).blocks[i]!.startPc := by rw [show (drvInp (buildMachPlan ir cfg)).block i = _ from eb]; rfl
  have eE : ((drvInp (buildMachPlan ir cfg)).block i).endPc = (buildMachPlan ir cfg).blocks[i]!.endPc := by rw [show (drvInp (buildMachPlan ir cfg)).block i = _ from eb]; rfl
  have eM : ((drvInp (buildMachPlan ir cfg)).block i).blockMaxCu.toNat = blockCuSum ir (buildMachPlan ir cfg).blocks[i]!.startPc.toNat (buildMachPlan ir cfg).blocks[i]!.endPc.toNat := by
    rw [show (drvInp (buildMachPlan ir cfg)).block i = _ from eb, localBlock_blockMaxCu, hcost]
  have PS := (planned_slices (ir := ir) (cfg := cfg) hi).resolve_left fun h => by rw [Array.isEmpty_iff.mpr (Array.toList_eq_nil_iff.mp h.1)] at hne; cases hne
  have ho := chain_order S.chain str
  -- the first slice
  obtain ⟨x, l, hx⟩ : ∃ x l, (buildMachPlan ir cfg).blocks[i]!.slices.toList = x :: l := by
    cases h : (buildMachPlan ir cfg).blocks[i]!.slices.toList with
    | nil => exact absurd h S.nonempty
    | cons x l => exact ⟨x, l, rfl⟩
  have ex : ((drvInp (buildMachPlan ir cfg)).block i).slices[0]! = X64Stream.localSlice x := by rw [← Array.getElem!_toList, PS, hx]; rfl
  have xs : x.startPc.toNat = (buildMachPlan ir cfg).blocks[i]!.startPc.toNat ∧ x.cuConsumedBefore = 0 := by
    have ch := S.chain
    rw [hx] at ch
    cases ch with
    | cons hcur _ _ hs _ hcb => exact ⟨by rw [hs]; exact toNat_toUInt32_of_lt hcur, hcb⟩
  have first : (opensB (buildMachPlan ir cfg) i (X64Stream.localSlice sl)) = true → sl = x := fun h => by
    have h : sl.startPc = (buildMachPlan ir cfg).blocks[i]!.startPc := (beq_iff_eq.mp h).trans eS
    rw [hx] at hsl ho
    rcases List.mem_cons.mp hsl with e | hl
    · exact e
    · exfalso
      have a1 := (List.pairwise_cons.mp ho).1 sl hl
      have a2 := (slice_at (cfg := cfg) wf F hi (sl := x) (by rw [hx]; exact List.mem_cons_self)).lt
      rw [h] at a1; omega
  have k0 : ∀ {k : SliceKind}, (opensB (buildMachPlan ir cfg) i (X64Stream.localSlice sl) = false → (X64Stream.localSlice sl).kind = k) →
      (opensB (buildMachPlan ir cfg) i (X64Stream.localSlice sl) = true → kindAt ir (drvInp (buildMachPlan ir cfg)) i = k) → slKind ir (buildMachPlan ir cfg) i (X64Stream.localSlice sl) = k := fun {k} h1 h2 => by
    unfold slKind
    change (if opensB (buildMachPlan ir cfg) i (X64Stream.localSlice sl) = true then _ else _) = k
    split
    · rename_i h; exact h2 h
    · rename_i h; exact h1 (Bool.not_eq_true _ ▸ h)
  have fk : opensB (buildMachPlan ir cfg) i (X64Stream.localSlice sl) = true → WindowEdges.firstKind ((drvInp (buildMachPlan ir cfg)).block i) = (X64Stream.localSlice sl).kind := fun h => by
    unfold WindowEdges.firstKind; rw [hne, ex, first h]; rfl
  -- the slots of a slice left out
  have quiet : X64Xmm.apart ir (drvEdges ir (drvInp (buildMachPlan ir cfg))) i ((drvInp (buildMachPlan ir cfg)).block i) = true → ∀ q, (buildMachPlan ir cfg).blocks[i]!.startPc.toNat ≤ q → q ≤ (buildMachPlan ir cfg).blocks[i]!.endPc.toNat →
      (q < (buildMachPlan ir cfg).blocks[i]!.endPc.toNat → hintAt ir (buildMachPlan ir cfg) q = {}) ∧ certsAt ir (buildMachPlan ir cfg) q = [] := fun ha q h1 h2 => by
    obtain ⟨o1, o2⟩ := V.out ha
    rw [eS, eE] at o1
    rw [eE] at o2
    by_cases e : q = (buildMachPlan ir cfg).blocks[i]!.endPc.toNat
    · exact ⟨fun h => by omega, by rw [e]; exact o2⟩
    · have := o1 q h1 (by omega); exact ⟨fun _ => this.1, this.2⟩
  have hfrom := A.from_.le
  have hAle := A.le
  have hAlt := A.lt
  have hAnum := A.num
  -- what the vector plan says of the slice behind the guards of kind `k`
  have rule : ∀ k : SliceKind, k ≠ .plain → (X64Xmm.apart ir (drvEdges ir (drvInp (buildMachPlan ir cfg))) i ((drvInp (buildMachPlan ir cfg)).block i) = false → k = (X64Stream.localSlice sl).kind) →
      ∃ D E, SliceRule ir (Kept ir) ((drvInp (buildMachPlan ir cfg)).block i) { X64Stream.localSlice sl with kind := k } (hintAt ir (buildMachPlan ir cfg)) (certsAt ir (buildMachPlan ir cfg)) D E := fun k hk h => by
    cases ha : X64Xmm.apart ir (drvEdges ir (drvInp (buildMachPlan ir cfg))) i ((drvInp (buildMachPlan ir cfg)).block i) with
    | true =>
      refine ⟨[], [], quiet_slice (sl := { X64Stream.localSlice sl with kind := k }) (fun q h1 h2 => ?_) A.lt A.walk (quiet ha _ (by show _ ≤ sl.endPc.toNat; omega) A.le).2⟩
      change sl.startPc.toNat ≤ q at h1; change q < sl.endPc.toNat at h2
      have := quiet ha q (by omega) (by omega)
      exact ⟨this.1 (by omega), this.2⟩
    | false =>
      have := V.slices ha (X64Stream.localSlice sl) (by
        unfold X64Xmm.slicesOf
        rw [hne, PS]; exact List.mem_map_of_mem hsl)
      unfold X64Xmm.SliceView at this
      rw [← h ha, ite_eq_right hk] at this
      obtain ⟨D, E, R⟩ := this
      rw [h ha]; exact ⟨D, E, R⟩
  have opensRoute : slRoute ir (buildMachPlan ir cfg) i (X64Stream.localSlice sl) ≠ none → opensB (buildMachPlan ir cfg) i (X64Stream.localSlice sl) = true ∧ (drvEdges ir (drvInp (buildMachPlan ir cfg)))[i]!.reuseNext = true := fun h => by
    cases h' : (opensB (buildMachPlan ir cfg) i (X64Stream.localSlice sl) && routedAt ir (drvInp (buildMachPlan ir cfg)) i) with
    | false => exact absurd (route_none.mpr h') h
    | true => obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h'; exact ⟨h1, routed_reuse h2⟩
  have opensBody : slBody ir (buildMachPlan ir cfg) i (X64Stream.localSlice sl) ≠ none → opensB (buildMachPlan ir cfg) i (X64Stream.localSlice sl) = true ∧ 0 < i ∧ (drvEdges ir (drvInp (buildMachPlan ir cfg)))[i - 1]!.reuseNext = true := fun h => by
    cases h' : (opensB (buildMachPlan ir cfg) i (X64Stream.localSlice sl) && takesB ir (buildMachPlan ir cfg) i) with
    | false => exact absurd (body_none.mpr h') h
    | true => obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h'; exact ⟨h1, takes_reuse h2⟩
  -- the edge out of the block and the one into it
  have out : (drvEdges ir (drvInp (buildMachPlan ir cfg)))[i]!.reuseNext = true → WindowEdges.Edge ir ((drvInp (buildMachPlan ir cfg)).block i) ((drvInp (buildMachPlan ir cfg)).block (i + 1))
      (drvEdges ir (drvInp (buildMachPlan ir cfg)))[i + 1]!.kind (drvEdges ir (drvInp (buildMachPlan ir cfg)))[i]!.kind := fun h => (edges_spec _ _ h).2
  have loadsOnly : ∀ {k : SliceKind}, WindowEdges.cleanLoads ir k x.startPc.toNat (x.endPc.toNat - x.startPc.toNat) = true → opensB (buildMachPlan ir cfg) i (X64Stream.localSlice sl) = true →
      ∃ ws w d b o dl, ir.getSlot sl.startPc.toNat = .fastWinLoad ws w d b o dl := fun h h' => by
    have e := first h'
    obtain ⟨ws, w, d, b, o, dl, hop, -⟩ := loads_at h x.startPc.toNat (Nat.le_refl _) (by rw [e] at hAlt; omega)
    exact ⟨ws, w, d, b, o, dl, by rw [e]; exact hop⟩
  have outLoads : (drvEdges ir (drvInp (buildMachPlan ir cfg)))[i]!.reuseNext = true → WindowEdges.cleanLoads ir (drvEdges ir (drvInp (buildMachPlan ir cfg)))[i]!.kind x.startPc.toNat (x.endPc.toNat - x.startPc.toNat) = true := fun h => by
    have := (out h).loads; rw [ex] at this; exact this
  have inLoads : 0 < i → (drvEdges ir (drvInp (buildMachPlan ir cfg)))[i - 1]!.reuseNext = true → WindowEdges.cleanLoads ir (drvEdges ir (drvInp (buildMachPlan ir cfg)))[i]!.kind x.startPc.toNat (x.endPc.toNat - x.startPc.toNat) = true := fun h0 h => by
    have := (edges_spec _ _ h).2.loads'
    rw [show i - 1 + 1 = i by omega, ex] at this; exact this
  cases A.kind with
  | plain hk head ops =>
    have hr : opensB (buildMachPlan ir cfg) i (X64Stream.localSlice sl) = true → (drvEdges ir (drvInp (buildMachPlan ir cfg)))[i]!.reuseNext = false := fun h => Bool.eq_false_iff.mpr fun h' => by
      obtain ⟨ws, w, d, b, o, dl, hop⟩ := loadsOnly (outLoads h') h
      have := (ops _ (.refl _) A.lt).1
      rw [winInfo_load hop] at this; cases this
    refine .plain (k0 (fun _ => local_plain.mpr hk) fun h => by rw [kind_at (hr h), fk h]; exact local_plain.mpr hk) fun q h1 h2 => ?_
    change Strides ir sl.startPc.toNat q at h1; change q < sl.endPc.toNat at h2
    obtain ⟨o1, o2⟩ := ops q h1 h2
    have hq : q < ir.numSlots := by omega
    have hkey : (ir.getSlot q).isKey = false := Bool.eq_false_iff.mpr fun hk' => by
      have T := wf.tails q hq
      generalize hop : ir.getSlot q = op at hk' T
      cases op with
      | macroOp k' sp ct ca wa wb r2 r3 a0 a1 =>
        cases k' <;> first | (cases hk'; done) | skip
        by_cases e : q = sl.startPc.toNat
        · subst e
          obtain ⟨-, a, b, _, _, _, _, _, _, _, _, _, e1, -, e3, -⟩ := T
          have := head 0
          rw [pubkey_guards (id := 0) hop e3 e1] at this; cases this
        · exact (o2 (by have := h1.le; omega)).slot hop
      | _ => cases hk'
    have R : ∃ D' : List Cert, SlotRule (Kept ir) (ir.getSlot q) (hintAt ir (buildMachPlan ir cfg) q).frame (certsAt ir (buildMachPlan ir cfg) q) D' ∧ ∀ c ∈ certsAt ir (buildMachPlan ir cfg) (q + (ir.getSlot q).slotStride), c ∈ D' := by
      cases ha : X64Xmm.apart ir (drvEdges ir (drvInp (buildMachPlan ir cfg))) i ((drvInp (buildMachPlan ir cfg)).block i) with
      | true =>
        have hq' := h1.le
        have hend := strides_first (h1.tail A.walk (Nat.le_of_lt h2)) h2
        have := quiet ha q (by omega) (by omega)
        refine ⟨[], by rw [this.1 (by omega), this.2]; exact ⟨.inl rfl, (fun _ h => by cases h), (fun _ h => by cases h), .inl rfl⟩, ?_⟩
        rw [(quiet ha (q + (ir.getSlot q).slotStride) (by omega) (by omega)).2]; exact fun _ h => h
      | false =>
        have := V.slices ha (X64Stream.localSlice sl) (by
          unfold X64Xmm.slicesOf
          rw [hne, PS]; exact List.mem_map_of_mem hsl)
        unfold X64Xmm.SliceView at this
        rw [ite_eq_left (local_plain.mpr hk)] at this
        exact this q h1 h2
    obtain ⟨D', r1, r2⟩ := R
    exact simple_of wf hq (no_access wf hq o1) hkey r1 r2
  | key id hk =>
    obtain ⟨wa, wb, r2, r3, a0, a1, a, b, w3, t3, oa, da, w1, t1, ob, db, hop, e3, e4, hne', hk'⟩ := key_slot wf (by omega) hk
    have noLoad : ∀ {k : SliceKind}, WindowEdges.cleanLoads ir k x.startPc.toNat (x.endPc.toNat - x.startPc.toNat) = true → opensB (buildMachPlan ir cfg) i (X64Stream.localSlice sl) = true → False := fun h h' => by
      obtain ⟨_, _, _, _, _, _, h⟩ := loadsOnly h h'
      rw [hop] at h; cases h
    have hr : opensB (buildMachPlan ir cfg) i (X64Stream.localSlice sl) = true → (drvEdges ir (drvInp (buildMachPlan ir cfg)))[i]!.reuseNext = false :=
      fun h => Bool.eq_false_iff.mpr fun h' => noLoad (outLoads h') h
    have hw := operands_pubkey wf.operands (show sl.startPc.toNat < ir.numSlots by omega) hop
    have fit : ∀ {w : UInt8}, w.toNat < 2 → w = 0 ∨ w = 1 := fun h => win_slot (by simpa [winSlotOk] using h)
    have G0 := spanGuard_covers 0 wa false a oa 8 a0.toUInt16 32 (by decide) (by decide)
    have G1 := spanGuard_covers 0 wb false b ob 0 (a0 >>> 16).toUInt16 32 (by decide) (by decide)
    dsimp only at G0 G1
    have ek : (X64Stream.localSlice sl).kind = .guarded2 (spanGuard 0 wa false a oa 8 a0.toUInt16 32) (spanGuard 0 wb false b ob 0 (a0 >>> 16).toUInt16 32) := by
      unfold X64Stream.localSlice; rw [hk']; rfl
    generalize spanGuard 0 wa false a oa 8 a0.toUInt16 32 = g0 at G0 ek
    generalize spanGuard 0 wb false b ob 0 (a0 >>> 16).toUInt16 32 = g1 at G1 ek
    obtain ⟨b0, s0, -, m0, z0⟩ := G0
    obtain ⟨b1, s1, -, m1, z1⟩ := G1
    have d0 := X64OpSimWinMacro.low16_toNat a0
    have d1 := X64OpSimWinMacro.high16_toNat a0
    have l0 := a0.toUInt16.toNat_lt
    have l1 := (a0 >>> 16).toUInt16.toNat_lt
    have hK : slKind ir (buildMachPlan ir cfg) i (X64Stream.localSlice sl) = .guarded2 g0 g1 := k0 (fun _ => ek) fun h => by rw [kind_at (hr h), fk h]; exact ek
    obtain ⟨D, E, R⟩ := rule (.guarded2 g0 g1) (fun h => nomatch h) fun _ => ek.symm
    have good : ∀ g ∈ guardsOf (.guarded2 g0 g1), (g.winSlot = 0 ∨ g.winSlot = 1) ∧ g.baseReg.toNat < 11 ∧ 0 < g.span.toNat ∧ g.span.toNat < 2 ^ 31 := fun g hg => by
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨by rw [s0]; exact fit hw.1, by rw [b0]; exact reg_lt (base_ok wf.toPackedIrWf wf.operands e3), by omega, by omega⟩
      · rw [List.mem_singleton.mp hg]
        exact ⟨by rw [s1]; exact fit hw.2, by rw [b1]; exact reg_lt (base_ok wf.toPackedIrWf wf.operands e4), by omega, by omega⟩
    have hH := headOk_of (plan := buildMachPlan ir cfg) (i := i) (sl := X64Stream.localSlice sl) hK (g0 := g0) (g1 := some g1) rfl good (fun _ _ e => by cases e; rw [s0, s1]; exact hne') R.guards
    -- it is all of its slice, and the last of its block
    have e16 : (ir.getSlot sl.startPc.toNat).slotStride = 16 := by rw [hop]; rfl
    have hblk := B.ends F wf.operands A.from_ (by omega) (by rw [hop]; rfl)
    have hst := strides_first A.walk A.lt
    rw [e16] at hblk hst
    have hstop : sl.endPc.toNat = sl.startPc.toNat + 16 := by omega
    refine .pubkey g0 g1
      { toHeadOk := hH
        body := body_none.mpr ?_
        route := route_none.mpr ?_
        op := ⟨r2, r3, a0, a1, ?_, ⟨w3, t3, oa, da, ?_, ?_⟩, ⟨w1, t1, ob, db, ?_, ?_⟩, ?_, ?_⟩
        stop := hstop
        last := by rw [eE]; show sl.endPc.toNat = _; omega
        bare := X64Native.windowless wf
        certs := ?_
        repair := fun f hf => ?_ }
    · refine Bool.eq_false_iff.mpr fun h => ?_
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h3, h4⟩ := takes_reuse h2
      exact noLoad (inLoads h3 h4) h1
    · refine Bool.eq_false_iff.mpr fun h => ?_
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      exact noLoad (outLoads (routed_reuse h2)) h1
    · rw [s0, s1]; exact hop
    · rw [b0]; exact e3
    · omega
    · rw [b1]; exact e4
    · omega
    · omega
    · omega
    · obtain ⟨D', w1, w2, -⟩ := R.slots _ (.refl _) A.lt
      have hD : D' = [] := w1.carried.resolve_right fun h => by
        change carries (ir.getSlot sl.startPc.toNat) = true at h
        rw [hop] at h; cases h
      change ∀ c ∈ certsAt ir (buildMachPlan ir cfg) (sl.startPc.toNat + (ir.getSlot sl.startPc.toNat).slotStride), c ∈ D' at w2
      rw [e16, ← hstop, hD] at w2
      exact List.eq_nil_iff_forall_not_mem.mpr fun c hc => by have := w2 c hc; cases this
    · have hl := R.loads
      change (hintAt ir (buildMachPlan ir cfg) sl.startPc.toNat).repair = _ at hl
      change f ∈ (hintAt ir (buildMachPlan ir cfg) sl.startPc.toNat).repair at hf
      rw [hl] at hf
      have h2 := R.copies _ _ (mem_frames.mp hf)
      exact ⟨h2.1.1, by omega, h2.1.2⟩
  | guarded hk head made =>
    have T := A.held wf hk head made
    have hkl : (X64Stream.localSlice sl).kind ≠ .plain := fun h => hk (local_plain.mp h)
    -- certificates of a block another one jumps into
    have bare : ∀ gs, slBody ir (buildMachPlan ir cfg) i (X64Stream.localSlice sl) ≠ none → innerCerts ir (buildMachPlan ir cfg) (X64Stream.localSlice sl) gs (X64Stream.localSlice sl).startPc.toNat = [] := fun gs h => by
      obtain ⟨-, h1, h2⟩ := opensBody h
      have := quiet (apart_iff.mpr (.inr (.inl ⟨h1, h2⟩))) sl.startPc.toNat (by omega) (by omega)
      unfold innerCerts
      rw [ite_eq_left rfl]
      change behindGuards (hintAt ir (buildMachPlan ir cfg) sl.startPc.toNat) gs (certsAt ir (buildMachPlan ir cfg) sl.startPc.toNat) = []
      rw [this.1 (by omega), this.2]
      unfold behindGuards
      rw [List.filter_nil, List.nil_append, List.flatMap_eq_nil_iff]
      intro g _
      unfold savedCert saveOf
      split <;> rfl
    by_cases hre : opensB (buildMachPlan ir cfg) i (X64Stream.localSlice sl) = true ∧ (drvEdges ir (drvInp (buildMachPlan ir cfg)))[i]!.reuseNext = true
    · -- it hands its checks on, with wider guards
      obtain ⟨h1, h2⟩ := hre
      have Ed := out h2
      have esx := first h1
      obtain ⟨-, n2, n3⟩ := eligible_ok Ed.ok
      have hke : kindAt ir (drvInp (buildMachPlan ir cfg)) i = (drvEdges ir (drvInp (buildMachPlan ir cfg)))[i]!.kind := by unfold kindAt; rw [h2]; rfl
      have hload := outLoads h2
      rw [← esx] at hload
      have hcov := Ed.covers
      rw [ex, ← esx] at hcov
      have T' := held_wide T hcov Ed.ok hload
      obtain ⟨D, E, R⟩ := rule _ (eligible_ok Ed.ok).1 fun h => by rw [apart_iff.mpr (.inl h2)] at h; cases h
      refine guarded_ok wf (k0 (fun h => by rw [h1] at h; cases h) fun _ => hke) (eligible_ok Ed.ok).1 A.lt A.walk A.num T' R (fun _ => ?_) (bare _)
      -- the branch behind it
      have hsz := Ed.two
      obtain ⟨y, hl⟩ : ∃ y, l = [y] := by
        have : ((drvInp (buildMachPlan ir cfg)).block i).slices.toList.length = 2 := by rw [Array.length_toList]; exact hsz
        rw [PS, hx, List.map_cons, List.length_cons, List.length_map] at this
        match l, this with
        | [y], _ => exact ⟨y, rfl⟩
      have ey : ((drvInp (buildMachPlan ir cfg)).block i).slices[1]! = X64Stream.localSlice y := by rw [← Array.getElem!_toList, PS, hx, hl]; rfl
      have m1 := Ed.meets; have m2 := Ed.ends; have m3 := Ed.one; have m4 := Ed.branch
      rw [ey] at m1 m2 m3 m4
      rw [ex, ← esx] at m1
      change sl.endPc = y.startPc at m1; change y.endPc = _ at m2; change y.startPc.toNat + 1 = y.endPc.toNat at m3; change WindowEdges.isConditional (ir.getSlot y.startPc.toNat) = true at m4
      rw [eE] at m2
      have hlast : sl.endPc.toNat + 1 = (buildMachPlan ir cfg).blocks[i]!.endPc.toNat := by rw [m1, m3, m2]
      rw [← m1] at m4
      obtain ⟨j1, j2⟩ := cond_jcc wf (show sl.endPc.toNat < ir.numSlots by omega) m4
      have hchild : kindAt ir (drvInp (buildMachPlan ir cfg)) (i + 1) = (drvEdges ir (drvInp (buildMachPlan ir cfg)))[i + 1]!.kind := kind_taken Ed
      have hi1 : i + 1 < (buildMachPlan ir cfg).blocks.size := by
        have := (edges_spec _ _ h2).1
        rwa [show (drvInp (buildMachPlan ir cfg)).headers.size = _ from ofPlan_headers_size _] at this
      have hstart : sl.startPc.toNat = (buildMachPlan ir cfg).blocks[i]!.startPc.toNat := by rw [esx]; exact xs.1
      exact
        { jcc := j1
          last := by rw [eE]; exact hlast
          cost := by
            rw [eM]
            change sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat + 1 = _
            have hstep : blockCuSum ir sl.endPc.toNat (buildMachPlan ir cfg).blocks[i]!.endPc.toNat = 1 := by
              rw [blockCuSum_of_lt ir (by omega), j2, blockCuSum_of_ge ir (by have := (ir.getSlot sl.endPc.toNat).slotStride_pos; omega)]
            have := blockCuSum_split str (A.from_.trans A.walk) A.le
            rw [← hstart] at this ⊢
            rw [this, hstep, show sl.cuConsumedBefore = 0 by rw [esx]; exact xs.2]
            show 0 + _ + 1 = _
            omega
          keeps := fun g hg q h3 h4 => loads_free hload (fun g hg => (small_ok (n2 g hg)).2.2.1) h3.le h4 g hg
          next := (congrArg UInt32.toNat Ed.next).symm
          some := Ed.some
          kind := by rw [hchild]; exact (eligible_ok Ed.okReq).1
          covers := fun g hg => by rw [hchild] at hg; exact covers_ok Ed.asks g hg
          light := fun g hg => by
            rw [hchild] at hg
            have hsm := (small_ok ((eligible_ok Ed.okReq).2.1 g hg)).1
            have hl2 := Ed.loads'
            have scan : sliceClobbersWinRegs ir ((drvInp (buildMachPlan ir cfg)).block (i + 1)).slices[0]!.startPc.toNat ((drvInp (buildMachPlan ir cfg)).block (i + 1)).slices[0]!.endPc.toNat = (false, false) := by
              refine scan_none (fun q h3 h4 => ?_) fun q h3 h4 => ?_
              · obtain ⟨_, _, _, _, _, _, hop, -⟩ := loads_at hl2 q h3.le (by have := h3.le; omega)
                rw [hop]; rfl
              · obtain ⟨_, _, _, _, _, _, hop, -⟩ := loads_at hl2 q h3.le (by have := h3.le; omega)
                rw [hop]; rfl
            unfold spills
            rw [hsm, scan]
            split <;> rfl }
    · -- behind its own guards
      have hK : slKind ir (buildMachPlan ir cfg) i (X64Stream.localSlice sl) = (X64Stream.localSlice sl).kind := k0 (fun _ => rfl) fun h => by
        rw [kind_at (Bool.eq_false_iff.mpr fun h' => hre ⟨h, h'⟩), fk h]
      obtain ⟨D, E, R⟩ := rule _ hkl fun _ => rfl
      exact guarded_ok wf hK hkl A.lt A.walk A.num T R (fun h => absurd (opensRoute h) hre) (bare _)

/-! ## 4. The program -/

/-- **Every block of a plan is covered**, its underfunded entry included. -/
theorem block_ok (wf : TargetIrWf ir) (F : HeadsWf ir) {i : Nat} (hi : i < (buildMachPlan ir cfg).blocks.size) :
    X64ProgramSim.BlockOk ir (buildMachPlan ir cfg) (fastOf ir) i ∧ ColdOk ir (buildMachPlan ir cfg) i := by
  have V := view (cfg := cfg) wf F hi
  have hm := Array.getElem_mem_toList hi
  rw [← getElem!_pos _ i hi] at hm
  have B := planned_bounds ir cfg wf.numSlots_lt _ hm
  have S := buildMachPlan_blockSlices ir cfg _ hm
  have str := B.strides F wf.operands
  have hle := B.le
  have eb := ofPlan_block (buildMachPlan ir cfg) i hi
  have eS : ((drvInp (buildMachPlan ir cfg)).block i).startPc = (buildMachPlan ir cfg).blocks[i]!.startPc := by rw [show (drvInp (buildMachPlan ir cfg)).block i = _ from eb]; rfl
  have eE : ((drvInp (buildMachPlan ir cfg)).block i).endPc = (buildMachPlan ir cfg).blocks[i]!.endPc := by rw [show (drvInp (buildMachPlan ir cfg)).block i = _ from eb]; rfl
  refine ⟨⟨?_, ?_, fun c hc => ?_, fun q h1 h2 => ⟨span_of wf (by omega), fun hf w dst off e => ?_⟩⟩, X64MacroTotal.coldOk_of_targetIrWf wf hle str⟩
  · -- a loop the emitter unrolls
    cases hl : loopOf ir (buildMachPlan ir cfg) i with
    | none => exact .inl rfl
    | some p =>
      right
      obtain ⟨sel, -, -, hg⟩ := LoopSuperblock.select_spec hl
      have hkp : kindAt ir (drvInp (buildMachPlan ir cfg)) i = .plain := by
        cases hk : kindAt ir (drvInp (buildMachPlan ir cfg)) i with
        | plain => rfl
        | guarded1 => rw [hk] at hg; cases hg
        | guarded2 => rw [hk] at hg; cases hg
      have hr : (drvEdges ir (drvInp (buildMachPlan ir cfg)))[i]!.reuseNext = false := Bool.eq_false_iff.mpr fun h => by
        have : kindAt ir (drvInp (buildMachPlan ir cfg)) i = (drvEdges ir (drvInp (buildMachPlan ir cfg)))[i]!.kind := by unfold kindAt; rw [h]; rfl
        exact (eligible_ok (edges_spec _ _ h).2.ok).1 (this.symm.trans hkp)
      have hin : ¬ (0 < i ∧ (drvEdges ir (drvInp (buildMachPlan ir cfg)))[i - 1]!.reuseNext = true) := fun ⟨h0, h⟩ => by
        have Ed := (edges_spec _ _ h).2
        have := kind_taken Ed
        rw [show i - 1 + 1 = i by omega] at this Ed
        exact (eligible_ok Ed.okReq).1 (this.symm.trans hkp)
      have hkE : (drvEdges ir (drvInp (buildMachPlan ir cfg)))[i]!.kind = .plain := by
        rcases (edges_all ir (drvInp (buildMachPlan ir cfg)) i).2 hr with h | h
        · exact h
        · rw [h, ← kind_at hr]; exact hkp
      have ha : X64Xmm.apart ir (drvEdges ir (drvInp (buildMachPlan ir cfg))) i ((drvInp (buildMachPlan ir cfg)).block i) = true := by
        refine apart_iff.mpr (.inr (.inr ?_))
        rw [hkE, ← hkp]
        exact Option.isSome_iff_exists.mpr ⟨p, hl⟩
      obtain ⟨o1, o2⟩ := V.out ha
      rw [eS, eE] at o1
      rw [eE] at o2
      have chain := sel.chain
      rw [eS, eE, hg] at chain
      refine ⟨hkp, hot_none (Bool.eq_false_iff.mpr fun h => hin (takes_reuse h)), Bool.eq_false_iff.mpr fun h => (by have := routed_reuse h; rw [hr] at this; cases this),
        fun q h1 h2 => ?_, (o1 _ (Nat.le_refl _) B.lt).2, o2⟩
      have plainOp : (ir.getSlot q).isAccess = false ∧ (ir.getSlot q).isKey = false := by
        have := chain_ops chain h1 h2
        revert this
        cases ir.getSlot q with
        | macroOp k => rintro (h | ⟨_, h⟩) <;> cases h
        | checkedWindow | fastWinLoad | fastWinStoreReg | fastWinStoreImm => rintro (h | ⟨_, h⟩) <;> cases h
        | _ => exact fun _ => ⟨rfl, rfl⟩
      refine plain_slot wf (by omega) plainOp.1 plainOp.2 ?_
      have h0 : (X64Xmm.hint (drvXmm ir (drvInp (buildMachPlan ir cfg))) q).frame = 0 := by
        rw [show X64Xmm.hint (drvXmm ir (drvInp (buildMachPlan ir cfg))) q = _ from (o1 q h1.le h2).1]
      unfold FrameHome; split <;> first | exact h0 | trivial
  · -- its slices
    cases hne : ((drvInp (buildMachPlan ir cfg)).block i).slices.isEmpty with
    | false => exact .inr ⟨rfl, slices_partition_of_plan ir cfg wf F hi hne fun sl hsl => slice_ok wf F hi hne hsl⟩
    | true =>
      refine .inl ⟨rfl, fun q h1 h2 => ?_⟩
      have hall := (planned_slices (ir := ir) (cfg := cfg) hi).resolve_right fun h => by
        rw [Array.isEmpty_iff.mp hne] at h
        exact S.nonempty (List.map_eq_nil_iff.mp h.symm)
      obtain ⟨sl, h3, h4, h5⟩ := chain_mem S.chain S.last S.nonempty str q h1 h2
      have A := slice_at (cfg := cfg) wf F hi h3
      have hq : q < ir.numSlots := by omega
      have hpl := hall.2 sl h3
      have ops : (ir.getSlot q).isAccess = false ∧ (ir.getSlot q).isKey = false := by
        cases A.kind with
        | guarded hk => exact absurd hpl hk
        | key id hk =>
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, h⟩ := key_slot wf (by have := A.lt; have := A.num; omega) hk
          rw [hpl] at h; cases h
        | plain hk head ops =>
          obtain ⟨o1, o2⟩ := ops q h4 h5
          refine ⟨no_access wf hq o1, Bool.eq_false_iff.mpr fun hk' => ?_⟩
          have T := wf.tails q hq
          generalize hop : ir.getSlot q = op at hk' T
          cases op with
          | macroOp k' sp ct ca wa wb r2 r3 a0 a1 =>
            cases k' <;> first | (cases hk'; done) | skip
            by_cases e : q = sl.startPc.toNat
            · subst e
              obtain ⟨-, a, b, _, _, _, _, _, _, _, _, _, e1, -, e3, -⟩ := T
              have := head 0
              rw [pubkey_guards (id := 0) hop e3 e1] at this; cases this
            · exact (o2 (by have := h4.le; omega)).slot hop
          | _ => cases hk'
      cases ha : X64Xmm.apart ir (drvEdges ir (drvInp (buildMachPlan ir cfg))) i ((drvInp (buildMachPlan ir cfg)).block i) with
      | true =>
        obtain ⟨o1, o2⟩ := V.out ha
        rw [eS, eE] at o1
        rw [eE] at o2
        have hend := strides_first (h1.tail str (Nat.le_of_lt h2)) h2
        have hz := o1 q h1.le h2
        refine simple_of wf hq ops.1 ops.2 (D := []) (by rw [hz.1, hz.2]; exact ⟨.inl rfl, (fun _ h => by cases h), (fun _ h => by cases h), .inl rfl⟩) ?_
        by_cases e : q + (ir.getSlot q).slotStride = (buildMachPlan ir cfg).blocks[i]!.endPc.toNat
        · rw [e, o2]; exact fun _ h => h
        · rw [(o1 _ (by have := h1.le; omega) (by omega)).2]; exact fun _ h => h
      | false =>
        have := V.slices ha ⟨((drvInp (buildMachPlan ir cfg)).block i).startPc, ((drvInp (buildMachPlan ir cfg)).block i).endPc, 0, ((drvInp (buildMachPlan ir cfg)).block i).blockMaxCu, .plain⟩ (by
          unfold X64Xmm.slicesOf; rw [hne]; exact List.mem_singleton_self _)
        unfold X64Xmm.SliceView at this
        rw [ite_eq_left rfl] at this
        obtain ⟨D', w1, w2⟩ := this q (by show Strides ir ((drvInp (buildMachPlan ir cfg)).block i).startPc.toNat q; rw [eS]; exact h1) (by
          show q < ((drvInp (buildMachPlan ir cfg)).block i).endPc.toNat; rw [eE]; exact h2)
        exact simple_of wf hq ops.1 ops.2 w1 w2
  · obtain ⟨D, d1, d2, d3⟩ := V.door
    obtain ⟨x, b, m, s, w, e, h1, h2⟩ := d3 c (d1 c hc)
    refine ⟨x, b, m, s, w, e, ⟨h1, by omega⟩, ?_⟩
    unfold clearAt
    rw [show (X64Xmm.hint (drvXmm ir (drvInp (buildMachPlan ir cfg))) _).incoming = _ from d2]
    exact mask_mem ⟨h1, h2⟩ (by rw [← e]; exact d1 c hc)
  · have hfr := wf.frames q (by omega)
    rw [e] at hfr
    have := (frame_ok hfr).1
    rw [hf] at this; cases this

/-- **What indirect calls ask of a program** holds of every planned one: the vector plan keeps nothing where a callee returns. -/
theorem mid_of_planned (wf : TargetIrWf ir) (flags : CallFlagsWf ir { cfg with rpoOrder := #[] }) (entry : (ir.getSlot ir.entryPc == .empty) = false)
    (hc : CallxLive ir (buildMachPlan ir cfg)) : MidOk ir (buildMachPlan ir cfg) := by
  have F := wf.heads entry
  have hsz : (drvInp (buildMachPlan ir cfg)).headers.size = (buildMachPlan ir cfg).blocks.size := ofPlan_headers_size _
  refine midOk_of_plan wf flags entry hc fun pc hpc hcall h => ?_
  rcases h with h | ⟨id, h1, h2⟩
  · exact X64Xmm.certs_out (laid wf F) (by omega)
  · rw [hsz] at h1
    have V := view (cfg := cfg) wf F h1
    have := V.back (by
      rw [h2]
      unfold X64Xmm.returnsTo
      rw [Nat.add_sub_cancel, Bool.or_eq_true]
      rcases hcall with ⟨t, e⟩ | ⟨r, e⟩ | ⟨j, e, ⟨t, rfl⟩ | ⟨r, rfl⟩⟩
      · left; rw [e]
      · left; rw [e]
      · right; rw [e]
      · right; rw [e])
    rw [h2] at this; exact this

/-- **Every planned program is covered**, blocks the guest cannot pay for included, whatever the order its blocks are laid out in. -/
theorem covered_of_planned (wf : TargetIrWf ir) (flags : CallFlagsWf ir { cfg with rpoOrder := #[] }) (canon : LaidPlanWf packedSemantics ir (buildMachPlan ir cfg))
    (entry : (ir.getSlot ir.entryPc == .empty) = false) (fits : DriverFits ir (buildMachPlan ir cfg)) :
    X64ProgramSim.Covered ir (buildMachPlan ir cfg) (fastOf ir) ∧ ∀ i, i < (buildMachPlan ir cfg).blocks.size → ColdOk ir (buildMachPlan ir cfg) i := by
  have F := wf.heads entry
  have hsz : (drvInp (buildMachPlan ir cfg)).headers.size = (buildMachPlan ir cfg).blocks.size := ofPlan_headers_size _
  have key := fun i hi => block_ok (cfg := cfg) wf F (i := i) hi
  refine ⟨⟨wf, canon, entry, fits, ?_, fun h => wf.frameSafe (by simpa using h), fun i hi => (key i hi).1, fun hc => ?_⟩, fun i hi => (key i hi).2⟩
  · by_cases h0 : 0 < (buildMachPlan ir cfg).blocks.size
    · exact (view (cfg := cfg) wf F h0).front rfl
    · have : (buildMachPlan ir cfg).blocks.size = 0 := by omega
      unfold clearAt
      have hp := X64Xmm.plan_hint (ir := ir) (drvInp (buildMachPlan ir cfg)).headers.size (drvInp (buildMachPlan ir cfg)).block (drvEdges ir (drvInp (buildMachPlan ir cfg)))
      show (X64Xmm.hint (X64Xmm.plan _ _ _ _) _).incoming = 0
      by_cases hk : ((drvInp (buildMachPlan ir cfg)).block 0).startPc.toNat < ir.numSlots
      · rw [hp.1 _ hk, hsz, this]; rfl
      · rw [hp.2 _ (by omega)]
  · exact mid_of_planned wf flags entry hc

end Planned

#trjitt_verify_axioms held_of
#trjitt_verify_axioms slice_ok
#trjitt_verify_axioms mid_of_planned
#trjitt_verify_axioms covered_of_planned

end Trjitt.Backend.X64PlannedCover
