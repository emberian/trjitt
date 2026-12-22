import Trjitt.Backend.X64NativeRun

/-!
# A comparison that writes, in the copy

The copy writes such a slot as the two instructions it was fused from, with a look at the meter in front of each. `view_end` simulates
one instruction in the program that has it in the slot, and `pair_out` puts the two together.
-/

namespace Trjitt.Backend.X64Native

open Trjitt.Backend.X64ColdMacro (HaltsAt)
open Trjitt.Backend.ColdOp (packed_step)
open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk
open Trjitt.Backend.X64HostOracle (HostLayout HostCallContract HostSide)
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64OpSimMem (MemInv FramePos)
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64RunSlots
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64EntryLive Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64ReturnSites Trjitt.Backend.PlanFlow
open Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64OpSimLatch Trjitt.Backend.X64OpSimFused

section Sim
variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys} {vm0 vmE : VmState} {i j : Nat} {L : List Nat}
  {st : PackedIrState} {m : X64Arch.MachineState × HostSide} {s : EmitState}

/-- The emission of `op` in the copy at slot `pc`, whatever the slot holds. -/
abbrev viewOp (ir : PackedIrProg) (p : MachPlan) (s : EmitState) (pc : Nat) (op : IrOpView) : EmitState := emitX64Op ir p s pc op 0 0 false false true

/-- Arithmetic or a conditional branch. -/
inductive ViewOp : IrOpView → Prop
  | alu (w32 isImm : Bool) (op : AluOp) (d : Fin 10) (src : Sbpf.Reg) (imm : Int32) (hok : fusedOpOk w32 isImm op = true) (hs : isImm = false → src.toNat < 11) :
      ViewOp (aluView w32 isImm op d.val.toUInt8 src imm)
  | jcc {op : IrOpView} {off : Int16} (h : JccOp op off) : ViewOp op

theorem ViewOp.copy {op : IrOpView} (h : ViewOp op) : RunOp false 0 op ∨ ∃ off, JccOp op off ∨ op = .ja off := by
  cases h with
  | alu w32 isImm op d src imm hok hs =>
    have hs' : ∀ r, X64OpSimDivMacro.aluSrc (aluView w32 isImm op d.val.toUInt8 src imm) = some r → r.toNat < 11 := fun r hr => by
      unfold aluView at hr
      cases w32 <;> cases isImm <;> first | (cases hr; exact hs rfl) | cases hr
    rcases aluView_cases hok d src imm with ⟨_, r⟩ | ⟨_, r⟩
    · exact .inl (.alu r hs')
    · exact .inl (.div r hs')
  | jcc h => exact .inr ⟨_, .inl h⟩

/-- The step of such an operation, in the program that has it in the slot. -/
theorem view_guest {op : IrOpView} (h : ViewOp op) (hw : PackedIrWf ir) (hlt : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (hcu : ¬ st.vm.cu ≤ 0) :
    stepPackedIr (withSlot ir st.vm.pc op) sys st = stepOpView ir sys op st false ∧ (withSlot ir st.vm.pc op).getSlot st.vm.pc = op ∧ op.WellFormed ∧
      op.slotSpan = 1 ∧ opCuMax op = 1 := by
  have wfn : op.WellFormed ∧ op.slotSpan = 1 ∧ opCuMax op = 1 := by
    cases h with
    | alu w32 isImm => cases w32 <;> cases isImm <;> exact ⟨trivial, rfl, rfl⟩
    | jcc h => cases h <;> exact ⟨trivial, rfl, rfl⟩
  have hn := withSlot_self hw hlt wfn.1
  refine ⟨?_, hn, wfn⟩
  rw [packed_step _ sys hcold hcu (show st.vm.pc < (withSlot ir _ _).numSlots from hlt), hn]
  cases h with
  | alu w32 isImm => cases w32 <;> cases isImm <;> rfl
  | jcc h => cases h <;> rfl

/-- **One instruction behind its debit**, in the program that has it in the slot. -/
theorem view_end (X : Setting arch a ir plan fast H) (hj : j < plan.coldOocDescs.size) {op : IrOpView}
    (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s) (U : Upto ir plan j L (viewOp ir (drvInp plan).info s st.vm.pc op))
    (h : ViewOp op) (ho : op.operandOk ir.version ir.numSlots st.vm.pc = true) (hlt : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hcu : ¬ st.vm.cu ≤ 0) (C : Host arch a ir plan fast vmE (offAt ir plan s) 1 st m.1.1) :
    SlotEnd H (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a)
      fast ir.cfg.stackFrameSize (copyS1 ir plan j) (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      (drvTargets ir (drvInp plan)) (withSlot ir st.vm.pc op) (offAt ir plan (viewOp ir (drvInp plan).info s st.vm.pc op)) 0 (st.vm.pc + 1) st.vm.pc st m.1 m.2 := by
  have hir := X.cov.wf.toPackedIrWf
  obtain ⟨-, hn, wfn, hsp, hc1⟩ := view_guest (sys := sys) h hir hlt hcold hcu
  have ctx : BlockCtx ir.version (withSlot ir st.vm.pc op) (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase))
      (drvTargets ir (drvInp plan)) 1 := ⟨withSlot_wf hir X.cov.wf.operands hlt wfn ho, X.cov.wf.noGaps, rfl, rfl, x64FrameBias_bound _ _, by decide⟩
  have he : viewOp ir (drvInp plan).info s st.vm.pc op = slotOut (withSlot ir st.vm.pc op) (drvInp plan).info 1 false false st.vm.pc 0 s := by
    unfold slotOut; rw [hn]
    cases h with
    | alu w32 isImm aop => cases w32 <;> cases isImm <;> cases aop <;> rfl
    | jcc h => cases h <;> rfl
  have hbo : BlockOp fast ir.cfg.stackFrameSize #[] st.vm.pc op := by
    rcases h.copy with r | ⟨off, r | r⟩
    · refine .run (RunOp.any r) ?_
      cases h with
      | alu w32 isImm => cases w32 <;> cases isImm <;> trivial
      | jcc h => cases h <;> trivial
    · exact .jcc r
    · rw [r]; exact .ja off
  have R := slot_step (g := m.2) (ms := m.1) (H := H) (cu := 0) (xmm := #[]) (ir := withSlot ir st.vm.pc op) (top := entryTop a) (F := ir.cfg.stackFrameSize) (fast := fast)
    (st := st) (pc := st.vm.pc) ctx X.image (placed_ooc X.cov.fits X.starts hj) w (by rw [← he]; exact U.walk) (by rw [hn]; exact hbo) hlt (by rw [hn, hc1]; exact Nat.le_refl 1)
    ⟨rfl, hcold, by rw [Int64.le_iff_toInt_le] at hcu; have : ¬ st.vm.cu.toInt ≤ 0 := hcu; show ((1 : Nat) : Int) ≤ _; omega, C.rel, C.at_, C.inv⟩
  rw [hn, hc1, hsp, ← he] at R
  exact R

/-- The two instructions of the slot, each behind its debit. -/
theorem go_halves {p : MachPlan} {e pc fuel : Nat} {T : FixedTargets} (h : pc < e) {w32 isImm : Bool} {op : AluOp} {cond : JmpCond} {d src : Sbpf.Reg} {off : Int16} {x c : Int32}
    (hs : ir.getSlot pc = .fusedCmpBranch w32 isImm op cond d src off x c) (hw : fusedWritesDst op = true) :
    emitX64ColdOocDesc.go ir p e T pc (fuel + 1) s =
      emitX64ColdOocDesc.go ir p e T (pc + 2) fuel
        (viewOp ir p (tick (viewOp ir p (tick s pc) pc (aluView w32 isImm op d src x)) (pc + 1)) (pc + 1) (IrOpView.fusedJccView w32 cond d off c)) := by
  rw [emitX64ColdOocDesc.go, ite_eq_right (Nat.not_le.mpr h)]
  have h2 : (IrOpView.fusedCmpBranch w32 isImm op cond d src off x c == .empty) = false := rfl
  have h1 : ¬ opCuMax (.fusedCmpBranch w32 isImm op cond d src off x c) ≤ 1 := by show ¬ 2 ≤ 1; decide
  simp only [hs, h2, h1, hw, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem walk_pair {B : Nat} (p : MachPlan) (s : EmitState) (pc : Nat) (o1 o2 : IrOpView) :
    Walk B s (viewOp ir p (tick (viewOp ir p (tick s pc) pc o1) (pc + 1)) (pc + 1) o2) := by
  have h2 : Walk B (tick s pc) (viewOp ir p (tick s pc) pc o1) := inferInstance
  have h4 : ∀ t : EmitState, Walk B t (viewOp ir p t (pc + 1) o2) := fun _ => inferInstance
  exact (((steps_tick (L := []) s pc).2.2.trans h2).trans (steps_tick (L := []) _ (pc + 1)).2.2).trans (h4 _)

/-- **A writing comparison in the copy.** -/
theorem pair_out (X : Setting arch a ir plan fast H) (hi : i < plan.blocks.size) (hj : j < plan.coldOocDescs.size)
    (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s) {w32 isImm : Bool} {op : AluOp} {cond : JmpCond} {d : Fin 10} {src : Sbpf.Reg} {off : Int16} {x c : Int32}
    (hok : fusedOpOk w32 isImm op = true) (hsr : isImm = false → src.toNat < 11) (hw : fusedWritesDst op = true)
    (hop : ir.getSlot st.vm.pc = .fusedCmpBranch w32 isImm op cond d.val.toUInt8 src off x c)
    (U : Upto ir plan j [] (viewOp ir (drvInp plan).info (tick (viewOp ir (drvInp plan).info (tick s st.vm.pc) st.vm.pc (aluView w32 isImm op d.val.toUInt8 src x)) (st.vm.pc + 1))
      (st.vm.pc + 1) (IrOpView.fusedJccView w32 cond d.val.toUInt8 off c)))
    (hd : Strides ir plan.blocks[i]!.startPc.toNat st.vm.pc) (hE : st.vm.pc < plan.blocks[i]!.endPc.toNat)
    (hcold : st.coldMidBlock = false) (G : Guest ir plan fast sys vm0 vmE st m.2) (C : Host arch a ir plan fast vmE (offAt ir plan s) 0 st m.1.1) :
    Goes1 H plan fast vm0 vmE (viewOp ir (drvInp plan).info (tick (viewOp ir (drvInp plan).info (tick s st.vm.pc) st.vm.pc (aluView w32 isImm op d.val.toUInt8 src x)) (st.vm.pc + 1))
      (st.vm.pc + 1) (IrOpView.fusedJccView w32 cond d.val.toUInt8 off c)) (st.vm.pc + 2) st m := by
  have hBd := X.bounds hi
  have hlt : st.vm.pc < ir.numSlots := Nat.lt_of_lt_of_le hE hBd.le
  have hF := X.cov.fits
  -- the emission, piece by piece
  obtain ⟨t1, ht1⟩ : ∃ t, t = tick s st.vm.pc := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ t, t = viewOp ir (drvInp plan).info t1 st.vm.pc (aluView w32 isImm op d.val.toUInt8 src x) := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ t, t = tick e1 (st.vm.pc + 1) := ⟨_, rfl⟩
  rw [← ht1, ← he1, ← ht2] at U ⊢
  have view : ∀ (B : Nat) (s : EmitState) (pc : Nat) (o : IrOpView), Leaves [] s (viewOp ir (drvInp plan).info s pc o) ∧ Tidy s (viewOp ir (drvInp plan).info s pc o) ∧
      Walk B s (viewOp ir (drvInp plan).info s pc o) := fun B s pc o => ⟨inferInstance, inferInstance, inferInstance⟩
  have g1 := steps_tick (L := []) (B := fixedIds ir (drvInp plan)) s st.vm.pc
  have g3 := steps_tick (L := []) (B := fixedIds ir (drvInp plan)) e1 (st.vm.pc + 1)
  have g2 := view (fixedIds ir (drvInp plan)) t1 st.vm.pc (aluView w32 isImm op d.val.toUInt8 src x)
  have g4 := view (fixedIds ir (drvInp plan)) t2 (st.vm.pc + 1) (IrOpView.fusedJccView w32 cond d.val.toUInt8 off c)
  rw [← ht1] at g1; rw [← he1] at g2; rw [← ht2] at g3
  have w1 := w.trans g1.2.2
  have w2 := w1.trans g2.2.2
  have w3 := w2.trans g3.2.2
  have U3 := U.back g4.1 g4.2.1 g4.2.2
  have U2 := U3.back g3.1 g3.2.1 g3.2.2
  have U1 := U2.back g2.1 g2.2.1 g2.2.2
  -- the operands
  have ho := X.cov.wf.operands _ hlt
  rw [hop] at ho
  have hlt2 : st.vm.pc + 1 < ir.numSlots := by
    simp only [IrOpView.operandOk, Bool.and_eq_true, decide_eq_true_eq] at ho; omega
  have hA : (aluView w32 isImm op d.val.toUInt8 src x).operandOk ir.version ir.numSlots st.vm.pc = true := by
    have h1 : wregOk d.val.toUInt8 = true := by simpa [wregOk] using fin10_lt10 d
    have h2 : isImm = false → rregOk src = true := fun h => by simpa [rregOk] using hsr h
    unfold fusedOpOk at hok
    cases w32 <;> cases isImm <;> simp_all [aluView, IrOpView.operandOk]
  have hB : (IrOpView.fusedJccView w32 cond d.val.toUInt8 off c).operandOk ir.version ir.numSlots (st.vm.pc + 1) = true := by
    have h1 : rregOk d.val.toUInt8 = true := by simpa [rregOk] using X64SymRun.fin_lt11 d
    have h2 : jumpOk ir.numSlots (st.vm.pc + 1) off = true := by simp only [IrOpView.operandOk, Bool.and_eq_true] at ho; exact ho.1.2
    cases w32 <;> simp [IrOpView.fusedJccView, IrOpView.operandOk, h1, h2]
  have vA : ViewOp (aluView w32 isImm op d.val.toUInt8 src x) := .alu w32 isImm op d src x hok hsr
  have vB : ViewOp (IrOpView.fusedJccView w32 cond d.val.toUInt8 off c) := by
    cases w32
    · exact .jcc (.imm64 _ _ _ _ (X64SymRun.fin_lt11 d))
    · exact .jcc (.imm32 _ _ _ _ (X64SymRun.fin_lt11 d))
  -- in front of the first instruction
  obtain ⟨k, mt, r1, r2⟩ := tick_run X hj w (by rw [← ht1]; exact U1) C
  rw [← ht1] at r2
  rcases r2 with ⟨h0, r2⟩ | ⟨h0, r2⟩
  · exact .after r1 (.inr (spent_moves X hj (m := (_, m.2)) (Nat.le_of_lt hlt) r2 (.now (stepPackedIr_cu_le_zero ir sys st h0)) rfl rfl (BitVec.sub_zero _)))
  refine .after r1 ?_
  have eqv := stepOpView_fusedCmpBranch_eq_pair ir sys st w32 isImm op cond d.val.toUInt8 src off x c hw (Nat.lt_of_lt_of_le (X64SymRun.fin_lt11 d) C.rel.1.2.1)
  have hot := packed_step ir sys hcold h0 hlt
  rw [hop, eqv, show IrOpView.fusedAluView w32 isImm op d.val.toUInt8 src x = aluView w32 isImm op d.val.toUInt8 src x from rfl] at hot
  obtain ⟨sA, nA, -, pA, -⟩ := view_guest (sys := sys) vA X.cov.wf.toPackedIrWf hlt hcold h0
  have R := view_end (m := (mt, m.2)) X hj w1 (by rw [← he1]; exact U2) vA hA hlt hcold h0 r2
  rw [← he1] at R
  have noSpan : ∀ {o : IrOpView}, ViewOp o → ∀ (z : PackedIrState) (n : Nat) (z' : PackedIrState) (sh : Nat → VmState), stepOpView ir sys o z false ≠ .contSpan n z' sh := fun h z n z' sh e => by
    cases h with
    | alu w32 isImm => cases w32 <;> cases isImm <;> (simp only [aluView, Bool.false_eq_true, ↓reduceIte, stepOpView] at e; split at e <;> cases e)
    | jcc h => cases h <;> (simp only [stepOpView] at e; cases e)
  have loc : Local (ir.getSlot st.vm.pc) := by rw [hop]; exact ⟨by simp, by simp, by simp, by simp⟩
  rcases R with ⟨n, st1, mt1, k1, t1', run1, -, C1, -⟩ | ⟨_, tgt, _, _, _, _, _, b, _⟩ | ⟨code, vm', refund, id, mt1, k1, q1, q2⟩
  · -- the arithmetic goes on
    rcases t1' with ⟨t1', rfl⟩ | ⟨sh, t1', _⟩
    case inr => rw [sA] at t1'; exact absurd t1' (noSpan vA _ _ _ _)
    rw [sA] at t1'
    rw [t1'] at hot
    have hpc1 : st1.vm.pc = st.vm.pc + 1 := C1.pc
    refine Goes1.oracle run1 ?_
    obtain ⟨k2, mt2, q1, q2⟩ := tick_run (ms := mt1) (q := st.vm.pc + 1) X hj w2 (by rw [← ht2]; exact U3) (Cursor.host C1)
    rw [← ht2] at q2
    refine .after q1 ?_
    rcases q2 with ⟨h1, q2⟩ | ⟨h1, q2⟩
    · simp only [h1, ↓reduceIte] at hot
      exact .inr (spent_moves X hj (m := (_, m.2)) (Nat.le_of_lt hlt2) q2 (.now hot) rfl hpc1 (BitVec.sub_zero _))
    simp only [h1, ↓reduceIte] at hot
    have hlt1 : st1.vm.pc < ir.numSlots := by rw [hpc1]; exact hlt2
    rw [← hpc1] at hB U
    obtain ⟨sB, nB, -, pB, -⟩ := view_guest (sys := sys) vB X.cov.wf.toPackedIrWf hlt1 C1.cold h1
    have R2 := view_end (m := (mt2, m.2)) X hj w3 U vB hB hlt1 C1.cold h1 q2
    rw [hpc1] at R2
    rcases R2 with ⟨n, st2, mt3, k3, t3, run3, -, C3, -⟩ | ⟨n, tgt, st2, mt3, k3, t3, run3, b, C3⟩ | ⟨code, vm', refund, id, mt3, k3, z1, z2⟩
    · rcases t3 with ⟨t3, rfl⟩ | ⟨sh, t3, _⟩
      case inr => rw [← hpc1, sB] at t3; exact absurd t3 (noSpan vB _ _ _ _)
      rw [← hpc1, sB] at t3
      rw [t3] at hot
      have T : Took ir sys 2 st st2 := .inr ⟨_, hot, by decide⟩
      exact .inl ⟨2, st2, k3, mt3, T, run3, G.step h0 hlt hcold loc T, C3⟩
    · rcases t3 with ⟨t3, rfl⟩ | ⟨sh, t3, _⟩
      case inr => rw [← hpc1, sB] at t3; exact absurd t3 (noSpan vB _ _ _ _)
      rw [← hpc1, sB] at t3
      rw [t3] at hot
      have T : Took ir sys 2 st st2 := .inr ⟨_, hot, by decide⟩
      have b' : tgt = jumpTargetPc (st.vm.pc + 1) off := by
        rw [← hpc1, nB] at b; rw [← hpc1]; cases w32 <;> exact b
      right
      rw [jumpId_eq hF rfl] at C3
      have hj2 : jumpOk ir.numSlots (st.vm.pc + 1) off = true := by simp only [IrOpView.operandOk, Bool.and_eq_true] at ho; exact ho.1.2
      have htl : tgt < ir.numSlots := by rw [b']; simpa [jumpOk] using hj2
      have hs1 : (ir.getSlot st.vm.pc).isBlockTerminator = true ∧ tgt ∈ Reach.starts ir st.vm.pc (ir.getSlot st.vm.pc) := by
        rw [hop, b']; exact ⟨rfl, List.mem_cons_self⟩
      exact Moves.arrive X (m' := (mt3, m.2)) T.goes run3 (G.step h0 hlt hcold loc T) C3.pc (fun _ => C3.cold)
        (.inr ⟨htl, hBd.lands X.heads hd hE hs1.1 hs1.2 htl⟩) ⟨C3.rel, C3.at_, C3.inv.mem⟩
    · rw [← hpc1, sB] at z1
      exfalso
      cases w32 <;> (simp only [IrOpView.fusedJccView, Bool.false_eq_true, ↓reduceIte, stepOpView] at z1; cases z1)
  · rw [nA] at b
    cases w32 <;> cases isImm <;> exact b.elim
  · -- a trap of the arithmetic
    rw [sA] at q1
    rw [q1] at hot
    obtain ⟨code, vm', mu, k', z1, z2, z3⟩ := runHalt_haltRel (ir := ir) (st := st) hF X.abi X.room X.img (copy_tasks hj) ⟨code, vm', refund, id, mt1, k1, hot, q2⟩
    exact .inr (halts_of_run X z1 (fun e => absurd e (stepPackedIr_slot_not_ok hcold loc.2.2.2 loc.2.1 z1)) (m := (mt, m.2)) ⟨r2.rel, r2.at_, r2.inv.mem⟩ z2 z3)

end Sim

#trjitt_verify_axioms view_end
#trjitt_verify_axioms pair_out

end Trjitt.Backend.X64Native
