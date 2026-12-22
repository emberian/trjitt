import Trjitt.Backend.X64ColdOocSim
import Trjitt.Backend.MachPlanBounds

/-!
# Pure blocks of a planned program

What `pure_block_ooc` asks of a block, from the emitter's own test `isPureFixedSlotOocBlock` and
the planner: the block charges one unit a slot (`pure_cost`), and its slots before the last are
`Inner` once none of them transfers control and the 32-bit ALU forms are ones a verified program
has (`inner_of_pure`). `Covered.ooc` instantiates the theorem on the compiled program of
`X64DriverInstance`.
-/

namespace Trjitt.Backend.X64ColdOoc

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64DriverTotal

set_option maxHeartbeats 1000000

/-- One slot passes the emitter's test. -/
def pureOk : IrOpView → Bool
  | .nop c => c ≤ 1
  | .endian .. | .ja .. | .jcc64Imm .. | .jcc64Reg ..
  | .jcc32Imm .. | .jcc32Reg .. | .checkedWindow .. | .frameBump .. => true
  | .alu64Imm aop .. | .alu64Reg aop .. | .alu32Imm aop .. | .alu32Reg aop .. =>
    aop != .div && aop != .mod && aop != .sdiv && aop != .smod
  | .fastFrameLoad .. => true
  | _ => false

theorem pure_go (ir : PackedIrProg) (e : Nat) : ∀ (fuel pc : Nat), e ≤ pc + fuel →
    isPureFixedSlotOocBlock.go ir e pc fuel = true →
    ∀ q, pc ≤ q → q < e → pureOk (ir.getSlot q) = true
  | 0, pc, hf, _, q, h1, h2 => by omega
  | fuel + 1, pc, hf, h, q, h1, h2 => by
    rw [isPureFixedSlotOocBlock.go] at h
    rw [ite_eq_right (by omega : ¬ pc ≥ e)] at h
    have hsplit : pureOk (ir.getSlot pc) = true ∧
        isPureFixedSlotOocBlock.go ir e (pc + 1) fuel = true := by
      revert h
      dsimp only
      generalize ir.getSlot pc = op
      intro h
      cases op <;> simp only [pureOk] at h ⊢ <;>
        first
          | exact ⟨trivial, h⟩
          | (split at h
             · rename_i hc; exact ⟨hc, h⟩
             · cases h)
          | cases h
          | simpa using h
    by_cases he : q = pc
    · subst he; exact hsplit.1
    · exact pure_go ir e fuel (pc + 1) (by omega) hsplit.2 q (by omega) h2

theorem pure_slots {ir : PackedIrProg} {s e : Nat} (h : isPureFixedSlotOocBlock ir s e = true) :
    ∀ q, s ≤ q → q < e → pureOk (ir.getSlot q) = true :=
  pure_go ir e (e - s + 1) s (by omega) h

theorem pure_unit {op : IrOpView} (h : pureOk op = true) : op.slotStride = 1 ∧ op.maxCu = 1 := by
  cases op <;> first
    | exact ⟨rfl, rfl⟩
    | cases h
    | (rename_i c
       refine ⟨rfl, ?_⟩
       have hc : c ≤ 1 := of_decide_eq_true h
       have : c.toNat ≤ 1 := hc
       simp only [IrOpView.maxCu]
       split
       · rfl
       · rename_i h0
         have : c.toNat ≠ 0 := fun hz => h0 (by
           rw [beq_iff_eq]; exact UInt8.toNat_inj.mp hz)
         omega)

/-- A pure block charges one unit for each slot. -/
theorem pure_sum {ir : PackedIrProg} {e : Nat} : ∀ (n s : Nat), e - s = n →
    (∀ q, s ≤ q → q < e → pureOk (ir.getSlot q) = true) → blockCuSum ir s e = e - s
  | 0, s, hn, _ => by rw [blockCuSum_of_ge ir (by omega)]; omega
  | n + 1, s, hn, h => by
    obtain ⟨h1, h2⟩ := pure_unit (h s (Nat.le_refl _) (by omega))
    rw [blockCuSum_of_lt ir (by omega), h1, h2,
      pure_sum n (s + 1) (by omega) (fun q a b => h q (by omega) b)]
    omega

/-- The charge of a pure block of a planned program is its length. -/
theorem pure_cost {ir : PackedIrProg} (cfg : CfgSummary) (hir : PackedIrWf ir)
    (hn : ir.numSlots < 2 ^ 32) {i : Nat} (hi : i < (buildMachPlan ir cfg).blocks.size)
    (h : isPureFixedSlotOocBlock ir (buildMachPlan ir cfg).blocks[i]!.startPc.toNat
      (buildMachPlan ir cfg).blocks[i]!.endPc.toNat = true) :
    (buildMachPlan ir cfg).blocks[i]!.blockMaxCu.toNat =
      (buildMachPlan ir cfg).blocks[i]!.endPc.toNat -
        (buildMachPlan ir cfg).blocks[i]!.startPc.toNat := by
  have hm := Array.getElem_mem_toList hi
  have hcov := (buildMachPlan_wf ir cfg hir hn).blocks_cov _ hm
  obtain ⟨e1, e2⟩ := buildMachPlan_blockMaxCu_eq ir cfg _ hm
  rw [← getElem!_pos _ i hi] at hcov e1 e2
  rw [e1, e2, pure_sum _ _ rfl (pure_slots h)]
  exact Nat.mod_eq_of_lt (by omega)

theorem aluOp_ok : ∀ aop : AluOp,
    (aop != .div && aop != .mod && aop != .sdiv && aop != .smod) = true →
      aop ≠ .div ∧ aop ≠ .mod ∧ aop ≠ .sdiv ∧ aop ≠ .smod := by
  intro aop h
  cases aop <;> first
    | exact ⟨by decide, by decide, by decide, by decide⟩
    | exact absurd h (by decide)

/-- The slots of a pure block that do not transfer control fall through without a fault. -/
theorem inner_of_pure {ir : PackedIrProg} {s e : Nat}
    (h : isPureFixedSlotOocBlock ir s e = true)
    (hflow : ∀ pc, s ≤ pc → pc + 1 < e → isUnitTerminator (ir.getSlot pc) = false)
    (h32 : ∀ pc aop, s ≤ pc → pc + 1 < e →
      ((∃ d imm, ir.getSlot pc = .alu32Imm aop d imm) ∨ ∃ d r, ir.getSlot pc = .alu32Reg aop d r) →
      aop ≠ .uhmul ∧ aop ≠ .shmul ∧ aop ≠ .hor64) :
    ∀ pc, s ≤ pc → pc + 1 < e → Inner (ir.getSlot pc) := by
  intro pc h1 h2
  have hp := pure_slots h pc h1 (by omega)
  have hf := hflow pc h1 h2
  have h3 := fun aop => h32 pc aop h1 h2
  revert hp hf h3
  generalize ir.getSlot pc = op
  intro hp hf h3
  cases op <;> first
    | trivial
    | (cases hf; done)
    | (cases hp; done)
    | exact (of_decide_eq_true hp : _ ≤ (1 : UInt8))
    | exact aluOp_ok _ hp
    | exact ⟨aluOp_ok _ hp, h3 _ (Or.inl ⟨_, _, rfl⟩)⟩
    | exact ⟨aluOp_ok _ hp, h3 _ (Or.inr ⟨_, _, rfl⟩)⟩

#trjitt_verify_axioms pure_slots
#trjitt_verify_axioms pure_cost
#trjitt_verify_axioms inner_of_pure

end Trjitt.Backend.X64ColdOoc

namespace Trjitt.Backend.X64DriverTotal.Covered

open ZellicX86 Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.X64Emit
open Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64Rel

theorem pure0 : isPureFixedSlotOocBlock ir 0 3 = true := by decide +kernel

/-- **`pure_block_ooc` applies to this program**: with fewer than 3 units at pc 0 the guest halts
    out of compute and the machine reports the same pc and meter. -/
theorem ooc {arch : X64Arch} {a : X64Abi} {vmE : VmState} {acfg : AgaveConfig} {bias : Nat}
    {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} (sys : SyscallHandler)
    {st : PackedIrState} {ms : X64Arch.MachineState} (hwf : AbiWf a) (hroom : StackRoom a acfg)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) (hpc : st.vm.pc = 0)
    (hcold : st.coldMidBlock = false) (hunder : st.vm.cu.toInt < 3)
    (hb : Between arch.profile a (compileX64 ir plan).code ir.version acfg vmE bias ret thunk
      (finalAt ir plan 0) st 0 ms.1) :
    ∃ vm, Doomed ir sys st vm ∧
      ∃ k t, 1 ≤ k ∧ StepN arch.machine k ms t ∧
        X64WholeSim.Observed a .outOfCompute vm t.1 := by
  obtain ⟨s1, s2, s3, s4, s5, _, _, o0, o1, o2⟩ := shape
  obtain ⟨b1, b2, _, _, _, _⟩ := block0
  have hslot : ∀ pc, pc + 1 < 3 → pc = 0 ∨ pc = 1 := fun pc h => by omega
  have hz : 0 < (drvInp plan).headers.size := by
    rw [MachPlanSliceProofs.ofPlan_headers_size, s1]; decide
  have hs0 : ((drvInp plan).block 0).startPc.toNat = 0 := by
    rw [MachPlanSliceProofs.ofPlan_block plan 0 (by rw [s1]; decide)]; exact s2
  have hd : doorAt ir plan 0 = finalAt ir plan 0 := by
    have := door_label fits (planned_starts ir cfg wf (by rw [s5]; decide)) hz b1
    rwa [hs0] at this
  rw [← hd] at hb
  have h := pure_block_ooc (arch := arch) (a := a) cfg wf fits (i := 0)
    (by change 0 < plan.blocks.size; rw [s1]; decide) (Option.isNone_iff_eq_none.mp b2)
    (by
      change isPureFixedSlotOocBlock ir plan.blocks[0]!.startPc.toNat
        plan.blocks[0]!.endPc.toNat = true
      rw [s2, s3]; exact pure0)
    (by
      change plan.blocks[0]!.blockMaxCu.toNat = plan.blocks[0]!.endPc.toNat -
        plan.blocks[0]!.startPc.toNat
      rw [s2, s3, s4])
    (by
      change ∀ pc, plan.blocks[0]!.startPc.toNat ≤ pc → pc + 1 < plan.blocks[0]!.endPc.toNat → _
      rw [s2, s3]
      intro pc _ hlt
      rcases hslot pc hlt with e | e
      · subst e; rw [o0]; exact ⟨by decide, by decide, by decide, by decide⟩
      · subst e; rw [o1]; exact ⟨by decide, by decide, by decide, by decide⟩)
    (by change plan.blocks[0]!.blockMaxCu.toNat < _; rw [s4]; decide)
    (vmE := vmE) (cfg := acfg) (bias := bias) (ret := ret) (thunk := thunk) sys (st := st)
    (ms := ms) hwf hroom himg (by change _ = plan.blocks[0]!.startPc.toNat; rw [s2]; exact hpc)
    hcold (by change _ < (plan.blocks[0]!.blockMaxCu.toNat : Int); rw [s4]; exact hunder)
    (by
      change FrameSafe ir st.vm st.vm.pc (plan.blocks[0]!.endPc.toNat - 1)
      rw [s3]
      refine Or.inl fun pc _ hlt w d off he => ?_
      rcases hslot pc (by omega) with e | e
      · subst e; rw [o0] at he; cases he
      · subst e; rw [o1] at he; cases he) hb
  exact h

#trjitt_verify_axioms ooc

end Trjitt.Backend.X64DriverTotal.Covered
