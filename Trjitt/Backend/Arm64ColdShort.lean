-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64Emit
import Trjitt.Backend.X64ColdMacro
import Trjitt.Backend.X64ColdOoc

/-!
# The last operation of a block, for a guest that may not be able to pay for it

`leaves_short`: it costs one unit, or two for a fused comparison and branch. A guest with one unit stops between the two halves, with the first one done.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.X64ColdMacro (HaltsAt Alike)

set_option autoImplicit false

variable {ir : PackedIrProg} {sys : SyscallHandler}

/-- **A fused comparison and branch** the guest can pay for one half of. -/
theorem fused_short {st : PackedIrState} {w imm : Bool} {op : AluOp} {c : JmpCond} {d s : Reg} {off : Int16} {a b : Int32}
    (hok : (IrOpView.fusedCmpBranch w imm op c d s off a b).operandOk ir.version ir.numSlots st.vm.pc = true) (hop : ir.getSlot st.vm.pc = .fusedCmpBranch w imm op c d s off a b)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (h1 : st.vm.cu.toInt = (1 : Nat)) :
    ∃ vm', HaltsAt ir sys .outOfCompute vm' st ∧ Alike .outOfCompute { st.vm with cu := 0, pc := st.vm.pc + 1 } vm' := by
  have hs := Arm64SliceSim.stepPackedIr_hot (sys := sys) hcu hpc hcold hop
  have hz : st.vm.cu - 1 = 0 := by rw [show st.vm.cu = 1 from Int64.toInt_inj.mp h1]; decide
  have hle : st.vm.cu - 1 ≤ 0 := by rw [hz]; decide
  simp only [IrOpView.operandOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
  have ht := hok.1.1.1.1.1
  cases w with
  | true =>
    have h32 : alu32OpOk op = true := hok.1.1.2
    obtain ⟨v, hv⟩ := X64ColdOoc.evalAlu32_some ir.version op imm (({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg d) (if imm then sext32To64 a else ({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg s)
      (by cases op <;> first | (cases ht; done) | (cases h32; done) | decide)
    refine ⟨{ st.vm with cu := st.vm.cu - 1, regs := if fusedWritesDst op then (({ st.vm with cu := st.vm.cu - 1 } : VmState).setReg d v).regs else st.vm.regs, pc := st.vm.pc + 1 }, .now (hs.trans ?_), rfl, hz, fun h => by cases h⟩
    simp only [stepOpView, ↓reduceIte, Bool.false_eq_true]
    rw [hv]
    dsimp only
    rw [if_pos hle]
  | false =>
    obtain ⟨v, hv⟩ := X64ColdOoc.evalAlu64_some ir.version op imm (({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg d) (if imm then sext32To64 a else ({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg s)
      (by cases op <;> first | (cases ht; done) | decide)
    refine ⟨{ st.vm with cu := st.vm.cu - 1, regs := if fusedWritesDst op then (({ st.vm with cu := st.vm.cu - 1 } : VmState).setReg d v).regs else st.vm.regs, pc := st.vm.pc + 1 }, .now (hs.trans ?_), rfl, hz, fun h => by cases h⟩
    simp only [stepOpView, ↓reduceIte, Bool.false_eq_true]
    rw [hv]
    dsimp only
    rw [if_pos hle]

/-- What an operation that ends its block costs, and where a guest stops that cannot pay for it. -/
theorem leaves_short (wf : OperandWf ir) {st : PackedIrState} (hl : leavesBlock (ir.getSlot st.vm.pc) = true) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) :
    1 ≤ (ir.getSlot st.vm.pc).maxCu ∧ (ir.getSlot st.vm.pc).maxCu ≤ 2 ∧ ∀ q : Nat, 1 ≤ q → q < (ir.getSlot st.vm.pc).maxCu → st.vm.cu.toInt = q →
      ∃ vm', HaltsAt ir sys .outOfCompute vm' st ∧ Alike .outOfCompute { st.vm with cu := 0, pc := st.vm.pc + q } vm' := by
  have hok := wf _ hpc
  generalize hop : ir.getSlot st.vm.pc = op at hl hok ⊢
  cases op with
  | fusedCmpBranch =>
    refine ⟨by show 1 ≤ 2; decide, Nat.le_refl 2, fun q h1 h2 h3 => ?_⟩
    obtain rfl : q = 1 := by have : q < 2 := h2; omega
    exact fused_short hok hop hcu hpc hcold h3
  | macroOp => cases hl
  | _ => first
      | (cases hl; done)
      | exact ⟨Nat.le_refl 1, by show 1 ≤ 2; decide, fun q h1 h2 _ => absurd h2 (by show ¬ q < 1; omega)⟩

#trjitt_verify_axioms leaves_short

end Trjitt.Backend.Arm64Cold
