import Trjitt.Backend.JumpPc
import Trjitt.Backend.TargetCfgSim

/-!
# One step of the guest on the fast path
-/

namespace Trjitt.Backend.Arm64OpSim

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Tactics Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64Emit

/-- One CU of the pre-deducted block debit has been consumed. -/
theorem cu_refund_step (cu : Int64) (n : Nat) :
    cu.toBitVec - BitVec.ofNat 64 (n + 1) = (cu - 1).toBitVec - BitVec.ofNat 64 n := by
  have h1 : (cu - 1).toBitVec = cu.toBitVec - 1#64 := rfl
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The state after a fast-path slot that charges one CU, writes `dst` and falls through. -/
def afterWrite (st : PackedIrState) (dst : Reg) (v : UInt64) : PackedIrState :=
  PackedIrState.setReg
    { st with vm := { st.vm with cu := st.vm.cu - 1 }, coldMidBlock := false } dst v (st.vm.pc + 1)

/-- A register-register 64-bit ALU slot that does not trap continues with the result in `dst`. -/
theorem stepPackedIr_alu64Reg {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {aop : AluOp} {dst src : Reg} {v : UInt64}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Reg aop dst src)
    (hv : evalAlu64 ir.version aop false (st.vm.getReg dst) (st.vm.getReg src) = some v) :
    stepPackedIr ir sys st = .cont (afterWrite st dst v) := by
  have hv' : evalAlu64 ir.version aop false
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst)
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } src) = some v := hv
  unfold stepPackedIr
  rw [ite_eq_right hcu, ite_eq_right (Nat.not_le.mpr hpc), hcold, Bool.false_and,
    ite_eq_right (by decide), hop]
  simp only [stepOpView, hv', IrOpView.slotSpan, Bool.false_and]
  rfl

end Trjitt.Backend.Arm64OpSim

namespace Trjitt.Backend.Arm64SliceSim

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Tactics Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64Emit

/-- One CU charged, `dst` written, control at `next`. -/
def wrote (st : PackedIrState) (dst : Reg) (v : UInt64) (next : Nat) : PackedIrState :=
  PackedIrState.setReg
    { st with vm := { st.vm with cu := st.vm.cu - 1 }, coldMidBlock := false } dst v next

/-- One CU charged, no register written, control at `next`. -/
def charged (st : PackedIrState) (next : Nat) : PackedIrState :=
  PackedIrState.clearWins { st.vm with cu := st.vm.cu - 1, pc := next } false

theorem stepPackedIr_hot {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {op : IrOpView}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = op) :
    stepPackedIr ir sys st = stepOpView ir sys op { st with coldMidBlock := false } false := by
  unfold stepPackedIr
  rw [ite_eq_right hcu, ite_eq_right (Nat.not_le.mpr hpc), hcold, Bool.false_and,
    ite_eq_right (by decide), hop]

theorem cu_pos_of_funded {cu : Int64} {m : Nat} (h : ((m + 1 : Nat) : Int) ≤ cu.toInt) :
    ¬ cu ≤ 0 := by
  intro hle
  have h0 := Int64.le_iff_toInt_le.mp hle
  have hz : (0 : Int64).toInt = 0 := by decide
  omega

theorem cu_pred_toInt {cu : Int64} (h : 1 ≤ cu.toInt) : (cu - 1).toInt = cu.toInt - 1 := by
  have h1 := int64_sub_nat_toInt_exact cu 1 (by omega)
  have h2 : cu - 1 = cu - Int64.ofInt ((1 : Nat) : Int) := rfl
  rw [h2, h1]
  rfl

theorem guest_alu64Imm {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {aop : AluOp} {dst : Reg} {imm : Int32} {v : UInt64}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Imm aop dst imm)
    (hv : evalAlu64 ir.version aop true (st.vm.getReg dst) (sext32To64 imm) = some v) :
    stepPackedIr ir sys st = .cont (wrote st dst v (st.vm.pc + 1)) := by
  have hv' : evalAlu64 ir.version aop true
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst) (sext32To64 imm) = some v := hv
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hv', IrOpView.slotSpan, Bool.false_and]
  rfl

theorem guest_lddw {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {dst : Reg} {imm : UInt64}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .lddw dst imm) :
    stepPackedIr ir sys st = .cont (wrote st dst imm (st.vm.pc + 2)) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
  rfl

theorem guest_ja {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {off : Int16}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .ja off) :
    stepPackedIr ir sys st = .cont (charged st (jumpPcOf st.vm.pc off)) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, Bool.false_and]
  rfl

theorem guest_jcc64Reg {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {cond : JmpCond} {dst src : Reg} {off : Int16}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .jcc64Reg cond dst src off) :
    stepPackedIr ir sys st = .cont (charged st
      (if evalJcc64 cond (st.vm.getReg dst) (st.vm.getReg src) then jumpPcOf st.vm.pc off
       else st.vm.pc + 1)) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
  rfl

theorem guest_jcc32Reg {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {cond : JmpCond} {dst src : Reg} {off : Int16}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .jcc32Reg cond dst src off) :
    stepPackedIr ir sys st = .cont (charged st
      (if evalJcc32 cond (st.vm.getReg dst) (st.vm.getReg src) then jumpPcOf st.vm.pc off
       else st.vm.pc + 1)) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
  rfl

theorem guest_jcc64Imm {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {cond : JmpCond} {dst : Reg} {off : Int16} {imm : Int32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .jcc64Imm cond dst off imm) :
    stepPackedIr ir sys st = .cont (charged st
      (if evalJcc64 cond (st.vm.getReg dst) (sext32To64 imm) then jumpPcOf st.vm.pc off
       else st.vm.pc + 1)) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
  rfl

theorem guest_jcc32Imm {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {cond : JmpCond} {dst : Reg} {off : Int16} {imm : Int32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .jcc32Imm cond dst off imm) :
    stepPackedIr ir sys st = .cont (charged st
      (if evalJcc32 cond (st.vm.getReg dst) (sext32To64 imm) then jumpPcOf st.vm.pc off
       else st.vm.pc + 1)) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
  rfl

/-- `n` consecutive continuing guest steps, each at a pc satisfying `Q`. -/
inductive ContPath (ir : PackedIrProg) (sys : SyscallHandler) (Q : Nat → Prop) :
    Nat → PackedIrState → PackedIrState → Prop where
  | refl (st : PackedIrState) : ContPath ir sys Q 0 st st
  | step {n : Nat} {st st' st'' : PackedIrState} :
      Q st.vm.pc → stepPackedIr ir sys st = .cont st' → ContPath ir sys Q n st' st'' →
      ContPath ir sys Q (n + 1) st st''

/-- A path through pcs that do not end an emission unit extends a unit path. -/
theorem ContPath.unitPath {ir : PackedIrProg} {sys : SyscallHandler} {Q : Nat → Prop}
    {endsUnit : Nat → Bool} (hQ : ∀ pc, Q pc → endsUnit pc = false)
    {n : Nat} {st st' : PackedIrState} (h : ContPath ir sys Q n st st') :
    ∀ {st0 : PackedIrState}, PackedUnitPath packedSemantics ir sys endsUnit st0 st →
      PackedUnitPath packedSemantics ir sys endsUnit st0 st' := by
  induction h with
  | refl _ => exact fun h0 => h0
  | step hq hstep _ ih => exact fun h0 => ih (h0.snoc (hQ _ hq) hstep)

end Trjitt.Backend.Arm64SliceSim
