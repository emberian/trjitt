import Trjitt.Backend.Arm64MemCallProofs

/-!
# Shared facts of the ARM64 slot simulations

The guest step of a register ALU slot, one unit of the pre-deducted block debit per guest unit,
and the fetch of an emitted word from
the relocated image wherever it was emitted.
-/

namespace Trjitt.Backend.Arm64OpSim

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.TargetCfgSim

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

/-- One CU of the pre-deducted block debit has been consumed. -/
theorem cu_refund_step (cu : Int64) (n : Nat) :
    cu.toBitVec - BitVec.ofNat 64 (n + 1) = (cu - 1).toBitVec - BitVec.ofNat 64 n := by
  have h1 : (cu - 1).toBitVec = cu.toBitVec - 1#64 := rfl
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A word without a relocation is fetched from the final image wherever it was emitted. -/
theorem fetch_emitted_word {b cb : CodeBuf} {offs : Array UInt32} {base : BitVec 64} {i : Nat}
    {op : BitVec 32} {s : ArmState} (hw : CodeBufFixupsWf b) (hs : b.bytes.size = 4 * i)
    (he : CodeBufExtends (b.emitArm64Word op) cb)
    (hl : CodeBuf.LoadedArm64 s base (applyArm64Fixups cb offs)) :
    fetch_inst (wordAddr base i) s = some op := by
  have hspan : CodeBuf.SliceAt (b.emitArm64Word op).bytes (4 * i) (CodeBuf.wordsToLEBytes [op]) := by
    rw [← hs]
    exact CodeBuf.sliceAt_emitArm64Words b [op]
  exact (applyArm64Fixups_programLoadedAt_of_pure_span (b₁ := b.emitArm64Word op) hl hw rfl he hs
    hspan).fetch_zero

#trjitt_verify_axioms stepPackedIr_alu64Reg
#trjitt_verify_axioms cu_refund_step
#trjitt_verify_axioms fetch_emitted_word

end Trjitt.Backend.Arm64OpSim
