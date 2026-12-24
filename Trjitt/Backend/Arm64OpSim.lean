import Trjitt.Backend.GuestStep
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
