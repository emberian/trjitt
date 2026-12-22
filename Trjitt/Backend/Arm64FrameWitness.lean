import Trjitt.Backend.Arm64RelWitness
import Trjitt.Backend.Arm64OpSimFrame

/-!
# The frame invariant on a compiled program

`FrameInv` and the fragments of `rel_block`, checked on the stack-loop program after its real
prologue.
-/

namespace Trjitt.Backend.Arm64FrameWitness

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64MemCallProofs.MovExit
open Trjitt.Backend.Arm64Rel
open Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64OpSimBranch
open Trjitt.Backend.Arm64OpSimFrame
open Trjitt.Backend.Arm64WholeSim
open Trjitt.Backend.Arm64WholeSim.LoopFrameCfg
open Trjitt.Backend.Arm64WholeSim.CallAndOocCfg
open Trjitt.EndToEnd
open Trjitt.Backend.Arm64RelWitness

/-- The loader of the stack-loop witness with its code and host stack spans filled in: the
    caller-frame area is the 4 KiB below the frame base `0x3ff40`. -/
def loopArena : NativeArena :=
  { codeBase := 0x10000#64, codeBytes := 0x8000, ctxBase := 0x20000#64, spBase := 0x3ef40#64,
    spSize := 4096, rodataPtr := 0, rodataLen := 0, stackPtr := 0x60000#64, stackLen := 4096,
    heapPtr := 0, heapLen := 0, inputPtr := 0, inputLen := 0 }

theorem loopArena_disjoint : NativeArenaDisjoint loopArena := by
  unfold NativeArenaDisjoint
  refine ⟨?_, ?_⟩
  · intro i hi
    have : ∀ i : Fin 7, (loopArena.allSpans[i.val]'i.isLt).canonicalLa48 := by
      unfold HostSpan.canonicalLa48; decide
    exact this ⟨i, hi⟩
  · intro i j hi hj hne
    have : ∀ i j : Fin 7, i ≠ j →
        (loopArena.allSpans[i.val]'i.isLt).disjoint (loopArena.allSpans[j.val]'j.isLt) := by
      unfold HostSpan.disjoint; decide
    exact this ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hne (congrArg Fin.val h))

set_option maxRecDepth 65536 in
/-- **The frame invariant holds after the real prologue.** At the entry block header of the
    compiled stack-loop program, `FrameInv` holds with the production frame size, and `r10` is
    exactly one frame above the base of the 4 KiB guest stack. -/
theorem loop_entry_frameInv (ret : Nat → BitVec 64) :
    FrameInv loopArena true false 0x3ff40#64 { site := ret } 4096 { vm := loopVm0 } loopEntryHost := by
  obtain ⟨_, _, _, _, _, _, h⟩ := loop_entry_rel ret
  have hf : loopVm0.frames.size = 0 := by decide +kernel
  refine ⟨⟨h.ctx, h.gmem, h.depth, h.top, h.fp, h.sp,
      ⟨fun j hj => absurd hj (by change ¬ j < loopVm0.frames.size; omega), h.chain.link, h.chain.slot⟩⟩,
    loopArena_disjoint, ⟨4096, by decide, by change Stk.off _ loopVm0.frames.size ≤ 4096; rw [hf]; exact Nat.zero_le _, by decide⟩,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 65536 in
/-- The fragments of the block theorem on compiled IR: the loop program is operand well formed,
    its store and load through `r10` are frame slots, and its latch is a branch slot. -/
theorem loop_fragments : OperandWf loopIr ∧ loopIr.cfg.enableStackFrameGaps = false ∧
    frameSlot 4096 (loopIr.getSlot 3) = true ∧ frameSlot 4096 (loopIr.getSlot 5) = true ∧
    aluSlot (loopIr.getSlot 6) = true ∧ branchSlot (loopIr.getSlot 4) = true := by
  decide +kernel

#trjitt_verify_axioms loopArena_disjoint
#trjitt_verify_axioms loop_entry_frameInv
#trjitt_verify_axioms loop_fragments

end Trjitt.Backend.Arm64FrameWitness
