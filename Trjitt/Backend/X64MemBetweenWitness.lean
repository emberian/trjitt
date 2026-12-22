import Trjitt.Backend.X64MemBetween
import Trjitt.Backend.X64OpSimMemWitness

/-!
# A machine state that satisfies the joint invariant

The state of `X64OpSimMemWitness`, seen through a placement: `Live` holds of it, and so does what the
theorems of `X64MemBetween` assume about the placement, all at once.
-/

namespace Trjitt.Backend.X64MemBetweenWitness

open Trjitt.Sbpf Trjitt.Ir Trjitt.Emit.MemAndCallSim
open Trjitt.Tactics.FrameSpec (CodeBuf)
open Trjitt.Backend Trjitt.Backend.X64Adequacy Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64MemBetween Trjitt.Backend.X64OpSimMemWitness

/-- The placement of the witness state. -/
def witAbi : X64Abi where
  codeBase := 0x100000
  codeLen := 4096
  ctx := 0x200000
  stackBase := 0x400000
  stackDepth := 568
  retAddr := 0
  saved := ⟨0, 0, 0, 0, 0, 0⟩
  rodataPtr := 0
  stackPtr := 0
  heapPtr := 0x400800
  inputPtr := 0
  syscallTramp := 0x500000
  userData := 0

theorem witAbi_wf : AbiWf witAbi := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · unfold HostSpan.canonicalLa48; decide
  · have key : ∀ i j : Fin 7, i ≠ j → ((witAbi.spans .zero)[i.val]'(by simp)).disjoint
        ((witAbi.spans .zero)[j.val]'(by simp)) := by unfold HostSpan.disjoint; decide
    exact fun i j hi hj hne => key ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ fun e => hne (congrArg Fin.val e)

theorem wit_site : witAbi.site witSt.vm 0 (fun _ _ => True) (fun _ _ => True) = witSite := by
  have h : witAbi.callerWord = fun _ => 0 := by
    funext i
    unfold X64Abi.callerWord
    split <;> rfl
  unfold X64Abi.site
  rw [h]
  rfl

/-- **The assumptions of the joint theorems hold together**: a well-formed placement with room for the call
    depth, and a state between slots with one unit of the block debit outstanding. -/
theorem live_inhabited (cfg : AgaveConfig) (hg : cfg.enableStackFrameGaps = false) (hd : cfg.maxCallDepth = 0) :
    ∃ (a : X64Abi) (st : PackedIrState) (s : ZellicX86.State), AbiWf a ∧ StackRoom a cfg ∧
      Live X64Machine.zellicBaseProfile a ByteArray.empty .v3 cfg st.vm 0 (fun _ _ => True) (fun _ _ => True)
        (s.cpu.rip - a.codeBase).toNat st 1 s :=
  ⟨witAbi, witSt, witHost, witAbi_wf, by unfold StackRoom; rw [hd]; decide, wit_boundary,
    ⟨by decide +kernel, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, witLayout, by
      rw [wit_site]; exact wit_memInv cfg hg⟩

#trjitt_verify_axioms witAbi_wf
#trjitt_verify_axioms live_inhabited

end Trjitt.Backend.X64MemBetweenWitness
