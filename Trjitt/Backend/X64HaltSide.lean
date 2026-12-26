import Trjitt.Backend.X64StepSide

/-!
# A halt keeps the return data, unless a system call makes it
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64ReturnSites

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend.X64HostOracle (HostSide)

/-- The state a step halts in has the return data the step began with. -/
def HaltSide (st : PackedIrState) : PackedStepOutcome → Prop
  | .halt _ vm => HostSide.of vm = .of st.vm
  | .haltSpan _ _ vm _ => HostSide.of vm = .of st.vm
  | _ => True

theorem stepOpView_haltSide (p : PackedIrProg) (sys : SyscallHandler) (op : IrOpView) (st : PackedIrState) (c : Bool) (hns : ∀ h, op ≠ .callSyscall h) :
    HaltSide st (stepOpView p sys op st c) := by
  have hmc : ∀ {cost : Nat} {oocPc : Nat → Nat} {next : PackedIrState}, HaltSide st (stepMacroCond st cost oocPc next) := by
    intro cost oocPc next
    dsimp only [stepMacroCond]; split; · split <;> exact rfl
    split <;> exact trivial
  have hmf : ∀ {i : Nat} {code : ExitCode} {vm : VmState} {memAt : Nat → GuestMem}, HostSide.of vm = .of st.vm → HaltSide st (stepMacroFaultAt st i code vm memAt) := by
    intro _ _ _ _ h
    dsimp only [stepMacroFaultAt]; split <;> split <;> first | exact rfl | exact h
  cases op with
  | callSyscall h => exact absurd rfl (hns h)
  | empty => exact rfl
  | callImm _ | callReg _ | exit =>
    simp only [stepOpView]
    repeat' split
    all_goals first | exact rfl | exact trivial
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _
  | ldx _ _ _ _ | fastFrameLoad _ _ _ | fastWinLoad _ _ _ _ _ _
  | stx _ _ _ _ | stImm _ _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    simp only [stepOpView]; split
    · exact rfl
    · exact trivial
  | endian _ _ | lddw _ _ | frameBump _
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _
  | checkedWindow _ _ _ _ _ => exact trivial
  | nop _ => simp only [stepOpView, stepMacroFixed]; exact hmc
  | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
    simp only [stepOpView]
    split; · exact rfl
    split; · exact rfl
    exact trivial
  | macroOp kind _ _ _ _ _ _ _ arg0 _ =>
    simp only [stepOpView]
    cases kind with
    | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64 =>
      simp only [stepMacroOp, stepMacroFixed]; exact hmc
    | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 | u128Add | u128Sub =>
      simp only [stepMacroOp]; exact hmc
    | constUdiv64 =>
      simp only [stepMacroOp, stepMacroFixed]
      by_cases hz : ((arg0 >>> 1 &&& 1) == 1) = true
      · simp only [hz, ↓reduceIte]; split
        · exact rfl
        · exact hmc
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]; split
        · exact rfl
        · exact hmc
    | constUdiv32 =>
      simp only [stepMacroOp, stepMacroFixed]; split
      · exact rfl
      · exact hmc
    | pubkeyEqBranch =>
      simp only [stepMacroOp]; split
      · split
        · exact hmc
        · exact rfl
      · split
        · split
          · exact hmc
          all_goals exact hmf rfl
        · exact rfl
    | winLoadPair64 =>
      simp only [stepMacroOp]
      split; · exact rfl
      split; · exact rfl
      split; · exact hmf rfl
      exact trivial
    | winStorePair64 =>
      have hcw : ∀ (ra rb : UInt8) (npc : Nat), HaltSide st (stepWinStorePairCold p st ra rb npc) := by
        intro ra rb npc; unfold stepWinStorePairCold
        cases p.getSlot (st.vm.pc + 1) with
        | fastWinStoreReg _ w _ _ _ _ =>
          cases w with
          | b8 =>
            dsimp only
            split; · exact rfl
            split; · exact rfl
            split; · exact hmf rfl
            exact trivial
          | _ => exact rfl
        | _ => exact rfl
      simp only [stepMacroOp]; split
      · split
        · split; · exact rfl
          exact trivial
        · exact hcw _ _ _
      · exact hcw _ _ _

#trjitt_verify_axioms stepOpView_haltSide

end Trjitt.Backend.X64ReturnSites
