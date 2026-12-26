import Trjitt.Ir.PackedSem
import Trjitt.Backend.X64HostOracle

/-!
# Only a system call touches the return data
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64ReturnSites

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend.X64HostOracle (HostSide)

/-- What a syscall may change beside registers and memory. -/
abbrev sideOf (st : PackedIrState) : HostSide := .of st.vm

/-- In compiled code and in the program's text (`c`) alike. -/
theorem stepOpView_sideAt (p : PackedIrProg) (sys : SyscallHandler) (op : IrOpView) {st st' : PackedIrState} {c : Bool}
    (hns : ∀ h, op ≠ .callSyscall h) :
    (stepOpView p sys op st c = .cont st' → sideOf st' = sideOf st) ∧
    (∀ e sv, stepOpView p sys op st c = .contSpan e st' sv → sideOf st' = sideOf st) := by
  have hmc : ∀ {cost : Nat} {oocPc : Nat → Nat} {nextSt : PackedIrState}, sideOf nextSt = sideOf st →
      (stepMacroCond st cost oocPc nextSt = .cont st' → sideOf st' = sideOf st) ∧
      (∀ e sv, stepMacroCond st cost oocPc nextSt = .contSpan e st' sv → sideOf st' = sideOf st) := by
    intro cost oocPc nextSt hn
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · injection h with h; subst h; exact hn
      cases h
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · cases h
      injection h with _ h _; subst h; exact hn
  have hmf : ∀ {slotIdx : Nat} {code : ExitCode} {faultVm : VmState} {memAt : Nat → GuestMem},
      (stepMacroFaultAt st slotIdx code faultVm memAt = .cont st' → sideOf st' = sideOf st) ∧
      (∀ e sv, stepMacroFaultAt st slotIdx code faultVm memAt = .contSpan e st' sv → sideOf st' = sideOf st) := by
    intro _ _ _ _
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
    · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
  have hh : ∀ {c : ExitCode} {vm : VmState}, ((PackedStepOutcome.halt c vm) = .cont st' → sideOf st' = sideOf st) ∧
      (∀ e sv, (PackedStepOutcome.halt c vm) = .contSpan e st' sv → sideOf st' = sideOf st) :=
    fun {_ _} => ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  have hc : ∀ {s : PackedIrState}, sideOf s = sideOf st →
      ((PackedStepOutcome.cont s) = .cont st' → sideOf st' = sideOf st) ∧
      (∀ e sv, (PackedStepOutcome.cont s) = .contSpan e st' sv → sideOf st' = sideOf st) :=
    fun {_} hs => ⟨fun h => (by injection h with h; subst h; exact hs), fun _ _ h => (by cases h)⟩
  cases op with
  | empty => exact hh
  | callSyscall h => exact absurd rfl (hns h)
  | callImm _ | callReg _ | exit =>
    simp only [stepOpView]
    repeat' split
    all_goals first | exact hh | exact hc rfl
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _
  | ldx _ _ _ _ | fastFrameLoad _ _ _ | fastWinLoad _ _ _ _ _ _
  | stx _ _ _ _ | stImm _ _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    simp only [stepOpView]; split
    · exact hh
    · exact hc rfl
  | endian _ _ | lddw _ _ | frameBump _
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView]; exact hc rfl
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView]
    exact hc (by unfold PackedIrState.setWin; split <;> rfl)
  | nop _ => simp only [stepOpView, stepMacroFixed]; exact hmc rfl
  | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
    simp only [stepOpView]
    split; · exact hh
    split; · exact hh
    exact ⟨fun h => (by cases h), fun _ _ h => (by injection h with _ h _; subst h; rfl)⟩
  | macroOp kind _ _ _ _ _ _ _ arg0 _ =>
    simp only [stepOpView]
    cases kind with
    | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64 =>
      simp only [stepMacroOp, stepMacroFixed]; exact hmc rfl
    | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 | u128Add | u128Sub =>
      simp only [stepMacroOp]; exact hmc rfl
    | constUdiv64 =>
      simp only [stepMacroOp, stepMacroFixed]
      by_cases hz : ((arg0 >>> 1 &&& 1) == 1) = true
      · simp only [hz, ↓reduceIte]; split
        · exact hh
        · exact hmc rfl
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]; split
        · exact hh
        · exact hmc rfl
    | constUdiv32 =>
      simp only [stepMacroOp, stepMacroFixed]; split
      · exact hh
      · exact hmc rfl
    | pubkeyEqBranch =>
      simp only [stepMacroOp]; split
      · split
        · exact hmc rfl
        · exact hh
      · split
        · split
          · exact hmc rfl
          all_goals exact hmf
        · exact hh
    | winLoadPair64 =>
      simp only [stepMacroOp]
      split; · exact hh
      split; · exact hh
      split; · exact hmf
      exact ⟨fun h => (by cases h), fun _ _ h => (by injection h with _ h _; subst h; rfl)⟩
    | winStorePair64 =>
      have hcw : ∀ (ra rb : UInt8) (npc : Nat) (st' : PackedIrState) (e : Nat) (sv : Nat → VmState),
          (stepWinStorePairCold p st ra rb npc = .cont st' → sideOf st' = sideOf st) ∧
          (stepWinStorePairCold p st ra rb npc = .contSpan e st' sv → sideOf st' = sideOf st) := by
        intro ra rb npc _ _ _; unfold stepWinStorePairCold
        cases p.getSlot (st.vm.pc + 1) with
        | fastWinStoreReg _ w _ _ _ _ =>
          cases w with
          | b8 =>
            dsimp only
            split; · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
            split; · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
            split; · exact ⟨fun h => (by dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)),
                             fun h => (by dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h))⟩
            exact ⟨fun h => (by cases h), fun h => (by injection h with _ h _; subst h; rfl)⟩
          | _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
        | _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      simp only [stepMacroOp]; split
      · split
        · split; · exact hh
          exact ⟨fun h => (by cases h), fun _ _ h => (by injection h with _ h _; subst h; rfl)⟩
        · exact ⟨(hcw _ _ _ _ 0 fun _ => st.vm).1, fun e sv => (hcw _ _ _ _ e sv).2⟩
      · exact ⟨(hcw _ _ _ _ 0 fun _ => st.vm).1, fun e sv => (hcw _ _ _ _ e sv).2⟩

theorem stepOpView_side (p : PackedIrProg) (sys : SyscallHandler) (op : IrOpView) {st st' : PackedIrState}
    (hns : ∀ h, op ≠ .callSyscall h) :
    (stepOpView p sys op st false = .cont st' → sideOf st' = sideOf st) ∧
    (∀ e sv, stepOpView p sys op st false = .contSpan e st' sv → sideOf st' = sideOf st) := stepOpView_sideAt p sys op hns

#trjitt_verify_axioms stepOpView_side

end Trjitt.Backend.X64ReturnSites
