import Trjitt.Ir.PackedSem
import Trjitt.AxiomGate

/-!
# How a guest run ends with `ok`

`stepPackedIr_ok`: only an `exit` in the outermost activation halts with `ok`, if no syscall does. It leaves the
guest's memory and registers alone, so whatever a host mirrors in front of that `exit` is the guest's final state.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf

/-- No syscall halts with `ok`. The native ABI has no word for it. -/
def SyscallsNotOk (sys : SyscallHandler) : Prop := ∀ hash vm vm', vm.regs.size = 11 → sys hash vm ≠ .halt .ok vm'

theorem stepMacroCond_not_ok {st next : PackedIrState} {cost : Nat} {oocPc : Nat → Nat} {vm : VmState} : stepMacroCond st cost oocPc next ≠ .halt .ok vm := by
  intro h
  dsimp only [stepMacroCond] at h
  repeat' split at h
  all_goals cases h

theorem stepMacroFaultAt_not_ok {st : PackedIrState} {i : Nat} {code : ExitCode} {fvm vm : VmState} {memAt : Nat → GuestMem} (hc : code ≠ .ok) :
    stepMacroFaultAt st i code fvm memAt ≠ .halt .ok vm := by
  intro h
  dsimp only [stepMacroFaultAt] at h
  repeat' split at h
  all_goals first | (injection h with h _; exact hc h) | cases h

theorem stepWinStorePairCold_not_ok {p : PackedIrProg} {st : PackedIrState} {a b : UInt8} {n : Nat} {vm : VmState} :
    stepWinStorePairCold p st a b n ≠ .halt .ok vm := by
  intro h
  unfold stepWinStorePairCold at h
  split at h
  · dsimp only at h
    split at h; · cases h
    split at h; · cases h
    split at h; · exact stepMacroFaultAt_not_ok (by decide) h
    cases h
  · cases h

theorem stepOpView_ok {p : PackedIrProg} {sys : SyscallHandler} {op : IrOpView} {st : PackedIrState} {c : Bool} {vm : VmState} (hsys : SyscallsNotOk sys) (hr : st.vm.regs.size = 11)
    (h : stepOpView p sys op st c = .halt .ok vm) : op = .exit ∧ st.vm.frames.size = 0 ∧ vm = { st.vm with cu := st.vm.cu - 1 } := by
  cases op
  case exit =>
    simp only [stepOpView] at h
    split at h
    · cases h
    · rename_i hf
      injection h with _ h
      exact ⟨rfl, by simpa using hf, h.symm⟩
  case callSyscall hash =>
    exfalso
    simp only [stepOpView] at h
    split at h
    · cases h
    · rename_i hs
      injection h with h1 h2
      subst h1
      exact hsys _ _ _ (by exact hr) hs
  case nop => exact absurd h stepMacroCond_not_ok
  case macroOp kind _ _ _ _ _ _ _ _ _ =>
    exfalso
    simp only [stepOpView] at h
    cases kind <;> simp only [stepMacroOp, stepMacroFixed] at h <;> (repeat' split at h) <;>
      first
        | exact stepMacroCond_not_ok h
        | exact stepMacroFaultAt_not_ok (by decide) h
        | exact stepWinStorePairCold_not_ok h
        | cases h
  all_goals
    exfalso
    simp only [stepOpView] at h
    repeat' split at h
    all_goals cases h

/-- The instruction the guest runs next is an `exit`: the slot's own, or in the middle of a block the text's. -/
def AtExit (p : PackedIrProg) (st : PackedIrState) : Prop :=
  if st.coldMidBlock && !p.isLeader st.vm.pc then decodeAtWithMode p.version p.rawText st.vm.pc p.version.staticSyscalls = .ok .exit else p.getSlot st.vm.pc = .exit

/-- **A step that halts with `ok`** is an `exit` in the outermost activation. -/
theorem stepPackedIr_ok {p : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {vm : VmState} (hsys : SyscallsNotOk sys) (hr : st.vm.regs.size = 11)
    (h : stepPackedIr p sys st = .halt .ok vm) :
    st.vm.frames.size = 0 ∧ vm = { st.vm with cu := st.vm.cu - 1 } ∧ AtExit p st := by
  unfold stepPackedIr at h
  split at h; · cases h
  split at h; · cases h
  split at h
  · rename_i hc
    split at h; · cases h
    split at h
    · rename_i i hd
      obtain ⟨h1, h2, h3⟩ := stepOpView_ok hsys hr h
      refine ⟨h2, h3, ?_⟩
      unfold AtExit
      rw [hc, hd]
      cases i <;> first | rfl | cases h1
    · cases h
  · rename_i hc
    obtain ⟨h1, h2, h3⟩ := stepOpView_ok (st := { st with coldMidBlock := false }) hsys hr h
    refine ⟨h2, h3, ?_⟩
    unfold AtExit
    rw [Bool.not_eq_true] at hc
    rw [hc]; exact h1

#trjitt_verify_axioms stepPackedIr_ok

end Trjitt.Ir
