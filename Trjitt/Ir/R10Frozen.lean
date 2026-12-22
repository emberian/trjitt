import Trjitt.Ir.OperandWf
import Trjitt.Ir.PassBase

/-!
# `r10` moves only by stack bumps, calls and returns

The verifier rejects every write to `r10` except the manual stack bump of the versions that have
one. `stepPackedIr_r10` is that rule as a fact about the semantics: a continuing step of an
operand-well-formed program leaves `r10` alone unless the op is in `movesR10`.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf

/-- Ops that may change `r10`: the manual bump (raw and lowered), calls, returns, and syscalls,
    whose handler is arbitrary. -/
def movesR10 : IrOpView → Bool
  | .alu64Imm aop dst _ => dst == 10 && aop == .add
  | .frameBump _ | .callImm _ | .callReg _ | .callSyscall _ | .exit => true
  | _ => false

section
variable {c : UInt64}

/-- Both continuing outcomes of `o` have `r10 = c`. -/
private def Keeps10 (c : UInt64) (o : PackedStepOutcome) (st' : PackedIrState) : Prop :=
  (o = .cont st' → st'.vm.getReg 10 = c) ∧
  ∀ extra sv, o = .contSpan extra st' sv → st'.vm.getReg 10 = c

private theorem setReg10 {vm : VmState} {dst : Reg} {v : UInt64} (hd : dst.toNat < 10)
    (h : vm.getReg 10 = c) : (vm.setReg dst v).getReg 10 = c := by
  rw [vmState_getReg_setReg_ne _ dst 10 v (fun e => by rw [← e] at hd; exact absurd hd (by decide))]
  exact h

private theorem halt10 {code : ExitCode} {vm' : VmState} {st' : PackedIrState} :
    Keeps10 c (.halt code vm') st' :=
  ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩

private theorem cont10 {n st' : PackedIrState} (h : n.vm.getReg 10 = c) :
    Keeps10 c (.cont n) st' :=
  ⟨fun e => (by injection e with e; subst e; exact h), fun _ _ e => (by cases e)⟩

private theorem span10 {n st' : PackedIrState} {k : Nat} {sv : Nat → VmState}
    (h : n.vm.getReg 10 = c) : Keeps10 c (.contSpan k n sv) st' :=
  ⟨fun e => (by cases e), fun _ _ e => (by injection e with _ e _; subst e; exact h)⟩

private theorem cond10 {st st' n : PackedIrState} {cost : Nat} {oocPc : Nat → Nat}
    (h : n.vm.getReg 10 = c) : Keeps10 c (stepMacroCond st cost oocPc n) st' := by
  unfold stepMacroCond
  dsimp only
  repeat' split
  all_goals first
    | exact cont10 h
    | exact span10 h
    | exact ⟨fun e => (by cases e), fun _ _ e => (by cases e)⟩

private theorem fault10 {st st' : PackedIrState} {slotIdx : Nat} {code : ExitCode}
    {faultVm : VmState} {memAt : Nat → GuestMem} :
    Keeps10 c (stepMacroFaultAt st slotIdx code faultVm memAt) st' := by
  unfold stepMacroFaultAt
  dsimp only
  repeat' split
  all_goals exact ⟨fun e => (by cases e), fun _ _ e => (by cases e)⟩

private theorem macro10 (prog : PackedIrProg) {st st' : PackedIrState} {kind : MacroKind}
    {span cuT cuA r0 r1 r2 r3 : UInt8} {arg0 arg1 : UInt32}
    (hok : macroOperandOk kind cuT cuA r0 r1 r2 r3 arg0 = true) (h : st.vm.getReg 10 = c) :
    Keeps10 c (stepMacroOp prog st kind span cuT cuA r0 r1 r2 r3 arg0 arg1) st' := by
  cases kind with
  | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64 | csel64
  | boolCset64 | satSub64 | uMin64 | uMax64 =>
    have hd : r0.toNat < 10 := by
      simp only [macroOperandOk, wregOk, Bool.and_eq_true, decide_eq_true_eq] at hok; simp_all
    simp only [stepMacroOp, stepMacroFixed]
    exact cond10 (setReg10 hd h)
  | u128Add | u128Sub =>
    simp only [macroOperandOk, wregOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [stepMacroOp]
    exact cond10 (setReg10 hok.1.1.1.2 (setReg10 hok.1.1.1.1 h))
  | constUdiv64 =>
    simp only [macroOperandOk, wregOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [stepMacroOp, stepMacroFixed]
    by_cases hz : ((arg0 >>> 1 &&& 1) == 1) = true <;>
      simp only [hz, Bool.false_eq_true, ↓reduceIte] <;> split
    all_goals first | exact halt10 | exact cond10 (setReg10 hok.1 h)
  | constUdiv32 =>
    simp only [macroOperandOk, wregOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [stepMacroOp, stepMacroFixed]
    split
    · exact halt10
    · exact cond10 (setReg10 hok.1 h)
  | pubkeyEqBranch =>
    simp only [stepMacroOp]
    split
    · split
      · exact cond10 h
      · exact halt10
    · split
      · split
        · exact cond10 h
        all_goals exact fault10
      · exact halt10
  | winLoadPair64 =>
    simp only [macroOperandOk, wregOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [stepMacroOp]
    split; · exact halt10
    split; · exact halt10
    split; · exact fault10
    exact span10 (setReg10 hok.1.2 (setReg10 hok.1.1.2 h))
  | winStorePair64 =>
    have cold : Keeps10 c (stepWinStorePairCold prog st r1 r2
        (st.vm.pc + if (span == 0) = true then 1 else span.toNat)) st' := by
      unfold stepWinStorePairCold
      split
      · dsimp only
        split; · exact halt10
        split; · exact halt10
        split; · exact fault10
        exact span10 h
      · exact halt10
    simp only [stepMacroOp]
    split
    · split
      · split
        · exact halt10
        · exact span10 h
      · exact cold
    · exact cold

/-- One op of an operand-well-formed program. -/
theorem stepOpView_r10 (prog : PackedIrProg) (sys : SyscallHandler) {op : IrOpView} {n pc : Nat}
    {st st' : PackedIrState} (coldNext : Bool)
    (hok : op.operandOk prog.version n pc = true) (hm : movesR10 op = false)
    (h : stepOpView prog sys op st coldNext = .cont st' ∨
      ∃ k sv, stepOpView prog sys op st coldNext = .contSpan k st' sv) :
    st'.vm.getReg 10 = st.vm.getReg 10 := by
  suffices key : Keeps10 (st.vm.getReg 10) (stepOpView prog sys op st coldNext) st' by
    rcases h with h | ⟨k, sv, h⟩
    · exact key.1 h
    · exact key.2 k sv h
  have h1 : VmState.getReg { st.vm with cu := st.vm.cu - 1 } 10 = st.vm.getReg 10 := rfl
  cases op with
  | empty => exact halt10
  | frameBump _ | callImm _ | callReg _ | callSyscall _ | exit => cases hm
  | alu64Imm aop dst _ =>
    have hd : dst.toNat < 10 := by
      simp only [IrOpView.operandOk, wregOk, Bool.or_eq_true, decide_eq_true_eq] at hok
      rcases hok with h | h
      · exact h
      · simp only [Bool.and_eq_true] at h
        simp only [movesR10, h.1.1, h.1.2, Bool.and_self] at hm
        cases hm
    simp only [stepOpView]
    split
    · exact halt10
    · exact cont10 (setReg10 hd h1)
  | alu64Reg _ dst _ | alu32Imm _ dst _ | alu32Reg _ dst _ =>
    have hd : dst.toNat < 10 := by
      simp only [IrOpView.operandOk, wregOk, Bool.and_eq_true, decide_eq_true_eq] at hok; simp_all
    simp only [stepOpView]
    split
    · exact halt10
    · exact cont10 (setReg10 hd h1)
  | endian _ dst | lddw dst _ =>
    have hd : dst.toNat < 10 := by
      simp only [IrOpView.operandOk, wregOk, Bool.and_eq_true, decide_eq_true_eq] at hok; simp_all
    simp only [stepOpView]
    exact cont10 (setReg10 hd h1)
  | ldx _ dst _ _ | fastFrameLoad _ dst _ | fastWinLoad _ _ dst _ _ _ =>
    have hd : dst.toNat < 10 := by
      simp only [IrOpView.operandOk, wregOk, Bool.and_eq_true, decide_eq_true_eq] at hok; simp_all
    simp only [stepOpView]
    split
    · exact halt10
    · exact cont10 (setReg10 hd h1)
  | stx _ _ _ _ | stImm _ _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    simp only [stepOpView]
    split
    · exact halt10
    · exact cont10 h1
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView]
    exact cont10 h1
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView]
    refine cont10 ?_
    unfold PackedIrState.setWin
    split <;> exact h1
  | nop _ =>
    simp only [stepOpView, stepMacroFixed]
    exact cond10 rfl
  | fusedCmpBranch _ _ aop _ dst _ _ _ _ =>
    have hd : dst.toNat < 10 := by
      simp only [IrOpView.operandOk, wregOk, Bool.and_eq_true, decide_eq_true_eq] at hok; simp_all
    simp only [stepOpView]
    split; · exact halt10
    split; · exact halt10
    refine span10 ?_
    cases fusedWritesDst aop
    · exact h1
    · exact setReg10 hd h1
  | macroOp kind _ _ _ _ _ _ _ arg0 _ =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok
    exact macro10 prog hok.1.1 rfl

/-- **Verified programs write `r10` only through stack bumps, calls and returns.** -/
theorem stepPackedIr_r10 {ir : PackedIrProg} {sys : SyscallHandler} {st st' : PackedIrState}
    (hwf : OperandWf ir) (hcold : st.coldMidBlock = false)
    (hm : movesR10 (ir.getSlot st.vm.pc) = false)
    (h : stepPackedIr ir sys st = .cont st' ∨
      ∃ k sv, stepPackedIr ir sys st = .contSpan k st' sv) :
    st'.vm.getReg 10 = st.vm.getReg 10 := by
  unfold stepPackedIr at h
  by_cases h0 : st.vm.cu ≤ 0
  · simp [h0] at h
  by_cases h1 : st.vm.pc ≥ ir.numSlots
  · simp [h0, h1] at h
  simp only [h0, h1, hcold, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  exact stepOpView_r10 ir sys (st := { st with coldMidBlock := false }) false
    (hwf _ (Nat.lt_of_not_le h1)) hm h

end

#trjitt_verify_axioms stepOpView_r10
#trjitt_verify_axioms stepPackedIr_r10

end Trjitt.Ir
