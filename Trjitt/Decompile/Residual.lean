import Trjitt.Decompile.Fetch

/-!
# Specialize instruction semantics before running a component

Abstract just the instruction fetch in the definition of stepInsn. Then
reduce both matches (slot and instruction) under the state lambda. This
keeps the reference arithmetic, metering, calls and fault paths in one
place. The kernel checks the result of staging by definitional equality.
-/

namespace Trjitt.Decompile
open Sbpf
open Lean Meta Elab Term

abbrev Action := SyscallHandler → VmState → StepOutcome

elab "abstractFetch%" : term => do
  let body := (← getConstInfo ``stepInsn).value!
  lambdaTelescope body fun args e => do
    let ty := mkApp (mkConst ``Option [.zero]) (mkConst ``Insn)
    withLocalDeclD `slot ty fun slot => do
      let e := e.replace fun t =>
        if t.isAppOfArity ``GetElem?.getElem! 8 && t.appArg!.isAppOf ``VmState.pc then
          some slot
        else none
      mkLambdaFVars #[args[0]!, slot, args[1]!, args[2]!] e

def fetched : VerifiedProgram → Option Insn → Action := abstractFetch%

theorem fetch_eq (p : VerifiedProgram) (sys : SyscallHandler) (s : VmState) :
    fetched p p.insns[s.pc]! sys s = stepInsn p sys s := rfl

/-- Eliminate the known opcode, leaving the machine inputs free. -/
elab "residual% " p:ident i:term:max : term => do
  let x ← elabTerm p (some (mkConst ``VerifiedProgram))
  let y ← elabTermEnsuringType i (mkApp (mkConst ``Option [.zero]) (mkConst ``Insn))
  let e := (mkApp2 (← getConstInfo ``fetched).value! x y).headBeta
  transform e (pre := fun t => do
    if t.isApp then
      if let some r ← reduceRecMatcher? t then return .visit r.headBeta
    return .continue)

def lower (p : VerifiedProgram) : Option Insn → Action
  | none => residual% p none
  | some (.alu64Imm op dst imm) => residual% p (some (.alu64Imm op dst imm))
  | some (.alu64Reg op dst src) => residual% p (some (.alu64Reg op dst src))
  | some (.alu32Imm op dst imm) => residual% p (some (.alu32Imm op dst imm))
  | some (.alu32Reg op dst src) => residual% p (some (.alu32Reg op dst src))
  | some (.endian kind dst) => residual% p (some (.endian kind dst))
  | some (.lddw dst imm) => residual% p (some (.lddw dst imm))
  | some (.ldx w dst src off) => residual% p (some (.ldx w dst src off))
  | some (.stx w dst src off) => residual% p (some (.stx w dst src off))
  | some (.stImm w dst off imm) => residual% p (some (.stImm w dst off imm))
  | some (.ja off) => residual% p (some (.ja off))
  | some (.jcc64Imm cond dst off imm) => residual% p (some (.jcc64Imm cond dst off imm))
  | some (.jcc64Reg cond dst src off) => residual% p (some (.jcc64Reg cond dst src off))
  | some (.jcc32Imm cond dst off imm) => residual% p (some (.jcc32Imm cond dst off imm))
  | some (.jcc32Reg cond dst src off) => residual% p (some (.jcc32Reg cond dst src off))
  | some (.callImm targetPc) => residual% p (some (.callImm targetPc))
  | some (.callSyscall hash) => residual% p (some (.callSyscall hash))
  | some (.callReg reg) => residual% p (some (.callReg reg))
  | some .exit => residual% p (some .exit)

theorem lower_eq (p : VerifiedProgram) (i : Option Insn) : lower p i = fetched p i := by
  cases i with
  | none => rfl
  | some i => cases i <;> rfl

#trjitt_verify_axioms lower_eq
end Trjitt.Decompile
