import Trjitt.Decompile.Symbolic
import Trjitt.Decompile.Generate

/-! Compile a store-producing trace inside a call. The annotations identify
logical values of loads and physical store positions. Each is checked at
the access. Opcode selection, register dependencies, arithmetic, the final
memory expression and its proof are generated from the relocated words. -/

namespace Trjitt.Decompile
open Sbpf Lean Elab Command

/-- A cursor after a derived byte update. -/
abbrev AtData (p : VerifiedProgram) (sys : SyscallHandler) (origin : StepOutcome)
    (out : ByteArray) :=
  { x : Cursor p sys origin // x.vm.mem.input.data = out }

private def operation : AluOp → CommandElabM Term
  | .add => `(AluOp.add)
  | .sub => `(AluOp.sub)
  | .mov => `(AluOp.mov)
  | .and => `(AluOp.and)
  | op => throwError "unsupported operation {repr op}"

elab "#derive_update " fn:ident checker:ident "(" arg:ident ":" ty:term "," buf:ident "," fee:ident ")"
    &"reads" "[" inputs:term,* "]" &"writes" "[" outputs:term,* "]"
    &"until" exitPc:num "from" "[" spans:(num str),* "]" : command => do
  let mut regs : Array (Option Term) := Array.replicate 11 none
  let mut result : Term := buf
  let mut reads := inputs.getElems.toList
  let mut writes := outputs.getElems.toList
  let mut steps := #[]
  for span in spans.getElems do
    let first := span.raw[0].isNatLit?.get!
    let bytes ← fromHex span.raw[1].isStrLit?.get!
    for k in [:bytes.size / 8] do
      let pc := first + k
      let .ok i := decodeAt .v0 bytes k | throwError "bad instruction at {pc}"
      steps := steps.push (← `(doElem| unless y.cursor.vm.pc == $(lit pc) do throw "wrong update PC"))
      match i with
      | .ldx .b8 d r off =>
        let val :: rest := reads | throwError "missing input at {pc}"
        reads := rest
        regs := regs.set! d.toNat (some val)
        steps := steps.push (← `(doElem| let y ← y.read $(lit d.toNat) $(lit r.toNat) (Int16.ofUInt16 $(lit off.toUInt16.toNat)) $val))
      | .stx .b8 d r off =>
        let pos :: rest := writes | throwError "missing output at {pc}"
        writes := rest
        let some v := regs[r.toNat]! | throwError "unknown store value at {pc}"
        result ← `(write64 $result $pos $v)
        steps := steps.push (← `(doElem| let y ← y.write $(lit d.toNat) $(lit r.toNat) (Int16.ofUInt16 $(lit off.toUInt16.toNat)) $pos))
      | .alu64Reg op d r =>
        let some v := regs[r.toNat]! | throwError "unknown operand at {pc}"
        let old ← if op == .mov then `(0) else
          match regs[d.toNat]! with
          | some x => pure x
          | none => throwError "unknown accumulator at {pc}"
        regs := regs.set! d.toNat (some (← alu op old v))
        steps := steps.push (← `(doElem| let y ← y.alu $(← operation op) $(lit d.toNat) $(lit r.toNat)))
      | .alu64Imm op d imm =>
        let old ← if op == .mov then `(0) else
          match regs[d.toNat]! with
          | some x => pure x
          | none => throwError "unknown accumulator at {pc}"
        regs := regs.set! d.toNat (some (← alu op old (lit (sext32To64 imm).toNat)))
        steps := steps.push (← `(doElem| let y ← y.imm $(← operation op) $(lit d.toNat) (Int32.ofUInt32 $(lit imm.toUInt32.toNat))))
      | .jcc64Reg .. | .jcc64Imm .. =>
        let raw := (bytes.extract (8*k) (8*k+8)).data.map (fun x => lit x.toNat)
        steps := steps.push (← `(doElem| unless p.insns[$(lit pc)]?.join == some (single (ByteArray.mk #[$raw,*])) do throw "wrong update branch"))
        steps := steps.push (← `(doElem| let y ← y.branch))
      | _ => throwError "unsupported update instruction at {pc}"
  unless reads.isEmpty && writes.isEmpty do throwError "unused update annotation"
  elabCommand (← `(def $fn ($arg:ident : $ty) ($buf:ident : ByteArray) ($fee:ident : UInt64) := $result))
  let mut body ← `(do
    unless y.cursor.vm.pc == $exitPc do throw "missing update join"
    return ⟨y.cursor, by
      rw [y.data, $fn:ident]
      simp (disch := first | decide | simp [array_set_bang_size, Symbolic.initial])
        only [getElem_bang_set_bang_self, getElem_bang_set_bang_ne,
          evalAlu64, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.getD]
      all_goals rfl⟩)

  for step in steps.reverse do
    body ← `(do $step:doElem; ($body))
  elabCommand (← `(def $checker {p : VerifiedProgram} {sys : SyscallHandler} {origin : StepOutcome}
      (x : Cursor p sys origin) ($arg:ident : $ty) ($fee:ident : UInt64) :
      Except String (AtData p sys origin ($fn $arg x.vm.mem.input.data $fee)) := do
    let $buf := x.vm.mem.input.data
    let y ← Symbolic.enter x
    ($body)))

end Trjitt.Decompile
