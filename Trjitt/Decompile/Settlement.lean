import Trjitt.Decompile.Symbolic
import Trjitt.Decompile.Layout

/-! Token-2022 balance updates. Symbolic transformers check the live
stack reads and the actual verified instructions at each cutpoint. -/
namespace Trjitt.Decompile.Token2022
open Sbpf Layout

/-- The four distinct headers in TransferChecked are source, mint,
destination and authority. All cursor advances use serialized lengths. -/
structure Fields where
  mint : Nat
  dest : Nat
  auth : Nat
  ix : Nat
  deriving Repr

def fields (b : ByteArray) : Fields :=
  let m := next b first
  let d := next b m
  let a := next b d
  ⟨m, d, a, next b a + 8⟩

abbrev src := amountField first
abbrev dst (f : Fields) := amountField f.dest
abbrev supply (f : Fields) := data f.mint + 36
def request (f : Fields) (b : ByteArray) := readU64LE b (f.ix + 1)

def settle (f : Fields) (b : ByteArray) (fee : UInt64) :=
  let amount := request f b
  write64 (write64 b src (readU64LE b src - amount))
    (dst f) (readU64LE b (dst f) + (amount - fee))

def withhold (b : ByteArray) (pos : Nat) (fee : UInt64) :=
  write64 b pos (readU64LE b pos + fee)

variable {p : VerifiedProgram} {sys : SyscallHandler} {origin : StepOutcome}

/-- A cursor after a derived byte update. -/
abbrev AtData (p : VerifiedProgram) (sys : SyscallHandler) (origin : StepOutcome)
    (out : ByteArray) :=
  { x : Cursor p sys origin // x.vm.mem.input.data = out }

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

local macro "close_registers" : tactic =>
  `(tactic| simp (disch := first | decide | simp [array_set_bang_size, Symbolic.initial])
    only [getElem_bang_set_bang_self, getElem_bang_set_bang_ne,
      evalAlu64, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.getD])

/-- PCs 31775–31795. The checked successor of each comparison is
constrained by the subsequent fetch or the final join test. -/
def postBalances (x : Cursor p sys origin) (f : Fields) (fee : UInt64) :
    Except String (AtData p sys origin (settle f x.vm.mem.input.data fee)) := do
  unless x.vm.pc == 31775 do throw "missing debit block"
  let b := x.vm.mem.input.data
  let amount := request f b
  let y ← Symbolic.enter x
  let y ← y.read 1 10 (-560) amount
  let y ← y.read 3 10 (-616) (readU64LE b src)
  let y ← y.alu .sub 3 1
  let y ← y.read 2 10 (-592) (base + UInt64.ofNat (data first))
  let y ← y.write 2 3 64 src
  let y ← y.imm .mov 9 14
  let y ← y.read 2 10 (-632) fee
  let y ← y.branch
  let y ← y.read 2 10 (-560) amount
  let y ← y.read 1 10 (-632) fee
  let y ← y.alu .sub 2 1
  let y ← y.read 3 6 64 (readU64LE b (dst f))
  let y ← y.alu .mov 1 3
  let y ← y.alu .add 1 2
  let y ← y.imm .mov 7 0
  let y ← y.imm .mov 2 1
  let y ← y.branch
  let y ← y.imm .mov 2 0
  let y ← y.imm .and 2 1
  let y ← y.branch
  let y ← y.write 6 1 64 (dst f)
  unless y.cursor.vm.pc == 31796 do throw "missing credit join"
  return ⟨y.cursor, by
    rw [y.data, settle]
    close_registers
    rfl
    ⟩

/-- PCs 31807–31816 and the joined store at 31917. -/
def postWithheld (x : Cursor p sys origin) (pos : Nat) (fee : UInt64) :
    Except String (AtData p sys origin (withhold x.vm.mem.input.data pos fee)) := do
  unless x.vm.pc == 31807 do throw "missing withholding block"
  let y ← Symbolic.enter x
  let y ← y.read 3 1 0 (readU64LE x.vm.mem.input.data pos)
  let y ← y.alu .mov 2 3
  let y ← y.read 4 10 (-632) fee
  let y ← y.alu .add 2 4
  let y ← y.imm .mov 4 1
  let y ← y.branch
  let y ← y.imm .mov 4 0
  let y ← y.imm .mov 3 14
  let y ← y.imm .and 4 1
  let y ← y.branch
  let y ← y.write 1 2 0 pos
  unless y.cursor.vm.pc == 31918 do throw "missing withholding join"
  return ⟨y.cursor, by
    rw [y.data, withhold]
    close_registers
    ⟩

#trjitt_verify_axioms postBalances
#trjitt_verify_axioms postWithheld
end Trjitt.Decompile.Token2022
