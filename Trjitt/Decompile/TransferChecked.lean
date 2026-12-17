import Trjitt.Decompile.Accounting
import Trjitt.MainnetInputs

/-! Entry-to-exit certificates for successful Token-2022 owner transfers.
Execution of the generated components discharges control-flow and call
obligations. Arithmetic comes from the symbolic settlement rules. -/
namespace Trjitt.Decompile.Token2022
open Sbpf MainnetBench SvmSyscalls Layout

variable {elf b : ByteArray} {p : VerifiedProgram} {sys : SyscallHandler} {origin : StepOutcome}

/-- At the balance join, independent of how the program chose its fee. -/
structure Paid (p : VerifiedProgram) (sys : SyscallHandler) (origin : StepOutcome)
    (b : ByteArray) (fee : UInt64) where
  cursor : Cursor p sys origin
  accounts : Balances b cursor.vm.mem.input.data (fields b) fee

def pay (x : Cursor p sys origin) (b : ByteArray) (fee : UInt64) :
    Except String (Paid p sys origin b fee) := do
  let pre := x.vm.mem.input.data
  let f := fields b
  if same : SameInputs b pre f then
    if bounds : Bounds pre f fee then
      let y ← postBalances x f fee
      return ⟨y.val, by rw [y.property]; exact settle_correct same bounds⟩
    else throw "invalid transfer bounds"
  else throw "transfer inputs changed before the debit"

/-- What a client can conclude at the instruction boundary. -/
def Effect (b : ByteArray) (fee : UInt64) (result : StepOutcome) : Prop :=
  ∃ s, result = .halt .ok s ∧ s.getReg 0 = 0 ∧ Balances b s.mem.input.data (fields b) fee

def execute (c : Image elf) (b : ByteArray) (sys : SyscallHandler) (cu : Int64) (n : Nat) :=
  runFuel c.prog sys n (scenarioVm c.loaded c.prog b cu)

structure Success (origin : StepOutcome) (b : ByteArray) (fee : UInt64) where
  out : VmState
  halt : origin = .halt .ok out
  ok : out.getReg 0 = 0
  accounts : Balances b out.mem.input.data (fields b) fee

theorem Success.effect {fee : UInt64} (s : Success origin b fee) : Effect b fee origin :=
  ⟨s.out, s.halt, s.ok, s.accounts⟩

/-- A frame check across the remaining compiled code, independent of
the amounts. A CPI or native transfer that changes the buffer will fail. -/
def finishFramed (x : Cursor p sys origin) (g : Graph p) :
    Except String { t : VmState // origin = .halt .ok t ∧ t.getReg 0 = 0 ∧
      t.mem.input.data = x.vm.mem.input.data } := do
  let t ← x.finish g
  if ok : t.val.getReg 0 = 0 then
    if frame : t.val.mem.input.data = x.vm.mem.input.data then
      return ⟨t.val, t.property, ok, frame⟩
    else throw "input changed during cleanup"
  else throw "program returned an error"

def checkInstruction (b : ByteArray) : Bool := Id.run do
  if b.size < 96 || readU64LE b 0 != 4 then return false
  let mut h := first
  for _ in [:4] do
    if h + 88 > b.size || b.get! h != 255 then return false
    h := next b h
  if h + 18 > b.size || readU64LE b h != 10 || b.get! (h+8) != 12 then return false
  return true

def plain (c : Image elf) (b : ByteArray) (sys : SyscallHandler) (cu : Int64) (n : Nat) :
    Except String (Success (execute c b sys cu n) b 0) := do
  unless checkInstruction b do throw "expected four-account TransferChecked"
  let f := fields b
  unless readU64LE b (lengthField first) == 165 && readU64LE b (lengthField f.mint) == 82 &&
    readU64LE b (lengthField f.dest) == 165 do throw "expected base accounts"
  let start := Cursor.start c.prog sys n (scenarioVm c.loaded c.prog b cu)
  let x ← start.seek c.graph 31775
  let y ← pay x b 0
  let t ← finishFramed y.cursor c.graph
  return ⟨t.val, t.property.1, t.property.2.1, by rw [t.property.2.2]; exact y.accounts⟩

theorem plain_sound (c : Image elf) (b : ByteArray) (sys : SyscallHandler)
    (cu : Int64) (n : Nat) (h : (plain c b sys cu n).toOption.isSome = true) :
    Effect b 0 (execute c b sys cu n) := by
  cases hr : plain c b sys cu n with
  | ok s => exact s.effect
  | error _ => rw [hr] at h; cases h

#trjitt_verify_axioms plain
#trjitt_verify_axioms plain_sound
end Trjitt.Decompile.Token2022
