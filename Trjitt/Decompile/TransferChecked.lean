import Trjitt.Decompile.Accounting
import Trjitt.MainnetInputs

/-! Entry-to-exit certificates for successful Token-2022 owner transfers.
Execution of the generated components discharges control-flow and call
obligations. Arithmetic comes from the symbolic settlement rules. -/
namespace Trjitt.Decompile.Token2022
open Sbpf MainnetBench SvmSyscalls Layout

variable {elf b : ByteArray} {p : VerifiedProgram} {sys : SyscallHandler} {origin : StepOutcome}

/-- The deserializer copies the low 32 bits of each original data length
into the reserved word at offset four of its account header. -/
def stamp (b : ByteArray) (f : Fields) : ByteArray :=
  let put (out : ByteArray) (header : Nat) :=
    writeBytesLE out (header + 4) .b4 (readU64LE b (lengthField header))
  put (put (put (put b first) f.mint) f.dest) f.auth

private theorem stamp_keep (b : ByteArray) (f : Fields) (i : Nat)
    (a : first + 8 ≤ i ∨ i + 8 ≤ first + 4)
    (m : f.mint + 8 ≤ i ∨ i + 8 ≤ f.mint + 4)
    (d : f.dest + 8 ≤ i ∨ i + 8 ≤ f.dest + 4)
    (u : f.auth + 8 ≤ i ∨ i + 8 ≤ f.auth + 4) :
    readU64LE (stamp b f) i = readU64LE b i := by
  dsimp only [stamp]
  rw [Ir.readU64LE_writeBytesLE_disjoint _ _ i .b4 _ u,
      Ir.readU64LE_writeBytesLE_disjoint _ _ i .b4 _ d,
      Ir.readU64LE_writeBytesLE_disjoint _ _ i .b4 _ m,
      Ir.readU64LE_writeBytesLE_disjoint _ _ i .b4 _ a]

theorem stamp_inputs (b : ByteArray) : SameInputs b (stamp b (fields b)) (fields b) := by
  let f := fields b
  have h1 : first + 10336 ≤ f.mint := by
    change first + 10336 ≤ next b first
    unfold next after data
    omega
  have h2 : f.mint + 10336 ≤ f.dest := by
    change f.mint + 10336 ≤ next b f.mint
    unfold next after data
    omega
  have h3 : f.dest + 10336 ≤ f.auth := by
    change f.dest + 10336 ≤ next b f.dest
    unfold next after data
    omega
  have h4 : f.auth + 10344 ≤ f.ix := by
    change f.auth + 10344 ≤ next b f.auth + 8
    unfold next after data
    omega
  refine ⟨stamp_keep b f src ?_ ?_ ?_ ?_, stamp_keep b f (dst f) ?_ ?_ ?_ ?_,
    stamp_keep b f (supply f) ?_ ?_ ?_ ?_, stamp_keep b f (f.ix + 1) ?_ ?_ ?_ ?_⟩
  all_goals simp only [src, dst, supply, amountField, data, first] at * <;> omega

/-- Both serialized token accounts refer to the supplied mint key.
The signer byte is set and the authority key matches the source owner. -/
def OwnerKeys (b : ByteArray) : Prop :=
  let f := fields b
  b.get! f.ix = 12 ∧ b.get! (f.auth + 1) = 1 ∧
  sameKey b (data first) (f.mint + 8) ∧ sameKey b (data f.dest) (f.mint + 8) ∧
  sameKey b (data first + 32) (f.auth + 8)

instance (b : ByteArray) : Decidable (OwnerKeys b) := by
  dsimp only [OwnerKeys]
  infer_instance

def credited (b : ByteArray) (fee : UInt64) :=
  settle (fields b) (stamp b (fields b)) fee

/-- At the balance join, independent of how the program chose its fee. -/
structure Paid (p : VerifiedProgram) (sys : SyscallHandler) (origin : StepOutcome)
    (b : ByteArray) (fee : UInt64) where
  cursor : Cursor p sys origin
  keys : OwnerKeys b
  accounts : Balances b cursor.vm.mem.input.data (fields b) fee
  image : cursor.vm.mem.input.data = credited b fee

def pay (x : Cursor p sys origin) (b : ByteArray) (fee : UInt64) :
    Except String (Paid p sys origin b fee) := do
  let pre := x.vm.mem.input.data
  let f := fields b
  if same : OwnerKeys b ∧ pre = stamp b f then
    if bounds : Bounds pre f fee then
      let y ← postBalances x f fee
      have image : y.val.vm.mem.input.data = credited b fee := by
        rw [y.property]
        exact congrArg (fun v => settle f v fee) same.2
      have before : SameInputs b pre f := by rw [same.2]; exact stamp_inputs b
      return ⟨y.val, same.1, by rw [y.property]; exact settle_correct before bounds, image⟩
    else throw "invalid transfer bounds"
  else throw "transfer inputs changed before the debit"

/-- What a client can conclude at the instruction boundary. -/
def Effect (b data : ByteArray) (fee : UInt64) (result : StepOutcome) : Prop :=
  OwnerKeys b ∧ ∃ s, result = .halt .ok s ∧ s.getReg 0 = 0 ∧ Balances b s.mem.input.data (fields b) fee ∧
    s.mem.input.data = data

def execute (c : Image elf) (b : ByteArray) (sys : SyscallHandler) (cu : Int64) (n : Nat) :=
  runFuel c.prog sys n (scenarioVm c.loaded c.prog b cu)

structure Success (origin : StepOutcome) (b data : ByteArray) (fee : UInt64) where
  keys : OwnerKeys b
  out : VmState
  halt : origin = .halt .ok out
  ok : out.getReg 0 = 0
  accounts : Balances b out.mem.input.data (fields b) fee
  image : out.mem.input.data = data

theorem Success.effect {fee : UInt64} {data : ByteArray} (s : Success origin b data fee) :
    Effect b data fee origin :=
  ⟨s.keys, s.out, s.halt, s.ok, s.accounts, s.image⟩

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
    Except String (Success (execute c b sys cu n) b (credited b 0) 0) := do
  unless checkInstruction b do throw "expected four-account TransferChecked"
  let f := fields b
  unless readU64LE b (lengthField first) == 165 && readU64LE b (lengthField f.mint) == 82 &&
    readU64LE b (lengthField f.dest) == 165 do throw "expected base accounts"
  let start := Cursor.start c.prog sys n (scenarioVm c.loaded c.prog b cu)
  let x ← start.seek c.graph 31775
  let y ← pay x b 0
  let t ← finishFramed y.cursor c.graph
  return ⟨y.keys, t.val, t.property.1, t.property.2.1, by rw [t.property.2.2]; exact y.accounts,
    t.property.2.2.trans y.image⟩

theorem plain_sound (c : Image elf) (b : ByteArray) (sys : SyscallHandler)
    (cu : Int64) (n : Nat) (h : (plain c b sys cu n).toOption.isSome = true) :
    Effect b (credited b 0) 0 (execute c b sys cu n) := by
  cases hr : plain c b sys cu n with
  | ok s => exact s.effect
  | error _ => rw [hr] at h; cases h

#trjitt_verify_axioms stamp_inputs
#trjitt_verify_axioms plain
#trjitt_verify_axioms plain_sound
end Trjitt.Decompile.Token2022
