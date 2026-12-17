import Trjitt.Decompile.TransferChecked

/-!
# TransferFeeConfig and TransferFeeAmount

The compiled prefix selects a schedule by epoch. Check the multiplier and
divider at their ABI boundaries, using unbounded products and the two
quotient inequalities. Symbolically execute the cap branch and credit
the withheld amount at the address found by the compiled TLV loop.
-/
namespace Trjitt.Decompile.Token2022
open Sbpf Layout MainnetBench

structure Schedule where
  maximum : UInt64
  basisPoints : Nat

def Schedule.charge (s : Schedule) (amount : UInt64) : Nat :=
  min s.maximum.toNat ((amount.toNat * s.basisPoints + 9999) / 10000)

def rateOffset (b : ByteArray) (epoch : UInt64) : Nat :=
  let cfg := data (fields b).mint + 166 + 4
  if epoch < readU64LE b (cfg + 90) then cfg + 72 else cfg + 90

def schedule (b : ByteArray) (epoch : UInt64) : Schedule :=
  let j := rateOffset b epoch
  ⟨readU64LE b (j+8), (readU16LE b (j+16)).toNat⟩

def charge (b : ByteArray) (epoch : UInt64) :=
  (schedule b epoch).charge (request (fields b) b)

variable {p : VerifiedProgram} {sys : SyscallHandler} {origin : StepOutcome} {elf : ByteArray}

private def cap (x : Cursor p sys origin) :
    Except String { y : Cursor p sys origin //
      (y.vm.getReg 1).toNat = min (x.vm.getReg 1).toNat (x.vm.getReg 2).toNat } := do
  unless p.insns[x.vm.pc]?.join == some (.jcc64Reg .lt 1 2 1) do throw "missing fee comparison"
  let y ← (← Symbolic.enter x).branch
  if h : (x.vm.getReg 1).toNat < (x.vm.getReg 2).toNat then
    unless y.cursor.vm.pc == 46411 do throw "expected capped branch"
    return ⟨y.cursor, by rw [Nat.min_eq_left (Nat.le_of_lt h)]
                         change y.cursor.vm.regs[1]!.toNat = _
                         rw [y.regs]; rfl⟩
  else
    let z ← y.alu .mov 1 2
    unless z.cursor.vm.pc == 46411 do throw "expected uncapped join"
    return ⟨z.cursor, by
      rw [Nat.min_eq_right (Nat.le_of_not_lt h)]
      change z.cursor.vm.regs[1]!.toNat = _
      rw [z.regs]
      rfl⟩

structure Quote (p : VerifiedProgram) (sys : SyscallHandler) (origin : StepOutcome)
    (b : ByteArray) (epoch : UInt64) where
  cursor : Cursor p sys origin
  exactFee : (cursor.vm.getReg 1).toNat = charge b epoch

private def wide (s : VmState) (lo hi : Reg) :=
  (s.getReg hi).toNat * 2^64 + (s.getReg lo).toNat

def quoteFee (x : Cursor p sys origin) (g : Graph p) (b : ByteArray) (epoch : UInt64) :
    Except String (Quote p sys origin b epoch) := do
  let cfg := data (fields b).mint + 166
  unless readU64LE b (lengthField (fields b).mint) ≥ 278 &&
      readU16LE b cfg == 1 && readU16LE b (cfg+2) == 108 do throw "missing TransferFeeConfig"
  let amount := request (fields b) b
  let rate := schedule b epoch
  let choose ← x.seek g 46356
  unless choose.vm.getReg 3 == epoch && choose.vm.getReg 4 == amount do throw "epoch or amount mismatch"
  let mul ← choose.seek g 46376
  unless mul.vm.getReg 7 == base + (rateOffset b epoch).toUInt64 &&
    (mul.vm.getReg 2).toNat == rate.basisPoints && mul.vm.getReg 4 == amount &&
    rate.basisPoints ≤ 10000 do throw "rate mismatch"
  let product ← mul.seek g 46395
  unless wide product.vm 4 3 == amount.toNat * rate.basisPoints do throw "wide multiply mismatch"
  let div ← product.seek g 46406
  let num := amount.toNat * rate.basisPoints + 9999
  unless wide div.vm 2 3 == num && div.vm.getReg 4 == 10000 && div.vm.getReg 5 == 0 do
    throw "rounding numerator mismatch"
  let cmp ← div.seek g 46409
  let q := (cmp.vm.getReg 2).toNat
  if h : cmp.vm.getReg 1 = rate.maximum ∧ q * 10000 ≤ num ∧ num < (q + 1) * 10000 then
    let v ← cap cmp
    return ⟨v.val, by
      have hq : num / 10000 = q := Nat.div_eq_of_lt_le h.2.1 h.2.2
      change _ = min rate.maximum.toNat (num / 10000)
      rw [v.property, h.1, hq]⟩
  else throw "invalid quotient or cap"

/-- Absolute position of the first well-sized TransferFeeAmount payload.
Stop at the uninitialized marker, a truncated record or a bad length. -/
def findWithheld (b : ByteArray) (limit : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, i =>
    if i + 4 > limit then none else
    let tag := readU16LE b i
    let size := (readU16LE b (i+2)).toNat
    if tag == 0 || i + 4 + size > limit then none
    else if tag == 2 then if size == 8 then some (i+4) else none
    else findWithheld b limit n (i + 4 + size)

def withheldPosition (b : ByteArray) : Option Nat :=
  let d := (fields b).dest
  let n := (readU64LE b (lengthField d)).toNat
  if data d + n > b.size then none
  else findWithheld b (data d + n) (n / 4) (data d + 166)

structure Found (p : VerifiedProgram) (sys : SyscallHandler) (origin : StepOutcome)
    (b : ByteArray) where
  cursor : Cursor p sys origin
  pos : Nat
  firstRecord : withheldPosition b = some pos
  exit : cursor.vm.pc = 3722
  pointer : cursor.vm.getReg 4 = base + (pos - 4).toUInt64

/-- Run the actual destination scan component including calls to its
header parser. Tie its result pointer to the independent TLV interpretation. -/
def locate (c : Image elf) (x : Cursor c.prog sys origin) (b : ByteArray) :
    Except String (Found c.prog sys origin b) := do
  let fn ← scan c
  let header ← x.seek c.graph 3681
  unless header.vm.getReg 9 == base + (data (fields b).dest + 166).toUInt64 &&
    header.vm.getReg 2 == 0 do throw "unexpected scan entry"
  let y ← header.through fn (fun _ => false)
  match hp : withheldPosition b with
  | none => throw "no fee amount extension"
  | some pos =>
    if h : y.vm.pc = 3722 ∧ y.vm.getReg 4 = base + (pos - 4).toUInt64 then
      return ⟨y, pos, hp, h.1, h.2⟩
    else throw "TLV scan disagreed with record layout"

def WithFeeEffect (b : ByteArray) (epoch : UInt64) (result : StepOutcome) : Prop :=
  OwnerKeys b ∧ ∃ fee : UInt64, ∃ pos s,
    fee.toNat = charge b epoch ∧ withheldPosition b = some pos ∧
    result = .halt .ok s ∧ s.getReg 0 = 0 ∧
    Balances b s.mem.input.data (fields b) fee ∧
    s.mem.input.data = withhold pos (credited b fee) fee ∧
    balance s.mem.input.data pos = balance b pos + fee.toNat

structure FeeSuccess (origin : StepOutcome) (b : ByteArray) (epoch : UInt64) where
  keys : OwnerKeys b
  fee : UInt64
  pos : Nat
  out : VmState
  halt : origin = .halt .ok out
  ok : out.getReg 0 = 0
  accounts : Balances b out.mem.input.data (fields b) fee
  image : out.mem.input.data = withhold pos (credited b fee) fee
  amount : fee.toNat = charge b epoch
  located : withheldPosition b = some pos
  increase : balance out.mem.input.data pos = balance b pos + fee.toNat

def withFee (c : Image elf) (b : ByteArray) (sys : SyscallHandler) (cu : Int64)
    (n : Nat) (epoch : UInt64) :
    Except String (FeeSuccess (execute c b sys cu n) b epoch) := do
  unless checkInstruction b do throw "expected four-account TransferChecked"
  let f := fields b
  let start := Cursor.start c.prog sys n (scenarioVm c.loaded c.prog b cu)
  let q ← quoteFee start c.graph b epoch
  let fee := q.cursor.vm.getReg 1
  let debit ← q.cursor.seek c.graph 31775
  let y ← pay debit b fee
  let z ← locate c y.cursor b
  let w ← z.cursor.seek c.graph 31807
  let pre := w.vm.mem.input.data
  let pos := z.pos
  if frame : pre = y.cursor.vm.mem.input.data ∧ readU64LE pre pos = readU64LE b pos then
    if h : (src + 8 ≤ supply f ∧ supply f + 8 ≤ dst f ∧ dst f + 8 ≤ pos) ∧
        (pos + 8 ≤ pre.size ∧ balance pre pos + fee.toNat < 2^64) then
      let a ← postWithheld w pos fee
      let t ← finishFramed a.val c.graph
      have paid : Balances b pre f fee := by rw [frame.1]; exact y.accounts
      have law := withhold_correct paid h.1 h.2 frame.2
      have he := t.property.2.2.trans a.property
      have result : t.val.mem.input.data = withhold pos (credited b fee) fee :=
        he.trans (congrArg (fun v => withhold pos v fee) (frame.1.trans y.image))
      return ⟨y.keys, fee, pos, t.val, t.property.1, t.property.2.1, by rw [he]; exact law.1, result,
        q.exactFee, z.firstRecord, by rw [he]; exact law.2⟩
    else throw "withheld fee overflow or overlapping fields"
  else throw "input changed during extension lookup"

theorem withFee_sound (c : Image elf) (b : ByteArray) (sys : SyscallHandler)
    (cu : Int64) (n : Nat) (epoch : UInt64)
    (h : (withFee c b sys cu n epoch).toOption.isSome = true) :
    WithFeeEffect b epoch (execute c b sys cu n) := by
  cases hr : withFee c b sys cu n epoch with
  | error _ => rw [hr] at h; cases h
  | ok v => exact ⟨v.keys, v.fee, v.pos, v.out, v.amount, v.located, v.halt,
      v.ok, v.accounts, v.image, v.increase⟩

#trjitt_verify_axioms quoteFee
#trjitt_verify_axioms locate
#trjitt_verify_axioms withFee
#trjitt_verify_axioms withFee_sound
end Trjitt.Decompile.Token2022
