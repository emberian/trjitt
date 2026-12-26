-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64Funded
import Trjitt.Backend.Arm64FundedTrace

/-! # A64 zero-high division and register shifts for compiler-builtins -/
set_option autoImplicit false
namespace Trjitt.Backend.Arm64FundedUdiv128
open BitVec Trjitt.Sbpf Trjitt.Ir Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim
open Arm64Cold hiding Regs
open Trjitt.Emit.Arm64Stepper Arm64Funded Arm64IsaLemmas Arm64Emit Arm64ExtStepper Arm64ProofBase
open Trjitt.Decompile Trjitt.Decompile.Summary Trjitt.Decompile.Udiv128

inductive Div where
  | div | rem | divmod
  deriving DecidableEq, Repr, Inhabited

def Div.ptr (d : Div) := decide (d = .divmod)
def Div.loc (d : Div) (off : Nat) := if d.ptr then off else 512
def Div.scratch (d : Div) := if d.ptr then 512 else 1024
def Div.n (d : Div) (r : Regs) := if d.ptr then r.r2 else r.r1
def Div.den (d : Div) (r : Regs) := if d.ptr then r.r4 else r.r3
def Div.depth (d : Div) := if d.ptr then 1 else 2

def zeroHi (d : Div) (r : Regs) : Prop :=
  (if d.ptr then r.r3 else r.r2) = 0 ∧ (if d.ptr then r.r5 else r.r4) = 0 ∧ d.den r ≠ 0

inductive Case where
  | wide | one | small | zero
  deriving DecidableEq, Repr

def Case.cu : Case → Nat
  | .wide => 110 | .one => 121 | .small => 112 | .zero => 72

def Div.cu (d : Div) (c : Case) := c.cu + if d.ptr then 0 else 10

def route (n b : UInt64) : Case :=
  if n > smearF 6 b then .wide else if n < b then if n = 0 then .zero else .small else .one

def quo (n b : UInt64) := UInt64.ofBitVec (if b.toBitVec = 0#64 then 0 else n.toBitVec / b.toBitVec)
def rest (n b : UInt64) := n - quo n b * b

def returned (d : Div) (c : Case) (r : Regs) : Regs :=
  let n := d.n r
  let b := d.den r
  let q := quo n b
  let a := rest n b
  { r with
    r0 := match d with
      | .div => q
      | .rem => a
      | .divmod => if c = .wide then clzF b + 64 else 0
    r1 := if d.ptr then r.r1 else 0
    r2 := a
    r3 := match c with
      | .wide => q * b
      | .one => 0
      | _ => 1
    r4 := b
    r5 := a }

def stores (d : Div) (off : Nat) (r : Regs) (base : V) (m : Memory) :=
  let o := d.loc off
  let n := d.n r
  let b := d.den r
  let m := store base m d.scratch 0
  let m := store base m (o+2) (rest n b).toBitVec
  let m := store base m o (quo n b).toBitVec
  let m := store base m (o+3) 0
  store base m (o+1) 0

def smear : List I :=
  [lsrI 17 5 1, orrR 16 5 17, lsrI 17 16 2, orrR 16 16 17,
   lsrI 17 16 4, orrR 16 16 17, lsrI 17 16 8, orrR 16 16 17,
   lsrI 17 16 16, orrR 16 16 17, lsrI 17 16 32, orrR 16 16 17]

def mask16 (v : BitVec 16) : List I :=
  [movz 17 v 0, addLsl 17 17 17 16, addLsl 17 17 17 32]

/-- Only the pointer ABI exposes the leading-zero count in r0. -/
def count : List I :=
  [subI 1 15 1, eorR 1 16 1] ++ mask16 0x5555 ++
  [lsrI 16 1 1, andR 16 16 17, subR 1 1 16] ++ mask16 0x3333 ++
  [lsrI 16 1 2, andR 1 1 17, andR 16 16 17, addR 1 1 16] ++ mask16 0x0f0f ++
  [lsrI 16 1 4, addR 1 1 16, andR 1 1 17] ++ mask16 0x0101 ++
  [mulR 1 17 1, lsrI 1 1 56, addI 1 1 64]

def setup (d : Div) (off : Nat) : List I :=
  let o := d.loc off
  (if d.ptr then [] else [movR 3 2, movR 5 4]) ++
  [udivR 13 3 5, msubR 14 13 5 3, movz 15 0 0,
   str64I 15 20 (BitVec.ofNat 12 d.scratch), str64I 14 20 (BitVec.ofNat 12 (o+2)),
   str64I 13 20 (BitVec.ofNat 12 o), str64I 15 20 (BitVec.ofNat 12 (o+3)),
   str64I 15 20 (BitVec.ofNat 12 (o+1)), movR 6 14] ++ smear ++ [cmpR 3 16]

def finish (d : Div) (c : Case) : List I :=
  (match d with
  | .div => [movR 1 13, movR 2 15]
  | .rem => [movR 1 14, movR 2 15]
  | .divmod => if c = .wide then count else [movR 1 15]) ++
  [movR 3 14, match c with
   | .wide => mulR 4 13 5
   | .one => movR 4 15
   | _ => movz 4 1 0,
   subI 12 12 (BitVec.ofNat 12 (d.cu c))]

def divide (d : Div) (off : Nat) : Block :=
  let leaf := fun c => Block.seq (finish d c) .done
  .seq (setup d off) (.fork Cond.hi
    (.seq [cmpR 3 5] (.fork Cond.cc (leaf .one)
      (.seq [cmpI 3 0] (.fork Cond.eq (leaf .small) (leaf .zero))))) (leaf .wide))

def check (d : Div) (k : Block) : Block :=
  .seq [cmpI (if d.ptr then 4 else 3) 0] (.reject Cond.ne
    (.seq [cmpI (if d.ptr then 6 else 5) 0] (.reject Cond.ne
      (.seq [cmpI (if d.ptr then 5 else 4) 0] (.reject Cond.eq k)))))

def divCode (d : Div) (bound off : Nat) :=
  guarded bound d.depth d.ptr off (check d (divide d off))

inductive Shift where
  | left | right
  deriving DecidableEq, Repr
inductive Span where
  | high | cross | zero
  deriving DecidableEq, Repr

def span (s : UInt64) : Span :=
  if s &&& 64 != 0 then .high else if s == 0 then .zero else .cross

def Shift.cu (d : Shift) : Span → Nat
  | .zero => 7
  | .high => 10
  | .cross => if d = .left then 17 else 18

def shifted (d : Shift) (a : Span) (r : Regs) : Regs :=
  let x := r.r1
  let y := r.r2
  let s := r.r3
  let i := s &&& 63
  let j := (0 - s) &&& 63
  let out := fun l h u v => { r with r0 := l, r1 := h, r2 := h, r3 := u, r4 := v }
  match a, d with
  | .zero, _ => out x y s r.r4
  | .high, .left => out 0 (x <<< i) i r.r4
  | .high, .right => out (y >>> i) 0 i r.r4
  | .cross, .left => out (x <<< i) ((y <<< i) ||| (x >>> j)) j (x >>> j)
  | .cross, .right => out ((y <<< j) ||| (x >>> i)) (y >>> i) j (x >>> i)

def start : List I := [movz 13 64 0, tstR 4 13]
def shiftEnd (d : Shift) (a : Span) : List I :=
  (match a,d with
   | .zero,_ => [movR 1 2, movR 2 3]
   | .high,.left => [movz 13 63 0, andR 4 4 13, lslR 3 2 4, movR 2 3, movz 1 0 0]
   | .high,.right => [movz 13 63 0, andR 4 4 13, lsrR 1 3 4, movz 2 0 0, movR 3 2]
   | .cross,.left => [lslR 1 2 4, lslR 3 3 4, negR 4 4, movz 13 63 0, andR 4 4 13,
       lsrR 5 2 4, orrR 3 3 5, movR 2 3]
   | .cross,.right => [lsrR 5 2 4, negR 14 4, movz 13 63 0, andR 14 14 13,
       lslR 1 3 14, orrR 1 1 5, lsrR 3 3 4, movR 4 14, movR 2 3]) ++
  [subI 12 12 (BitVec.ofNat 12 (d.cu a))]

def shift (d : Shift) : Block :=
  let leaf := fun a => Block.seq (shiftEnd d a) .done
  .seq start (.fork Cond.ne (.seq [cmpI 4 0] (.fork Cond.eq (leaf .cross) (leaf .zero))) (leaf .high))

def shiftCode (d : Shift) (bound : Nat) := guarded bound 0 false 0 (shift d)

end Trjitt.Backend.Arm64FundedUdiv128
