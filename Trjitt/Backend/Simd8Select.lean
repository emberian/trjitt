import Trjitt.Sbpf
import Trjitt.SbpfSem

/-!
# Lane-operation selection for the 8-lane backend (`Trjitt.Backend.Simd8Select`)

The 8-lane backend keeps one sBPF machine per 64-bit lane of the `zmm` registers. For ALU
instructions and branch predicates it picks a short list of lane operations (`LOp`), each of
which is one AVX-512 instruction applied to every lane. This module is that choice as data,
together with what one lane computes:

* `alu64Sel` / `alu32Sel` / `endianSel` / `jccSel`: the operations chosen for an instruction.
  `Trjitt.Backend.X64Simd8Emit` encodes exactly these lists; there is no second copy of the
  selection.
* `LOp.eval`: the effect of one operation on one lane, written from the Intel SDM descriptions
  of `VPADDQ`, `VPSUBQ`, `VPMULLQ`, `VPMULUDQ`, `VPANDQ`, `VPORQ`, `VPXORQ`,
  `VPSLLVQ`/`VPSRLVQ`/`VPSRAVQ`, `VPSLLQ`/`VPSRLQ`/`VPSRAQ` by immediate, `VMOVDQA64`,
  `VPBROADCASTQ`, `VPSHUFB` with the three byte-swap tables, and the `VPCMP[U]Q` / `VPTESTMQ`
  predicates. A merge-masked operation leaves a lane whose mask bit is clear untouched.

`Trjitt.Backend.Simd8SelectSound` proves that the lists selected for 64-bit ALU instructions,
endianness conversions and 64-bit branch predicates compute `evalAlu64`, `evalEndian` and
`evalJcc64` in an active lane and change no guest register of an inactive one.
-/

namespace Trjitt.Backend.Simd8Select

open Trjitt Trjitt.Sbpf

/-! ## Registers the selection uses -/

/-- Scratch vectors. -/
def zT0 : Nat := 16
def zT1 : Nat := 17
/-- Constant vectors, the same value in every lane. -/
def z63  : Nat := 28
def zM8  : Nat := 29
def zM16 : Nat := 30
def zM32 : Nat := 31

/-! ## Lane operations -/

/-- Binary lane operations (`dst := a op b`). -/
inductive LBin where
  | add | sub | mullq | muludq | and | or | xor | sllv | srlv | srav
  deriving Repr, DecidableEq, Inhabited

/-- Shifts by an immediate count. -/
inductive LSh where
  | sll | srl | sra
  deriving Repr, DecidableEq, Inhabited

/-- Second operand: a vector register, or a constant broadcast to every lane. -/
inductive LSrc where
  | reg (z : Nat)
  | const (v : UInt64)
  deriving Repr, DecidableEq, Inhabited

/-- One AVX-512 instruction over all lanes. `masked` operations are merge-masked with the
    current-lane opmask in split mode. -/
inductive LOp where
  | bin (op : LBin) (dst a : Nat) (b : LSrc) (masked : Bool)
  | sh (op : LSh) (dst a : Nat) (n : Nat) (masked : Bool)
  | mov (dst : Nat) (b : LSrc) (masked : Bool)
  /-- Byte swap of the low 16, 32 or 64 bits of each lane, zero-extended (`vpshufb`). -/
  | bswap (bits : Nat) (dst a : Nat) (masked : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- Lane predicates (`vpcmpq`, `vpcmpuq`, `vptestmq`). -/
inductive LCmp where
  | eq | ne | ult | ule | ugt | uge | slt | sle | sgt | sge | test
  deriving Repr, DecidableEq, Inhabited

/-! ## What one lane computes -/

/-- The vector registers of one lane. -/
abbrev Lane := Nat → UInt64

def Lane.set (st : Lane) (r : Nat) (v : UInt64) : Lane := fun i => if i = r then v else st i

def LSrc.val (st : Lane) : LSrc → UInt64
  | .reg z => st z
  | .const v => v

/-- Variable shifts take the whole lane as the count: a count above 63 gives zero (logical) or
    the sign fill (arithmetic). `arsh64 a 63` is the sign fill. -/
def LBin.eval : LBin → UInt64 → UInt64 → UInt64
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mullq, a, b => a * b
  | .muludq, a, b => (a &&& 0xFFFFFFFF) * (b &&& 0xFFFFFFFF)
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .sllv, a, b => if b < 64 then a <<< b else 0
  | .srlv, a, b => if b < 64 then a >>> b else 0
  | .srav, a, b => if b < 64 then arsh64 a b else arsh64 a 63

def LSh.eval : LSh → UInt64 → Nat → UInt64
  | .sll, a, n => if n < 64 then a <<< n.toUInt64 else 0
  | .srl, a, n => if n < 64 then a >>> n.toUInt64 else 0
  | .sra, a, n => if n < 64 then arsh64 a n.toUInt64 else arsh64 a 63

def bswapVal (bits : Nat) (x : UInt64) : UInt64 :=
  if bits = 16 then bswap16 x else if bits = 32 then bswap32 x else bswap64 x

/-- One operation in one lane; `act` is the lane's bit in the current-lane mask. -/
def LOp.eval (act : Bool) (st : Lane) : LOp → Lane
  | .bin op dst a b masked =>
    if masked && !act then st else st.set dst (op.eval (st a) (b.val st))
  | .sh op dst a n masked =>
    if masked && !act then st else st.set dst (op.eval (st a) n)
  | .mov dst b masked =>
    if masked && !act then st else st.set dst (b.val st)
  | .bswap bits dst a masked =>
    if masked && !act then st else st.set dst (bswapVal bits (st a))

def run (act : Bool) (st : Lane) (ops : List LOp) : Lane := ops.foldl (LOp.eval act) st

def LCmp.eval : LCmp → UInt64 → UInt64 → Bool
  | .eq, a, b => a == b
  | .ne, a, b => a != b
  | .ult, a, b => a < b
  | .ule, a, b => a ≤ b
  | .ugt, a, b => a > b
  | .uge, a, b => a ≥ b
  | .slt, a, b => decide (Int64.ofUInt64 a < Int64.ofUInt64 b)
  | .sle, a, b => decide (Int64.ofUInt64 a ≤ Int64.ofUInt64 b)
  | .sgt, a, b => decide (Int64.ofUInt64 a > Int64.ofUInt64 b)
  | .sge, a, b => decide (Int64.ofUInt64 a ≥ Int64.ofUInt64 b)
  | .test, a, b => (a &&& b) != 0

/-! ## Selection -/

/-- Zero- or sign-extension of the low 32 bits of `src` into `dst`. -/
def ext32 (dst src : Nat) (signed : Bool) : List LOp :=
  if signed then [.sh .sll zT0 src 32 false, .sh .sra dst zT0 32 true]
  else [.bin .and dst src (.reg zM32) true]

/-- Lane operations for a 64-bit ALU instruction with destination `d`, or `none` for the
    operations left to the runtime (division, remainder, high multiplies). -/
def alu64Sel (ver : Version) (op : AluOp) (d : Nat) (rhs : LSrc) (isImm : Bool) :
    Option (List LOp) :=
  match op with
  | .add => some [.bin .add d d rhs true]
  | .sub =>
    if isImm && ver.swapSubImm then
      match rhs with
      | .const c => some [.mov zT0 (.const c) false, .bin .sub d zT0 (.reg d) true]
      | .reg z => some [.bin .sub d z (.reg d) true]
    else some [.bin .sub d d rhs true]
  | .mul => some [.bin .mullq d d rhs true]
  | .or  => some [.bin .or d d rhs true]
  | .and => some [.bin .and d d rhs true]
  | .xor => some [.bin .xor d d rhs true]
  | .lsh =>
    match rhs with
    | .const c => some [.sh .sll d d (c &&& 63).toNat true]
    | .reg z => some [.bin .and zT0 z (.reg z63) false, .bin .sllv d d (.reg zT0) true]
  | .rsh =>
    match rhs with
    | .const c => some [.sh .srl d d (c &&& 63).toNat true]
    | .reg z => some [.bin .and zT0 z (.reg z63) false, .bin .srlv d d (.reg zT0) true]
  | .arsh =>
    match rhs with
    | .const c => some [.sh .sra d d (c &&& 63).toNat true]
    | .reg z => some [.bin .and zT0 z (.reg z63) false, .bin .srav d d (.reg zT0) true]
  | .neg => some [.bin .xor zT0 zT0 (.reg zT0) false, .bin .sub d zT0 (.reg d) true]
  | .mov => some [.mov d rhs true]
  | .hor64 =>
    match rhs with
    | .const c => some [.bin .or d d (.const ((c &&& 0xFFFFFFFF) <<< 32)) true]
    | .reg z => some [.sh .sll zT0 z 32 false, .bin .or d d (.reg zT0) true]
  | _ => none

/-- Lane operations for a 32-bit ALU instruction (`evalAlu32`). -/
def alu32Sel (ver : Version) (op : AluOp) (d : Nat) (rhs : LSrc) (isImm : Bool) :
    Option (List LOp) :=
  let signedRes := !ver.explicitSignExt
  match op with
  | .add => some (.bin .add zT1 d rhs false :: ext32 d zT1 signedRes)
  | .sub =>
    if isImm && ver.swapSubImm then
      match rhs with
      | .const c =>
        some (.mov zT0 (.const c) false :: .bin .sub zT1 zT0 (.reg d) false :: ext32 d zT1 signedRes)
      | .reg z => some (.bin .sub zT1 z (.reg d) false :: ext32 d zT1 signedRes)
    else some (.bin .sub zT1 d rhs false :: ext32 d zT1 signedRes)
  | .mul => some (.bin .muludq zT1 d rhs false :: ext32 d zT1 (!ver.enablePqr && signedRes))
  | .or  => some (.bin .or zT1 d rhs false :: ext32 d zT1 false)
  | .and => some (.bin .and zT1 d rhs false :: ext32 d zT1 false)
  | .xor => some (.bin .xor zT1 d rhs false :: ext32 d zT1 false)
  | .lsh =>
    match rhs with
    | .const c => some (.sh .sll zT1 d (c &&& 31).toNat false :: ext32 d zT1 false)
    | .reg z =>
      some (.bin .and zT0 z (.const 31) false :: .bin .sllv zT1 d (.reg zT0) false ::
        ext32 d zT1 false)
  | .rsh =>
    match rhs with
    | .const c =>
      some [.bin .and zT1 d (.reg zM32) false, .sh .srl d zT1 (c &&& 31).toNat true]
    | .reg z =>
      some [.bin .and zT1 d (.reg zM32) false, .bin .and zT0 z (.const 31) false,
        .bin .srlv d zT1 (.reg zT0) true]
  | .arsh =>
    match rhs with
    | .const c =>
      some (.sh .sll zT1 d 32 false :: .sh .sra zT1 zT1 (32 + (c &&& 31).toNat) false ::
        ext32 d zT1 false)
    | .reg z =>
      some (.sh .sll zT1 d 32 false :: .sh .sra zT1 zT1 32 false ::
        .bin .and zT0 z (.const 31) false :: .bin .srav zT1 zT1 (.reg zT0) false ::
        ext32 d zT1 false)
  | .neg =>
    some (.bin .xor zT0 zT0 (.reg zT0) false :: .bin .sub zT1 zT0 (.reg d) false ::
      ext32 d zT1 false)
  | .mov =>
    match rhs with
    | .const c =>
      if !isImm && ver.explicitSignExt then
        some [.mov d (.const (sext32To64 (Int32.ofUInt32 c.toUInt32))) true]
      else some [.mov d (.const (c &&& 0xFFFFFFFF)) true]
    | .reg z => some (ext32 d z (!isImm && ver.explicitSignExt))
  | _ => none

def endianSel (kind : EndianKind) (d : Nat) : List LOp :=
  match kind with
  | .le16 => [.bin .and d d (.reg zM16) true]
  | .le32 => [.bin .and d d (.reg zM32) true]
  | .le64 => []
  | .be16 => [.bswap 16 d d true]
  | .be32 => [.bswap 32 d d true]
  | .be64 => [.bswap 64 d d true]

def condCmp : JmpCond → LCmp
  | .eq => .eq | .ne => .ne | .gt => .ugt | .ge => .uge | .lt => .ult | .le => .ule
  | .sgt => .sgt | .sge => .sge | .slt => .slt | .sle => .sle | .set => .test

/-- A branch predicate: unmasked preparation, then one comparison of register `a` with `b`.
    The 32-bit forms compare both operands shifted left by 32, which keeps the signed order,
    the unsigned order, equality and the bit test of the low halves. -/
structure JccSel where
  prep : List LOp
  cmp  : LCmp
  a    : Nat
  b    : LSrc

def jccSel (is64 : Bool) (c : JmpCond) (d : Nat) (rhs : LSrc) : JccSel :=
  if is64 then { prep := [], cmp := condCmp c, a := d, b := rhs }
  else
    match rhs with
    | .const v =>
      { prep := [.sh .sll zT0 d 32 false], cmp := condCmp c, a := zT0, b := .const (v <<< 32) }
    | .reg z =>
      { prep := [.sh .sll zT0 d 32 false, .sh .sll zT1 z 32 false], cmp := condCmp c, a := zT0,
        b := .reg zT1 }

/-- The predicate one lane evaluates. -/
def JccSel.eval (s : JccSel) (st : Lane) : Bool :=
  let st' := run true st s.prep
  s.cmp.eval (st' s.a) (s.b.val st')

end Trjitt.Backend.Simd8Select
