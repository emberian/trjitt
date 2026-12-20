import Trjitt.Gpu.Rdna2.Limbs

/-!
Wave64 with a checked, row-disjoint buffer ABI. A vector is a function on
Fin 64. Scalar dwords are broadcast and SGPR mask pairs are represented by
their 64 bits. The register classes are disjoint by construction (s0..3
hold dwords, even pairs from s4 up hold masks). VCC = pair 106, EXEC = 126.
Each instruction specifies simultaneous updates by expressions over its
pre-state. Every memory instruction checks the address it actually computes
before using the lane's four-dword slice. No scatter or alias assumption
about shader code is needed. Waitcnt is a separate admission condition.
-/
namespace Trjitt.Gpu.Rdna2

abbrev Lane := Fin 64
abbrev Batch := Lane → UInt64 × UInt64
abbrev Value := Lane → UInt32

structure Layout where
  setLo : UInt32 := 0x1000
  bufferLo : UInt32 := 0
  bufferHi : UInt32 := 1
  deriving Repr

def Layout.valid (l : Layout) : Bool :=
  l.setLo % 16 == 0 && l.bufferLo % 16 == 0 && l.bufferLo ≤ 0xfffffc00 && l.bufferHi < 0x8000

def Layout.descriptor (l : Layout) : Nat → UInt32
  | 0 => l.bufferLo | 1 => l.bufferHi | 2 => 1024 | _ => 0x31000000

inductive Loc where
  | s (n : Nat) | v (n : Nat) | mask (n : Nat)
  | scc | ok | mem (k : Nat) | written (k : Nat)
  deriving DecidableEq, Repr

abbrev Wave (D : Type) := Loc → D
abbrev WaveState := Wave Value

def flag (b : Bool) : UInt32 := if b then 1 else 0
def anyBit (v : Value) : Bool := (List.finRange 64).any fun i => v i != 0

def WaveState.err (w : WaveState) : Option String :=
  if (List.finRange 64).all (fun i => w .ok i == 1) then none
  else some "unsupported instruction, register class or address"

def Cmp.test (c : Cmp) (a b : UInt64) : Bool :=
  match c with
  | .lt => a < b | .le => a ≤ b | .eq => a == b
  | .ge => a ≥ b | .gt => a > b | .ne => a != b

inductive Op where
  | logic (l : Logic) | eq | mux | shl | shr | ashr | mulLo | mulHi
  | wide (left high : Bool)
  | wideAshr (high : Bool)
  | arith (sub carry : Bool)
  | pred (c : Cmp)
  | predSigned (c : Cmp) (wide : Bool)
  deriving Repr, DecidableEq

def Op.apply (op : Op) (a b c d : UInt32) : UInt32 :=
  match op with
  | .logic l => l.eval a b
  | .eq => flag (a == b)
  | .mux => if a == 0 then c else b
  | .shl => b <<< (a &&& 31)
  | .shr => b >>> (a &&& 31)
  | .ashr => ashr32 b a
  | .mulLo => Rdna2.mulLo a b
  | .mulHi => Rdna2.mulHi a b
  | .wide left high =>
    let r := shift left (join64 b c) a.toUInt64
    if high then hi r else lo r
  | .wideAshr high =>
    let r := ashr64 (join64 b c) a.toUInt64
    if high then hi r else lo r
  | .arith sub carry =>
    let r := if sub then subCi a b (c != 0) else addCi a b (c != 0)
    if carry then flag r.2 else r.1
  | .pred cmp => flag (cmp.test (join64 a b) (join64 c d))
  | .predSigned cmp isWide =>
    flag (if isWide then cmp.testSigned64 (join64 a b) (join64 c d) else cmp.testSigned32 a c)

inductive Term where
  | lit (x : UInt32) | tid | var (l : Loc)
  | app (op : Op) (a b c d : Term)
  | any (bits : Term) | first (v : Term)
  deriving DecidableEq, Repr

namespace Term

def eval (w : WaveState) : Term → Value
  | .lit n => fun _ => n
  | .tid => fun i => i.val.toUInt32
  | .var r => w r
  | .app op a b c d => fun i => op.apply (eval w a i) (eval w b i) (eval w c i) (eval w d i)
  | .any a => fun _ => flag (anyBit (eval w a))
  | .first a => fun _ => eval w a 0

def bin (op : Op) (a b : Term) := app op a b (.lit 0) (.lit 0)
def mux (c a b : Term) := app .mux c a b (.lit 0)
def inv (a : Term) := mux a (.lit 0) (.lit 1)
def both (a b : Term) := mux a b (.lit 0)
def same (a b : Term) := bin .eq a b
def active : Term := .var (.mask 126)

end Term

open Term

/-- Unspecified launch registers are universally quantified. Uniform scalar
data, mask bits and vector scratch need no zero-initialization contract. -/
structure Scratch where
  scalar : Nat → UInt32 := fun _ => 0
  vector : Nat → Value := fun _ _ => 0
  masks : Nat → Lane → Bool := fun _ _ => false
  scc : Bool := false

def initial (l : Layout) (batch : Batch) (raw : Scratch := {}) : WaveState
  | .v n => if n = 0 then (fun i => i.val.toUInt32) else raw.vector n
  | .s n => fun _ => if n = 2 then l.setLo else raw.scalar n
  | .mask n => fun i => if n = 126 then 1 else flag (raw.masks n i)
  | .scc => fun _ => flag raw.scc
  | .ok => fun _ => 1
  | .mem k => fun i =>
    match k with
    | 0 => lo (batch i).1 | 1 => hi (batch i).1
    | 2 => lo (batch i).2 | 3 => hi (batch i).2 | _ => 0
  | .written _ => fun _ => 0

def read (r : Nat) : Term :=
  if r ≥ 256 then .var (.v (r-256))
  else if r ≥ 193 then .lit (0 - (r-192).toUInt32)
  else if r ≥ 128 then .lit (r-128).toUInt32
  else .var (.s r)

def upper (r : Nat) : Term :=
  if r ≥ 256 || r < 128 then read (r+1)
  else if r ≥ 193 then .lit 0xffffffff else .lit 0

def mask (r : Nat) : Term :=
  if r == 193 then .lit 1 else if r == 128 then .lit 0 else .var (.mask r)

def maskSrc (r : Nat) := (r ≥ 4 && pair r) || r == 128 || r == 193
def scalarSrc (r : Nat) := r < 4 || r ≥ 128

def put (r : Loc) (v : Term) (prev : Wave Term := Term.var) : Wave Term :=
  fun k => if k = r then v else prev k

def reject := put .ok (.lit 0)
def writeV (d : Nat) (v : Term) (prev : Wave Term := Term.var) :=
  put (.v d) (mux active v (.var (.v d))) prev

def alu (op : Vec) (d a b md mi : Nat) : Wave Term :=
  let x := read a
  let y := read b
  let cin := mask mi
  let arith (sub rev co ci : Bool) :=
    let f (high : Bool) := app (.arith sub high) (if rev then y else x) (if rev then x else y)
      (if ci then cin else .lit 0) (.lit 0)
    writeV d (f false) (if co then put (.mask md) (both active (f true)) else Term.var)
  let wide (left : Bool) :=
    let f (high : Bool) := app (.wide left high) x y (upper b) (.lit 0)
    writeV d (f false) (writeV (d+1) (f true))
  if !scalarSrc a || (op != .mov && !scalarSrc b) ||
      (op.writeMask && md < 4) || (op.readMask && !maskSrc mi) then reject else
  match op with
  | .mov => writeV d x
  | .select => writeV d (mux cin y x)
  | .shl => writeV d (bin .shl x y)
  | .shr => writeV d (bin .shr x y)
  | .ashr => writeV d (bin .ashr x y)
  | .shl64 => wide true | .shr64 => wide false
  | .ashr64 =>
    let f (high : Bool) := app (.wideAshr high) x y (upper b) (.lit 0)
    writeV d (f false) (writeV (d+1) (f true))
  | .mulLo => writeV d (bin .mulLo x y) | .mulHi => writeV d (bin .mulHi x y)
  | .logic l => writeV d (bin (.logic l) x y)
  | .add => arith false false false false
  | .sub => arith true false false false
  | .subrev => arith true true false false
  | .carry sub rev ci => arith sub rev true ci
  | .cmp c w _ isSigned =>
    let pred :=
      if isSigned then
        app (.predSigned c w) x (if w then upper a else .lit 0) y (if w then upper b else .lit 0)
      else
        app (.pred c) x (if w then upper a else .lit 0) y (if w then upper b else .lit 0)
    put (.mask md) (both active pred)

def requireTerm (test : Term) (k : Wave Term) := put .ok (both (.var .ok) test) k

/-- Raw buffers are admitted only at the address of this lane's row,
with a bounded aligned immediate component offset. -/
def transfer (st : Bool) (n d a off : Nat) (baseOK : Term) : Wave Term :=
  if off % 4 != 0 || off / 4 + n > 4 then reject else
  let row := same (.var (.v a)) (bin .shl (.lit 4) .tid)
  let update := (List.range n).foldl (fun prev j =>
    let k := off/4 + j
    if st then
      put (.mem k) (mux active (.var (.v (d+j))) (.var (.mem k)))
        (put (.written k) (mux active (.lit 1) (.var (.written k))) prev)
    else writeV (d+j) (.var (.mem k)) prev) Term.var
  requireTerm (both baseOK row) update

def effect (l : Layout) : Inst → Wave Term
  | .nop | .wait _ | .waitStore => Term.var
  | .vec op d a b md mi => alu op d a b md mi
  | .movk d k => if d < 4 then put (.s d) (.lit (Int32.ofInt (signed k 16)).toUInt32) else reject
  | .vmovimm d imm => writeV d (.lit imm)
  | .smov d a false => if d < 4 && scalarSrc a then put (.s d) (read a) else reject
  | .smov d a true => if d ≥ 4 && maskSrc a then put (.mask d) (mask a) else reject
  | .save d a =>
    if d < 4 || !maskSrc a then reject else
    let m := both active (mask a)
    put (.mask d) active (put (.mask 126) m (put .scc (.any m)))
  | .slogic op d a b wide =>
    if wide then
      if d < 4 || !maskSrc a || !maskSrc b then reject else
      let m := if op == .andn2 then both (mask a) (inv (mask b)) else bin (.logic op) (mask a) (mask b)
      put (.mask d) m (put .scc (.any m))
    else
      if d ≥ 4 || !scalarSrc a || !scalarSrc b then reject else
      let v := bin (.logic op) (read a) (read b)
      put (.s d) v (put .scc (.any v))
  | .scmp c a b =>
    if !scalarSrc a || !scalarSrc b then reject else
    put .scc (.app (.pred c) (read a) (.lit 0) (read b) (.lit 0))
  | .smem d b n off =>
    if b > 2 || d+n > 4 || off%4 != 0 || off/4+n > 4 then reject else
    let addr := both (same (read b) (.lit l.setLo)) (same (read (b+1)) (.lit 0xffff8000))
    requireTerm addr ((List.range n).foldl (fun prev j =>
      put (.s (d+j)) (.lit (l.descriptor (off/4+j))) prev) Term.var)
  | .buffer st n d a b s off =>
    if b != 0 || !scalarSrc s then reject else
    let desc := (List.range 4).foldl (fun t j =>
      both t (same (read (b+j)) (.lit (l.descriptor j)))) (same (read s) (.lit 0))
    transfer st n d a off desc
  | .global st n d a b off =>
    if b > 2 || off < 0 then reject else
    transfer st n d a off.toNat
      (both (same (read b) (.lit l.bufferLo)) (same (read (b+1)) (.lit l.bufferHi)))

def test : Cond → Term
  | .always => .lit 1
  | .execz => inv (.any active) | .execnz => .any active
  | .vccz => inv (.any (.var (.mask 106))) | .vccnz => .any (.var (.mask 106))
  | .scc0 => inv (.var .scc) | .scc1 => .var .scc

namespace Semantics

def step (l : Layout) (i : Inst) (s : WaveState) : WaveState :=
  fun k => (effect l i k).eval s

/-- Branches use a wave-uniform test. Lane zero reads the broadcast SCC. -/
def run (l : Layout) : Code → WaveState → WaveState
  | .stop, s => s
  | .next i c, s => run l c (step l i s)
  | .skip cond body rest, s =>
    run l rest (if (test cond).eval s 0 == 0 then run l body s else s)

end Semantics
end Trjitt.Gpu.Rdna2
