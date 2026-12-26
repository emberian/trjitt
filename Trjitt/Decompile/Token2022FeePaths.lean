import Trjitt.Decompile.Token2022Routes
import Trjitt.Decompile.Multi3

namespace Trjitt.Decompile.Token2022FullSpec.Fees
open Sbpf Layout Sym Token2022 Token2022Static
set_option maxHeartbeats 2000000
set_option maxRecDepth 64000

abbrev cx (gaps : Bool) := ctx gaps .fee
def amount : E := .rd .b8 42009
def rate : E := .rd .b2 10892
def cap : E := .rd .b8 10884
def lo : E := .var 5
def hi : E := .var 6
def x : E := .var 7
def y : E := .var 8
def fee : E := .var 9
def rr := E.alu false false
def ri (op : AluOp) (a : E) (v : UInt64) := E.alu false true op a (.k v)
def cmp := Cond.jcc false

def hints (cs : List Cond) := cs.filterMap fun c => match c with
  | .jcc _ _ _ _ t => some t
  | _ => none

/-- Cut at a PC, checking the exact symbolic guards before resuming.
Each segment starts a fresh local meter. -/
def cut (gaps : Bool) (s : St) (pc n budget : Nat) (tests : List Cond) (next : St → Bool) : Bool :=
  match Sym.run (cx gaps) none (· == pc) budget (n+1) s (hints tests) [] with
  | .ok (.next t, [], cs) =>
    decide (cs = tests.reverse) && decide (t.used = budget) && next { t with used := 0, steps := 0 }
  | _ => false

def over (i : Nat) (v : E) := cmp .lt (rr .add (.rd .b8 i) v) (.rd .b8 i) false
def net := rr .sub amount fee

def finalTests (z : Bool) : List Cond :=
  ((guards .fee).drop 34).take 15 ++
  [cmp .lt amount fee false, over 21296 net,cmp .eq fee (.k 0) z] ++
  (if z then [] else [over 21406 fee]) ++ (guards .fee).drop 49

def stores (z : Bool) : Log :=
  (if z then [] else [(21406,.b8,rr .add (.rd .b8 21406) fee)]) ++
  [(21296,.b8,rr .add (.rd .b8 21296) net),
   (160,.b8,rr .sub (.rd .b8 160) amount)] ++ stamps .fee

def finishCu (z : Bool) : Nat := if z then 1038 else 1203

def finish (gaps z : Bool) (s : St) : Bool :=
  let cs := finalTests z
  match Sym.run (cx gaps) none (fun _ => false) (finishCu z) 1203 (s.put 1 fee) (hints cs) [] with
  | .ok (.exit t, [], ts) =>
    decide (ts = cs.reverse) && decide (t.reg 0 = .k 0) && decide (t.input = stores z) &&
    decide (t.used = finishCu z)
  | _ => false

/-- The compiler's CLZ idiom, translated into symbolic operands. -/
def smear (a : E) (k : UInt64) := rr .or a (ri .rsh a k)
def clz (a : E) :=
  let m := smear (smear (smear (smear (smear (smear a 1) 2) 4) 8) 16) 32
  let v := ri .xor m 18446744073709551615
  let u := rr .sub v (rr .and (ri .rsh v 1) (.k 6148914691236517205))
  let w := rr .add (rr .and u (.k 3689348814741910323))
    (rr .and (ri .rsh u 2) (.k 3689348814741910323))
  ri .rsh (rr .mul (rr .and (rr .add w (ri .rsh w 4)) (.k 1085102592571150095))
    (.k 72340172838076673)) 56

def shl (a : E) := ri .lsh a 32
def shr (a : E) := ri .rsh a 32
def div10k (a : E) := rr .div a (.k 10000)
def mul10k (a : E) := rr .mul a (.k 10000)

def longQuot :=
  let h := rr .sub y (mul10k (div10k y))
  let q := div10k (rr .or (shl h) (shr x))
  let l := rr .or (shl (rr .sub (shr x) (mul10k q))) (shr (shl x))
  rr .or (shl q) (div10k l)

inductive Division where | wide | short | one
  deriving Repr, DecidableEq

def quotient : Division → E
  | .wide => longQuot
  | .short => div10k x
  | .one => .k 1

def divTests : Division → List Cond
  | .wide => [cmp .ne y (.k 0) true, cmp .le (.k 114) (clz y) false,
      cmp .le (shr (shl (clz y))) (.k 63) true]
  | .short => [cmp .ne y (.k 0) false, cmp .le (.k 114) (ri .add (clz x) 64) false,
      cmp .le (shr (shl (ri .add (clz x) 64))) (.k 63) false]
  | .one => [cmp .ne y (.k 0) false, cmp .le (.k 114) (ri .add (clz x) 64) true,
      cmp .ge x (.k 10000) true,cmp .lt y (.k 0) false,cmp .eq y (.k 0) true,
      cmp .lt x (.k 10000) false]

def settleCheck (gaps : Bool) (q : E) (s : St) :=
  decide (s.reg 1 = q) && finish gaps true s && finish gaps false s

def divCu (d : Division) (capped : Bool) : Nat :=
  (match d with | .wide => 148 | .short => 119 | .one => 127) - capped.toNat

def division (gaps : Bool) (s : St) (d : Division) (capped : Bool) :=
  cut gaps s 46411 180 (divCu d capped) (divTests d ++ [cmp .lt cap (quotient d) capped])
    (settleCheck gaps (if capped then cap else quotient d))

/-- Frame pointers at call depth two and three. The caller's result and
callee's spills use the same physical offsets under either translation. -/
def fp (gaps : Bool) (depth : Nat) : UInt64 :=
  0x200001000 + depth.toUInt64 * callFrameBump .v0 (t22Cfg gaps)

def mulStart (gaps : Bool) (s : St) : St :=
  { s with pc := 46376, regs := #[.k 0,.k (fp gaps 3-16),rate,.k 0,amount,.k 0,
      .k (fp gaps 2-424),.k 17179880060,.k 0,.k 17179879966,.k (fp gaps 3)] }

def product (gaps : Bool) (s : St) (l h : E) : St :=
  { s with pc := 46377, regs := #[h,.k 0,rate,.k (fp gaps 3-16),rr .mul amount (.k 0),
      rr .add (rr .mul (.k 0) rate) (rr .mul amount (.k 0)),
      .k (fp gaps 2-424),.k 17179880060,.k 0,.k 17179879966,.k (fp gaps 3)],
           stack := [(16376,.b8,h),(16368,.b8,l),(20472,.b8,.k (fp gaps 3-16)),
      (20464,.b8,.k 0)] ++ s.stack }

def numerator (gaps : Bool) (s : St) : St :=
  { product gaps s lo hi with pc := 46406, regs := #[hi,.k (fp gaps 3-32),x,y,.k 10000,.k 0,
      .k (fp gaps 2-424),.k 17179880060,.k 1,.k 17179879966,.k (fp gaps 3)] }

/-- The two carry branches of __multi3 each skip one instruction when taken.
Check the call, both spill slots, both result words and the return registers. -/
def limb (a : E) := shr (shl a)
def baseProduct := rr .mul (limb amount) (limb rate)
def partialProduct := rr .mul (shr amount) (limb rate)
def cross := rr .add partialProduct (rr .mul (limb amount) (shr rate))
def lowExpr := rr .add baseProduct (shl cross)
def highExpr (c d : Bool) :=
  let upper := rr .mul (shr amount) (shr rate)
  let terms := rr .add (rr .mul (.k 0) rate) (rr .mul amount (.k 0))
  let mid := rr .or (.k (if c then 4294967296 else 0)) (shr cross)
  rr .add (rr .add (rr .add upper terms) mid) (.k (if d then 1 else 0))

def mulTests (c d : Bool) :=
  [cmp .lt cross partialProduct c, cmp .lt lowExpr baseProduct d]

def mulCu (c d : Bool) : Nat := 45 - c.toNat - d.toNat

def mulCheck (gaps : Bool) (s : St) (c d : Bool) :=
  cut gaps (mulStart gaps s) 46377 45 (mulCu c d) (mulTests c d)
    (fun t => decide (t = product gaps s lowExpr (highExpr c d)))

inductive Round where | normal | top | carry
  deriving Repr, DecidableEq

def roundTests (r : Round) :=
  [cmp .le hi (.k 9999) true, cmp .gt lo (.k 18446744073709541616) (decide (r = .carry))] ++
  (match r with
    | .carry => [cmp .ne hi (.k 9999) true]
    | _ => [cmp .eq hi (.k 9999) (decide (r = .top))]) ++
  [cmp .lt (ri .add lo 9999) lo (decide (r = .carry))]

def roundCu : Round → Nat
  | .normal => 23
  | .top => 22
  | .carry => 21

def rounded (gaps : Bool) (s : St) (r : Round) :=
  cut gaps (product gaps s lo hi) 46406 30 (roundCu r) (roundTests r) fun t =>
    decide (t.reg 2 = ri .add lo 9999) &&
    decide (t.reg 3 = rr .add hi (.k (if r = .carry then 1 else 0))) &&
    decide ((t.put 2 x).put 3 y = numerator gaps s)

def zeroCheck (gaps : Bool) (s : St) (a : Bool) :=
  cut gaps s 46411 3 (if a then 3 else 2) ([cmp .ne amount (.k 0) a] ++
    if a then [cmp .eq rate (.k 0) true] else [])
    (fun t => decide (t.reg 1 = .k 0) && finish gaps true t)

def enter (gaps : Bool) (s : St) :=
  cut gaps s 46376 8 8 [cmp .ne amount (.k 0) true,cmp .eq rate (.k 0) false]
    (fun t => decide (t = mulStart gaps s))

def prepare (gaps : Bool) (s : St) :=
  enter gaps s && zeroCheck gaps s false && zeroCheck gaps s true &&
  [false,true].all (fun c => [false,true].all (mulCheck gaps s c)) &&
  [Round.normal,.top,.carry].all (rounded gaps s)

def both (gaps : Bool) (d : Division) (s : St) :=
  division gaps (numerator gaps s) d true && division gaps (numerator gaps s) d false

def check (gaps : Bool) (s : St) :=
  prepare gaps s && both gaps .wide s && both gaps .short s && both gaps .one s

def front (gaps : Bool) (k : St → Bool) :=
  cut gaps entrySt 46363 1754 2034 ((guards .fee).take 34) k

end Trjitt.Decompile.Token2022FullSpec.Fees
