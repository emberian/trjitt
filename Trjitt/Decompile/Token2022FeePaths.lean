import Trjitt.Decompile.Token2022Routes
import Trjitt.Decompile.Multi3

namespace Trjitt.Decompile.Token2022FullSpec.Fees
open Sbpf Layout Sym Token2022 Token2022Static
set_option maxHeartbeats 2000000
set_option maxRecDepth 64000

abbrev cx := ctx .fee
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
def cut (s : St) (pc n budget : Nat) (tests : List Cond) (next : St → Bool) : Bool :=
  match Sym.run cx none (· == pc) budget (n+1) s (hints tests) [] with
  | .ok (.next t, [], cs) =>
    decide (cs = tests.reverse) && next { t with used := 0, steps := 0 }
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

def finish (z : Bool) (s : St) : Bool :=
  let cs := finalTests z
  match Sym.run cx none (fun _ => false) 1203 1203 (s.put 1 fee) (hints cs) [] with
  | .ok (.exit t, [], ts) =>
    decide (ts = cs.reverse) && decide (t.reg 0 = .k 0) && decide (t.input = stores z)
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

def settleCheck (q : E) (s : St) :=
  decide (s.reg 1 = q) && finish true s && finish false s

def division (s : St) (d : Division) (capped : Bool) :=
  cut s 46411 180 180 (divTests d ++ [cmp .lt cap (quotient d) capped])
    (settleCheck (if capped then cap else quotient d))

/-- Frame pointer 0x200007000 maps to physical offset 16384 in the
gapped stack. The multiplier's spills are one frame higher. -/
def mulStart (s : St) : St :=
  { s with pc := 46376, regs := #[.k 0,.k 8589963248,rate,.k 0,amount,.k 0,
      .k 8589954648,.k 17179880060,.k 0,.k 17179879966,.k 8589963264] }

def product (s : St) : St :=
  { s with pc := 46377, regs := #[hi,.k 0,rate,.k 8589963248,rr .mul amount (.k 0),
      rr .add (rr .mul (.k 0) rate) (rr .mul amount (.k 0)),
      .k 8589954648,.k 17179880060,.k 0,.k 17179879966,.k 8589963264],
           stack := [(16376,.b8,hi),(16368,.b8,lo),(20472,.b8,.k 8589963248),
      (20464,.b8,.k 0)] ++ s.stack }

def numerator (s : St) : St :=
  { product s with pc := 46406, regs := #[hi,.k 8589963232,x,y,.k 10000,.k 0,
      .k 8589954648,.k 17179880060,.k 1,.k 17179879966,.k 8589963264] }

inductive Round where | normal | top | carry
  deriving Repr, DecidableEq

def roundTests (r : Round) :=
  [cmp .le hi (.k 9999) true, cmp .gt lo (.k 18446744073709541616) (decide (r = .carry))] ++
  (match r with
    | .carry => [cmp .ne hi (.k 9999) true]
    | _ => [cmp .eq hi (.k 9999) (decide (r = .top))]) ++
  [cmp .lt (ri .add lo 9999) lo (decide (r = .carry))]

def rounded (s : St) (r : Round) :=
  cut (product s) 46406 30 30 (roundTests r) fun t =>
    decide (t.reg 2 = ri .add lo 9999) &&
    decide (t.reg 3 = rr .add hi (.k (if r = .carry then 1 else 0))) &&
    decide ((t.put 2 x).put 3 y = numerator s)

def zeroCheck (s : St) (a : Bool) :=
  cut s 46411 3 3 ([cmp .ne amount (.k 0) a] ++
    if a then [cmp .eq rate (.k 0) true] else []) (fun t => decide (t.reg 1 = .k 0) && finish true t)

def enter (s : St) :=
  cut s 46376 8 8 [cmp .ne amount (.k 0) true,cmp .eq rate (.k 0) false]
    (fun t => decide (t = mulStart s))

def prepare (s : St) :=
  decide (s.frames.size = 3) && enter s && zeroCheck s false && zeroCheck s true &&
  [Round.normal,.top,.carry].all (rounded s)

def both (d : Division) (s : St) :=
  division (numerator s) d true && division (numerator s) d false

def check (s : St) :=
  prepare s && both .wide s && both .short s && both .one s

def front (k : St → Bool) := cut entrySt 46363 1754 2034 ((guards .fee).take 34) k

theorem join {a b : St → Bool} {s : St} {pc n budget : Nat} {cs : List Cond}
    (ha : cut s pc n budget cs a) (hb : cut s pc n budget cs b) :
    cut s pc n budget cs (fun t => a t && b t) := by
  unfold cut at *
  split at ha
  · rename_i t ts hr
    rw [hr] at hb
    simp only [Bool.and_eq_true] at ha hb ⊢
    exact ⟨ha.1,ha.2,hb.2⟩
  · cases ha

-- Keep the reductions independent so the kernel can release intermediate states.
set_option Elab.async false
set_option maxHeartbeats 24000000
theorem start_checked : front prepare := by decide +kernel
theorem arm_checked (d : Division) (c : Bool) :
    front (fun s => division (numerator s) d c) := by
  cases d <;> cases c <;> decide +kernel

theorem both_checked (d : Division) : front (both d) :=
  join (arm_checked d true) (arm_checked d false)

theorem fee_checked : front check :=
  join (join (join start_checked (both_checked .wide)) (both_checked .short)) (both_checked .one)
#trjitt_verify_axioms fee_checked
end Trjitt.Decompile.Token2022FullSpec.Fees
