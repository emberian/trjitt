-- SPDX-License-Identifier: Apache-2.0
import Trjitt.SbpfSem
import Trjitt.AxiomGate

/-!
# Terms of the intrinsic certifier

The certifier runs a callee on symbolic operands. A value is a term over variables: a linear
combination modulo 2⁶⁴ of atoms, where an atom is a variable or a function of terms. The constructors
`mk…` keep terms in a normal form, so that the code of different compilers, with other registers,
another order of instructions or another way to assemble a word, gives the same term. They use facts:
the outcomes of the branches taken so far.

Names: `F` is the list of facts, `ub`/`lb` bound a term from above and below, `T.den ρ t` is the value
of `t` when `ρ` gives the variables.
-/

namespace Trjitt.Decompile.Udiv128
open Sbpf

inductive Fn where
  | low32 | sext32 | smear (j : Nat) | bnot | pop1 | pop2 | pop3 | clz
  | mul | mulhi | divu | or | and | xor | shl | shr | ltu | eqz
  /-- The halves of a 128-bit shift, as compiler-builtins' helpers compute them. -/
  | shlLo | shlHi | shrLo | shrHi
  /-- The words of quotient and remainder of `(b:a) / (d:c)`. -/
  | qLo | qHi | rLo | rHi
  deriving DecidableEq, Ord, Repr, Inhabited

inductive T where
  | k (c : UInt64)
  | var (i : Nat)
  | app (f : Fn) (a b c d : T)
  /-- `c * a + t`. -/
  | add (c : UInt64) (a t : T)
  deriving DecidableEq, Ord, Repr, Inhabited

abbrev T.app1 (f : Fn) (a : T) : T := .app f a (.k 0) (.k 0) (.k 0)
abbrev T.app2 (f : Fn) (a b : T) : T := .app f a b (.k 0) (.k 0)
abbrev T.app3 (f : Fn) (a b c : T) : T := .app f a b c (.k 0)

/-! ## Values -/

abbrev m1 : UInt64 := 0x5555555555555555
abbrev m2 : UInt64 := 0x3333333333333333
abbrev m3 : UInt64 := 0x0F0F0F0F0F0F0F0F
abbrev m4 : UInt64 := 0x0101010101010101

def smearF : Nat → UInt64 → UInt64
  | 0, x => x
  | j + 1, x => smearF j x ||| (smearF j x >>> (UInt64.ofNat (2 ^ j) &&& 63))

def pop1F (y : UInt64) : UInt64 := y - ((y >>> (1 &&& 63)) &&& m1)
def pop2F (y : UInt64) : UInt64 := (y &&& m2) + ((y >>> (2 &&& 63)) &&& m2)
def pop3F (y : UInt64) : UInt64 := (y + (y >>> (4 &&& 63))) &&& m3
/-- Leading zeros, as a machine without the instruction counts them. -/
def clzF (x : UInt64) : UInt64 := (m4 * pop3F (pop2F (pop1F (smearF 6 x ^^^ 0xFFFFFFFFFFFFFFFF)))) >>> (56 &&& 63)

/-- Two words as a number. -/
def nat2 (lo hi : UInt64) : Nat := lo.toNat + 2 ^ 64 * hi.toNat
def lowW (n : Nat) : UInt64 := UInt64.ofNat n
def highW (n : Nat) : UInt64 := UInt64.ofNat (n / 2 ^ 64)

def Fn.eval : Fn → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | .low32, a, _, _, _ => a &&& 0xFFFFFFFF
  | .sext32, a, _, _, _ => arsh64 (4294967296 * a) 32
  | .smear j, a, _, _, _ => smearF j a
  | .bnot, a, _, _, _ => a ^^^ 0xFFFFFFFFFFFFFFFF
  | .pop1, a, _, _, _ => pop1F a
  | .pop2, a, _, _, _ => pop2F a
  | .pop3, a, _, _, _ => pop3F a
  | .clz, a, _, _, _ => clzF a
  | .mul, a, b, _, _ => a * b
  | .mulhi, a, b, _, _ => highW (a.toNat * b.toNat)
  | .divu, a, b, _, _ => a / b
  | .or, a, b, _, _ => a ||| b
  | .and, a, b, _, _ => a &&& b
  | .xor, a, b, _, _ => a ^^^ b
  | .shl, a, b, _, _ => a <<< (b &&& 63)
  | .shr, a, b, _, _ => a >>> (b &&& 63)
  | .ltu, a, b, _, _ => if a < b then 1 else 0
  | .eqz, a, _, _, _ => if a = 0 then 1 else 0
  | .shlLo, x, s, _, _ => if s &&& 64 = 0 then x <<< (s &&& 63) else 0
  | .shlHi, x, y, s, _ =>
    if s &&& 64 = 0 then if s = 0 then y else (y <<< (s &&& 63)) ||| (x >>> ((0 - s) &&& 63))
    else x <<< (s &&& 63)
  | .shrLo, x, y, s, _ =>
    if s &&& 64 = 0 then if s = 0 then x else (x >>> (s &&& 63)) ||| (y <<< ((0 - s) &&& 63))
    else y >>> (s &&& 63)
  | .shrHi, y, s, _, _ => if s &&& 64 = 0 then y >>> (s &&& 63) else 0
  | .qLo, a, b, c, d => lowW (nat2 a b / nat2 c d)
  | .qHi, a, b, c, d => highW (nat2 a b / nat2 c d)
  | .rLo, a, b, c, d => lowW (nat2 a b % nat2 c d)
  | .rHi, a, b, c, d => highW (nat2 a b % nat2 c d)

def T.den (ρ : Nat → UInt64) : T → UInt64
  | .k c => c
  | .var i => ρ i
  | .app f a b c d => f.eval (a.den ρ) (b.den ρ) (c.den ρ) (d.den ρ)
  | .add c a t => c * a.den ρ + t.den ρ

/-! ## Linear combinations -/

def addK (z : UInt64) : T → T
  | .add c a r => .add c a (addK z r)
  | .k y => .k (y + z)
  | t => .add 1 t (.k z)

def insertL (c : UInt64) (a : T) : T → T
  | .add c' a' r =>
    if a = a' then if c + c' = 0 then r else .add (c + c') a' r
    else if (compare a a').isLT then .add c a (.add c' a' r) else .add c' a' (insertL c a r)
  | t => .add c a t

def addL : T → T → T
  | .add c a r, t => insertL c a (addL r t)
  | .k z, t => addK z t
  | a, t => insertL 1 a t

def toL : T → T
  | .add c a r => .add c a r
  | .k z => .k z
  | a => .add 1 a (.k 0)

def ofL : T → T
  | .add c a (.k z) => if c = 1 ∧ z = 0 then a else .add c a (.k z)
  | t => t

def scaleL (m : UInt64) : T → T
  | .add c a r => if m * c = 0 then scaleL m r else .add (m * c) a (scaleL m r)
  | .k z => .k (m * z)
  | a => if m = 0 then .k 0 else .add m a (.k 0)

/-- The steps of a bit count that are sums. -/
def popStep (a b : T) : Option T :=
  match b with
  | .app .and (.app .shr y (.k s) _ _) (.k m) _ _ =>
    if y = a ∧ s = 1 ∧ m = m1 then some (.app1 .pop1 a) else none
  | _ => none

def popStep2 (a b : T) : Option T :=
  match a, b with
  | .app .and x (.k m) _ _, .app .and (.app .shr y (.k s) _ _) (.k m') _ _ =>
    if y = x ∧ s = 2 ∧ m = m2 ∧ m' = m2 then some (.app1 .pop2 x) else none
  | _, _ => none

def popSum : T → T
  | .add c a (.add c' b (.k z)) =>
    let t := T.add c a (.add c' b (.k z))
    if z = 0 then
      if c = 1 ∧ c' = 0xFFFFFFFFFFFFFFFF then (popStep a b).getD t
      else if c' = 1 ∧ c = 0xFFFFFFFFFFFFFFFF then (popStep b a).getD t
      else if c = 1 ∧ c' = 1 then ((popStep2 a b).orElse fun _ => popStep2 b a).getD t
      else t
    else t
  | t => t

def mkAdd (a b : T) : T := popSum (ofL (addL a (toL b)))
def mkScale (m : UInt64) (a : T) : T := ofL (scaleL m a)
def mkSub (a b : T) : T := mkAdd a (scaleL 0xFFFFFFFFFFFFFFFF b)
def mkNeg (a : T) : T := mkScale 0xFFFFFFFFFFFFFFFF a

/-- The constant term, and the rest. -/
def constL : T → UInt64
  | .add _ _ r => constL r
  | .k z => z
  | _ => 0

def dropL (t : T) : T := ofL (addK (0 - constL t) (toL t))

/-- `t = 2³² * div32 t`, with coefficients read as signed numbers. -/
def half (c : UInt64) : UInt64 :=
  let h := c >>> 32
  if h < 0x80000000 then h else h - 0x100000000

def div32L : T → Option T
  | .add c a r => if 4294967296 * half c = c then (div32L r).map (.add (half c) a ·) else none
  | .k z => if 4294967296 * half z = z then some (.k (half z)) else none
  | _ => none

def div32 (t : T) : Option T := (div32L t).map ofL

/-! ## Facts and bounds -/

/-- A condition (`ltu` or `eqz`) and whether it holds. -/
abbrev Facts := List (T × Bool)

def look (F : Facts) (c : T) : Option Bool := (F.find? fun f => decide (f.1 = c)).map (·.2)

/-- What one fact says about the atom `t` from above. -/
def ubFact (t : T) : T × Bool → Nat
  | (.app .ltu a (.k c) _ _, true) => if a = t then c.toNat - 1 else 2 ^ 64 - 1
  | (.app .ltu (.k c) a _ _, false) => if a = t then c.toNat else 2 ^ 64 - 1
  | (.app .ltu (.k c) (.app .clz a _ _ _) _ _, true) => if a = t ∧ c.toNat < 64 then 2 ^ (63 - c.toNat) - 1 else 2 ^ 64 - 1
  | (.app .eqz a _ _ _, false) => if t = .app1 .clz a then 63 else 2 ^ 64 - 1
  | _ => 2 ^ 64 - 1

def ubFacts (F : Facts) (t : T) : Nat := F.foldl (fun n f => min n (ubFact t f)) (2 ^ 64 - 1)

def lbFact (t : T) : T × Bool → Nat
  | (.app .ltu (.k c) a _ _, true) => if a = t then c.toNat + 1 else 0
  | (.app .ltu a (.k c) _ _, false) => if a = t then c.toNat else 0
  | _ => 0

def lbFacts (F : Facts) (t : T) : Nat := F.foldl (fun n f => max n (lbFact t f)) 0

/-- A word as a signed number. -/
def sgn (c : UInt64) : Int := if c.toNat < 2 ^ 63 then c.toNat else (c.toNat : Int) - 2 ^ 64

/-- A bound from above, where the interval has no value that wraps. -/
def top (i : Int × Int) : Nat := if 0 ≤ i.1 ∧ i.2 < 2 ^ 64 then i.2.toNat else 2 ^ 64 - 1

/-- An interval for the sum with its coefficients read as signed numbers, before it wraps. -/
def iv (F : Facts) : T → Int × Int
  | .k c => (sgn c, sgn c)
  | .var i => (lbFacts F (.var i), ubFacts F (.var i))
  | .add c a r =>
    let x := iv F a
    let y := iv F r
    if 0 ≤ sgn c then (sgn c * x.1 + y.1, sgn c * x.2 + y.2) else (sgn c * x.2 + y.1, sgn c * x.1 + y.2)
  | .app f a b c d =>
    let u := top (iv F a)
    (lbFacts F (.app f a b c d), (min (ubFacts F (.app f a b c d)) (match f, b with
      | .clz, _ => 64
      | .low32, _ => min (2 ^ 32 - 1) u
      | .ltu, _ => 1
      | .eqz, _ => 1
      | .divu, _ => u
      | .shr, .k s => u / 2 ^ (s.toNat % 64)
      | .and, .k m => m.toNat
      | _, _ => 2 ^ 64 - 1) : Nat))

def ub (F : Facts) : T → Nat
  | .k c => c.toNat
  | t => top (iv F t)

def lb (F : Facts) : T → Nat
  | .k c => c.toNat
  | t => let i := iv F t
    if 0 ≤ i.1 ∧ i.2 < 2 ^ 64 then i.1.toNat else 0

/-- Differences the facts bound: `a < b` bounds `b - a`, `b ≤ a` bounds `a - b`. -/
def ubDiff (F : Facts) (t : T) : T × Bool → Nat
  | (.app .ltu a b _ _, true) => if mkSub b a = t then ub F b else 2 ^ 64 - 1
  | (.app .ltu a b _ _, false) => if mkSub a b = t then ub F a else 2 ^ 64 - 1
  | _ => 2 ^ 64 - 1

def UB (F : Facts) (t : T) : Nat := F.foldl (fun n f => min n (min (ubFact t f) (ubDiff F t f))) (ub F t)

def lbDiff (t : T) : T × Bool → Nat
  | (.app .ltu a b _ _, true) => if mkSub b a = t then 1 else 0
  | _ => 0

def LB (F : Facts) (t : T) : Nat := F.foldl (fun n f => max n (max (lbFact t f) (lbDiff t f))) (lb F t)

/-! ## Constructors that use facts -/

def mkLow32 (F : Facts) (a : T) : T :=
  match a with
  | .k c => .k (c &&& 0xFFFFFFFF)
  | .app .low32 _ _ _ _ => a
  | _ => if UB F a < 2 ^ 32 then a else .app1 .low32 a

/-- A shift count modulo 64. -/
def count : T → T
  | .app .and s (.k c) _ _ => if c = 63 then s else .app2 .and s (.k c)
  | s => s

def mkShl (a s : T) : T :=
  match s with
  | .k c => mkScale (1 <<< (c &&& 63)) a
  | s => .app2 .shl a (count s)

def mkClz : T → Option T
  | .add c (.app .pop3 (.app .pop2 (.app .pop1 (.app .bnot (.app (.smear j) x _ _ _) _ _ _) _ _ _) _ _ _) _ _ _) (.k z) =>
    if c = m4 ∧ z = 0 ∧ j = 6 then some (.app1 .clz x) else none
  | _ => none

def mkShr (F : Facts) (a s : T) : T :=
  match s with
  | .k c =>
    match a with
    | .k x => .k (x >>> (c &&& 63))
    | _ =>
      if c = 32 then match div32 a with
        | some b => mkLow32 F b
        | none => .app2 .shr a (.k c)
      else if c = 56 then (mkClz a).getD (.app2 .shr a (.k c))
      else .app2 .shr a (.k c)
  | s => .app2 .shr a (count s)

def mkSar (F : Facts) (a s : T) : Option T :=
  if s = .k 32 then (div32 a).map fun b => if UB F b < 2 ^ 31 then b else .app1 .sext32 b else none

def comm (f : Fn) (a b : T) : T := if (compare a b).isLE then .app2 f a b else .app2 f b a

def smearStep (a b : T) : Option T :=
  match b with
  | .app .shr y (.k s) _ _ =>
    if y = a then
      match a with
      | .app (.smear j) x _ _ _ =>
        if s = UInt64.ofNat (2 ^ j) then some (.app1 (.smear (j + 1)) x) else none
      | _ => if s = 1 then some (.app1 (.smear 1) a) else none
    else none
  | _ => none

def mkOr (F : Facts) (a b : T) : T :=
  match a, b with
  | .k x, .k y => .k (x ||| y)
  | a, b =>
    if a = .k 0 then b else if b = .k 0 then a else
    match (smearStep a b).orElse fun _ => smearStep b a with
    | some t => t
    | none =>
      if (div32 a).isSome ∧ UB F b < 2 ^ 32 then mkAdd a b
      else if (div32 b).isSome ∧ UB F a < 2 ^ 32 then mkAdd a b
      else comm .or a b

def pop3Half (a b : T) : Option T :=
  match b with
  | .app .shr y (.k s) _ _ => if y = a ∧ s = 4 then some (.app1 .pop3 a) else none
  | _ => none

def pop3Step (t : T) : Option T :=
  match t with
  | .add c a (.add c' b (.k z)) =>
    if c = 1 ∧ c' = 1 ∧ z = 0 then (pop3Half a b).orElse fun _ => pop3Half b a else none
  | _ => none

/-- `a &&& m` for a constant `m`. -/
def mkAndK (F : Facts) (a : T) (m : UInt64) : T :=
  match a with
  | .k x => .k (x &&& m)
  | a =>
    if m = 0xFFFFFFFF then mkLow32 F a
    else if m = 127 ∧ UB F a < 128 then a
    else if m = m3 then (pop3Step a).getD (.app2 .and a (.k m))
    else .app2 .and a (.k m)

def mkAnd (F : Facts) (a b : T) : T :=
  match b with
  | .k m => mkAndK F a m
  | b => match a with
    | .k m => mkAndK F b m
    | a => comm .and a b

def mkXor (a b : T) : T :=
  match a, b with
  | .k x, .k y => .k (x ^^^ y)
  | a, b => if b = .k 0xFFFFFFFFFFFFFFFF then .app1 .bnot a else comm .xor a b

def mkMul (a b : T) : T :=
  match a, b with
  | .k c, b => mkScale c b
  | a, .k c => mkScale c a
  | a, b => comm .mul a b

def mkMulhi (a b : T) : T := if a = .k 0 ∨ b = .k 0 then .k 0 else comm .mulhi a b

def mkDiv (a b : T) : T := .app2 .divu a b
def mkMod (a b : T) : T := mkSub a (mkMul (mkDiv a b) b)

def flag (b : Bool) : T := .k (if b then 1 else 0)

/-- Whether `a = 0`. -/
def mkEqz (F : Facts) (a : T) : T :=
  if a = .k 0 then .k 1
  else if 1 ≤ LB F a ∨ 1 ≤ LB F (mkNeg a) then .k 0
  else match look F (.app1 .eqz a) with
    | some b => flag b
    | none => match look F (.app1 .eqz (mkNeg a)) with
      | some b => flag b
      | none => .app1 .eqz a

/-- `ltu a b`, looked up. -/
def ltuLook (F : Facts) (a b : T) : T :=
  match look F (.app2 .ltu a b) with
  | some r => flag r
  | none =>
    if b = .k 1 then mkEqz F a
    else if look F (.app1 .eqz (mkSub a b)) = some true ∨ look F (.app1 .eqz (mkSub b a)) = some true then .k 0
    else .app2 .ltu a b

/-- A comparison with a constant, without the constant part of the other side. -/
def ltuShift (F : Facts) (a b : T) : T :=
  match a, b with
  | .k c, b =>
    if constL b ≤ c ∧ (constL b).toNat ≤ lb F b then ltuLook F (.k (c - constL b)) (dropL b) else ltuLook F (.k c) b
  | a, .k c =>
    if constL a ≤ c ∧ (constL a).toNat ≤ lb F a then ltuLook F (dropL a) (.k (c - constL a)) else ltuLook F a (.k c)
  | a, b => ltuLook F a b

/-- Whether `a < b`. The carry of `x + y` is `x + y < x` and also `x + y < y`. -/
def mkLtu (F : Facts) (a b : T) : T :=
  if UB F a < LB F b then .k 1
  else if UB F b ≤ LB F a then .k 0
  else match ltuShift F a b, ltuLook F a (mkSub a b) with
    | .k c, _ => .k c
    | _, .k c => .k c
    | r, _ => r

end Trjitt.Decompile.Udiv128
