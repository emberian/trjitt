-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.FissionTapeCheck

/-!
# Which balances a kept path only moves

A transaction that pays into an account has the account locked for writing, so another one that pays into it has
to wait. It need not if the balance it finds there decides nothing: then a run on a higher balance is the same run, and
leaves a balance that is higher by as much.

`shiftTape t c` decides that for a tape `t` and a word `c` of the accounts' memory, the lamports of an account or the amount of a
token account. It follows the word through the tape. A value is `same` in both runs, or `up`: larger by the difference in one of them.
An `up` value may be added to and subtracted from, stored back to `c`, and compared where more of it cannot change
the outcome; the sum of all lamports may have it on both sides. Anything else is refused.

Programs ask whether an account has the lamports it needs to be free of rent, and take more compute units if not. So the word
matters below the largest number it is compared with in this way, `floorOf t c`, and what is proved is for balances from there on.

`accountRole` puts the words of an account together. What the answers mean is proved in `ShiftTapeSound.lean`.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf

inductive Dep where
  /-- The same in both runs. -/
  | same
  /-- Larger by the difference, modulo `2^64`. -/
  | up
  /-- A condition that stays true, or stays false, when the word is larger. -/
  | mono (b : Bool)
  /-- Nothing is known. It may not be used. -/
  | any
  deriving DecidableEq, Repr, Inhabited

/-- What the check knows after some operations. -/
structure ShSt where
  deps : Array Dep
  /-- What a RANGE between constants let through: its lower end and its span. -/
  rngs : Array (Option (UInt64 × UInt64))
  /-- How many `up` values each of the two sums has. -/
  na : Nat := 0
  nb : Nat := 0
  /-- The value that is stored to the word last. -/
  put : Option Nat := none
  deriving Inhabited

def ShSt.dep (s : ShSt) (a : Nat) : Dep := s.deps.getD a .same
def ShSt.push (s : ShSt) (d : Dep) (r : Option (UInt64 × UInt64) := none) : ShSt := { s with deps := s.deps.push d, rngs := s.rngs.push r }

/-- `[a, a + w)` has nothing of the word at `c`. -/
def away (c a w : Nat) : Bool := a + w ≤ c || c + 8 ≤ a

/-- `w` bytes at `atx at' v` have nothing of `[a, b)`, for every `v` with `v - lo ≤ span`. The offset `v` may be negative, that is, wrap. -/
def windowApart (a b at' w : Nat) (r : Option (UInt64 × UInt64)) : Bool :=
  match r with
  | some (lo, span) =>
    let o := ((at' % 2 ^ 24).toUInt64 + lo).toNat
    o + span.toNat < 2 ^ 64 && (at' / 2 ^ 24 * 2 ^ 24 + o + span.toNat + w ≤ a || b ≤ at' / 2 ^ 24 * 2 ^ 24 + o)
  | none => false

section
variable (t : FissionTape) (c : Nat) (p : Option Nat) (f : UInt64)

def constAt (a : Nat) : Option UInt64 := if a < t.consts.size then some (t.consts.getD a 0) else none

/-- Value `a` is the word as it was found. -/
def found (a : Nat) : Bool := t.consts.size ≤ a && t.ops[a - t.consts.size]! == .load .b8 c

/-- Values that do not wrap when the word is larger: the word as it was found, and `p`, what is stored to it. -/
def fits (a : Nat) : Bool := some a == p || found t c a

/-- A constant that the word, as it was found, is known to reach. -/
def reached (a b : Nat) : Bool := found t c b && match constAt t a with
  | some k => k ≤ f
  | none => false

def binDep (s : ShSt) (op : BinOp) (a b : Nat) : Dep :=
  match op, s.dep a, s.dep b with
  | _, .same, .same => .same
  | .add, .up, .same | .add, .same, .up | .sub, .up, .same => .up
  | .sub, .up, .up | .eq, .up, .up | .ne, .up, .up => .same
  | .ltu, .up, .up | .leu, .up, .up => if fits t c p a && fits t c p b then .same else .any
  | .ltu, .up, .same | .leu, .up, .same => if fits t c p a then .mono false else .any
  | .leu, .same, .up => if reached t c f a b then .same else if fits t c p b then .mono true else .any
  | .ltu, .same, .up => if fits t c p b then .mono true else .any
  | .eq, .up, .same => if fits t c p a && constAt t b == some 0 then .mono false else .any
  | .ne, .up, .same => if fits t c p a && constAt t b == some 0 then .mono true else .any
  | _, _, _ => .any


/-- One operation. `none`: the word may matter. -/
def shStep (s : ShSt) : FissionOp → Option ShSt
  | .nop => some (s.push .same)
  | .load w a =>
    if away c a w.bytes.toNat then some (s.push .same) else if a = c ∧ w = .b8 then some (s.push .up) else some (s.push .any)
  | .bin op a b => some (s.push (binDep t c p f s op a b))
  | .un _ a => some (s.push (if s.dep a = .same then .same else .any))
  | .call i =>
    match t.calls[i]? with
    | none => none
    | some k => if k.regs.all (fun a => s.dep a = .same) && k.ins.all (fun q => s.dep q.2.2 = .same) then some (s.push .same) else none
  | .callout _ _ => some (s.push .same)
  | .accz => some { s.push .same with na := 0, nb := 0 }
  | .acca a => match s.dep a with
    | .same => some (s.push .same)
    | .up => if fits t c p a then some { s.push .same with na := s.na + 1 } else none
    | _ => none
  | .accb a => match s.dep a with
    | .same => some (s.push .same)
    | .up => if fits t c p a then some { s.push .same with nb := s.nb + 1 } else none
    | _ => none
  | .acceq => if s.na = s.nb then some (s.push .same) else none
  | .guard a pol => if s.dep a = .same ∨ s.dep a = .mono pol ∨ (s.dep a = .up ∧ pol = true ∧ fits t c p a = true) then some (s.push .same) else none
  | .store w a at' =>
    if away c at' w.bytes.toNat then (if s.dep a = .same then some (s.push .same) else none)
    else if at' = c ∧ w = .b8 ∧ s.dep a = .up then some { s.push .same with put := some a } else none
  | .out a _ => if s.dep a = .same then some (s.push .same) else none
  | .roload _ a _ => if s.dep a = .same then some (s.push .same) else none
  | .range a b k =>
    if s.dep a = .same ∧ s.dep b = .same ∧ s.dep k = .same then
      some (s.push .same (match constAt t b, constAt t k with
        | some lo, some n => some (lo, n)
        | _, _ => none))
    else none
  | .loadx w at' b => if s.dep b = .same && windowApart c (c + 8) at' w.bytes.toNat (s.rngs.getD b none) then some (s.push .same) else none
  | .storex w a b at' => if s.dep a = .same && s.dep b = .same && windowApart c (c + 8) at' w.bytes.toNat (s.rngs.getD b none) then some (s.push .same) else none

def shRun : List FissionOp → ShSt → Option ShSt
  | [], s => some s
  | o :: l, s => (shStep t c p f s o).bind (shRun l)

end

def ShSt.start (t : FissionTape) : ShSt := { deps := t.consts.map fun _ => .same, rngs := t.consts.map fun _ => none }

/-- The last value the tape stores to the whole word at `c`. -/
def lastPut (t : FissionTape) (c : Nat) : Option Nat :=
  t.ops.foldl (fun p o => match o with | .store .b8 a at' => if at' = c then some a else p | _ => p) none

/-- The largest constant that is asked to be at most the word as it was found. -/
def floorOf (t : FissionTape) (c : Nat) : UInt64 :=
  t.ops.foldl (fun f o => match o with
    | .bin .leu a b => if found t c b then match constAt t a with
      | some k => if f ≤ k then k else f
      | none => f
      else f
    | _ => f) 0

/-- **The check**: the tape finds a balance at `c`, leaves it moved, and does nothing else that depends on it. -/
def shiftTape (t : FissionTape) (c : Nat) : Bool :=
  match shRun t c (lastPut t c) (floorOf t c) t.ops.toList (.start t) with
  | some s => s.put == lastPut t c
  | none => false

/-! ## Accounts -/

/-- The tape stores nothing to `[lo, hi)` but whole words at the addresses `but`. A window's bounds come from the RANGE it is entered through. -/
def storesApart (t : FissionTape) (lo hi : Nat) (but : List Nat) : Bool :=
  (List.range t.ops.size).all fun i => match t.ops[i]! with
    | .store w _ at' => at' + w.bytes.toNat ≤ lo || hi ≤ at' || (decide (w = .b8) && but.contains at')
    | .storex w _ b at' => t.consts.size ≤ b && b < t.consts.size + i && match t.ops[b - t.consts.size]! with
      | .range _ l n => match constAt t l, constAt t n with
        | some l, some n => windowApart lo hi at' w.bytes.toNat (some (l, n))
        | _, _ => false
      | _ => false
    | _ => true

/-- The lamports of account `u`, and the amount if it is a token account. -/
def lamAt (u : Nat) : Nat := u * 2 ^ 24
def amtAt (u : Nat) : Nat := u * 2 ^ 24 + 8 + 64

inductive Role where
  /-- Nothing is known: in order with everybody. -/
  | exclusive
  /-- It is left as it was. -/
  | kept
  /-- The lamports move, and matter to nothing. -/
  | lamports
  /-- The token amount moves, and matters to nothing. -/
  | amount
  /-- Both do. -/
  | both
  deriving DecidableEq, Repr, Inhabited

def Role.code : Role → UInt8
  | .exclusive => 0 | .kept => 1 | .lamports => 2 | .amount => 3 | .both => 4

def accountRole (t : FissionTape) (u : Nat) : Role :=
  let lo := u * 2 ^ 24
  let hi := lo + 2 ^ 24
  if storesApart t lo hi [] then .kept
  else if storesApart t lo hi [lamAt u] && shiftTape t (lamAt u) then .lamports
  else if storesApart t lo hi [amtAt u] && shiftTape t (amtAt u) then .amount
  else if storesApart t lo hi [lamAt u, amtAt u] && shiftTape t (lamAt u) && shiftTape t (amtAt u) then .both
  else .exclusive

/-- The words of account `u` that move. -/
def Role.words (u : Nat) : Role → List Nat
  | .exclusive | .kept => []
  | .lamports => [lamAt u]
  | .amount => [amtAt u]
  | .both => [lamAt u, amtAt u]

/-! ## For the C interface -/

def le64 (v : UInt64) : ByteArray := ⟨(Array.range 8).map (byteOf v)⟩

/-- For each account of the transaction three words: its role, and the least lamports and the least amount the answer is for. -/
def rolesOf (c : Cert) : ByteArray :=
  (List.range c.shape.accts.size).foldl (init := .empty) fun out u =>
    let r := accountRole c.tape u
    out ++ le64 r.code.toUInt64 ++ le64 (if (r.words u).contains (lamAt u) then floorOf c.tape (lamAt u) else 0) ++
      le64 (if (r.words u).contains (amtAt u) then floorOf c.tape (amtAt u) else 0)

/-- What `certifyWords` says of the certificate, and when it is accepted the roles. -/
def accountRolesWords (Ps : Array Prog) (w : ByteArray) : ByteArray :=
  let ok := certifyWords Ps w
  le64 ok.toUInt64 ++ if ok = 1 then
    match parse w with
    | .ok c => rolesOf c
    | .error _ => .empty
  else .empty

end Trjitt.Decompile.FissionCert
