-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.FissionTapeCheck

/-!
# Which balances a kept path only moves

A transaction that pays into an account has the account locked for writing, so another one that pays into it has
to wait. It need not if the balance it finds there decides nothing: then a run on a higher balance is the same run, and
leaves a balance that is higher by as much.

`shiftPass t c` decides that for a tape `t` and a word `c` of the accounts' memory, the lamports of an account or the amount of a
token account. It follows the word through the tape. A value is `same` in both runs, or it moves: it is larger by the difference in one of them.
Such a value may be added to and subtracted from, stored back to `c`, and compared where more of it cannot change
the outcome; the sum of all lamports may have it on both sides. Anything else is refused. To be compared it must not wrap. That is known of
the word as it was found (`init`), of whatever is equal to it, of the value the tape leaves in the word, and of what is left of such a
value when no more is taken from it than there is (`fit`). The tape's own guards tell the last: `leqs`. What a value is follows
from what it was computed from, not from the operation that wrote it.

Programs ask whether an account has the lamports it needs to be free of rent, and take more compute units if not. So the word
matters below the largest number it is compared with in this way, the pass's `floor`, and what is proved is for balances from there on.

`accountRoles` sorts the stores of the tape by account and asks `shiftPass` about the words that are stored to. What the answers mean is proved in `ShiftTapeSound.lean`.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf

inductive Dep where
  /-- The same in both runs. -/
  | same
  /-- The word as it was found: larger by the difference, and below `2^64`. -/
  | init
  /-- Larger by the difference, and below `2^64`. -/
  | fit
  /-- Larger by the difference, modulo `2^64`. -/
  | up
  /-- A condition that stays true, or stays false, when the word is larger. -/
  | mono (b : Bool)
  /-- Nothing is known. It may not be used. -/
  | any
  deriving DecidableEq, Repr, Inhabited

/-- Larger by the difference. -/
def Dep.moves : Dep → Bool
  | .init | .fit | .up => true
  | _ => false

/-- Larger by the difference, and does not wrap. -/
def Dep.fits : Dep → Bool
  | .init | .fit => true
  | _ => false

/-- What the check knows after some operations. -/
structure ShSt where
  deps : Array Dep
  /-- What a RANGE between constants let through: its lower end and its span. -/
  rngs : Array (Option (UInt64 × UInt64))
  /-- How many values that move each of the two sums has. -/
  na : Nat := 0
  nb : Nat := 0
  /-- The value that is stored to the word last. -/
  put : Option Nat := none
  /-- The largest constant that was asked to be at most the word as it was found. -/
  floor : UInt64 := 0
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

def constAt (t : FissionTape) (a : Nat) : Option UInt64 := if a < t.consts.size then some (t.consts.getD a 0) else none

/-- `op` with the constant `k` on the right gives back what is on the left. -/
def BinOp.idRight (op : BinOp) (k : UInt64) : Bool :=
  match op with
  | .add | .sub | .or | .xor | .shl | .shr => k == 0
  | .mul => k == 1
  | .and => k == 0xffffffffffffffff
  | _ => false

/-- `op` with the constant `k` on the left gives back what is on the right. -/
def BinOp.idLeft (op : BinOp) (k : UInt64) : Bool :=
  match op with
  | .add | .or | .xor => k == 0
  | .mul => k == 1
  | .and => k == 0xffffffffffffffff
  | _ => false

/-! ## What the guards say -/

/-- If operation `i` is a guard on a comparison: a value and one it is at most. -/
def leOf (t : FissionTape) (i : Nat) : Option (Nat × Nat) :=
  match t.ops[i]! with
  | .guard g pol =>
    if t.consts.size ≤ g ∧ g < t.consts.size + i then
      let r : Option (Nat × Nat) := match t.ops[g - t.consts.size]! with
        | .bin .leu a b => some (if pol then (a, b) else (b, a))
        | .bin .ltu a b => some (if pol then (a, b) else (b, a))
        | _ => none
      match r with
      | some (a, b) => if a < g ∧ b < g then some (a, b) else none
      | none => none
    else none
  | _ => none

/-- For each value the values that some guard of the tape says are at most it. -/
def leqs (t : FissionTape) : Array (List Nat) :=
  t.ops.size.fold (fun i _ L => match leOf t i with | some (a, b) => L.modify b (a :: ·) | none => L) (Array.replicate (t.consts.size + t.ops.size) [])

section
variable (t : FissionTape) (L : Array (List Nat)) (c : Nat) (p : Option Nat)

/-- The least the word has to be: for `a ≤ b` to come out the same, where `a` is a constant and `b` the word as it was found, and for `a - b`
not to wrap, where they are the other way around. -/
def reach (s : ShSt) (op : BinOp) (a b : Nat) : Option UInt64 :=
  if op = .leu ∧ s.dep b = .init then constAt t a else if op = .sub ∧ s.dep a = .init then constAt t b else none

def binDep (s : ShSt) (op : BinOp) (a b : Nat) : Dep :=
  if (constAt t b).any op.idRight then s.dep a
  else if (constAt t a).any op.idLeft then s.dep b
  else if s.dep a = .same ∧ s.dep b = .same then .same
  else
    let x := s.dep a
    let y := s.dep b
    match op with
    | .add => if (x.moves ∧ y = .same) ∨ (x = .same ∧ y.moves) then .up else .any
    | .sub => if x.fits ∧ y = .same ∧ ((reach t s op a b).isSome ∨ (L.getD a []).contains b) then .fit
      else if x.moves ∧ y = .same then .up else if x.moves ∧ y.moves then .same else .any
    | .eq =>
      if x.moves ∧ y.moves then .same
      else if constAt t b = some 0 then (match x with | .mono r => .mono !r | _ => if x.fits then .mono false else .any)
      else .any
    | .ne =>
      if x.moves ∧ y.moves then .same
      else if constAt t b = some 0 then (match x with | .mono r => .mono r | _ => if x.fits then .mono true else .any)
      else .any
    | .ltu | .leu =>
      if x.fits ∧ y.fits then .same
      else if x.fits ∧ y = .same then .mono false
      else if x = .same ∧ y.fits then (if (reach t s op a b).isSome then .same else .mono true)
      else .any
    | _ => .any

/-- The value with number `n` is stored to the word last, or is at most the one that is, so it does not wrap. -/
def Dep.atPut (n : Nat) (d : Dep) : Dep := if d = .up ∧ p.any (fun q => n = q || (L.getD q []).contains n) then .fit else d

/-- One operation. `none`: the word may matter. -/
def shStep (s : ShSt) : FissionOp → Option ShSt
  | .nop => some (s.push .same)
  | .load w a =>
    if away c a w.bytes.toNat then some (s.push .same) else if a = c ∧ w = .b8 then some (s.push .init) else some (s.push .any)
  | .bin op a b =>
    -- both are computed before the push, so that it need not copy
    let d := (binDep t L s op a b).atPut L p s.deps.size
    let f := match reach t s op a b with
      | some k => if s.floor ≤ k then k else s.floor
      | none => s.floor
    some ({ s with floor := f }.push d)
  | .un _ a => some (s.push (if s.dep a = .same then .same else .any))
  | .call i =>
    match t.calls[i]? with
    | none => none
    | some k => if k.regs.all (fun a => s.dep a = .same) && k.ins.all (fun q => s.dep q.2.2 = .same) then some (s.push .same) else none
  | .callout _ _ => some (s.push .same)
  | .accz => some ({ s with na := 0, nb := 0 }.push .same)
  | .acca a =>
    if s.dep a = .same then some (s.push .same)
    else if (s.dep a).fits then some ({ s with na := s.na + 1 }.push .same) else none
  | .accb a =>
    if s.dep a = .same then some (s.push .same)
    else if (s.dep a).fits then some ({ s with nb := s.nb + 1 }.push .same) else none
  | .acceq => if s.na = s.nb then some (s.push .same) else none
  | .guard a pol => if s.dep a = .same ∨ s.dep a = .mono pol ∨ (pol = true ∧ (s.dep a).fits = true) then some (s.push .same) else none
  | .store w a at' =>
    if away c at' w.bytes.toNat then (if s.dep a = .same then some (s.push .same) else none)
    else if at' = c ∧ w = .b8 ∧ (s.dep a).moves = true then some ({ s with put := some a }.push .same) else none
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

end

def ShSt.start (t : FissionTape) : ShSt := { deps := t.consts.map fun _ => .same, rngs := t.consts.map fun _ => none }

/-- **The check**, for a tape whose last store to the word at `c` is of value `p` (`none`: it stores nothing there). `L` is `leqs t`. One pass over the operations. When it
succeeds the tape finds a balance at `c`, leaves it moved, and does nothing else that depends on it, for balances from `floor` on. -/
def shiftPass (t : FissionTape) (L : Array (List Nat)) (c : Nat) (p : Option Nat) : Option ShSt :=
  (t.ops.foldlM (shStep t L c p) (.start t)).bind fun s => if s.put = p then some s else none

/-! ## Accounts -/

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

/-- What the tape stores to one account. -/
structure Touch where
  /-- Something other than the lamports and the amount. -/
  other : Bool := false
  /-- The value stored to the lamports last. -/
  lam : Option Nat := none
  /-- The value stored to the amount last. -/
  amt : Option Nat := none
  deriving Inhabited

/-- The bounds of the RANGE that value `b` is of, if it comes before operation `i`. -/
def rangeOf (t : FissionTape) (i b : Nat) : Option (UInt64 × UInt64) :=
  if t.consts.size ≤ b ∧ b < t.consts.size + i then
    match t.ops[b - t.consts.size]! with
    | .range _ l n => match constAt t l, constAt t n with
      | some l, some n => some (l, n)
      | _, _ => none
    | _ => none
  else none

/-- A window from `at'` stays inside the account it starts in. -/
def windowIn (at' w : Nat) (r : Option (UInt64 × UInt64)) : Bool :=
  match r with
  | some (lo, span) => ((at' % 2 ^ 24).toUInt64 + lo).toNat + span.toNat + w ≤ 2 ^ 24
  | none => false

/-- Operation `i`, which is `o`. A store that may reach into another account counts against all of them. -/
def touch (t : FissionTape) (i : Nat) (T : Array Touch) (o : FissionOp) : Array Touch :=
  match o with
  | .store w a at' =>
    let u := at' / 2 ^ 24
    if w = .b8 ∧ at' = lamAt u then T.modify u fun x => { x with lam := some a }
    else if w = .b8 ∧ at' = amtAt u then T.modify u fun x => { x with amt := some a }
    else if at' % 2 ^ 24 + w.bytes.toNat ≤ 2 ^ 24 then T.modify u fun x => { x with other := true }
    else T.map fun x => { x with other := true }
  | .storex w _ b at' =>
    if windowIn at' w.bytes.toNat (rangeOf t i b) then T.modify (at' / 2 ^ 24) fun x => { x with other := true }
    else T.map fun x => { x with other := true }
  | _ => T

/-- What the tape stores to each of `n` accounts: one pass for all of them. -/
def touches (t : FissionTape) (n : Nat) : Array Touch :=
  t.ops.size.fold (fun i _ T => touch t i T t.ops[i]!) (Array.replicate n {})

/-- A role, and the least lamports and the least amount it holds for. -/
structure RoleAt where
  role : Role
  lam : UInt64 := 0
  amt : UInt64 := 0
  deriving DecidableEq, Repr, Inhabited

/-- The words of account `u` that move, each with the least balance. -/
def RoleAt.words (u : Nat) (r : RoleAt) : List (Nat × UInt64) :=
  match r.role with
  | .exclusive | .kept => []
  | .lamports => [(lamAt u, r.lam)]
  | .amount => [(amtAt u, r.amt)]
  | .both => [(lamAt u, r.lam), (amtAt u, r.amt)]

def roleOf (t : FissionTape) (L : Array (List Nat)) (u : Nat) (x : Touch) : RoleAt :=
  if x.other then ⟨.exclusive, 0, 0⟩
  else match x.lam, x.amt with
    | none, none => ⟨.kept, 0, 0⟩
    | some a, none => match shiftPass t L (lamAt u) (some a) with
      | some s => ⟨.lamports, s.floor, 0⟩
      | none => ⟨.exclusive, 0, 0⟩
    | none, some b => match shiftPass t L (amtAt u) (some b) with
      | some s => ⟨.amount, 0, s.floor⟩
      | none => ⟨.exclusive, 0, 0⟩
    | some a, some b => match shiftPass t L (lamAt u) (some a), shiftPass t L (amtAt u) (some b) with
      | some s, some r => ⟨.both, s.floor, r.floor⟩
      | _, _ => ⟨.exclusive, 0, 0⟩

/-- The roles of the first `n` accounts. -/
def accountRoles (t : FissionTape) (n : Nat) : Array RoleAt := (touches t n).mapIdx (roleOf t (leqs t))

/-! ## For the C interface -/

def le64 (v : UInt64) : ByteArray := ⟨(Array.range 8).map (byteOf v)⟩

/-- For each account of the transaction three words: its role, and the least lamports and the least amount the answer is for. -/
def rolesOf (c : Cert) : ByteArray :=
  (accountRoles c.tape c.shape.accts.size).foldl (init := .empty) fun out r => out ++ le64 r.role.code.toUInt64 ++ le64 r.lam ++ le64 r.amt

/-- What `certifyWords` says of the certificate, and when it is accepted the roles. -/
def accountRolesWords (Ps : Array Prog) (w : ByteArray) : ByteArray :=
  let ok := certifyWords Ps w
  le64 ok.toUInt64 ++ if ok = 1 then
    match parse w with
    | .ok c => rolesOf c
    | .error _ => .empty
  else .empty

end Trjitt.Decompile.FissionCert
