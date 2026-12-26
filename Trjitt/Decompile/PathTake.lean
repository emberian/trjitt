-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.ShiftTape

/-!
# What a kept path reads, and how far it may move

A kept path can run before its transaction's turn, and its result waits. To know at the turn whether the result still stands one has to know what the path read.

Most of what it loads has to be as it was. But a balance is mostly added to, taken from, and compared, and then the path does the same on another balance, as long as every
comparison comes out as it did. `tieStep` follows such words through the tape. A value is `same` whatever is in them, or it `moves` with one of them: it is larger by as much as the
word is, modulo `2^64`. Where a value that moves is compared with one that does not, or has to be a number in range, there is a `Need`: how much more or less there may be in the
word is known once the path has run and the two values are there (`Need.room`). Where a value that moves is stored, as much more or less is stored.

`footprint` finds the words that can be followed. All others are plain reads. That a result stands when the reads are as they were and the words that move stay in their room is
`take_sound` (`PathTakeSound.lean`). The roles of `ShiftTape.lean` are said of a tape once and for all, for balances that grow; this is said of one run, for both directions.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf

/-- How a value depends on the words that move. -/
inductive Tie where
  | same
  /-- It is larger by as much as the word at this address is. -/
  | moves (b : Nat)
  /-- Nothing is known. It may not be used. -/
  | any
  deriving DecidableEq, Repr, Inhabited

/-- What has to be so for a path to do the same with another number in the word at `b`. Values are named by their numbers in the tape. -/
inductive Need where
  /-- Value `y` stays in range. -/
  | range (y b : Nat)
  /-- And is on the same side of value `x`, or of 0. -/
  | side (y : Nat) (x : Option Nat) (b : Nat)
  deriving DecidableEq, Repr, Inhabited

def Need.word : Need → Nat
  | .range _ b | .side _ _ b => b

def natAt (T : Array UInt64) (a : Nat) : Int := (T.getD a 0).toNat

/-- What a value is compared with. -/
def sideAt (T : Array UInt64) : Option Nat → Int
  | some x => natAt T x
  | none => 0

/-- How much less, as a negative number, and how much more there may be in the word, given the values `T` of the run. -/
def Need.room (T : Array UInt64) : Need → Int × Int
  | .range y _ => (-natAt T y, 2 ^ 64 - 1 - natAt T y)
  | .side y x _ =>
    let v := natAt T y
    let w := sideAt T x
    if w < v then (w - v + 1, 2 ^ 64 - 1 - v) else if v < w then (-v, w - v - 1) else (0, 0)

structure TieSt where
  ties : Array Tie
  needs : List Need := []
  /-- The values that move in each of the two sums, with their words. -/
  la : List (Nat × Nat) := []
  lb : List (Nat × Nat) := []
  /-- For every store, the newest first: the word that the stored value moves with. -/
  marks : List (Option Nat) := []
  /-- Values that are used where they would have to be the same, and are not. -/
  bad : List Nat := []
  deriving Inhabited

def TieSt.tie (h : TieSt) (a : Nat) : Tie := h.ties.getD a .same
def TieSt.push (h : TieSt) (e : Tie) : TieSt := { h with ties := h.ties.push e }

/-- Those of `l` that are not the same. -/
def TieSt.not (h : TieSt) (l : List Nat) : List Nat := l.filter fun a => h.tie a ≠ .same

/-- A comparison without signs. -/
def BinOp.compares : BinOp → Bool
  | .eq | .ne | .ltu | .leu => true
  | _ => false

/-- What `op` gives on two values, and what that needs. -/
def tieBin (t : FissionTape) (h : TieSt) (op : BinOp) (a b : Nat) : Tie × List Need :=
  if (constAt t b).any op.idRight then (h.tie a, [])
  else if (constAt t a).any op.idLeft then (h.tie b, [])
  else match h.tie a, h.tie b with
    | .same, .same => (.same, [])
    | .moves k, .same => if op = .add ∨ op = .sub then (.moves k, []) else if op.compares ∧ b < h.ties.size then (.same, [.side a (some b) k]) else (.any, [])
    | .same, .moves k => if op = .add then (.moves k, []) else if op.compares ∧ a < h.ties.size then (.same, [.side b (some a) k]) else (.any, [])
    | .moves k, .moves j => if k = j then (if op = .sub then (.same, []) else if op.compares then (.same, [.range a k, .range b k]) else (.any, [])) else (.any, [])
    | _, _ => (.any, [])

/-- A stored value: the word it moves with, and what is wrong with it. -/
def tieStore (h : TieSt) (w : MemWidth) (a : Nat) : Option Nat × List Nat :=
  match h.tie a with
  | .same => (none, [])
  | .moves k => if w = .b8 then (some k, []) else (none, [a])
  | .any => (none, [a])

/-- One operation; `ws`: the words that move. -/
def tieStep (t : FissionTape) (ws : Std.HashSet Nat) (h : TieSt) : FissionOp → TieSt
  | .load w a => h.push (if w = .b8 ∧ ws.contains a = true then .moves a else .same)
  | .bin op a b => let r := tieBin t h op a b; { h with needs := r.2 ++ h.needs }.push r.1
  | .un _ a => h.push (if h.tie a = .same then .same else .any)
  | .call i =>
    match t.calls[i]? with
    | none => h.push .same
    | some k => { h with bad := h.not (k.regs.toList ++ k.ins.toList.map fun (q : UInt64 × MemWidth × Nat) => q.2.2) ++ h.bad }.push .same
  | .accz => { h with la := [], lb := [] }.push .same
  | .acca a =>
    match h.tie a with
    | .same => h.push .same
    | .moves k => { h with la := (a, k) :: h.la, needs := .range a k :: h.needs }.push .same
    | .any => { h with bad := a :: h.bad }.push .same
  | .accb a =>
    match h.tie a with
    | .same => h.push .same
    | .moves k => { h with lb := (a, k) :: h.lb, needs := .range a k :: h.needs }.push .same
    | .any => { h with bad := a :: h.bad }.push .same
  | .acceq => if (h.la.map fun q => q.2).isPerm (h.lb.map fun q => q.2) then h.push .same else { h with bad := (h.la ++ h.lb).map (fun (q : Nat × Nat) => q.1) ++ h.bad }.push .same
  | .guard a _ =>
    match h.tie a with
    | .same => h.push .same
    | .moves k => { h with needs := .side a none k :: h.needs }.push .same
    | .any => { h with bad := a :: h.bad }.push .same
  | .store w a _ => let r := tieStore h w a; { h with marks := r.1 :: h.marks, bad := r.2 ++ h.bad }.push .same
  | .storex w a b _ => let r := tieStore h w a; { h with marks := r.1 :: h.marks, bad := r.2 ++ h.not [b] ++ h.bad }.push .same
  | .out a _ | .roload _ a _ => { h with bad := h.not [a] ++ h.bad }.push .same
  | .range a b k => { h with bad := h.not [a, b, k] ++ h.bad }.push .same
  | .loadx _ _ b => { h with bad := h.not [b] ++ h.bad }.push .same
  | .nop | .callout _ _ => h.push .same

def TieSt.start (t : FissionTape) : TieSt := { ties := t.consts.map fun _ => .same }

def tiePass (t : FissionTape) (ws : Std.HashSet Nat) : TieSt := t.ops.foldl (tieStep t ws) (.start t)

/-! ## Which words -/

/-- The words that have to be the same for the values `h.bad` to be: back through the tape. Nothing is proved of the choice, for what comes of it is checked. -/
def blamed (t : FissionTape) (h : TieSt) : List Nat :=
  let n := t.consts.size
  let S : Std.HashSet Nat × List Nat := t.ops.size.foldRev (init := (h.bad.foldl (·.insert ·) {}, [])) fun i _ S =>
    if S.1.contains (n + i) then
      let more (l : List Nat) := (l.foldl (fun s a => if h.tie a = .same then s else s.insert a) S.1, S.2)
      match t.ops[i]! with
      | .load _ a => (S.1, a :: S.2)
      | .bin _ a b => more [a, b]
      | .un _ a => more [a]
      | _ => S
    else S
  S.2

/-- Words that can be followed all together: all that are loaded, without those to blame, until there are none. -/
def movers (t : FissionTape) : Nat → Std.HashSet Nat → Std.HashSet Nat
  | 0, _ => {}
  | n + 1, ws =>
    match blamed t (tiePass t ws) with
    | [] => ws
    | l => movers t n (l.foldl (·.erase ·) ws)

/-- What a tape reads. -/
structure Footprint where
  /-- (Address, byte count) for fixed reads and bounded windows. -/
  reads : List (Nat × Nat)
  /-- Accounts with a window that cannot be represented by a compact read. -/
  whole : List Nat
  /-- The words that move. -/
  moves : List Nat
  needs : List Need
  /-- For every store, the newest first: the word that the stored value moves with. -/
  marks : List (Option Nat)
  deriving Repr, Inhabited

/-- Every window that is read through stays in its account. -/
def windowsIn (t : FissionTape) : Bool :=
  (List.range t.ops.size).all fun i => match t.ops[i]! with
    | .loadx w at' b => windowIn at' w.bytes.toNat (rangeOf t i b)
    | _ => true

/-- Maximum length of one window read on the wire (also checked by `fx_foot_new`). -/
def maxWindowSpanBytes : Nat := 4096

/-- RANGE supplies a lower displacement and the distance to the inclusive upper bound.
    The lower displacement can be negative, encoded modulo 2^64. Use the same addition as
    `atx`. Once `windowsIn` holds the interval from this first byte cannot wrap.
    Lamports are compared as one word and cannot share a read with data. -/
def windowDep (at' w : Nat) : Option (UInt64 × UInt64) → Nat ⊕ (Nat × Nat)
  | some (lo, n) =>
    let off := ((at' % 2 ^ 24).toUInt64 + lo).toNat
    let len := n.toNat + w
    if (off = 0 ∧ len ≤ 8) ∨ (8 ≤ off ∧ len ≤ maxWindowSpanBytes) then .inr (atx at' lo, len) else .inl (at' / 2 ^ 24)
  | none => .inl (at' / 2 ^ 24)

/-- Each indexed load contributes exactly one dependency, a span or its whole account. -/
def windowDeps (t : FissionTape) : List (Nat ⊕ (Nat × Nat)) :=
  (List.range t.ops.size).filterMap fun i => match t.ops[i]! with
    | .loadx w at' b => some (windowDep at' w.bytes.toNat (rangeOf t i b))
    | _ => none

/-- **What the tape reads**; `none` if a window may leave its account. -/
def footprint (t : FissionTape) : Option Footprint :=
  -- of an account: its lamports or its data, and not both
  let ws := movers t 16 (t.ops.foldl (fun s o => match o with | .load .b8 a => if a / 2 ^ 24 < 126 ∧ (a % 2 ^ 24 = 0 ∨ 8 ≤ a % 2 ^ 24) then s.insert a else s | _ => s) {})
  let h := tiePass t ws
  if windowsIn t && h.bad.isEmpty then
    let deps := windowDeps t
    let fixed := t.ops.toList.filterMap fun o => match o with
      | .load w a => if w = .b8 ∧ ws.contains a = true then none else some (a, w.bytes.toNat)
      | _ => none
    some {
      reads := fixed ++ deps.filterMap Sum.getRight?
      whole := deps.filterMap Sum.getLeft?
      moves := ws.toList
      needs := h.needs
      marks := h.marks }
  else none

/-! ## For the C interface -/

/-- What `certifyWords` says of the certificate. When it is accepted, 0 if no footprint can be given, or 1 and how many reads, accounts read as wholes, words that move, needs and
stores there are; then the reads as (address, byte count); the accounts; the words; the needs as (the word, value `y`, 0 for a range, 1 for a side of 0, 2 + `x` for one of value `x`);
and for every store of the tape, in its order, 0 or 1 + the word it moves with. -/
def footprintWords (Ps : Array Prog) (w : ByteArray) : ByteArray :=
  let ok := certifyWords Ps w
  le64 ok.toUInt64 ++ if ok = 1 then
    match parse w with
    | .ok c => match footprint c.tape with
      | some F =>
        let whole := F.whole.eraseDups
        let put (b : ByteArray) (l : List Nat) := l.foldl (fun b v => b ++ le64 v.toUInt64) b
        let b := put .empty [1, F.reads.length, whole.length, F.moves.length, F.needs.length, F.marks.length]
        let b := F.reads.foldl (fun b r => put b [r.1, r.2]) b
        let b := put (put b whole) F.moves
        let b := F.needs.foldl (fun b n => match n with
          | .range y k => put b [k, y, 0]
          | .side y none k => put b [k, y, 1]
          | .side y (some x) k => put b [k, y, 2 + x]) b
        put b (F.marks.reverse.map fun m => match m with | some k => k + 1 | none => 0)
      | none => le64 0
    | .error _ => .empty
  else .empty

end Trjitt.Decompile.FissionCert
