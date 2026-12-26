-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Udiv128Host
import Trjitt.Decompile.Udiv128Replay

/-!
# A cost for a host

A host that computes a division itself needs the count of instructions as well. `codeOf` writes a cost down as words: a table of terms, each made
of terms before it, and then the cost. `decode` reads it back, and nothing is handed out that does not decode to the certified cost
(`codeOf_sound`). `sim/pool_fission_exact.c` evaluates the words as `decode` and `Cost.steps` do.

A term is two words: `tag + 2^8 * n` and a constant, with tag 0 a constant, 1 the variable `n`, 2 an operation `n % 2^8` on four terms of twelve bits
each from bit 16 on (the constant is the parameter of `smear`), 3 `c * a + t` with `a` at bit 16 and `t` at bit 28.
A sum of terms is a list of `1 + 2^4 * condition + 2^16 * ka + 2^40 * kb`, each with its two sums after it, and 0 at the end. A way is 2 (return),
3 (back) or 5 (loop) with the terms for the loop's five variables from bit 4 on, or 4, a fork, as a term of a sum with sum and way for either side.
-/

namespace Trjitt.Decompile.Udiv128
open Sbpf

def Fn.code : Fn → Nat
  | .low32 => 0 | .sext32 => 1 | .smear _ => 2 | .bnot => 3 | .pop1 => 4 | .pop2 => 5 | .pop3 => 6 | .clz => 7
  | .mul => 8 | .mulhi => 9 | .divu => 10 | .or => 11 | .and => 12 | .xor => 13 | .shl => 14 | .shr => 15 | .ltu => 16 | .eqz => 17
  | .shlLo => 18 | .shlHi => 19 | .shrLo => 20 | .shrHi => 21 | .qLo => 22 | .qHi => 23 | .rLo => 24 | .rHi => 25

def Fn.ofCode (n j : Nat) : Option Fn :=
  if n = 2 then some (.smear j)
  else [Fn.low32, .sext32, .bnot, .bnot, .pop1, .pop2, .pop3, .clz, .mul, .mulhi, .divu, .or, .and, .xor, .shl, .shr, .ltu, .eqz, .shlLo, .shlHi, .shrLo, .shrHi,
    .qLo, .qHi, .rLo, .rHi][n]?

/-! ## Reading -/

def field (w : UInt64) (lo bits : Nat) : Nat := w.toNat / 2 ^ lo % 2 ^ bits

def readTerm (ts : Array T) (w c : UInt64) : Option T :=
  match field w 0 8 with
  | 0 => some (.k c)
  | 1 => some (.var (field w 8 8))
  | 2 => do some (.app (← Fn.ofCode (field w 8 8) c.toNat) (← ts[field w 16 12]?) (← ts[field w 28 12]?) (← ts[field w 40 12]?) (← ts[field w 52 12]?))
  | 3 => do some (.add c (← ts[field w 16 12]?) (← ts[field w 28 12]?))
  | _ => none

def readTerms (ws : Array UInt64) (at' : Nat) : Nat → Array T → Option (Array T)
  | 0, ts => some ts
  | n + 1, ts => (readTerm ts (ws.getD at' 9) (ws.getD (at' + 1) 0)).bind fun t => readTerms ws (at' + 2) n (ts.push t)

def readRoles (ts : Array T) (w : UInt64) : Option Roles := do
  some { u := (← ts[field w 4 12]?, ← ts[field w 16 12]?), q := (← ts[field w 28 12]?, ← ts[field w 40 12]?), lu := ← ts[field w 52 12]? }

/-- A sum, and where it ends. -/
def readBits (ts : Array T) (ws : Array UInt64) : Nat → Nat → Option (Bits × Nat)
  | 0, _ => none
  | fuel + 1, i =>
    let w := ws.getD i 9
    match field w 0 4 with
    | 0 => some (.nil, i + 1)
    | 1 => do
      let (a, i) ← readBits ts ws fuel (i + 1)
      let (b, i) ← readBits ts ws fuel i
      let (r, i) ← readBits ts ws fuel i
      some (.ite (← ts[field w 4 12]?) (field w 16 24) a (field w 40 24) b r, i)
    | _ => none

def readWay (ts : Array T) (ws : Array UInt64) : Nat → Nat → Option (Way × Nat)
  | 0, _ => none
  | fuel + 1, i =>
    let w := ws.getD i 9
    match field w 0 4 with
    | 2 => some (.done, i + 1)
    | 3 => (readRoles ts w).map fun r => (.back r, i + 1)
    | 4 => do
      let (wa, i) ← readBits ts ws fuel (i + 1)
      let (a, i) ← readWay ts ws fuel i
      let (wb, i) ← readBits ts ws fuel i
      let (b, i) ← readWay ts ws fuel i
      some (.fork (← ts[field w 4 12]?) (field w 16 24) wa a (field w 40 24) wb b, i)
    | 5 => do
      let r ← readRoles ts w
      let k := ws.getD (i + 1) 0
      let (v, i) ← readBits ts ws fuel (i + 2)
      let (b, i) ← readWay ts ws fuel i
      some (.loop r k.toNat v b, i)
    | _ => none

/-- The words are the number of terms, the terms, the constant, the sum and the way. -/
def decode (ws : Array UInt64) : Option Cost := do
  let n := (ws.getD 0 0).toNat
  let ts ← readTerms ws 1 n #[]
  let i := 1 + 2 * n
  let (w, j) ← readBits ts ws ws.size (i + 1)
  let (way, _) ← readWay ts ws ws.size j
  some { k := (ws.getD i 0).toNat, w, way }

/-! ## Writing -/

def addTerm (ts : Array T) (t : T) : Array T :=
  if ts.contains t then ts else
  match t with
  | .app _ a b c d => (addTerm (addTerm (addTerm (addTerm ts a) b) c) d).push t
  | .add _ a u => (addTerm (addTerm ts a) u).push t
  | _ => ts.push t

def addRoles (ts : Array T) (r : Roles) : Array T := [r.u.1, r.u.2, r.q.1, r.q.2, r.lu].foldl addTerm ts

def addBits (ts : Array T) : Bits → Array T
  | .nil => ts
  | .ite c _ a _ b r => addBits (addBits (addBits (addTerm ts c) a) b) r

def addWay (ts : Array T) : Way → Array T
  | .done => ts
  | .back r => addRoles ts r
  | .fork c _ wa a _ wb b => addWay (addBits (addWay (addBits (addTerm ts c) wa) a) wb) b
  | .loop r _ w b => addWay (addBits (addRoles ts r) w) b

def pack (l : List (Nat × Nat)) : UInt64 := UInt64.ofNat (l.foldl (fun n x => n + 2 ^ x.1 * x.2) 0)

def writeTerm (at' : T → Nat) (t : T) : List UInt64 :=
  match t with
  | .k c => [0, c]
  | .var i => [pack [(0, 1), (8, i)], 0]
  | .app f a b c d => [pack [(0, 2), (8, f.code), (16, at' a), (28, at' b), (40, at' c), (52, at' d)], match f with | .smear j => j.toUInt64 | _ => 0]
  | .add c a u => [pack [(0, 3), (16, at' a), (28, at' u)], c]

def writeRoles (at' : T → Nat) (tag : Nat) (r : Roles) : UInt64 :=
  pack [(0, tag), (4, at' r.u.1), (16, at' r.u.2), (28, at' r.q.1), (40, at' r.q.2), (52, at' r.lu)]

def writeBits (at' : T → Nat) : Bits → List UInt64
  | .nil => [0]
  | .ite c ka a kb b r => pack [(0, 1), (4, at' c), (16, ka), (40, kb)] :: (writeBits at' a ++ writeBits at' b ++ writeBits at' r)

def writeWay (at' : T → Nat) : Way → List UInt64
  | .done => [2]
  | .back r => [writeRoles at' 3 r]
  | .fork c ka wa a kb wb b => pack [(0, 4), (4, at' c), (16, ka), (40, kb)] :: (writeBits at' wa ++ writeWay at' a ++ writeBits at' wb ++ writeWay at' b)
  | .loop r k w b => writeRoles at' 5 r :: k.toUInt64 :: (writeBits at' w ++ writeWay at' b)

def writeCost (c : Cost) : Array UInt64 :=
  let ts := addWay (addBits #[] c.w) c.way
  let at' := fun t => ts.idxOf t
  (ts.size.toUInt64 :: ts.toList.flatMap (writeTerm at') ++ c.k.toUInt64 :: (writeBits at' c.w ++ writeWay at' c.way)).toArray

/-- A cost as words, if they say what it is. -/
def codeOf (c : Cost) : Option (Array UInt64) :=
  let ws := writeCost c
  if decode ws = some c then some ws else none

theorem codeOf_sound {c : Cost} {ws : Array UInt64} (h : codeOf c = some ws) : decode ws = some c := by
  unfold codeOf at h
  dsimp only at h
  split at h
  · rename_i hd; cases h; exact hd
  · cases h

/-! ## What a host gets -/

/-- The certificate for the function at `f` (`record`), and after it the words of its cost. -/
def intrinsicWords (p : VerifiedProgram) (f : UInt64) : ByteArray := match intrinsicAt p f.toNat with
  | some s => ((codeOf s.cost).getD #[]).foldl pushWord (record .empty (f.toNat, s))
  | none => .empty

/-- **The re-run of a certified division.** Where a tape calls it, the re-run of the call, which is what the tape means, gives the words
of quotient and remainder and takes the instructions that the decoded cost says, for every dividend and every divisor but zero. The `r0` it leaves
is not named: the tape keeps it as the call's value, and `replay_intrinsic_tape` is the statement for a host that does not compute it. -/
theorem replay_intrinsic {P : FissionCert.Prog} {c : FissionCert.CallSpec} {s : Spec} {ws : Array UInt64} (h : intrinsicAt P.p c.entry = some s) (hw : codeOf s.cost = some ws)
    (hk : s.kind = .divmod) (hr : s.regs = false) (hb : s.bound ≤ FissionCert.replayLimit) (hd : s.depth ≤ 23) {rv iv : Array UInt64}
    (hs : Site P c s.depth (rv.getD 0 0)) (hin : c.ins = #[]) (hz : nat2 (rv.getD 3 0) (rv.getD 4 0) ≠ 0) :
    ∃ cost r0 outs, decode ws = some cost ∧
      FissionCert.replay P c rv iv = some (cost.steps (operands (rv.getD 1 0) (rv.getD 2 0) (rv.getD 3 0) (rv.getD 4 0)), r0, outs) ∧ outs.size = 4 ∧
      ∀ i j, i < 4 → FissionCert.cellIdx c.outs (rv.getD 0 0 + UInt64.ofNat (8 * i)) .b8 = some j →
        some (outs.getD j 0) = (Kind.divmod.words (rv.getD 1 0) (rv.getD 2 0) (rv.getD 3 0) (rv.getD 4 0))[i]? := by
  obtain ⟨r0, outs, h1, h2⟩ := replay_divmod (iv := iv) (intrinsicAt_in h P.p.cfg.enableStackFrameGaps (rerun P c iv)) hk hr hb hd hs hin hz
  exact ⟨s.cost, r0, outs, codeOf_sound hw, h1, h2⟩

/-- **What a host may do with a certified division.** A tape calls it after the operations `pre`, and no operation after the call reads the
call's own value (`Unread`). Then the tape means the same when the call is replaced by quotient and remainder in its four cells, the count that
the decoded cost gives, and any value `x` for the callee's `r0`: for every dividend, every divisor but zero and every `x`. -/
theorem replay_intrinsic_tape {Ps : Array FissionCert.Prog} {t : FissionCert.FissionTape} {M : FissionCert.Mem} {pre post : List FissionCert.FissionOp}
    {i : Nat} {c : FissionCert.CallSpec} {P : FissionCert.Prog} {s : Spec} {ws : Array UInt64} {s0 : FissionCert.TSt}
    (hops : t.ops.toList = pre ++ FissionCert.FissionOp.call i :: post) (hci : t.calls[i]? = some c) (hder : c.derive = none) (hP : Ps[c.prog]? = some P)
    (hpre : FissionCert.trun Ps t M pre { vals := t.consts } = some s0)
    (h : intrinsicAt P.p c.entry = some s) (hw : codeOf s.cost = some ws)
    (hk : s.kind = .divmod) (hr : s.regs = false) (hb : s.bound ≤ FissionCert.replayLimit) (hd : s.depth ≤ 23)
    (hs : Site P c s.depth ((c.regs.map s0.v).getD 0 0)) (hin : c.ins = #[])
    (hz : nat2 ((c.regs.map s0.v).getD 3 0) ((c.regs.map s0.v).getD 4 0) ≠ 0)
    (hun : Unread t (t.consts.size + pre.length) post = true)
    {outs : Array UInt64} (hsz : outs.size = 4)
    (hcells : ∀ i j, i < 4 → FissionCert.cellIdx c.outs ((c.regs.map s0.v).getD 0 0 + UInt64.ofNat (8 * i)) .b8 = some j →
      some (outs.getD j 0) = (Kind.divmod.words ((c.regs.map s0.v).getD 1 0) ((c.regs.map s0.v).getD 2 0) ((c.regs.map s0.v).getD 3 0)
        ((c.regs.map s0.v).getD 4 0))[i]?)
    (x : UInt64) :
    ∃ cost, decode ws = some cost ∧
      FissionCert.evalTape Ps t M =
        (FissionCert.trun Ps t M post { s0.push x with
            outs := outs
            steps := cost.steps (operands ((c.regs.map s0.v).getD 1 0) ((c.regs.map s0.v).getD 2 0) ((c.regs.map s0.v).getD 3 0)
              ((c.regs.map s0.v).getD 4 0)) }).map
          fun u => (FissionCert.applyStores M u.stores, u.units) :=
  ⟨s.cost, codeOf_sound hw,
    replay_divmod_tape hops hci hder hP hpre (intrinsicAt_in h P.p.cfg.enableStackFrameGaps (rerun P c #[])) hk hr hb hd hs hin hz hun hsz hcells x⟩

#trjitt_verify_axioms codeOf_sound
#trjitt_verify_axioms replay_intrinsic
#trjitt_verify_axioms replay_intrinsic_tape

end Trjitt.Decompile.Udiv128
