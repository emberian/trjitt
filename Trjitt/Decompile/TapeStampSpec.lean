-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeLower
import Trjitt.Decompile.VersionGuardMemo

/-!
# Version-stamped dominating guards for kept paths

A compiled path tree (`Plan`) typically begins with a spine of dominating checks on static account
fields (pubkeys, discriminators, mints, vaults, pool configuration) that hold across an entire
sequence of swaps on the same pool as long as the accounts' version stamps match and none of the
read 8-byte word chunks was dirtied.

This module defines:
* `wordBit` / `wordMask`: the bits of the 8-byte words of an account, numbered as in `TrjittPathStamp.dirty`
  (bit `(off / 8) % 64`).
* `pureReads` / `pureFactReads`: static read-set extraction for pure account-data and pubkey facts
  (excluding lamports, dynamic indices, rodata, calls, and env/clock/ix slots), one table over the
  nodes of the graph in order.
* `assumedCovered`, `fullDominates`, `codeOkAssuming`: the small boolean certificates checked at
  lowering time so that the untrusted prefix extractor `extractPurePrefix` is outside the TCB.
* `extractPurePrefix`: partitions the dominating `.test` spine of `Plan.tree` into stampable pure
  facts (`assumed`), their merged per-account word masks (`accts`), and the pruned `stampedTree`.

Soundness (`stampedEntry_sound`, `x64_stamped_paths_run`, `arm64_stamped_paths_run`) is proved in
`Trjitt/Decompile/TapeStamped.lean`.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert VersionGuardMemo

/-- Maximum number of distinct accounts tracked by a stamped path entry (`FX_PRE_ACCTS`). -/
def maxStampedAccts : Nat := 16

/-- The bit of the word at `off` as a host has it in `TrjittPathStamp.dirty`: bit `i % 64` for the 8 bytes at `8 * i`.
    (`EarlyKernel.chunkBit` is another numbering: it has all words from 63 on in bit 63.) -/
def wordBit (off : Nat) : UInt64 := 1 <<< (off / 8 % 64).toUInt64

/-- The bits of the words that `[off .. off + width)` touches (`fx_words` of `sim/pool_fission_proved.c`). -/
def wordMask (off : Nat) : Nat → UInt64
  | 0 => 0
  | n + 1 => wordMask off n ||| wordBit (off + n)

/-- Account `acct`'s read bits `m` are covered by some entry of `accts`. -/
def maskCovered (accts : List (Nat × UInt64)) (acct : Nat) (m : UInt64) : Bool :=
  accts.any fun q => q.1 == acct && (m &&& ~~~q.2) == 0

/-- What a value reads of the accounts: `(acct, mask)` says the pubkey of `acct` and the word chunks `mask` of its data.
    An account is there once. -/
abbrev ReadSet := List (Nat × UInt64)

def addRead (r : Nat × UInt64) : ReadSet → ReadSet
  | [] => [r]
  | q :: l => if q.1 = r.1 then (q.1, q.2 ||| r.2) :: l else q :: addRead r l

/-- Both sets as one. Where `B` adds nothing to `A`, that is `A` itself, and nothing is allocated. -/
def unionReads (A : ReadSet) : ReadSet → ReadSet
  | [] => A
  | r :: B => unionReads (if maskCovered A r.1 r.2 then A else addRead r A) B

/-- The read set of every node, by its index; `none` where a node is not pure. -/
abbrev ReadTable := Array (Option ReadSet)

/-- What value `v` reads. A value that is not in the table (yet) is not pure. -/
def valReads (nc : Nat) (R : ReadTable) (v : Nat) : Option ReadSet :=
  if v < nc then some [] else R.getD (v - nc) none

/-- What the values `l` read, and `acc`. -/
def valsReads (nc : Nat) (R : ReadTable) : List Nat → ReadSet → Option ReadSet
  | [], acc => some acc
  | x :: l, acc => match valReads nc R x with
    | some r => valsReads nc R l (unionReads acc r)
    | none => none

/-- `(acct, chunkMask)` reads of a node over the table of the nodes before it, if it depends solely on constants,
    non-lamport account-data loads (`slot < 126, off ≥ 8`), single-account pubkey loads (`slot = 126`),
    pure ALU/unary ops, and `sumeq`. -/
def ndPureReads (nc : Nat) (R : ReadTable) : Nd → Option ReadSet
  | .op (.load w a) =>
    let slot := a / 2 ^ 24
    let off := a % 2 ^ 24
    let wb := w.bytes.toNat
    if slot < 126 ∧ 8 ≤ off ∧ off + wb ≤ 2 ^ 24 then
      some [(slot, wordMask off wb)]
    else if slot = 126 ∧ off / 32 < 126 ∧ 0 < wb ∧ off / 32 = (off + wb - 1) / 32 then
      some [(off / 32, 0)]
    else
      none
  | .op (.bin _ a b) => match valReads nc R a, valReads nc R b with
    | some ra, some rb => some (unionReads ra rb)
    | _, _ => none
  | .op (.un _ a) => valReads nc R a
  | .sumeq A B => match valsReads nc R A [] with
    | some ra => valsReads nc R B ra
    | none => none
  | _ => none

/-- **The reads of all values, in one pass.** A node is made of what comes before it, so its operands are in the table when
    its turn comes; every node is looked at once, however many share it. -/
def pureReads (D : Dag) : ReadTable :=
  D.nds.foldl (fun R n => R.push (ndPureReads D.nc R n)) (Array.emptyWithCapacity D.nds.size)

/-- Collect `(acct, chunkMask)` reads for a dominating `Fact` when it is pure account-data/key. -/
def pureFactReads (nc : Nat) (R : ReadTable) : Fact → Option ReadSet
  | .cond a _ => valReads nc R a
  | .within a b c => valsReads nc R [a, b, c] []
  | .called _ | .inData _ => none

/-- Certificate check: every assumed fact is pure and every byte it reads is covered by `accts`. -/
def assumedCovered (D : Dag) (assumed : List Fact) (accts : List (Nat × UInt64)) : Bool :=
  let R := pureReads D
  assumed.all fun f =>
    match pureFactReads D.nc R f with
    | some rs => rs.all fun r => maskCovered accts r.1 r.2
    | none => false

/-- Certificate check: every reachable leaf of the full program `Q` has already proved every fact
    in `assumed`. Hence any successful run of `Q` (`r0 ≠ 0`) witnesses `∀ f ∈ assumed, f.Holds`. -/
def fullDominates (Ps : Array Prog) (Q : VerifiedProgram) (D : Dag) (C : PathCode) (assumed : List Fact) : Bool :=
  match walk Ps Q D C C.acts (Q.entryPc + 2 * C.nest) C.start [] with
  | none => false
  | some l => l.all fun e => assumed.all fun f => e.2.2.contains f

/-- Certificate check for a stamped entrypoint whose dominating pure facts `assumed` have been
    hoisted out of the native code and are guaranteed by version stamps. -/
def codeOkAssuming (Ps : Array Prog) (Q : VerifiedProgram) (D : Dag) (paths : Array Path) (C : PathCode) (assumed : List Fact) : Bool :=
  D.ok && decide (Q.version = .v0 ∧ C.nest ≤ 8 ∧ C.cw < 1024 ∧ C.tw < 1024 ∧ paths.size ≤ 1000) &&
    !Q.cfg.enableStackFrameGaps && decide (Q.cfg.stackFrameSize = 4096) && nestOk Q C.nest Q.entryPc && endsWith Q C.fail 0 &&
    C.copies.all (copyOk Ps Q C) &&
    match walk Ps Q D C C.acts (Q.entryPc + 2 * C.nest) C.start assumed with
    | none => false
    | some l => l.all (endOk D paths C)

/-! ## Untrusted prefix extractor -/

/-- Split the leading chain of dominating `.test` facts from the remainder of the tree. -/
def splitSpine : Tr → List Fact × Tr
  | .test f k => let (fs, r) := splitSpine k; (f :: fs, r)
  | t => ([], t)

/-- Merge a `(acct, mask)` list into an array of distinct `(acct, mask)` entries, refusing if
    more than `maxStampedAccts` distinct accounts would be needed. -/
def mergeAcctReads (cur : Array (Nat × UInt64)) (rs : List (Nat × UInt64)) : Option (Array (Nat × UInt64)) :=
  rs.foldlM (init := cur) fun acc (a, m) =>
    match acc.findIdx? (fun q => q.1 == a) with
    | some idx => some (acc.modify idx fun q => (q.1, q.2 ||| m))
    | none =>
      if acc.size < maxStampedAccts then some (acc.push (a, m))
      else none

/-- Hot word masks per account slot `< 126`: every word written by any path in `paths`. -/
def hotMasksOf (paths : Array Path) : Array UInt64 :=
  paths.foldl (init := Array.replicate 126 0) fun hot p =>
    p.t.ops.foldl (init := hot) fun hot o =>
      match o with
      | .store w _ at' =>
        let slot := at' / 2 ^ 24
        if slot < 126 then hot.modify slot (· ||| wordMask (at' % 2 ^ 24) w.bytes.toNat) else hot
      | .storex _ _ _ at' =>
        let slot := at' / 2 ^ 24
        if slot < 126 then hot.setIfInBounds slot 0xFFFFFFFFFFFFFFFF else hot
      | _ => hot

/-- Partition the leading dominating `.test` spine of `tree` into:
    * `assumed`: pure non-hot, non-payer-coupled facts elided from the stamped entrypoint,
    * `accts`: merged `(acct, wordMask)` pairs covering every byte read by `assumed`,
    * `stampedTree`: `tree` with `assumed` removed from its dominating spine. -/
def extractPurePrefix (D : Dag) (paths : Array Path) (tree : Tr) : List Fact × Array (Nat × UInt64) × Tr :=
  let (spine, rest) := splitSpine tree
  let hot := hotMasksOf paths
  let R := pureReads D
  let spine := spine.map fun f => (f, pureFactReads D.nc R f)
  -- Pass 1: fee payer (account 0) and any account directly tied to it in a pure spine guard.
  let payers0 : Array Bool := (Array.replicate 126 false).setIfInBounds 0 true
  let payers := spine.foldl (init := payers0) fun ps (_, rs) =>
    match rs with
    | some rs =>
      if rs.any (fun r => r.1 == 0) then
        rs.foldl (fun ps r => if r.1 < 126 then ps.setIfInBounds r.1 true else ps) ps
      else ps
    | none => ps
  -- Pass 2: greedily hoist pure, non-hot, non-payer-coupled facts up to `maxStampedAccts`.
  let (assumedRev, dynRev, accts) := spine.foldl (init := ([], [], (#[] : Array (Nat × UInt64)))) fun (ass, dyn, accts) (f, rs) =>
    match rs with
    | some rs =>
      let ok := rs.all fun (a, m) => a < 126 && !payers.getD a true && (m &&& hot.getD a 0) == 0
      if ok then
        match mergeAcctReads accts rs with
        | some accts' => (f :: ass, dyn, accts')
        | none => (ass, f :: dyn, accts)
      else (ass, f :: dyn, accts)
    | none => (ass, f :: dyn, accts)
  (assumedRev.reverse, accts, dynRev.reverse.foldr .test rest)

end Trjitt.Decompile.TapeCode
