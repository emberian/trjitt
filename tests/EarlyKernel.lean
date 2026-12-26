-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.EarlyRun
import Trjitt.Decompile.VersionGuardMemo

/-!
Random runs, and what is to become of their results, by the definitions of `EarlyRun.lean`: `Look.run`, `Stands`, `Change.on`. `tests/early_kernel.c` makes the same decisions with
`include/trjitt_early.h` and compares.

    lake env lean --run tests/EarlyKernel.lean cases.txt [runs] [seed]

A line `R start n (kind value)* read same k (balance taken stored)*` is a run on a balance: kind 0 asks whether there is `value`, 1 adds it, 2 takes it. A line `N n name* now* answer` is two tables.
A line `W n (was now)* k off* answer` is two copies of the data of an account and the words in it that have a room, at any byte offset: the first word that differs outside of these.
A line `G stamped want ver now chunks dirty same answer` asks a stamp, by `guardMemoOk` of `EarlyKernel.lean`.
-/

open Trjitt.Decompile.EarlyRun Trjitt.Decompile.PathWindow

abbrev G := StateM UInt64

def next : G UInt64 := do
  let s : UInt64 := (← get) + 0x9E3779B97F4A7C15
  set s
  let z : UInt64 := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z : UInt64 := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  return z ^^^ (z >>> 31)

def below (n : Nat) : G Nat := return (← next).toNat % n

/-- Numbers of all sizes, and those at both ends. -/
def number : G Nat := do
  match ← below 8 with
  | 0 => below 4
  | 1 => return 2 ^ 64 - 1 - (← below 4)
  | 2 => below (2 ^ 64)
  | _ => below (2 ^ (1 + (← below 40)))

def near (v : Nat) : G Nat := do
  match ← below 3 with
  | 0 => return v - (← below 3)
  | 1 => return min (2 ^ 64 - 1) (v + (← below 3))
  | _ => number

inductive Op where
  | ask (x : Nat) | add (d : Nat) | take (d : Nat)

/-- Steps of a run that has `now`. A step takes no more than there is and adds no more than fits; whether the run asked first is left to chance, as only the last question makes up for it. -/
def ops : Nat → Nat → G (List Op)
  | 0, _ => return []
  | n + 1, now => do
    match ← below 3 with
    | 0 => let x ← near now; return .ask x :: (← ops n now)
    | 1 => let d := min (← number) (2 ^ 64 - 1 - now); let l ← ops n (now + d); return if d = 0 then l else .ask (2 ^ 64 - d) :: .add d :: l
    | _ => let d := min (← near now) now; return .take d :: (← ops n (now - d))

def look : List Op → Bool → Look Unit
  | [], read => if read then .read 0 .lam fun _ => .atLeast 0 0 fun _ => .done () else .atLeast 0 0 fun _ => .done ()
  | .ask x :: l, read => .atLeast 0 x fun _ => look l read
  | .add d :: l, read => .move 0 d (look l read)
  | .take d :: l, read => .move 0 (-d) (look l read)

def bank (lam owner : Nat) : Bank := fun _ => ⟨lam.toUInt64, fun _ => owner.toUInt8, 0, fun _ => 0⟩

def run : G String := do
  let start ← number
  let l ← ops (← below 6) start
  let read := (← below 12) == 0
  let same := (← below 12) != 0
  -- The owner stands for all of the account but the balance.
  let r := (Look.read 0 (.owner 0) fun _ => look l read).run (bank start 7) fun _ => 0
  let c : Change := ⟨fun _ _ => false, fun _ => .gone⟩
  let edges := r.seen.filterMap fun a => match a with | .least _ x _ => some x.toNat | _ => none
  let mut out := s!"R {start} {l.length}"
  for o in l do out := out ++ match o with | .ask x => s!" 0 {x % 2 ^ 64}" | .add d => s!" 1 {d}" | .take d => s!" 2 {d}"
  out := out ++ s!" {read.toNat} {same.toNat} 8"
  for _ in List.range 8 do
    let b ← near (edges.getD (← below (edges.length + 1)) start)
    let b := b % 2 ^ 64
    let B := bank b (if same then 7 else 8)
    out := out ++ s!" {b} {(decide (Stands r.seen B)).toNat} {(c.on r.moved B 0).lam}"
  return out

def tables : G String := do
  let n ← below 10
  let a ← (List.range n).mapM fun _ => below 3
  let b ← a.mapM fun x => do if (← below 8) == 0 then below 3 else return x
  let diff := (List.range n).filter fun i => a[i]! != b[i]!
  let answer := match diff.filter (· ≠ 0), diff with | i :: _, _ => i | [], _ :: _ => 0 | [], [] => 2 ^ 64 - 1
  return s!"N {n}" ++ String.join ((a ++ b).map fun x => s!" {x}") ++ s!" {answer}"

def tablesOv : G String := do
  let n ← below 10
  let ov : Nat := 2 ^ 64 - 2
  let a ← (List.range n).mapM fun _ => do
    if (← below 3) == 0 then return ov else below 3
  let b ← a.mapM fun x => do if (← below 8) == 0 then below 3 else return x
  let eq ← (List.range n).mapM fun _ => do if (← below 4) == 0 then return 0 else return 1
  let ok := fun i => if a[i]! == ov then eq[i]! != 0 else a[i]! == b[i]!
  let diff := (List.range n).filter fun i => !ok i
  let answer := match diff.filter (· ≠ 0), diff with | i :: _, _ => i | [], _ :: _ => 0 | [], [] => 2 ^ 64 - 1
  return s!"O {n}" ++ String.join ((a ++ b ++ eq).map fun x => s!" {x}") ++ s!" {answer}"

def readOffsLook : List Nat → Look Unit → Look Unit
  | [], k => k
  | o :: os, k => .read 0 (.data o) fun _ => readOffsLook os k

def packWord8 (f : Nat → UInt8) (base : Nat) : UInt64 :=
  (f base).toUInt64 |||
  ((f (base + 1)).toUInt64 <<< 8) |||
  ((f (base + 2)).toUInt64 <<< 16) |||
  ((f (base + 3)).toUInt64 <<< 24) |||
  ((f (base + 4)).toUInt64 <<< 32) |||
  ((f (base + 5)).toUInt64 <<< 40) |||
  ((f (base + 6)).toUInt64 <<< 48) |||
  ((f (base + 7)).toUInt64 <<< 56)

/-- Multi-tier account validation + 64-bit chunk read/dirty/written selective merge + overflow/underflow room case. -/
def multiTier : G String := do
  let start ← number
  let l ← ops (← below 5) start
  let lamRead := (← below 10) == 0
  let dataTouched := (← below 3) != 0
  let nReads ← if dataTouched then below 4 else pure 0
  let readOffs ← (List.range nReads).mapM fun _ => do
    if (← below 8) == 0 then pure (512 + (← below 40)) else below 64
  let initBytes ← (List.range 64).mapM fun _ => do
    pure (((← below 251) + 1).toUInt8)
  let initData (o : Nat) : UInt8 := if o < 64 then initBytes[o]! else (o % 251 + 1).toUInt8
  let A : Bank := fun _ => ⟨start.toUInt64, fun _ => 7, 64, initData⟩
  let q : Look Unit :=
    .read 0 (.owner 0) fun _ =>
    .read 0 .len fun _ =>
    readOffsLook readOffs (look l lamRead)
  let r := q.run A fun _ => 0
  -- Choose written offsets (including occasional full 8-byte chunks for full_written_chunks).
  let fullChunk? ← if (← below 3) == 0 then do pure (some (← below 8)) else pure none
  let nPartial ← below 4
  let partialOffs ← (List.range nPartial).mapM fun _ => below 64
  let fullOffs := match fullChunk? with
    | some ch => (List.range 8).map fun k => ch * 8 + k
    | none => []
  let writeOffs := fullOffs ++ partialOffs
  let postBytes ← (List.range 64).mapM fun _ => do
    pure (((← below 251) + 1).toUInt8)
  let wrFn (g : Nat) (p : Place) : Bool :=
    g == 0 && match p with | .data o => writeOffs.contains o | _ => false
  let c : Change := ⟨wrFn, fun _ => ⟨0, fun _ => 7, 64, fun o => if o < 64 then postBytes[o]! else 0⟩⟩
  let imageA := c.on r.moved A 0
  -- Pick version / overlay / current bank state.
  let ov : Nat := 2 ^ 64 - 2
  let tier0 := (← below 5) == 0
  let seenVer ← if (← below 4) == 0 then pure ov else below 4
  let ovEq ← if tier0 && seenVer == ov then pure 1 else below 2
  let ver ← if tier0 && seenVer != ov then pure seenVer
            else if seenVer != ov && (← below 6) == 0 then pure seenVer
            else pure ((seenVer + 1) % 5)
  let exactSame := (seenVer == ov && ovEq != 0) || (seenVer != ov && seenVer == ver)
  let hdrSame ← if exactSame then pure true else do pure ((← below 6) != 0)
  let edges := r.seen.filterMap fun a => match a with | .least _ x _ => some x.toNat | _ => none
  let rawLam ← near (edges.getD (← below (edges.length + 1)) start)
  let curLam := if exactSame then start else rawLam % 2 ^ 64
  let nDirty ← if exactSame then pure 0 else below 4
  let dirtyOffs ← (List.range nDirty).mapM fun _ => do
    if (← below 8) == 0 then pure (512 + (← below 40)) else below 64
  let curData (o : Nat) : UInt8 :=
    if dirtyOffs.contains o then initData o ^^^ 0x5A else initData o
  let B : Bank := fun _ =>
    ⟨curLam.toUInt64, fun _ => if hdrSame then 7 else 8, if hdrSame then 64 else 96, curData⟩
  let committed := c.on r.moved B 0
  let stands := decide (Stands r.seen B)
  -- Generalized accumulator shift triple (seen_tok, post_tok, cur_tok).
  let seenTok ← number
  let postTok ← near seenTok
  let curTok ← number
  let mut out := s!"M {start} {l.length}"
  for o in l do
    out := out ++ match o with | .ask x => s!" 0 {x % 2 ^ 64}" | .add d => s!" 1 {d}" | .take d => s!" 2 {d}"
  out := out ++ s!" {lamRead.toNat} {seenVer} {ver} {ovEq} {hdrSame.toNat} {(if dataTouched then 1 else 0)}"
  out := out ++ s!" {readOffs.length}" ++ String.join (readOffs.map fun o => s!" {o}")
  out := out ++ s!" {dirtyOffs.length}" ++ String.join (dirtyOffs.map fun o => s!" {o}")
  out := out ++ s!" {writeOffs.length}" ++ String.join (writeOffs.map fun o => s!" {o}")
  let fullMask : UInt64 := match fullChunk? with | some ch => (1 : UInt64) <<< ch.toUInt64 | none => 0
  out := out ++ s!" {fullMask} {curLam} {stands.toNat} {committed.lam}"
  for ch in List.range 8 do
    out := out ++ s!" {packWord8 imageA.data (ch * 8)} {packWord8 (B 0).data (ch * 8)} {packWord8 committed.data (ch * 8)}"
  out := out ++ s!" {seenTok} {postTok % 2 ^ 64} {curTok}"
  return out

def stamps : G String := do
  let schema := (← below 3).toUInt64
  let want := (← below 3).toUInt64
  let versions : List UInt64 := [0, 4, 8, 4, 8, Trjitt.Decompile.EarlyKernel.overlay_]
  let ver := versions.getD (← below 6) 0
  let now := versions.getD (← below 6) 0
  let chunks := 1 <<< (← below 64).toUInt64 ||| 1 <<< (← below 4).toUInt64
  let dirty := 1 <<< (← below 64).toUInt64 ||| 1 <<< (← below 4).toUInt64
  let same := (← below 4) != 0
  return s!"G {schema} {want} {ver} {now} {chunks} {dirty} {same.toNat} {(Trjitt.Decompile.EarlyKernel.guardMemoOk schema want ver now chunks dirty same).toNat}"

/-- Two copies of `n` words that differ in some bytes, most of them near the words left out. -/
def rest : G String := do
  let n := 1 + (← below 12)
  let k ← below (min 4 (n + 1))
  let offs ← (List.range k).mapM fun _ => below (8 * n - 7)
  let was ← (List.range (8 * n)).mapM fun _ => return (← below 256).toUInt8
  let d ← below 3
  let ats ← (List.range d).mapM fun _ => do
    if k == 0 || (← below 3) == 0 then below (8 * n) else return min (8 * n - 1) (offs[(← below k)]! + (← below 10) - 1)
  let now := (List.range (8 * n)).map fun o => if ats.contains o then was[o]! ^^^ 0x40 else was[o]!
  let bad := (List.range (8 * n)).filter fun o => was[o]! != now[o]! && !offs.any fun w => w ≤ o && o < w + 8
  let answer := match bad with | o :: _ => o / 8 | [] => 2 ^ 64 - 1
  let words := String.join ((List.range n).map fun i => s!" {packWord8 (was[·]!) (8 * i)} {packWord8 (now[·]!) (8 * i)}")
  return s!"W {n}" ++ words ++ s!" {k}" ++ String.join (offs.map fun o => s!" {o}") ++ s!" {answer}"

def main (args : List String) : IO Unit := do
  let n := (args[1]?.bind String.toNat?).getD 20000
  let seed := ((args[2]?.bind String.toNat?).getD 1).toUInt64
  IO.FS.withFile args[0]! .write fun h => do
    let mut s := seed
    for i in List.range n do
      let gen :=
        if i % 8 == 3 then tables
        else if i % 8 == 4 then tablesOv
        else if i % 8 == 5 then multiTier
        else if i % 8 == 6 then stamps
        else if i % 8 == 7 then rest
        else run
      let (l, s') := gen.run s
      s := s'
      h.putStrLn l
