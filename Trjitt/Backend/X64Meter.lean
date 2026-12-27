import Trjitt.Backend.MachPlan
import Trjitt.Backend.Partition
import Trjitt.Backend.Reach
import Trjitt.Backend.X64EmitOps
import Trjitt.Ir.PackedSem

/-!
# The meter's plan on x86-64

`r15` less the units the guest has left may be any constant known at each place. `phi` is that constant at a block's label. All blocks that
a branch can reach agree on it, and it is 0 at callee entries, behind calls and system calls, and at every exit. A block whose two ends differ
by its own cost needs no instruction. So blocks are the edges of a graph and places its nodes, and the blocks of a spanning tree run free
(Knuth's counter placement); the heaviest go free first.

`make` finds such a plan, and nothing is proved about it. `check` decides whether a plan is right (`X64MeterCheck`), and `checked` falls
back to a plan in which every block pays for itself and looks.
-/

namespace Trjitt.Backend.X64Emit.Meter

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend.X64EmitOps

structure At where
  phi    : Int := 0      -- `r15` less the guest's units, at the label
  charge : Int := 0      -- taken from `r15` at the head
  test   : Bool := false -- leave when the units have run out
  sure   : Nat := 0      -- a guest with fewer units than this at the label runs out in this block, and meets no fault before
  -- the certificate, for `check`
  run    : Nat := 0      -- at most so many units since the last test or the function's entry, at the label
  out    : Nat := 0      -- the same at any exit of the function; one number for the function
  leaf   : Bool := false -- no block of the function calls
  deriving Inhabited

/-- What is paid at the head beyond what the guest had used there. -/
@[inline] def At.paid (m : At) : Int := m.charge - m.phi

/-- How a block ends. -/
inductive End where
  | jump (t : Nat) | cond (t e : Nat) | call (t ret : Nat) | host (ret : Nat) | callx (ret : Nat) | exit
  deriving Inhabited

/-- The least an operation charges when it goes on. -/
def minCuOf : IrOpView → Nat
  | .macroOp _ _ ct ca .. => min (decodeMacroCuX64 ct) (decodeMacroCuX64 ca)
  | op => op.maxCu

/-- Whether an operation can end the run otherwise than for want of units. Calls and exits are asked only as the last of a block, where a guest
    without units does not get to the call. -/
def mayFault : IrOpView → Bool
  | .ldx .. | .stx .. | .stImm .. | .fastWinLoad .. | .fastWinStoreReg .. | .fastWinStoreImm .. | .empty => true
  | .alu64Imm a .. | .alu64Reg a .. | .alu32Imm a .. | .alu32Reg a .. | .fusedCmpBranch _ _ a .. => a == .div || a == .mod || a == .sdiv || a == .smod
  | .macroOp .winLoadPair64 .. | .macroOp .winStorePair64 .. | .macroOp .pubkeyEqBranch .. => true
  | _ => false

/-- The end of a block whose last operation is `op`, at `pc`. -/
def endOf (op : IrOpView) (pc endPc : Nat) : End :=
  match op with
  | .ja off => .jump (jumpTargetPc pc off)
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off => .cond (jumpTargetPc pc off) endPc
  | .fusedCmpBranch _ _ _ _ _ _ off _ _ => .cond (jumpTargetPc (pc + 1) off) endPc
  | .macroOp .pubkeyEqBranch span _ _ _ _ _ _ _ arg1 => .cond ((pc : Int) + span.toNat + (Int16.ofUInt16 arg1.toUInt16).toInt).toNat endPc
  | .callImm t => .call t.toNat endPc
  | .callSyscall _ => .host endPc
  | .callReg _ => .callx endPc
  | .exit | .empty => .exit
  | _ => .jump endPc

/-- How a block ends, and the units up to its first fault or its end, whichever is less. -/
def scan (ir : PackedIrProg) (endPc : Nat) : Nat → Nat → Nat → Option Nat → End × Nat
  | 0, _, cu, sure => (.jump endPc, sure.getD cu)
  | fuel + 1, pc, cu, sure =>
    let op := ir.getSlot pc
    let sure := if sure.isNone && mayFault op then some (cu + 1) else sure
    let cu := cu + minCuOf op
    let next := pc + op.slotSpan
    if next < endPc then scan ir endPc fuel next cu sure else (endOf op pc endPc, sure.getD cu)

def scanOf (ir : PackedIrProg) (h : X64Stream.Header) : End × Nat :=
  scan ir h.endPc.toNat (h.endPc.toNat - h.startPc.toNat + 1) h.startPc.toNat 0 none

/-! The same from the packed words: taking a slot apart allocates its operation. -/

@[inline] def loAt (ir : PackedIrProg) (pc : Nat) : UInt64 :=
  if 16 * pc + 16 ≤ ir.slots.size then FastByteSlab.baReadU64LE ir.slots (16 * pc) else 0

@[inline] def hiAt (ir : PackedIrProg) (pc : Nat) : UInt64 :=
  if 16 * pc + 16 ≤ ir.slots.size then FastByteSlab.baReadU64LE ir.slots (16 * pc + 8) else 0

/-- `endOf` the operation in the words `lo`, `hi`. -/
@[inline] def endW (lo hi : UInt64) (pc endPc : Nat) : End :=
  match IrOpView.byte0 lo with
  | 10 => .jump (jumpTargetPc pc (Int16.ofUInt16 (IrOpView.half2 lo)))
  | 11 | 12 | 13 | 14 => .cond (jumpTargetPc pc (Int16.ofUInt16 (IrOpView.half2 lo))) endPc
  | 28 => .cond (jumpTargetPc (pc + 1) (Int16.ofUInt16 (IrOpView.half2 lo))) endPc
  | 15 => .call (IrOpView.word0 hi).toNat endPc
  | 16 => .host endPc
  | 17 => .callx endPc
  | 0 | 18 => .exit
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => .jump endPc
  | _ => endOf (IrOpView.decodeSlot lo hi) pc endPc

/-- `minCuOf` of the operation whose first word is `lo`. -/
@[inline] def minCuW (lo : UInt64) : Nat :=
  match IrOpView.byte0 lo with
  | 19 => if IrOpView.byte1 lo == 0 then 1 else (IrOpView.byte1 lo).toNat
  | 28 => 2
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => 1
  | _ => min (decodeMacroCuX64 (IrOpView.byte3 lo &&& 0x0F)) (decodeMacroCuX64 (IrOpView.byte3 lo >>> 4))

/-- `slotSpan` of it. -/
@[inline] def spanW (lo : UInt64) : Nat :=
  match IrOpView.byte0 lo with
  | 6 | 28 => 2
  | 0 | 1 | 2 | 3 | 4 | 5 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => 1
  | _ => if IrOpView.byte2 lo == 0 then 1 else (IrOpView.byte2 lo).toNat

@[inline] def divides (a : AluOp) : Bool := a == .div || a == .mod || a == .sdiv || a == .smod

@[inline] def kindFaults : MacroKind → Bool
  | .winLoadPair64 | .winStorePair64 | .pubkeyEqBranch => true
  | _ => false

/-- `mayFault` of it. -/
@[inline] def faultsW (lo : UInt64) : Bool :=
  match IrOpView.byte0 lo with
  | 0 | 7 | 8 | 9 | 25 | 26 | 27 => true
  | 1 | 2 | 3 | 4 | 28 => divides (aluOpOfU8 (IrOpView.byte1 lo))
  | 5 | 6 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 => false
  | _ => kindFaults (MacroKind.ofU8 (IrOpView.byte1 lo))

/-- How the block ends. -/
def lastW (ir : PackedIrProg) (endPc : Nat) : Nat → Nat → End
  | 0, _ => .jump endPc
  | fuel + 1, pc =>
    let lo := loAt ir pc
    let next := pc + spanW lo
    if next < endPc then lastW ir endPc fuel next else endW lo (hiAt ir pc) pc endPc

/-- `scan` while no operation could fault yet. -/
def scanW (ir : PackedIrProg) (endPc : Nat) : Nat → Nat → Nat → End × Nat
  | 0, _, cu => (.jump endPc, cu)
  | fuel + 1, pc, cu =>
    let lo := loAt ir pc
    if faultsW lo then (lastW ir endPc (fuel + 1) pc, cu + 1) else
    let next := pc + spanW lo
    let cu := cu + minCuW lo
    if next < endPc then scanW ir endPc fuel next cu else (endW lo (hiAt ir pc) pc endPc, cu)

theorem slot_words (ir : PackedIrProg) (pc : Nat) : ir.getSlot pc = IrOpView.decodeSlot (loAt ir pc) (hiAt ir pc) := by
  rw [Reach.getSlot_eq_words]
  unfold loAt hiAt
  split <;> rfl

theorem endW_eq (lo hi : UInt64) (pc endPc : Nat) : endW lo hi pc endPc = endOf (IrOpView.decodeSlot lo hi) pc endPc := by
  unfold endW IrOpView.decodeSlot
  generalize IrOpView.byte0 lo = tag
  split <;> first | rfl | (split <;> first | rfl | contradiction)

theorem minCuW_eq (lo hi : UInt64) : minCuW lo = minCuOf (IrOpView.decodeSlot lo hi) := by
  unfold minCuW IrOpView.decodeSlot
  generalize IrOpView.byte0 lo = tag
  split <;> first | rfl | (split <;> first | rfl | contradiction)

theorem spanW_eq (lo hi : UInt64) : spanW lo = (IrOpView.decodeSlot lo hi).slotSpan := by
  unfold spanW IrOpView.decodeSlot
  generalize IrOpView.byte0 lo = tag
  generalize hs : (if IrOpView.byte2 lo == 0 then 1 else (IrOpView.byte2 lo).toNat) = s
  split <;> first | rfl | (split <;> first | exact hs.symm | rfl | contradiction)

theorem kindFaults_eq (k : MacroKind) (a b c d e f g : UInt8) (x y : UInt32) : kindFaults k = mayFault (.macroOp k a b c d e f g x y) := by
  cases k <;> rfl

theorem faultsW_eq (lo hi : UInt64) : faultsW lo = mayFault (IrOpView.decodeSlot lo hi) := by
  unfold faultsW IrOpView.decodeSlot
  generalize IrOpView.byte0 lo = tag
  split <;> first | rfl | (split <;> first | exact kindFaults_eq .. | rfl | contradiction)

theorem scan_faulted (ir : PackedIrProg) (endPc : Nat) : ∀ fuel pc cu v, scan ir endPc fuel pc cu (some v) = (lastW ir endPc fuel pc, v)
  | 0, _, _, _ => rfl
  | fuel + 1, pc, cu, v => by
    have e := slot_words ir pc
    unfold scan lastW
    dsimp only
    rw [endW_eq, spanW_eq _ (hiAt ir pc), ← e]
    simp only [Option.isNone, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.getD]
    split
    · exact scan_faulted ir endPc fuel _ _ v
    · rfl

theorem scan_words (ir : PackedIrProg) (endPc : Nat) : ∀ fuel pc cu, scan ir endPc fuel pc cu none = scanW ir endPc fuel pc cu
  | 0, _, _ => rfl
  | fuel + 1, pc, cu => by
    have e := slot_words ir pc
    unfold scanW
    dsimp only
    rw [faultsW_eq _ (hiAt ir pc), ← e]
    cases hf : mayFault (ir.getSlot pc)
    · unfold scan
      rw [endW_eq, spanW_eq _ (hiAt ir pc), minCuW_eq _ (hiAt ir pc), ← e]
      simp only [hf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.getD]
      split
      · exact scan_words ir endPc fuel _ _
      · rfl
    · rw [← scan_faulted ir endPc (fuel + 1) pc cu (cu + 1), ite_eq_left rfl]
      unfold scan
      simp only [hf, Option.isNone, Bool.and_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- `scanOf`, which takes only the last operation apart. -/
def scanOfW (ir : PackedIrProg) (h : X64Stream.Header) : End × Nat :=
  scanW ir h.endPc.toNat (h.endPc.toNat - h.startPc.toNat + 1) h.startPc.toNat 0

@[csimp] theorem scanOf_eq_words : @scanOf = @scanOfW := by
  funext ir h
  exact scan_words ir _ _ _ _

/-- How far apart the constants of a function may lie. -/
def room : Int := 400

/-- No path of more units than this runs without a test. -/
def bound : Nat := 1024

/-- The index of the block that starts at each slot, `hs.size` where none does. -/
def index (ir : PackedIrProg) (hs : Array X64Stream.Header) : Array Nat :=
  Nat.fold hs.size (fun i _ idx => idx.set! hs[i]!.startPc.toNat i) (Array.replicate (ir.numSlots + 1) hs.size)

/-- The block that starts at `pc`, or `n`. -/
def blockAt (idx : Array Nat) (n pc : Nat) : Nat := idx[pc]?.getD n

/-! ### A proposal

Every loop is a function of its own whose arrays are arguments: a loop with several `let mut` allocates a tuple of them at each turn. -/

namespace Plan

/-- The blocks in the order of their slots, from slot `pc` on. -/
def inOrder (idx : Array Nat) (n : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, order => order
  | k + 1, pc, order =>
    let i := idx[pc]!
    inOrder idx n k (pc + 1) (if i < n then order.push i else order)

/-- What the loops below ask about a block, each in an array of numbers: reading a header or an end counts references. -/
structure Facts where
  cost  : Array Nat
  /-- An entry of a function. -/
  entry : Array Bool
  /-- How it ends: 0 `jump`, 1 `cond`, 2 `call`, 3 `host`, 4 `callx`, 5 `exit`. -/
  kind  : Array Nat
  /-- Where control goes on inside the function, first and second; the number of blocks for none. -/
  fst   : Array Nat
  snd   : Array Nat
  /-- The callee. -/
  into  : Array Nat

def facts (hs : Array X64Stream.Header) (callee : Nat → Bool) (idx : Array Nat) (n : Nat) (ends : Array (End × Nat)) :
    Nat → Nat → Array Nat → Array Bool → Array Nat → Array Nat → Array Nat → Array Nat → Facts
  | 0, _, cost, entry, kind, fst, snd, into => ⟨cost, entry, kind, fst, snd, into⟩
  | k + 1, i, cost, entry, kind, fst, snd, into =>
    let ⟨_, startPc, _, maxCu⟩ := hs[i]!
    let cost := cost.push maxCu.toNat
    let entry := entry.push (callee startPc.toNat)
    match ends[i]!.1 with
    | .jump t => facts hs callee idx n ends k (i + 1) cost entry (kind.push 0) (fst.push (blockAt idx n t)) (snd.push n) (into.push n)
    | .cond t e => facts hs callee idx n ends k (i + 1) cost entry (kind.push 1) (fst.push (blockAt idx n t)) (snd.push (blockAt idx n e)) (into.push n)
    | .call t r => facts hs callee idx n ends k (i + 1) cost entry (kind.push 2) (fst.push (blockAt idx n r)) (snd.push n) (into.push (blockAt idx n t))
    | .host r => facts hs callee idx n ends k (i + 1) cost entry (kind.push 3) (fst.push (blockAt idx n r)) (snd.push n) (into.push n)
    | .callx r => facts hs callee idx n ends k (i + 1) cost entry (kind.push 4) (fst.push (blockAt idx n r)) (snd.push n) (into.push n)
    | .exit => facts hs callee idx n ends k (i + 1) cost entry (kind.push 5) (fst.push n) (snd.push n) (into.push n)

@[inline] def addAt (a : Array Int) (i : Nat) (c : Int) : Array Int := a.set! i (a[i]! + c)

/-- Loops, by position: which blocks a way leads back to, and at each position the change of how many loops are around it. Functions, by
    local edges. -/
def flow (n : Nat) (pos fst snd : Array Nat) : Nat → Nat → Array Bool → Array Int → Array Nat → Array Bool × Array Int × Array Nat
  | 0, _, header, depth, up => (header, depth, up)
  | k + 1, i, header, depth, up =>
    let a := fst[i]!
    let b := snd[i]!
    let here := pos[i]!
    let backA := decide (a < n) && decide (pos[a]! ≤ here)
    let backB := decide (b < n) && decide (pos[b]! ≤ here)
    let header := if backA then header.set! a true else header
    let header := if backB then header.set! b true else header
    let depth := if backA then addAt (addAt depth pos[a]! 1) (here + 1) (-1) else depth
    let depth := if backB then addAt (addAt depth pos[b]! 1) (here + 1) (-1) else depth
    let up := if a < n then Partition.link (2 * n) up i a else up
    let up := if b < n then Partition.link (2 * n) up i b else up
    flow n pos fst snd k (i + 1) header depth up

/-- Which functions call, and what all blocks of each cost, at the function's root. -/
def functions (cost kind fn : Array Nat) :
    Nat → Nat → Array Bool → Array Nat → Array Bool × Array Nat
  | 0, _, calls, size => (calls, size)
  | k + 1, i, calls, size =>
    let r := fn[i]!
    let e := kind[i]!
    functions cost kind fn k (i + 1) (if e == 2 || e == 4 then calls.set! r true else calls) (size.set! r (size[r]! + cost[i]!))

/-- Which blocks look whatever is around them: heads of loops (`test` comes with those), blocks that end in a `callx`, and entries of functions
    that call or cost more than `bound`. -/
def looksFirst (entry : Array Bool) (kind fn size : Array Nat) (calls : Array Bool) :
    Nat → Nat → Array Bool → Array Bool
  | 0, _, test => test
  | k + 1, i, test =>
    looksFirst entry kind fn size calls k (i + 1)
      (if kind[i]! == 4 || (entry[i]! && (calls[fn[i]!]! || decide (size[fn[i]!]! > bound))) then test.set! i true else test)

/-- The blocks from position `k` on, in slot order: which ones look (`test`), the units since the last look (`run`), and roughly how often
    each runs, 0 for those that look (`weight`). `est` is what the ways that lead on say about it, `dep` how many loops are around. -/
def walk (n : Nat) (cost : Array Nat) (entry : Array Bool) (kind fst snd into order pos fn size : Array Nat) (depth : Array Int) : Nat → Nat → Int → Array Bool → Array Nat → Array Nat → Array Nat → Array Bool × Array Nat × Array Nat
  | 0, _, _, test, run, _, weight => (test, run, weight)
  | m + 1, k, dep, test, run, est, weight =>
    let i := order[k]!
    let cost_ := cost[i]!
    let e := kind[i]!
    let j := into[i]!
    let own := if j < n && !test[j]! then size[fn[j]!]! else 0
    let looks := test[i]! || decide (run[i]! + cost_ + own > bound)
    let before := if looks then 0 else run[i]!
    let test := if looks then test.set! i true else test
    let after := if e == 3 then 0 else before + cost_ + own
    let dep := dep + depth[pos[i]!]!
    let f := if est[i]! < 65536 && (est[i]! == 0 || entry[i]!) then 65536 else est[i]!
    let weight := if looks then weight else weight.set! i (f <<< (3 * (min dep 4).toNat))
    let part := if e == 1 then max 1 (f / 2) else f
    let a := fst[i]!
    let b := snd[i]!
    let onA := decide (a < n) && decide (pos[a]! > pos[i]!)
    let onB := decide (b < n) && decide (pos[b]! > pos[i]!)
    let run := if onA && run[a]! < after then run.set! a after else run
    let run := if onB && run[b]! < after then run.set! b after else run
    let est := if onA then est.set! a (est[a]! + part) else est
    let est := if onB then est.set! b (est[b]! + part) else est
    walk n cost entry kind fst snd into order pos fn size depth m (k + 1) dep test run est weight

/-! The agreements are a partition of `m = 2 n + 1` nodes: `i` is the label of block `i`, `n + i` its end, and `2 n` stands for 0. `up[x]` is a
node nearer to the root, or `m` and the rank at a root. -/

def top (up : Array Nat) (m : Nat) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x =>
    let p := up[x]!
    if p < m then top up m fuel p else x

/-- `top` of `x` by the first two steps: most nodes are next to their root. -/
@[inline] def topOf (up : Array Nat) (m x : Nat) : Nat :=
  let p := up[x]!
  if p < m then (if up[p]! < m then top up m 62 p else p) else x

/-- `x` and `y` have the same constant. -/
def tie (m : Nat) (up : Array Nat) (x y : Nat) : Array Nat :=
  let a := topOf up m x
  let b := topOf up m y
  if a == b then up else
  let ra := up[a]!
  let rb := up[b]!
  if ra ≤ rb then
    let up := if ra == rb then up.set! b (rb + 1) else up
    up.set! a b
  else up.set! b a

/-- What the ways of the blocks from `i` on ask for: both ends of a way agree, and the constant is 0 at the entries, behind calls, and at exits. -/
def ties (first n : Nat) (entry : Array Bool) (kind fst snd : Array Nat) :
    Nat → Nat → Array Nat → Array Nat
  | 0, _, up => up
  | k + 1, i, up =>
    let z := 2 * n
    let m := z + 1
    let a := fst[i]!
    let b := snd[i]!
    let a := if a < n then a else z
    let b := if b < n then b else z
    let e := kind[i]!
    let up := if i == first || entry[i]! then tie m up i z else up
    let up := if e < 2 then tie m up (n + i) a else tie m up (n + i) z
    let up := if e == 0 || e == 5 then up else if e == 1 then tie m up (n + i) b else tie m up a z
    ties first n entry kind fst snd k (i + 1) up

/-- Lets every node from `x` on point to its root. -/
def straighten (m : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, up => up
  | k + 1, x, up =>
    let p := up[x]!
    if p < m then
      let r := top up m 64 p
      straighten m k (x + 1) (if r == p then up else up.set! x r)
    else straighten m k (x + 1) up

/-- The constant of `x` less that of its root. `d` has it against the next node. -/
def off (up : Array Nat) (d : Array Int) (m : Nat) : Nat → Nat → Int → Int
  | 0, _, s => s
  | fuel + 1, x, s =>
    let p := up[x]!
    if p < m then off up d m fuel p (s + d[x]!) else s

/-- `off` of `x`, likewise. -/
@[inline] def offOf (up : Array Nat) (d : Array Int) (m x : Nat) : Int :=
  let p := up[x]!
  if p < m then (if up[p]! < m then off up d m 64 x 0 else d[x]!) else 0

/-- Lets the blocks of `sorted` from `k` on run free, each unless its two ends are already known to differ otherwise or the constants around it
    would lie further apart than `room`. `lo` and `hi` are the range of a class against its root. -/
def release (cost : Array Nat) (n m : Nat) (sorted : Array Nat) :
    Nat → Nat → Array Nat → Array Int → Array Int → Array Int → Array Bool → Array Nat × Array Int × Array Bool
  | 0, _, up, d, _, _, free => (up, d, free)
  | t + 1, k, up, d, lo, hi, free =>
    let i := sorted[k]!
    let c := Int.ofNat cost[i]!
    let a := topOf up m (n + i)
    let b := topOf up m i
    let sa := offOf up d m (n + i)
    let sb := offOf up d m i
    if a == b then release cost n m sorted t (k + 1) up d lo hi (if sa - sb == c then free.set! i true else free) else
    let o := sb + c - sa
    let l := min lo[b]! (lo[a]! + o)
    let h := max hi[b]! (hi[a]! + o)
    if h - l > room then release cost n m sorted t (k + 1) up d lo hi free else
    let ra := up[a]!
    let rb := up[b]!
    let free := free.set! i true
    if ra ≤ rb then
      let up := if ra == rb then up.set! b (rb + 1) else up
      release cost n m sorted t (k + 1) (up.set! a b) (d.set! a o) (lo.set! b l) (hi.set! b h) free
    else release cost n m sorted t (k + 1) (up.set! b a) (d.set! b (-o)) (lo.set! a (l - o)) (hi.set! a (h - o)) free

/-- The `n` numbers of `xs` from `i` on go to `out`, each to the place that `at_` has for its digit, and in the order they come. -/
def scatter (weight xs : Array Nat) (base shift : Nat) : Nat → Nat → Array Nat → Array Nat → Array Nat
  | 0, _, _, out => out
  | n + 1, i, at_, out =>
    let x := xs[i]!
    let b := (weight[x]! >>> shift) % base
    let k := at_[b]!
    scatter weight xs base shift n (i + 1) (at_.set! b (k + 1)) (out.set! k x)

/-- How many of `xs` have each digit. -/
def digits (weight xs : Array Nat) (base shift : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, count => count
  | n + 1, i, count =>
    let b := (weight[xs[i]!]! >>> shift) % base
    digits weight xs base shift n (i + 1) (count.set! b (count[b]! + 1))

/-- Where the numbers of each digit below `b` begin when those of the larger digits come first. -/
def places : Nat → Nat → Array Nat → Array Nat
  | 0, _, count => count
  | b + 1, sum, count => places b (sum + count[b]!) (count.set! b sum)

/-- Sorted by the `bits`-bit digits of the weight from the last on, the largest first; those of one weight stay in order. `most` is what is left of the
    largest weight. -/
def radix (weight : Array Nat) (bits : Nat) : Nat → Nat → Nat → Array Nat → Array Nat
  | 0, _, _, xs => xs
  | fuel + 1, most, shift, xs =>
    if most == 0 then xs else
    let n := xs.size
    let base := 1 <<< bits
    radix weight bits fuel (most >>> bits) (shift + bits)
      (scatter weight xs base shift n 0 (places base 0 (digits weight xs base shift n 0 (Array.replicate base 0))) (Array.replicate n 0))

/-- The blocks, the heaviest first and those of one weight by position. Many weights are 0, and those blocks are in order already. The table of
    digits is as large as the program allows; the kernel computes the plans of small ones. -/
def heaviest (weight : Array Nat) (n : Nat) : Array Nat :=
  let some := Nat.fold n (fun i _ xs => if weight[i]! == 0 then xs else xs.push i) (Array.mkEmpty n)
  let most := weight.foldl (fun a b => if a < b then b else a) 0
  Nat.fold n (fun i _ xs => if weight[i]! == 0 then xs.push i else xs) (radix weight (if n < 512 then 4 else 11) most.log2.succ most 0 some)

/-- The plan of the blocks from `i` on. -/
def collect (cost : Array Nat) (ends : Array (End × Nat)) (n m zr : Nat) (zs : Int) (up : Array Nat) (d : Array Int)
    (free test calls : Array Bool) (run fn size : Array Nat) : Nat → Nat → Array At → Array At
  | 0, _, out => out
  | k + 1, i, out =>
    let sa := offOf up d m i
    let a := if topOf up m i == zr then sa - zs else sa
    -- a - charge + cost = the constant of the end
    let charge := if free[i]! then 0 else
      let sb := offOf up d m (n + i)
      a + Int.ofNat cost[i]! - if topOf up m (n + i) == zr then sb - zs else sb
    let f := fn[i]!
    collect cost ends n m zr zs up d free test calls run fn size k (i + 1)
      (out.push { phi := a, charge := charge, test := test[i]!, sure := ends[i]!.2, run := run[i]!, out := size[f]!, leaf := !calls[f]! })

/- The proposal has at most two nodes per block and one for zero. On inputs
   with 32-bit node numbers keep a node in one word. The low half is the
   parent plus one, or zero at a root. The high half of an edge is its signed
   displacement. A root instead holds its rank and the distances to the
   lowest and highest members of its class. Both distances are at most room.
   As for the general proposal, check decides whether to use the result. -/
namespace Forest

open Trjitt.FastByteSlab

@[inline] private def readNode (nodes : ByteArray) (x : UInt32) : UInt64 :=
  baReadU64LE nodes (8 * x.toNat)

@[inline] private def writeNode (nodes : ByteArray) (x : UInt32) (v : UInt64) : ByteArray :=
  baWriteU64LE nodes (8 * x.toNat) v

@[inline] private def pair (x : UInt32) (d : Int32) : UInt64 :=
  x.toUInt64 ||| (d.toUInt32.toUInt64 <<< 32)

@[inline] private def delta (v : UInt64) : Int32 := Int32.ofUInt32 (v >>> 32).toUInt32

@[inline] private def lower (v : UInt64) : Int32 := -Int32.ofUInt32 ((v >>> 40).toUInt32 &&& 0xfff)
@[inline] private def upper (v : UInt64) : Int32 := Int32.ofUInt32 (v >>> 52).toUInt32

@[inline] private def root (rank : UInt8) (l h : Int32) : UInt64 :=
  (rank.toUInt64 <<< 32) ||| ((-l).toUInt32.toUInt64 <<< 40) ||| (h.toUInt32.toUInt64 <<< 52)

/-- One walk returns both the representative and the displacement to it.
    Rank increases only on joining two classes of equal rank. -/
private def climb (nodes : ByteArray) (x : UInt32) (s : Int32) (left : UInt8) : UInt64 :=
  let v := readNode nodes x
  if v.toUInt32 == 0 || left == 0 then pair x s
  else climb nodes (v.toUInt32 - 1) (s + delta v) (left - 1)
termination_by left.toNat
decreasing_by
  have h : left ≠ 0 := by
    intro he
    subst left
    simp at *
  have hp : left.toNat ≠ 0 := fun h0 => h (UInt8.toNat_inj.mp h0)
  have h1 : (1 : UInt8) ≤ left := UInt8.le_iff_toNat_le.mpr (by change 1 ≤ left.toNat; omega)
  rw [UInt8.toNat_sub_of_le _ _ h1, show (1 : UInt8).toNat = 1 by rfl]
  omega

@[inline] private def find (nodes : ByteArray) (x : UInt32) : UInt64 :=
  let v := readNode nodes x
  if v.toUInt32 == 0 then x.toUInt64 else climb nodes (v.toUInt32 - 1) (delta v) 63

/-- Put the first endpoint `cost` units above the second. The zero-cost
    joins are the edge constraints. Later joins implement block release. -/
private def join (nodes : ByteArray) (x y : UInt32) (cost : Int32) : ByteArray :=
  let u := find nodes x
  let v := find nodes y
  let a := u.toUInt32
  let b := v.toUInt32
  if a == b then nodes else
  let o := delta v + cost - delta u
  let ra := readNode nodes a
  let rb := readNode nodes b
  let l := min (lower rb) (lower ra + o)
  let h := max (upper rb) (upper ra + o)
  if h - l > 400 then nodes else
  let r := (ra >>> 32).toUInt8
  let s := (rb >>> 32).toUInt8
  if r ≤ s then
    let new := root (if r == s then s+1 else s) l h
    let nodes := if new == rb then nodes else writeNode nodes b new
    writeNode nodes a (pair (b+1) o)
  else
    let new := root r (l-o) (h-o)
    let nodes := if new == ra then nodes else writeNode nodes a new
    writeNode nodes b (pair (a+1) (-o))

private def connect (first n : UInt32) (entry : Array Bool) (kind fst snd : Array Nat) :
    Nat → UInt32 → ByteArray → ByteArray
  | 0, _, nodes => nodes
  | k+1, i, nodes =>
    let z := 2*n
    let a := fst[i.toNat]!.toUInt32
    let b := snd[i.toNat]!.toUInt32
    let a := if a < n then a else z
    let b := if b < n then b else z
    let e := kind[i.toNat]!
    let nodes := if i == first || entry[i.toNat]! then join nodes i z 0 else nodes
    let nodes := join nodes (n+i) (if e < 2 then a else z) 0
    let nodes := if e == 0 || e == 5 then nodes else if e == 1 then join nodes (n+i) b 0 else join nodes a z 0
    connect first n entry kind fst snd k (i+1) nodes

private def releaseInOrder (cost : Array Nat) (n : UInt32) (sorted : Array Nat) :
    Nat → UInt32 → ByteArray → ByteArray
  | 0, _, nodes => nodes
  | k+1, j, nodes =>
    let i := sorted[j.toNat]!.toUInt32
    let c := cost[i.toNat]!.toUInt32
    -- A difference larger than the entire class width cannot fit.
    let nodes := if c > 400 then nodes else join nodes (n+i) i (Int32.ofUInt32 c)
    releaseInOrder cost n sorted k (j+1) nodes

@[inline] private def phiAt (nodes : ByteArray) (zero : UInt64) (i : UInt32) : Int :=
  let u := find nodes i
  (if u.toUInt32 == zero.toUInt32 then delta u - delta zero else delta u).toInt

private def finish (cost : Array Nat) (ends : Array (End × Nat)) (n : UInt32) (nodes : ByteArray)
    (zero : UInt64) (test calls : Array Bool) (run fn size : Array Nat) : Nat → UInt32 → Array At → Array At
  | 0, _, out => out
  | k+1, i, out =>
    let j := i.toNat
    let a := phiAt nodes zero i
    -- A successful release makes this difference zero, including for
    -- endpoints already in the same class. No separate flag is needed.
    let charge := a + Int.ofNat cost[j]! - phiAt nodes zero (n+i)
    let f := fn[j]!
    finish cost ends n nodes zero test calls run fn size k (i+1)
      (out.push { phi := a, charge, test := test[j]!, sure := ends[j]!.2, run := run[j]!, out := size[f]!, leaf := !calls[f]! })

def propose (first n : Nat) (cost : Array Nat) (entry : Array Bool) (kind fst snd sorted : Array Nat)
    (ends : Array (End × Nat)) (test calls : Array Bool) (run fn size : Array Nat) : Array At :=
  let nodes := ElfReloc.zeroByteArray (8 * (2*n+1))
  let nodes := connect first.toUInt32 n.toUInt32 entry kind fst snd n 0 nodes
  let nodes := releaseInOrder cost n.toUInt32 sorted n 0 nodes
  let zero := find nodes (2*n.toUInt32)
  finish cost ends n.toUInt32 nodes zero test calls run fn size n 0 (Array.mkEmpty n)

end Forest

@[noinline] private def flags (n : Nat) (a b : Bool) :=
  (Array.replicate n a, Array.replicate n b)

/-- Separate seed arguments keep the allocator calls distinct even when all
    three initial values agree at the call site. These arrays are mutated
    independently. Inlining would let common subexpression elimination share them. -/
@[noinline] private def scratch3 {α β γ : Type} (n : Nat) (a : α) (b : β) (c : γ) :=
  (Array.replicate n a, Array.replicate n b, Array.replicate n c)

end Plan

private def makeAt (ir : PackedIrProg) (idx : Array Nat) (hs : Array X64Stream.Header) (callee : Nat → Bool) (ends : Array (End × Nat)) : Array At :=
  open Plan in
  let n := hs.size
  let order := inOrder idx n ir.numSlots 0 (Array.mkEmpty n)
  let pos := Nat.fold n (fun k _ pos => pos.set! order[k]! k) (Array.replicate (n + 1) n)
  let ⟨cost, entry, kind, fst, snd, into⟩ := facts hs callee idx n ends n 0 (Array.mkEmpty n) (Array.mkEmpty n) (Array.mkEmpty n) (Array.mkEmpty n)
    (Array.mkEmpty n) (Array.mkEmpty n)
  let (header, calls) := flags n false false
  let (header, depth, up) := flow n pos fst snd n 0 header (Array.replicate (n + 1) 0) (Array.range n)
  let fn := Partition.flatten n 0 up
  let (calls, size) := functions cost kind fn n 0 calls (Array.replicate n 0)
  let test := looksFirst entry kind fn size calls n 0 header
  let (run, est, weight) := scratch3 n (0 : Nat) (0 : Nat) (0 : Nat)
  let (test, run, weight) := walk n cost entry kind fst snd into order pos fn size depth n 0 0 test run est weight
  let sorted := heaviest weight n
  if n < 2^31 then
    Forest.propose (blockAt idx n ir.entryPc) n cost entry kind fst snd sorted ends test calls run fn size
  else
  let free := Array.replicate n false
  let z := 2 * n
  let m := z + 1
  let up := straighten m m 0 (ties (blockAt idx n ir.entryPc) n entry kind fst snd n 0 (Array.replicate m m))
  let (d, lo, hi) := scratch3 m (0 : Int) (0 : Int) (0 : Int)
  let (up, d, free) := release cost n m sorted n 0 up d lo hi free
  collect cost ends n m (top up m 64 z) (off up d m 64 z 0) up d free test calls run fn size n 0 (Array.mkEmpty n)

/-- A proposal for the meter checker. -/
@[irreducible] def make (ir : PackedIrProg) (hs : Array X64Stream.Header) (callee : Nat → Bool)
    (ends : Array (End × Nat)) : Array At :=
  makeAt ir (index ir hs) hs callee ends

/-- No constant is further from 0 than this. -/
def reach : Nat := 2 ^ 20

/-- The largest `run` at which a way may come to block `k`. -/
def At.room (k : At) (after : Nat) : Bool := k.test || decide (after ≤ k.run)

/-- A way inside the function from block `m` to the block at `t`, where the constant is `behind` and `after` units have run since the last look. -/
@[inline] def stepOk (ms : Array At) (idx : Array Nat) (n : Nat) (m : At) (behind : Int) (t after : Nat) : Bool :=
  let j := blockAt idx n t
  if j < n then
    let k := ms[j]!
    k.phi == behind && k.out == m.out && k.leaf == m.leaf && k.room after
  else behind == 0

/-- Block `i`, which ends as `es` says, of a right plan: the constants agree on every way out of it, and `run` grows by the cost of each block without a test. -/
def blockOk (ir : PackedIrProg) (hs : Array X64Stream.Header) (callee : Nat → Bool) (ms : Array At) (idx : Array Nat) (es : End × Nat) (i : Nat) : Bool :=
  let n := hs.size
  let h := hs[i]!
  let m := ms[i]!
  let cost := h.blockMaxCu.toNat
  let behind : Int := m.phi - m.charge + cost
  let before := if m.test then 0 else m.run
  let step := stepOk ms idx n m behind
  blockAt idx n h.startPc.toNat == i && m.sure == es.2 && decide (0 < cost) && decide (before + cost ≤ bound) &&
  decide (m.phi.natAbs ≤ reach) && decide (m.charge.natAbs ≤ reach) &&
  decide (m.out ≤ 255 * ir.numSlots) &&
  (!(callee h.startPc.toNat || h.startPc.toNat == ir.entryPc) || m.phi == 0) &&
  (!callee h.startPc.toNat || m.test || (m.leaf && decide (m.out ≤ bound))) &&
  match es.1 with
  | .jump t => step t (before + cost)
  | .cond t e => step t (before + cost) && step e (before + cost)
  | .call t r =>
    let j := blockAt idx n t
    let own := if j < n && !ms[j]!.test then ms[j]!.out else 0
    !m.leaf && behind == 0 && step r (before + cost + own)
  | .callx r => !m.leaf && m.test && behind == 0 && step r (before + cost)
  | .host r => behind == 0 && step r 0
  | .exit => behind == 0 && (!m.leaf || decide (before + cost ≤ m.out))

/-- Whether the plan is right, when `ends` says how the blocks end. There is no way round without a test, and none of more than `bound` units. -/
def check (ir : PackedIrProg) (hs : Array X64Stream.Header) (callee : Nat → Bool) (ends : Array (End × Nat)) (ms : Array At) : Bool :=
  let idx := index ir hs
  ms.size == hs.size && Nat.all hs.size fun i _ => blockOk ir hs callee ms idx ends[i]! i

/-- Every block pays for itself and looks. -/
def plain (ir : PackedIrProg) (hs : Array X64Stream.Header) : Array At :=
  hs.map fun h => { charge := h.blockMaxCu.toNat, test := true, sure := (scanOf ir h).2 }

def checked (ir : PackedIrProg) (hs : Array X64Stream.Header) (callee : Nat → Bool) : Array At :=
  let ends := hs.map (scanOf ir)
  let ms := make ir hs callee ends
  if check ir hs callee ends ms then ms else plain ir hs

/-- The checker still needs the headers. Build the end facts directly in
    their own array instead of letting the in-place map first copy every header. -/
private def checkedOwned (ir : PackedIrProg) (hs : Array X64Stream.Header) (callee : Nat → Bool) : Array At :=
  let ends := hs.foldl (fun acc h => acc.push (scanOf ir h)) (Array.mkEmpty hs.size)
  let idx := index ir hs
  let ms := makeAt ir idx hs callee ends
  if ms.size == hs.size && Nat.all hs.size (fun i _ => blockOk ir hs callee ms idx ends[i]! i) then ms else plain ir hs

@[csimp] theorem checked_eq_owned : checked = checkedOwned := by
  funext ir hs callee
  unfold checked checkedOwned check make
  rw [Array.map_eq_foldl]
  rfl

#trjitt_verify_axioms checked_eq_owned

end Trjitt.Backend.X64Emit.Meter
