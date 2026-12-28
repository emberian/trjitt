import Trjitt.Backend.MachPlan
import Trjitt.Backend.Partition
import Trjitt.Backend.FlatSlab
import Trjitt.ArenaSlabs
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

/-! ### The blocks in words

`Recs` has four double words for each block, from the walk that finds the blocks: where it starts and ends, what it costs, and what `scan` finds. `Table.ends`
makes three of them, and the rest of this file reads only those: where control goes on inside the function, first and second; the callee, and how the block ends
(0 `jump`, 1 `cond`, 2 `call`, 3 `host`, 4 `callx`, 5 `exit`), with 8 if a function starts there, 16 if the program does, and 32 if the table of starts has the
block's number there; the units up to its first fault, and what it costs. Blocks are numbers below `n`, and `n` is none. -/

open SlotWord (get put jump among)
open FlatSlab (push rq)

namespace Table

/-- The number of the block that starts at `pc`, from a table that has it plus one. -/
@[inline] def look (idx : ByteArray) (n pc : UInt32) : UInt32 :=
  let v := get idx pc
  if v == 0 then n else v - 1

def starts (ir : PackedIrProg) (hs : Array X64Stream.Header) : ByteArray :=
  Nat.fold hs.size (fun i _ idx => put idx hs[i]!.startPc (i + 1).toUInt32) (ElfReloc.zeroByteArray (4 * (ir.numSlots + 1)))

/-- The tags of an operation that costs one unit and takes one slot: all but 0, 6, 19, 28 and the macros. -/
@[inline] def single (lo : UInt64) : Bool := among 0x0ff7ffbe (IrOpView.byte0 lo)

/-- Whether such an operation may fault: 7 to 9 and 25 to 27 do, and 1 to 4 where they divide. -/
@[inline] def singleFaults (lo : UInt64) : Bool :=
  let tag := IrOpView.byte0 lo
  among 0x0e000380 tag || (tag < 5 && among 0x00006208 (IrOpView.byte1 lo))

/-- Over the slots of a block from `pc` on, of which the ones before cost `cu`: the last operation in the low half, and in the high half the units up to
    the first fault or the end. `sure` is 0 while nothing could fault. -/
def scanU (ir : PackedIrProg) (endPc : UInt32) : Nat → UInt32 → UInt32 → UInt32 → UInt64
  | 0, _, cu, sure => IrOpView.packHi 0xffffffff (if sure == 0 then cu else sure)
  | fuel + 1, pc, cu, sure =>
    let lo := SlotWord.lo ir pc
    if single lo then
      let sure := if sure == 0 && singleFaults lo then cu + 1 else sure
      if pc + 1 < endPc then scanU ir endPc fuel (pc + 1) (cu + 1) sure
      else IrOpView.packHi pc (if sure == 0 then cu + 1 else sure)
    else
      let sure := if sure == 0 && faultsW lo then cu + 1 else sure
      let cu := cu + (minCuW lo).toUInt32
      let next := pc + (spanW lo).toUInt32
      if next < endPc then scanU ir endPc fuel next cu sure
      else IrOpView.packHi pc (if sure == 0 then cu else sure)

/-- `scanU` over the block of header `h`. -/
@[inline] def scanned (ir : PackedIrProg) (h : X64Stream.Header) : UInt64 := scanU ir h.endPc (h.endPc.toNat - h.startPc.toNat + 1) h.startPc 0 0

/-- Entry `q` of a table of double words. -/
@[inline] def at8 (b : ByteArray) (q : UInt32) : UInt64 := FastByteSlab.baReadU64LE b (SlotWord.off 3 q)

/-- The first three double words of the four of each block. -/
structure Recs (ir : PackedIrProg) (hs : Array X64Stream.Header) (recs : ByteArray) : Prop where
  place : ∀ i : UInt32, i.toNat < hs.size → at8 recs (4 * i) = IrOpView.packHi hs[i.toNat]!.startPc hs[i.toNat]!.endPc
  cost  : ∀ i : UInt32, i.toNat < hs.size → IrOpView.word0 (at8 recs (4 * i + 1)) = hs[i.toNat]!.blockMaxCu
  last  : ∀ i : UInt32, i.toNat < hs.size → at8 recs (4 * i + 2) = (let r := scanned ir hs[i.toNat]!; IrOpView.packHi (IrOpView.word1 r) (IrOpView.word0 r))

/-- The records of the blocks from `i` on, where no other walk has left them. -/
def recsFrom (ir : PackedIrProg) (hs : Array X64Stream.Header) : Nat → Nat → ByteArray → ByteArray
  | 0, _, b => b
  | k + 1, i, b =>
    let h := hs[i]!
    let r := scanned ir h
    recsFrom ir hs k (i + 1)
      (push (push (push (push b (IrOpView.packHi h.startPc h.endPc)) h.blockMaxCu.toUInt64) (IrOpView.packHi (IrOpView.word1 r) (IrOpView.word0 r))) 0)

def recsOf (ir : PackedIrProg) (hs : Array X64Stream.Header) : ByteArray := recsFrom ir hs hs.size 0 (ByteArray.emptyWithCapacity (32 * hs.size))

@[inline] def push2 (T : ByteArray) (a b j k : UInt32) : ByteArray := push (push T (IrOpView.packHi a b)) (IrOpView.packHi j k)

/-- Write down how a block ends, whose last operation is at `pc`. `entry` is what to say of its start. -/
@[inline] def endAt (ir : PackedIrProg) (idx T : ByteArray) (n pc endPc entry : UInt32) : ByteArray :=
  if pc == 0xffffffff then push2 T (look idx n endPc) n n entry else
  let lo := SlotWord.lo ir pc
  let tag := IrOpView.byte0 lo
  if tag - 11 < 4 then push2 T (look idx n (jump pc (IrOpView.half2 lo))) (look idx n endPc) n (1 ||| entry)
  else if tag == 10 then push2 T (look idx n (jump pc (IrOpView.half2 lo))) n n entry
  else if tag == 28 then push2 T (look idx n (jump (pc + 1) (IrOpView.half2 lo))) (look idx n endPc) n (1 ||| entry)
  else if tag == 16 then push2 T (look idx n endPc) n n (3 ||| entry)
  else if among 0x0ff803fe tag then push2 T (look idx n endPc) n n entry
  else if tag == 15 then push2 T (look idx n endPc) n (look idx n (IrOpView.word0 (hiAt ir pc.toNat))) (2 ||| entry)
  else if tag == 18 then push2 T n n n (5 ||| entry)
  else match endOf (ir.getSlot pc.toNat) pc.toNat endPc.toNat with
    | .jump t => push2 T (look idx n t.toUInt32) n n entry
    | .cond t e => push2 T (look idx n t.toUInt32) (look idx n e.toUInt32) n (1 ||| entry)
    | .call t r => push2 T (look idx n r.toUInt32) n (look idx n t.toUInt32) (2 ||| entry)
    | .host r => push2 T (look idx n r.toUInt32) n n (3 ||| entry)
    | .callx r => push2 T (look idx n r.toUInt32) n n (4 ||| entry)
    | .exit => push2 T n n n (5 ||| entry)

/-- Whether a function starts at a block, whether the program does, and whether the table of starts has it there. -/
@[inline] def startOf (entry first home : Bool) : UInt32 := (if entry then 8 else 0) ||| (if first then 16 else 0) ||| (if home then 32 else 0)

/-- The three double words of the blocks from `i` on. Nothing when a block is out of the range of the words. -/
@[specialize callee] def ends (ir : PackedIrProg) (recs : ByteArray) (callee : Nat → Bool) (idx : ByteArray) (n entryPc : UInt32) : Nat → UInt32 → ByteArray → ByteArray
  | 0, _, T => T
  | k + 1, i, T =>
    let r := at8 recs (4 * i)
    let s := IrOpView.word0 r
    let e := IrOpView.word1 r
    if s < 0x800000 && e < 0x800000 then
      let l := at8 recs (4 * i + 2)
      ends ir recs callee idx n entryPc k (i + 1)
        (push (endAt ir idx T n (IrOpView.word1 l) e (startOf (callee s.toNat) (s == entryPc) (look idx n s == i))) (IrOpView.packHi (IrOpView.word0 l) (IrOpView.word0 (at8 recs (4 * i + 1)))))
    else .empty

/-- Where control goes on. -/
@[inline] def ways (T : ByteArray) (i : UInt32) : UInt64 := at8 T (3 * i)
/-- The callee, and how the block ends and starts. -/
@[inline] def how (T : ByteArray) (i : UInt32) : UInt64 := at8 T (3 * i + 1)
/-- The units up to the first fault, and all. -/
@[inline] def units (T : ByteArray) (i : UInt32) : UInt64 := at8 T (3 * i + 2)
@[inline] def cost (T : ByteArray) (i : UInt32) : UInt32 := IrOpView.word1 (units T i)
@[inline] def sure (T : ByteArray) (i : UInt32) : UInt32 := IrOpView.word0 (units T i)

end Table

/-! ### A proposal

Every table is an argument of its own: a loop with several `let mut` allocates a tuple of them at each turn. -/

namespace Plan

open Table Partition

/-- The blocks in the order of their slots, from slot `pc` on, and the place of each. `k` is how many there were. -/
def inOrder (idx : ByteArray) : Nat → UInt32 → UInt32 → ByteArray → ByteArray → ByteArray × ByteArray
  | 0, _, _, order, pos => (order, pos)
  | m + 1, pc, k, order, pos =>
    let v := get idx pc
    if v == 0 then inOrder idx m (pc + 1) k order pos
    else inOrder idx m (pc + 1) (k + 1) (put order k (v - 1)) (put pos (v - 1) k)

/-- Whether the blocks from `i` on are in the order of their slots. They are when nothing asked for another order. -/
def ascending (recs : ByteArray) : Nat → UInt32 → UInt32 → Bool
  | 0, _, _ => true
  | k + 1, i, last =>
    let pc := IrOpView.word0 (at8 recs (4 * i))
    if last ≤ pc then ascending recs k (i + 1) (pc + 1) else false

@[inline] def add (t : ByteArray) (i d : UInt32) : ByteArray := put t i (get t i + d)

/-- Over the ways of the blocks from `i` on. By position: which blocks a way leads back to, and the change of how many loops are around. Functions (`up`), by
    local ways. And the places that have one constant (`one`, 0 for zero and `i + 1` for the label of block `i`): where a block ends the constant is that of the
    label it runs into, both ways of a branch agree, and it is 0 at the entries, behind calls, and at exits. -/
@[specialize pos] def flow (n : UInt32) (fuel : Nat) (pos : UInt32 → UInt32) (T : ByteArray) : Nat → UInt32 → ByteArray → ByteArray → ByteArray → ByteArray →
    (ByteArray × ByteArray) × (ByteArray × ByteArray)
  | 0, _, test, depth, up, one => ((test, depth), (up, one))
  | k + 1, i, test, depth, up, one =>
    let w := ways T i
    let a := IrOpView.word0 w
    let b := IrOpView.word1 w
    let h := IrOpView.word1 (how T i)
    let e := h &&& 7
    let one := if h &&& 24 != 0 then linkU fuel one 0 (i + 1) else one
    let here := pos i
    let backA := a < n && pos a ≤ here
    let test := if backA then test.set! a.toNat 1 else test
    let depth := if backA then add (add depth (pos a) 1) (here + 1) 0xffffffff else depth
    let up := if a < n then linkU fuel up i a else up
    let one := if e - 1 < 4 then linkU fuel one (if a < n then a + 1 else 0) (if e == 1 && b < n then b + 1 else 0) else one
    if b < n then
      let backB := pos b ≤ here
      let test := if backB then test.set! b.toNat 1 else test
      let depth := if backB then add (add depth (pos b) 1) (here + 1) 0xffffffff else depth
      flow n fuel pos T k (i + 1) test depth (linkU fuel up i b) one
    else flow n fuel pos T k (i + 1) test depth up one

/-- At the root of each function whether it calls, and what all its blocks cost. Which blocks look whatever is around them comes with it, but for one case:
    heads of loops (from `flow`) and blocks that end in a `callx`. `fn` has the root for each block. -/
def functions (T fn : ByteArray) : Nat → UInt32 → ByteArray → ByteArray → ByteArray → (ByteArray × ByteArray) × ByteArray
  | 0, _, test, calls, size => ((test, calls), size)
  | k + 1, i, test, calls, size =>
    let r := get fn i
    let e := IrOpView.word1 (how T i) &&& 7
    let size := add size r (cost T i)
    if e == 2 then functions T fn k (i + 1) test (calls.set! r.toNat 1) size
    else if e == 4 then functions T fn k (i + 1) (test.set! i.toNat 1) (calls.set! r.toNat 1) size
    else functions T fn k (i + 1) test calls size

@[inline] def get64 (b : ByteArray) (i : UInt32) : UInt64 := FastByteSlab.baReadU64LE b (SlotWord.off 3 i)
@[inline] def put64 (b : ByteArray) (i : UInt32) (v : UInt64) : ByteArray := FastByteSlab.baWriteU64LE b (SlotWord.off 3 i) v

/-- A block looks. -/
abbrev looks : UInt32 := 0x80000000

/-- The blocks from position `k` on, in slot order: which ones look, the units since the last look (`run`, with `looks` for the ones that do), and how
    often each runs (`level`), 0 for those that look. Four levels are twice as often, and a loop is worth twelve. In front of its turn a block has there what the
    ways that lead on say about it. `dep` is how many loops are around. The entry of a function
    that calls or costs more than `bound` looks. -/
@[specialize pos order] def walk (n : UInt32) (pos order : UInt32 → UInt32) (T fn calls size depth : ByteArray) : Nat → UInt32 → UInt32 → ByteArray → ByteArray → ByteArray →
    ByteArray × ByteArray
  | 0, _, _, _, run, level => (run, level)
  | m + 1, k, dep, test, run, level =>
    let i := order k
    let c := cost T i
    let w := ways T i
    let a := IrOpView.word0 w
    let b := IrOpView.word1 w
    let h := how T i
    let j := IrOpView.word0 h
    let entry := IrOpView.word1 h &&& 8 != 0
    let e := IrOpView.word1 h &&& 7
    let own := if j < n then (if test.get! j.toNat == 0 && !heavy j then get size (get fn j) else 0) else 0
    let r := get run i
    let look := test.get! i.toNat != 0 || (entry && heavy i) || r + c + own > 1024
    let after := if e == 3 then 0 else (if look then 0 else r) + c + own
    let test := if look then test.set! i.toNat 1 else test
    let run := if look then put run i (r ||| looks) else run
    let dep := dep + get depth k
    let x := level.get! i.toNat
    let f := if x < 40 && (x == 0 || entry) then 40 else x
    let level := level.set! i.toNat (if look then 0 else most127 (f + 12 * (if dep < 4 then dep.toUInt8 else 4)))
    let onA := a < n && pos a > k
    let part := if e == 1 then (if f < 5 then 1 else f - 4) else f
    let run := if onA && get run a < after then put run a after else run
    let level := if onA then come level a part else level
    if b < n && pos b > k then
      walk n pos order T fn calls size depth m (k + 1) dep test (if get run b < after then put run b after else run) (come level b part)
    else walk n pos order T fn calls size depth m (k + 1) dep test run level
where
  /-- The function of block `j` calls, or costs more than `bound`. -/
  @[inline] heavy (j : UInt32) : Bool := let f := get fn j; calls.get! f.toNat != 0 || get size f > 1024
  @[inline] most127 (x : UInt8) : UInt8 := if x < 128 then x else 127
  /-- Another way comes to block `j`, as often as `f` says. -/
  @[inline] come (level : ByteArray) (j : UInt32) (f : UInt8) : ByteArray :=
    let x := level.get! j.toNat
    if x < f then level.set! j.toNat f else if x == f then level.set! j.toNat (most127 (f + 4)) else level

/-- How many of the blocks from `i` on have each level. -/
def counts (level : ByteArray) : Nat → UInt32 → ByteArray → ByteArray
  | 0, _, count => count
  | k + 1, i, count => counts level k (i + 1) (add count (level.get! i.toNat).toUInt32 1)

/-- Where the blocks of each level from `b` down begin when those of the higher levels come first. -/
def places : Nat → UInt32 → ByteArray → ByteArray
  | 0, _, count => count
  | b + 1, sum, count => places b (sum + get count b.toUInt32) (put count b.toUInt32 sum)

/-- The blocks from `i` on go to `out`, each to the next place of its level. -/
def scatter (level : ByteArray) : Nat → UInt32 → ByteArray → ByteArray → ByteArray
  | 0, _, _, out => out
  | k + 1, i, at_, out =>
    let b := (level.get! i.toNat).toUInt32
    let p := get at_ b
    scatter level k (i + 1) (put at_ b (p + 1)) (put out p i)

/-- Of the blocks from `i` on that come behind block `i0` of level `l0`, the first one: the highest level, then the lowest number. `b` is the first so far. -/
def next (level : ByteArray) (l0 : UInt8) (i0 : UInt32) : Nat → UInt32 → UInt32 → UInt32
  | 0, _, b => b
  | k + 1, i, b =>
    let x := level.get! i.toNat
    next level l0 i0 k (i + 1) (if (x < l0 || (x == l0 && i0 < i)) && (b == 0xffffffff || level.get! b.toNat < x) then i else b)

/-- The blocks behind block `i0` of level `l0` go to `out` from place `j` on, one after the other. -/
def picked (level : ByteArray) (n : Nat) : Nat → UInt8 → UInt32 → UInt32 → ByteArray → ByteArray
  | 0, _, _, _, out => out
  | k + 1, l0, i0, j, out =>
    let b := next level l0 i0 n 0 0xffffffff
    picked level n k (level.get! b.toNat) b (j + 1) (put out j b)

/-- The blocks, those that run most often first, and those of one level by number. A few blocks are picked one by one: the kernel computes the plans of
    small programs, and the table of levels is large for it. -/
def heaviest (level : ByteArray) (n : Nat) : ByteArray :=
  if n < 16 then picked level n n 128 0 0 (ElfReloc.zeroByteArray (4 * n))
  else scatter level n 0 (places 128 0 (counts level n 0 (ElfReloc.zeroByteArray 512))) (ElfReloc.zeroByteArray (4 * n))


/- A forest over the places that have one constant each, 0 for zero. A node is one word. The low half is the parent plus one, or zero at a root. The high half
   of an edge is its signed displacement. A root instead holds its rank and the distances to the lowest and highest members of its class. Both distances are
   at most `room`. -/
namespace Forest

open Trjitt.FastByteSlab

@[inline] private def pair (x : UInt32) (d : Int32) : UInt64 :=
  x.toUInt64 ||| (d.toUInt32.toUInt64 <<< 32)

@[inline] private def delta (v : UInt64) : Int32 := Int32.ofUInt32 (v >>> 32).toUInt32

@[inline] private def lower (v : UInt64) : Int32 := -Int32.ofUInt32 ((v >>> 40).toUInt32 &&& 0xfff)
@[inline] private def upper (v : UInt64) : Int32 := Int32.ofUInt32 (v >>> 52).toUInt32

@[inline] private def root (rank : UInt8) (l h : Int32) : UInt64 :=
  (rank.toUInt64 <<< 32) ||| ((-l).toUInt32.toUInt64 <<< 40) ||| (h.toUInt32.toUInt64 <<< 52)

/-- One walk returns both the representative and the displacement to it.
    Rank increases only on joining two classes of equal rank. -/
private def climb (nodes : ByteArray) : Nat → UInt32 → Int32 → UInt64
  | 0, x, s => pair x s
  | left + 1, x, s =>
    let v := get64 nodes x
    if v.toUInt32 == 0 then pair x s else climb nodes left (v.toUInt32 - 1) (s + delta v)

@[inline] private def find (nodes : ByteArray) (x : UInt32) : UInt64 :=
  let v := get64 nodes x
  if v.toUInt32 == 0 then x.toUInt64 else climb nodes 63 (v.toUInt32 - 1) (delta v)

/-- Lets the blocks of `sorted` from the `j`-th on run free, each unless the constants at its two ends are already known to differ otherwise or the constants
    around it would lie further apart than `room`. -/
private def release (T one : ByteArray) (n : UInt32) (sorted : ByteArray) : Nat → UInt32 → ByteArray → ByteArray
  | 0, _, nodes => nodes
  | k + 1, j, nodes =>
    let i := get sorted j
    let c := cost T i
    -- a difference larger than the entire class width cannot fit
    if c > 400 then release T one n sorted k (j + 1) nodes else
    let a := IrOpView.word0 (ways T i)
    let x := if IrOpView.word1 (how T i) &&& 7 < 2 && a < n then get one (a + 1) else 0
    let y := get one (i + 1)
    if x == y then release T one n sorted k (j + 1) nodes else
    let u := find nodes x
    let v := find nodes y
    let a := u.toUInt32
    let b := v.toUInt32
    if a == b then release T one n sorted k (j + 1) nodes else
    let o := delta v + Int32.ofUInt32 c - delta u
    let ra := get64 nodes a
    let rb := get64 nodes b
    let l := min (lower rb) (lower ra + o)
    let h := max (upper rb) (upper ra + o)
    if h - l > 400 then release T one n sorted k (j + 1) nodes else
    let r := (ra >>> 32).toUInt8
    let s := (rb >>> 32).toUInt8
    if r ≤ s then
      let new := root (if r == s then s + 1 else s) l h
      let nodes := if new == rb then nodes else put64 nodes b new
      release T one n sorted k (j + 1) (put64 nodes a (pair (b + 1) o))
    else
      let new := root r (l - o) (h - o)
      let nodes := if new == ra then nodes else put64 nodes a new
      release T one n sorted k (j + 1) (put64 nodes b (pair (a + 1) (-o)))

/-- The constant at the label of each block from `i` on: 0 at the entries. In a class without an entry any one may be 0; there it is
    that of the root. -/
private def constants (nodes : ByteArray) (zero : UInt64) : Nat → UInt32 → ByteArray → ByteArray → ByteArray
  | 0, _, _, phi => phi
  | k + 1, i, one, phi =>
    let u := find nodes (get one (i + 1))
    let d := if u.toUInt32 == zero.toUInt32 then delta u - delta zero else delta u
    constants nodes zero k (i + 1) one (put phi i d.toUInt32)

def propose (T one sorted : ByteArray) (n : UInt32) : ByteArray :=
  let m := n.toNat
  let nodes := release T one n sorted m 0 (ElfReloc.zeroByteArray (8 * (m + 1)))
  constants nodes (find nodes 0) m 0 one (ElfReloc.zeroByteArray (4 * m))

end Forest

/-- Tables of `a`, `b` and `c` bytes. The loops change them one by one, so no two may be one array, and a call of its own keeps the compiler from
    finding that they are equal. -/
@[noinline] def scratch (a b c : Nat) : (ByteArray × ByteArray) × ByteArray :=
  ((ElfReloc.zeroByteArray a, ElfReloc.zeroByteArray b), ElfReloc.zeroByteArray c)

/-- What the proposal leaves of each block: the constant at its label, the units since the last look (`run`, with `looks` where the block looks), and its
    function. And at the root of each function whether it calls, and what its blocks cost. -/
structure Tables where
  phi   : ByteArray
  run   : ByteArray
  fn    : ByteArray
  size  : ByteArray
  calls : ByteArray

/-- With the blocks at the places `pos`, which hold the blocks `order`. -/
@[specialize pos order] def tables (T : ByteArray) (n : UInt32) (pos order : UInt32 → UInt32) : Tables :=
  let m := n.toNat
  let ((test, calls), up) := scratch m m (4 * m)
  let ((run, depth), one) := scratch (4 * m) (4 * m + 4) (4 * m + 4)
  let ((test, depth), (up, one)) := flow n (2 * m) pos T m 0 test depth (singles m 0 up) (singles (m + 1) 0 one)
  let fn := flattenU m 0 up
  let one := flattenU (m + 1) 0 one
  let ((test, calls), size) := functions T fn m 0 test calls (ElfReloc.zeroByteArray (4 * m))
  let (run, level) := walk n pos order T fn calls size depth m 0 0 test run (ElfReloc.zeroByteArray m)
  ⟨Forest.propose T one (heaviest level m) n, run, fn, size, calls⟩

/-- Use the identity positions for ordered records. Keep the two specializations outside the loop over ends. -/
def tablesFor (ir : PackedIrProg) (idx T : ByteArray) (n : UInt32) (ordered : Bool) : Tables :=
  let m := n.toNat
  if ordered then tables T n (fun i => i) (fun k => k)
  else
    let ((order, pos), _) := scratch (4 * m) (4 * m + 4) 0
    let (order, pos) := inOrder idx ir.numSlots 0 0 order pos
    tables T n (get pos) (get order)

/-- The tables, whatever order the blocks are in. -/
def tablesOf (ir : PackedIrProg) (recs idx T : ByteArray) (n : UInt32) : Tables :=
  let m := n.toNat
  tablesFor ir idx T n (ascending recs m 0 0)

end Plan

/-! ### The proposal, checked block by block -/

open Table Plan

/-- A constant near 0. -/
@[inline] def near (x : UInt32) : Bool := x + 0x40000 ≤ 0x80000

/-- Whether the way to block `j` is right: there the constant is `behind`, it is the same function, and the block looks or `after` units may have run. -/
@[inline] def wayOk (P : Tables) (n behind f after j : UInt32) : Bool :=
  if j < n then
    if get P.phi j == behind then
      if get P.fn j == f then after ≤ get P.run j else false
    else false
  else behind == 0

/-- The constant where block `i` ends. -/
@[inline] def behindOf (T : ByteArray) (P : Tables) (n i : UInt32) : UInt32 :=
  let a := IrOpView.word0 (ways T i)
  if IrOpView.word1 (how T i) &&& 7 < 2 && a < n then get P.phi a else 0

/-- What block `i` does in the plan. -/
@[inline] def planned (T : ByteArray) (P : Tables) (n i : UInt32) : At :=
  let phi := (Int32.ofUInt32 (get P.phi i)).toInt
  let f := (get P.fn i)
  { phi, charge := (Int32.ofUInt32 (get P.phi i - behindOf T P n i + cost T i)).toInt, test := looks ≤ get P.run i, sure := (sure T i).toNat,
    run := (get P.run i &&& 0x7fffffff).toNat, out := (get P.size f).toNat, leaf := P.calls.get! f.toNat == 0 }

/-- What the function that starts at block `j` adds to the units since the last look. -/
@[inline] def ownOf (P : Tables) (n j : UInt32) : UInt32 := if j < n then (if looks ≤ get P.run j then 0 else get P.size (get P.fn j)) else 0

/-- Whether that is right, for a block that costs `c` and ends with the constant `behind` in the way `e`. `before` units may have run since the last look when it
    is over, its function costs `all`, and `cap` is more than any function may cost. -/
@[inline] def rightW (P : Tables) (n cap c behind a b j e phi r f all before : UInt32) (calls home entry first : Bool) : Bool :=
  if !home || c == 0 || c > 1024 || before > 1024 then false else
  if !near phi || !near behind || all > cap then false else
  if (entry || first) && phi != 0 then false else
  if entry && r < looks && (calls || all > 1024) then false else
  if e == 0 then wayOk P n behind f before a
  else if e == 1 then
    if wayOk P n behind f before a then wayOk P n behind f before b else false
  else if e == 5 then calls || before ≤ all
  else if e == 3 then wayOk P n 0 f 0 a
  else if !calls then false
  else if e == 4 then if looks ≤ r then wayOk P n 0 f before a else false
  else if e == 2 then
    if ownOf P n j ≤ cap then wayOk P n 0 f (before + ownOf P n j) a else false
  else false

/-- Whether what block `i` does is right. -/
@[inline] def rightAt (T : ByteArray) (P : Tables) (n cap i : UInt32) : Bool :=
  let h := how T i
  let w := ways T i
  let r := get P.run i
  let f := get P.fn i
  let c := cost T i
  rightW P n cap c (behindOf T P n i) (IrOpView.word0 w) (IrOpView.word1 w) (IrOpView.word0 h) (IrOpView.word1 h &&& 7) (get P.phi i) r f
    (get P.size f) ((if looks ≤ r then 0 else r) + c) (P.calls.get! f.toNat != 0) (IrOpView.word1 h &&& 32 != 0) (IrOpView.word1 h &&& 8 != 0) (IrOpView.word1 h &&& 16 != 0)

/-- The plan of the blocks from `i` on behind `out`, or nothing as soon as a block is not right. -/
def finish (T : ByteArray) (P : Tables) (n cap : UInt32) : Nat → UInt32 → Array At → Array At
  | 0, _, out => out
  | k + 1, i, out =>
    if rightAt T P n cap i then finish T P n cap k (i + 1) (out.push (planned T P n i)) else #[]

/-- A right plan for the blocks of `recs`, or none. -/
@[specialize callee] def proposed (ir : PackedIrProg) (hs : Array X64Stream.Header) (recs : ByteArray) (callee : Nat → Bool) : Array At :=
  if hs.size == 0 || ir.numSlots ≥ 0x800000 || hs.size ≥ 0x800000 || ir.slots.size % 16 != 0 then #[] else
  let m := hs.size
  let n := m.toUInt32
  let idx := Table.starts ir hs
  let T := Table.ends ir recs callee idx n ir.entryPc.toUInt32 m 0 (ByteArray.emptyWithCapacity (24 * m))
  if T.size == 0 then #[] else
  let P := Plan.tablesOf ir recs idx T n
  finish T P n (255 * ir.numSlots).toUInt32 m 0 (Array.mkEmpty m)

/-! ### Reusing the words of the check

The specification reads the tables in both `rightAt` and `planned`. Keep the
three words and the function and potential fields across the decision.
Only a successful check builds an `At`. -/

private def finishRows (T : ByteArray) (P : Tables) (n cap : UInt32) : Nat → UInt32 → Array At → Array At
  | 0, _, out => out
  | k + 1, i, out =>
    let h := how T i
    let w := ways T i
    let u := units T i
    let a := IrOpView.word0 w
    let flags := IrOpView.word1 h
    let e := flags &&& 7
    let phi := get P.phi i
    let r := get P.run i
    let f := get P.fn i
    let size := get P.size f
    let calls := P.calls.get! f.toNat
    let c := IrOpView.word1 u
    let behind := if e < 2 && a < n then get P.phi a else 0
    if rightW P n cap c behind a (IrOpView.word1 w) (IrOpView.word0 h) e phi r f size
        ((if looks ≤ r then 0 else r) + c) (calls != 0) (flags &&& 32 != 0) (flags &&& 8 != 0) (flags &&& 16 != 0) then
      let m : At := {
        phi := (Int32.ofUInt32 phi).toInt, charge := (Int32.ofUInt32 (phi - behind + c)).toInt,
        test := looks ≤ r, sure := (IrOpView.word0 u).toNat, run := (r &&& 0x7fffffff).toNat,
        out := size.toNat, leaf := calls == 0 }
      finishRows T P n cap k (i + 1) (out.push m)
    else #[]

private theorem finishRows_eq (T : ByteArray) (P : Tables) (n cap : UInt32) :
    ∀ k i out, finishRows T P n cap k i out = finish T P n cap k i out
  | 0, _, _ => rfl
  | k + 1, i, out => by
    rw [finishRows, finish]
    dsimp only
    rw [finishRows_eq T P n cap k]
    rfl

/-- Complete the proposal once the table of ends and its order are known.
    The empty table includes the failure case of an out-of-range record. -/
private def complete (ir : PackedIrProg) (idx : ByteArray) (n : UInt32) (T : ByteArray) (ordered : Bool) : Array At :=
  if T.size == 0 then #[] else
  let P := Plan.tablesFor ir idx T n ordered
  finishRows T P n (255 * ir.numSlots).toUInt32 n.toNat 0 (Array.mkEmpty n.toNat)

/-- The start word read to make each end also determines whether the
    blocks are in order. Keep one bit for the prefix, so the same loop
    handles both orders and every prefix still checks the record bounds. -/
@[specialize callee] private def gather (ir : PackedIrProg) (recs : ByteArray) (callee : Nat → Bool)
    (idx : ByteArray) (n entryPc : UInt32) : Nat → UInt32 → UInt32 → Bool → ByteArray → Array At
  | 0, _, _, ordered, T => complete ir idx n T ordered
  | k + 1, i, last, ordered, T =>
    let r := at8 recs (4 * i)
    let s := IrOpView.word0 r
    let e := IrOpView.word1 r
    let ordered := ordered && decide (last ≤ s)
    if s < 0x800000 && e < 0x800000 then
      let l := at8 recs (4 * i + 2)
      let head := startOf (callee s.toNat) (s == entryPc) (look idx n s == i)
      let T := push (endAt ir idx T n (IrOpView.word1 l) e head)
        (IrOpView.packHi (IrOpView.word0 l) (IrOpView.word0 (at8 recs (4 * i + 1))))
      gather ir recs callee idx n entryPc k (i + 1) (s + 1) ordered T
    else #[]

private theorem gather_eq (ir : PackedIrProg) (recs : ByteArray) (callee : Nat → Bool) (idx : ByteArray) (n entryPc : UInt32) :
    ∀ k i last ordered T, gather ir recs callee idx n entryPc k i last ordered T =
      complete ir idx n (ends ir recs callee idx n entryPc k i T) (ordered && ascending recs k i last)
  | 0, _, _, _, _ => by rw [gather, ends, ascending, Bool.and_true]
  | k + 1, i, last, ordered, T => by
    rw [gather, ends, ascending]
    dsimp only
    split
    · rw [gather_eq ir recs callee idx n entryPc k]
      split <;> simp [*]
    · rfl

@[specialize callee] private def proposedRows (ir : PackedIrProg) (hs : Array X64Stream.Header)
    (recs : ByteArray) (callee : Nat → Bool) : Array At :=
  if hs.size == 0 || ir.numSlots ≥ 0x800000 || hs.size ≥ 0x800000 || ir.slots.size % 16 != 0 then #[] else
  gather ir recs callee (Table.starts ir hs) hs.size.toUInt32 ir.entryPc.toUInt32 hs.size 0 0 true (ByteArray.emptyWithCapacity (24 * hs.size))

@[csimp] theorem proposed_eq_rows : @proposed = @proposedRows := by
  funext ir hs recs callee
  unfold proposed proposedRows
  split
  · rfl
  · rename_i h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at h
    have hn : hs.size.toUInt32.toNat = hs.size := Nat.mod_eq_of_lt (by omega)
    rw [gather_eq, Bool.true_and]
    unfold complete Plan.tablesOf
    dsimp only
    rw [finishRows_eq, hn]

#trjitt_verify_axioms proposed_eq_rows

/-- A proposal for the meter checker. -/
@[irreducible] def make (ir : PackedIrProg) (hs : Array X64Stream.Header) (callee : Nat → Bool) (_ends : Array (End × Nat)) : Array At :=
  proposed ir hs (Table.recsOf ir hs) callee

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

/-! ### The records -/

theorem at8_eq (b : ByteArray) (q : UInt32) : at8 b q = rq b q.toNat := by
  unfold at8 rq; rw [SlotWord.off_eq (by decide)]; rfl

theorem quad {i w : UInt32} (hi : i.toNat < 2 ^ 23) (hw : w.toNat < 4) : (4 * i + w).toNat = 4 * i.toNat + w.toNat := by
  rw [UInt32.toNat_add, UInt32.toNat_mul, show (4 : UInt32).toNat = 4 from rfl]; omega

theorem quad0 {i : UInt32} (hi : i.toNat < 2 ^ 23) : (4 * i).toNat = 4 * i.toNat := by
  rw [UInt32.toNat_mul, show (4 : UInt32).toNat = 4 from rfl]; omega

theorem three {i w : UInt32} (hi : i.toNat < 2 ^ 23) (hw : w.toNat < 3) : (3 * i + w).toNat = 3 * i.toNat + w.toNat := by
  rw [UInt32.toNat_add, UInt32.toNat_mul, show (3 : UInt32).toNat = 3 from rfl]; omega

theorem three0 {i : UInt32} (hi : i.toNat < 2 ^ 23) : (3 * i).toNat = 3 * i.toNat := by
  rw [UInt32.toNat_mul, show (3 : UInt32).toNat = 3 from rfl]; omega

/-- The words of one block in the records. -/
def RecAt (ir : PackedIrProg) (hs : Array X64Stream.Header) (b : ByteArray) (i : Nat) : Prop :=
  rq b (4 * i) = IrOpView.packHi hs[i]!.startPc hs[i]!.endPc ∧ rq b (4 * i + 1) = hs[i]!.blockMaxCu.toUInt64 ∧
  rq b (4 * i + 2) = IrOpView.packHi (IrOpView.word1 (scanned ir hs[i]!)) (IrOpView.word0 (scanned ir hs[i]!))

theorem recsFrom_spec (ir : PackedIrProg) (hs : Array X64Stream.Header) : ∀ (k i : Nat) (b : ByteArray), b.size = 8 * (4 * i) → (∀ j, j < i → RecAt ir hs b j) →
    ∀ j, j < i + k → RecAt ir hs (recsFrom ir hs k i b) j
  | 0, _, _, _, h => h
  | k + 1, i, b, hb, h => by
    intro j hj
    unfold recsFrom
    dsimp only
    refine recsFrom_spec ir hs k (i + 1) _ (by simp only [FlatSlab.push_size]; omega) (fun j hj => ?_) j (by omega)
    by_cases e : j = i
    · subst e
      unfold RecAt
      refine ⟨?_, ?_, ?_⟩
      · rw [FlatSlab.rq_push (by simp only [FlatSlab.push_size]; omega), FlatSlab.rq_push (by simp only [FlatSlab.push_size]; omega),
          FlatSlab.rq_push (by simp only [FlatSlab.push_size]; omega), FlatSlab.rq_push_self hb]
      · rw [FlatSlab.rq_push (by simp only [FlatSlab.push_size]; omega), FlatSlab.rq_push (by simp only [FlatSlab.push_size]; omega),
          FlatSlab.rq_push_self (by simp only [FlatSlab.push_size]; omega)]
      · rw [FlatSlab.rq_push (by simp only [FlatSlab.push_size]; omega), FlatSlab.rq_push_self (by simp only [FlatSlab.push_size]; omega)]
    · have hj : j < i := by omega
      have keep : ∀ q, q < 4 * i → rq (push (push (push (push b (IrOpView.packHi hs[i]!.startPc hs[i]!.endPc)) hs[i]!.blockMaxCu.toUInt64)
          (IrOpView.packHi (IrOpView.word1 (scanned ir hs[i]!)) (IrOpView.word0 (scanned ir hs[i]!)))) 0) q = rq b q := fun q hq => by
        rw [FlatSlab.rq_push (by simp only [FlatSlab.push_size]; omega), FlatSlab.rq_push (by simp only [FlatSlab.push_size]; omega),
          FlatSlab.rq_push (by simp only [FlatSlab.push_size]; omega), FlatSlab.rq_push (by omega)]
      obtain ⟨h1, h2, h3⟩ := h j hj
      exact ⟨by rw [keep _ (by omega)]; exact h1, by rw [keep _ (by omega)]; exact h2, by rw [keep _ (by omega)]; exact h3⟩

theorem recsOf_ok (ir : PackedIrProg) {hs : Array X64Stream.Header} (hn : hs.size < 2 ^ 23) : Recs ir hs (recsOf ir hs) := by
  have h := recsFrom_spec ir hs hs.size 0 (ByteArray.emptyWithCapacity (32 * hs.size)) rfl fun j hj => absurd hj (Nat.not_lt_zero _)
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩ <;> obtain ⟨h1, h2, h3⟩ := h i.toNat (by omega) <;> unfold recsOf <;> rw [at8_eq]
  · rw [quad0 (by omega)]; exact h1
  · rw [quad (by omega) (by decide)]
    refine (congrArg IrOpView.word0 h2).trans ?_
    exact UInt32.toNat_inj.mp (by simp [IrOpView.word0])
  · rw [quad (by omega) (by decide)]; exact h3

/-! ### The words are the numbers -/

theorem off2 (i : UInt32) : SlotWord.off 2 i = 4 * i.toNat := by rw [SlotWord.off_eq (by decide)]; rfl

theorem put_size (b : ByteArray) (i v : UInt32) : (put b i v).size = b.size := FastByteSlab.baWriteU32LE_size ..

theorem get_put_self {b : ByteArray} {i : UInt32} (h : 4 * i.toNat + 4 ≤ b.size) (v : UInt32) : SlotWord.get (put b i v) i = v := by
  unfold SlotWord.get put; rw [off2]; exact FastByteSlab.baReadU32LE_write_self _ _ _ h

theorem get_put_ne {b : ByteArray} {i j : UInt32} (h : i ≠ j) (v : UInt32) : SlotWord.get (put b i v) j = SlotWord.get b j := by
  have h : i.toNat ≠ j.toNat := fun e => h (UInt32.toNat_inj.mp e)
  unfold SlotWord.get put; rw [off2, off2]; exact FastByteSlab.baReadU32LE_write_disjoint _ _ _ _ (by omega)

theorem put_out {b : ByteArray} {i : UInt32} (h : ¬ 4 * i.toNat + 4 ≤ b.size) (v : UInt32) : put b i v = b := by
  unfold put FastByteSlab.baWriteU32LE; rw [off2, ite_eq_right h]

theorem get_zero (n : Nat) (i : UInt32)   : SlotWord.get (ElfReloc.zeroByteArray n) i = 0 := by
  unfold SlotWord.get FastByteSlab.baReadU32LE
  split
  · have z : ∀ j, (ElfReloc.zeroByteArray n).get! j = 0 := ArenaSlabs.zeroByteArray_get! n
    rw [z, z, z, z]; rfl
  · rfl

theorem toNat_succ {k : Nat} (h : k < 2 ^ 31) : (k + 1).toUInt32.toNat = k + 1 := Nat.mod_eq_of_lt (by omega)

/-- What the table of starts says of a slot is what the index says. -/
theorem look_starts (ir : PackedIrProg) (hs : Array X64Stream.Header) (hn : hs.size < 2 ^ 31) (pc : UInt32) :
    (look (Table.starts ir hs) hs.size.toUInt32 pc).toNat = blockAt (index ir hs) hs.size pc.toNat := by
  have hn' : hs.size.toUInt32.toNat = hs.size := Nat.mod_eq_of_lt (by omega)
  have key : ∀ k, k ≤ hs.size → ∀ (b : ByteArray) (a : Array Nat),
      b = Nat.fold k (fun i _ idx => put idx hs[i]!.startPc (i + 1).toUInt32) (ElfReloc.zeroByteArray (4 * (ir.numSlots + 1))) →
      a = Nat.fold k (fun i _ idx => idx.set! hs[i]!.startPc.toNat i) (Array.replicate (ir.numSlots + 1) hs.size) →
      b.size = 4 * (ir.numSlots + 1) ∧ a.size = ir.numSlots + 1 ∧ ∀ pc : UInt32, (look b hs.size.toUInt32 pc).toNat = blockAt a hs.size pc.toNat := by
    intro k
    induction k with
    | zero =>
      rintro _ b a rfl rfl
      refine ⟨ElfReloc.zeroByteArray_size _, Array.size_replicate .., fun pc => ?_⟩
      show (look (ElfReloc.zeroByteArray (4 * (ir.numSlots + 1))) _ pc).toNat = blockAt (Array.replicate _ _) _ _
      unfold look blockAt
      rw [get_zero, Array.getElem?_replicate]
      show hs.size.toUInt32.toNat = _
      rw [hn']; split <;> rfl
    | succ k ih =>
      rintro hk b a rfl rfl
      obtain ⟨h1, h2, h3⟩ := ih (by omega) _ _ rfl rfl
      rw [Nat.fold_succ, Nat.fold_succ]
      generalize Nat.fold k (fun i _ idx => put idx hs[i]!.startPc (i + 1).toUInt32) (ElfReloc.zeroByteArray (4 * (ir.numSlots + 1))) = b at h1 h3 ⊢
      generalize Nat.fold k (fun i _ idx => idx.set! hs[i]!.startPc.toNat i) (Array.replicate (ir.numSlots + 1) hs.size) = a at h2 h3 ⊢
      refine ⟨by rw [put_size]; exact h1, by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact h2, fun pc => ?_⟩
      by_cases hin : hs[k]!.startPc.toNat < ir.numSlots + 1
      · by_cases e : hs[k]!.startPc = pc
        · subst e
          have hv := toNat_succ (k := k) (by omega)
          unfold look blockAt
          rw [get_put_self (by omega), Array.set!_eq_setIfInBounds, Array.getElem?_eq_getElem (by rw [Array.size_setIfInBounds]; omega), Array.getElem_setIfInBounds_self]
          have h0 : ((k + 1).toUInt32 == 0) = false := beq_eq_false_iff_ne.mpr fun e => by rw [e] at hv; exact absurd hv (by change 0 ≠ k + 1; omega)
          dsimp only
          rw [h0, ite_eq_right Bool.false_ne_true, UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [hv]; change 1 ≤ k + 1; omega)), hv]
          rfl
        · have e' : hs[k]!.startPc.toNat ≠ pc.toNat := fun h => e (UInt32.toNat_inj.mp h)
          have := h3 pc
          unfold look blockAt at this ⊢
          rw [get_put_ne e, this, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne e']
      · rw [put_out (by omega), Array.set!_eq_setIfInBounds, Array.setIfInBounds_eq_of_size_le (by omega)]
        exact h3 pc
  exact (key hs.size (Nat.le_refl _) _ _ rfl rfl).2.2 pc

theorem lo_at {ir : PackedIrProg} (hz : ir.slots.size % 16 = 0) (pc : UInt32) : SlotWord.lo ir pc = loAt ir pc.toNat := by
  rw [SlotWord.lo_eq]
  unfold loAt
  split
  · rfl
  · unfold FastByteSlab.baReadU64LE; rw [ite_eq_right (by omega)]

theorem single_tags : ∀ t : UInt8, among 0x0ff7ffbe t = (t == 1 || t == 2 || t == 3 || t == 4 || t == 5 || t == 7 || t == 8 || t == 9 || t == 10 || t == 11 || t == 12 ||
    t == 13 || t == 14 || t == 15 || t == 16 || t == 17 || t == 18 || t == 20 || t == 21 || t == 22 || t == 23 || t == 24 || t == 25 || t == 26 || t == 27) :=
  SlotWord.tag_all (by decide +kernel)

theorem divides_tags : ∀ b : UInt8, among 0x00006208 b = divides (aluOpOfU8 b) := SlotWord.tag_all (by decide +kernel)

theorem easy {lo : UInt64} (h : single lo = true) : faultsW lo = singleFaults lo ∧ minCuW lo = 1 ∧ spanW lo = 1 := by
  unfold single at h
  rw [single_tags] at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  unfold faultsW singleFaults minCuW spanW
  rw [divides_tags]
  rcases h with (((((((((((((((((((((((t | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t <;>
    rw [t] <;> exact ⟨rfl, rfl, rfl⟩

theorem minCuW_le (lo : UInt64) : minCuW lo ≤ 255 := by
  have b := fun x : UInt8 => x.toNat_lt
  unfold minCuW
  split
  · split
    · omega
    · have := b (IrOpView.byte1 lo); omega
  · omega
  all_goals first
    | omega
    | (refine Nat.le_trans (Nat.min_le_left _ _) ?_
       unfold decodeMacroCuX64
       split
       · omega
       · have := b (IrOpView.byte3 lo &&& 0x0F); omega)

theorem spanW_le (lo : UInt64) : spanW lo ≤ 255 := by
  unfold spanW
  split
  all_goals first
    | omega
    | (split
       · omega
       · have := (IrOpView.byte2 lo).toNat_lt; omega)

/-- The end that the scan reports, and the units. -/
def ended (ir : PackedIrProg) (endPc : UInt32) (r : UInt64) : End × Nat :=
  (if IrOpView.word0 r = 0xffffffff then .jump endPc.toNat else endOf (ir.getSlot (IrOpView.word0 r).toNat) (IrOpView.word0 r).toNat endPc.toNat, (IrOpView.word1 r).toNat)

theorem scanU_spec {ir : PackedIrProg} (hz : ir.slots.size % 16 = 0) {endPc : UInt32} (he : endPc.toNat < 2 ^ 23) :
    ∀ (fuel : Nat) (pc cu sure : UInt32) (s : Option Nat), pc.toNat < 2 ^ 23 → cu.toNat + 256 * fuel < 2 ^ 32 → (sure = 0 → s = none) → (sure ≠ 0 → s = some sure.toNat) →
      (fuel = 0 → True) → scan ir endPc.toNat fuel pc.toNat cu.toNat s = ended ir endPc (scanU ir endPc fuel pc cu sure)
  | 0, pc, cu, sure, s, _, _, h0, h1, _ => by
    unfold scan scanU ended
    rw [IrOpView.word0_packHi, IrOpView.word1_packHi, ite_eq_left rfl]
    by_cases h : sure = 0
    · rw [h0 h, h]; rfl
    · rw [h1 h, ite_eq_right (by simpa using h)]; rfl
  | fuel + 1, pc, cu, sure, s, hp, hc, h0, h1, _ => by
    have hw := slot_words ir pc.toNat
    have hlo := lo_at hz pc
    have pne : pc ≠ 0xffffffff := fun e => by rw [e] at hp; exact absurd hp (by decide)
    unfold scan
    dsimp only
    rw [hw, ← minCuW_eq, ← faultsW_eq, ← spanW_eq, ← hw, ← hlo]
    generalize hlg : SlotWord.lo ir pc = lo at hlo
    have hm := minCuW_le lo
    have hsp := spanW_le lo
    have ecu : (cu + (minCuW lo).toUInt32).toNat = cu.toNat + minCuW lo := by
      rw [UInt32.toNat_add, show (minCuW lo).toUInt32.toNat = minCuW lo from Nat.mod_eq_of_lt (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    have epc : (pc + (spanW lo).toUInt32).toNat = pc.toNat + spanW lo := by
      rw [UInt32.toNat_add, show (spanW lo).toUInt32.toNat = spanW lo from Nat.mod_eq_of_lt (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    have ecu1 : (cu + 1).toNat = cu.toNat + 1 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by change cu.toNat + 1 < 2 ^ 32; omega)
    -- the general step, whatever made the test short
    have step : (if pc.toNat + spanW lo < endPc.toNat then scan ir endPc.toNat fuel (pc.toNat + spanW lo) (cu.toNat + minCuW lo) (if s.isNone && faultsW lo then some (cu.toNat + 1) else s)
          else (endOf (ir.getSlot pc.toNat) pc.toNat endPc.toNat, (if s.isNone && faultsW lo then some (cu.toNat + 1) else s).getD (cu.toNat + minCuW lo))) =
        ended ir endPc (if pc + (spanW lo).toUInt32 < endPc then scanU ir endPc fuel (pc + (spanW lo).toUInt32) (cu + (minCuW lo).toUInt32) (if sure == 0 && faultsW lo then cu + 1 else sure)
          else IrOpView.packHi pc (if (if sure == 0 && faultsW lo then cu + 1 else sure) == 0 then cu + (minCuW lo).toUInt32 else (if sure == 0 && faultsW lo then cu + 1 else sure))) := by
      have hs0 : (if sure == 0 && faultsW lo then cu + 1 else sure) = 0 → (if s.isNone && faultsW lo then some (cu.toNat + 1) else s) = none := fun h => by
        split at h
        · have := congrArg UInt32.toNat h; rw [ecu1] at this; exact absurd this (by change ¬ (_ + 1 = 0); omega)
        · rename_i hh
          rw [h0 h] at *
          rw [h] at hh
          rw [ite_eq_right (by simpa using hh)]
      have hs1 : (if sure == 0 && faultsW lo then cu + 1 else sure) ≠ 0 →
          (if s.isNone && faultsW lo then some (cu.toNat + 1) else s) = some (if sure == 0 && faultsW lo then cu + 1 else sure).toNat := fun h => by
        by_cases hz0 : sure = 0
        · subst hz0
          have hn := h0 rfl
          subst hn
          by_cases hf : faultsW lo = true
          · rw [hf]; show some _ = some (cu + 1).toNat; rw [ecu1]
          · rw [Bool.not_eq_true] at hf
            rw [hf] at h; exact absurd rfl h
        · rw [h1 hz0, ite_eq_right (by simp), ite_eq_right (by simp [hz0])]
      generalize (if sure == 0 && faultsW lo then cu + 1 else sure) = sure' at hs0 hs1 ⊢
      generalize (if s.isNone && faultsW lo then some (cu.toNat + 1) else s) = s' at hs0 hs1 ⊢
      by_cases hlt : pc.toNat + spanW lo < endPc.toNat
      · rw [ite_eq_left hlt, ite_eq_left (UInt32.lt_iff_toNat_lt.mpr (by rw [epc]; exact hlt)), ← epc, ← ecu]
        exact scanU_spec hz he fuel _ _ _ _ (by rw [epc]; omega) (by rw [ecu]; omega) hs0 hs1 fun _ => trivial
      · rw [ite_eq_right hlt, ite_eq_right fun h => hlt (by rw [← epc]; exact UInt32.lt_iff_toNat_lt.mp h)]
        unfold ended
        rw [IrOpView.word0_packHi, IrOpView.word1_packHi, ite_eq_right pne]
        by_cases h : sure' = 0
        · rw [hs0 h, h, ite_eq_left (by rfl), ecu]; rfl
        · rw [hs1 h, ite_eq_right (by simpa using h)]; rfl
    rw [step]
    conv => rhs; unfold scanU
    dsimp only
    rw [hlg]
    by_cases he : single lo = true
    · obtain ⟨e1, e2, e3⟩ := easy he
      rw [ite_eq_left he, e1, e2, e3, show Nat.toUInt32 1 = 1 from rfl]
    · rw [ite_eq_right he]

theorem jump_lt (pc : Nat) (h : pc < 2 ^ 24) (o : Int16) : jumpTargetPc pc o < 2 ^ 32 := by
  have := Int16.toInt_lt o
  unfold jumpTargetPc
  omega

/-- Every number in the end of a block is a word. -/
theorem endOf_lt (op : IrOpView) {pc endPc : Nat} (h : pc < 2 ^ 23) (he : endPc < 2 ^ 23) : match endOf op pc endPc with
    | .jump t => t < 2 ^ 32 | .cond t e => t < 2 ^ 32 ∧ e < 2 ^ 32 | .call t r => t < 2 ^ 32 ∧ r < 2 ^ 32 | .host r => r < 2 ^ 32 | .callx r => r < 2 ^ 32 | .exit => True := by
  have j := fun o => jump_lt pc (by omega) o
  have j' := fun o => jump_lt (pc + 1) (by omega) o
  cases op with
  | ja o => exact j o
  | jcc64Imm _ _ o _ | jcc64Reg _ _ _ o | jcc32Imm _ _ o _ | jcc32Reg _ _ _ o => exact ⟨j o, by omega⟩
  | fusedCmpBranch _ _ _ _ _ _ o => exact ⟨j' o, by omega⟩
  | callImm t => exact ⟨t.toNat_lt, by omega⟩
  | callSyscall | callReg => show endPc < 2 ^ 32; omega
  | exit | empty => trivial
  | macroOp k span _ _ _ _ _ _ _ a =>
    have h1 := span.toNat_lt
    have h2 := Int16.toInt_lt (Int16.ofUInt16 a.toUInt16)
    cases k <;> first
      | (refine (⟨?_, by omega⟩ : ((pc : Int) + span.toNat + (Int16.ofUInt16 a.toUInt16).toInt).toNat < 2 ^ 32 ∧ endPc < 2 ^ 32); omega)
      | (show endPc < 2 ^ 32; omega)
  | _ => show endPc < 2 ^ 32; omega

/-- How the table says that a block ends: `B` numbers the blocks by their slots, and `s` is what it says of the start. -/
def EndAs (T : ByteArray) (i : UInt32) (B : Nat → Nat) (s : UInt32) (e : End) : Prop :=
  ∃ a b j k : UInt32, ways T i = IrOpView.packHi a b ∧ how T i = IrOpView.packHi j (k ||| s) ∧
    match e with
    | .jump t => k = 0 ∧ a.toNat = B t
    | .cond t e => k = 1 ∧ a.toNat = B t ∧ b.toNat = B e
    | .call t r => k = 2 ∧ a.toNat = B r ∧ j.toNat = B t
    | .host r => k = 3 ∧ a.toNat = B r
    | .callx r => k = 4 ∧ a.toNat = B r
    | .exit => k = 5

theorem push2_size (T : ByteArray) (a b j k : UInt32) : (push2 T a b j k).size = T.size + 16 := by unfold push2; simp only [FlatSlab.push_size]

theorem push2_at {T : ByteArray} {i : UInt32} (hi : i.toNat < 2 ^ 23) (hs : T.size = 24 * i.toNat) (a b j k : UInt32) (v : UInt64) :
    ways (push (push2 T a b j k) v) i = IrOpView.packHi a b ∧ how (push (push2 T a b j k) v) i = IrOpView.packHi j k ∧ units (push (push2 T a b j k) v) i = v := by
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have h2 : (2 : UInt32).toNat = 2 := rfl
  unfold ways how units push2
  rw [at8_eq, at8_eq, at8_eq, three0 hi, three hi (by decide), three hi (by decide)]
  refine ⟨?_, ?_, ?_⟩
  · rw [FlatSlab.rq_push (by simp only [FlatSlab.push_size]; omega), FlatSlab.rq_push (by simp only [FlatSlab.push_size]; omega), FlatSlab.rq_push_self (by omega)]
  · rw [FlatSlab.rq_push (by simp only [FlatSlab.push_size]; omega), FlatSlab.rq_push_self (by simp only [FlatSlab.push_size]; omega)]
  · rw [FlatSlab.rq_push_self (by simp only [FlatSlab.push_size]; omega)]

theorem push2_before {T : ByteArray} {i q : UInt32} (hi : i.toNat < 2 ^ 23) (hs : T.size = 24 * i.toNat) (hq : q < i) (a b j k : UInt32) (v : UInt64) :
    ways (push (push2 T a b j k) v) q = ways T q ∧ how (push (push2 T a b j k) v) q = how T q ∧ units (push (push2 T a b j k) v) q = units T q := by
  have hq := UInt32.lt_iff_toNat_lt.mp hq
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have h2 : (2 : UInt32).toNat = 2 := rfl
  unfold ways how units push2
  rw [at8_eq, at8_eq, at8_eq, at8_eq, at8_eq, at8_eq, three0 (by omega), three (by omega) (by decide), three (by omega) (by decide)]
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [FlatSlab.rq_push (by simp only [FlatSlab.push_size]; omega), FlatSlab.rq_push (by simp only [FlatSlab.push_size]; omega), FlatSlab.rq_push (by omega)]

theorem branch4 : ∀ t : UInt8, t - 11 < 4 → t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 := SlotWord.tag_all (by decide +kernel)

theorem endAt_spec {ir : PackedIrProg} (hz : ir.slots.size % 16 = 0) {idx T : ByteArray} {n i endPc : UInt32} {r : UInt64} {B : Nat → Nat}
    (hB : ∀ pc : UInt32, (look idx n pc).toNat = B pc.toNat) (hi : i.toNat < 2 ^ 23) (hs : T.size = 24 * i.toNat) (he : endPc.toNat < 2 ^ 23)
    (hp : IrOpView.word0 r = 0xffffffff ∨ (IrOpView.word0 r).toNat < 2 ^ 23) (s : UInt32) (v : UInt64) :
    ∃ a b j k, endAt ir idx T n (IrOpView.word0 r) endPc s = push2 T a b j k ∧
      EndAs (push (push2 T a b j k) v) i B s (ended ir endPc r).1 := by
  unfold ended
  dsimp only
  generalize IrOpView.word0 r = pc at hp
  have hB' : ∀ t : Nat, t < 2 ^ 32 → (look idx n t.toUInt32).toNat = B t := fun t ht => by rw [hB]; congr 1; exact Nat.mod_eq_of_lt ht
  -- one way to write it down
  have key : ∀ (a b j k : UInt32) (e : End), (match e with
      | .jump t => k = 0 ∧ a.toNat = B t
      | .cond t e => k = 1 ∧ a.toNat = B t ∧ b.toNat = B e
      | .call t r => k = 2 ∧ a.toNat = B r ∧ j.toNat = B t
      | .host r => k = 3 ∧ a.toNat = B r
      | .callx r => k = 4 ∧ a.toNat = B r
      | .exit => k = 5) → ∀ k', k' = (k ||| s) →
      ∃ a' b' j' k'', push2 T a b j k' = push2 T a' b' j' k'' ∧ EndAs (push (push2 T a' b' j' k'') v) i B s e := fun a b j k e h k' hk => by
    subst hk
    obtain ⟨h1, h2, _⟩ := push2_at hi hs a b j (k ||| s) v
    exact ⟨a, b, j, _, rfl, a, b, j, k, h1, h2, h⟩
  have k0 : s = (0 ||| s) := UInt32.zero_or.symm
  unfold endAt
  by_cases hff : pc = 0xffffffff
  · rw [ite_eq_left (beq_iff_eq.mpr hff), ite_eq_left hff]
    exact key _ _ _ 0 (.jump _) ⟨rfl, hB _⟩ _ k0
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hff), ite_eq_right hff]
  have hp := hp.resolve_left hff
  dsimp only
  have hw := slot_words ir pc.toNat
  rw [← lo_at hz] at hw
  have jt := fun o => SlotWord.jump_eq (pc := pc) (by omega) o
  have e1 : (pc + 1).toNat = pc.toNat + 1 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by change pc.toNat + 1 < _; omega)
  have jt' := fun o => SlotWord.jump_eq (pc := pc + 1) (by omega) o
  rw [e1] at jt'
  generalize SlotWord.lo ir pc = lo at hw
  split
  · rename_i ht
    have e : endOf (ir.getSlot pc.toNat) pc.toNat endPc.toNat = .cond (jumpTargetPc pc.toNat (Int16.ofUInt16 (IrOpView.half2 lo))) endPc.toNat := by
      rw [hw]; unfold IrOpView.decodeSlot
      rcases branch4 _ ht with t | t | t | t <;> rw [t] <;> rfl
    rw [e]
    exact key _ _ _ 1 (.cond _ _) ⟨rfl, by rw [hB, jt], hB _⟩ _ rfl
  split
  · rename_i ht
    have e : endOf (ir.getSlot pc.toNat) pc.toNat endPc.toNat = .jump (jumpTargetPc pc.toNat (Int16.ofUInt16 (IrOpView.half2 lo))) := by
      rw [hw]; unfold IrOpView.decodeSlot; rw [beq_iff_eq.mp ht]; rfl
    rw [e]
    exact key _ _ _ 0 (.jump _) ⟨rfl, by rw [hB, jt]⟩ _ k0
  split
  · rename_i ht
    have e : endOf (ir.getSlot pc.toNat) pc.toNat endPc.toNat = .cond (jumpTargetPc (pc.toNat + 1) (Int16.ofUInt16 (IrOpView.half2 lo))) endPc.toNat := by
      rw [hw]; unfold IrOpView.decodeSlot; rw [beq_iff_eq.mp ht]; rfl
    rw [e]
    exact key _ _ _ 1 (.cond _ _) ⟨rfl, by rw [hB, jt'], hB _⟩ _ rfl
  split
  · rename_i ht
    have e : endOf (ir.getSlot pc.toNat) pc.toNat endPc.toNat = .host endPc.toNat := by
      rw [hw]; unfold IrOpView.decodeSlot; rw [beq_iff_eq.mp ht]; rfl
    rw [e]
    exact key _ _ _ 3 (.host _) ⟨rfl, hB _⟩ _ rfl
  split
  · rename_i ht
    have key2 : ∀ t : UInt8, among 0x0ff803fe t = true → t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨
      t = 25 ∨ t = 26 ∨ t = 27 := SlotWord.tag_all (by decide +kernel)
    have e : endOf (ir.getSlot pc.toNat) pc.toNat endPc.toNat = .jump endPc.toNat := by
      rw [hw]; unfold IrOpView.decodeSlot
      rcases key2 _ ht with t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t <;> rw [t] <;> rfl
    rw [e]
    exact key _ _ _ 0 (.jump _) ⟨rfl, hB _⟩ _ k0
  split
  · rename_i ht
    have e : endOf (ir.getSlot pc.toNat) pc.toNat endPc.toNat = .call (IrOpView.word0 (hiAt ir pc.toNat)).toNat endPc.toNat := by
      rw [hw]; unfold IrOpView.decodeSlot; rw [beq_iff_eq.mp ht]; rfl
    rw [e]
    exact key _ _ _ 2 (.call _ _) ⟨rfl, hB _, hB _⟩ _ rfl
  split
  · rename_i ht
    have e : endOf (ir.getSlot pc.toNat) pc.toNat endPc.toNat = .exit := by
      rw [hw]; unfold IrOpView.decodeSlot; rw [beq_iff_eq.mp ht]; rfl
    rw [e]
    exact key _ _ _ 5 .exit rfl _ rfl
  · have hl := endOf_lt (ir.getSlot pc.toNat) hp he
    generalize endOf (ir.getSlot pc.toNat) pc.toNat endPc.toNat = e at hl
    cases e with
    | jump t => exact key _ _ _ 0 (.jump _) ⟨rfl, hB' _ hl⟩ _ k0
    | cond t e => exact key _ _ _ 1 (.cond _ _) ⟨rfl, hB' _ hl.1, hB' _ hl.2⟩ _ rfl
    | call t r => exact key _ _ _ 2 (.call _ _) ⟨rfl, hB' _ hl.2, hB' _ hl.1⟩ _ rfl
    | host r => exact key _ _ _ 3 (.host _) ⟨rfl, hB' _ hl⟩ _ rfl
    | callx r => exact key _ _ _ 4 (.callx _) ⟨rfl, hB' _ hl⟩ _ rfl
    | exit => exact key _ _ _ 5 .exit rfl _ rfl

/-- The last operation of a scan lies in the block, or there was none. -/
theorem scanU_last (ir : PackedIrProg) {endPc : UInt32} (he : endPc.toNat < 2 ^ 23) : ∀ (fuel : Nat) (pc cu sure : UInt32), pc.toNat < 2 ^ 23 →
    IrOpView.word0 (scanU ir endPc fuel pc cu sure) = 0xffffffff ∨ (IrOpView.word0 (scanU ir endPc fuel pc cu sure)).toNat < 2 ^ 23
  | 0, _, _, _, _ => .inl (IrOpView.word0_packHi ..)
  | fuel + 1, pc, cu, sure, hp => by
    unfold scanU
    dsimp only
    split <;> split
    · rename_i h; exact scanU_last ir he fuel _ _ _ (Nat.lt_trans (UInt32.lt_iff_toNat_lt.mp h) he)
    · right; rw [IrOpView.word0_packHi]; exact hp
    · rename_i h; exact scanU_last ir he fuel _ _ _ (Nat.lt_trans (UInt32.lt_iff_toNat_lt.mp h) he)
    · right; rw [IrOpView.word0_packHi]; exact hp

theorem scanned_eq {ir : PackedIrProg} (hz : ir.slots.size % 16 = 0) {h : X64Stream.Header} (h1 : h.startPc.toNat < 2 ^ 23) (h2 : h.endPc.toNat < 2 ^ 23) :
    scanOf ir h = ended ir h.endPc (scanned ir h) :=
  scanU_spec hz h2 (h.endPc.toNat - h.startPc.toNat + 1) h.startPc 0 0 none h1 (by change 0 + _ < _; omega) (fun _ => rfl) (fun h => absurd rfl h) fun _ => trivial

/-- What the table says of block `q`. -/
def Told (ir : PackedIrProg) (hs : Array X64Stream.Header) (callee : Nat → Bool) (idx : ByteArray) (n entryPc : UInt32) (B : Nat → Nat) (T : ByteArray) (q : UInt32) : Prop :=
  EndAs T q B (startOf (callee hs[q.toNat]!.startPc.toNat) (hs[q.toNat]!.startPc == entryPc) (look idx n hs[q.toNat]!.startPc == q)) (scanOf ir hs[q.toNat]!).1 ∧
    (sure T q).toNat = (scanOf ir hs[q.toNat]!).2 ∧ cost T q = hs[q.toNat]!.blockMaxCu

/-- **The table of the ends.** -/
theorem ends_spec {ir : PackedIrProg} (hz : ir.slots.size % 16 = 0) {hs : Array X64Stream.Header} (hn : hs.size < 2 ^ 23) {recs : ByteArray} (R : Recs ir hs recs)
    (callee : Nat → Bool) {idx : ByteArray} {n entryPc : UInt32} {B : Nat → Nat} (hB : ∀ pc : UInt32, (look idx n pc).toNat = B pc.toNat) :
    ∀ (k : Nat) (i : UInt32) (T : ByteArray), i.toNat + k = hs.size → T.size = 24 * i.toNat → (∀ q : UInt32, q < i → Told ir hs callee idx n entryPc B T q) →
      (Table.ends ir recs callee idx n entryPc k i T).size = 0 ∨ ∀ q : UInt32, q.toNat < hs.size → Told ir hs callee idx n entryPc B (Table.ends ir recs callee idx n entryPc k i T) q
  | 0, i, T, hk, _, hI => .inr fun q hq => hI q (UInt32.lt_iff_toNat_lt.mpr (by omega))
  | k + 1, i, T, hk, hT, hI => by
    have hi : i.toNat < 2 ^ 23 := by omega
    unfold Table.ends
    dsimp only
    rw [R.place i (by omega), IrOpView.word0_packHi, IrOpView.word1_packHi, R.last i (by omega), R.cost i (by omega)]
    dsimp only
    rw [IrOpView.word1_packHi, IrOpView.word0_packHi]
    split
    · rename_i hb
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hb
      have h1 : hs[i.toNat]!.startPc.toNat < 2 ^ 23 := UInt32.lt_iff_toNat_lt.mp hb.1
      have h2 : hs[i.toNat]!.endPc.toNat < 2 ^ 23 := UInt32.lt_iff_toNat_lt.mp hb.2
      have hsc := scanned_eq hz h1 h2
      generalize hv : IrOpView.packHi (IrOpView.word1 (scanned ir hs[i.toNat]!)) hs[i.toNat]!.blockMaxCu = v
      obtain ⟨a, b, j, x, e1, e2⟩ := endAt_spec (ir := ir) hz (r := scanned ir hs[i.toNat]!) hB hi hT h2 (scanU_last ir h2 _ _ _ _ h1)
        (startOf (callee hs[i.toNat]!.startPc.toNat) (hs[i.toNat]!.startPc == entryPc) (look idx n hs[i.toNat]!.startPc == i)) v
      rw [e1]
      have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by change i.toNat + 1 < _; omega)
      refine ends_spec hz hn R callee hB k (i + 1) _ (by omega) (by rw [FlatSlab.push_size, push2_size]; omega) fun q hq => ?_
      by_cases e : q = i
      · subst e
        obtain ⟨_, _, p3⟩ := push2_at hi hT a b j x v
        refine ⟨by rw [hsc]; exact e2, ?_, ?_⟩
        · unfold sure
          rw [p3, ← hv, hsc, IrOpView.word0_packHi]; rfl
        · unfold cost
          rw [p3, ← hv, IrOpView.word1_packHi]
      · have hq : q < i := UInt32.lt_iff_toNat_lt.mpr (by
          have := UInt32.lt_iff_toNat_lt.mp hq
          have : q.toNat ≠ i.toNat := fun h => e (UInt32.toNat_inj.mp h)
          omega)
        obtain ⟨p1, p2, p3⟩ := push2_before hi hT hq a b j x v
        have := hI q hq
        unfold Told EndAs sure cost at this ⊢
        rw [p1, p2, p3]; exact this
    · exact .inl rfl

/-- The table is the same whoever has written the records. -/
theorem ends_congr {ir : PackedIrProg} {hs : Array X64Stream.Header} (hn : hs.size < 2 ^ 23) {r1 r2 : ByteArray} (R1 : Recs ir hs r1) (R2 : Recs ir hs r2)
    (callee : Nat → Bool) (idx : ByteArray) (n entryPc : UInt32) : ∀ (k : Nat) (i : UInt32) (T : ByteArray), i.toNat + k = hs.size →
      Table.ends ir r1 callee idx n entryPc k i T = Table.ends ir r2 callee idx n entryPc k i T
  | 0, _, _, _ => rfl
  | k + 1, i, T, hk => by
    have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by change i.toNat + 1 < _; omega)
    unfold Table.ends
    dsimp only
    rw [R1.place i (by omega), R2.place i (by omega), R1.last i (by omega), R2.last i (by omega), R1.cost i (by omega), R2.cost i (by omega)]
    split
    · exact ends_congr hn R1 R2 callee idx n entryPc k (i + 1) _ (by omega)
    · rfl

theorem ascending_congr {ir : PackedIrProg} {hs : Array X64Stream.Header} (hn : hs.size < 2 ^ 23) {r1 r2 : ByteArray} (R1 : Recs ir hs r1) (R2 : Recs ir hs r2) :
    ∀ (k : Nat) (i last : UInt32), i.toNat + k = hs.size → Plan.ascending r1 k i last = Plan.ascending r2 k i last
  | 0, _, _, _ => rfl
  | k + 1, i, last, hk => by
    have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by change i.toNat + 1 < _; omega)
    unfold Plan.ascending
    dsimp only
    rw [R1.place i (by omega), R2.place i (by omega)]
    split
    · exact ascending_congr hn R1 R2 k (i + 1) _ (by omega)
    · rfl

/-! ### A plan that passes is right -/

theorem finish_spec {T : ByteArray} {P : Tables} {n cap : UInt32} {N : Nat} (hN : N < 2 ^ 31) : ∀ (k : Nat) (i : UInt32) (out : Array At), i.toNat + k = N → 0 < N →
    out.size = i.toNat → (∀ q : UInt32, q < i → rightAt T P n cap q = true ∧ out[q.toNat]! = planned T P n q) →
    (finish T P n cap k i out).size = N →
    ∀ q : UInt32, q.toNat < N → rightAt T P n cap q = true ∧ (finish T P n cap k i out)[q.toNat]! = planned T P n q
  | 0, i, out, hk, _, _, h, _ => fun q hq => h q (UInt32.lt_iff_toNat_lt.mpr (by omega))
  | k + 1, i, out, hk, h0, hs, h, hz => by
    unfold finish at hz ⊢
    by_cases hr : rightAt T P n cap i = true
    · rw [ite_eq_left hr] at hz ⊢
      have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by change i.toNat + 1 < _; omega)
      refine finish_spec hN k (i + 1) _ (by omega) h0 (by rw [Array.size_push]; omega) (fun q hq => ?_) hz
      have hq := UInt32.lt_iff_toNat_lt.mp hq
      by_cases e : q = i
      · subst e
        refine ⟨hr, ?_⟩
        rw [getElem!_pos _ _ (by rw [Array.size_push]; omega), Array.getElem_push, dite_eq_right (by omega)]
      · have hne : q.toNat ≠ i.toNat := fun h => e (UInt32.toNat_inj.mp h)
        obtain ⟨a, b⟩ := h q (UInt32.lt_iff_toNat_lt.mpr (by omega))
        refine ⟨a, ?_⟩
        rw [getElem!_pos _ _ (by rw [Array.size_push]; omega), Array.getElem_push_lt (by omega), ← getElem!_pos out _ (by omega)]
        exact b
    · rw [ite_eq_right hr, show (#[] : Array At).size = 0 from rfl] at hz; omega

theorem int_u32 (x : UInt32) : (Int32.ofUInt32 x).toInt = if x.toNat < 2147483648 then (x.toNat : Int) else (x.toNat : Int) - 4294967296 := by
  change x.toBitVec.toInt = _
  rw [BitVec.toInt_eq_toNat_cond]
  change (if 2 * x.toNat < 2 ^ 32 then (x.toNat : Int) else (x.toNat : Int) - ((2 ^ 32 : Nat) : Int)) = _
  split <;> split <;> omega

theorem near_abs {x : UInt32} (h : near x = true) : (Int32.ofUInt32 x).toInt.natAbs ≤ 0x40000 := by
  have h := UInt32.le_iff_toNat_le.mp (of_decide_eq_true h)
  rw [UInt32.toNat_add, show (0x40000 : UInt32).toNat = 0x40000 from rfl, show (0x80000 : UInt32).toNat = 0x80000 from rfl] at h
  rw [int_u32]
  have := x.toNat_lt
  split <;> omega

theorem charge_eq {x b c : UInt32} (hx : near x = true) (hb : near b = true) (hc : c.toNat ≤ 1024) :
    (Int32.ofUInt32 (x - b + c)).toInt = (Int32.ofUInt32 x).toInt - (Int32.ofUInt32 b).toInt + c.toNat := by
  have hx := UInt32.le_iff_toNat_le.mp (of_decide_eq_true hx)
  have hb := UInt32.le_iff_toNat_le.mp (of_decide_eq_true hb)
  rw [UInt32.toNat_add, show (0x40000 : UInt32).toNat = 0x40000 from rfl, show (0x80000 : UInt32).toNat = 0x80000 from rfl] at hx hb
  have h1 := x.toNat_lt
  have h2 := b.toNat_lt
  rw [int_u32, int_u32, int_u32, UInt32.toNat_add, UInt32.toNat_sub]
  split <;> split <;> split <;> omega

theorem low31 (r : UInt32) : (r &&& 0x7fffffff).toNat = r.toNat % 2 ^ 31 := by
  rw [UInt32.toNat_and, show (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem way_ok {ms : Array At} {a : Array Nat} {N : Nat} {n : UInt32} (hn : n.toNat = N) {T : ByteArray} {P : Tables}
    (hms : ∀ q : UInt32, q.toNat < N → ms[q.toNat]! = planned T P n q) {i behind after j : UInt32} {t A : Nat} (hA : A = after.toNat)
    (hj : j.toNat = blockAt a N t) (h : wayOk P n behind (get P.fn i) after j = true) :
    stepOk ms a N (planned T P n i) (Int32.ofUInt32 behind).toInt t A = true := by
  subst hA
  unfold wayOk at h
  unfold stepOk
  rw [← hj]
  dsimp only
  by_cases hlt : j < n
  · have hlt' : j.toNat < N := by rw [← hn]; exact UInt32.lt_iff_toNat_lt.mp hlt
    rw [ite_eq_left hlt] at h
    rw [ite_eq_left hlt', hms j hlt']
    split at h
    · rename_i h1
      split at h
      · rename_i h2
        rw [beq_iff_eq] at h1 h2
        have h := UInt32.le_iff_toNat_le.mp (of_decide_eq_true h)
        unfold planned At.room
        dsimp only
        rw [h1, h2]
        simp only [beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
        by_cases hl : looks ≤ get P.run j
        · exact .inl hl
        · right
          have : ¬ (2147483648 ≤ (get P.run j).toNat) := fun e => hl (UInt32.le_iff_toNat_le.mpr e)
          rw [low31]; omega
      · cases h
    · cases h
  · rw [ite_eq_right hlt] at h
    rw [ite_eq_right (by rw [← hn]; exact fun e => hlt (UInt32.lt_iff_toNat_lt.mpr e)), beq_iff_eq.mp h]
    rfl

theorem pass {c x : Bool} (h : (if c = true then false else x) = true) : ¬ c = true ∧ x = true := by
  cases c
  · exact ⟨Bool.false_ne_true, h⟩
  · cases h

theorem nor {a b : Bool} (h : ¬ (a || b) = true) : a = false ∧ b = false := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl h

theorem nor' {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := nor (by rw [h]; exact Bool.false_ne_true)

theorem all_true : ∀ (n : Nat) {f : (i : Nat) → i < n → Bool}, (∀ i h, f i h = true) → Nat.all n f = true
  | 0, _, _ => rfl
  | n + 1, f, h => by unfold Nat.all; rw [h, all_true n fun i hi => h i (by omega)]; rfl

theorem kinds8 (x y z : Bool) : ∀ k : UInt32, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 → ((k ||| startOf x y z) &&& 7 = k) ∧
    (((k ||| startOf x y z) &&& 32 != 0) = z) ∧ (((k ||| startOf x y z) &&& 8 != 0) = x) ∧ (((k ||| startOf x y z) &&& 16 != 0) = y) := by
  rintro k (rfl | rfl | rfl | rfl | rfl | rfl) <;> cases x <;> cases y <;> cases z <;> decide

theorem right_ok {ir : PackedIrProg} {hs : Array X64Stream.Header} {callee : Nat → Bool} {ms : Array At} {idx T : ByteArray} {a : Array Nat} {P : Tables} {n : UInt32}
    (hn : n.toNat = hs.size) (hN : ir.numSlots < 2 ^ 23) (hB : ∀ pc : UInt32, (look idx n pc).toNat = blockAt a hs.size pc.toNat)
    (hms : ∀ q : UInt32, q.toNat < hs.size → ms[q.toNat]! = planned T P n q) {i : UInt32} (hi : i.toNat < hs.size)
    (hT : Told ir hs callee idx n ir.entryPc.toUInt32 (blockAt a hs.size) T i)
    (h : rightAt T P n (255 * ir.numSlots).toUInt32 i = true) : blockOk ir hs callee ms a (scanOf ir hs[i.toNat]!) i.toNat = true := by
  obtain ⟨hE, hS, hc⟩ := hT
  generalize scanOf ir hs[i.toNat]! = es at hE hS
  obtain ⟨e, s⟩ := es
  have hcap : (255 * ir.numSlots).toUInt32.toNat = 255 * ir.numSlots := Nat.mod_eq_of_lt (by omega)
  obtain ⟨wa, wb, wj, k, w1, w2, hE⟩ := hE
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
    dsimp only at hE
    cases e <;> dsimp only at hE <;> first | exact .inl hE.1 | exact .inr (.inl hE.1) | exact .inr (.inr (.inl hE.1)) | exact .inr (.inr (.inr (.inl hE.1))) |
      exact .inr (.inr (.inr (.inr (.inl hE.1)))) | exact .inr (.inr (.inr (.inr (.inr hE))))
  obtain ⟨k1, k2, k3, k4⟩ := kinds8 (callee hs[i.toNat]!.startPc.toNat) (hs[i.toNat]!.startPc == ir.entryPc.toUInt32) (look idx n hs[i.toNat]!.startPc == i) k hk
  have hbeh : behindOf T P n i = if k < 2 && wa < n then get P.phi wa else 0 := by
    unfold behindOf; rw [w1, w2, IrOpView.word1_packHi, IrOpView.word0_packHi, k1]
  unfold rightAt at h
  dsimp only at h
  rw [w1, w2, IrOpView.word0_packHi, IrOpView.word1_packHi, IrOpView.word0_packHi, IrOpView.word1_packHi, k1, k2, k3, k4] at h
  generalize hbe : behindOf T P n i = behind at h hbeh
  generalize hbf : (if looks ≤ get P.run i then 0 else get P.run i) = b0 at h
  have b0lt : b0.toNat < 2 ^ 31 := by
    rw [← hbf]; split
    · decide
    · rename_i hl; exact Nat.not_le.mp fun e => hl (UInt32.le_iff_toNat_le.mpr e)
  unfold rightW at h
  obtain ⟨g1, h⟩ := pass h
  obtain ⟨g2, h⟩ := pass h
  obtain ⟨g3, h⟩ := pass h
  obtain ⟨g4, h⟩ := pass h
  obtain ⟨g1, g14⟩ := nor g1
  obtain ⟨g1, g13⟩ := nor' g1
  obtain ⟨g11, g12⟩ := nor' g1
  obtain ⟨g2, g23⟩ := nor g2
  obtain ⟨g21, g22⟩ := nor' g2
  have g11 : look idx n hs[i.toNat]!.startPc = i := by simpa using g11
  have g12 : cost T i ≠ 0 := beq_eq_false_iff_ne.mp g12
  have g13 : cost T i ≤ 1024 := UInt32.not_lt.mp (of_decide_eq_false g13)
  have g14 : b0 + cost T i ≤ 1024 := UInt32.not_lt.mp (of_decide_eq_false g14)
  have g21 : near (get P.phi i) = true := by simpa using g21
  have g22 : near behind = true := by simpa using g22
  have g23 : get P.size (get P.fn i) ≤ (255 * ir.numSlots).toUInt32 := UInt32.not_lt.mp (of_decide_eq_false g23)
  have g13 : (cost T i).toNat ≤ 1024 := UInt32.le_iff_toNat_le.mp g13
  have g14 := UInt32.le_iff_toNat_le.mp g14
  have g23 := UInt32.le_iff_toNat_le.mp g23
  rw [hcap] at g23
  have c0 : 0 < (cost T i).toNat := Nat.pos_of_ne_zero fun e => g12 (UInt32.toNat_inj.mp e)
  have bc : (b0 + cost T i).toNat = b0.toNat + (cost T i).toNat := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  rw [bc] at g14
  have n1 := near_abs g21
  have n2 := near_abs g22
  unfold blockOk
  dsimp only
  rw [hms i hi, ← hc]
  have hbhd : (planned T P n i).phi - (planned T P n i).charge + ((cost T i).toNat : Int) = (Int32.ofUInt32 behind).toInt := by
    unfold planned; dsimp only; rw [hbe, charge_eq g21 g22 g13]; omega
  have hbef : (if (planned T P n i).test = true then 0 else (planned T P n i).run) = b0.toNat := by
    unfold planned; dsimp only; rw [← hbf]
    by_cases hl : looks ≤ get P.run i
    · rw [ite_eq_left (decide_eq_true hl), ite_eq_left hl]; rfl
    · have : (get P.run i).toNat < 2 ^ 31 := Nat.not_le.mp fun e => hl (UInt32.le_iff_toNat_le.mpr e)
      rw [ite_eq_right (by rw [decide_eq_true_eq]; exact hl), ite_eq_right hl, low31, Nat.mod_eq_of_lt this]
  rw [hbhd, hbef]
  have way := fun {behind after j : UInt32} {t A : Nat} (hA : A = after.toNat) hj h => way_ok (ms := ms) (a := a) hn hms (i := i) (behind := behind) (after := after) (j := j) (t := t) hA hj h
  have zero : (0 : Int) = (Int32.ofUInt32 0).toInt := by decide
  -- the head of the block
  have H : (blockAt a hs.size hs[i.toNat]!.startPc.toNat == i.toNat && (planned T P n i).sure == s && decide (0 < (cost T i).toNat) &&
      decide (b0.toNat + (cost T i).toNat ≤ bound) && decide ((planned T P n i).phi.natAbs ≤ reach) && decide ((planned T P n i).charge.natAbs ≤ reach) &&
      decide ((planned T P n i).out ≤ 255 * ir.numSlots) &&
      (!(callee hs[i.toNat]!.startPc.toNat || hs[i.toNat]!.startPc.toNat == ir.entryPc) || (planned T P n i).phi == 0) &&
      (!callee hs[i.toNat]!.startPc.toNat || (planned T P n i).test || ((planned T P n i).leaf && decide ((planned T P n i).out ≤ bound)))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, hS⟩, c0⟩, g14⟩, ?_⟩, ?_⟩, g23⟩, ?_⟩, ?_⟩
    · rw [← hB, g11]
    · exact Nat.le_trans n1 (by decide)
    · unfold planned; dsimp only; rw [hbe, charge_eq g21 g22 g13]
      have : reach = 1048576 := rfl
      omega
    · by_cases he : (callee hs[i.toNat]!.startPc.toNat || hs[i.toNat]!.startPc.toNat == ir.entryPc) = true
      · have : get P.phi i = 0 := by
          refine Decidable.not_not.mp fun hne => g3 ?_
          rw [Bool.and_eq_true]
          refine ⟨?_, bne_iff_ne.mpr hne⟩
          rw [Bool.or_eq_true] at he ⊢
          refine he.imp id fun he => ?_
          rw [beq_iff_eq] at he ⊢
          rw [← he]; exact (UInt32.ofNat_toNat ..).symm
        unfold planned; dsimp only; rw [this, ← zero]; simp
      · rw [Bool.not_eq_true] at he; rw [he]; rfl
    · cases hcal : callee hs[i.toNat]!.startPc.toNat
      · rfl
      · rw [hcal] at g4
        by_cases hl : looks ≤ get P.run i
        · unfold planned; dsimp only; rw [decide_eq_true hl]; rfl
        · have g4 : ¬ ((P.calls.get! (get P.fn i).toNat != 0) || decide (get P.size (get P.fn i) > 1024)) = true := fun e => g4 (by
            rw [e, decide_eq_true (UInt32.not_le.mp hl)]; rfl)
          rw [Bool.or_eq_true, not_or, bne_iff_ne, Decidable.not_not, decide_eq_true_eq, UInt32.not_lt] at g4
          unfold planned; dsimp only
          rw [g4.1, decide_eq_true (show (get P.size (get P.fn i)).toNat ≤ bound from UInt32.le_iff_toNat_le.mp g4.2)]
          simp
  rw [H, Bool.true_and]
  have leaf : (planned T P n i).leaf = (P.calls.get! (get P.fn i).toNat == 0) := rfl
  have test : (planned T P n i).test = decide (looks ≤ get P.run i) := rfl
  -- the ways out
  cases e with
  | jump t =>
    obtain ⟨rfl, h3⟩ := hE
    rw [ite_eq_left (by decide)] at h
    exact way bc.symm h3 h
  | cond t e =>
    obtain ⟨rfl, h3, h4⟩ := hE
    rw [ite_eq_right (by decide), ite_eq_left (by decide)] at h
    split at h
    · rename_i h5
      dsimp only
      rw [way bc.symm h3 h5, way bc.symm h4 h]; rfl
    · cases h
  | exit =>
    subst hE
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at h
    have hb : behind = 0 := hbeh
    dsimp only
    rw [hb, ← zero, leaf]
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · rw [bne_iff_ne] at h; rw [beq_eq_false_iff_ne.mpr h]; rfl
    · have h := UInt32.le_iff_toNat_le.mp (of_decide_eq_true h)
      rw [bc] at h
      rw [decide_eq_true (show b0.toNat + (cost T i).toNat ≤ (planned T P n i).out from h)]
      cases P.calls.get! (get P.fn i).toNat == 0 <;> rfl
  | host r =>
    obtain ⟨rfl, h3⟩ := hE
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at h
    have hb : behind = 0 := hbeh
    dsimp only
    rw [hb, way (A := 0) rfl h3 h, ← zero]; rfl
  | callx r =>
    obtain ⟨rfl, h3⟩ := hE
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at h
    have hb : behind = 0 := hbeh
    split at h
    · cases h
    rename_i hcal
    rw [ite_eq_left (by decide)] at h
    split at h
    · rename_i hl
      have hcal : P.calls.get! (get P.fn i).toNat ≠ 0 := by simpa using hcal
      dsimp only
      rw [hb, way bc.symm h3 h, ← zero, leaf, test, decide_eq_true hl, beq_eq_false_iff_ne.mpr hcal]; rfl
    · cases h
  | call t r =>
    obtain ⟨rfl, h3, h4⟩ := hE
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at h
    have hb : behind = 0 := hbeh
    split at h
    · cases h
    rename_i hcal
    rw [ite_eq_right (by decide), ite_eq_left (by decide)] at h
    have hcal : P.calls.get! (get P.fn i).toNat ≠ 0 := by simpa using hcal
    split at h
    · rename_i ho
      have ho := UInt32.le_iff_toNat_le.mp ho
      rw [hcap] at ho
      have hown : (if (decide (blockAt a hs.size t < hs.size) && !ms[blockAt a hs.size t]!.test) = true then ms[blockAt a hs.size t]!.out else 0) =
          (ownOf P n wj).toNat := by
        rw [← h4]; unfold ownOf
        by_cases hlt : wj < n
        · have hlt' : wj.toNat < hs.size := by rw [← hn]; exact UInt32.lt_iff_toNat_lt.mp hlt
          rw [ite_eq_left hlt, decide_eq_true hlt', hms wj hlt', Bool.true_and]
          unfold planned; dsimp only
          by_cases hl : looks ≤ get P.run wj
          · rw [ite_eq_left hl, decide_eq_true hl]; rfl
          · rw [ite_eq_right hl, decide_eq_false hl]; rfl
        · rw [ite_eq_right hlt, decide_eq_false (by rw [← hn]; exact fun e => hlt (UInt32.lt_iff_toNat_lt.mpr e))]; rfl
      dsimp only
      rw [hown]
      generalize ownOf P n wj = own at ho h ⊢
      have hA : b0.toNat + (cost T i).toNat + own.toNat = (b0 + cost T i + own).toNat := by
        rw [UInt32.toNat_add, bc]; exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [hb, way hA h3 h, ← zero, leaf, beq_eq_false_iff_ne.mpr hcal]; rfl
    · cases h

/-- **A plan that `proposed` returns is right.** -/
theorem proposed_ok {ir : PackedIrProg} {hs : Array X64Stream.Header} {recs : ByteArray} (callee : Nat → Bool) (R : hs.size < 2 ^ 23 → Recs ir hs recs)
    (h : (proposed ir hs recs callee).size = hs.size) : check ir hs callee (hs.map (scanOf ir)) (proposed ir hs recs callee) = true := by
  unfold check
  dsimp only
  rw [Bool.and_eq_true]
  refine ⟨beq_iff_eq.mpr h, ?_⟩
  by_cases h0 : hs.size = 0
  · rw [h0]; rfl
  unfold proposed at h ⊢
  dsimp only at h ⊢
  have empty : (#[] : Array At).size ≠ hs.size := fun e => h0 e.symm
  split at h
  · exact absurd h empty
  rename_i hb
  rw [ite_eq_right hb]
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, Nat.not_le, Decidable.not_not] at hb
  obtain ⟨⟨⟨_, b1⟩, b2⟩, b3⟩ := hb
  have hn : hs.size.toUInt32.toNat = hs.size := Nat.mod_eq_of_lt (by omega)
  have R := R b2
  have hB := look_starts ir hs (by omega)
  have E := ends_spec b3 b2 R callee (entryPc := ir.entryPc.toUInt32) hB hs.size 0 (ByteArray.emptyWithCapacity (24 * hs.size)) (Nat.zero_add _) rfl
    fun q hq => absurd (UInt32.lt_iff_toNat_lt.mp hq) (Nat.not_lt_zero _)
  generalize Table.ends ir recs callee (Table.starts ir hs) hs.size.toUInt32 _ hs.size 0 _ = T at E h ⊢
  split at h
  · exact absurd h empty
  rename_i ht
  rw [ite_eq_right ht]
  have E := E.resolve_left fun e => ht (beq_iff_eq.mpr e)
  generalize Plan.tablesOf ir recs _ T _ = P at h ⊢
  have F := finish_spec (by omega) hs.size 0 (Array.mkEmpty hs.size) (Nat.zero_add _) (Nat.pos_of_ne_zero h0) rfl
    (fun q hq => absurd (UInt32.lt_iff_toNat_lt.mp hq) (Nat.not_lt_zero _)) h
  refine all_true _ fun i hi => ?_
  have ei : i.toUInt32.toNat = i := Nat.mod_eq_of_lt (by omega)
  have := right_ok hn b1 hB (fun q hq => (F q hq).2) (by omega) (E i.toUInt32 (by omega)) (F i.toUInt32 (by omega)).1
  rw [ei] at this
  rw [getElem!_pos (hs.map (scanOf ir)) i (by rw [Array.size_map]; exact hi), Array.getElem_map, ← getElem!_pos hs i hi]
  exact this

theorem proposed_congr {ir : PackedIrProg} {hs : Array X64Stream.Header} {r1 r2 : ByteArray} (callee : Nat → Bool) (R1 : hs.size < 2 ^ 23 → Recs ir hs r1)
    (R2 : hs.size < 2 ^ 23 → Recs ir hs r2) : proposed ir hs r1 callee = proposed ir hs r2 callee := by
  unfold proposed
  split
  · rfl
  · rename_i hb
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, Nat.not_le, Decidable.not_not] at hb
    have b2 := hb.1.2
    dsimp only
    have hn : hs.size.toUInt32.toNat = hs.size := Nat.mod_eq_of_lt (by omega)
    have t : ∀ (idx T : ByteArray), Plan.tablesOf ir r1 idx T hs.size.toUInt32 = Plan.tablesOf ir r2 idx T hs.size.toUInt32 := fun idx T => by
      unfold Plan.tablesOf
      dsimp only
      rw [ascending_congr b2 (R1 b2) (R2 b2) _ 0 0 (by rw [hn]; exact Nat.zero_add _)]
    rw [ends_congr b2 (R1 b2) (R2 b2) callee _ _ _ hs.size 0 _ (Nat.zero_add _), t]

/-- The plan for the blocks whose records a walk has left. -/
@[specialize callee] def checkedFrom (ir : PackedIrProg) (hs : Array X64Stream.Header) (recs : ByteArray) (callee : Nat → Bool) : Array At :=
  let ms := proposed ir hs recs callee
  if ms.size == hs.size then ms else plain ir hs

/-- **It is the plan of `checked`.** -/
theorem checked_eq {ir : PackedIrProg} {hs : Array X64Stream.Header} {recs : ByteArray} (callee : Nat → Bool) (R : hs.size < 2 ^ 23 → Recs ir hs recs) :
    checked ir hs callee = checkedFrom ir hs recs callee := by
  unfold checked checkedFrom make
  dsimp only
  rw [proposed_congr callee R (recsOf_ok ir)]
  by_cases h : (proposed ir hs (recsOf ir hs) callee).size = hs.size
  · rw [ite_eq_left (proposed_ok callee (recsOf_ok ir) h), ite_eq_left (beq_iff_eq.mpr h)]
  · have hc : check ir hs callee (hs.map (scanOf ir)) (proposed ir hs (recsOf ir hs) callee) = false := by
      unfold check; dsimp only; rw [beq_eq_false_iff_ne.mpr h]; rfl
    rw [hc, ite_eq_right Bool.false_ne_true, ite_eq_right (by rw [beq_iff_eq]; exact h)]

@[specialize callee] def checkedOwned (ir : PackedIrProg) (hs : Array X64Stream.Header) (callee : Nat → Bool) : Array At := checkedFrom ir hs (recsOf ir hs) callee

@[csimp] theorem checked_eq_owned : @checked = @checkedOwned := by
  funext ir hs callee; exact checked_eq callee (recsOf_ok ir)

#trjitt_verify_axioms checked_eq
#trjitt_verify_axioms checked_eq_owned

end Trjitt.Backend.X64Emit.Meter
