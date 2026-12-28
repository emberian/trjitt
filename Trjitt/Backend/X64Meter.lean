import Trjitt.Backend.MachPlan
import Trjitt.Backend.Partition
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

Seven words of eight for each block: what it costs, where control goes on inside the function, first and second, the callee, the units up to its first fault, how it
ends (0 `jump`, 1 `cond`, 2 `call`, 3 `host`, 4 `callx`, 5 `exit`), and whether a function starts there. Blocks are numbers below `n`,
and `n` is none. -/

open SlotWord (get put jump among)

namespace Table

/-- The number of the block that starts at `pc`, from a table that has it plus one. -/
@[inline] def look (idx : ByteArray) (n pc : UInt32) : UInt32 :=
  let v := get idx pc
  if v == 0 then n else v - 1

def starts (ir : PackedIrProg) (hs : Array X64Stream.Header) : ByteArray :=
  Nat.fold hs.size (fun i _ idx => put idx hs[i]!.startPc (i + 1).toUInt32) (ElfReloc.zeroByteArray (4 * (ir.numSlots + 1)))

@[inline] def fact (F : ByteArray) (i : UInt32) (w : UInt32) : UInt32 := get F (8 * i + w)
@[inline] def cost (F : ByteArray) (i : UInt32) : UInt32 := fact F i 0
@[inline] def fst (F : ByteArray) (i : UInt32) : UInt32 := fact F i 1
@[inline] def snd (F : ByteArray) (i : UInt32) : UInt32 := fact F i 2
@[inline] def into (F : ByteArray) (i : UInt32) : UInt32 := fact F i 3
@[inline] def sure (F : ByteArray) (i : UInt32) : UInt32 := fact F i 4
@[inline] def kind (F : ByteArray) (i : UInt32) : UInt32 := fact F i 5
@[inline] def entry (F : ByteArray) (i : UInt32) : Bool := fact F i 6 != 0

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

@[inline] def set5 (F : ByteArray) (i a b c sure kind : UInt32) : ByteArray :=
  put (put (put (put (put F (8 * i + 1) a) (8 * i + 2) b) (8 * i + 3) c) (8 * i + 4) sure) (8 * i + 5) kind

/-- Write down how block `i` ends, whose last operation is at `pc`. -/
@[inline] def setEnd (ir : PackedIrProg) (idx F : ByteArray) (n i pc endPc sure : UInt32) : ByteArray :=
  if pc == 0xffffffff then set5 F i (look idx n endPc) n n sure 0 else
  let lo := SlotWord.lo ir pc
  let tag := IrOpView.byte0 lo
  if tag == 11 || tag == 12 || tag == 13 || tag == 14 then set5 F i (look idx n (jump pc (IrOpView.half2 lo))) (look idx n endPc) n sure 1
  else if tag == 10 then set5 F i (look idx n (jump pc (IrOpView.half2 lo))) n n sure 0
  else if tag == 28 then set5 F i (look idx n (jump (pc + 1) (IrOpView.half2 lo))) (look idx n endPc) n sure 1
  else if tag == 16 then set5 F i (look idx n endPc) n n sure 3
  else match endOf (ir.getSlot pc.toNat) pc.toNat endPc.toNat with
    | .jump t => set5 F i (look idx n t.toUInt32) n n sure 0
    | .cond t e => set5 F i (look idx n t.toUInt32) (look idx n e.toUInt32) n sure 1
    | .call t r => set5 F i (look idx n r.toUInt32) n (look idx n t.toUInt32) sure 2
    | .host r => set5 F i (look idx n r.toUInt32) n n sure 3
    | .callx r => set5 F i (look idx n r.toUInt32) n n sure 4
    | .exit => set5 F i n n n sure 5

/-- The table of the blocks from `i` on. Nothing when a block is out of the range of the words. -/
@[specialize callee] def facts (ir : PackedIrProg) (hs : Array X64Stream.Header) (callee : Nat → Bool) (idx : ByteArray) (n : UInt32) : Nat → UInt32 → ByteArray → ByteArray
  | 0, _, F => F
  | k + 1, i, F =>
    let h := hs[i.toNat]!
    if h.startPc < 0x800000 && h.endPc < 0x800000 then
      let F := put F (8 * i) h.blockMaxCu
      let F := if callee h.startPc.toNat then put F (8 * i + 6) 1 else F
      let r := scanU ir h.endPc (h.endPc.toNat - h.startPc.toNat + 1) h.startPc 0 0
      facts ir hs callee idx n k (i + 1) (setEnd ir idx F n i (IrOpView.word0 r) h.endPc (IrOpView.word1 r))
    else .empty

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

/-- Whether the headers from `i` on are in the order of their slots. They are when nothing asked for another order. -/
def ascending (hs : Array X64Stream.Header) : Nat → Nat → UInt32 → Bool
  | 0, _, _ => true
  | k + 1, i, last =>
    let pc := hs[i]!.startPc
    if last < pc then ascending hs k (i + 1) pc else false

@[inline] def add (t : ByteArray) (i d : UInt32) : ByteArray := put t i (get t i + d)

/-- Loops, by position: which blocks a way leads back to, and at each position the change of how many loops are around it. Functions, by
    local edges. -/
def flow (n : UInt32) (fuel : Nat) (pos F : ByteArray) : Nat → UInt32 → ByteArray → ByteArray → ByteArray → (ByteArray × ByteArray) × ByteArray
  | 0, _, test, depth, up => ((test, depth), up)
  | k + 1, i, test, depth, up =>
    let a := fst F i
    let b := snd F i
    let here := get pos i
    let backA := a < n && get pos a ≤ here
    let backB := b < n && get pos b ≤ here
    let test := if backA then test.set! a.toNat 1 else test
    let test := if backB then test.set! b.toNat 1 else test
    let depth := if backA then add (add depth (get pos a) 1) (here + 1) 0xffffffff else depth
    let depth := if backB then add (add depth (get pos b) 1) (here + 1) 0xffffffff else depth
    let up := if a < n then linkU fuel up i a else up
    let up := if b < n then linkU fuel up i b else up
    flow n fuel pos F k (i + 1) test depth up

/-- At the root of each function whether it calls, and what all its blocks cost. `fn` has the root for each block. -/
def functions (F fn : ByteArray) : Nat → UInt32 → ByteArray → ByteArray → ByteArray × ByteArray
  | 0, _, calls, size => (calls, size)
  | k + 1, i, calls, size =>
    let r := get fn i
    let e := kind F i
    functions F fn k (i + 1) (if e == 2 || e == 4 then calls.set! r.toNat 1 else calls) (add size r (cost F i))

/-- Which blocks look whatever is around them: heads of loops (`test` comes with those), blocks that end in a `callx`, and entries of functions
    that call or cost more than `bound`. -/
def looksFirst (F fn calls size : ByteArray) : Nat → UInt32 → ByteArray → ByteArray
  | 0, _, test => test
  | k + 1, i, test =>
    looksFirst F fn calls size k (i + 1)
      (if kind F i == 4 || (entry F i && (calls.get! (get fn i).toNat != 0 || get size (get fn i) > 1024)) then test.set! i.toNat 1 else test)

@[inline] def get64 (b : ByteArray) (i : UInt32) : UInt64 := FastByteSlab.baReadU64LE b (SlotWord.off 3 i)
@[inline] def put64 (b : ByteArray) (i : UInt32) (v : UInt64) : ByteArray := FastByteSlab.baWriteU64LE b (SlotWord.off 3 i) v

/-- The blocks from position `k` on, in slot order: which ones look (`test`), the units since the last look (`run`), and roughly how often
    each runs, 0 for those that look (`weight`). `est` is what the ways that lead on say about it, `dep` how many loops are around. -/
def walk (n : UInt32) (F fn order pos size depth : ByteArray) : Nat → UInt32 → UInt32 → ByteArray → ByteArray → ByteArray → ByteArray → (ByteArray × ByteArray) × ByteArray
  | 0, _, _, test, run, _, weight => ((test, run), weight)
  | m + 1, k, dep, test, run, est, weight =>
    let i := get order k
    let c := cost F i
    let e := kind F i
    let j := into F i
    let own := if j < n && test.get! j.toNat == 0 then get size (get fn j) else 0
    let r := get run i
    let looks := test.get! i.toNat != 0 || r + c + own > 1024
    let before := if looks then 0 else r
    let test := if looks then test.set! i.toNat 1 else test
    let after := if e == 3 then 0 else before + c + own
    let dep := dep + get depth k
    let w := get64 est i
    let f := if w < 65536 && (w == 0 || entry F i) then 65536 else w
    let weight := if looks then weight else put64 weight i (f <<< (3 * (if dep < 4 then dep else 4)).toUInt64)
    let part : UInt64 := if e == 1 then (if f < 4 then 1 else f >>> 1) else f
    let a := fst F i
    let b := snd F i
    let onA := a < n && get pos a > k
    let onB := b < n && get pos b > k
    let run := if onA && get run a < after then put run a after else run
    let run := if onB && get run b < after then put run b after else run
    let est := if onA then put64 est a (get64 est a + part) else est
    let est := if onB then put64 est b (get64 est b + part) else est
    walk n F fn order pos size depth m (k + 1) dep test run est weight

/-- The blocks from `i` on that have a weight, one after the other, how many there are, and the largest weight. -/
def weighed (weight : ByteArray) : Nat → UInt32 → UInt32 → UInt64 → ByteArray → (UInt32 × UInt64) × ByteArray
  | 0, _, m, top, xs => ((m, top), xs)
  | k + 1, i, m, top, xs =>
    let w := get64 weight i
    if w == 0 then weighed weight k (i + 1) m top xs
    else weighed weight k (i + 1) (m + 1) (if top < w then w else top) (put xs m i)

/-- The blocks from `i` on without a weight go to `out` from place `m` on. -/
def light (weight : ByteArray) : Nat → UInt32 → UInt32 → ByteArray → ByteArray
  | 0, _, _, out => out
  | k + 1, i, m, out => if get64 weight i == 0 then light weight k (i + 1) (m + 1) (put out m i) else light weight k (i + 1) m out

@[inline] def digit (weight : ByteArray) (x : UInt32) (mask shift : UInt64) : UInt32 := ((get64 weight x >>> shift) &&& mask).toUInt32

/-- The numbers of `xs` from `i` on go to `out`, each to the place that `at_` has for its digit, and in the order they come. -/
def scatter (weight xs : ByteArray) (mask shift : UInt64) : Nat → UInt32 → ByteArray → ByteArray → ByteArray
  | 0, _, _, out => out
  | n + 1, i, at_, out =>
    let x := get xs i
    let b := digit weight x mask shift
    let k := get at_ b
    scatter weight xs mask shift n (i + 1) (put at_ b (k + 1)) (put out k x)

/-- How many of `xs` have each digit. -/
def digits (weight xs : ByteArray) (mask shift : UInt64) : Nat → UInt32 → ByteArray → ByteArray
  | 0, _, count => count
  | n + 1, i, count => digits weight xs mask shift n (i + 1) (add count (digit weight (get xs i) mask shift) 1)

/-- Where the numbers of each digit from `b` down begin when those of the larger digits come first. -/
def places : Nat → UInt32 → ByteArray → ByteArray
  | 0, _, count => count
  | b + 1, sum, count => places b (sum + get count b.toUInt32) (put count b.toUInt32 sum)

/-- Sorted by the `bits`-bit digits of the weight from the last on, the largest first; those of one weight stay in order. `top` is what is left of the
    largest weight. -/
def radix (weight : ByteArray) (bits : Nat) (m : Nat) : Nat → UInt64 → UInt64 → ByteArray → ByteArray
  | 0, _, _, xs => xs
  | fuel + 1, top, shift, xs =>
    if top == 0 then xs else
    let base := 1 <<< bits
    let mask := base.toUInt64 - 1
    let count := digits weight xs mask shift m 0 (ElfReloc.zeroByteArray (4 * base))
    -- one digit for all changes nothing
    let xs := if get count (digit weight (get xs 0) mask shift) == m.toUInt32 then xs
      else scatter weight xs mask shift m 0 (places base 0 count) (ElfReloc.zeroByteArray xs.size)
    radix weight bits m fuel (top >>> bits.toUInt64) (shift + bits.toUInt64) xs

/-- The blocks, the heaviest first and those of one weight by number. Many weights are 0, and those blocks are in order already. The table of
    digits is as large as the program allows; the kernel computes the plans of small ones. -/
def heaviest (weight : ByteArray) (n : Nat) : ByteArray :=
  let ((m, top), xs) := weighed weight n 0 0 0 (ElfReloc.zeroByteArray (4 * n))
  light weight n 0 m (radix weight (if n < 512 then 4 else 11) m.toNat 64 top 0 xs)

/- The proposal has two nodes for each block, its label `i` and its end `n + i`, and one for zero, `2 n`. A node is one word. The low half is the
   parent plus one, or zero at a root. The high half of an edge is its signed displacement. A root instead holds its rank and the distances to the
   lowest and highest members of its class. Both distances are at most `room`. -/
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

/-- Put the first endpoint `cost` units above the second. The zero-cost
    joins are the edge constraints. Later joins implement block release. -/
private def join (nodes : ByteArray) (x y : UInt32) (cost : Int32) : ByteArray :=
  let u := find nodes x
  let v := find nodes y
  let a := u.toUInt32
  let b := v.toUInt32
  if a == b then nodes else
  let o := delta v + cost - delta u
  let ra := get64 nodes a
  let rb := get64 nodes b
  let l := min (lower rb) (lower ra + o)
  let h := max (upper rb) (upper ra + o)
  if h - l > 400 then nodes else
  let r := (ra >>> 32).toUInt8
  let s := (rb >>> 32).toUInt8
  if r ≤ s then
    let new := root (if r == s then s+1 else s) l h
    let nodes := if new == rb then nodes else put64 nodes b new
    put64 nodes a (pair (b+1) o)
  else
    let new := root r (l-o) (h-o)
    let nodes := if new == ra then nodes else put64 nodes a new
    put64 nodes b (pair (a+1) (-o))

/-- What the ways of the blocks from `i` on ask for: both ends of a way agree, and the constant is 0 at the entries, behind calls, and at exits. -/
private def connect (first n : UInt32) (F : ByteArray) : Nat → UInt32 → ByteArray → ByteArray
  | 0, _, nodes => nodes
  | k+1, i, nodes =>
    let z := 2*n
    let a := fst F i
    let b := snd F i
    let a := if a < n then a else z
    let b := if b < n then b else z
    let e := kind F i
    let nodes := if i == first || entry F i then join nodes i z 0 else nodes
    let nodes := join nodes (n+i) (if e < 2 then a else z) 0
    let nodes := if e == 0 || e == 5 then nodes else if e == 1 then join nodes (n+i) b 0 else join nodes a z 0
    connect first n F k (i+1) nodes

/-- Lets the blocks of `sorted` from the `j`-th on run free, each unless its two ends are already known to differ otherwise or the constants around it
    would lie further apart than `room`. -/
private def release (F : ByteArray) (n : UInt32) (sorted : ByteArray) : Nat → UInt32 → ByteArray → ByteArray
  | 0, _, nodes => nodes
  | k+1, j, nodes =>
    let i := get sorted j
    let c := cost F i
    -- A difference larger than the entire class width cannot fit.
    release F n sorted k (j+1) (if c > 400 then nodes else join nodes (n+i) i (Int32.ofUInt32 c))

@[inline] private def phiAt (nodes : ByteArray) (zero : UInt64) (i : UInt32) : Int32 :=
  let u := find nodes i
  if u.toUInt32 == zero.toUInt32 then delta u - delta zero else delta u

/-- The plan of the blocks from `i` on. -/
private def finish (F fn : ByteArray) (n : UInt32) (nodes : ByteArray) (zero : UInt64) (test calls run size : ByteArray) : Nat → UInt32 → Array At → Array At
  | 0, _, out => out
  | k+1, i, out =>
    let a := phiAt nodes zero i
    -- A successful release makes this difference zero, including for
    -- endpoints already in the same class. No separate flag is needed.
    let charge := (a - phiAt nodes zero (n+i)).toInt + (cost F i).toNat
    let f := get fn i
    finish F fn n nodes zero test calls run size k (i+1)
      (out.push { phi := a.toInt, charge, test := test.get! i.toNat != 0, sure := (sure F i).toNat, run := (get run i).toNat, out := (get size f).toNat,
                  leaf := calls.get! f.toNat == 0 })

def propose (first n : UInt32) (F fn sorted test calls run size : ByteArray) : Array At :=
  let m := n.toNat
  let nodes := release F n sorted m 0 (connect first n F m 0 (ElfReloc.zeroByteArray (8 * (2*m+1))))
  finish F fn n nodes (find nodes (2*n)) test calls run size m 0 (Array.mkEmpty m)

end Forest

/-- Tables of `a`, `b` and `c` bytes. The loops change them one by one, so no two may be one array, and a call of its own keeps the compiler from
    finding that they are equal. -/
@[noinline] def scratch (a b c : Nat) : (ByteArray × ByteArray) × ByteArray :=
  ((ElfReloc.zeroByteArray a, ElfReloc.zeroByteArray b), ElfReloc.zeroByteArray c)

end Plan

open Plan Table in
/-- The proposal for the blocks of table `F`. -/
def propose (ir : PackedIrProg) (hs : Array X64Stream.Header) (idx F : ByteArray) : Array At :=
  let n := hs.size
  let w := n.toUInt32
  let ((order, pos), depth) := scratch (4 * n) (4 * n + 4) (4 * n + 4)
  let (order, pos) := if n != 0 && ascending hs (n - 1) 1 hs[0]!.startPc then (Partition.singles n 0 order, Partition.singles n 0 pos)
    else inOrder idx ir.numSlots 0 0 order pos
  let ((test, calls), up) := scratch n n (4 * n)
  let ((test, depth), up) := flow w (2 * n) pos F n 0 test depth (Partition.singles n 0 up)
  let ((run, size), est) := scratch (4 * n) (4 * n) (8 * n)
  let fn := Partition.flattenU n 0 up
  let (calls, size) := functions F fn n 0 calls size
  let test := looksFirst F fn calls size n 0 test
  let ((test, run), weight) := walk w F fn order pos size depth n 0 0 test run est (ElfReloc.zeroByteArray (8 * n))
  Forest.propose (look idx w ir.entryPc.toUInt32) w F fn (heaviest weight n) test calls run size

/-- The table of all blocks, or nothing. -/
@[inline] def tableOf (ir : PackedIrProg) (hs : Array X64Stream.Header) (callee : Nat → Bool) (idx : ByteArray) : ByteArray :=
  if ir.numSlots < 0x800000 && hs.size < 0x800000 && ir.slots.size % 16 == 0 then Table.facts ir hs callee idx hs.size.toUInt32 hs.size 0 (ElfReloc.zeroByteArray (32 * hs.size)) else .empty

/-- A proposal for the meter checker. -/
@[irreducible] def make (ir : PackedIrProg) (hs : Array X64Stream.Header) (callee : Nat → Bool)
    (_ends : Array (End × Nat)) : Array At :=
  let idx := Table.starts ir hs
  let F := tableOf ir hs callee idx
  if F.size == 0 then #[] else propose ir hs idx F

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

/-! ### The check over the words -/

/-- The way to block `j`. -/
@[inline] def stepTo (ms : Array At) (n : Nat) (m : At) (behind : Int) (j : UInt32) (after : Nat) : Bool :=
  let j := j.toNat
  if j < n then
    let k := ms[j]!
    k.phi == behind && k.out == m.out && k.leaf == m.leaf && k.room after
  else behind == 0

open Table in
/-- `blockOk`, by the table of the blocks. -/
def blockOkU (ir : PackedIrProg) (hs : Array X64Stream.Header) (callee : Nat → Bool) (ms : Array At) (idx F : ByteArray) (i : Nat) : Bool :=
  let n := hs.size
  let w := i.toUInt32
  let h := hs[i]!
  let m := ms[i]!
  let cost := h.blockMaxCu.toNat
  let behind : Int := m.phi - m.charge + cost
  let before := if m.test then 0 else m.run
  let starts := callee h.startPc.toNat
  (look idx n.toUInt32 h.startPc).toNat == i && m.sure == (sure F w).toNat && decide (0 < cost) && decide (before + cost ≤ bound) &&
  decide (m.phi.natAbs ≤ reach) && decide (m.charge.natAbs ≤ reach) &&
  decide (m.out ≤ 255 * ir.numSlots) &&
  (!(starts || h.startPc.toNat == ir.entryPc) || m.phi == 0) &&
  (!starts || m.test || (m.leaf && decide (m.out ≤ bound))) &&
  let e := kind F w
  if e == 0 then stepTo ms n m behind (fst F w) (before + cost)
  else if e == 1 then stepTo ms n m behind (fst F w) (before + cost) && stepTo ms n m behind (snd F w) (before + cost)
  else if e == 2 then
    let j := (into F w).toNat
    let own := if j < n && !ms[j]!.test then ms[j]!.out else 0
    !m.leaf && behind == 0 && stepTo ms n m behind (fst F w) (before + cost + own)
  else if e == 3 then behind == 0 && stepTo ms n m behind (fst F w) 0
  else if e == 4 then !m.leaf && m.test && behind == 0 && stepTo ms n m behind (fst F w) (before + cost)
  else behind == 0 && (!m.leaf || decide (before + cost ≤ m.out))

/-- One table of the blocks for the proposal and for the check. -/
@[specialize callee] def checkedOwned (ir : PackedIrProg) (hs : Array X64Stream.Header) (callee : Nat → Bool) : Array At :=
  let idx := Table.starts ir hs
  let F := tableOf ir hs callee idx
  if F.size == 0 then (if hs.size == 0 then #[] else plain ir hs) else
  let ms := propose ir hs idx F
  if ms.size == hs.size && Nat.all hs.size (fun i _ => blockOkU ir hs callee ms idx F i) then ms else plain ir hs

/-! ### The words are the numbers -/

open Table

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

/-- How the table says that a block ends: `B` numbers the blocks by their slots. -/
def EndAs (F : ByteArray) (i : UInt32) (B : Nat → Nat) : End → Prop
  | .jump t => kind F i = 0 ∧ (fst F i).toNat = B t
  | .cond t e => kind F i = 1 ∧ (fst F i).toNat = B t ∧ (snd F i).toNat = B e
  | .call t r => kind F i = 2 ∧ (fst F i).toNat = B r ∧ (into F i).toNat = B t
  | .host r => kind F i = 3 ∧ (fst F i).toNat = B r
  | .callx r => kind F i = 4 ∧ (fst F i).toNat = B r
  | .exit => kind F i = 5

/-- The table says of block `i` what the scan does. -/
def Says (F : ByteArray) (i : UInt32) (B : Nat → Nat) (es : End × Nat) : Prop := (sure F i).toNat = es.2 ∧ EndAs F i B es.1

theorem word_at {i w : UInt32} (hi : i.toNat < 2 ^ 23) (hw : w.toNat < 8) : (8 * i + w).toNat = 8 * i.toNat + w.toNat := by
  rw [UInt32.toNat_add, UInt32.toNat_mul, show (8 : UInt32).toNat = 8 from rfl]; omega

theorem word_ne {i j w v : UInt32} (hi : i.toNat < 2 ^ 23) (hj : j.toNat < 2 ^ 23) (hw : w.toNat < 8) (hv : v.toNat < 8) (h : i ≠ j ∨ w ≠ v) : 8 * i + w ≠ 8 * j + v := fun e => by
  have e := congrArg UInt32.toNat e
  rw [word_at hi hw, word_at hj hv] at e
  rcases h with h | h
  · exact h (UInt32.toNat_inj.mp (by omega))
  · exact h (UInt32.toNat_inj.mp (by omega))

theorem set5_size (F : ByteArray) (i a b c s k : UInt32) : (set5 F i a b c s k).size = F.size := by unfold set5; simp only [put_size]

theorem set5_self {F : ByteArray} {i : UInt32} (hi : i.toNat < 2 ^ 23) (hs : 32 * i.toNat + 32 ≤ F.size) (a b c s k : UInt32) :
    fst (set5 F i a b c s k) i = a ∧ snd (set5 F i a b c s k) i = b ∧ into (set5 F i a b c s k) i = c ∧ sure (set5 F i a b c s k) i = s ∧ kind (set5 F i a b c s k) i = k := by
  have n : ∀ w v : UInt32, w.toNat < 8 → v.toNat < 8 → w ≠ v → 8 * i + w ≠ 8 * i + v := fun w v h1 h2 h3 => word_ne hi hi h1 h2 (.inr h3)
  have z : ∀ (G : ByteArray) (w : UInt32), G.size = F.size → w.toNat < 8 → 4 * (8 * i + w).toNat + 4 ≤ G.size := fun G w h1 h2 => by rw [word_at hi h2, h1]; omega
  unfold fst snd into sure kind fact set5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [get_put_ne (n _ _ (by decide) (by decide) (by decide)), get_put_ne (n _ _ (by decide) (by decide) (by decide)), get_put_ne (n _ _ (by decide) (by decide) (by decide)),
      get_put_ne (n _ _ (by decide) (by decide) (by decide)), get_put_self (z _ _ rfl (by decide))]
  · rw [get_put_ne (n _ _ (by decide) (by decide) (by decide)), get_put_ne (n _ _ (by decide) (by decide) (by decide)), get_put_ne (n _ _ (by decide) (by decide) (by decide)),
      get_put_self (z _ _ (by simp only [put_size]) (by decide))]
  · rw [get_put_ne (n _ _ (by decide) (by decide) (by decide)), get_put_ne (n _ _ (by decide) (by decide) (by decide)), get_put_self (z _ _ (by simp only [put_size]) (by decide))]
  · rw [get_put_ne (n _ _ (by decide) (by decide) (by decide)), get_put_self (z _ _ (by simp only [put_size]) (by decide))]
  · rw [get_put_self (z _ _ (by simp only [put_size]) (by decide))]

/-- Two tables with the same words for block `j`. -/
def Alike (F G : ByteArray) (j : UInt32) : Prop := ∀ w : UInt32, w.toNat < 8 → fact G j w = fact F j w

theorem Alike.put {F G : ByteArray} {i j : UInt32} (h : Alike F G j) (hi : i.toNat < 2 ^ 23) (hj : j.toNat < 2 ^ 23) (hne : i ≠ j) {w : UInt32} (hw : w.toNat < 8) (v : UInt32) :
    Alike F (put G (8 * i + w) v) j := fun w' h' => by
  unfold fact; rw [get_put_ne (word_ne hi hj hw h' (.inl hne))]; exact h w' h'

theorem Alike.says {F G : ByteArray} {j : UInt32} (h : Alike F G j) {B : Nat → Nat} {es : End × Nat} (H : Says F j B es) : Says G j B es := by
  have h1 : fst G j = fst F j := h 1 (by decide)
  have h2 : snd G j = snd F j := h 2 (by decide)
  have h3 : into G j = into F j := h 3 (by decide)
  have h4 : sure G j = sure F j := h 4 (by decide)
  have h5 : kind G j = kind F j := h 5 (by decide)
  unfold Says EndAs at *
  rw [h1, h2, h3, h4, h5]; exact H

theorem alike_set5 {F : ByteArray} {i j : UInt32} (hi : i.toNat < 2 ^ 23) (hj : j.toNat < 2 ^ 23) (hne : i ≠ j) (a b c s k : UInt32) : Alike F (set5 F i a b c s k) j :=
  ((((Alike.put (F := F) (G := F) (fun _ _ => rfl) hi hj hne (by decide) a).put hi hj hne (by decide) b).put hi hj hne (by decide) c).put hi hj hne (by decide) s).put hi hj hne (by decide) k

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

theorem setEnd_spec {ir : PackedIrProg} (hz : ir.slots.size % 16 = 0) {idx F : ByteArray} {n i endPc : UInt32} {r : UInt64} {B : Nat → Nat} (hB : ∀ pc : UInt32, (look idx n pc).toNat = B pc.toNat)
    (hi : i.toNat < 2 ^ 23) (hs : 32 * i.toNat + 32 ≤ F.size) (he : endPc.toNat < 2 ^ 23) (hp : IrOpView.word0 r = 0xffffffff ∨ (IrOpView.word0 r).toNat < 2 ^ 23) :
    (setEnd ir idx F n i (IrOpView.word0 r) endPc (IrOpView.word1 r)).size = F.size ∧ Says (setEnd ir idx F n i (IrOpView.word0 r) endPc (IrOpView.word1 r)) i B (ended ir endPc r) ∧
      ∀ j : UInt32, j.toNat < 2 ^ 23 → i ≠ j → Alike F (setEnd ir idx F n i (IrOpView.word0 r) endPc (IrOpView.word1 r)) j := by
  unfold ended
  generalize IrOpView.word1 r = s
  generalize IrOpView.word0 r = pc at hp
  have hB' : ∀ t : Nat, t < 2 ^ 32 → (look idx n t.toUInt32).toNat = B t := fun t ht => by rw [hB]; congr 1; exact Nat.mod_eq_of_lt ht
  -- one way to write it down
  have key : ∀ (a b c k : UInt32) (e : End), (fst (set5 F i a b c s k) i = a → snd (set5 F i a b c s k) i = b → into (set5 F i a b c s k) i = c → kind (set5 F i a b c s k) i = k →
      EndAs (set5 F i a b c s k) i B e) → (set5 F i a b c s k).size = F.size ∧ Says (set5 F i a b c s k) i B (e, s.toNat) ∧
        ∀ j : UInt32, j.toNat < 2 ^ 23 → i ≠ j → Alike F (set5 F i a b c s k) j := fun a b c k e h => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := set5_self hi hs a b c s k
    exact ⟨set5_size .., ⟨congrArg UInt32.toNat h4, h h1 h2 h3 h5⟩, fun j hj hne => alike_set5 hi hj hne a b c s k⟩
  unfold setEnd
  by_cases hff : pc = 0xffffffff
  · rw [ite_eq_left (beq_iff_eq.mpr hff), ite_eq_left hff]
    exact key _ _ _ _ _ fun h1 _ _ h4 => ⟨h4, by rw [h1]; exact hB _⟩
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
      simp only [Bool.or_eq_true, beq_iff_eq] at ht
      rcases ht with ((t | t) | t) | t <;> rw [t] <;> rfl
    rw [e]
    exact key _ _ _ _ _ fun h1 h2 _ h4 => ⟨h4, by rw [h1, hB, jt], by rw [h2, hB]⟩
  split
  · rename_i ht
    have e : endOf (ir.getSlot pc.toNat) pc.toNat endPc.toNat = .jump (jumpTargetPc pc.toNat (Int16.ofUInt16 (IrOpView.half2 lo))) := by
      rw [hw]; unfold IrOpView.decodeSlot; rw [beq_iff_eq.mp ht]; rfl
    rw [e]
    exact key _ _ _ _ _ fun h1 _ _ h4 => ⟨h4, by rw [h1, hB, jt]⟩
  split
  · rename_i ht
    have e : endOf (ir.getSlot pc.toNat) pc.toNat endPc.toNat = .cond (jumpTargetPc (pc.toNat + 1) (Int16.ofUInt16 (IrOpView.half2 lo))) endPc.toNat := by
      rw [hw]; unfold IrOpView.decodeSlot; rw [beq_iff_eq.mp ht]; rfl
    rw [e]
    exact key _ _ _ _ _ fun h1 h2 _ h4 => ⟨h4, by rw [h1, hB, jt'], by rw [h2, hB]⟩
  split
  · rename_i ht
    have e : endOf (ir.getSlot pc.toNat) pc.toNat endPc.toNat = .host endPc.toNat := by
      rw [hw]; unfold IrOpView.decodeSlot; rw [beq_iff_eq.mp ht]; rfl
    rw [e]
    exact key _ _ _ _ _ fun h1 _ _ h4 => ⟨h4, by rw [h1, hB]⟩
  · have hl := endOf_lt (ir.getSlot pc.toNat) hp he
    generalize endOf (ir.getSlot pc.toNat) pc.toNat endPc.toNat = e at hl
    cases e with
    | jump t => exact key _ _ _ _ _ fun h1 _ _ h4 => ⟨h4, by rw [h1, hB' _ hl]⟩
    | cond t e => exact key _ _ _ _ _ fun h1 h2 _ h4 => ⟨h4, by rw [h1, hB' _ hl.1], by rw [h2, hB' _ hl.2]⟩
    | call t r => exact key _ _ _ _ _ fun h1 _ h3 h4 => ⟨h4, by rw [h1, hB' _ hl.2], by rw [h3, hB' _ hl.1]⟩
    | host r => exact key _ _ _ _ _ fun h1 _ _ h4 => ⟨h4, by rw [h1, hB' _ hl]⟩
    | callx r => exact key _ _ _ _ _ fun h1 _ _ h4 => ⟨h4, by rw [h1, hB' _ hl]⟩
    | exit => exact key _ _ _ _ _ fun _ _ _ h4 => h4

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

/-- **The table of the blocks.** -/
theorem facts_spec {ir : PackedIrProg} (hz : ir.slots.size % 16 = 0) {hs : Array X64Stream.Header} (hn : hs.size < 2 ^ 23) (callee : Nat → Bool) {idx : ByteArray} {n : UInt32}
    {B : Nat → Nat} (hB : ∀ pc : UInt32, (look idx n pc).toNat = B pc.toNat) :
    ∀ (k : Nat) (i : UInt32) (F : ByteArray), i.toNat + k = hs.size → F.size = 32 * hs.size → (∀ j : UInt32, j < i → Says F j B (scanOf ir hs[j.toNat]!)) →
      (Table.facts ir hs callee idx n k i F).size = 0 ∨ ∀ j : UInt32, j.toNat < hs.size → Says (Table.facts ir hs callee idx n k i F) j B (scanOf ir hs[j.toNat]!)
  | 0, i, F, hk, _, hI => .inr fun j hj => hI j (UInt32.lt_iff_toNat_lt.mpr (by omega))
  | k + 1, i, F, hk, hF, hI => by
    unfold Table.facts
    dsimp only
    split
    · rename_i hb
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hb
      have h1 : hs[i.toNat]!.startPc.toNat < 2 ^ 23 := UInt32.lt_iff_toNat_lt.mp hb.1
      have h2 : hs[i.toNat]!.endPc.toNat < 2 ^ 23 := UInt32.lt_iff_toNat_lt.mp hb.2
      have hi : i.toNat < 2 ^ 23 := by omega
      have e0 : 8 * i = 8 * i + 0 := by simp
      generalize hG : (if callee hs[i.toNat]!.startPc.toNat = true then put (put F (8 * i) hs[i.toNat]!.blockMaxCu) (8 * i + 6) 1 else put F (8 * i) hs[i.toNat]!.blockMaxCu) = G
      have Gs : G.size = F.size := by rw [← hG]; split <;> simp only [put_size]
      have Ga : ∀ j : UInt32, j.toNat < 2 ^ 23 → i ≠ j → Alike F G j := fun j hj hne => by
        have a := Alike.put (F := F) (G := F) (fun _ _ => rfl) hi hj hne (w := 0) (by decide) hs[i.toNat]!.blockMaxCu
        rw [← e0] at a
        rw [← hG]
        split
        · exact a.put hi hj hne (by decide) 1
        · exact a
      obtain ⟨s1, s2, s3⟩ := setEnd_spec (ir := ir) hz (F := G) (r := scanU ir hs[i.toNat]!.endPc (hs[i.toNat]!.endPc.toNat - hs[i.toNat]!.startPc.toNat + 1) hs[i.toNat]!.startPc 0 0)
        hB hi (by rw [Gs, hF]; omega) h2 (scanU_last ir h2 _ _ _ _ h1)
      have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by change i.toNat + 1 < _; omega)
      refine facts_spec hz hn callee hB k (i + 1) _ (by rw [hi1]; omega) (by rw [s1, Gs, hF]) fun j hj => ?_
      have hj := UInt32.lt_iff_toNat_lt.mp hj
      rw [hi1] at hj
      by_cases e : i = j
      · subst e
        have := scanU_spec hz h2 (hs[i.toNat]!.endPc.toNat - hs[i.toNat]!.startPc.toNat + 1) hs[i.toNat]!.startPc 0 0 none h1 (by change 0 + _ < _; omega) (fun _ => rfl)
          (fun h => absurd rfl h) fun _ => trivial
        rw [← this] at s2; exact s2
      · have hlt : j.toNat < i.toNat := by have : i.toNat ≠ j.toNat := fun h => e (UInt32.toNat_inj.mp h); omega
        exact (s3 j (by omega) e).says ((Ga j (by omega) e).says (hI j (UInt32.lt_iff_toNat_lt.mpr hlt)))
    · exact .inl rfl

theorem blockOkU_eq {ir : PackedIrProg} {hs : Array X64Stream.Header} {callee : Nat → Bool} {ms : Array At} {idx F : ByteArray} {a : Array Nat} {i : Nat}
    (hB : ∀ pc : UInt32, (look idx hs.size.toUInt32 pc).toNat = blockAt a hs.size pc.toNat) {es : End × Nat} (H : Says F i.toUInt32 (blockAt a hs.size) es) :
    blockOkU ir hs callee ms idx F i = blockOk ir hs callee ms a es i := by
  obtain ⟨e, s⟩ := es
  obtain ⟨h1, h2⟩ := H
  have h1 : (sure F i.toUInt32).toNat = s := h1
  have st : ∀ {j : UInt32} {t : Nat} (m : At) (behind : Int) (after : Nat), j.toNat = blockAt a hs.size t → stepTo ms hs.size m behind j after = stepOk ms a hs.size m behind t after :=
    fun m behind after h => by unfold stepTo stepOk; rw [h]
  unfold blockOkU blockOk
  dsimp only
  rw [hB, h1]
  congr 1
  cases e with
  | jump t => obtain ⟨k, h3⟩ := h2; rw [k, st _ _ _ h3]; rfl
  | cond t e => obtain ⟨k, h3, h4⟩ := h2; rw [k, st _ _ _ h3, st _ _ _ h4]; rfl
  | call t r => obtain ⟨k, h3, h4⟩ := h2; rw [k, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), st _ _ _ h3, h4]
  | host r => obtain ⟨k, h3⟩ := h2; rw [k, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), st _ _ _ h3]
  | callx r => obtain ⟨k, h3⟩ := h2; rw [k, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), st _ _ _ h3]
  | exit => have k : kind F i.toUInt32 = 5 := h2; rw [k, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]

theorem all_congr : ∀ (n : Nat) {f g : (i : Nat) → i < n → Bool}, (∀ i h, f i h = g i h) → Nat.all n f = Nat.all n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by unfold Nat.all; rw [h, all_congr n fun i hi => h i (by omega)]

@[csimp] theorem checked_eq_owned : @checked = @checkedOwned := by
  funext ir hs callee
  unfold checked checkedOwned make
  dsimp only
  generalize hF : tableOf ir hs callee (Table.starts ir hs) = F
  by_cases h0 : (F.size == 0) = true
  · rw [ite_eq_left h0, ite_eq_left h0]
    unfold check
    by_cases hz : hs.size = 0
    · have hc : ((#[] : Array At).size == hs.size && Nat.all hs.size (fun i _ => blockOk ir hs callee #[] (index ir hs) (hs.map (scanOf ir))[i]! i)) = true := by
        rw [hz]; rfl
      dsimp only
      rw [ite_eq_left hc, ite_eq_left (beq_iff_eq.mpr hz)]
    · have hc : ((#[] : Array At).size == hs.size) = false := beq_eq_false_iff_ne.mpr fun e => hz e.symm
      dsimp only
      rw [hc, Bool.false_and, ite_eq_right Bool.false_ne_true, ite_eq_right (by rw [beq_iff_eq]; exact hz)]
  · rw [ite_eq_right h0, ite_eq_right h0]
    generalize propose ir hs (Table.starts ir hs) F = ms
    have key : check ir hs callee (hs.map (scanOf ir)) ms = (ms.size == hs.size && Nat.all hs.size fun i _ => blockOkU ir hs callee ms (Table.starts ir hs) F i) := by
      unfold check
      dsimp only
      congr 1
      unfold tableOf at hF
      split at hF
      · rename_i hb
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
        have hB := look_starts ir hs (by omega)
        have hf := facts_spec hb.2 hb.1.2 callee hB hs.size 0 (ElfReloc.zeroByteArray (32 * hs.size)) (Nat.zero_add _) (ElfReloc.zeroByteArray_size _)
          fun j hj => absurd (UInt32.lt_iff_toNat_lt.mp hj) (Nat.not_lt_zero _)
        rw [hF] at hf
        have hf := hf.resolve_left fun h => h0 (beq_iff_eq.mpr h)
        refine all_congr _ fun i hi => ?_
        have ei : i.toUInt32.toNat = i := Nat.mod_eq_of_lt (by omega)
        have := hf i.toUInt32 (by rw [ei]; exact hi)
        rw [ei] at this
        rw [blockOkU_eq hB this, getElem!_pos (hs.map (scanOf ir)) i (by rw [Array.size_map]; exact hi), Array.getElem_map, getElem!_pos hs i hi]
      · rw [← hF] at h0; exact absurd rfl h0
    rw [key]

#trjitt_verify_axioms checked_eq_owned

end Trjitt.Backend.X64Emit.Meter
