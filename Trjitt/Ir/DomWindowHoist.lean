import Trjitt.AxiomGate
import Trjitt.FastByteSlab
import Trjitt.ArenaSlabs
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedCodec
import Trjitt.Ir.PackedSem
import Trjitt.Ir.OpMeta
import Trjitt.Ir.CfgSummary
import Trjitt.Ir.PassBase
import Trjitt.Ir.Passes
import Trjitt.Ir.ArenaPasses
import Trjitt.Backend.MachPlan

/-!
# RPO Immediate Dominators & Whole-Block / Dominator Window Hoisting (`Trjitt.Ir.DomWindowHoist`)

Eliminates redundant `WindowGuardPlan` slice splits inside basic blocks and aligns `.fastWin*`
`(winSlot, minOff)` coordinates across Cooper–Harvey–Kennedy RPO dominator chains before macro
fusion (`MacroRules.macroAndBranchFusionPass`):

1. **Cooper–Harvey–Kennedy RPO Immediate Dominator Tree (`computeRpoIdom`):**
   - Computes intra-function block successors, per-block modified-register `UInt16` bitmasks
     (`blockDefMask`, treating `.callImm`/`.callReg`/`.callSyscall` as `callClobberMask = 0x003F`
     so callee-saved `r6..r9` stay live across calls), a flat CSR predecessor graph via
     `ArenaSlabs.CsrPreds.build2`, iterative explicit-stack RPO order, virtual-super-root CHK
     immediate dominators (`idom`, `noBlockId = 0xFFFFFFFF` for function roots and multi-entry
     joins), and exact unmodified-register edge masks `domCleanMask[b]` along all CFG paths from
     `exit(idom[b])` to `entry(b)`.
   - All per-block tables live in flat unboxed little-endian `ByteArray` slabs accessed via
     `FastByteSlab` (`baReadU32LE` / `baWriteU32LE` / `baReadU16LE` / `baWriteU16LE`), using
     strictly total structurally-recursive `Nat` loops (`0` `partial`, `0` `Lean.Loop`, 100%
     kernel-reducible).
2. **Whole-Block & RPO-Dominator Window Span Unification (`rewriteDomWindows`):**
   - Groups `.fastWinLoad` / `.fastWinStoreReg` / `.fastWinStoreImm` across maximal unmodified
     segments per base register `r0..r9` inside each basic block (freely crossing unrelated ALU,
     `.fastFrame*`, and other-base accesses) AND merges segments along RPO dominator chains
     `d = idom[b] →* b` whenever `r ∈ domCleanMask[b]` and `maxEnd_union - minOff_union ≤ 65535`.
   - Assigns conflict-free dual-window slots `ws' ∈ {0, 1}` in RPO dominator order so interleaved
     two-base regions (e.g. source/destination accounts) collapse into a single `MachSlice`
     (`.guarded1` / `.guarded2`) and dominated children inherit identical `(ws', minOff_union)`.
3. **Universal Lockstep Bisimulation (`WinReindexRel` & `domWindowHoistPass`):**
   - Proves `WinReindexRel p2 p1 → PackedIrStateValid st → stepPackedIr p2 sys st = stepPackedIr p1 sys st`
     via `execFastWinLoad_eq_load` / `execFastWinStore_eq_store`, lifts via `packedStepSim_of_lockstep`
     and fuel induction to `domWindowHoistPass : VerifiedPackedPass packedSemantics.runFuel`, and
     exports `optimizePackedCoreHoisted` and `optimizePackedArenaHoisted`.

Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO custom `axiom`,
ZERO `bv_decide`, ZERO `native_decide`, ZERO `Array (Option ...)`, ZERO runtime validators.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf
open Trjitt.FastByteSlab
open Trjitt.ArenaSlabs
open Trjitt.Backend
open Trjitt.Ir.ArenaPasses

/-! ## 0. Total Kernel-Reducible Range-Loop Combinators -/

@[inline] private def forRangeGo {α : Type} (f : Nat → α → α) : Nat → Nat → α → α
  | 0, _, acc => acc
  | rem + 1, i, acc => forRangeGo f rem (i + 1) (f i acc)

@[inline] private def forRange {α : Type} (n : Nat) (init : α) (f : Nat → α → α) : α :=
  forRangeGo f n 0 init

@[inline] private def forRangeFrom {α : Type} (start stop : Nat) (init : α) (f : Nat → α → α) : α :=
  forRangeGo f (stop - start) start init

/-! ## 1. Cooper–Harvey–Kennedy RPO Immediate Dominators & Unmodified-Register Masks -/

/-- Unboxed Cooper–Harvey–Kennedy RPO immediate-dominator tree and per-block register-clobber
    summary. Every per-block table is stored in a flat little-endian `ByteArray` slab. -/
structure RpoDomInfo where
  numBlocks    : Nat
  rpoOrder     : ByteArray -- `4 * numBlocks` B: `UInt32` LE block IDs in RPO order
  rpoPos       : ByteArray -- `4 * numBlocks` B: `UInt32` LE 1-based RPO rank (`1..numBlocks`)
  idom         : ByteArray -- `4 * numBlocks` B: `UInt32` LE immediate dominator (`noBlockId` for roots/multi-entry)
  blockDefMask : ByteArray -- `2 * numBlocks` B: `UInt16` LE bitmask of registers `r0..r10` written in block `b`
  domCleanMask : ByteArray -- `2 * numBlocks` B: `UInt16` LE bitmask of `r0..r9` unmodified on all paths `exit(idom[b]) →* entry(b)`
  hasCallReg   : Bool
  deriving Inhabited

namespace RpoDomInfo

/-- `O(1)` lookup of the `idx`-th basic block in Reverse Post-Order (`noBlockId` if OOB). -/
@[inline] def getRpoBlock (d : RpoDomInfo) (idx : Nat) : UInt32 :=
  if idx < d.numBlocks && 4 * idx + 4 ≤ d.rpoOrder.size then
    baReadU32LE d.rpoOrder (4 * idx)
  else noBlockId

/-- `O(1)` lookup of 1-based RPO position for block `b` (`0` if OOB). -/
@[inline] def getRpoPos (d : RpoDomInfo) (b : Nat) : UInt32 :=
  if b < d.numBlocks && 4 * b + 4 ≤ d.rpoPos.size then
    baReadU32LE d.rpoPos (4 * b)
  else 0

/-- `O(1)` lookup of immediate dominator block ID for block `b` (`noBlockId` for roots / multi-entry joins). -/
@[inline] def getIdom (d : RpoDomInfo) (b : Nat) : UInt32 :=
  if b < d.numBlocks && 4 * b + 4 ≤ d.idom.size then
    baReadU32LE d.idom (4 * b)
  else noBlockId

/-- `O(1)` lookup of `UInt16` modified-register bitmask (`r0..r10`) for block `b`. -/
@[inline] def getBlockDefMask (d : RpoDomInfo) (b : Nat) : UInt16 :=
  if b < d.numBlocks && 2 * b + 2 ≤ d.blockDefMask.size then
    baReadU16LE d.blockDefMask (2 * b)
  else allRegsMask

/-- `O(1)` lookup of `UInt16` unmodified-register bitmask (`r0..r9`) along all paths `exit(idom[b]) →* entry(b)`. -/
@[inline] def getDomCleanMask (d : RpoDomInfo) (b : Nat) : UInt16 :=
  if b < d.numBlocks && 2 * b + 2 ≤ d.domCleanMask.size then
    baReadU16LE d.domCleanMask (2 * b)
  else 0

/-- Whether base register `r ∈ 0..9` is unmodified on all CFG paths from `exit(idom[b])` to `entry(b)`. -/
@[inline] def isRegCleanFromIdom (d : RpoDomInfo) (b : Nat) (r : Reg) : Bool :=
  r.toNat < 10 && ((d.getDomCleanMask b &&& ((1 : UInt16) <<< r.toUInt16)) != 0)

end RpoDomInfo

/-- Bitmask of window-eligible base registers `r0..r9` (excluding frame pointer `r10`). -/
abbrev winRegsMask : UInt16 := 0x03FF

/-- Sentinel segment / group ID (`0xFFFFFFFF`). -/
abbrev noSegId : UInt32 := 0xFFFFFFFF

/-- Lightweight leader partition `CfgSummary` (block bounds + `pcToBlock` only; zero liveness fixpoint). -/
def buildFastDomCfg (p : PackedIrProg) : CfgSummary :=
  let n := p.numSlots
  let (starts, ends, p2b) := partitionBlocksLoop p n 0 #[] #[] (zeroByteArray (4 * n))
  { numBlocks        := starts.size
    blockStart       := starts
    blockEnd         := ends
    pcToBlock        := p2b
    rpoOrder         := #[]
    predCount        := ByteArray.empty
    singlePred       := ByteArray.empty
    liveIn           := ByteArray.empty
    liveOut          := ByteArray.empty
    hasInternalCalls := false
    hasSyscalls      := false
    hasCallReg       := false }

/-- Scan one basic block `[cur, endPc)` to collect its intra-function CFG successors `(s0, s1)`,
    optional `callImm` callee block ID, modified-register `UInt16` bitmask, and `callReg` flag. -/
private def scanDomBlockInfo (p : PackedIrProg) (cfg : CfgSummary) :
    Nat → Nat → Nat → UInt16 → Bool →
    UInt32 × UInt32 × UInt32 × UInt16 × Bool
  | 0, _, endPc, defM, hcr =>
    (cfg.blockOfPc endPc, noBlockId, noBlockId, defM, hcr)
  | fuel + 1, cur, endPc, defM, hcr =>
    if cur < endPc then
      let op := p.getSlot cur
      let stride := op.slotStride
      let nextPc := cur + stride
      let defM' := defM ||| op.defRegMask
      match op with
      | .ja off =>
        (cfg.blockOfPc (jumpTargetPc cur off), noBlockId, noBlockId, defM', hcr)
      | .jcc64Imm _ _ off _ | .jcc32Imm _ _ off _
      | .jcc64Reg _ _ _ off | .jcc32Reg _ _ _ off =>
        let s0 := cfg.blockOfPc (jumpTargetPc cur off)
        let ft := cfg.blockOfPc nextPc
        let s1 := if ft == s0 then noBlockId else ft
        (s0, s1, noBlockId, defM', hcr)
      | .fusedCmpBranch _ _ _ _ _ _ brOff _ _ =>
        let s0 := cfg.blockOfPc (jumpTargetPc (cur + 1) brOff)
        let ft := cfg.blockOfPc nextPc
        let s1 := if ft == s0 then noBlockId else ft
        (s0, s1, noBlockId, defM', hcr)
      | .macroOp .pubkeyEqBranch _ _ _ _ _ _ _ _ arg1 =>
        let off := Int16.ofUInt16 arg1.toUInt16
        let tgt := ((cur : Int) + (stride : Int) + off.toInt).toNat
        let s0 := cfg.blockOfPc tgt
        let ft := cfg.blockOfPc nextPc
        let s1 := if ft == s0 then noBlockId else ft
        (s0, s1, noBlockId, defM', hcr)
      | .callImm tgt =>
        let cb := cfg.blockOfPc tgt.toNat
        let ft := cfg.blockOfPc nextPc
        (ft, noBlockId, cb, defM', hcr)
      | .callSyscall _ =>
        (cfg.blockOfPc nextPc, noBlockId, noBlockId, defM', hcr)
      | .callReg _ =>
        (cfg.blockOfPc nextPc, noBlockId, noBlockId, defM', true)
      | .exit =>
        (noBlockId, noBlockId, noBlockId, defM', hcr)
      | _ =>
        scanDomBlockInfo p cfg fuel nextPc endPc defM' hcr
    else
      (cfg.blockOfPc endPc, noBlockId, noBlockId, defM, hcr)

/-- Total structurally-recursive explicit-stack DFS loop for intra-function post-order traversal. -/
private def rpoDfsLoop (numBlocks : Nat) (isFuncRoot : BitSet) (succ0 succ1 : ByteArray) :
    Nat → BitSet → Array UInt32 → Array UInt32 → BitSet × Array UInt32 × Array UInt32
  | 0, v, po, st => (v, po, st)
  | fuel + 1, v, po, st =>
    if st.isEmpty then (v, po, st)
    else
      let top := st.back!
      let st1 := st.pop
      let bid := (top >>> 1).toNat
      if (top &&& 1) == 1 then
        rpoDfsLoop numBlocks isFuncRoot succ0 succ1 fuel v (po.push bid.toUInt32) st1
      else
        let st2 := st1.push (top ||| 1)
        let s1 := baReadU32LE succ1 (4 * bid)
        let (v1, st3) :=
          if s1 != noBlockId && s1.toNat < numBlocks &&
             !isFuncRoot.test s1.toNat && !v.test s1.toNat then
            (v.set s1.toNat, st2.push (s1 <<< 1))
          else (v, st2)
        let s0 := baReadU32LE succ0 (4 * bid)
        let (v2, st4) :=
          if s0 != noBlockId && s0.toNat < numBlocks &&
             !isFuncRoot.test s0.toNat && !v1.test s0.toNat then
            (v1.set s0.toNat, st3.push (s0 <<< 1))
          else (v1, st3)
        rpoDfsLoop numBlocks isFuncRoot succ0 succ1 fuel v2 po st4

private def runRpoFromRoot (numBlocks : Nat) (isFuncRoot : BitSet) (succ0 succ1 : ByteArray)
    (root : Nat) (visIn : BitSet) (postIn stackIn : Array UInt32) :
    BitSet × Array UInt32 × Array UInt32 :=
  if root ≥ numBlocks || visIn.test root then
    (visIn, postIn, stackIn)
  else
    rpoDfsLoop numBlocks isFuncRoot succ0 succ1 (2 * numBlocks + 4)
      (visIn.set root) postIn (stackIn.push (root.toUInt32 <<< 1))

/-- Iterative explicit-stack intra-function Reverse Post-Order over `0 .. numBlocks - 1`,
    respecting function-entry roots (`isFuncRoot`) and marking any disconnected-component root
    in the returned `isRoot : BitSet`. -/
private def computeDomRpoOrder (numBlocks : Nat) (entryBlk : UInt32) (isFuncRoot : BitSet)
    (succ0 succ1 : ByteArray) : ByteArray × ByteArray × BitSet :=
  if numBlocks == 0 then
    (ByteArray.empty, ByteArray.empty, isFuncRoot)
  else
    let vis0 := BitSet.empty numBlocks
    let post0 : Array UInt32 := Array.mkEmpty numBlocks
    let stack0 : Array UInt32 := Array.mkEmpty (min numBlocks 64 + 16)
    let (vis1, roots1, post1, stack1) :=
      if entryBlk != noBlockId && entryBlk.toNat < numBlocks then
        let (v', po', st') := runRpoFromRoot numBlocks isFuncRoot succ0 succ1 entryBlk.toNat vis0 post0 stack0
        (v', isFuncRoot.set entryBlk.toNat, po', st')
      else
        (vis0, isFuncRoot, post0, stack0)
    let (vis2, post2, stack2) :=
      forRange numBlocks (vis1, post1, stack1) fun b (v, po, st) =>
        if isFuncRoot.test b && !v.test b then
          runRpoFromRoot numBlocks isFuncRoot succ0 succ1 b v po st
        else (v, po, st)
    let (_, roots3, post3, _) :=
      forRange numBlocks (vis2, roots1, post2, stack2) fun b (v, rts, po, st) =>
        if !v.test b then
          let (v', po', st') := runRpoFromRoot numBlocks isFuncRoot succ0 succ1 b v po st
          (v', rts.set b, po', st')
        else (v, rts, po, st)
    let rpoOrder0 := fillU32Loop noBlockId numBlocks 0 (zeroByteArray (4 * numBlocks))
    let rpoPos0 := zeroByteArray (4 * numBlocks)
    let pLen := post3.size
    let (rpoOrder, rpoPos) :=
      forRange (min numBlocks pLen) (rpoOrder0, rpoPos0) fun i (ord, pos) =>
        let bid := post3[pLen - 1 - i]!
        let ord' := baWriteU32LE ord (4 * i) bid
        let pos' := if bid.toNat < numBlocks then baWriteU32LE pos (4 * bid.toNat) (i + 1).toUInt32 else pos
        (ord', pos')
    (rpoOrder, rpoPos, roots3)

/-- Total structurally-recursive Cooper–Harvey–Kennedy `intersect` loop over unboxed `UInt32` slabs. -/
private def chkIntersectLoop (idom rpoPos : ByteArray) (numBlocks : Nat) (vRoot : UInt32) :
    Nat → UInt32 → UInt32 → UInt32
  | 0, f1, f2 => if f1 == f2 then f1 else vRoot
  | fuel + 1, f1, f2 =>
    if f1 == f2 then f1
    else
      let p1 := if f1.toNat < numBlocks then baReadU32LE rpoPos (4 * f1.toNat) else 0
      let p2 := if f2.toNat < numBlocks then baReadU32LE rpoPos (4 * f2.toNat) else 0
      if p1 > p2 then
        let next := if f1.toNat < numBlocks then baReadU32LE idom (4 * f1.toNat) else vRoot
        if next == noBlockId || next == f1 then vRoot
        else chkIntersectLoop idom rpoPos numBlocks vRoot fuel next f2
      else if p2 > p1 then
        let next := if f2.toNat < numBlocks then baReadU32LE idom (4 * f2.toNat) else vRoot
        if next == noBlockId || next == f2 then vRoot
        else chkIntersectLoop idom rpoPos numBlocks vRoot fuel f1 next
      else vRoot

/-- Cooper–Harvey–Kennedy nearest-common-dominator `intersect` over unboxed `UInt32` slabs.
    Uses virtual super-root `vRoot = numBlocks.toUInt32` (`rpoPos = 0`), ensuring strict
    decrease of `rpoPos` on every step across multi-function and irreducible CFGs. -/
@[inline] private def chkIntersect (idom rpoPos : ByteArray) (numBlocks : Nat) (b1 b2 : UInt32) : UInt32 :=
  chkIntersectLoop idom rpoPos numBlocks numBlocks.toUInt32 (2 * numBlocks + 4) b1 b2

/-- Single RPO sweep of the Cooper–Harvey–Kennedy immediate-dominator fixpoint. -/
private def chkIdomSweep (nb : Nat) (rpoOrder rpoPos : ByteArray) (isRoot : BitSet)
    (preds : CsrPreds) (idomIn : ByteArray) : ByteArray × Bool :=
  forRange nb (idomIn, false) fun idx (idom, changed) =>
    let b := (baReadU32LE rpoOrder (4 * idx)).toNat
    if b < nb && !isRoot.test b then
      let eStart := preds.edgeStart b
      let eEnd := preds.edgeEnd b
      let newIdom :=
        forRangeFrom eStart eEnd noBlockId fun k acc =>
          let pred := preds.edgeAt k
          if pred < nb then
            let predIdom := baReadU32LE idom (4 * pred)
            if predIdom != noBlockId then
              if acc == noBlockId then pred.toUInt32
              else chkIntersect idom rpoPos nb acc pred.toUInt32
            else acc
          else acc
      if newIdom != noBlockId then
        let oldIdom := baReadU32LE idom (4 * b)
        if newIdom != oldIdom then
          (baWriteU32LE idom (4 * b) newIdom, true)
        else (idom, changed)
      else (idom, changed)
    else (idom, changed)

/-- Total structurally-recursive Cooper–Harvey–Kennedy fixpoint driver (`≤ nb + 1` sweeps). -/
private def chkIdomFixpoint (nb : Nat) (rpoOrder rpoPos : ByteArray) (isRoot : BitSet)
    (preds : CsrPreds) : Nat → ByteArray → ByteArray
  | 0, idom => idom
  | fuel + 1, idom =>
    let (idom', changed) := chkIdomSweep nb rpoOrder rpoPos isRoot preds idom
    if changed then chkIdomFixpoint nb rpoOrder rpoPos isRoot preds fuel idom'
    else idom'

/-- Walk up the `idom` chain from predecessor `cur` to target dominator `d`, OR-ing all
    intermediate `blockDefMask` and `domModMask` bits. -/
private def walkDomModChain (nb : Nat) (idom blockDefMask domModMask : ByteArray) (d : UInt32) :
    Nat → UInt32 → UInt16 → UInt16
  | 0, cur, acc => if cur == d then acc else allRegsMask
  | fuel + 1, cur, acc =>
    if cur == d then acc
    else if cur == noBlockId then allRegsMask
    else
      let cn := cur.toNat
      if cn < nb then
        let acc' := acc ||| baReadU16LE blockDefMask (2 * cn) ||| baReadU16LE domModMask (2 * cn)
        let next := baReadU32LE idom (4 * cn)
        walkDomModChain nb idom blockDefMask domModMask d fuel next acc'
      else allRegsMask

/-- Single RPO sweep of the unmodified-register dominator-edge fixpoint (`domModMask`). -/
private def domModSweep (nb : Nat) (rpoOrder idom blockDefMask : ByteArray) (preds : CsrPreds)
    (domModIn : ByteArray) : ByteArray × Bool :=
  forRange nb (domModIn, false) fun idx (domModMask, changed) =>
    let b := (baReadU32LE rpoOrder (4 * idx)).toNat
    if b < nb then
      let d := baReadU32LE idom (4 * b)
      if d != noBlockId && d.toNat < nb then
        let eStart := preds.edgeStart b
        let eEnd := preds.edgeEnd b
        let acc :=
          forRangeFrom eStart eEnd (0 : UInt16) fun k a =>
            let pred := preds.edgeAt k
            if pred < nb && pred.toUInt32 != d then
              walkDomModChain nb idom blockDefMask domModMask d (nb + 1) pred.toUInt32 a
            else a
        let oldM := baReadU16LE domModMask (2 * b)
        let newM := oldM ||| acc
        if newM != oldM then
          (baWriteU16LE domModMask (2 * b) newM, true)
        else (domModMask, changed)
      else (domModMask, changed)
    else (domModMask, changed)

/-- Total structurally-recursive `domModMask` fixpoint driver (`≤ nb + 1` sweeps). -/
private def domModFixpoint (nb : Nat) (rpoOrder idom blockDefMask : ByteArray) (preds : CsrPreds) :
    Nat → ByteArray → ByteArray
  | 0, domMod => domMod
  | fuel + 1, domMod =>
    let (domMod', changed) := domModSweep nb rpoOrder idom blockDefMask preds domMod
    if changed then domModFixpoint nb rpoOrder idom blockDefMask preds fuel domMod'
    else domMod'

/-- **Cooper–Harvey–Kennedy RPO Immediate Dominator Solver & Unmodified-Register Edge Masks (`computeRpoIdom`):**
    Computes `rpoOrder`, `rpoPos`, `idom`, `blockDefMask`, and `domCleanMask` in flat unboxed
    little-endian `ByteArray` slabs using `CfgSummary`, `ExactFlow`, and `CsrPreds.build2`. -/
def computeRpoIdom (p : PackedIrProg) (cfg : CfgSummary) (flow : ExactFlow) : RpoDomInfo :=
  let nb := cfg.numBlocks
  if nb == 0 then
    { numBlocks    := 0
      rpoOrder     := ByteArray.empty
      rpoPos       := ByteArray.empty
      idom         := ByteArray.empty
      blockDefMask := ByteArray.empty
      domCleanMask := ByteArray.empty
      hasCallReg   := flow.hasCallReg }
  else
    let succ0Init := fillU32Loop noBlockId nb 0 (zeroByteArray (4 * nb))
    let succ1Init := fillU32Loop noBlockId nb 0 (zeroByteArray (4 * nb))
    let defInit := zeroByteArray (2 * nb)
    let entryBlk := cfg.blockOfPc p.entryPc
    let rootsInit :=
      if entryBlk != noBlockId && entryBlk.toNat < nb then
        (BitSet.empty nb).set entryBlk.toNat
      else BitSet.empty nb
    let bound := min nb (min cfg.blockStart.size cfg.blockEnd.size)
    let (succ0, succ1, blockDefMask, isFuncRoot, hasCReg) :=
      forRange bound (succ0Init, succ1Init, defInit, rootsInit, flow.hasCallReg)
        fun b (s0Buf, s1Buf, dBuf, rts, hcrAcc) =>
          let sp := cfg.blockStart[b]!.toNat
          let ep := cfg.blockEnd[b]!.toNat
          let rts1 := if flow.inDegOf sp == 0 then rts.set b else rts
          let (s0, s1, cb, defM, hcr) := scanDomBlockInfo p cfg (ep - sp) sp ep 0 false
          let rts2 := if cb != noBlockId && cb.toNat < nb then rts1.set cb.toNat else rts1
          (baWriteU32LE s0Buf (4 * b) s0,
           baWriteU32LE s1Buf (4 * b) s1,
           baWriteU16LE dBuf (2 * b) defM,
           rts2, hcrAcc || hcr)
    let (rpoOrder, rpoPos, isRoot) := computeDomRpoOrder nb entryBlk isFuncRoot succ0 succ1
    let succ0Fn (b : Nat) : Nat :=
      let s := baReadU32LE succ0 (4 * b)
      if s != noBlockId && s.toNat < nb then s.toNat else nb
    let succ1Fn (b : Nat) : Nat :=
      let s := baReadU32LE succ1 (4 * b)
      if s != noBlockId && s.toNat < nb then s.toNat else nb
    let preds := CsrPreds.build2 nb succ0Fn succ1Fn
    let vRoot := nb.toUInt32
    let idomInit :=
      forRange nb (fillU32Loop noBlockId nb 0 (zeroByteArray (4 * nb))) fun b id =>
        if isRoot.test b then baWriteU32LE id (4 * b) vRoot else id
    let idomRaw := chkIdomFixpoint nb rpoOrder rpoPos isRoot preds (nb + 1) idomInit
    let idom :=
      forRange nb idomRaw fun b id =>
        if baReadU32LE id (4 * b) == vRoot then baWriteU32LE id (4 * b) noBlockId else id
    let domModMask := domModFixpoint nb rpoOrder idom blockDefMask preds (nb + 1) (zeroByteArray (2 * nb))
    let domCleanMask :=
      forRange nb (zeroByteArray (2 * nb)) fun b cl =>
        let d := baReadU32LE idom (4 * b)
        let clean : UInt16 :=
          if d != noBlockId && d.toNat < nb then
            winRegsMask &&& (~~~(baReadU16LE domModMask (2 * b)))
          else 0
        baWriteU16LE cl (2 * b) clean
    { numBlocks := nb, rpoOrder, rpoPos, idom, blockDefMask, domCleanMask, hasCallReg := hasCReg }

/-! ## 2. Universal Window-Reindexing Relational Bisimulation (`WinReindexRel`) -/

/-- Exact single-slot reindexing relation: identical op, OR changing ONLY `(winSlot, delta)`
    (with `ws2.toNat < 2`) on `.fastWinLoad` / `.fastWinStoreReg` / `.fastWinStoreImm`,
    preserving `(w, dst, src, base, origOff, imm)` identically. -/
def WinReindexSlotRel (op2 op1 : IrOpView) : Prop :=
  op2 = op1 ∨
  (∃ ws2 ws1 w dst base origOff delta2 delta1,
    ws2.toNat < 2 ∧
    op1 = .fastWinLoad ws1 w dst base origOff delta1 ∧
    op2 = .fastWinLoad ws2 w dst base origOff delta2) ∨
  (∃ ws2 ws1 w base src origOff delta2 delta1,
    ws2.toNat < 2 ∧
    op1 = .fastWinStoreReg ws1 w base src origOff delta1 ∧
    op2 = .fastWinStoreReg ws2 w base src origOff delta2) ∨
  (∃ ws2 ws1 w base origOff delta2 delta1 imm,
    ws2.toNat < 2 ∧
    op1 = .fastWinStoreImm ws1 w base origOff delta1 imm ∧
    op2 = .fastWinStoreImm ws2 w base origOff delta2 imm)

/-- Universal program-level window-reindexing relation `WinReindexRel p2 p1`:
    `p2` and `p1` share all headers (`version`, `cfg`, `entryPc`, `numSlots`, `leaders`,
    `rawText`, `slots.size`) and satisfy `WinReindexSlotRel` at every slot `q`. -/
structure WinReindexRel (p2 p1 : PackedIrProg) : Prop where
  hdr     : ProgHeaderEq p2 p1
  slotRel : ∀ q, WinReindexSlotRel (p2.getSlot q) (p1.getSlot q)

theorem WinReindexRel.refl (p : PackedIrProg) : WinReindexRel p p :=
  { hdr := ProgHeaderEq.refl p, slotRel := fun _ => Or.inl rfl }

theorem WinReindexRel.wf {p2 p1 : PackedIrProg} (h : WinReindexRel p2 p1) (hwf : PackedIrWf p1) :
    PackedIrWf p2 :=
  h.hdr.wf hwf

private theorem winReindexSlotRel_emp {op2 op1 : IrOpView} :
    WinReindexSlotRel op2 op1 → (op2 == .empty) = (op1 == .empty) := by
  intro h
  rcases h with rfl | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ <;> rfl

private theorem winReindexSlotRel_fastWinLoadB8_pair {α : Type} {a2 a1 b2 b1 : IrOpView}
    (f : Reg → Int16 → Reg → Int16 → α) (d : α) :
    WinReindexSlotRel a2 a1 → WinReindexSlotRel b2 b1 →
    (match a2, b2 with
     | .fastWinLoad _ .b8 _ baseA offA _, .fastWinLoad _ .b8 _ baseB offB _ => f baseA offA baseB offB
     | _, _ => d) =
    (match a1, b1 with
     | .fastWinLoad _ .b8 _ baseA offA _, .fastWinLoad _ .b8 _ baseB offB _ => f baseA offA baseB offB
     | _, _ => d) := by
  intro ha hb
  rcases ha with rfl | ⟨_, _, wA, _, _, _, _, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩
  · rcases hb with rfl | ⟨_, _, wB, _, _, _, _, _, _, rfl, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩
    · rfl
    · cases a2 <;> try rfl
      rename_i _ wA' _ _ _ _
      cases wA' <;> cases wB <;> rfl
    · cases a2 <;> try rfl
      rename_i _ wA' _ _ _ _
      cases wA' <;> rfl
    · cases a2 <;> try rfl
      rename_i _ wA' _ _ _ _
      cases wA' <;> rfl
  · rcases hb with rfl | ⟨_, _, wB, _, _, _, _, _, _, rfl, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩
    · cases wA <;> try rfl
      cases b2 <;> try rfl
      rename_i _ wB' _ _ _ _
      cases wB' <;> rfl
    · cases wA <;> cases wB <;> rfl
    · cases wA <;> rfl
    · cases wA <;> rfl
  · rfl
  · rfl

private theorem stepMacroOp_winReindex {p2 p1 : PackedIrProg} (hrel : WinReindexRel p2 p1)
    (st : PackedIrState) (kind : MacroKind) (spanSlots cuTaken cuAlt r0 r1 r2 r3 : UInt8)
    (arg0 arg1 : UInt32) :
    stepMacroOp p2 st kind spanSlots cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 =
      stepMacroOp p1 st kind spanSlots cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 := by
  cases kind with
  | u128Add =>
    unfold stepMacroOp
    rcases hrel.slotRel (st.vm.pc + 1) with heq | ⟨_, _, _, _, _, _, _, _, _, h1, h2⟩ |
      ⟨_, _, _, _, _, _, _, _, _, h1, h2⟩ | ⟨_, _, _, _, _, _, _, _, _, h1, h2⟩
    · rw [heq]
    · rw [h1, h2]
    · rw [h1, h2]
    · rw [h1, h2]
  | u128Sub =>
    unfold stepMacroOp
    rcases hrel.slotRel (st.vm.pc + 1) with heq | ⟨_, _, _, _, _, _, _, _, _, h1, h2⟩ |
      ⟨_, _, _, _, _, _, _, _, _, h1, h2⟩ | ⟨_, _, _, _, _, _, _, _, _, h1, h2⟩
    · rw [heq]
    · rw [h1, h2]
    · rw [h1, h2]
    · rw [h1, h2]
  | pubkeyEqBranch =>
    unfold stepMacroOp
    rw [hrel.hdr.cfg_eq]
    dsimp only
    cases (if p1.cfg.enableStackFrameGaps = true then none else st.getWin r0) with
    | none =>
      cases (if p1.cfg.enableStackFrameGaps = true then none else st.getWin r1) with
      | none =>
        exact winReindexSlotRel_fastWinLoadB8_pair _ _ (hrel.slotRel (st.vm.pc + 3)) (hrel.slotRel (st.vm.pc + 1))
      | some _ =>
        exact winReindexSlotRel_fastWinLoadB8_pair _ _ (hrel.slotRel (st.vm.pc + 3)) (hrel.slotRel (st.vm.pc + 1))
    | some _ =>
      cases (if p1.cfg.enableStackFrameGaps = true then none else st.getWin r1) with
      | none =>
        exact winReindexSlotRel_fastWinLoadB8_pair _ _ (hrel.slotRel (st.vm.pc + 3)) (hrel.slotRel (st.vm.pc + 1))
      | some _ => rfl
  | winLoadPair64 =>
    unfold stepMacroOp
    rw [hrel.hdr.cfg_eq]
    rcases hrel.slotRel (st.vm.pc + 1) with heq | ⟨_, _, w, _, _, _, _, _, _, h1, h2⟩ |
      ⟨_, _, _, _, _, _, _, _, _, h1, h2⟩ | ⟨_, _, _, _, _, _, _, _, _, h1, h2⟩
    · rw [heq]
    · rw [h1, h2]; cases w <;> rfl
    · rw [h1, h2]
    · rw [h1, h2]
  | winStorePair64 =>
    unfold stepMacroOp stepWinStorePairCold
    rw [hrel.hdr.cfg_eq]
    rcases hrel.slotRel (st.vm.pc + 1) with heq | ⟨_, _, _, _, _, _, _, _, _, h1, h2⟩ |
      ⟨_, _, w, _, _, _, _, _, _, h1, h2⟩ | ⟨_, _, _, _, _, _, _, _, _, h1, h2⟩
    · rw [heq]
    · rw [h1, h2]
    · rw [h1, h2]; cases w <;> rfl
    · rw [h1, h2]
  | _ =>
    unfold stepMacroOp
    rfl

private theorem stepOpView_winReindex {p2 p1 : PackedIrProg} (hrel : WinReindexRel p2 p1)
    (sys : SyscallHandler) (op2 op1 : IrOpView) (st : PackedIrState)
    (hvalid : PackedIrStateValid st) (hslot : WinReindexSlotRel op2 op1) :
    stepOpView p2 sys op2 st false = stepOpView p1 sys op1 st false := by
  have hemp : ∀ q, (p2.getSlot q == .empty) = (p1.getSlot q == .empty) :=
    fun q => winReindexSlotRel_emp (hrel.slotRel q)
  have hwinValid : ∀ ws lw, st.getWin ws = some lw → WinValid { st.vm with cu := st.vm.cu - 1 } lw := by
    intro ws lw hw
    unfold PackedIrState.getWin at hw
    have hv0 : WinValid st.vm lw := by
      split at hw
      · exact hvalid.1 lw hw
      · exact hvalid.2 lw hw
    exact winValid_of_memLayoutEq hv0 rfl (memLayoutEq_refl st.vm.mem)
  rcases hslot with rfl |
    ⟨ws2, ws1, w, dst, base, origOff, delta2, delta1, _, rfl, rfl⟩ |
    ⟨ws2, ws1, w, base, src, origOff, delta2, delta1, _, rfl, rfl⟩ |
    ⟨ws2, ws1, w, base, origOff, delta2, delta1, imm, _, rfl, rfl⟩
  · cases op2 with
    | macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 =>
      unfold stepOpView
      exact stepMacroOp_winReindex hrel st kind sp ct ca r0 r1 r2 r3 a0 a1
    | _ =>
      unfold stepOpView
      simp only [hrel.hdr.version_eq, hrel.hdr.cfg_eq, hrel.hdr.numSlots_eq,
                 hrel.hdr.isLeader_eq, hemp]
  · simp only [stepOpView, hrel.hdr.cfg_eq, IrOpView.slotSpan, Bool.false_and]
    cases hgap : p1.cfg.enableStackFrameGaps with
    | true => simp only [↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [execFastWinLoad_eq_load _ _ (hwinValid ws2),
          execFastWinLoad_eq_load _ _ (hwinValid ws1)]
  · simp only [stepOpView, hrel.hdr.cfg_eq, IrOpView.slotSpan, Bool.false_and]
    cases hgap : p1.cfg.enableStackFrameGaps with
    | true => simp only [↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [execFastWinStore_eq_store _ _ (hwinValid ws2),
          execFastWinStore_eq_store _ _ (hwinValid ws1)]
  · simp only [stepOpView, hrel.hdr.cfg_eq, IrOpView.slotSpan, Bool.false_and]
    cases hgap : p1.cfg.enableStackFrameGaps with
    | true => simp only [↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [execFastWinStore_eq_store _ _ (hwinValid ws2),
          execFastWinStore_eq_store _ _ (hwinValid ws1)]

/-- **1-Step Exact Lockstep Theorem (`winReindexRel_step_eq`):**
    Under `WinReindexRel p2 p1`, `stepPackedIr p2 sys st = stepPackedIr p1 sys st` for every
    valid state `st` (`PackedIrStateValid st`), including cold mid-block `callx` landings. -/
theorem winReindexRel_step_eq {p2 p1 : PackedIrProg} (hrel : WinReindexRel p2 p1)
    (sys : SyscallHandler) (st : PackedIrState) (hval : PackedIrStateValid st) :
    stepPackedIr p2 sys st = stepPackedIr p1 sys st := by
  have hemp : ∀ q, (p2.getSlot q == .empty) = (p1.getSlot q == .empty) :=
    fun q => winReindexSlotRel_emp (hrel.slotRel q)
  unfold stepPackedIr
  rw [hrel.hdr.numSlots_eq, hrel.hdr.isLeader_eq, hemp,
      hrel.hdr.version_eq, hrel.hdr.rawText_eq]
  split; · rfl
  split; · rfl
  split
  · split; · rfl
    cases decodeAtWithMode p1.version p1.rawText st.vm.pc p1.version.staticSyscalls with
    | error _ => rfl
    | ok insn =>
      exact stepOpView_congr_prog p2 p1 sys (IrOpView.ofInsn insn) st true hrel.hdr hemp
        (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases insn <;> cases h)
  · exact stepOpView_winReindex hrel sys (p2.getSlot st.vm.pc) (p1.getSlot st.vm.pc)
      { st with coldMidBlock := false } hval (hrel.slotRel st.vm.pc)

/-- Lockstep `PackedStepSim` witness via `PackedSem.packedStepSim_of_lockstep`. -/
theorem winReindexRel_stepSim {p2 p1 : PackedIrProg} (hrel : WinReindexRel p2 p1)
    (sys : SyscallHandler) (s2 s1 : PackedIrState)
    (hR : s2 = s1 ∧ PackedIrStateValid s1) :
    PackedStepSim p2 p1 sys (fun a b => a = b ∧ PackedIrStateValid b) s2 s1 := by
  obtain ⟨rfl, hval⟩ := hR
  apply packedStepSim_of_lockstep
  rw [winReindexRel_step_eq hrel sys s2 hval]
  cases hstep : stepPackedIr p1 sys s2 with
  | halt c vm => exact OutcomeObsEq.refl _
  | haltSpan e c vm sv =>
    exact ⟨rfl, OutcomeObsEq.refl _, fun _ _ _ => OutcomeObsEq.refl _⟩
  | cont st' =>
    exact ⟨rfl, (stepPackedIr_preserves_valid p1 sys (st := s2) (st' := st') hval).1 hstep⟩
  | contSpan e st' sv =>
    exact ⟨rfl, ⟨rfl, ((stepPackedIr_preserves_valid p1 sys (st := s2) (st' := st') hval).2.1 e sv hstep).1⟩,
           fun _ _ _ => OutcomeObsEq.refl _⟩

/-- **Exact Whole-Run Equivalence (`winReindexRel_runState_eq`):**
    `WinReindexRel p2 p1` implies bit-for-bit identical `StepOutcome` at every fuel bound. -/
theorem winReindexRel_runState_eq {p2 p1 : PackedIrProg} (hrel : WinReindexRel p2 p1)
    (sys : SyscallHandler) :
    ∀ fuel st, PackedIrStateValid st →
      packedSemantics.runState p2 sys fuel st = packedSemantics.runState p1 sys fuel st := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro st hval
    cases fuel with
    | zero =>
      simp [PackedSemantics.runState]
    | succ n =>
      rw [PackedSemantics.runState, PackedSemantics.runState]
      dsimp only [packedSemantics]
      rw [winReindexRel_step_eq hrel sys st hval]
      cases hstep : stepPackedIr p1 sys st with
      | halt c vm => rfl
      | haltSpan e c vm sv => rfl
      | cont st' =>
        have hv' := (stepPackedIr_preserves_valid p1 sys (st := st) (st' := st') hval).1 hstep
        exact ih n (Nat.lt_succ_self n) st' hv'
      | contSpan e st' sv =>
        dsimp only
        split
        · have hv' := ((stepPackedIr_preserves_valid p1 sys (st := st) (st' := st') hval).2.1 e sv hstep).1
          exact ih (n - e) (by omega) st' hv'
        · rfl

/-- **Universal `OutcomeObsEq` Soundness (`winReindexRel_sound`):**
    Any pass establishing `WinReindexRel p2 p1` preserves `packedSemantics.runFuel` for ALL
    `sys`, `fuel`, and `vm` (zero `EntryState` or `SyscallPcWf` preconditions needed!). -/
theorem winReindexRel_sound {p2 p1 : PackedIrProg} (hrel : WinReindexRel p2 p1)
    (sys : SyscallHandler) (fuel : Nat) (vm : VmState) :
    OutcomeObsEq (packedSemantics.runFuel p2 sys fuel vm)
                 (packedSemantics.runFuel p1 sys fuel vm) := by
  unfold PackedSemantics.runFuel
  rw [winReindexRel_runState_eq hrel sys fuel { vm := vm } (packedIrStateValid_init vm)]
  exact OutcomeObsEq.refl _

/-! ## 3. Whole-Block & RPO-Dominator Window Span Unification Planner -/

/-- Planned reindex assignments for all `.fastWin*` sites in a `PackedIrProg`. -/
private structure DomWinPlan where
  sitePcs   : Array UInt32
  siteSegs  : Array UInt32
  segMinOff : Array Int32
  segGroup  : Array UInt32
  groupWs   : ByteArray   -- `1` = `win0`, `2` = `win1`

/-- Register-by-register specification. A definition records a write and
    invalidates any previous segment, leaving other registers untouched. -/
private def updateRegMask (old defs : UInt16) (onWrite : Bool) : UInt16 :=
  UInt16.ofBitVec ((BitVec.ofBoolListLE (List.ofFn fun i : Fin 16 =>
    if defs.toBitVec[i.val] then onWrite else old.toBitVec[i.val])).setWidth 16)

@[inline] private def updateRegMaskFast (old defs : UInt16) (onWrite : Bool) : UInt16 :=
  if onWrite then old ||| defs else old &&& ~~~defs

@[csimp] private theorem updateRegMask_eq : updateRegMask = updateRegMaskFast := by
  funext old defs onWrite
  apply UInt16.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : i < (List.ofFn fun j : Fin 16 =>
      if defs.toBitVec[j.val] then onWrite else old.toBitVec[j.val]).length := by simpa
  unfold updateRegMask updateRegMaskFast
  rw [UInt16.toBitVec_ofBitVec, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some, List.getElem_ofFn]
  cases onWrite <;> simp [hi, BitVec.getLsbD_eq_getElem, Bool.and_comm, Bool.or_comm]
  all_goals cases hd : defs.toBitVec[i] <;> simp [hd]

#trjitt_verify_axioms updateRegMask_eq

/-- Mutable segment-discovery state threaded cleanly across one basic block's ops. -/
private structure SegBuildState where
  segBase        : Array UInt8
  segMinOff      : Array Int32
  segMaxEnd      : Array Int32
  segCount       : Array UInt32
  segParent      : Array UInt32
  sitePcs        : Array UInt32
  siteSegs       : Array UInt32
  siteDefsBefore : Array UInt16
  curSeg         : Array UInt32
  validSeg       : UInt16
  wroteReg       : UInt16
  explicitWin    : UInt16
  pendingDef     : UInt16

/-- Program-wide Phase-1 accumulator threaded cleanly across RPO blocks. -/
private structure Phase1State where
  segBase          : Array UInt8
  segMinOff        : Array Int32
  segMaxEnd        : Array Int32
  segCount         : Array UInt32
  segParent        : Array UInt32
  sitePcs          : Array UInt32
  siteSegs         : Array UInt32
  siteDefsBefore   : Array UInt16
  blockSiteStart   : ByteArray
  blockSiteEnd     : ByteArray
  blockTailDefMask : ByteArray
  domOutSeg        : ByteArray

/-- Extract `(isFastWin, baseReg, origOff, widthBytes)` for `.fastWin*` ops on `r0..r9`. -/
@[inline] private def extractFastWinOp (op : IrOpView) : Bool × Reg × Int16 × Nat :=
  match op with
  | .fastWinLoad _ w _ base origOff _     => (base.toNat < 10, base, origOff, w.bytes.toNat)
  | .fastWinStoreReg _ w base _ origOff _ => (base.toNat < 10, base, origOff, w.bytes.toNat)
  | .fastWinStoreImm _ w base origOff _ _ => (base.toNat < 10, base, origOff, w.bytes.toNat)
  | _                                     => (false, 0, 0, 0)

/-- Total structurally-recursive intra-block maximal-segment scanner over `[cur, endPc)`. -/
private def scanBlockSegsLoop (p : PackedIrProg) (inSeg : Array UInt32) (ep : Nat) :
    Nat → Nat → SegBuildState → SegBuildState
  | 0, _, st => st
  | fuel + 1, cur, st =>
    if cur < ep then
      let op := p.getSlot cur
      let st1 : SegBuildState :=
        match op with
        | .checkedWindow _ _ base _ _ =>
          if base.toNat < 10 then
            { st with
              validSeg    := st.validSeg &&& ~~~(regBit base)
              explicitWin := st.explicitWin ||| regBit base }
          else st
        | _ =>
          let (isFw, base, origOff, wBytes) := extractFastWinOp op
          if isFw then
            let rIdx := base.toNat
            if (st.explicitWin &&& ((1 : UInt16) <<< rIdx.toUInt16)) == 0 then
              let offI := origOff.toInt
              let endI := offI + (wBytes : Int)
              let curSid := if st.validSeg &&& regBit base != 0 then st.curSeg[rIdx]! else noSegId
              let (stA, sid) :=
                if curSid != noSegId && curSid.toNat < st.segMinOff.size then
                  let sn := curSid.toNat
                  let oldMin := st.segMinOff[sn]!.toInt
                  let oldMax := st.segMaxEnd[sn]!.toInt
                  let newMin := if offI < oldMin then offI else oldMin
                  let newMax := if endI > oldMax then endI else oldMax
                  if newMax - newMin ≤ 65535 && -2147483648 ≤ newMin then
                    ({ st with
                       segMinOff := st.segMinOff.set! sn (Int32.ofInt newMin)
                       segMaxEnd := st.segMaxEnd.set! sn (Int32.ofInt newMax)
                       segCount  := st.segCount.set! sn (st.segCount[sn]! + 1) }, curSid)
                  else
                    let newSid := st.segBase.size.toUInt32
                    let par := if st.wroteReg &&& regBit base == 0 then inSeg[rIdx]! else noSegId
                    ({ st with
                       segBase   := st.segBase.push base
                       segMinOff := st.segMinOff.push (Int32.ofInt offI)
                       segMaxEnd := st.segMaxEnd.push (Int32.ofInt endI)
                       segCount  := st.segCount.push 1
                       segParent := st.segParent.push par
                       validSeg  := st.validSeg ||| regBit base
                       curSeg    := st.curSeg.set! rIdx newSid }, newSid)
                else
                  let newSid := st.segBase.size.toUInt32
                  let par := if st.wroteReg &&& regBit base == 0 then inSeg[rIdx]! else noSegId
                  ({ st with
                     segBase   := st.segBase.push base
                     segMinOff := st.segMinOff.push (Int32.ofInt offI)
                     segMaxEnd := st.segMaxEnd.push (Int32.ofInt endI)
                     segCount  := st.segCount.push 1
                     segParent := st.segParent.push par
                     validSeg  := st.validSeg ||| regBit base
                     curSeg    := st.curSeg.set! rIdx newSid }, newSid)
              { stA with
                sitePcs        := stA.sitePcs.push cur.toUInt32
                siteSegs       := stA.siteSegs.push sid
                siteDefsBefore := stA.siteDefsBefore.push stA.pendingDef
                pendingDef     := 0 }
            else st
          else st
      -- Update modified-register tracking AFTER processing `op`'s memory base operand
      let defM := op.defRegMask
      let st2 :=
        if defM != 0 then
          { st1 with
            validSeg    := updateRegMask st1.validSeg defM false
            wroteReg    := updateRegMask st1.wroteReg defM true
            explicitWin := st1.explicitWin &&& (~~~defM)
            pendingDef  := st1.pendingDef ||| defM }
        else st1
      scanBlockSegsLoop p inSeg ep fuel (cur + op.slotStride) st2
    else st

/-- Total structurally-recursive bottom-up segment span merger (`idx` descending from `numSegs - 1` to `0`). -/
private def mergeSegsBottomUpLoop (segParent : Array UInt32) :
    Nat → Array Int32 → Array Int32 → Array UInt32 → Array Bool →
    Array Int32 × Array Int32 × Array UInt32 × Array Bool
  | 0, sMin, sMax, sCnt, sMrg => (sMin, sMax, sCnt, sMrg)
  | idx + 1, sMin, sMax, sCnt, sMrg =>
    let par := segParent[idx]!
    if par != noSegId && par.toNat < idx then
      let pn := par.toNat
      let cMin := sMin[idx]!.toInt
      let cMax := sMax[idx]!.toInt
      let pMin := sMin[pn]!.toInt
      let pMax := sMax[pn]!.toInt
      let uMin := if cMin < pMin then cMin else pMin
      let uMax := if cMax > pMax then cMax else pMax
      if uMax - uMin ≤ 65535 && -2147483648 ≤ uMin then
        mergeSegsBottomUpLoop segParent idx
          (sMin.set! pn (Int32.ofInt uMin))
          (sMax.set! pn (Int32.ofInt uMax))
          (sCnt.set! pn (sCnt[pn]! + sCnt[idx]!))
          (sMrg.set! idx true)
      else
        mergeSegsBottomUpLoop segParent idx sMin sMax sCnt sMrg
    else
      mergeSegsBottomUpLoop segParent idx sMin sMax sCnt sMrg

/-- Clear an active window group if its base register is present in `killMask`. -/
@[inline] private def killSlotIfDef (segBase : Array UInt8) (killMask : UInt16) (slot : UInt32) : UInt32 :=
  if slot != noSegId && slot.toNat < segBase.size then
    let br := segBase[slot.toNat]!
    if br.toNat < 10 && ((killMask &&& ((1 : UInt16) <<< br.toUInt16)) != 0) then noSegId else slot
  else slot

/-- Keep an inherited window group only if its base register is present in `cleanMask`. -/
@[inline] private def keepSlotIfClean (segBase : Array UInt8) (cleanMask : UInt16) (slot : UInt32) : UInt32 :=
  if slot != noSegId && slot.toNat < segBase.size then
    let br := segBase[slot.toNat]!
    if br.toNat < 10 && ((cleanMask &&& ((1 : UInt16) <<< br.toUInt16)) != 0) then slot else noSegId
  else noSegId

/-- Compute whole-block maximal unmodified segments, bottom-up + top-down RPO dominator span
    unification (`maxEnd_union - minOff_union ≤ 65535`), and conflict-free dual-window
    (`win0`, `win1`) coloring across the dominator tree. -/
private def planDomWindows (p : PackedIrProg) (cfg : CfgSummary) (dom : RpoDomInfo) : DomWinPlan :=
  let nb := cfg.numBlocks
  if nb == 0 then
    { sitePcs := #[], siteSegs := #[], segMinOff := #[], segGroup := #[], groupWs := ByteArray.empty }
  else
    -- Phase 1: Scan blocks in RPO order so every dominator parent segment satisfies `parent < child`.
    let ph1Init : Phase1State := {
      segBase := #[], segMinOff := #[], segMaxEnd := #[], segCount := #[], segParent := #[],
      sitePcs := #[], siteSegs := #[], siteDefsBefore := #[],
      blockSiteStart := zeroByteArray (4 * nb),
      blockSiteEnd := zeroByteArray (4 * nb),
      blockTailDefMask := zeroByteArray (2 * nb),
      domOutSeg := fillU32Loop noSegId (10 * nb) 0 (zeroByteArray (4 * 10 * nb))
    }
    let ph1 :=
      forRange nb ph1Init fun rpoIdx st =>
        let b := (dom.getRpoBlock rpoIdx).toNat
        if b < nb && b < cfg.blockStart.size && b < cfg.blockEnd.size then
          let sp := cfg.blockStart[b]!.toNat
          let ep := cfg.blockEnd[b]!.toNat
          let d := dom.getIdom b
          let cleanM := dom.getDomCleanMask b
          let inSeg :=
            if d != noBlockId && d.toNat < nb then
              let dn := d.toNat
              forRange 10 (Array.replicate 10 noSegId) fun r arr =>
                if (cleanM &&& ((1 : UInt16) <<< r.toUInt16)) != 0 then
                  arr.set! r (baReadU32LE st.domOutSeg (4 * (10 * dn + r)))
                else arr
            else Array.replicate 10 noSegId
          let sStart := st.sitePcs.size.toUInt32
          let bStart' := baWriteU32LE st.blockSiteStart (4 * b) sStart
          let initBlk : SegBuildState := {
            segBase := st.segBase, segMinOff := st.segMinOff, segMaxEnd := st.segMaxEnd,
            segCount := st.segCount, segParent := st.segParent,
            sitePcs := st.sitePcs, siteSegs := st.siteSegs, siteDefsBefore := st.siteDefsBefore,
            curSeg := Array.replicate 10 noSegId,
            validSeg := 0, wroteReg := 0,
            explicitWin := 0,
            pendingDef := 0
          }
          let finBlk := scanBlockSegsLoop p inSeg ep (ep - sp) sp initBlk
          let sEnd := finBlk.sitePcs.size.toUInt32
          let bEnd' := baWriteU32LE st.blockSiteEnd (4 * b) sEnd
          let bTail' := baWriteU16LE st.blockTailDefMask (2 * b) finBlk.pendingDef
          let outSeg' :=
            forRange 10 st.domOutSeg fun r buf =>
              let bit := (1 : UInt16) <<< r.toUInt16
              let outS : UInt32 :=
                if finBlk.validSeg &&& bit != 0 && finBlk.curSeg[r]! != noSegId then finBlk.curSeg[r]!
                else if finBlk.wroteReg &&& bit == 0 then inSeg[r]!
                else noSegId
              baWriteU32LE buf (4 * (10 * b + r)) outS
          { segBase := finBlk.segBase, segMinOff := finBlk.segMinOff, segMaxEnd := finBlk.segMaxEnd,
            segCount := finBlk.segCount, segParent := finBlk.segParent,
            sitePcs := finBlk.sitePcs, siteSegs := finBlk.siteSegs, siteDefsBefore := finBlk.siteDefsBefore,
            blockSiteStart := bStart', blockSiteEnd := bEnd', blockTailDefMask := bTail', domOutSeg := outSeg' }
        else st

    -- Phase 2: Bottom-up span union & top-down propagation along the RPO segment forest
    let numSegs := ph1.segBase.size
    let (segMin1, segMax1, segCount1, segMerged) :=
      mergeSegsBottomUpLoop ph1.segParent numSegs ph1.segMinOff ph1.segMaxEnd ph1.segCount
        (Array.replicate numSegs false)
    let (segGroup, segMinOff, _) :=
      forRange numSegs (Array.replicate numSegs noSegId, segMin1, segMax1) fun s (grp, sMin, sMax) =>
        let par := ph1.segParent[s]!
        if segMerged[s]! && par != noSegId && par.toNat < s then
          let root := grp[par.toNat]!
          let grp' := grp.set! s root
          if root.toNat < sMin.size then
            (grp', sMin.set! s sMin[root.toNat]!, sMax.set! s sMax[root.toNat]!)
          else (grp', sMin, sMax)
        else
          (grp.set! s s.toUInt32, sMin, sMax)

    -- Phase 3: Conflict-free dual-window (`win0`, `win1`) coloring in top-down RPO order
    let groupWs0 := zeroByteArray numSegs
    let exitWs0Init := fillU32Loop noSegId nb 0 (zeroByteArray (4 * nb))
    let exitWs1Init := fillU32Loop noSegId nb 0 (zeroByteArray (4 * nb))
    let (groupWs, _, _) :=
      forRange nb (groupWs0, exitWs0Init, exitWs1Init) fun rpoIdx (gWs, ex0, ex1) =>
        let b := (dom.getRpoBlock rpoIdx).toNat
        if b < nb then
          let d := dom.getIdom b
          let cleanM := dom.getDomCleanMask b
          let (s0Init, s1Init) :=
            if d != noBlockId && d.toNat < nb then
              let dn := d.toNat
              (keepSlotIfClean ph1.segBase cleanM (baReadU32LE ex0 (4 * dn)),
               keepSlotIfClean ph1.segBase cleanM (baReadU32LE ex1 (4 * dn)))
            else (noSegId, noSegId)
          let stIdx := (baReadU32LE ph1.blockSiteStart (4 * b)).toNat
          let enIdx := (baReadU32LE ph1.blockSiteEnd (4 * b)).toNat
          let (gWs', s0Mid, s1Mid) :=
            forRangeFrom stIdx (min enIdx ph1.siteSegs.size) (gWs, s0Init, s1Init) fun k (gw, s0, s1) =>
              let defB := ph1.siteDefsBefore[k]!
              let s0a := if defB != 0 then killSlotIfDef ph1.segBase defB s0 else s0
              let s1a := if defB != 0 then killSlotIfDef ph1.segBase defB s1 else s1
              let sid := ph1.siteSegs[k]!.toNat
              if sid < segGroup.size then
                let g := segGroup[sid]!
                let gn := g.toNat
                if gn < numSegs then
                  let tag := gw.get! gn
                  if tag == 1 then (gw, g, s1a)
                  else if tag == 2 then (gw, s0a, g)
                  else if s0a == noSegId then (gw.set! gn 1, g, s1a)
                  else if s1a == noSegId then (gw.set! gn 2, s0a, g)
                  else
                    let cnt0 := if s0a.toNat < segCount1.size then segCount1[s0a.toNat]! else 0
                    let cnt1 := if s1a.toNat < segCount1.size then segCount1[s1a.toNat]! else 0
                    if cnt1 ≤ cnt0 then (gw.set! gn 2, s0a, g)
                    else (gw.set! gn 1, g, s1a)
                else (gw, s0a, s1a)
              else (gw, s0a, s1a)
          let tailDef := baReadU16LE ph1.blockTailDefMask (2 * b)
          let s0Fin := if tailDef != 0 then killSlotIfDef ph1.segBase tailDef s0Mid else s0Mid
          let s1Fin := if tailDef != 0 then killSlotIfDef ph1.segBase tailDef s1Mid else s1Mid
          (gWs', baWriteU32LE ex0 (4 * b) s0Fin, baWriteU32LE ex1 (4 * b) s1Fin)
        else (gWs, ex0, ex1)

    { sitePcs := ph1.sitePcs, siteSegs := ph1.siteSegs, segMinOff, segGroup, groupWs }

/-! ## 4. Erased-`Prop` Verified Rewriter & `domWindowHoistPass` -/

/-- Zero-overhead erased-`Prop` accumulator preserving `WinReindexRel prog p` by construction. -/
private structure WinReindexAcc (p : PackedIrProg) where
  prog : PackedIrProg
  rel  : WinReindexRel prog p

private def winReindexWrite {p : PackedIrProg} (acc : WinReindexAcc p)
    (pc : Nat) (op2 : IrOpView)
    (hsz : 16 * pc + 16 ≤ p.slots.size)
    (hwf : op2.WellFormed)
    (hslot : WinReindexSlotRel op2 (p.getSlot pc)) : WinReindexAcc p :=
  have hlt' : 16 * pc + 16 ≤ acc.prog.slots.size := by rw [acc.rel.hdr.slotsSz_eq]; exact hsz
  have hself : (acc.prog.setSlot pc op2).getSlot pc = op2 :=
    PackedIrProg.getSlot_setSlot_self acc.prog pc op2 hlt' hwf
  { prog := acc.prog.setSlot pc op2
    rel :=
      { hdr := acc.rel.hdr.setSlot pc op2
        slotRel := fun q => by
          by_cases he : q = pc
          · subst he; rw [hself]; exact hslot
          · rw [PackedIrProg.getSlot_setSlot_ne acc.prog pc q op2 (Ne.symm he)]
            exact acc.rel.slotRel q } }

private def applyDomWinSitesLoop (p : PackedIrProg) (hsz : p.slots.size = 16 * p.numSlots)
    (plan : DomWinPlan) :
    Nat → Nat → WinReindexAcc p → WinReindexAcc p
  | 0, _, acc => acc
  | rem + 1, k, acc =>
    if k < plan.sitePcs.size && k < plan.siteSegs.size then
      let pc := plan.sitePcs[k]!.toNat
      let sid := plan.siteSegs[k]!.toNat
      let acc' :=
        if hpc : pc < p.numSlots then
          if sid < plan.segMinOff.size && sid < plan.segGroup.size then
            let gid := plan.segGroup[sid]!.toNat
            let tag := if gid < plan.groupWs.size then plan.groupWs.get! gid else 0
            let ws' : UInt8 := if tag == 2 then 1 else 0
            have hws : ws'.toNat < 2 := by dsimp only [ws']; split <;> decide
            let minOffI := plan.segMinOff[sid]!.toInt
            have hslot : 16 * pc + 16 ≤ p.slots.size := by rw [hsz]; omega
            match hop : p.getSlot pc with
            | .fastWinLoad ws1 w dst base origOff delta1 =>
              let dInt := origOff.toInt - minOffI
              if 0 ≤ dInt && dInt < 65536 then
                let delta' := dInt.toNat.toUInt16
                if ws' != ws1 || delta' != delta1 then
                  winReindexWrite acc pc (.fastWinLoad ws' w dst base origOff delta') hslot hws
                    (Or.inr (Or.inl ⟨ws', ws1, w, dst, base, origOff, delta', delta1, hws, hop, rfl⟩))
                else acc
              else acc
            | .fastWinStoreReg ws1 w base src origOff delta1 =>
              let dInt := origOff.toInt - minOffI
              if 0 ≤ dInt && dInt < 65536 then
                let delta' := dInt.toNat.toUInt16
                if ws' != ws1 || delta' != delta1 then
                  winReindexWrite acc pc (.fastWinStoreReg ws' w base src origOff delta') hslot hws
                    (Or.inr (Or.inr (Or.inl ⟨ws', ws1, w, base, src, origOff, delta', delta1, hws, hop, rfl⟩)))
                else acc
              else acc
            | .fastWinStoreImm ws1 w base origOff delta1 imm =>
              let dInt := origOff.toInt - minOffI
              if 0 ≤ dInt && dInt < 65536 then
                let delta' := dInt.toNat.toUInt16
                if ws' != ws1 || delta' != delta1 then
                  winReindexWrite acc pc (.fastWinStoreImm ws' w base origOff delta' imm) hslot hws
                    (Or.inr (Or.inr (Or.inr ⟨ws', ws1, w, base, origOff, delta', delta1, imm, hws, hop, rfl⟩)))
                else acc
              else acc
            | _ => acc
          else acc
        else acc
      applyDomWinSitesLoop p hsz plan rem (k + 1) acc'
    else acc

private def runDomWindowHoistAccWith (p : PackedIrProg) (cfg : CfgSummary) (flow : ExactFlow)
    (hsz : p.slots.size = 16 * p.numSlots) : WinReindexAcc p :=
  let dom := computeRpoIdom p cfg flow
  let plan := planDomWindows p cfg dom
  let initAcc : WinReindexAcc p := { prog := p, rel := WinReindexRel.refl p }
  applyDomWinSitesLoop p hsz plan plan.sitePcs.size 0 initAcc

/-- Rewrite `.fastWin*` `(winSlot, delta)` across intra-block segments and RPO dominator chains
    reusing precomputed `(cfg, flow)`. -/
def rewriteDomWindowsWith (p : PackedIrProg) (cfg : CfgSummary) (flow : ExactFlow) : PackedIrProg :=
  if hsz : p.slots.size = 16 * p.numSlots then
    (runDomWindowHoistAccWith p cfg flow hsz).prog
  else p

theorem rewriteDomWindowsWith_rel (p : PackedIrProg) (cfg : CfgSummary) (flow : ExactFlow) :
    WinReindexRel (rewriteDomWindowsWith p cfg flow) p := by
  unfold rewriteDomWindowsWith
  split
  · exact (runDomWindowHoistAccWith p cfg flow _).rel
  · exact WinReindexRel.refl p

/-- Standalone whole-block & RPO-dominator window hoisting rewrite on `p : PackedIrProg`. -/
def rewriteDomWindows (p : PackedIrProg) : PackedIrProg :=
  if hsz : p.slots.size = 16 * p.numSlots then
    let cfg := buildFastDomCfg p
    let flow := buildExactFlow p cfg
    (runDomWindowHoistAccWith p cfg flow hsz).prog
  else p

/-- **Universal Structural & Reindexing Relation (`rewriteDomWindows_rel`):**
    Holds unconditionally for EVERY `p : PackedIrProg` (`0` runtime validators). -/
theorem rewriteDomWindows_rel (p : PackedIrProg) :
    WinReindexRel (rewriteDomWindows p) p := by
  unfold rewriteDomWindows
  split
  · exact (runDomWindowHoistAccWith p _ _ _).rel
  · exact WinReindexRel.refl p

theorem rewriteDomWindows_wf (p : PackedIrProg) (hwf : PackedIrWf p) :
    PackedIrWf (rewriteDomWindows p) :=
  (rewriteDomWindows_rel p).wf hwf

/-- **Verified Whole-Block & RPO-Dominator Window Hoisting Pass (`domWindowHoistPass`):**
    Unifies `(winSlot, minOff)` within maximal unmodified segments and along RPO dominator chains
    before macro fusion (`0 sorry`, `0` runtime validators, universal `∀ p`). -/
def domWindowHoistPass : VerifiedPackedPass packedSemantics.runFuel where
  name       := "domWindowHoist"
  run        := rewriteDomWindows
  entryPc_eq := fun p => (rewriteDomWindows_rel p).hdr.entryPc_eq
  wf         := rewriteDomWindows_wf
  sound      := fun p sys _ fuel vm _ =>
    winReindexRel_sound (rewriteDomWindows_rel p) sys fuel vm

theorem domWindowHoistPass_numSlots_eq (p : PackedIrProg) :
    (domWindowHoistPass.run p).numSlots = p.numSlots :=
  (rewriteDomWindows_rel p).hdr.numSlots_eq

private structure LoadGroup where
  pc : Nat
  first : Reg × Int
  second : Option (Reg × Int)
  deriving Inhabited

private def loadAt? (p : PackedIrProg) (pc : Nat) : Option (Reg × Int) :=
  if pc < p.numSlots then
    match p.getSlot pc with
    | .fastWinLoad _ _ _ base off 0 => some (base, off.toInt)
    | _ => none
  else none

private def fitsGroup (a b : Reg × Int) : Bool :=
  a.1 == b.1 && a.2 ≤ b.2 && b.2 - a.2 ≤ 120

private def recordLoad (d : DomWinPlan) (pc : Nat) (off : Int) (tag : UInt8) : DomWinPlan :=
  let ids := d.siteSegs.push d.sitePcs.size.toUInt32
  ⟨d.sitePcs.push pc.toUInt32, ids, d.segMinOff.push (Int32.ofInt off), ids, d.groupWs.push tag⟩

private def recordGroup (d : DomWinPlan) (g : LoadGroup) (pc : Nat) : DomWinPlan :=
  let d := recordLoad d pc g.first.2 1
  match g.second with
  | some (_,off) => recordLoad d (pc+1) off 2
  | none => d

/-- The fallthrough emitter can reuse one or two live load windows. Align
    only consecutive load/compare groups with matching bases, increasing
    offsets and a combined span of at most 128 bytes. In particular, leave
    local interval coloring intact around stores and pointer updates. -/
private def chainPlan (p : PackedIrProg) : DomWinPlan :=
  let init : DomWinPlan := ⟨#[], #[], #[], #[], ByteArray.empty⟩
  let (plan, _, _, _) := forRange p.numSlots (init, 0, (none : Option LoadGroup), false) fun pc (d, next, group, linked) =>
    let skip := (d, next, group, linked)
    if pc < next then skip else
    match loadAt? p pc with
    | none => skip
    | some a =>
      let b := (loadAt? p (pc+1)).filter (fun x => x.1 != a.1)
      let endPc := pc + (if b.isSome then 2 else 1)
      if endPc ≥ p.numSlots then skip else
      let tail := p.getSlot endPc
      let branch := match tail with
        | .jcc64Reg .. | .jcc64Imm .. | .jcc32Reg .. | .jcc32Imm .. => true
        | _ => false
      if !branch && tail != .exit then skip else
      let fresh := (d, endPc+1, if branch then some (LoadGroup.mk pc a b) else none, false)
      match group with
      | none => fresh
      | some g =>
        let same := match g.second, b with
          | some x, some y => fitsGroup x y
          | none, none => true
          | _, _ => false
        if pc == next && fitsGroup g.first a && same then
          let d := if linked then d else recordGroup d g g.pc
          (recordGroup d g pc, endPc+1, if branch then some g else none, true)
        else fresh
  plan

private def chainAcc (p : PackedIrProg) : WinReindexAcc p :=
  let init : WinReindexAcc p := ⟨p, WinReindexRel.refl p⟩
  if h : p.slots.size = 16 * p.numSlots then
    let plan := chainPlan p
    applyDomWinSitesLoop p h plan plan.sitePcs.size 0 init
  else init

def chainWindowPass : VerifiedPackedPass packedSemantics.runFuel where
  name := "chainWindows"
  run p := (chainAcc p).prog
  entryPc_eq p := (chainAcc p).rel.hdr.entryPc_eq
  wf p := (chainAcc p).rel.wf
  sound p sys _ fuel vm _ := winReindexRel_sound (chainAcc p).rel sys fuel vm

theorem chainWindowPass_numSlots_eq (p : PackedIrProg) :
    (chainWindowPass.run p).numSlots = p.numSlots :=
  (chainAcc p).rel.hdr.numSlots_eq

#trjitt_verify_axioms chainWindowPass
#trjitt_verify_axioms chainWindowPass_numSlots_eq

/-- Composed verified core pipeline with RPO dominator window hoisting (`optimizePackedCore >>> domWindowHoistPass`). -/
def optimizePackedCoreHoisted : VerifiedPackedPass packedSemantics.runFuel :=
  VerifiedPackedPass.compose optimizePackedCore domWindowHoistPass

theorem optimizePackedCoreHoisted_numSlots_eq (p : PackedIrProg) :
    (optimizePackedCoreHoisted.run p).numSlots = p.numSlots := by
  unfold optimizePackedCoreHoisted VerifiedPackedPass.compose
  dsimp only
  rw [domWindowHoistPass_numSlots_eq, optimizePackedCore_numSlots_eq]

/-- Composed verified arena pipeline with RPO dominator window hoisting (`optimizePackedArena >>> domWindowHoistPass`). -/
def optimizePackedArenaHoisted : VerifiedPackedPass packedSemantics.runFuel :=
  VerifiedPackedPass.compose optimizePackedArena domWindowHoistPass

theorem optimizePackedArenaHoisted_numSlots_eq (p : PackedIrProg) :
    (optimizePackedArenaHoisted.run p).numSlots = p.numSlots := by
  unfold optimizePackedArenaHoisted VerifiedPackedPass.compose
  dsimp only
  rw [domWindowHoistPass_numSlots_eq, optimizePackedArena_numSlots_eq]

/-! ## 5. Concrete Kernel-Checked Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Build a small well-formed `PackedIrProg` from an explicit list of ops and leader PCs. -/
private def mkWitnessProg (ops : List IrOpView) (leadPcs : List Nat) : PackedIrProg :=
  let n := ops.length
  let baseProg : PackedIrProg := {
    version  := .v0
    cfg      := {}
    entryPc  := 0
    numSlots := n
    slots    := zeroByteArray (16 * n)
    leaders  := leadPcs.foldl (fun bs pc => bs.set pc) ((BitSet.empty n).set 0)
    rawText  := zeroByteArray (8 * n)
  }
  (ops.zipIdx).foldl (fun acc (op, pc) => acc.setSlot pc op) baseProg

/-- Kernel-reducible exact `MachPlan` guarded-slice & `WindowGuardPlan` counter over `[cur, endPc)`
    matching `MachPlan.buildOneMachBlock`'s `fwWs == g0.winSlot && fwBase == g0.baseReg && fwMin == g0.minOff`
    rule (structurally recursive on `Nat`, zero `while`). Returns `(guardedSlices, totalGuards)`. -/
private def fastWinSpanOf (op : IrOpView) : Bool × UInt8 × Bool × Reg × Int32 × UInt32 :=
  match op with
  | .fastWinLoad ws w _ base origOff delta =>
    (true, ws &&& 1, false, base, Int32.ofInt (origOff.toInt - (delta.toNat : Int)), (delta.toNat + w.bytes.toNat).toUInt32)
  | .fastWinStoreReg ws w base _ origOff delta =>
    (true, ws &&& 1, true, base, Int32.ofInt (origOff.toInt - (delta.toNat : Int)), (delta.toNat + w.bytes.toNat).toUInt32)
  | .fastWinStoreImm ws w base origOff delta _ =>
    (true, ws &&& 1, true, base, Int32.ofInt (origOff.toInt - (delta.toNat : Int)), (delta.toNat + w.bytes.toNat).toUInt32)
  | _ => (false, 0, false, 0, 0, 0)

private def maskHasReg11 (mask : UInt16) (r : Reg) : Bool :=
  r.toNat < 11 && ((mask &&& ((1 : UInt16) <<< r.toUInt16)) != 0)

private def countGuardedSlicesLoop (p : PackedIrProg) (endPc : Nat) :
    Nat → Nat → Bool → WindowGuardPlan → Bool → WindowGuardPlan → UInt16 → Nat → Nat → Nat × Nat
  | 0, _, _, _, _, _, _, sCnt, gCnt => (sCnt, gCnt)
  | fuel + 1, cur, inG, g0, hasG1, g1, wMask, sCnt, gCnt =>
    if cur < endPc then
      let op := p.getSlot cur
      let nextPc := cur + op.slotStride
      if !inG then
        let (isFw, fwWs, fwWr, fwBase, fwMin, fwSpan) := fastWinSpanOf op
        if isFw then
          let g : WindowGuardPlan := {
            winSlot := fwWs, writable := fwWr, baseReg := fwBase,
            minOff := fwMin, span := fwSpan, clobbersHostReg := false, coldDeoptSliceId := 0
          }
          let defM := op.defRegMask
          let keep := !maskHasReg11 defM g.baseReg
          countGuardedSlicesLoop p endPc fuel nextPc keep g false default defM (sCnt + 1) (gCnt + 1)
        else
          countGuardedSlicesLoop p endPc fuel nextPc false default false default 0 sCnt gCnt
      else if op.closesWindowSlice then
        countGuardedSlicesLoop p endPc fuel nextPc false default false default 0 sCnt gCnt
      else
        let (isFw, fwWs, fwWr, fwBase, fwMin, fwSpan) := fastWinSpanOf op
        if isFw then
          if fwWs == g0.winSlot && fwBase == g0.baseReg && fwMin == g0.minOff then
            let g0' := { g0 with writable := g0.writable || fwWr, span := max g0.span fwSpan }
            let defM := op.defRegMask
            let keep := !maskHasReg11 defM g0'.baseReg && (!hasG1 || !maskHasReg11 defM g1.baseReg)
            countGuardedSlicesLoop p endPc fuel nextPc keep g0' hasG1 g1 (wMask ||| defM) sCnt gCnt
          else if hasG1 && fwWs == g1.winSlot && fwBase == g1.baseReg && fwMin == g1.minOff then
            let g1' := { g1 with writable := g1.writable || fwWr, span := max g1.span fwSpan }
            let defM := op.defRegMask
            let keep := !maskHasReg11 defM g0.baseReg && !maskHasReg11 defM g1'.baseReg
            countGuardedSlicesLoop p endPc fuel nextPc keep g0 true g1' (wMask ||| defM) sCnt gCnt
          else if !hasG1 && fwWs != g0.winSlot && !maskHasReg11 wMask fwBase then
            let g1' : WindowGuardPlan := {
              winSlot := fwWs, writable := fwWr, baseReg := fwBase,
              minOff := fwMin, span := fwSpan, clobbersHostReg := false, coldDeoptSliceId := 0
            }
            let defM := op.defRegMask
            let keep := !maskHasReg11 defM g0.baseReg && !maskHasReg11 defM g1'.baseReg
            countGuardedSlicesLoop p endPc fuel nextPc keep g0 true g1' (wMask ||| defM) sCnt (gCnt + 1)
          else
            let g : WindowGuardPlan := {
              winSlot := fwWs, writable := fwWr, baseReg := fwBase,
              minOff := fwMin, span := fwSpan, clobbersHostReg := false, coldDeoptSliceId := 0
            }
            let defM := op.defRegMask
            let keep := !maskHasReg11 defM g.baseReg
            countGuardedSlicesLoop p endPc fuel nextPc keep g false default defM (sCnt + 1) (gCnt + 1)
        else
          let defM := op.defRegMask
          if maskHasReg11 defM g0.baseReg || (hasG1 && maskHasReg11 defM g1.baseReg) then
            countGuardedSlicesLoop p endPc fuel nextPc false default false default 0 sCnt gCnt
          else
            countGuardedSlicesLoop p endPc fuel nextPc true g0 hasG1 g1 (wMask ||| defM) sCnt gCnt
    else (sCnt, gCnt)

private def countBlockGuardedSlices (p : PackedIrProg) (startPc endPc : Nat) : Nat × Nat :=
  countGuardedSlicesLoop p endPc (endPc - startPc) startPc false default false default 0 0 0

/-- **Witness 1 (Intra-Block Reverse-Offset & ALU-Interruption Slice Collapse):**
    Single basic block accessing `[r6 + 24]` (`minOff = 24`), an unrelated ALU op, `[r6 + 0]`
    (`minOff = 0`), and `[r6 + 16]` (`minOff = 16`):
    - Before `domWindowHoistPass`: **3 separate guarded slices / 3 `WindowGuardPlan`s**.
    - After `domWindowHoistPass`: collapses into **1 single guarded slice / 1 `WindowGuardPlan`**
      (`ws = 0, minOff = 0, span = 32`)! -/
private def witnessIntraBlockProg : PackedIrProg :=
  mkWitnessProg [
    .fastWinLoad 0 .b8 1 6 24 0,
    .alu64Imm .add 1 7,
    .fastWinLoad 0 .b8 2 6 0 0,
    .fastWinStoreReg 0 .b8 6 1 16 0,
    .exit
  ] [0]

private def witnessIntraBlockHoisted : PackedIrProg :=
  domWindowHoistPass.run witnessIntraBlockProg

set_option maxRecDepth 4096 in
theorem witness_intraBlock_slice_collapse :
    countBlockGuardedSlices witnessIntraBlockProg 0 5 = (3, 3) ∧
    countBlockGuardedSlices witnessIntraBlockHoisted 0 5 = (1, 1) ∧
    witnessIntraBlockHoisted.getSlot 0 = .fastWinLoad 0 .b8 1 6 24 24 ∧
    witnessIntraBlockHoisted.getSlot 2 = .fastWinLoad 0 .b8 2 6 0 0 ∧
    witnessIntraBlockHoisted.getSlot 3 = .fastWinStoreReg 0 .b8 6 1 16 16 := by
  decide

/-- **Witness 2 (Dual-Base Interleaved Reverse-Offset Slice Collapse):**
    Single block alternating `r6` (`+24`, `+0`) and `r7` (`+8`, `+0`) all initially colliding on
    `ws = 0` with separate `minOff`s:
    - Before `domWindowHoistPass`: `4` separate guarded slices (`4` `WindowGuardPlan`s).
    - After `domWindowHoistPass`: `1` single `.guarded2` slice (`2` `WindowGuardPlan`s: `r6` on `win0`, `r7` on `win1`)! -/
private def witnessDualBaseProg : PackedIrProg :=
  mkWitnessProg [
    .fastWinLoad 0 .b8 1 6 24 0,
    .fastWinLoad 0 .b8 2 7 8 0,
    .fastWinLoad 0 .b8 3 6 0 0,
    .fastWinLoad 0 .b8 4 7 0 0,
    .exit
  ] [0]

private def witnessDualBaseHoisted : PackedIrProg :=
  domWindowHoistPass.run witnessDualBaseProg

theorem witness_dualBase_slice_collapse :
    countBlockGuardedSlices witnessDualBaseProg 0 5 = (4, 4) ∧
    countBlockGuardedSlices witnessDualBaseHoisted 0 5 = (1, 2) ∧
    witnessDualBaseHoisted.getSlot 0 = .fastWinLoad 0 .b8 1 6 24 24 ∧
    witnessDualBaseHoisted.getSlot 1 = .fastWinLoad 1 .b8 2 7 8 8 ∧
    witnessDualBaseHoisted.getSlot 2 = .fastWinLoad 0 .b8 3 6 0 0 ∧
    witnessDualBaseHoisted.getSlot 3 = .fastWinLoad 1 .b8 4 7 0 0 := by
  decide

/-- **Witness 3 (Cross-Block RPO Dominator Diamond & Reverse-Offset Alignment):**
    4-block diamond `B0 -> {B1, B2} -> B3`:
    - `B0` (`pc = 0..1`): `fastWinLoad 0 .b8 r1 r6 24 0`, `jcc64Imm .eq r1 (+2) 0` (to `B2` at pc 4)
    - `B1` (`pc = 2..3`): `fastWinLoad 1 .b8 r2 r6 0 0`, `ja (+1)` (to `B3` at pc 5)
    - `B2` (`pc = 4`): `alu64Imm .add r1 7` (falls through to `B3`, does not clobber `r6`)
    - `B3` (`pc = 5..6`): `fastWinLoad 1 .b8 r3 r6 40 0`, `exit`
    Proves `computeRpoIdom` recovers `idom[B1] = idom[B2] = idom[B3] = B0`, `r6` is clean on all
    paths `B0 ->* B3`, and all 3 blocks unify onto `(ws = 0, minOff = 0)`! -/
private def witnessDiamondProg : PackedIrProg :=
  mkWitnessProg [
    .fastWinLoad 0 .b8 1 6 24 0,
    .jcc64Imm .eq 1 2 0,
    .fastWinLoad 1 .b8 2 6 0 0,
    .ja 1,
    .alu64Imm .add 1 7,
    .fastWinLoad 1 .b8 3 6 40 0,
    .exit
  ] [0, 2, 4, 5]

private def witnessDiamondDom : RpoDomInfo :=
  let cfg := buildFastDomCfg witnessDiamondProg
  let flow := buildExactFlow witnessDiamondProg cfg
  computeRpoIdom witnessDiamondProg cfg flow

private def witnessDiamondHoisted : PackedIrProg :=
  domWindowHoistPass.run witnessDiamondProg

set_option maxRecDepth 4096 in
theorem witness_diamond_idom_and_unify :
    witnessDiamondDom.getIdom 0 = noBlockId ∧
    witnessDiamondDom.getIdom 1 = 0 ∧
    witnessDiamondDom.getIdom 2 = 0 ∧
    witnessDiamondDom.getIdom 3 = 0 ∧
    witnessDiamondDom.isRegCleanFromIdom 3 6 = true ∧
    witnessDiamondDom.isRegCleanFromIdom 3 1 = false ∧
    witnessDiamondHoisted.getSlot 0 = .fastWinLoad 0 .b8 1 6 24 24 ∧
    witnessDiamondHoisted.getSlot 2 = .fastWinLoad 0 .b8 2 6 0 0 ∧
    witnessDiamondHoisted.getSlot 5 = .fastWinLoad 0 .b8 3 6 40 40 := by
  decide

/-- **Witness 4 (Clobber Isolation & Call Clobber Mask):**
    In a 2-block call chain `B0 (callSyscall) -> B1`, `B0` clobbers caller-saved `r0..r5`
    (`callClobberMask = 0x003F`) while preserving callee-saved `r6..r9` (so `B0` and `B1` still
    unify `r6` onto `ws = 0, minOff = 0`).
    And in a diamond where one branch modifies `r6`, `domCleanMask` clears bit `6` at the merge! -/
private def witnessCallPreserveProg : PackedIrProg :=
  mkWitnessProg [
    .fastWinLoad 0 .b8 1 6 24 0,
    .callSyscall 1,
    .fastWinLoad 1 .b8 2 6 0 0,
    .exit
  ] [0, 2]

private def witnessCallDom : RpoDomInfo :=
  let cfg := buildFastDomCfg witnessCallPreserveProg
  let flow := buildExactFlow witnessCallPreserveProg cfg
  computeRpoIdom witnessCallPreserveProg cfg flow

private def witnessCallHoisted : PackedIrProg :=
  domWindowHoistPass.run witnessCallPreserveProg

private def witnessDiamondClobberProg : PackedIrProg :=
  mkWitnessProg [
    .fastWinLoad 0 .b8 1 6 24 0,
    .jcc64Imm .eq 1 2 0,
    .alu64Imm .add 6 8,
    .ja 1,
    .alu64Imm .add 1 7,
    .fastWinLoad 1 .b8 3 6 0 0,
    .exit
  ] [0, 2, 4, 5]

private def witnessDiamondClobberDom : RpoDomInfo :=
  let cfg := buildFastDomCfg witnessDiamondClobberProg
  let flow := buildExactFlow witnessDiamondClobberProg cfg
  computeRpoIdom witnessDiamondClobberProg cfg flow

set_option maxRecDepth 4096 in
theorem witness_clobber_and_call_semantics :
    (witnessCallDom.getBlockDefMask 0 &&& callClobberMask) = callClobberMask ∧
    (witnessCallDom.getBlockDefMask 0 &&& regBit 6) = 0 ∧
    witnessCallDom.getIdom 1 = 0 ∧
    witnessCallDom.isRegCleanFromIdom 1 6 = true ∧
    witnessCallHoisted.getSlot 0 = .fastWinLoad 0 .b8 1 6 24 24 ∧
    witnessCallHoisted.getSlot 2 = .fastWinLoad 0 .b8 2 6 0 0 ∧
    witnessDiamondClobberDom.getIdom 3 = 0 ∧
    witnessDiamondClobberDom.isRegCleanFromIdom 3 6 = false := by
  decide

end NonVacuityWitnesses

/-! ## 6. Axiom-Purity Gates (`[propext, Classical.choice, Quot.sound]` Only) -/

#trjitt_verify_axioms WinReindexRel.refl
#trjitt_verify_axioms WinReindexRel.wf
#trjitt_verify_axioms winReindexRel_step_eq
#trjitt_verify_axioms winReindexRel_stepSim
#trjitt_verify_axioms winReindexRel_runState_eq
#trjitt_verify_axioms winReindexRel_sound
#trjitt_verify_axioms rewriteDomWindowsWith_rel
#trjitt_verify_axioms rewriteDomWindows_rel
#trjitt_verify_axioms rewriteDomWindows_wf
#trjitt_verify_axioms domWindowHoistPass
#trjitt_verify_axioms domWindowHoistPass_numSlots_eq
#trjitt_verify_axioms optimizePackedCoreHoisted
#trjitt_verify_axioms optimizePackedCoreHoisted_numSlots_eq
#trjitt_verify_axioms optimizePackedArenaHoisted
#trjitt_verify_axioms optimizePackedArenaHoisted_numSlots_eq
#trjitt_verify_axioms witness_intraBlock_slice_collapse
#trjitt_verify_axioms witness_dualBase_slice_collapse
#trjitt_verify_axioms witness_diamond_idom_and_unify
#trjitt_verify_axioms witness_clobber_and_call_semantics

end Trjitt.Ir
