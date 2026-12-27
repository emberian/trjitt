-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate
import Trjitt.SkewSpan
import Trjitt.Backend.MachPlan
import Trjitt.Backend.MachPlanBounds
import Trjitt.Backend.VerifiedTarget
import Trjitt.ExportsProved

/-!
# Target-Independent Knuth Spanning-Tree Chord Metering (`Trjitt.Ir.SkewMeter`)

Places compute-unit charges and out-of-compute tests across the control-flow graph of a
`PackedIrProg` and its target-independent `MachPlan` (`Array MachBlock`), following Knuth's
spanning-tree counter placement:

1. **Pre-funded spanning-tree potential (`MeterAt`, `planMeter`, `checkMeter`, `checkedMeter`):**
   - At each block `b`, the fast compute register `meterCu` carries `vm.cu.toInt + pot` with
     `pot = phi(b)` at the block head and `pot = behind(b) := phi(b) - charge(b) + cost(b)` at
     the block end.
   - Spanning-tree blocks run with `charge = 0` and `test = false` (`0` metering instructions);
     non-tree chord blocks refund unused worst-case slack (`charge ≤ 0`, `test = false`).
   - `phi = 0` at `ir.entryPc` and every callee entry, and `behind = 0` (`pot = 0`) at every
     `.callSyscall`, `.callImm`, `.callReg`, and `.exit` block, preserving the exact consensus
     boundary between pre-syscall `ExitCode.outOfCompute` and in-syscall `ExitCode.syscallAbort`.
2. **Chord-metered operational machine + `SkewSpan` `stitchSkew` handover:**
   - `ChordState` / `chordFastStep` executes hot blocks using `meterCu` directly; on any tested
     low-CU block (`test = true ∧ meterCu < charge`) or mid-block trap/deopt, it executes bounded
     silent flush slack (`meterCu := meterCu - pot`, restoring `pot = 0` at a `Skew.ObservePt`)
     and crosses via `SkewSpan.Handover` / `Skew.stitchSkew` into `packedColdStep`.
   - Proves `chord_stitch_splitInterprets`, `chord_stitch_observesWithin`,
     `chord_stitch_effect_conservation_sound`, and `chord_syscall_yieldObsEq_sound` (`YieldObsEq`
     and `OutcomeObsEq` against `packedSemantics.runFuel` at every fuel and initial `cu` budget).
3. **Target-independent `Skew.compose` with `VerifiedTarget` (`X64Safe` & `Arm64Safe`):**
   - Stacks `Sbpf.runFuel` -> `SkewMeter` (`chordStitchedSkew`) -> `VerifiedTarget` native host
     execution via `Skew.compose`, instantiated explicitly on both `X64Safe.target` and
     `Arm64Safe.target`, plus a concrete loop + diamond + syscall + exit witness program.
-/

set_option autoImplicit false

namespace Trjitt.Ir.SkewMeter

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Backend
open Trjitt.Backend.TargetCfgSim
open Trjitt.SkewSpan
open Trjitt.ExportsProved

/-! ## 1. Target-Independent Knuth Spanning-Tree Meter Planner & Total Verifier -/

/-- Per-block potential and counter placement certificate for a `MachBlock`. -/
structure MeterAt where
  /-- `meterCu - vm.cu.toInt` at the block head (`≤ 0`). -/
  phi    : Int := 0
  /-- Deducted from `meterCu` at the block head (`0` on spanning-tree edges, `< 0` on refund chords). -/
  charge : Int := 0
  /-- Whether the block head checks `meterCu < charge` and flushes to the cold stepper. -/
  test   : Bool := false
  /-- Minimum CUs up to the block's first faulting op or end (`≥ 1`). -/
  sure   : Nat := 0
  /-- Upper bound on cumulative untested CUs reaching this block head (`≤ bound`). -/
  run    : Nat := 0
  /-- Total static CU sum of the enclosing function (for leaf callees). -/
  out    : Nat := 0
  /-- True iff no block in the enclosing function executes `.callImm` or `.callReg`. -/
  leaf   : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Net compute units paid at the block head relative to actual guest CUs at entry. -/
@[inline] def MeterAt.paid (m : MeterAt) : Int :=
  m.charge - m.phi

/-- Residual potential slack at the end of a block of worst-case cost `cost`. -/
@[inline] def MeterAt.behind (m : MeterAt) (cost : Nat) : Int :=
  m.phi - m.charge + (cost : Int)

/-- Target-independent control-flow terminator classification of a `MachBlock`. -/
inductive MeterEnd where
  | jump  (t : Nat)
  | cond  (t e : Nat)
  | call  (t ret : Nat)
  | host  (ret : Nat)
  | callx (ret : Nat)
  | exit
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Outgoing intra-function successor slot PCs of a `MeterEnd`. -/
def MeterEnd.succs : MeterEnd → List Nat
  | .jump t => [t]
  | .cond t e => [t, e]
  | .call _ r | .host r | .callx r => [r]
  | .exit => []

/-- Minimum compute units charged by an `IrOpView` when execution continues past it. -/
def minCuOf : IrOpView → Nat
  | .macroOp _ _ ct ca .. => min (IrOpView.decodeMacroCu ct) (IrOpView.decodeMacroCu ca)
  | op => op.maxCu

theorem decodeMacroCu_pos (raw : UInt8) : 1 ≤ IrOpView.decodeMacroCu raw := by
  unfold IrOpView.decodeMacroCu
  split
  · omega
  · rename_i hne
    have h0 : raw.toNat ≠ 0 := fun h => hne (beq_iff_eq.mpr (UInt8.toNat_inj.mp h))
    omega

theorem minCuOf_pos (op : IrOpView) : 1 ≤ minCuOf op := by
  cases op with
  | nop c =>
    simp only [minCuOf, IrOpView.maxCu]
    by_cases hc : c = 0
    · simp [hc]
    · have hne : (c == 0) = false := beq_eq_false_iff_ne.mpr hc
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : c.toNat ≠ 0 := fun h => hc (UInt8.toNat_inj.mp h)
      omega
  | macroOp _ _ ct ca _ _ _ _ _ _ =>
    simp only [minCuOf]
    exact Nat.le_min.mpr ⟨decodeMacroCu_pos ct, decodeMacroCu_pos ca⟩
  | _ =>
    simp only [minCuOf, IrOpView.maxCu]
    omega

theorem minCuOf_le_maxCu (op : IrOpView) : minCuOf op ≤ op.maxCu := by
  cases op with
  | macroOp _ _ ct ca _ _ _ _ _ _ =>
    unfold minCuOf IrOpView.maxCu
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)
  | _ => exact Nat.le_refl _

theorem maxCu_pos (op : IrOpView) : 1 ≤ op.maxCu :=
  Nat.le_trans (minCuOf_pos op) (minCuOf_le_maxCu op)

/-- Whether an `IrOpView` inside a block can halt for a reason other than compute exhaustion. -/
def mayFault : IrOpView → Bool
  | .ldx .. | .stx .. | .stImm .. | .fastFrameLoad .. | .fastFrameStoreReg .. | .fastFrameStoreImm ..
  | .fastWinLoad .. | .fastWinStoreReg .. | .fastWinStoreImm .. | .empty => true
  | .alu64Imm a .. | .alu64Reg a .. | .alu32Imm a .. | .alu32Reg a .. | .fusedCmpBranch _ _ a .. =>
    a == .div || a == .mod || a == .sdiv || a == .smod
  | .macroOp .constUdiv64 .. | .macroOp .constUdiv32 ..
  | .macroOp .winLoadPair64 .. | .macroOp .winStorePair64 .. | .macroOp .pubkeyEqBranch .. => true
  | _ => false

/-- Classify how a block ends from its final operation `op` at `pc` with block end `endPc`. -/
def endOf (op : IrOpView) (pc endPc : Nat) : MeterEnd :=
  match op with
  | .ja off => .jump (jumpTargetPc pc off)
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
    .cond (jumpTargetPc pc off) endPc
  | .fusedCmpBranch _ _ _ _ _ _ off _ _ => .cond (jumpTargetPc (pc + 1) off) endPc
  | .macroOp .pubkeyEqBranch span _ _ _ _ _ _ _ arg1 =>
    .cond ((pc : Int) + span.toNat + (Int16.ofUInt16 arg1.toUInt16).toInt).toNat endPc
  | .callImm t => .call t.toNat endPc
  | .callSyscall _ => .host endPc
  | .callReg _ => .callx endPc
  | .exit | .empty => .exit
  | _ => .jump endPc

/-- Structurally-recursive scan of `[pc, endPc)` computing `(terminator, sureMinCu)`. -/
def scan (ir : PackedIrProg) (endPc : Nat) : Nat → Nat → Nat → Option Nat → MeterEnd × Nat
  | 0, _, cu, sure => (.jump endPc, sure.getD cu)
  | fuel + 1, pc, cu, sure =>
    let op := ir.getSlot pc
    let sure' := if sure.isNone && mayFault op then some (cu + 1) else sure
    let cu' := cu + minCuOf op
    let next := pc + op.slotSpan
    if next < endPc then scan ir endPc fuel next cu' sure' else (endOf op pc endPc, sure'.getD cu')

/-- Scan a target-independent `MachBlock`. -/
def scanBlock (ir : PackedIrProg) (blk : MachBlock) : MeterEnd × Nat :=
  scan ir blk.endPc.toNat (blk.endPc.toNat - blk.startPc.toNat + 1) blk.startPc.toNat 0 none

theorem scan_sure_pos (ir : PackedIrProg) (endPc : Nat) :
    ∀ (fuel pc cu : Nat) (sure : Option Nat),
      (∀ v, sure = some v → 1 ≤ v) → (fuel = 0 → 1 ≤ cu) →
      1 ≤ (scan ir endPc fuel pc cu sure).2
  | 0, _, cu, none, _, h0 => h0 rfl
  | 0, _, _, some v, hs, _ => hs v rfl
  | fuel + 1, pc, cu, sure, hs, _ => by
    unfold scan
    dsimp only
    have hmin := minCuOf_pos (ir.getSlot pc)
    have hs' : ∀ v, (if sure.isNone && mayFault (ir.getSlot pc) then some (cu + 1) else sure) = some v → 1 ≤ v := by
      intro v hv
      split at hv
      · cases hv; omega
      · exact hs v hv
    split
    · exact scan_sure_pos ir endPc fuel _ _ _ hs' (fun _ => by omega)
    · cases h : (if sure.isNone && mayFault (ir.getSlot pc) then some (cu + 1) else sure) with
      | none => exact Nat.le_trans hmin (Nat.le_add_left _ _)
      | some v => exact hs' v h

theorem scanBlock_sure_pos (ir : PackedIrProg) (blk : MachBlock) :
    1 ≤ (scanBlock ir blk).2 :=
  scan_sure_pos ir blk.endPc.toNat _ blk.startPc.toNat 0 none
    (fun _ hv => by cases hv) (fun h0 => by omega)

/-- Maximum untested compute units allowed along any test-free path. -/
def bound : Nat := 1024

/-- Maximum magnitude of `phi` or `charge`. -/
def reach : Nat := 2 ^ 20

/-- Maximum pre-funded potential slack per DAG region. -/
def room : Nat := 1024

/-! ### 1.1 Total Structurally-Recursive Union-Find & Knuth Spanning-Tree Planner -/

/-- Weighted union-find with bounded structural `findLoop` (`0` `for ... in` loops, `0` `partial`). -/
structure Uf where
  up   : Array Nat
  rank : Array Nat

def Uf.init (sz : Nat) : Uf where
  up   := Array.range sz
  rank := Array.replicate sz 0

def Uf.findLoop (u : Uf) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x =>
    let p := u.up[x]?.getD x
    if p == x then x else Uf.findLoop u fuel p

def Uf.find (u : Uf) (x : Nat) : Nat :=
  u.findLoop u.up.size x

def Uf.join (u : Uf) (a b : Nat) : Uf :=
  let ra := u.find a
  let rb := u.find b
  if ra == rb then u
  else
    let rka := u.rank[ra]?.getD 0
    let rkb := u.rank[rb]?.getD 0
    if rka ≤ rkb then
      let rank' := if rka == rkb then u.rank.set! rb (rkb + 1) else u.rank
      { up := u.up.set! ra rb, rank := rank' }
    else
      { up := u.up.set! rb ra, rank := u.rank }

/-- Map slot `pc` to its planned block index in `0 .. n - 1`, or `n` if none. -/
def blockAt (idx : Array Nat) (n pc : Nat) : Nat :=
  idx[pc]?.getD n

/-- Build the `pc -> blockIdx` lookup table of length `ir.numSlots + 1` via `Nat.fold`. -/
def buildIdx (ir : PackedIrProg) (blocks : Array MachBlock) : Array Nat :=
  Nat.fold blocks.size
    (fun i _ a => a.set! blocks[i]!.startPc.toNat i)
    (Array.replicate (ir.numSlots + 1) blocks.size)

private def collectOrder (idx : Array Nat) (n numSlots : Nat) : Array Nat :=
  Nat.fold numSlots
    (fun pc _ acc =>
      let i := blockAt idx n pc
      if i < n then acc.push i else acc)
    (Array.emptyWithCapacity n)

private def scanAllBlocks (ir : PackedIrProg) (blocks : Array MachBlock) :
    Array MeterEnd × Array Nat :=
  Nat.fold blocks.size
    (fun i _ (es, ms) =>
      let r := scanBlock ir blocks[i]!
      (es.push r.1, ms.push r.2))
    (Array.emptyWithCapacity blocks.size, Array.emptyWithCapacity blocks.size)

private def analyzeEdges (idx : Array Nat) (pos : Array Nat) (ends : Array MeterEnd) (n : Nat) :
    Array Bool × Uf :=
  Nat.fold n
    (fun i _ (hdr0, fn0) =>
      (ends[i]!.succs).foldl
        (fun (hdr, fn) t =>
          let j := blockAt idx n t
          if j < n then
            let isBack := pos[j]! ≤ pos[i]!
            let isPostCall := match ends[i]! with
              | .call _ _ | .callx _ | .host _ => true
              | _ => false
            let hdr' := if isBack || isPostCall then hdr.set! j true else hdr
            (hdr', fn.join i j)
          else (hdr, fn))
        (hdr0, fn0))
    (Array.replicate n false, Uf.init n)

private def analyzeFns (blocks : Array MachBlock) (ends : Array MeterEnd) (fn : Uf) :
    Array Bool × Array Nat :=
  Nat.fold blocks.size
    (fun i _ (calls, sz) =>
      let r := fn.find i
      let sz' := sz.set! r (sz[r]! + blocks[i]!.blockMaxCu.toNat)
      let calls' := match ends[i]! with
        | .call _ _ | .callx _ => calls.set! r true
        | _ => calls
      (calls', sz'))
    (Array.replicate blocks.size false, Array.replicate blocks.size 0)

private def forwardRunPass (blocks : Array MachBlock) (idx pos order : Array Nat)
    (ends : Array MeterEnd) (n : Nat) (test0 : Array Bool) : Array Bool × Array Nat :=
  Nat.fold order.size
    (fun k _ (test, run) =>
      let i := order[k]!
      let cost := blocks[i]!.blockMaxCu.toNat
      let before0 := if test[i]! then 0 else run[i]!
      let (test', before) :=
        if !test[i]! && before0 + cost > bound then (test.set! i true, 0)
        else (test, before0)
      let after := match ends[i]! with
        | .host _ => 0
        | _ => before + cost
      let run' := (ends[i]!.succs).foldl
        (fun rAcc t =>
          let j := blockAt idx n t
          if j < n && pos[j]! > pos[i]! then
            rAcc.set! j (max rAcc[j]! after)
          else rAcc)
        run
      (test', run'))
    (test0, Array.replicate n 0)

private def buildPotClasses (idx : Array Nat) (ends : Array MeterEnd) (test : Array Bool)
    (n : Nat) : Uf :=
  let z := 2 * n
  let node := fun (t : Nat) =>
    let j := blockAt idx n t
    if j < n then j else z
  Nat.fold n
    (fun i _ u0 =>
      let u1 := if test[i]! then u0.join i z else u0
      let pairs : List (Nat × Nat) := match ends[i]! with
        | .jump t => [(n + i, node t)]
        | .cond t e => [(n + i, node t), (n + i, node e)]
        | .call _ r | .host r | .callx r => [(n + i, z), (node r, z)]
        | .exit => [(n + i, z)]
      pairs.foldl (fun u (a, b) => u.join a b) u1)
    (Uf.init (z + 1))

private def reverseCreditPass (blocks : Array MachBlock) (order : Array Nat)
    (test : Array Bool) (u : Uf) (n zr : Nat) : Array Nat :=
  let z := 2 * n
  Nat.fold order.size
    (fun step _ cred =>
      let i := order[order.size - 1 - step]!
      if test[i]! then cred
      else
        let rh := u.find i
        let re := u.find (n + i)
        if rh == zr then cred
        else
          let endCred := if re == zr then 0 else cred[re]!
          let need := blocks[i]!.blockMaxCu.toNat + endCred
          if need ≤ room then cred.set! rh (max cred[rh]! need) else cred)
    (Array.replicate (z + 1) 0)

/-- **Target-independent Knuth spanning-tree potential planner (`planMeter`).**
    Computes pre-funded potential `phi ≤ 0` across equivalence classes of CFG edges so that
    heaviest spanning-tree branches run with `charge = 0` and `test = false`, lighter chord
    branches refund unused slack (`charge < 0`, `test = false`), and every `.callSyscall`,
    `.callImm`, `.callReg`, and `.exit` finishes with `behind = 0` (`pot = 0`).
    Implemented with 100% total structurally-recursive `Nat.fold` / `List.foldl` passes. -/
def planMeter (ir : PackedIrProg) (blocks : Array MachBlock) (callee : Nat → Bool) :
    Array MeterAt :=
  let n := blocks.size
  let idx := buildIdx ir blocks
  let order := collectOrder idx n ir.numSlots
  let pos := Nat.fold order.size (fun k _ p => p.set! order[k]! k) (Array.replicate (n + 1) n)
  let (ends, mins) := scanAllBlocks ir blocks
  let (hdr, fn) := analyzeEdges idx pos ends n
  let (calls, size) := analyzeFns blocks ends fn
  let testInit := Nat.fold n
    (fun i _ t =>
      let sp := blocks[i]!.startPc.toNat
      let cx := match ends[i]! with | .callx _ => true | _ => false
      if hdr[i]! || cx || sp == ir.entryPc || callee sp then t.set! i true else t)
    (Array.replicate n false)
  let (test1, run) := forwardRunPass blocks idx pos order ends n testInit
  let u := buildPotClasses idx ends test1 n
  let z := 2 * n
  let zr := u.find z
  -- Any block whose head unified with the zero-potential class `zr` must test at entry (`phi = 0`).
  let test2 := Nat.fold n
    (fun i _ t => if u.find i == zr then t.set! i true else t)
    test1
  let cred := reverseCreditPass blocks order test2 u n zr
  Nat.fold n
    (fun i _ out =>
      let rh := u.find i
      let re := u.find (n + i)
      let a : Int := if rh == zr then 0 else -(Int.ofNat cred[rh]!)
      let b : Int := if re == zr then 0 else -(Int.ofNat cred[re]!)
      let cost : Int := Int.ofNat blocks[i]!.blockMaxCu.toNat
      let charge : Int := a + cost - b
      let f := fn.find i
      out.push {
        phi    := a
        charge := charge
        test   := test2[i]!
        sure   := mins[i]!
        run    := run[i]!
        out    := size[f]!
        leaf   := !calls[f]!
      })
    (Array.emptyWithCapacity n)

/-! ### 1.2 Total Meter Checker (`checkMeter`), Plain Fallback (`plainMeter`), & `checkedMeter_sound` -/

/-- Whether successor block `k` accommodates `after` untested CUs from a predecessor. -/
def MeterAt.roomOk (k : MeterAt) (after : Nat) : Bool :=
  k.test || decide (after ≤ k.run)

/-- Boolean verification of block `i` in a meter plan `ms` over `blocks : Array MachBlock`. -/
def blockOk (ir : PackedIrProg) (blocks : Array MachBlock) (callee : Nat → Bool)
    (ms : Array MeterAt) (idx : Array Nat) (i : Nat) : Bool :=
  let n := blocks.size
  let blk := blocks[i]!
  let m := ms[i]!
  let cost := blk.blockMaxCu.toNat
  let es := scanBlock ir blk
  let behind : Int := m.phi - m.charge + (cost : Int)
  let before := if m.test then 0 else m.run
  let step := fun (t after : Nat) =>
    let j := blockAt idx n t
    if j < n then
      let k := ms[j]!
      k.phi == behind && k.out == m.out && k.leaf == m.leaf && k.roomOk after
    else behind == 0
  blockAt idx n blk.startPc.toNat == i &&
  m.sure == es.2 &&
  decide (0 < cost) &&
  decide (before + cost ≤ bound) &&
  decide (m.phi ≤ 0) &&
  decide (behind ≤ 0) &&
  (m.test || decide (m.charge ≤ 0)) &&
  decide (m.phi.natAbs ≤ reach) &&
  decide (m.charge.natAbs ≤ reach) &&
  decide (m.out ≤ 255 * ir.numSlots) &&
  (!(callee blk.startPc.toNat || blk.startPc.toNat == ir.entryPc) || m.phi == 0) &&
  (!callee blk.startPc.toNat || m.test || (m.leaf && decide (m.out ≤ bound))) &&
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

/-- Total structural verifier for a meter plan `ms` over `(ir, blocks, callee)`. -/
def checkMeter (ir : PackedIrProg) (blocks : Array MachBlock) (callee : Nat → Bool)
    (ms : Array MeterAt) : Bool :=
  let idx := buildIdx ir blocks
  ms.size == blocks.size && Nat.all blocks.size fun i _ => blockOk ir blocks callee ms idx i

/-- Exact per-block fallback meter (`phi = 0, charge = blockMaxCu, test = true, behind = 0`). -/
def plainMeter (ir : PackedIrProg) (blocks : Array MachBlock) : Array MeterAt :=
  blocks.map fun blk => {
    phi    := 0
    charge := blk.blockMaxCu.toNat
    test   := true
    sure   := (scanBlock ir blk).2
  }

/-- Verified meter constructor: uses `planMeter` whenever `checkMeter` accepts it, falling back
    to `plainMeter` otherwise. -/
def checkedMeter (ir : PackedIrProg) (blocks : Array MachBlock) (callee : Nat → Bool) :
    Array MeterAt :=
  let ms := planMeter ir blocks callee
  if checkMeter ir blocks callee ms then ms else plainMeter ir blocks

/-! ### 1.3 Proof of `checkedMeter_sound` & Mainnet Consensus Boundary Invariants -/

theorem fold_idx_size (ir : PackedIrProg) (blocks : Array MachBlock) :
    ∀ (k : Nat), k ≤ blocks.size →
      (Nat.fold k (fun i _ idx => idx.set! blocks[i]!.startPc.toNat i)
        (Array.replicate (ir.numSlots + 1) blocks.size)).size = ir.numSlots + 1
  | 0, _ => by simp [Nat.fold]
  | k + 1, hk => by
    rw [Nat.fold_succ]
    simp only [Array.size_set!]
    exact fold_idx_size ir blocks k (by omega)

theorem fold_idx_bound (ir : PackedIrProg) (blocks : Array MachBlock) :
    ∀ (k : Nat), k ≤ blocks.size → ∀ (pc : Nat),
      let idx := Nat.fold k (fun i _ idx => idx.set! blocks[i]!.startPc.toNat i)
        (Array.replicate (ir.numSlots + 1) blocks.size)
      blockAt idx blocks.size pc < blocks.size →
        let j := blockAt idx blocks.size pc
        j < k ∧ blocks[j]!.startPc.toNat = pc
  | 0, _, pc => by
    dsimp only [Nat.fold, blockAt]
    by_cases hpc : pc < ir.numSlots + 1
    · rw [Array.getElem?_eq_getElem (by simp; exact hpc)]
      simp
    · rw [Array.getElem?_eq_none (by simp; omega)]
      simp
  | k + 1, hk, pc => by
    dsimp only [Nat.fold]
    have hsz := fold_idx_size ir blocks k (by omega)
    have ih := fold_idx_bound ir blocks k (by omega) pc
    generalize Nat.fold k (fun i _ idx => idx.set! blocks[i]!.startPc.toNat i)
      (Array.replicate (ir.numSlots + 1) blocks.size) = prev at hsz ih ⊢
    dsimp only [blockAt] at ih ⊢
    by_cases hlt : blocks[k]!.startPc.toNat < prev.size
    · by_cases heq : pc = blocks[k]!.startPc.toNat
      · subst heq
        rw [Array.set!_eq_setIfInBounds,
            Array.getElem?_eq_getElem (by rw [Array.size_setIfInBounds]; exact hlt),
            Array.getElem_setIfInBounds_self]
        intro _
        exact ⟨Nat.lt_succ_self k, rfl⟩
      · have hget : (prev.set! blocks[k]!.startPc.toNat k)[pc]? = prev[pc]? := by
          rw [Array.set!_eq_setIfInBounds]
          by_cases hp : pc < prev.size
          · rw [Array.getElem?_eq_getElem (by rw [Array.size_setIfInBounds]; exact hp),
                Array.getElem?_eq_getElem hp,
                Array.getElem_setIfInBounds_ne _ (Ne.symm heq)]
          · rw [Array.getElem?_eq_none (by rw [Array.size_setIfInBounds]; omega),
                Array.getElem?_eq_none (by omega)]
        rw [hget]
        intro hj
        obtain ⟨h1, h2⟩ := ih hj
        exact ⟨by omega, h2⟩
    · have hget : (prev.set! blocks[k]!.startPc.toNat k)[pc]? = prev[pc]? := by
        rw [Array.set!_eq_setIfInBounds]
        by_cases hp : pc < prev.size
        · rw [Array.getElem?_eq_getElem (by rw [Array.size_setIfInBounds]; exact hp),
              Array.getElem?_eq_getElem hp,
              Array.getElem_setIfInBounds_ne _ (by omega)]
        · rw [Array.getElem?_eq_none (by rw [Array.size_setIfInBounds]; omega),
              Array.getElem?_eq_none (by omega)]
      rw [hget]
      intro hj
      obtain ⟨h1, h2⟩ := ih hj
      exact ⟨by omega, h2⟩

theorem buildIdx_lt_spec (ir : PackedIrProg) (blocks : Array MachBlock) {pc : Nat}
    (h : blockAt (buildIdx ir blocks) blocks.size pc < blocks.size) :
    blocks[blockAt (buildIdx ir blocks) blocks.size pc]!.startPc.toNat = pc :=
  (fold_idx_bound ir blocks blocks.size (Nat.le_refl _) pc h).2

theorem fold_idx_hits (ir : PackedIrProg) (blocks : Array MachBlock) :
    ∀ (k : Nat), k ≤ blocks.size → ∀ (i : Nat), i < k → blocks[i]!.startPc.toNat ≤ ir.numSlots →
      blockAt (Nat.fold k (fun i _ idx => idx.set! blocks[i]!.startPc.toNat i)
        (Array.replicate (ir.numSlots + 1) blocks.size)) blocks.size blocks[i]!.startPc.toNat < k
  | 0, _, i, hi, _ => absurd hi (Nat.not_lt_zero i)
  | k + 1, hk, i, hi, hpc => by
    dsimp only [Nat.fold]
    have hsz := fold_idx_size ir blocks k (by omega)
    have ih := fold_idx_hits ir blocks k (by omega) i
    generalize Nat.fold k (fun i _ idx => idx.set! blocks[i]!.startPc.toNat i)
      (Array.replicate (ir.numSlots + 1) blocks.size) = prev at hsz ih ⊢
    dsimp only [blockAt] at ih ⊢
    have hp : blocks[i]!.startPc.toNat < prev.size := by omega
    by_cases heq : blocks[i]!.startPc.toNat = blocks[k]!.startPc.toNat
    · rw [heq] at hp ⊢
      rw [Array.set!_eq_setIfInBounds,
          Array.getElem?_eq_getElem (by rw [Array.size_setIfInBounds]; exact hp),
          Array.getElem_setIfInBounds_self]
      exact Nat.lt_succ_self k
    · have hik : i < k := by
        rcases Nat.lt_or_ge i k with h | h
        · exact h
        · have : i = k := by omega
          subst this
          exact absurd rfl heq
      rw [Array.set!_eq_setIfInBounds,
          Array.getElem?_eq_getElem (by rw [Array.size_setIfInBounds]; exact hp),
          Array.getElem_setIfInBounds_ne hp (Ne.symm heq)]
      have h1 := ih hik hpc
      rw [Array.getElem?_eq_getElem hp] at h1
      exact Nat.lt_succ_of_lt h1

/-- A slot at which a block starts has a block in the table. -/
theorem buildIdx_hits (ir : PackedIrProg) (blocks : Array MachBlock) {i : Nat} (hi : i < blocks.size)
    (hpc : blocks[i]!.startPc.toNat ≤ ir.numSlots) :
    blockAt (buildIdx ir blocks) blocks.size blocks[i]!.startPc.toNat < blocks.size :=
  fold_idx_hits ir blocks blocks.size (Nat.le_refl _) i hi hpc

/-- Potential and cumulative-run agreement across an intra-function edge to slot `t`. -/
def EdgeOk (blocks : Array MachBlock) (ms : Array MeterAt) (m : MeterAt)
    (behind : Int) (after t : Nat) : Prop :=
  (∀ j, j < blocks.size → blocks[j]!.startPc.toNat = t →
    ms[j]!.phi = behind ∧
    (ms[j]!.test = true ∨ (after ≤ ms[j]!.run ∧ ms[j]!.out = m.out ∧ ms[j]!.leaf = m.leaf))) ∧
  ((∀ j, j < blocks.size → blocks[j]!.startPc.toNat ≠ t) → behind = 0)

/-- Per-block invariants guaranteed by `MeterOk`. -/
structure BlockMeterOk (ir : PackedIrProg) (blocks : Array MachBlock) (callee : Nat → Bool)
    (ms : Array MeterAt) (i : Nat) : Prop where
  sure_eq                : ms[i]!.sure = (scanBlock ir blocks[i]!).2
  cost_pos               : 0 < blocks[i]!.blockMaxCu.toNat
  phi_nonpos             : ms[i]!.phi ≤ 0
  behind_nonpos          : ms[i]!.phi - ms[i]!.charge + (blocks[i]!.blockMaxCu.toNat : Int) ≤ 0
  untested_charge_nonpos : ms[i]!.test = true ∨ ms[i]!.charge ≤ 0
  phi_bound              : ms[i]!.phi.natAbs ≤ reach
  charge_ge              : -(reach : Int) ≤ ms[i]!.charge
  charge_bound           : ms[i]!.charge.natAbs ≤ max reach blocks[i]!.blockMaxCu.toNat
  out_bound              : ms[i]!.out ≤ 255 * ir.numSlots
  run_bound              : ms[i]!.test = true ∨ ms[i]!.run + blocks[i]!.blockMaxCu.toNat ≤ bound
  entry_phi              : (callee blocks[i]!.startPc.toNat = true ∨
                            blocks[i]!.startPc.toNat = ir.entryPc) → ms[i]!.phi = 0
  callee_test            : callee blocks[i]!.startPc.toNat = true →
                            ms[i]!.test = true ∨ (ms[i]!.leaf = true ∧ ms[i]!.out ≤ bound)
  end_ok                 :
    let blk := blocks[i]!
    let m := ms[i]!
    let cost := blk.blockMaxCu.toNat
    let behind : Int := m.phi - m.charge + (cost : Int)
    let before := if m.test then 0 else m.run
    match (scanBlock ir blk).1 with
    | .jump t => EdgeOk blocks ms m behind (before + cost) t
    | .cond t e => EdgeOk blocks ms m behind (before + cost) t ∧
                   EdgeOk blocks ms m behind (before + cost) e
    | .call t r =>
        m.leaf = false ∧ behind = 0 ∧
        (∀ j, j < blocks.size → blocks[j]!.startPc.toNat = t →
          EdgeOk blocks ms m 0 (before + cost + if !ms[j]!.test then ms[j]!.out else 0) r) ∧
        ((∀ j, j < blocks.size → blocks[j]!.startPc.toNat ≠ t) → EdgeOk blocks ms m 0 (before + cost) r)
    | .callx r => m.leaf = false ∧ m.test = true ∧ behind = 0 ∧ EdgeOk blocks ms m 0 (before + cost) r
    | .host r => behind = 0 ∧ EdgeOk blocks ms m 0 0 r
    | .exit => behind = 0 ∧ (m.leaf = false ∨ before + cost ≤ m.out)

/-- Whole-program Knuth spanning-tree meter soundness predicate. -/
structure MeterOk (ir : PackedIrProg) (blocks : Array MachBlock) (callee : Nat → Bool)
    (ms : Array MeterAt) : Prop where
  size  : ms.size = blocks.size
  block : ∀ i, i < blocks.size → BlockMeterOk ir blocks callee ms i

theorem plainMeter_ok (ir : PackedIrProg) (blocks : Array MachBlock) (callee : Nat → Bool)
    (hpos : ∀ i, i < blocks.size → 0 < blocks[i]!.blockMaxCu.toNat) :
    MeterOk ir blocks callee (plainMeter ir blocks) := by
  refine ⟨by simp [plainMeter], fun i hi => ?_⟩
  have hget : ∀ k, k < blocks.size → (plainMeter ir blocks)[k]! =
      { phi := 0, charge := (blocks[k]!.blockMaxCu.toNat : Int), test := true,
        sure := (scanBlock ir blocks[k]!).2 } := fun k hk => by
    unfold plainMeter
    rw [getElem!_pos _ k (by simp [hk]), Array.getElem_map, getElem!_pos _ k hk]
  have hgi := hget i hi
  have hcost := hpos i hi
  have hbehind : (plainMeter ir blocks)[i]!.phi - (plainMeter ir blocks)[i]!.charge +
      (blocks[i]!.blockMaxCu.toNat : Int) = 0 := by
    rw [hgi]; dsimp only; omega
  have hedge : ∀ after t, EdgeOk blocks (plainMeter ir blocks) (plainMeter ir blocks)[i]! 0 after t :=
    fun after t => ⟨fun j hj _ => by rw [hget j hj]; exact ⟨rfl, .inl rfl⟩, fun _ => rfl⟩
  refine
    { sure_eq := by rw [hgi]
      cost_pos := hcost
      phi_nonpos := by rw [hgi]; dsimp only; omega
      behind_nonpos := by rw [hbehind]; omega
      untested_charge_nonpos := .inl (by rw [hgi])
      phi_bound := by rw [hgi]; change (0 : Nat) ≤ reach; exact Nat.zero_le _
      charge_ge := by rw [hgi]; dsimp only; omega
      charge_bound := by rw [hgi]; dsimp only; rw [Int.natAbs_natCast]; exact Nat.le_max_right _ _
      out_bound := by rw [hgi]; exact Nat.zero_le _
      run_bound := .inl (by rw [hgi])
      entry_phi := fun _ => by rw [hgi]
      callee_test := fun _ => .inl (by rw [hgi])
      end_ok := ?_ }
  dsimp only
  rw [hbehind]
  cases (scanBlock ir blocks[i]!).1 with
  | jump t => exact hedge _ t
  | cond t e => exact ⟨hedge _ t, hedge _ e⟩
  | call t r => refine ⟨by rw [hgi], rfl, fun j _ _ => hedge _ r, fun _ => hedge _ r⟩
  | callx r => exact ⟨by rw [hgi], by rw [hgi], rfl, hedge _ r⟩
  | host r => exact ⟨rfl, hedge _ r⟩
  | exit => exact ⟨rfl, .inl (by rw [hgi])⟩

private theorem nat_all_true : ∀ (n : Nat) (f : (i : Nat) → i < n → Bool),
    Nat.all n f = true → ∀ i (hi : i < n), f i hi = true
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, f, h, i, hi => by
    unfold Nat.all at h
    rw [Bool.and_eq_true] at h
    by_cases he : i = n
    · subst he; exact h.2
    · exact nat_all_true n (fun k hk => f k (Nat.lt_succ_of_lt hk)) h.1 i (by omega)

private theorem blockOk_self {ir : PackedIrProg} {blocks : Array MachBlock} {callee : Nat → Bool}
    {ms : Array MeterAt} {idx : Array Nat} {i : Nat}
    (hb : blockOk ir blocks callee ms idx i = true) :
    blockAt idx blocks.size blocks[i]!.startPc.toNat = i := by
  unfold blockOk at hb
  dsimp only at hb
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  exact hb.1.1.1.1.1.1.1.1.1.1.1.1

private theorem step_of_bool {blocks : Array MachBlock} {ms : Array MeterAt} {idx : Array Nat}
    (hself : ∀ k, k < blocks.size → blockAt idx blocks.size blocks[k]!.startPc.toNat = k)
    (hbnd : ∀ pc, blockAt idx blocks.size pc < blocks.size →
      blocks[blockAt idx blocks.size pc]!.startPc.toNat = pc)
    {m : MeterAt} {behind : Int} {after t : Nat}
    (hs_ok : (let j := blockAt idx blocks.size t
      if j < blocks.size then
        let k := ms[j]!
        k.phi == behind && k.out == m.out && k.leaf == m.leaf && k.roomOk after
      else behind == 0) = true) :
    EdgeOk blocks ms m behind after t := by
  dsimp only at hs_ok
  constructor
  · intro j hj hpc
    have hidx : blockAt idx blocks.size t = j := by rw [← hpc]; exact hself j hj
    rw [hidx] at hs_ok
    simp only [hj, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, MeterAt.roomOk, Bool.or_eq_true, decide_eq_true_eq] at hs_ok
    exact ⟨hs_ok.1.1.1, hs_ok.2.imp_right fun hle => ⟨hle, hs_ok.1.1.2, hs_ok.1.2⟩⟩
  · intro hnone
    by_cases hlt : blockAt idx blocks.size t < blocks.size
    · exact absurd (hbnd t hlt) (hnone _ hlt)
    · simp only [hlt, ↓reduceIte] at hs_ok
      exact beq_iff_eq.mp hs_ok

theorem checkMeter_ok (ir : PackedIrProg) (blocks : Array MachBlock) (callee : Nat → Bool)
    (ms : Array MeterAt) (h : checkMeter ir blocks callee ms = true) :
    MeterOk ir blocks callee ms := by
  unfold checkMeter at h
  dsimp only at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hsz, hall⟩ := h
  have hall' := nat_all_true blocks.size _ hall
  have hself : ∀ k, k < blocks.size →
      blockAt (buildIdx ir blocks) blocks.size blocks[k]!.startPc.toNat = k :=
    fun k hk => blockOk_self (hall' k hk)
  have hbnd : ∀ pc, blockAt (buildIdx ir blocks) blocks.size pc < blocks.size →
      blocks[blockAt (buildIdx ir blocks) blocks.size pc]!.startPc.toNat = pc :=
    fun pc hp => buildIdx_lt_spec ir blocks hp
  refine ⟨hsz, fun i hi => ?_⟩
  have hb := hall' i hi
  unfold blockOk at hb
  dsimp only at hb
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hsure⟩, hpos⟩, hrun⟩, hphi0⟩, hbeh0⟩, huchg⟩, hphi⟩, hchg⟩, hout⟩, hentry⟩, hcal⟩, hend⟩ := hb
  have hrun' : ms[i]!.test = true ∨ ms[i]!.run + blocks[i]!.blockMaxCu.toNat ≤ bound := by
    cases ht : ms[i]!.test
    · rw [ht] at hrun; exact .inr hrun
    · exact .inl rfl
  refine
    { sure_eq := hsure
      cost_pos := hpos
      phi_nonpos := hphi0
      behind_nonpos := hbeh0
      untested_charge_nonpos := huchg
      phi_bound := hphi
      charge_ge := by omega
      charge_bound := Nat.le_trans hchg (Nat.le_max_left _ _)
      out_bound := hout
      run_bound := hrun'
      entry_phi := fun he => by
        rcases hentry with hf | hp
        · rcases he with h1 | h2
          · simp [h1] at hf
          · simp [h2] at hf
        · exact hp
      callee_test := fun hc => by
        rcases hcal with (hf | ht) | hr
        · simp [hc] at hf
        · exact .inl ht
        · exact .inr hr
      end_ok := ?_ }
  dsimp only
  cases hes : (scanBlock ir blocks[i]!).1 with
  | jump t =>
    rw [hes] at hend
    exact step_of_bool hself hbnd hend
  | cond t e =>
    rw [hes] at hend
    rw [Bool.and_eq_true] at hend
    exact ⟨step_of_bool hself hbnd hend.1, step_of_bool hself hbnd hend.2⟩
  | call t r =>
    rw [hes] at hend
    dsimp only at hend
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hend
    obtain ⟨⟨hlf, hbeh⟩, hst⟩ := hend
    refine ⟨hlf, hbeh, fun j hj hpc => ?_, fun hnone => ?_⟩
    · have hidx : blockAt (buildIdx ir blocks) blocks.size t = j := by rw [← hpc]; exact hself j hj
      rw [hidx] at hst
      have heq : (if (j < blocks.size ∧ ms[j]!.test = false) then ms[j]!.out else 0) =
          (if (!ms[j]!.test) = true then ms[j]!.out else 0) := by
        cases ms[j]!.test <;> simp [hj]
      rw [heq] at hst
      have h' := step_of_bool hself hbnd hst
      rwa [hbeh] at h'
    · by_cases hlt : blockAt (buildIdx ir blocks) blocks.size t < blocks.size
      · exact absurd (hbnd t hlt) (hnone _ hlt)
      · have heq : (if (blockAt (buildIdx ir blocks) blocks.size t < blocks.size ∧
            ms[blockAt (buildIdx ir blocks) blocks.size t]!.test = false) then
            ms[blockAt (buildIdx ir blocks) blocks.size t]!.out else 0) = 0 := by
          have hnot : ¬ (blockAt (buildIdx ir blocks) blocks.size t < blocks.size ∧
              ms[blockAt (buildIdx ir blocks) blocks.size t]!.test = false) := fun h => hlt h.1
          simp only [hnot, ↓reduceIte]
        rw [heq, Nat.add_zero] at hst
        have h' := step_of_bool hself hbnd hst
        rwa [hbeh] at h'
  | callx r =>
    rw [hes] at hend
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hend
    obtain ⟨⟨⟨hlf, htest⟩, hbeh⟩, hst⟩ := hend
    have h' := step_of_bool hself hbnd hst
    rw [hbeh] at h'
    exact ⟨hlf, htest, hbeh, h'⟩
  | host r =>
    rw [hes] at hend
    simp only [Bool.and_eq_true, beq_iff_eq] at hend
    have h' := step_of_bool hself hbnd hend.2
    rw [hend.1] at h'
    exact ⟨hend.1, h'⟩
  | exit =>
    rw [hes] at hend
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hend
    exact hend

/-- **Soundness of `checkedMeter` (`checkedMeter_sound`):**
    For every array of positive-cost `MachBlock`s, `checkedMeter ir blocks callee` unconditionally
    satisfies `MeterOk ir blocks callee`. -/
theorem checkedMeter_sound (ir : PackedIrProg) (blocks : Array MachBlock) (callee : Nat → Bool)
    (hpos : ∀ i, i < blocks.size → 0 < blocks[i]!.blockMaxCu.toNat) :
    MeterOk ir blocks callee (checkedMeter ir blocks callee) := by
  unfold checkedMeter
  dsimp only
  split
  · rename_i hc
    exact checkMeter_ok ir blocks callee _ hc
  · exact plainMeter_ok ir blocks callee hpos

/-- Every block with `phi = 0` under `BlockMeterOk` is tested (`test = true`) and charges `≥ cost ≥ 1`. -/
theorem BlockMeterOk.phi_zero_tested {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} {i : Nat}
    (h : BlockMeterOk ir blocks callee ms i) (hphi : ms[i]!.phi = 0) :
    ms[i]!.test = true ∧ (blocks[i]!.blockMaxCu.toNat : Int) ≤ ms[i]!.charge := by
  have hcost := h.cost_pos
  have hbeh := h.behind_nonpos
  rw [hphi] at hbeh
  have hchg : (blocks[i]!.blockMaxCu.toNat : Int) ≤ ms[i]!.charge := by omega
  rcases h.untested_charge_nonpos with ht | hle
  · exact ⟨ht, hchg⟩
  · omega

/-- Exact `behind = 0` (`pot = 0`) at every `.callSyscall` (`.host`) block. -/
theorem BlockMeterOk.host_behind_zero {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} {i r : Nat}
    (h : BlockMeterOk ir blocks callee ms i) (he : (scanBlock ir blocks[i]!).1 = .host r) :
    ms[i]!.behind blocks[i]!.blockMaxCu.toNat = 0 := by
  have hk := h.end_ok; dsimp only at hk; rw [he] at hk; exact hk.1

/-- Exact `behind = 0` (`pot = 0`) at every `.callImm` (`.call`) block. -/
theorem BlockMeterOk.call_behind_zero {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} {i t r : Nat}
    (h : BlockMeterOk ir blocks callee ms i) (he : (scanBlock ir blocks[i]!).1 = .call t r) :
    ms[i]!.behind blocks[i]!.blockMaxCu.toNat = 0 := by
  have hk := h.end_ok; dsimp only at hk; rw [he] at hk; exact hk.2.1

/-- Exact `behind = 0` (`pot = 0`) at every `.callReg` (`.callx`) block. -/
theorem BlockMeterOk.callx_behind_zero {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} {i r : Nat}
    (h : BlockMeterOk ir blocks callee ms i) (he : (scanBlock ir blocks[i]!).1 = .callx r) :
    ms[i]!.behind blocks[i]!.blockMaxCu.toNat = 0 := by
  have hk := h.end_ok; dsimp only at hk; rw [he] at hk; exact hk.2.2.1

/-- Exact `behind = 0` (`pot = 0`) at every `.exit` block. -/
theorem BlockMeterOk.exit_behind_zero {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} {i : Nat}
    (h : BlockMeterOk ir blocks callee ms i) (he : (scanBlock ir blocks[i]!).1 = .exit) :
    ms[i]!.behind blocks[i]!.blockMaxCu.toNat = 0 := by
  have hk := h.end_ok; dsimp only at hk; rw [he] at hk; exact hk.1

/-- Every `CanonicalPlanWf` over a `TargetIrWf` program automatically has `0 < blockMaxCu.toNat`
    on every planned `MachBlock`. -/
theorem canonicalPlan_blockMaxCu_pos {S : PackedSemantics} {ir : PackedIrProg} {plan : MachPlan}
    (hir : TargetIrWf ir) (hplan : CanonicalPlanWf S ir plan) :
    ∀ i, i < plan.blocks.size → 0 < plan.blocks[i]!.blockMaxCu.toNat := by
  intro i hi
  have hmem : plan.blocks[i]! ∈ plan.blocks.toList := by
    rw [getElem!_pos _ i hi]
    exact Array.getElem_mem_toList hi
  have hlt := (hplan.blocks_cov _ hmem).1
  have hex := (hplan.cu_exact (cu_size_of_lt_two_pow_23 hir.slots_lt) _ hmem).1
  rw [hex, blockCuSum_of_lt ir hlt]
  have hpos := maxCu_pos (ir.getSlot plan.blocks[i]!.startPc.toNat)
  omega

/-- Automatic `MeterOk` discharge for any `TargetIrWf` + `CanonicalPlanWf` lowering plan. -/
theorem canonicalPlan_checkedMeter_ok {S : PackedSemantics} {ir : PackedIrProg} {plan : MachPlan}
    (callee : Nat → Bool) (hir : TargetIrWf ir) (hplan : CanonicalPlanWf S ir plan) :
    MeterOk ir plan.blocks callee (checkedMeter ir plan.blocks callee) :=
  checkedMeter_sound ir plan.blocks callee (canonicalPlan_blockMaxCu_pos hir hplan)

/-! ## 2. Exact-Metered Cold Stepper (`packedColdStep`) & Chord-Metered Fast Machine (`chordFastStep`) -/

/-- Exact `Int64` round-trip from signed mathematical `Int`. -/
theorem int64_ofInt_toInt (x : Int64) : Int64.ofInt x.toInt = x :=
  Int64.toBitVec_inj.mp (BitVec.ofInt_toInt (x := x.toBitVec))

/-- Observable syscall invocation record `(hash, vmPassedToSys)` with exact `vm.cu`. -/
abbrev SyscallYield := UInt32 × VmState

/-- Extract the syscall invocation `(hash, sysArgVm)` performed by `stepPackedIr ir sys st`, if any. -/
def stepSyscallYield? (ir : PackedIrProg) (st : PackedIrState) : Option SyscallYield :=
  if st.vm.cu ≤ 0 then none
  else if st.vm.pc ≥ ir.numSlots then none
  else if st.coldMidBlock && !ir.isLeader st.vm.pc then
    if ir.getSlot st.vm.pc == .empty then none
    else
      match decodeAtWithMode ir.version ir.rawText st.vm.pc ir.version.staticSyscalls with
      | .ok (.callSyscall hash) =>
        some (hash, { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 })
      | _ => none
  else
    match ir.getSlot st.vm.pc with
    | .callSyscall hash =>
      some (hash, { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 })
    | _ => none

/-- Reference `PackedSemantics.runState` augmented with exact syscall invocation trace. -/
def runPackedYieldsState (ir : PackedIrProg) (sys : SyscallHandler) :
    Nat → PackedIrState → List SyscallYield × StepOutcome
  | 0, st => ([], .halt .outOfCompute st.vm)
  | fuel + 1, st =>
    let yPre : List SyscallYield := match stepSyscallYield? ir st with
      | some y => [y]
      | none => []
    match stepPackedIr ir sys st with
    | .halt code vm' => (yPre, .halt code vm')
    | .cont st' =>
      let (ys, out) := runPackedYieldsState ir sys fuel st'
      (yPre ++ ys, out)
    | .contSpan extra st' shortVm =>
      if extra ≤ fuel then
        let (ys, out) := runPackedYieldsState ir sys (fuel - extra) st'
        (yPre ++ ys, out)
      else
        (yPre, .halt .outOfCompute (shortVm (fuel + 1)))
    | .haltSpan extra code vm' shortVm =>
      if extra ≤ fuel then
        (yPre, .halt code vm')
      else
        (yPre, .halt .outOfCompute (shortVm (fuel + 1)))
termination_by fuel _ => fuel
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- Reference `packedSemantics.runFuel` paired with exact syscall invocation trace. -/
def runPackedYieldsFuel (ir : PackedIrProg) (sys : SyscallHandler) (fuel : Nat) (vm : VmState) :
    List SyscallYield × StepOutcome :=
  runPackedYieldsState ir sys fuel { vm := vm }

theorem runPackedYieldsState_snd (ir : PackedIrProg) (sys : SyscallHandler) :
    ∀ (fuel : Nat) (st : PackedIrState),
      (runPackedYieldsState ir sys fuel st).2 = packedSemantics.runState ir sys fuel st
  | 0, st => by simp [runPackedYieldsState, PackedSemantics.runState]
  | fuel + 1, st => by
    rw [runPackedYieldsState, PackedSemantics.runState]
    dsimp only [packedSemantics]
    cases hstep : stepPackedIr ir sys st with
    | halt code vm' => rfl
    | cont st' =>
      dsimp only
      exact runPackedYieldsState_snd ir sys fuel st'
    | contSpan extra st' sv =>
      dsimp only
      split
      · exact runPackedYieldsState_snd ir sys (fuel - extra) st'
      · rfl
    | haltSpan extra code vm' sv =>
      dsimp only
      split <;> rfl

theorem runPackedYieldsFuel_snd (ir : PackedIrProg) (sys : SyscallHandler) (fuel : Nat)
    (vm : VmState) :
    (runPackedYieldsFuel ir sys fuel vm).2 = packedSemantics.runFuel ir sys fuel vm :=
  runPackedYieldsState_snd ir sys fuel { vm := vm }

/-- Exact-metered (`pot = 0`) step-by-step cold machine state over `stepPackedIr`. -/
inductive ColdState where
  | running    (st : PackedIrState)
  | inContSpan (rem : Nat) (done : Nat) (next : PackedIrState) (shortVm : Nat → VmState)
  | inHaltSpan (rem : Nat) (done : Nat) (code : ExitCode) (finalVm : VmState) (shortVm : Nat → VmState)
  | halted     (code : ExitCode) (vm : VmState)

/-- Single-step partial transition function of the shared exact-metered (`pot = 0`) cold stepper. -/
def packedColdStep (ir : PackedIrProg) (sys : SyscallHandler) : ColdState → Option ColdState
  | .running st =>
    match stepPackedIr ir sys st with
    | .cont st' => some (.running st')
    | .halt code vm' => some (.halted code vm')
    | .contSpan 0 st' _ => some (.running st')
    | .contSpan (rem + 1) st' sv => some (.inContSpan rem 1 st' sv)
    | .haltSpan 0 code vm' _ => some (.halted code vm')
    | .haltSpan (rem + 1) code vm' sv => some (.inHaltSpan rem 1 code vm' sv)
  | .inContSpan 0 _ st' _ => some (.running st')
  | .inContSpan (rem + 1) done st' sv => some (.inContSpan rem (done + 1) st' sv)
  | .inHaltSpan 0 _ code vm' _ => some (.halted code vm')
  | .inHaltSpan (rem + 1) done code vm' sv => some (.inHaltSpan rem (done + 1) code vm' sv)
  | .halted _ _ => none

/-- Fuel-bounded execution of `ColdState` recording syscall invocations. -/
def runColdYields (ir : PackedIrProg) (sys : SyscallHandler) :
    Nat → ColdState → List SyscallYield × StepOutcome
  | 0, .running st => ([], .halt .outOfCompute st.vm)
  | 0, .inContSpan _ done _ sv => ([], .halt .outOfCompute (sv done))
  | 0, .inHaltSpan _ done _ _ sv => ([], .halt .outOfCompute (sv done))
  | 0, .halted code vm => ([], .halt code vm)
  | _ + 1, .halted code vm => ([], .halt code vm)
  | fuel + 1, .inContSpan 0 _ st' _ => runColdYields ir sys fuel (.running st')
  | fuel + 1, .inContSpan (rem + 1) done st' sv =>
    runColdYields ir sys fuel (.inContSpan rem (done + 1) st' sv)
  | _ + 1, .inHaltSpan 0 _ code vm' _ => ([], .halt code vm')
  | fuel + 1, .inHaltSpan (rem + 1) done code vm' sv =>
    runColdYields ir sys fuel (.inHaltSpan rem (done + 1) code vm' sv)
  | fuel + 1, .running st =>
    let yPre : List SyscallYield := match stepSyscallYield? ir st with
      | some y => [y]
      | none => []
    match stepPackedIr ir sys st with
    | .halt code vm' => (yPre, .halt code vm')
    | .cont st' =>
      let (ys, out) := runColdYields ir sys fuel (.running st')
      (yPre ++ ys, out)
    | .contSpan 0 st' _ =>
      let (ys, out) := runColdYields ir sys fuel (.running st')
      (yPre ++ ys, out)
    | .contSpan (rem + 1) st' sv =>
      let (ys, out) := runColdYields ir sys fuel (.inContSpan rem 1 st' sv)
      (yPre ++ ys, out)
    | .haltSpan 0 code vm' _ => (yPre, .halt code vm')
    | .haltSpan (rem + 1) code vm' sv =>
      let (ys, out) := runColdYields ir sys fuel (.inHaltSpan rem 1 code vm' sv)
      (yPre ++ ys, out)

private theorem runColdYields_inContSpan (ir : PackedIrProg) (sys : SyscallHandler)
    (st' : PackedIrState) (sv : Nat → VmState) :
    ∀ (rem fuel done : Nat),
      runColdYields ir sys fuel (.inContSpan rem done st' sv) =
        if rem < fuel then runColdYields ir sys (fuel - (rem + 1)) (.running st')
        else ([], .halt .outOfCompute (sv (done + fuel)))
  | 0, 0, done => by simp [runColdYields]
  | 0, fuel + 1, _ => by simp [runColdYields]
  | rem + 1, 0, done => by simp [runColdYields]
  | rem + 1, fuel + 1, done => by
    rw [runColdYields, runColdYields_inContSpan ir sys st' sv rem fuel (done + 1)]
    by_cases hlt : rem < fuel
    · have hlt' : rem + 1 < fuel + 1 := by omega
      have hsub : fuel + 1 - (rem + 1 + 1) = fuel - (rem + 1) := by omega
      simp [hlt, hlt', hsub]
    · have hlt' : ¬ (rem + 1 < fuel + 1) := by omega
      have hadd : done + 1 + fuel = done + (fuel + 1) := by omega
      simp [hlt, hlt', hadd]

private theorem runColdYields_inHaltSpan (ir : PackedIrProg) (sys : SyscallHandler)
    (code : ExitCode) (vm' : VmState) (sv : Nat → VmState) :
    ∀ (rem fuel done : Nat),
      runColdYields ir sys fuel (.inHaltSpan rem done code vm' sv) =
        if rem < fuel then ([], .halt code vm')
        else ([], .halt .outOfCompute (sv (done + fuel)))
  | 0, 0, done => by simp [runColdYields]
  | 0, fuel + 1, _ => by simp [runColdYields]
  | rem + 1, 0, done => by simp [runColdYields]
  | rem + 1, fuel + 1, done => by
    rw [runColdYields, runColdYields_inHaltSpan ir sys code vm' sv rem fuel (done + 1)]
    by_cases hlt : rem < fuel
    · have hlt' : rem + 1 < fuel + 1 := by omega
      simp [hlt, hlt']
    · have hlt' : ¬ (rem + 1 < fuel + 1) := by omega
      have hadd : done + 1 + fuel = done + (fuel + 1) := by omega
      simp [hlt, hlt', hadd]

theorem runColdYields_running_eq (ir : PackedIrProg) (sys : SyscallHandler) :
    ∀ (fuel : Nat) (st : PackedIrState),
      runColdYields ir sys fuel (.running st) = runPackedYieldsState ir sys fuel st
  | 0, st => by simp [runColdYields, runPackedYieldsState]
  | fuel + 1, st => by
    rw [runColdYields, runPackedYieldsState]
    dsimp only
    cases hstep : stepPackedIr ir sys st with
    | halt code vm' => rfl
    | cont st' =>
      dsimp only
      rw [runColdYields_running_eq ir sys fuel st']
    | contSpan extra st' sv =>
      cases extra with
      | zero =>
        dsimp only
        simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
        rw [runColdYields_running_eq ir sys fuel st']
      | succ rem =>
        dsimp only
        rw [runColdYields_inContSpan ir sys st' sv rem fuel 1]
        by_cases hle : rem + 1 ≤ fuel
        · have hlt : rem < fuel := by omega
          simp only [hle, hlt, ↓reduceIte]
          rw [runColdYields_running_eq ir sys (fuel - (rem + 1)) st']
        · have hlt : ¬ (rem < fuel) := by omega
          have hadd : 1 + fuel = fuel + 1 := by omega
          simp [hle, hlt, hadd, List.append_nil]
    | haltSpan extra code vm' sv =>
      cases extra with
      | zero =>
        dsimp only
        simp
      | succ rem =>
        dsimp only
        rw [runColdYields_inHaltSpan ir sys code vm' sv rem fuel 1]
        by_cases hle : rem + 1 ≤ fuel
        · have hlt : rem < fuel := by omega
          simp [hle, hlt, List.append_nil]
        · have hlt : ¬ (rem < fuel) := by omega
          have hadd : 1 + fuel = fuel + 1 := by omega
          simp [hle, hlt, hadd, List.append_nil]

/-! ### 2.1 Target-Independent Chord-Metered Fast Operational Machine (`ChordState`, `chordFastStep`) -/

/-- Phase of the chord-metered fast execution machine. -/
inductive ChordPhase where
  | atHead  (blkIdx : Nat)
  | inBlock (blkIdx : Nat) (cuUsed : Nat)
  | inSpan  (rem : Nat) (done : Nat) (nextSt : PackedIrState) (nextMeterCu : Int)
            (nextPot : Int) (nextPhase : ChordPhase) (shortVm : Nat → VmState)
  | handover
  | halted  (code : ExitCode) (finalVm : VmState)

/-- State of the target-independent chord-metered fast machine.
    `meterCu` carries `st.vm.cu.toInt + pot` throughout fast execution, flushing to `pot = 0`
    (`meterCu = st.vm.cu.toInt`) at `.handover`, `.callSyscall`, and `.exit`. -/
structure ChordState where
  st      : PackedIrState
  meterCu : Int
  pot     : Int
  phase   : ChordPhase

/-- Whether a `ChordState` stands at a `pot = 0` rest cut-point (`.handover` or `.halted`). -/
def ChordState.IsRest (cs : ChordState) : Prop :=
  cs.phase = .handover ∨ ∃ c v, cs.phase = .halted c v

/-- Projection of any `ChordState` to its exact abstract `ColdState` (`0` state drift). -/
def ChordState.toColdState (cs : ChordState) : ColdState :=
  match cs.phase with
  | .atHead _ | .inBlock _ _ | .handover => .running cs.st
  | .inSpan rem done nextSt _ _ _ sv => .inContSpan rem done nextSt sv
  | .halted code vm => .halted code vm

/-- Silent potential flush restoring `pot = 0` (`meterCu := meterCu - pot = st.vm.cu.toInt`). -/
@[inline] def ChordState.flushToHandover (cs : ChordState) : ChordState :=
  { cs with meterCu := cs.meterCu - cs.pot, pot := 0, phase := .handover }

/-- Initial `ChordState` for guest entry `vm` (`pot = 0`, `meterCu = vm.cu.toInt`). -/
def ChordState.init (ir : PackedIrProg) (blocks : Array MachBlock) (ms : Array MeterAt)
    (vm : VmState) : ChordState :=
  let idx := buildIdx ir blocks
  let j := blockAt idx blocks.size vm.pc
  if j < blocks.size && vm.pc == blocks[j]!.startPc.toNat && ms[j]!.phi == 0 && ms[j]!.test then
    { st := { vm := vm }, meterCu := vm.cu.toInt, pot := 0, phase := .atHead j }
  else
    { st := { vm := vm }, meterCu := vm.cu.toInt, pot := 0, phase := .handover }

/-- Resolve one `.atHead` block-entry meter step (charge `m.charge` or flush `-m.phi` on low CU). -/
def stepChordHead (blocks : Array MachBlock) (ms : Array MeterAt) (cs : ChordState)
    (blkIdx : Nat) : ChordState :=
  if blkIdx < blocks.size then
    let blk := blocks[blkIdx]!
    let m := ms[blkIdx]!
    if cs.st.coldMidBlock || cs.st.vm.pc != blk.startPc.toNat then
      cs.flushToHandover
    else if m.test && decide (cs.meterCu < m.charge) then
      { cs with meterCu := cs.meterCu - m.phi, pot := 0, phase := .handover }
    else
      { cs with meterCu := cs.meterCu - m.charge, pot := m.phi - m.charge, phase := .inBlock blkIdx 0 }
  else
    cs.flushToHandover

/-- Classify the next `ChordPhase` after a continuing non-syscall/non-exit instruction in `blkIdx`,
    or `none` if the transition requires flushing to `.handover` prior to execution. -/
def classifyNextChordPhase (blocks : Array MachBlock) (ms : Array MeterAt) (idx : Array Nat)
    (blkIdx pc nextUsed cost : Nat) (op : IrOpView) (st' : PackedIrState)
    (meterCu' pot' : Int) : Option ChordPhase :=
  let blk := blocks[blkIdx]!
  if !st'.coldMidBlock && !op.isBlockTerminator && st'.vm.pc == pc + op.slotSpan &&
     decide (st'.vm.pc < blk.endPc.toNat) && decide (nextUsed ≤ cost) then
    some (.inBlock blkIdx nextUsed)
  else if !st'.coldMidBlock && nextUsed == cost then
    let j := blockAt idx blocks.size st'.vm.pc
    if j < blocks.size && st'.vm.pc == blocks[j]!.startPc.toNat && ms[j]!.phi == pot' &&
       (ms[j]!.test || decide (0 ≤ meterCu')) then
      some (.atHead j)
    else if pot' == 0 then
      some .handover
    else
      none
  else if pot' == 0 then
    some .handover
  else
    none

/-- Execute one `.inBlock` step of the chord-metered fast machine, returning `(nextChordState, consumedAbstractTick, syscallYield?)`.
    Notice that `.callSyscall` and `.exit` read `Int64.ofInt cs.meterCu` directly (`pot = 0`!). -/
def stepChordInBlock (ir : PackedIrProg) (blocks : Array MachBlock) (ms : Array MeterAt)
    (idx : Array Nat) (sys : SyscallHandler) (cs : ChordState) (blkIdx cuUsed : Nat) :
    ChordState × Bool × Option SyscallYield :=
  if blkIdx < blocks.size then
    let blk := blocks[blkIdx]!
    let m := ms[blkIdx]!
    let cost := blk.blockMaxCu.toNat
    let pc := cs.st.vm.pc
    let op := ir.getSlot pc
    let opMax := op.maxCu
    let nextUsed := cuUsed + opMax
    if cs.st.coldMidBlock || decide (pc < blk.startPc.toNat) || decide (blk.endPc.toNat ≤ pc) ||
       decide (ir.numSlots ≤ pc) || decide (cost < nextUsed) then
      (cs.flushToHandover, false, none)
    else
      match op with
      | .callSyscall hash =>
        if nextUsed == cost && (m.phi - m.charge + (cost : Int)) == 0 then
          -- At `.callSyscall`, `pot` after deducting the 1 CU of the call is 0, so `cs.meterCu` IS `vm1.cu.toInt`!
          let sysArgVm : VmState := { cs.st.vm with cu := Int64.ofInt cs.meterCu, pc := pc + 1 }
          let y : SyscallYield := (hash, sysArgVm)
          match sys hash sysArgVm with
          | .halt c vm' =>
            let finalVm := { vm' with pc := pc }
            ({ st := { cs.st with vm := finalVm }, meterCu := finalVm.cu.toInt, pot := 0,
               phase := .halted c finalVm }, true, some y)
          | .cont vm' =>
            let st' := PackedIrState.clearWins vm' false
            let j := blockAt idx blocks.size st'.vm.pc
            let ph : ChordPhase :=
              if j < blocks.size && st'.vm.pc == blocks[j]!.startPc.toNat && ms[j]!.phi == 0 &&
                 (ms[j]!.test || decide (0 ≤ st'.vm.cu.toInt)) then .atHead j
              else .handover
            ({ st := st', meterCu := st'.vm.cu.toInt, pot := 0, phase := ph }, true, some y)
        else
          (cs.flushToHandover, false, none)
      | .exit =>
        if nextUsed == cost && (m.phi - m.charge + (cost : Int)) == 0 then
          -- At `.exit`, `pot` after deducting the 1 CU of `exit` is 0, so `cs.meterCu` IS `vm1.cu.toInt`!
          let vm1 : VmState := { cs.st.vm with cu := Int64.ofInt cs.meterCu }
          if vm1.frames.size > 0 then
            let frame := vm1.frames.back!
            let vm' := vm1.setReg 6 frame.savedR6
              |>.setReg 7 frame.savedR7
              |>.setReg 8 frame.savedR8
              |>.setReg 9 frame.savedR9
              |>.setReg 10 frame.savedR10
            let st' := PackedIrState.clearWins { vm' with frames := vm1.frames.pop, pc := frame.returnPc } false
            let j := blockAt idx blocks.size st'.vm.pc
            let ph : ChordPhase :=
              if j < blocks.size && st'.vm.pc == blocks[j]!.startPc.toNat && ms[j]!.phi == 0 &&
                 (ms[j]!.test || decide (0 ≤ cs.meterCu)) then .atHead j
              else .handover
            ({ st := st', meterCu := cs.meterCu, pot := 0, phase := ph }, true, none)
          else
            ({ st := { cs.st with vm := vm1 }, meterCu := cs.meterCu, pot := 0,
               phase := .halted .ok vm1 }, true, none)
        else
          (cs.flushToHandover, false, none)
      | _ =>
        match stepOpView ir sys op cs.st false with
        | .halt _ _ | .haltSpan _ _ _ _ =>
          -- Mid-block trap/fault: flush potential slack to `pot = 0` and cross to `packedColdStep`.
          (cs.flushToHandover, false, none)
        | .cont st' =>
          let actCu : Int := cs.st.vm.cu.toInt - st'.vm.cu.toInt
          if decide (actCu ≤ (opMax : Int)) then
            let refund : Int := (opMax : Int) - actCu
            let meterCu' : Int := cs.meterCu + refund
            let pot' : Int := cs.pot + (opMax : Int)
            match classifyNextChordPhase blocks ms idx blkIdx pc nextUsed cost op st' meterCu' pot' with
            | some ph => ({ st := st', meterCu := meterCu', pot := pot', phase := ph }, true, none)
            | none => (cs.flushToHandover, false, none)
          else
            (cs.flushToHandover, false, none)
        | .contSpan extra st' sv =>
          let actCu : Int := cs.st.vm.cu.toInt - st'.vm.cu.toInt
          if decide (actCu ≤ (opMax : Int)) && decide (extra < 254) then
            let refund : Int := (opMax : Int) - actCu
            let meterCu' : Int := cs.meterCu + refund
            let pot' : Int := cs.pot + (opMax : Int)
            match classifyNextChordPhase blocks ms idx blkIdx pc nextUsed cost op st' meterCu' pot' with
            | some ph =>
              match extra with
              | 0 => ({ st := st', meterCu := meterCu', pot := pot', phase := ph }, true, none)
              | rem + 1 =>
                ({ st := st', meterCu := meterCu', pot := pot',
                   phase := .inSpan rem 1 st' meterCu' pot' ph sv }, true, none)
            | none => (cs.flushToHandover, false, none)
          else
            (cs.flushToHandover, false, none)
  else
    (cs.flushToHandover, false, none)

/-- Single-step partial transition function of the target-independent chord-metered fast machine. -/
def chordFastStep (ir : PackedIrProg) (blocks : Array MachBlock) (ms : Array MeterAt)
    (sys : SyscallHandler) (cs : ChordState) : Option ChordState :=
  match cs.phase with
  | .atHead blkIdx => some (stepChordHead blocks ms cs blkIdx)
  | .inBlock blkIdx cuUsed =>
    some (stepChordInBlock ir blocks ms (buildIdx ir blocks) sys cs blkIdx cuUsed).1
  | .inSpan 0 _ nextSt nextMeterCu nextPot nextPhase _ =>
    some { st := nextSt, meterCu := nextMeterCu, pot := nextPot, phase := nextPhase }
  | .inSpan (rem + 1) done nextSt nextMeterCu nextPot nextPhase sv =>
    some { cs with phase := .inSpan rem (done + 1) nextSt nextMeterCu nextPot nextPhase sv }
  | .handover | .halted _ _ => none

/-! ### 2.2 Potential Slack Invariant `ChordInv` & Exact Step Alignment -/

/-- Valid landing phases at the end of a multi-slot `.inSpan` tick sequence. -/
def ChordPhase.IsPostSpan : ChordPhase → Prop
  | .atHead _ | .inBlock _ _ | .handover => True
  | .inSpan _ _ _ _ _ _ _ | .halted _ _ => False

/-- Structural potential invariant linking `cs.meterCu`, `cs.st.vm.cu.toInt`, and `cs.pot`. -/
def ChordPhaseInv (blocks : Array MachBlock) (ms : Array MeterAt) :
    PackedIrState → Int → Int → ChordPhase → Prop
  | st, meterCu, pot, .atHead blkIdx =>
    blkIdx < blocks.size ∧
    pot = ms[blkIdx]!.phi ∧
    meterCu = st.vm.cu.toInt + pot ∧
    (ms[blkIdx]!.test = false → 0 ≤ meterCu)
  | st, meterCu, pot, .inBlock blkIdx cuUsed =>
    blkIdx < blocks.size ∧
    cuUsed ≤ blocks[blkIdx]!.blockMaxCu.toNat ∧
    pot = ms[blkIdx]!.phi - ms[blkIdx]!.charge + (cuUsed : Int) ∧
    meterCu = st.vm.cu.toInt + pot ∧
    0 ≤ meterCu
  | st, meterCu, pot, .inSpan rem _ nextSt nextMeterCu nextPot nextPhase _ =>
    rem < 254 ∧
    st = nextSt ∧
    meterCu = nextMeterCu ∧
    pot = nextPot ∧
    meterCu = nextSt.vm.cu.toInt + nextPot ∧
    nextPhase.IsPostSpan ∧
    ChordPhaseInv blocks ms nextSt nextMeterCu nextPot nextPhase
  | st, meterCu, pot, .handover =>
    pot = 0 ∧ meterCu = st.vm.cu.toInt
  | st, meterCu, pot, .halted _ finalVm =>
    pot = 0 ∧ meterCu = finalVm.cu.toInt ∧ st.vm = finalVm

/-- Full state invariant of `ChordState`. -/
def ChordInv (blocks : Array MachBlock) (ms : Array MeterAt) (cs : ChordState) : Prop :=
  ChordPhaseInv blocks ms cs.st cs.meterCu cs.pot cs.phase

theorem ChordInv.meterCu_eq {blocks : Array MachBlock} {ms : Array MeterAt} {cs : ChordState}
    (h : ChordInv blocks ms cs) : cs.meterCu = cs.st.vm.cu.toInt + cs.pot := by
  unfold ChordInv at h
  cases hph : cs.phase <;> rw [hph] at h
  · exact h.2.2.1
  · exact h.2.2.2.1
  · rw [h.2.1, h.2.2.2.1]; exact h.2.2.2.2.1
  · rw [h.1, Int.add_zero]; exact h.2
  · rw [h.1, Int.add_zero, h.2.2]; exact h.2.1

theorem ChordInv.flush_inv {blocks : Array MachBlock} {ms : Array MeterAt} {cs : ChordState}
    (h : ChordInv blocks ms cs) : ChordInv blocks ms cs.flushToHandover := by
  have hm := h.meterCu_eq
  unfold ChordInv ChordState.flushToHandover ChordPhaseInv
  dsimp only
  exact ⟨rfl, by omega⟩

theorem chordInit_inv (ir : PackedIrProg) (blocks : Array MachBlock) (ms : Array MeterAt)
    (vm : VmState) :
    ChordInv blocks ms (ChordState.init ir blocks ms vm) := by
  unfold ChordState.init
  dsimp only
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨hj, _⟩, hphi⟩, htest⟩ := hcond
    unfold ChordInv ChordPhaseInv; dsimp only
    exact ⟨hj, hphi.symm, by omega, fun hf => by rw [htest] at hf; cases hf⟩
  · unfold ChordInv ChordPhaseInv; dsimp only
    exact ⟨rfl, rfl⟩

/-- Whenever `ir.entryPc` is covered by a planned block in `blocks` (and `blockOk` / unique `startPc` holds),
    `ChordState.init` enters the fast chord machine at `.atHead j` (never `.handover`). -/
theorem chordInit_enters_fast_head {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} {vm : VmState}
    (hmeter : MeterOk ir blocks callee ms)
    (hentry : vm.pc = ir.entryPc)
    (j : Nat) (hj : j < blocks.size)
    (hidx : blockAt (buildIdx ir blocks) blocks.size ir.entryPc = j)
    (hpc : blocks[j]!.startPc.toNat = ir.entryPc) :
    (ChordState.init ir blocks ms vm).phase = .atHead j := by
  have hbj := hmeter.block j hj
  have hphi : ms[j]!.phi = 0 := hbj.entry_phi (.inr hpc)
  have htest : ms[j]!.test = true := (hbj.phi_zero_tested hphi).1
  rw [getElem!_pos _ j hj] at hpc
  dsimp only [ChordState.init]
  simp [hentry, hidx, hj, hpc, hphi, htest]

theorem stepChordHead_inv {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt}
    (hmeter : MeterOk ir blocks callee ms)
    {cs : ChordState} {blkIdx : Nat}
    (hph : cs.phase = .atHead blkIdx)
    (hinv : ChordInv blocks ms cs) :
    let cs' := stepChordHead blocks ms cs blkIdx
    ChordInv blocks ms cs' ∧ cs'.toColdState = cs.toColdState := by
  have hinv' : ChordPhaseInv blocks ms cs.st cs.meterCu cs.pot (.atHead blkIdx) := by
    unfold ChordInv at hinv; rwa [hph] at hinv
  obtain ⟨hbi, hpot, hmcu, hunt⟩ := hinv'
  have hcold : cs.toColdState = .running cs.st := by unfold ChordState.toColdState; rw [hph]
  unfold stepChordHead
  simp only [hbi, ↓reduceIte]
  split
  · exact ⟨hinv.flush_inv, by rw [hcold]; rfl⟩
  · split
    · refine ⟨?_, by rw [hcold]; rfl⟩
      unfold ChordInv ChordPhaseInv; dsimp only
      exact ⟨rfl, by omega⟩
    · rename_i hnotLow
      refine ⟨?_, by rw [hcold]; rfl⟩
      unfold ChordInv ChordPhaseInv; dsimp only
      have hbm := hmeter.block blkIdx hbi
      have hnonneg : 0 ≤ cs.meterCu - ms[blkIdx]!.charge := by
        cases ht : ms[blkIdx]!.test with
        | true =>
          simp only [ht, Bool.true_and, decide_eq_true_eq] at hnotLow
          omega
        | false =>
          have h0 := hunt ht
          have hc0 := hbm.untested_charge_nonpos.resolve_left (by rw [ht]; decide)
          omega
      exact ⟨hbi, Nat.zero_le _, by omega, by omega, hnonneg⟩

private theorem classifyNextChordPhase_inv {blocks : Array MachBlock} {ms : Array MeterAt}
    {idx : Array Nat} {blkIdx pc nextUsed cost : Nat} {op : IrOpView} {st' : PackedIrState}
    {meterCu' pot' : Int} {ph : ChordPhase}
    (hbi : blkIdx < blocks.size)
    (hcost : cost = blocks[blkIdx]!.blockMaxCu.toNat)
    (hpot' : pot' = ms[blkIdx]!.phi - ms[blkIdx]!.charge + (nextUsed : Int))
    (hmcu' : meterCu' = st'.vm.cu.toInt + pot')
    (hnn' : 0 ≤ meterCu')
    (hcls : classifyNextChordPhase blocks ms idx blkIdx pc nextUsed cost op st' meterCu' pot' = some ph) :
    ph.IsPostSpan ∧
    ChordPhaseInv blocks ms st' meterCu' pot' ph ∧
    ({ st := st', meterCu := meterCu', pot := pot', phase := ph } : ChordState).toColdState = .running st' := by
  dsimp only [classifyNextChordPhase] at hcls
  split at hcls
  · rename_i hcond
    injection hcls with hph; subst hph
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact ⟨trivial, ⟨hbi, hcost ▸ hcond.2, hpot', hmcu', hnn'⟩, rfl⟩
  · split at hcls
    · split at hcls
      · rename_i hcond
        injection hcls with hph; subst hph
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨⟨hj, _⟩, hphiEq⟩, _⟩ := hcond
        exact ⟨trivial, ⟨hj, hphiEq.symm, hmcu', fun _ => hnn'⟩, rfl⟩
      · split at hcls
        · rename_i hp0
          injection hcls with hph; subst hph
          have hp0' : pot' = 0 := beq_iff_eq.mp hp0
          exact ⟨trivial, ⟨hp0', by omega⟩, rfl⟩
        · cases hcls
    · split at hcls
      · rename_i hp0
        injection hcls with hph; subst hph
        have hp0' : pot' = 0 := beq_iff_eq.mp hp0
        exact ⟨trivial, ⟨hp0', by omega⟩, rfl⟩
      · cases hcls

/-- **Fundamental single-step alignment theorem for `stepChordInBlock`:**
    Under `MeterOk` and `ChordInv`, `stepChordInBlock` preserves `ChordInv`, never runs out of
    compute unexpectedly on an active slot (`¬ cs.st.vm.cu ≤ 0`), and either:
    - (`consumed = false`) performs a silent potential flush to `.handover` (`pot = 0`, `0` cold steps, `y? = none`), or
    - (`consumed = true`) advances `packedColdStep` by `1` exact step (with no `.haltSpan`, and
      `.halt c vm'` landing at `cs'.phase = .halted c vm'`) and emits `y? = stepSyscallYield? ir cs.st`! -/
theorem stepChordInBlock_spec {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} (sys : SyscallHandler)
    (hmeter : MeterOk ir blocks callee ms)
    {cs : ChordState} {blkIdx cuUsed : Nat}
    (hph : cs.phase = .inBlock blkIdx cuUsed)
    (hinv : ChordInv blocks ms cs) :
    let (cs', consumed, y?) := stepChordInBlock ir blocks ms (buildIdx ir blocks) sys cs blkIdx cuUsed
    ChordInv blocks ms cs' ∧
    (if consumed then
      packedColdStep ir sys (.running cs.st) = some cs'.toColdState ∧
      y? = stepSyscallYield? ir cs.st ∧
      (∀ e c v sv, stepPackedIr ir sys cs.st ≠ .haltSpan e c v sv) ∧
      (∀ c v, stepPackedIr ir sys cs.st = .halt c v → cs'.phase = .halted c v)
     else
      cs' = cs.flushToHandover ∧ y? = none) := by
  have hinv' : ChordPhaseInv blocks ms cs.st cs.meterCu cs.pot (.inBlock blkIdx cuUsed) := by
    unfold ChordInv at hinv; rwa [hph] at hinv
  obtain ⟨hbi, husedLe, hpot, hmcu, hnn⟩ := hinv'
  have hbm := hmeter.block blkIdx hbi
  unfold stepChordInBlock
  simp only [hbi, ↓reduceIte]
  split
  · exact ⟨hinv.flush_inv, ⟨rfl, rfl⟩⟩
  · rename_i hguard
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt, Nat.not_le] at hguard
    obtain ⟨⟨⟨⟨hnocold, _⟩, _⟩, hpcLt⟩, hnextLe⟩ := hguard
    have hcoldFalse : cs.st.coldMidBlock = false := Bool.eq_false_iff.mpr hnocold
    have hopPos : 1 ≤ (ir.getSlot cs.st.vm.pc).maxCu := maxCu_pos _
    have hbehLe := hbm.behind_nonpos
    have hcuGeOp : ((ir.getSlot cs.st.vm.pc).maxCu : Int) ≤ cs.st.vm.cu.toInt := by omega
    have hnotCuLe0 : ¬ cs.st.vm.cu ≤ 0 := by
      intro hle
      have hleI : cs.st.vm.cu.toInt ≤ 0 := Int64.le_iff_toInt_le.mp hle
      omega
    have hpcNotGe : ¬ (cs.st.vm.pc ≥ ir.numSlots) := by omega
    have hstepEq : stepPackedIr ir sys cs.st =
        stepOpView ir sys (ir.getSlot cs.st.vm.pc) cs.st false := by
      unfold stepPackedIr
      have hstEq : { cs.st with coldMidBlock := false } = cs.st := by
        have aux : ∀ (s : PackedIrState), s.coldMidBlock = false →
            { s with coldMidBlock := false } = s :=
          fun ⟨_, _, _, d⟩ hd => by dsimp only at hd; subst hd; rfl
        exact aux cs.st hcoldFalse
      simp [hnotCuLe0, hpcNotGe, hcoldFalse, hstEq]
    have hyieldEq : stepSyscallYield? ir cs.st =
        (match ir.getSlot cs.st.vm.pc with
         | .callSyscall hash => some (hash, { cs.st.vm with cu := cs.st.vm.cu - 1, pc := cs.st.vm.pc + 1 })
         | _ => none) := by
      unfold stepSyscallYield?
      simp [hnotCuLe0, hpcNotGe, hcoldFalse]
    cases hop : ir.getSlot cs.st.vm.pc with
    | callSyscall hash =>
      dsimp only
      split
      · rename_i hsysOk
        simp only [Bool.and_eq_true, beq_iff_eq] at hsysOk
        obtain ⟨hnextEq, hbeh0⟩ := hsysOk
        have hopMax1 : (IrOpView.callSyscall hash).maxCu = 1 := rfl
        have hmcuSub1 : cs.meterCu = (cs.st.vm.cu - 1).toInt := by
          have hsub := int64_sub_nat_toInt_exact cs.st.vm.cu 1 (by omega)
          change cs.meterCu = (cs.st.vm.cu - Int64.ofInt ((1 : Nat) : Int)).toInt
          rw [hsub]; omega
        have hcuExact : Int64.ofInt cs.meterCu = cs.st.vm.cu - 1 := by
          rw [hmcuSub1]; exact int64_ofInt_toInt _
        rw [hcuExact]
        have hstepSys : stepPackedIr ir sys cs.st =
            (match sys hash { cs.st.vm with cu := cs.st.vm.cu - 1, pc := cs.st.vm.pc + 1 } with
             | .cont vm' => .cont (PackedIrState.clearWins vm' false)
             | .halt c vm' => .halt c { vm' with pc := cs.st.vm.pc }) := by
          rw [hstepEq, hop]; rfl
        have hySys : stepSyscallYield? ir cs.st =
            some (hash, { cs.st.vm with cu := cs.st.vm.cu - 1, pc := cs.st.vm.pc + 1 }) := by
          rw [hyieldEq, hop]
        cases hcall : sys hash { cs.st.vm with cu := cs.st.vm.cu - 1, pc := cs.st.vm.pc + 1 } with
        | halt c vm' =>
          dsimp only
          refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
          simp only [↓reduceIte]
          exact ⟨(by simp [packedColdStep, hstepSys, hcall, ChordState.toColdState]),
            hySys.symm,
            (fun _ _ _ _ h => by rw [hstepSys, hcall] at h; cases h),
            (fun c1 v1 h => by
              rw [hstepSys, hcall] at h
              injection h with hc hv; subst hc; subst hv; rfl)⟩
        | cont vm' =>
          dsimp only
          split
          · rename_i hhead
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hhead
            obtain ⟨⟨⟨hj, _⟩, hphi0⟩, htestOr⟩ := hhead
            refine ⟨?_, ?_⟩
            · unfold ChordInv ChordPhaseInv; dsimp only
              exact ⟨hj, hphi0.symm, by omega, fun hf => htestOr.resolve_left (by rw [hf]; decide)⟩
            · simp only [↓reduceIte]
              exact ⟨(by simp [packedColdStep, hstepSys, hcall, ChordState.toColdState]),
                hySys.symm,
                (fun _ _ _ _ h => by rw [hstepSys, hcall] at h; cases h),
                (fun _ _ h => by rw [hstepSys, hcall] at h; cases h)⟩
          · refine ⟨⟨rfl, rfl⟩, ?_⟩
            simp only [↓reduceIte]
            exact ⟨(by simp [packedColdStep, hstepSys, hcall, ChordState.toColdState]),
              hySys.symm,
              (fun _ _ _ _ h => by rw [hstepSys, hcall] at h; cases h),
              (fun _ _ h => by rw [hstepSys, hcall] at h; cases h)⟩
      · exact ⟨hinv.flush_inv, ⟨rfl, rfl⟩⟩
    | exit =>
      dsimp only
      split
      · rename_i hexOk
        simp only [Bool.and_eq_true, beq_iff_eq] at hexOk
        obtain ⟨hnextEq, hbeh0⟩ := hexOk
        have hopMax1 : IrOpView.exit.maxCu = 1 := rfl
        have hmcuSub1 : cs.meterCu = (cs.st.vm.cu - 1).toInt := by
          have hsub := int64_sub_nat_toInt_exact cs.st.vm.cu 1 (by omega)
          change cs.meterCu = (cs.st.vm.cu - Int64.ofInt ((1 : Nat) : Int)).toInt
          rw [hsub]; omega
        have hcuExact : Int64.ofInt cs.meterCu = cs.st.vm.cu - 1 := by
          rw [hmcuSub1]; exact int64_ofInt_toInt _
        rw [hcuExact]
        have hstepEx : stepPackedIr ir sys cs.st = stepOpView ir sys .exit cs.st false := by
          rw [hstepEq, hop]
        have hyEx : stepSyscallYield? ir cs.st = none := by rw [hyieldEq, hop]
        unfold stepOpView at hstepEx
        dsimp only at hstepEx ⊢
        split
        · rename_i hfr
          split
          · rename_i hhead
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hhead
            obtain ⟨⟨⟨hj, _⟩, hphi0⟩, _⟩ := hhead
            refine ⟨?_, ?_⟩
            · unfold ChordInv ChordPhaseInv; dsimp only
              exact ⟨hj, hphi0.symm, by show cs.meterCu = (cs.st.vm.cu - 1).toInt + 0; omega, fun _ => hnn⟩
            · simp only [↓reduceIte]
              exact ⟨(by simp [packedColdStep, hstepEx, hfr, ChordState.toColdState]),
                hyEx.symm,
                (fun _ _ _ _ h => by rw [hstepEx] at h; simp [hfr] at h),
                (fun _ _ h => by rw [hstepEx] at h; simp [hfr] at h)⟩
          · refine ⟨⟨rfl, by show cs.meterCu = (cs.st.vm.cu - 1).toInt; exact hmcuSub1⟩, ?_⟩
            simp only [↓reduceIte]
            exact ⟨(by simp [packedColdStep, hstepEx, hfr, ChordState.toColdState]),
              hyEx.symm,
              (fun _ _ _ _ h => by rw [hstepEx] at h; simp [hfr] at h),
              (fun _ _ h => by rw [hstepEx] at h; simp [hfr] at h)⟩
        · rename_i hfr0
          refine ⟨⟨rfl, hmcuSub1, rfl⟩, ?_⟩
          simp only [↓reduceIte]
          exact ⟨(by simp [packedColdStep, hstepEx, hfr0, ChordState.toColdState]),
            hyEx.symm,
            (fun _ _ _ _ h => by rw [hstepEx] at h; simp [hfr0] at h),
            (fun c1 v1 h => by
              rw [hstepEx] at h; simp [hfr0] at h
              obtain ⟨rfl, rfl⟩ := h; rfl)⟩
      · exact ⟨hinv.flush_inv, ⟨rfl, rfl⟩⟩
    | empty | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _
    | endian _ _ | lddw _ _ | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _
    | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _
    | callImm _ | callReg _ | nop _ | frameBump _
    | fastFrameLoad _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
    | checkedWindow _ _ _ _ _ | fastWinLoad _ _ _ _ _ _
    | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _
    | fusedCmpBranch _ _ _ _ _ _ _ _ _ | macroOp _ _ _ _ _ _ _ _ _ _ =>
      dsimp only
      have hyNone : stepSyscallYield? ir cs.st = none := by rw [hyieldEq, hop]
      have hstepOther : stepPackedIr ir sys cs.st =
          stepOpView ir sys (ir.getSlot cs.st.vm.pc) cs.st false := hstepEq
      rw [hop] at hstepOther hnextLe
      cases hs : stepOpView ir sys _ cs.st false with
      | halt _ _ => exact ⟨hinv.flush_inv, ⟨rfl, rfl⟩⟩
      | haltSpan _ _ _ _ => exact ⟨hinv.flush_inv, ⟨rfl, rfl⟩⟩
      | cont st' =>
        dsimp only
        split
        · rename_i hactLe
          rw [decide_eq_true_eq] at hactLe
          cases hcls : classifyNextChordPhase blocks ms (buildIdx ir blocks) blkIdx cs.st.vm.pc
              (cuUsed + _) blocks[blkIdx]!.blockMaxCu.toNat _ st' _ _ with
          | none => exact ⟨hinv.flush_inv, ⟨rfl, rfl⟩⟩
          | some ph =>
            have ⟨_, hphInv, htoCold⟩ := classifyNextChordPhase_inv hbi rfl (by omega) (by omega)
              (by omega) hcls
            refine ⟨hphInv, ?_⟩
            simp only [↓reduceIte]
            exact ⟨(by simp [packedColdStep, hstepOther, hs, htoCold]),
              hyNone.symm,
              (fun _ _ _ _ h => by rw [hstepOther, hs] at h; cases h),
              (fun _ _ h => by rw [hstepOther, hs] at h; cases h)⟩
        · exact ⟨hinv.flush_inv, ⟨rfl, rfl⟩⟩
      | contSpan extra st' sv =>
        dsimp only
        split
        · rename_i hactExtra
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hactExtra
          obtain ⟨hactLe, hextraLt⟩ := hactExtra
          cases hcls : classifyNextChordPhase blocks ms (buildIdx ir blocks) blkIdx cs.st.vm.pc
              (cuUsed + _) blocks[blkIdx]!.blockMaxCu.toNat _ st' _ _ with
          | none => exact ⟨hinv.flush_inv, ⟨rfl, rfl⟩⟩
          | some ph =>
            have ⟨hphKind, hphInv, htoCold⟩ := classifyNextChordPhase_inv hbi rfl (by omega) (by omega)
              (by omega) hcls
            cases extra with
            | zero =>
              dsimp only
              refine ⟨hphInv, ?_⟩
              simp only [↓reduceIte]
              exact ⟨(by simp [packedColdStep, hstepOther, hs, htoCold]),
                hyNone.symm,
                (fun _ _ _ _ h => by rw [hstepOther, hs] at h; cases h),
                (fun _ _ h => by rw [hstepOther, hs] at h; cases h)⟩
            | succ rem =>
              dsimp only
              refine ⟨?_, ?_⟩
              · unfold ChordInv ChordPhaseInv; dsimp only
                exact ⟨by omega, rfl, rfl, rfl, by omega, hphKind, hphInv⟩
              · simp only [↓reduceIte]
                exact ⟨(by simp [packedColdStep, hstepOther, hs, ChordState.toColdState]),
                  hyNone.symm,
                  (fun _ _ _ _ h => by rw [hstepOther, hs] at h; cases h),
                  (fun _ _ h => by rw [hstepOther, hs] at h; cases h)⟩
        · exact ⟨hinv.flush_inv, ⟨rfl, rfl⟩⟩

theorem chordFastStep_preserves_inv {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} (sys : SyscallHandler)
    (hmeter : MeterOk ir blocks callee ms) {cs cs' : ChordState}
    (hinv : ChordInv blocks ms cs)
    (hstep : chordFastStep ir blocks ms sys cs = some cs') :
    ChordInv blocks ms cs' := by
  unfold chordFastStep at hstep
  cases hph : cs.phase with
  | atHead blkIdx =>
    rw [hph] at hstep
    injection hstep with hcs; subst hcs
    exact (stepChordHead_inv hmeter hph hinv).1
  | inBlock blkIdx cuUsed =>
    rw [hph] at hstep
    injection hstep with hcs; subst hcs
    exact (stepChordInBlock_spec sys hmeter hph hinv).1
  | inSpan rem done nextSt nextMeterCu nextPot nextPhase sv =>
    rw [hph] at hstep
    have hinv' : ChordPhaseInv blocks ms cs.st cs.meterCu cs.pot
        (.inSpan rem done nextSt nextMeterCu nextPot nextPhase sv) := by
      unfold ChordInv at hinv; rwa [hph] at hinv
    cases rem with
    | zero =>
      dsimp only at hstep
      injection hstep with hcs; subst hcs
      exact hinv'.2.2.2.2.2.2
    | succ r =>
      dsimp only at hstep
      injection hstep with hcs; subst hcs
      obtain ⟨hr, h1, h2, h3, h4, h5, h6⟩ := hinv'
      exact ⟨by omega, h1, h2, h3, h4, h5, h6⟩
  | handover => rw [hph] at hstep; cases hstep
  | halted _ _ => rw [hph] at hstep; cases hstep

/-- **On a canonical plan the fast machine is entered at the entry.** The entry is a leader, the plan has a block
    that starts there, and under `MeterOk` that block is a tested head of potential `0`: the first step of a run from
    an entry state is the fast machine's, not a flush. -/
theorem canonicalPlan_init_atHead {ir : PackedIrProg} {plan : MachPlan} (callee : Nat → Bool)
    (hir : TargetIrWf ir) (hplan : CanonicalPlanWf packedSemantics ir plan)
    {sys : SyscallHandler} (hsys : SyscallPcWf sys) {vm : VmState} (hentry : EntryState ir vm) :
    ∃ j, (ChordState.init ir plan.blocks (checkedMeter ir plan.blocks callee) vm).phase = .atHead j := by
  have hmeter := canonicalPlan_checkedMeter_ok callee hir hplan
  have hpcLt : vm.pc < ir.numSlots := by rw [hentry.pc]; exact hir.entryLt
  have hlead : ir.isLeader vm.pc = true := by rw [hentry.pc]; exact hir.entryLead
  obtain ⟨b, hb, hbpc⟩ := hplan.emitted (sys := sys) (s := { vm := vm }) hsys (.entry hentry) hpcLt hlead
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have hi' : i < plan.blocks.size := by simpa using hi
  have hget : plan.blocks[i]! = plan.blocks.toList[i] := by
    rw [getElem!_pos _ i hi']; rfl
  have hstart : plan.blocks[i]!.startPc.toNat = ir.entryPc := by
    rw [hget]; exact hbpc.trans hentry.pc
  have hj := buildIdx_hits ir plan.blocks hi' (by rw [hstart]; exact Nat.le_of_lt hir.entryLt)
  rw [hstart] at hj
  exact ⟨_, chordInit_enters_fast_head hmeter hentry.pc _ hj rfl (buildIdx_lt_spec ir plan.blocks hj)⟩

/-! ## 3. `SkewSpan` Bridge, `Handover`, `stitchSkew`, Effect Conservation & `YieldObsEq` -/

/-- Elementary transitions of the fast chord computation `chordComp`: either a step of
    `chordFastStep` or an on-demand silent potential flush to `pot = 0` (`.handover`). -/
inductive ChordEdge (ir : PackedIrProg) (blocks : Array MachBlock) (ms : Array MeterAt)
    (sys : SyscallHandler) : ChordState → ChordState → Type
  | step {x y : ChordState} :
      chordFastStep ir blocks ms sys x = some y →
      ChordEdge ir blocks ms sys x y
  | flush {x : ChordState} :
      (match x.phase with | .inSpan .. | .halted .. => False | _ => True) →
      ChordEdge ir blocks ms sys x x.flushToHandover

/-- Free path category over `ChordEdge`. -/
inductive ChordPath (ir : PackedIrProg) (blocks : Array MachBlock) (ms : Array MeterAt)
    (sys : SyscallHandler) : ChordState → ChordState → Type
  | stay (x : ChordState) : ChordPath ir blocks ms sys x x
  | cons {x y z : ChordState} :
      ChordEdge ir blocks ms sys x y →
      ChordPath ir blocks ms sys y z →
      ChordPath ir blocks ms sys x z

def ChordPath.seq {ir : PackedIrProg} {blocks : Array MachBlock} {ms : Array MeterAt}
    {sys : SyscallHandler} :
    ∀ {x y z : ChordState},
      ChordPath ir blocks ms sys x y →
      ChordPath ir blocks ms sys y z →
      ChordPath ir blocks ms sys x z
  | _, _, _, .stay _, g => g
  | _, _, _, .cons e rest, g => .cons e (rest.seq g)

theorem ChordPath.seq_stay {ir : PackedIrProg} {blocks : Array MachBlock} {ms : Array MeterAt}
    {sys : SyscallHandler} :
    ∀ {x y : ChordState} (f : ChordPath ir blocks ms sys x y), f.seq (.stay y) = f
  | _, _, .stay _ => rfl
  | _, _, .cons e rest => congrArg (ChordPath.cons e) rest.seq_stay

theorem ChordPath.assoc {ir : PackedIrProg} {blocks : Array MachBlock} {ms : Array MeterAt}
    {sys : SyscallHandler} :
    ∀ {w x y z : ChordState}
      (f : ChordPath ir blocks ms sys w x)
      (g : ChordPath ir blocks ms sys x y)
      (h : ChordPath ir blocks ms sys y z),
      (f.seq g).seq h = f.seq (g.seq h)
  | _, _, _, _, .stay _, _, _ => rfl
  | _, _, _, _, .cons e rest, g, h => congrArg (ChordPath.cons e) (rest.assoc g h)

/-- Concrete step cost of a `ChordPath`. -/
def ChordPath.cost {ir : PackedIrProg} {blocks : Array MachBlock} {ms : Array MeterAt}
    {sys : SyscallHandler} :
    ∀ {x y : ChordState}, ChordPath ir blocks ms sys x y → Nat
  | _, _, .stay _ => 0
  | _, _, .cons _ rest => 1 + rest.cost

def chordStepAbstractTicks (ir : PackedIrProg) (blocks : Array MachBlock) (ms : Array MeterAt)
    (sys : SyscallHandler) (x : ChordState) : Nat :=
  match x.phase with
  | .atHead _ | .handover | .halted _ _ => 0
  | .inSpan .. => 1
  | .inBlock blkIdx cuUsed =>
    if (stepChordInBlock ir blocks ms (buildIdx ir blocks) sys x blkIdx cuUsed).2.1 then 1 else 0

/-- Abstract `packedColdStep` ticks represented by a single `ChordEdge` (`0` for meter head/flush, `1` for op/span). -/
def ChordEdge.abstractSteps {ir : PackedIrProg} {blocks : Array MachBlock} {ms : Array MeterAt}
    {sys : SyscallHandler} {x y : ChordState} : ChordEdge ir blocks ms sys x y → Nat
  | .flush _ => 0
  | @ChordEdge.step _ _ _ _ x _ _ => chordStepAbstractTicks ir blocks ms sys x

/-- Total abstract `packedColdStep` ticks along a `ChordPath`. -/
def ChordPath.abstractSteps {ir : PackedIrProg} {blocks : Array MachBlock} {ms : Array MeterAt}
    {sys : SyscallHandler} :
    ∀ {x y : ChordState}, ChordPath ir blocks ms sys x y → Nat
  | _, _, .stay _ => 0
  | _, _, .cons e rest => e.abstractSteps + rest.abstractSteps

theorem ChordPath.abstractSteps_seq {ir : PackedIrProg} {blocks : Array MachBlock}
    {ms : Array MeterAt} {sys : SyscallHandler} :
    ∀ {x y z : ChordState}
      (f : ChordPath ir blocks ms sys x y)
      (g : ChordPath ir blocks ms sys y z),
      (f.seq g).abstractSteps = f.abstractSteps + g.abstractSteps
  | _, _, _, .stay _, _ => by simp [ChordPath.seq, ChordPath.abstractSteps]
  | _, _, _, .cons e rest, g => by
    simp only [ChordPath.seq, ChordPath.abstractSteps, rest.abstractSteps_seq g, Nat.add_assoc]

theorem ChordEdge.preserves_inv {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} {sys : SyscallHandler}
    (hmeter : MeterOk ir blocks callee ms) {x y : ChordState}
    (hx : ChordInv blocks ms x) (e : ChordEdge ir blocks ms sys x y) :
    ChordInv blocks ms y := by
  cases e with
  | step hs => exact chordFastStep_preserves_inv sys hmeter hx hs
  | flush _ => exact hx.flush_inv

theorem ChordPath.preserves_inv {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} {sys : SyscallHandler}
    (hmeter : MeterOk ir blocks callee ms) :
    ∀ {x y : ChordState}, ChordInv blocks ms x → ChordPath ir blocks ms sys x y → ChordInv blocks ms y
  | _, _, hx, .stay _ => hx
  | _, _, hx, .cons e rest => rest.preserves_inv hmeter (e.preserves_inv hmeter hx)

theorem ChordEdge.toColdIter {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} {sys : SyscallHandler}
    (hmeter : MeterOk ir blocks callee ms) {x y : ChordState}
    (hx : ChordInv blocks ms x) (e : ChordEdge ir blocks ms sys x y) :
    iter (packedColdStep ir sys) e.abstractSteps x.toColdState = some y.toColdState := by
  cases e with
  | flush hok =>
    unfold ChordEdge.abstractSteps iter
    cases hph : x.phase with
    | atHead _ | inBlock _ _ | handover =>
      simp [ChordState.toColdState, ChordState.flushToHandover, hph]
    | inSpan _ _ _ _ _ _ _ => rw [hph] at hok; exact False.elim hok
    | halted _ _ => rw [hph] at hok; exact False.elim hok
  | step hs =>
    dsimp only [ChordEdge.abstractSteps, chordStepAbstractTicks]
    unfold chordFastStep at hs
    cases hph : x.phase with
    | atHead blkIdx =>
      rw [hph] at hs
      injection hs with hy; subst hy
      dsimp only [iter]
      rw [(stepChordHead_inv hmeter hph hx).2]
    | inBlock blkIdx cuUsed =>
      dsimp only
      rw [hph] at hs
      injection hs with hy; subst hy
      have hsp := stepChordInBlock_spec sys hmeter hph hx
      generalize stepChordInBlock ir blocks ms (buildIdx ir blocks) sys x blkIdx cuUsed = res at hsp ⊢
      rcases res with ⟨cs2, consumed, y?⟩
      obtain ⟨_, hbranch⟩ := hsp
      have hxcold : x.toColdState = .running x.st := by unfold ChordState.toColdState; rw [hph]
      rw [hxcold]
      cases consumed with
      | true =>
        simp only [↓reduceIte] at hbranch ⊢
        simp [iter, hbranch.1]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hbranch ⊢
        rw [hbranch.1]
        rfl
    | inSpan rem done nextSt nextMeterCu nextPot nextPhase sv =>
      rw [hph] at hs
      have hinv' : ChordPhaseInv blocks ms x.st x.meterCu x.pot
          (.inSpan rem done nextSt nextMeterCu nextPot nextPhase sv) := by
        unfold ChordInv at hx; rwa [hph] at hx
      have hxcold : x.toColdState = .inContSpan rem done nextSt sv := by
        unfold ChordState.toColdState; rw [hph]
      rw [hxcold]
      cases rem with
      | zero =>
        injection hs with hy; subst hy
        have hphKind := hinv'.2.2.2.2.2.1
        have hycold : ({ st := nextSt, meterCu := nextMeterCu, pot := nextPot, phase := nextPhase } : ChordState).toColdState =
            .running nextSt := by
          unfold ChordState.toColdState
          cases nextPhase with
          | atHead _ | inBlock _ _ | handover => rfl
          | inSpan _ _ _ _ _ _ _ => exact False.elim hphKind
          | halted _ _ => exact False.elim hphKind
        simp [iter, packedColdStep, hycold]
      | succ r =>
        injection hs with hy; subst hy
        simp [iter, packedColdStep, ChordState.toColdState]
    | handover => rw [hph] at hs; cases hs
    | halted _ _ => rw [hph] at hs; cases hs

theorem ChordPath.toColdIter {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} {sys : SyscallHandler}
    (hmeter : MeterOk ir blocks callee ms) :
    ∀ {x y : ChordState} (hx : ChordInv blocks ms x) (p : ChordPath ir blocks ms sys x y),
      iter (packedColdStep ir sys) p.abstractSteps x.toColdState = some y.toColdState
  | _, _, _, .stay _ => rfl
  | _, _, hx, .cons e rest => by
    simp only [ChordPath.abstractSteps, iter_add, e.toColdIter hmeter hx, Option.bind_some]
    exact rest.toColdIter hmeter (e.preserves_inv hmeter hx)

/-- Fast chord-metered concrete computation `Comp`. -/
def chordComp (ir : PackedIrProg) (blocks : Array MachBlock) (ms : Array MeterAt)
    (sys : SyscallHandler) : Comp where
  State := ChordState
  Run := ChordPath ir blocks ms sys
  stay := .stay
  seq := ChordPath.seq
  stay_seq _ := rfl
  seq_stay := ChordPath.seq_stay
  assoc := ChordPath.assoc

/-- Bridge computation over `ChordInv`-certified states. -/
def chordValidComp (ir : PackedIrProg) (blocks : Array MachBlock) (ms : Array MeterAt)
    (sys : SyscallHandler) : Comp where
  State := { cs : ChordState // ChordInv blocks ms cs }
  Run x y := ChordPath ir blocks ms sys x.1 y.1
  stay x := .stay x.1
  seq := ChordPath.seq
  stay_seq _ := rfl
  seq_stay := ChordPath.seq_stay
  assoc := ChordPath.assoc

/-- **`Skew` implementation `F` (`chordFastSkew`):**
    Enters at guest entry `vm` (`pot = 0`, `meterCu = vm.cu.toInt`) and observes at `pot = 0`
    rest points (`.handover` after flushing `-phi(b)` or `.halted`). -/
def chordFastSkew (ir : PackedIrProg) (blocks : Array MachBlock)
    (callee : Nat → Bool) (ms : Array MeterAt) (sys : SyscallHandler)
    (hmeter : MeterOk ir blocks callee ms) :
    Skew (runs (packedColdStep ir sys)) (chordComp ir blocks ms sys) where
  B := chordValidComp ir blocks ms sys
  up := {
    at_ := fun x => x.1.toColdState
    run := fun {x _} f => ⟨f.abstractSteps, f.toColdIter hmeter x.2⟩
    run_stay := fun _ => rfl
    run_seq := fun f g => Subtype.ext (f.abstractSteps_seq g)
  }
  down := {
    at_ := Subtype.val
    run := fun f => f
    run_stay := fun _ => rfl
    run_seq := fun _ _ => rfl
  }
  RealizePt := VmState
  ObservePt := { cs : ChordState // ChordInv blocks ms cs ∧ cs.pot = 0 ∧ cs.IsRest }
  realizeAt := fun vm => ⟨ChordState.init ir blocks ms vm, chordInit_inv ir blocks ms vm⟩
  observeAt := fun o => ⟨o.1, o.2.1⟩

/-- Base exact-metered (`pot = 0`) `Skew` implementation `G` (`coldBaseSkew`). -/
def coldBaseSkew (ir : PackedIrProg) (sys : SyscallHandler) :
    Skew (runs (packedColdStep ir sys)) (runs (packedColdStep ir sys)) where
  B := runs (packedColdStep ir sys)
  up := ⟨id, id, fun _ => rfl, fun _ _ => rfl⟩
  down := ⟨id, id, fun _ => rfl, fun _ _ => rfl⟩
  RealizePt := ColdState
  ObservePt := ColdState
  realizeAt := id
  observeAt := id

/-- **`SkewSpan.Handover` interface (`chordHandover`) from `chordFastSkew` to `coldBaseSkew`:**
    Crosses at any flushed `pot = 0` rest state `c` (`c.1.meterCu = c.1.st.vm.cu.toInt`) with
    state-exact zero abstract slack (`stay`). -/
def chordHandover (ir : PackedIrProg) (blocks : Array MachBlock)
    (callee : Nat → Bool) (ms : Array MeterAt) (sys : SyscallHandler)
    (hmeter : MeterOk ir blocks callee ms) :
    Handover (chordFastSkew ir blocks callee ms sys hmeter) (coldBaseSkew ir sys) where
  Cross := { cs : ChordState // ChordInv blocks ms cs ∧ cs.pot = 0 ∧ cs.IsRest }
  src c := c
  dst c := c.1.toColdState
  bridge c := (runs (packedColdStep ir sys)).stay c.1.toColdState

/-- **Stitched chord-to-cold `Skew` implementation (`chordStitchedSkew := F ▷ G`).** -/
def chordStitchedSkew (ir : PackedIrProg) (blocks : Array MachBlock)
    (callee : Nat → Bool) (ms : Array MeterAt) (sys : SyscallHandler)
    (hmeter : MeterOk ir blocks callee ms) :
    Skew (runs (packedColdStep ir sys))
      (chordHandover ir blocks callee ms sys hmeter).concrete :=
  Skew.stitchSkew (chordFastSkew ir blocks callee ms sys hmeter)
    (coldBaseSkew ir sys) (chordHandover ir blocks callee ms sys hmeter)

/-- **Flush-to-base stitched `Skew` implementation (`chordStitchToBase := F ▷_base G`).** -/
def chordStitchToBase (ir : PackedIrProg) (blocks : Array MachBlock)
    (callee : Nat → Bool) (ms : Array MeterAt) (sys : SyscallHandler)
    (hmeter : MeterOk ir blocks callee ms) :
    Skew (runs (packedColdStep ir sys))
      (chordHandover ir blocks callee ms sys hmeter).concrete :=
  Skew.stitchToBase (chordFastSkew ir blocks callee ms sys hmeter)
    (coldBaseSkew ir sys) (chordHandover ir blocks callee ms sys hmeter)

def chordFastSkew_splitInterprets (ir : PackedIrProg) (blocks : Array MachBlock)
    (callee : Nat → Bool) (ms : Array MeterAt) (sys : SyscallHandler)
    (hmeter : MeterOk ir blocks callee ms) :
    (chordFastSkew ir blocks callee ms sys hmeter).SplitInterprets where
  lift _ _ f := ⟨f, rfl⟩
  agrees _ _ eq := congrArg _ eq

def coldBaseSkew_splitInterprets (ir : PackedIrProg) (sys : SyscallHandler) :
    (coldBaseSkew ir sys).SplitInterprets where
  lift _ _ f := ⟨f, rfl⟩
  agrees _ _ eq := eq

/-- **Split interpretability of `chordStitchedSkew` (`chord_stitch_splitInterprets`).** -/
def chord_stitch_splitInterprets (ir : PackedIrProg) (blocks : Array MachBlock)
    (callee : Nat → Bool) (ms : Array MeterAt) (sys : SyscallHandler)
    (hmeter : MeterOk ir blocks callee ms) :
    (chordStitchedSkew ir blocks callee ms sys hmeter).SplitInterprets :=
  Skew.stitchSkew_splitInterprets (chordHandover ir blocks callee ms sys hmeter)
    (chordFastSkew_splitInterprets ir blocks callee ms sys hmeter)
    (coldBaseSkew_splitInterprets ir sys)

private def drainInSpan (ir : PackedIrProg) (blocks : Array MachBlock) (ms : Array MeterAt)
    (sys : SyscallHandler) (nextSt : PackedIrState) (nextMeterCu nextPot : Int)
    (nextPhase : ChordPhase) (sv : Nat → VmState) :
    ∀ (rem done : Nat) (st0 : PackedIrState) (m0 p0 : Int),
      Σ (p : ChordPath ir blocks ms sys
        { st := st0, meterCu := m0, pot := p0,
          phase := .inSpan rem done nextSt nextMeterCu nextPot nextPhase sv }
        { st := nextSt, meterCu := nextMeterCu, pot := nextPot, phase := nextPhase }),
        PLift (p.cost = rem + 1)
  | 0, done, st0, m0, p0 =>
    ⟨.cons (.step rfl) (.stay _), .up rfl⟩
  | rem + 1, done, st0, m0, p0 =>
    let ⟨rest, .up hcost⟩ := drainInSpan ir blocks ms sys nextSt nextMeterCu nextPot nextPhase sv
      rem (done + 1) st0 m0 p0
    ⟨.cons (.step rfl) rest, .up (by show 1 + rest.cost = rem + 1 + 1; omega)⟩

/-- Any invariant state can reach a zero-potential observation in at most 255
    path edges. This may use an optional flush after draining an in-flight span. -/
theorem chord_flush_255 (ir : PackedIrProg) (blocks : Array MachBlock)
    (ms : Array MeterAt) (sys : SyscallHandler) {z : ChordState} (hz : ChordInv blocks ms z) :
    ∃ (o : { t : ChordState // ChordInv blocks ms t ∧ t.pot = 0 ∧ t.IsRest })
      (k : ChordPath ir blocks ms sys z o.1), k.cost ≤ 255 := by
  cases hph : z.phase with
  | handover =>
    have hpot0 : z.pot = 0 := by unfold ChordInv at hz; rw [hph] at hz; exact hz.1
    let o : { t : ChordState // ChordInv blocks ms t ∧ t.pot = 0 ∧ t.IsRest } :=
      ⟨z, hz, hpot0, .inl hph⟩
    exact ⟨o, .stay z, Nat.zero_le 255⟩
  | halted c v =>
    have hpot0 : z.pot = 0 := by unfold ChordInv at hz; rw [hph] at hz; exact hz.1
    let o : { t : ChordState // ChordInv blocks ms t ∧ t.pot = 0 ∧ t.IsRest } :=
      ⟨z, hz, hpot0, .inr ⟨c, v, hph⟩⟩
    exact ⟨o, .stay z, Nat.zero_le 255⟩
  | atHead blkIdx =>
    have hok : (match z.phase with | .inSpan .. | .halted .. => False | _ => True) := by
      rw [hph]; trivial
    let k : ChordPath ir blocks ms sys z z.flushToHandover := .cons (.flush hok) (.stay _)
    let o : { t : ChordState // ChordInv blocks ms t ∧ t.pot = 0 ∧ t.IsRest } :=
      ⟨z.flushToHandover, hz.flush_inv, rfl, .inl rfl⟩
    exact ⟨o, k, by show 1 ≤ 255; decide⟩
  | inBlock blkIdx cuUsed =>
    have hok : (match z.phase with | .inSpan .. | .halted .. => False | _ => True) := by
      rw [hph]; trivial
    let k : ChordPath ir blocks ms sys z z.flushToHandover := .cons (.flush hok) (.stay _)
    let o : { t : ChordState // ChordInv blocks ms t ∧ t.pot = 0 ∧ t.IsRest } :=
      ⟨z.flushToHandover, hz.flush_inv, rfl, .inl rfl⟩
    exact ⟨o, k, by show 1 ≤ 255; decide⟩
  | inSpan rem done nextSt nextMeterCu nextPot nextPhase sv =>
    cases z with
    | mk st0 m0 p0 ph0 =>
      dsimp only at hph
      subst hph
      have hinv' : ChordPhaseInv blocks ms st0 m0 p0
          (.inSpan rem done nextSt nextMeterCu nextPot nextPhase sv) := hz
      obtain ⟨hremLt, _, _, _, _, hphKind, hnextInv⟩ := hinv'
      let zMid : ChordState :=
        { st := nextSt, meterCu := nextMeterCu, pot := nextPot, phase := nextPhase }
      let ⟨pDrain, .up hcostDrain⟩ := drainInSpan ir blocks ms sys nextSt nextMeterCu nextPot
        nextPhase sv rem done st0 m0 p0
      have hokMid : (match zMid.phase with | .inSpan .. | .halted .. => False | _ => True) := by
        dsimp only [zMid]
        cases nextPhase with
        | atHead _ | inBlock _ _ | handover => trivial
        | inSpan _ _ _ _ _ _ _ => exact False.elim hphKind
        | halted _ _ => exact False.elim hphKind
      have hmidInv : ChordInv blocks ms zMid := hnextInv
      let pFlush : ChordPath ir blocks ms sys zMid zMid.flushToHandover :=
        .cons (.flush hokMid) (.stay _)
      let k : ChordPath ir blocks ms sys _ zMid.flushToHandover := pDrain.seq pFlush
      have hkCost : k.cost ≤ 255 := by
        have hseqCost : ∀ {a b c : ChordState}
            (p1 : ChordPath ir blocks ms sys a b) (p2 : ChordPath ir blocks ms sys b c),
            (p1.seq p2).cost = p1.cost + p2.cost := by
          intro a b c p1 p2
          induction p1 with
          | stay _ => simp [ChordPath.seq, ChordPath.cost]
          | cons _ r1 ih => show 1 + (r1.seq p2).cost = 1 + r1.cost + p2.cost; rw [ih]; omega
        show (pDrain.seq pFlush).cost ≤ 255
        rw [hseqCost, hcostDrain]
        have hpFlush : pFlush.cost = 1 := rfl
        rw [hpFlush]
        omega
      let o : { t : ChordState // ChordInv blocks ms t ∧ t.pot = 0 ∧ t.IsRest } :=
        ⟨zMid.flushToHandover, hmidInv.flush_inv, rfl, .inl rfl⟩
      exact ⟨o, k, hkCost⟩

/-- For a path from entry the same bound applies to the observation extension. -/
theorem chordFastSkew_observesWithin (ir : PackedIrProg) (blocks : Array MachBlock)
    (callee : Nat → Bool) (ms : Array MeterAt) (sys : SyscallHandler)
    (hmeter : MeterOk ir blocks callee ms) :
    (chordFastSkew ir blocks callee ms sys hmeter).ObservesWithin
      (fun _ => True) ChordPath.cost := by
  refine ⟨255, fun r z f => ?_⟩
  have hz : ChordInv blocks ms z := f.preserves_inv hmeter (chordInit_inv ir blocks ms r)
  obtain ⟨o, k, hk⟩ := chord_flush_255 ir blocks ms sys hz
  exact ⟨o, f.seq k, k, ⟨trivial, hk⟩, rfl⟩

theorem coldBaseSkew_observesWithin (ir : PackedIrProg) (sys : SyscallHandler) :
    (coldBaseSkew ir sys).ObservesWithin (fun _ => True)
      (fun r => (steps (packedColdStep ir sys)).of r) :=
  ⟨0, fun _ z f => ⟨z, f, (runs (packedColdStep ir sys)).stay z, ⟨trivial, Nat.le_refl 0⟩,
    ((runs (packedColdStep ir sys)).seq_stay f).symm⟩⟩

/-- **Bounded-slack observability of `chordStitchedSkew` (`chord_stitch_observesWithin`).** -/
theorem chord_stitch_observesWithin (ir : PackedIrProg) (blocks : Array MachBlock)
    (callee : Nat → Bool) (ms : Array MeterAt) (sys : SyscallHandler)
    (hmeter : MeterOk ir blocks callee ms) :
    (chordStitchedSkew ir blocks callee ms sys hmeter).ObservesWithin
      (stitchTest (fun _ => True) (fun _ => True) (fun _ => True))
      (stitchCost ChordPath.cost (fun r => (steps (packedColdStep ir sys)).of r) (fun _ => 1)) :=
  Skew.stitchSkew_observesWithin (chordHandover ir blocks callee ms sys hmeter)
    (chordFastSkew_splitInterprets ir blocks callee ms sys hmeter).lift
    (chordFastSkew_observesWithin ir blocks callee ms sys hmeter)
    (coldBaseSkew_observesWithin ir sys)

/-- **Flush-and-cross observability into `packedColdStep` (`chord_stitchToBase_observesWithin`).** -/
theorem chord_stitchToBase_observesWithin (ir : PackedIrProg) (blocks : Array MachBlock)
    (callee : Nat → Bool) (ms : Array MeterAt) (sys : SyscallHandler)
    (hmeter : MeterOk ir blocks callee ms) :
    (chordStitchToBase ir blocks callee ms sys hmeter).ObservesWithin
      (stitchTest (fun _ => True) (fun _ => True) (fun _ => True))
      (stitchCost ChordPath.cost (fun r => (steps (packedColdStep ir sys)).of r) (fun _ => 1)) :=
  Skew.stitchToBase_observesWithin (chordHandover ir blocks callee ms sys hmeter) 1
    (fun o₁ => ⟨o₁, rfl, trivial, Nat.le_refl 1⟩)
    (chordFastSkew_splitInterprets ir blocks callee ms sys hmeter).lift
    (chordFastSkew_observesWithin ir blocks callee ms sys hmeter)
    (coldBaseSkew_observesWithin ir sys)

/-- The compute units the guest has left at a cold state. In the middle of a span they are those of the state that is
    shown if the fuel ends there. -/
def ColdState.cu : ColdState → Int
  | .running st => st.vm.cu.toInt
  | .inContSpan _ done _ sv => (sv done).cu.toInt
  | .inHaltSpan _ done _ _ sv => (sv done).cu.toInt
  | .halted _ vm => vm.cu.toInt

/-- **Units spent along a cold run**: what the guest had at its start less what it has at its end. -/
def coldCuSpent (ir : PackedIrProg) (sys : SyscallHandler) : Effect (runs (packedColdStep ir sys)) Int where
  none := 0
  add := (· + ·)
  none_add := Int.zero_add
  add_none := Int.add_zero
  of := fun {x y} _ => ColdState.cu x - ColdState.cu y
  of_seq := fun {x y z} _ _ => by
    show ColdState.cu x - ColdState.cu z = (ColdState.cu x - ColdState.cu y) + (ColdState.cu y - ColdState.cu z)
    omega

/-- The fast machine starts on the guest's own state. -/
theorem chordInit_toColdState (ir : PackedIrProg) (blocks : Array MachBlock) (ms : Array MeterAt) (vm : VmState) :
    (ChordState.init ir blocks ms vm).toColdState = .running { vm := vm } := by
  unfold ChordState.init
  dsimp only
  split <;> rfl

theorem chordRest_pot {blocks : Array MachBlock} {ms : Array MeterAt} {cs : ChordState}
    (hinv : ChordInv blocks ms cs) (hrest : cs.IsRest) : cs.pot = 0 := by
  unfold ChordInv at hinv
  rcases hrest with hph | ⟨c, v, hph⟩
  · rw [hph] at hinv; exact hinv.1
  · rw [hph] at hinv; exact hinv.1

/-- **At a rest point the meter register is what the guest has left**: no potential is outstanding there. -/
theorem chordRest_cu {blocks : Array MachBlock} {ms : Array MeterAt} {cs : ChordState}
    (hinv : ChordInv blocks ms cs) (hrest : cs.IsRest) : ColdState.cu cs.toColdState = cs.meterCu := by
  unfold ChordInv at hinv
  rcases hrest with hph | ⟨c, v, hph⟩
  · rw [hph] at hinv
    have e : cs.toColdState = .running cs.st := by unfold ChordState.toColdState; rw [hph]
    rw [e]; exact hinv.2.symm
  · rw [hph] at hinv
    have e : cs.toColdState = .halted c v := by unfold ChordState.toColdState; rw [hph]
    rw [e]; exact hinv.2.1.symm

/-- Signed meter debits, one per fast edge. A refund is negative.
This also accounts for potential flushes and CU changed by syscalls. -/
def ChordPath.debits {ir : PackedIrProg} {blocks : Array MachBlock} {ms : Array MeterAt}
    {sys : SyscallHandler} :
    ∀ {x y : ChordState}, ChordPath ir blocks ms sys x y → List Int
  | _, _, .stay _ => []
  | x, _, @ChordPath.cons _ _ _ _ _ z _ _ rest => (x.meterCu - z.meterCu) :: rest.debits

theorem ChordPath.debits_sum {ir : PackedIrProg} {blocks : Array MachBlock} {ms : Array MeterAt}
    {sys : SyscallHandler} {x y : ChordState} (p : ChordPath ir blocks ms sys x y) :
    p.debits.sum = x.meterCu - y.meterCu ∧ p.debits.length = p.cost := by
  induction p with
  | stay => simp [debits, cost]
  | cons _ _ ih =>
    simp only [debits, List.sum_cons, List.length_cons, ih.1, ih.2, cost]
    constructor <;> omega

/-- Replay exactly the indicated cold ticks, recording each signed debit.
A halted machine has no next tick. -/
def coldDebits (ir : PackedIrProg) (sys : SyscallHandler) : Nat → ColdState → List Int
  | 0, _ => []
  | k + 1, x =>
    match packedColdStep ir sys x with
    | none => []
    | some y => (x.cu - y.cu) :: coldDebits ir sys k y

theorem coldDebits_sum {ir : PackedIrProg} {sys : SyscallHandler} {k : Nat} {x y : ColdState}
    (h : iter (packedColdStep ir sys) k x = some y) :
    (coldDebits ir sys k x).sum = x.cu - y.cu ∧
    (coldDebits ir sys k x).length = k := by
  induction k generalizing x with
  | zero => cases h; simp [coldDebits]
  | succ k ih =>
    rw [iter] at h
    cases e : packedColdStep ir sys x with
    | none => rw [e] at h; cases h
    | some z =>
      rw [e] at h
      obtain ⟨total, len⟩ := ih (x := z) h
      rw [coldDebits, e]
      change ((x.cu - z.cu) :: coldDebits ir sys k z).sum = _ ∧
        ((x.cu - z.cu) :: coldDebits ir sys k z).length = _
      rw [List.sum_cons, total, List.length_cons, len]
      exact ⟨by omega, rfl⟩

/-- **Step and compute-unit effect conservation across chord-to-cold handover (`chord_stitch_effect_conservation_sound`):**
    for a fast run `f₁` to a cut `c` and a cold run `f₂` from it to the cold state `o₂`,
    1. the abstract `packedColdStep` steps of the switched run `⟨c, f₁, f₂⟩` are the steps that `f₁` stands for plus those
       of `f₂` (`0` steps duplicated or lost);
    2. at the cut the potential is `0` and the meter register `c.1.meterCu` is what the guest has left there
       (`ColdState.cu (H.dst c)`);
    3. the units spent (`coldCuSpent`: units at the start less units at the end) are, for the fast part, what the meter
       register lost since `vm₀`; for the cold part, the meter register at the cut less the units at the endpoint `o₂` itself;
       and for the switched run, `vm₀`'s units less those at `o₂`, which is the sum of the two. The signed debit lists record each fast edge and each cold tick and realize those same totals. -/
theorem chord_stitch_effect_conservation_sound (ir : PackedIrProg) (blocks : Array MachBlock)
    (callee : Nat → Bool) (ms : Array MeterAt) (sys : SyscallHandler)
    (hmeter : MeterOk ir blocks callee ms)
    (vm₀ : VmState) (o₂ : ColdState)
    (c : (chordHandover ir blocks callee ms sys hmeter).Cross)
    (f₁ : (chordComp ir blocks ms sys).Run
      ((chordFastSkew ir blocks callee ms sys hmeter).down.at_
        ((chordFastSkew ir blocks callee ms sys hmeter).realizeAt vm₀))
      ((chordFastSkew ir blocks callee ms sys hmeter).down.at_
        ((chordFastSkew ir blocks callee ms sys hmeter).observeAt
          ((chordHandover ir blocks callee ms sys hmeter).src c))))
    (f₂ : (runs (packedColdStep ir sys)).Run
      ((coldBaseSkew ir sys).down.at_
        ((coldBaseSkew ir sys).realizeAt
          ((chordHandover ir blocks callee ms sys hmeter).dst c)))
      ((coldBaseSkew ir sys).down.at_ ((coldBaseSkew ir sys).observeAt o₂))) :
    let eSteps := steps (packedColdStep ir sys)
    let eCu := coldCuSpent ir sys
    let hF := chordFastSkew_splitInterprets ir blocks callee ms sys hmeter
    let hG := coldBaseSkew_splitInterprets ir sys
    let H := chordHandover ir blocks callee ms sys hmeter
    eSteps.of ((chord_stitch_splitInterprets ir blocks callee ms sys hmeter).read
        (.inl vm₀) (.inr o₂) ⟨c, f₁, f₂⟩) =
      eSteps.add (eSteps.of (hF.read vm₀ (H.src c) f₁)) (eSteps.of (hG.read (H.dst c) o₂ f₂)) ∧
    c.1.pot = 0 ∧
    Int64.ofInt c.1.meterCu = c.1.st.vm.cu ∧
    ColdState.cu (H.dst c) = c.1.meterCu ∧
    eCu.of (hF.read vm₀ (H.src c) f₁) = vm₀.cu.toInt - c.1.meterCu ∧
    eCu.of (hG.read (H.dst c) o₂ f₂) = c.1.meterCu - ColdState.cu o₂ ∧
    eCu.of ((chord_stitch_splitInterprets ir blocks callee ms sys hmeter).read
        (.inl vm₀) (.inr o₂) ⟨c, f₁, f₂⟩) = vm₀.cu.toInt - ColdState.cu o₂ ∧
    eCu.of ((chord_stitch_splitInterprets ir blocks callee ms sys hmeter).read
        (.inl vm₀) (.inr o₂) ⟨c, f₁, f₂⟩) =
      eCu.add (eCu.of (hF.read vm₀ (H.src c) f₁)) (eCu.of (hG.read (H.dst c) o₂ f₂)) ∧
    let fast := ChordPath.debits f₁
    let cold := coldDebits ir sys f₂.1 c.1.toColdState
    fast.length = ChordPath.cost f₁ ∧ cold.length = f₂.1 ∧
    fast.sum = vm₀.cu.toInt - c.1.meterCu ∧
    cold.sum = c.1.st.vm.cu.toInt - o₂.cu ∧
    fast.sum + cold.sum = vm₀.cu.toInt - o₂.cu := by
  have heff := Skew.stitchSkew_effect_conservation_sound
    (chordHandover ir blocks callee ms sys hmeter)
    (steps (packedColdStep ir sys))
    (chordFastSkew_splitInterprets ir blocks callee ms sys hmeter)
    (coldBaseSkew_splitInterprets ir sys)
    (fun _ => rfl) vm₀ o₂ c f₁ f₂
  have heffCu := Skew.stitchSkew_effect_conservation_sound
    (chordHandover ir blocks callee ms sys hmeter)
    (coldCuSpent ir sys)
    (chordFastSkew_splitInterprets ir blocks callee ms sys hmeter)
    (coldBaseSkew_splitInterprets ir sys)
    (fun c => Int.sub_self (ColdState.cu c.1.toColdState)) vm₀ o₂ c f₁ f₂
  have hpot0 : c.1.pot = 0 := c.2.2.1
  have hmcu : c.1.meterCu = c.1.st.vm.cu.toInt := by
    have h := c.2.1.meterCu_eq
    omega
  have hcut : ColdState.cu c.1.toColdState = c.1.meterCu := chordRest_cu c.2.1 c.2.2.2
  have hinit := chordInit_toColdState ir blocks ms vm₀
  have entry : (ChordState.init ir blocks ms vm₀).meterCu = vm₀.cu.toInt := by
    unfold ChordState.init
    dsimp only
    split <;> rfl
  have cross := hcut.trans hmcu
  have a := ChordPath.debits_sum (x := ChordState.init ir blocks ms vm₀) (y := c.1) f₁
  have b := coldDebits_sum (ir := ir) (sys := sys) (x := c.1.toColdState) (y := o₂) (k := f₂.1) f₂.2
  rw [entry] at a
  rw [cross] at b
  have total (d e : Int) (hd : d = vm₀.cu.toInt - c.1.meterCu)
      (he : e = c.1.st.vm.cu.toInt - o₂.cu) :
      d + e = vm₀.cu.toInt - o₂.cu := by omega
  refine ⟨heff, hpot0, ?_, hcut, ?_, ?_, ?_, heffCu, a.2, b.2, a.1, b.1, total _ _ a.1 b.1⟩
  · rw [hmcu]
    exact int64_ofInt_toInt _
  · show ColdState.cu (ChordState.init ir blocks ms vm₀).toColdState - ColdState.cu c.1.toColdState = _
    rw [hinit, hcut]
    rfl
  · show ColdState.cu c.1.toColdState - ColdState.cu o₂ = _
    rw [hcut]
  · show ColdState.cu (ChordState.init ir blocks ms vm₀).toColdState - ColdState.cu o₂ = _
    rw [hinit]
    rfl

/-! ### 3.0 The Fast Machine's Own Path to a Halt -/

/-- A transition that the fast machine makes by itself (`chordFastStep`), not a flush put in from outside. -/
def ChordEdge.IsStep {ir : PackedIrProg} {blocks : Array MachBlock} {ms : Array MeterAt}
    {sys : SyscallHandler} {x y : ChordState} : ChordEdge ir blocks ms sys x y → Prop
  | .step _ => True
  | .flush _ => False

/-- **The fast machine's own path**: every transition is a step of `chordFastStep`. On such a path the machine comes to
    `.handover` only where its own meter sends it: a tested head that the units do not cover, a fault, a trap or an
    operation the fast machine leaves to the cold one, or an edge whose potential does not agree. -/
def ChordPath.Own {ir : PackedIrProg} {blocks : Array MachBlock} {ms : Array MeterAt}
    {sys : SyscallHandler} :
    ∀ {x y : ChordState}, ChordPath ir blocks ms sys x y → Prop
  | _, _, .stay _ => True
  | _, _, .cons e rest => e.IsStep ∧ rest.Own

/-- How many steps without an abstract tick the machine can still take in a row. -/
def ChordPhase.rank : ChordPhase → Nat
  | .atHead _ => 2
  | .inBlock _ _ => 1
  | .inSpan .. => 1
  | .handover => 0
  | .halted _ _ => 0

theorem ChordPhase.rank_le_two (p : ChordPhase) : p.rank ≤ 2 := by
  cases p <;> simp [ChordPhase.rank]

theorem isRest_of_chordFastStep_none {ir : PackedIrProg} {blocks : Array MachBlock} {ms : Array MeterAt}
    {sys : SyscallHandler} {x : ChordState} (h : chordFastStep ir blocks ms sys x = none) : x.IsRest := by
  unfold chordFastStep at h
  cases hph : x.phase with
  | atHead b => rw [hph] at h; cases h
  | inBlock b u => rw [hph] at h; cases h
  | inSpan rem done nextSt nm np nph sv =>
    rw [hph] at h
    cases rem with
    | zero => cases h
    | succ r => cases h
  | handover => exact .inl hph
  | halted c v => exact .inr ⟨c, v, hph⟩

theorem chordStepAbstractTicks_le_one (ir : PackedIrProg) (blocks : Array MachBlock) (ms : Array MeterAt)
    (sys : SyscallHandler) (x : ChordState) : chordStepAbstractTicks ir blocks ms sys x ≤ 1 := by
  unfold chordStepAbstractTicks
  cases x.phase with
  | atHead _ => exact Nat.zero_le 1
  | handover => exact Nat.zero_le 1
  | halted _ _ => exact Nat.zero_le 1
  | inSpan _ _ _ _ _ _ _ => exact Nat.le_refl 1
  | inBlock b u =>
    dsimp only
    split <;> omega

/-- **A step without an abstract tick brings the machine nearer to one or to a rest.** From a head it goes into the
    block or to `.handover`; in a block a step without a tick is the machine's own flush to `.handover`. -/
theorem chordFastStep_silent_rank {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} {sys : SyscallHandler}
    (hmeter : MeterOk ir blocks callee ms) {x y : ChordState} (hx : ChordInv blocks ms x)
    (hs : chordFastStep ir blocks ms sys x = some y)
    (ht : chordStepAbstractTicks ir blocks ms sys x = 0) : y.phase.rank < x.phase.rank := by
  unfold chordFastStep at hs
  unfold chordStepAbstractTicks at ht
  cases hph : x.phase with
  | atHead b =>
    rw [hph] at hs
    injection hs with hy; subst hy
    unfold stepChordHead
    dsimp only
    repeat' split
    all_goals first
      | exact (show (0 : Nat) < 2 by decide)
      | exact (show (1 : Nat) < 2 by decide)
  | inBlock b u =>
    rw [hph] at hs ht
    injection hs with hy; subst hy
    dsimp only at ht
    have hsp := stepChordInBlock_spec sys hmeter hph hx
    generalize stepChordInBlock ir blocks ms (buildIdx ir blocks) sys x b u = res at hsp ht ⊢
    rcases res with ⟨cs2, consumed, yq⟩
    obtain ⟨_, hbranch⟩ := hsp
    cases consumed with
    | true => simp at ht
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbranch
      obtain ⟨rfl, _⟩ := hbranch
      exact (show (0 : Nat) < 1 by decide)
  | inSpan rem done nextSt nm np nph sv =>
    rw [hph] at ht
    have ht' : (1 : Nat) = 0 := ht
    exact absurd ht' (by decide)
  | handover => rw [hph] at hs; cases hs
  | halted c v => rw [hph] at hs; cases hs

/-- **The fast machine's own path to where it stops, and the cold steps that are left.** From a state whose cold image
    halts after `k` steps, the fast machine runs by its own steps alone to a rest state `z` (`.handover` or `.halted`,
    where `chordFastStep` has no step and the potential is `0`), which takes at least one step unless it starts at a rest,
    and stands for no more than `k` cold steps; the rest of them lead from `z` to the same halt. -/
theorem chord_own_run_to_halt {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} {sys : SyscallHandler}
    (hmeter : MeterOk ir blocks callee ms) {code : ExitCode} {v : VmState} :
    ∀ (n k : Nat) (x : ChordState), 3 * k + x.phase.rank ≤ n → ChordInv blocks ms x →
      iter (packedColdStep ir sys) k x.toColdState = some (.halted code v) →
      ∃ (z : ChordState) (p : ChordPath ir blocks ms sys x z),
        p.Own ∧ ChordInv blocks ms z ∧ z.pot = 0 ∧ z.IsRest ∧ (¬ x.IsRest → 1 ≤ p.cost) ∧
        p.abstractSteps ≤ k ∧
        iter (packedColdStep ir sys) (k - p.abstractSteps) z.toColdState = some (.halted code v) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k x hn hx hk
    cases hs : chordFastStep ir blocks ms sys x with
    | none =>
      have hrest := isRest_of_chordFastStep_none hs
      exact ⟨x, .stay x, trivial, hx, chordRest_pot hx hrest, hrest, fun h => absurd hrest h, Nat.zero_le _, hk⟩
    | some y =>
      have hy : ChordInv blocks ms y := chordFastStep_preserves_inv sys hmeter hx hs
      have hcold : iter (packedColdStep ir sys) (chordStepAbstractTicks ir blocks ms sys x) x.toColdState =
          some y.toColdState := (ChordEdge.step hs).toColdIter hmeter hx
      have hle1 := chordStepAbstractTicks_le_one ir blocks ms sys x
      rcases Nat.eq_zero_or_pos (chordStepAbstractTicks ir blocks ms sys x) with ht0 | htpos
      · rw [ht0] at hcold
        have heq : x.toColdState = y.toColdState := Option.some.inj hcold
        have hrank := chordFastStep_silent_rank hmeter hx hs ht0
        obtain ⟨z, p, hown, hz, hpot, hrest, -, hle, hit⟩ :=
          ih (3 * k + y.phase.rank) (by omega) k y (Nat.le_refl _) hy (by rw [← heq]; exact hk)
        refine ⟨z, .cons (.step hs) p, ⟨trivial, hown⟩, hz, hpot, hrest, fun _ => ?_, ?_, ?_⟩
        · show 1 ≤ 1 + p.cost
          omega
        · show chordStepAbstractTicks ir blocks ms sys x + p.abstractSteps ≤ k
          omega
        · show iter (packedColdStep ir sys) (k - (chordStepAbstractTicks ir blocks ms sys x + p.abstractSteps))
            z.toColdState = _
          rw [ht0, Nat.zero_add]
          exact hit
      · have ht1 : chordStepAbstractTicks ir blocks ms sys x = 1 := by omega
        rw [ht1] at hcold
        have hk1 : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · subst h0
            have hx0 : x.toColdState = .halted code v := Option.some.inj hk
            rw [hx0] at hcold
            exact absurd hcold (by simp [iter, packedColdStep])
          · exact h0
        have hrest' := iter_rest hcold hk hk1
        have hr2 := y.phase.rank_le_two
        obtain ⟨z, p, hown, hz, hpot, hrest, -, hle, hit⟩ :=
          ih (3 * (k - 1) + y.phase.rank) (by omega) (k - 1) y (Nat.le_refl _) hy hrest'
        refine ⟨z, .cons (.step hs) p, ⟨trivial, hown⟩, hz, hpot, hrest, fun _ => ?_, ?_, ?_⟩
        · show 1 ≤ 1 + p.cost
          omega
        · show chordStepAbstractTicks ir blocks ms sys x + p.abstractSteps ≤ k
          omega
        · show iter (packedColdStep ir sys) (k - (chordStepAbstractTicks ir blocks ms sys x + p.abstractSteps))
            z.toColdState = _
          rw [ht1, show k - (1 + p.abstractSteps) = k - 1 - p.abstractSteps by omega]
          exact hit

/-- **A run of the stitched machine that the meter makes by itself.** Before the crossing it is the fast machine's own
    path (`ChordPath.Own`: steps of `chordFastStep` and no flush from outside), with at least one step unless it starts
    at a rest; the crossing is at the rest state where that path ends. -/
def chordOwnTest (ir : PackedIrProg) (blocks : Array MachBlock)
    (callee : Nat → Bool) (ms : Array MeterAt) (sys : SyscallHandler)
    (hmeter : MeterOk ir blocks callee ms) :
    Test (chordHandover ir blocks callee ms sys hmeter).concrete :=
  stitchTest
    (fun {x _} (f : ChordPath ir blocks ms sys x _) =>
      ChordPath.Own f ∧ (¬ ChordState.IsRest x → 1 ≤ ChordPath.cost f))
    (fun _ => True) (fun _ => True)

/-! ### 3.1 Stitched Chord-to-Cold Runner (`runChordStitchedFuel`) & `YieldObsEq` Soundness -/

/-- Execute the chord-metered fast machine for `fuel` abstract instruction steps, crossing
    monotonically into `packedColdStep` (`runColdYields`) with `vm.cu := Int64.ofInt meterCu`
    upon any `.handover` flush. -/
def runChordStitched (ir : PackedIrProg) (blocks : Array MachBlock) (ms : Array MeterAt)
    (sys : SyscallHandler) : Nat → ChordState → List SyscallYield × StepOutcome
  | 0, cs =>
    match cs.phase with
    | .halted code vm => ([], .halt code vm)
    | .inSpan _ done _ _ _ _ sv => ([], .halt .outOfCompute (sv done))
    | .atHead _ | .inBlock _ _ | .handover =>
      let flushedCu := Int64.ofInt (cs.meterCu - cs.pot)
      ([], .halt .outOfCompute { cs.st.vm with cu := flushedCu })
  | fuel + 1, cs =>
    let cs1 := match cs.phase with
      | .atHead blkIdx => stepChordHead blocks ms cs blkIdx
      | _ => cs
    match cs1.phase with
    | .halted code vm => ([], .halt code vm)
    | .handover =>
      let coldSt : PackedIrState := { cs1.st with vm := { cs1.st.vm with cu := Int64.ofInt cs1.meterCu } }
      runColdYields ir sys (fuel + 1) (.running coldSt)
    | .inSpan 0 _ nextSt nextMeterCu nextPot nextPhase _ =>
      runChordStitched ir blocks ms sys fuel
        { st := nextSt, meterCu := nextMeterCu, pot := nextPot, phase := nextPhase }
    | .inSpan (rem + 1) done nextSt nextMeterCu nextPot nextPhase sv =>
      runChordStitched ir blocks ms sys fuel
        { cs1 with phase := .inSpan rem (done + 1) nextSt nextMeterCu nextPot nextPhase sv }
    | .inBlock blkIdx cuUsed =>
      let (cs2, consumed, y?) :=
        stepChordInBlock ir blocks ms (buildIdx ir blocks) sys cs1 blkIdx cuUsed
      if consumed then
        let (ys, out) := runChordStitched ir blocks ms sys fuel cs2
        match y? with
        | some y => (y :: ys, out)
        | none => (ys, out)
      else
        let coldSt : PackedIrState := { cs2.st with vm := { cs2.st.vm with cu := Int64.ofInt cs2.meterCu } }
        runColdYields ir sys (fuel + 1) (.running coldSt)
    | .atHead _ =>
      let flushedCu := Int64.ofInt (cs1.meterCu - cs1.pot)
      runColdYields ir sys (fuel + 1) (.running { cs1.st with vm := { cs1.st.vm with cu := flushedCu } })

/-- Whole-program stitched chord-to-cold execution from initial guest state `vm`. -/
def runChordStitchedFuel (ir : PackedIrProg) (blocks : Array MachBlock) (ms : Array MeterAt)
    (sys : SyscallHandler) (fuel : Nat) (vm : VmState) : List SyscallYield × StepOutcome :=
  runChordStitched ir blocks ms sys fuel (ChordState.init ir blocks ms vm)

/-- Exact syscall-yield and terminal-outcome equivalence:
    1. Bit-exact equality of all syscall invocation pairs `(hash, vm)` in order (including exact `vm.cu`);
    2. `OutcomeObsEq` on the terminal `StepOutcome` (strictly distinguishing pre-syscall
       `ExitCode.outOfCompute` from in-syscall `ExitCode.syscallAbort`). -/
def YieldObsEq (r1 r2 : List SyscallYield × StepOutcome) : Prop :=
  r1.1 = r2.1 ∧ OutcomeObsEq r1.2 r2.2

theorem YieldObsEq.refl (r : List SyscallYield × StepOutcome) : YieldObsEq r r :=
  ⟨rfl, OutcomeObsEq.refl r.2⟩

private theorem packedIrState_cu_restore (st : PackedIrState) (m p : Int)
    (hm : m = st.vm.cu.toInt + p) :
    { st with vm := { st.vm with cu := Int64.ofInt (m - p) } } = st := by
  have heq : m - p = st.vm.cu.toInt := by omega
  rw [heq, int64_ofInt_toInt]

theorem runChordStitched_eq_cold (ir : PackedIrProg) (blocks : Array MachBlock)
    (callee : Nat → Bool) (ms : Array MeterAt) (sys : SyscallHandler)
    (hmeter : MeterOk ir blocks callee ms) :
    ∀ (fuel : Nat) (cs : ChordState),
      ChordInv blocks ms cs →
      runChordStitched ir blocks ms sys fuel cs = runColdYields ir sys fuel cs.toColdState
  | 0, cs, hinv => by
    unfold runChordStitched
    cases hph : cs.phase with
    | halted code vm => simp [runColdYields, ChordState.toColdState, hph]
    | inSpan rem done nextSt nextMeterCu nextPot nextPhase sv =>
      simp [runColdYields, ChordState.toColdState, hph]
    | atHead _ | inBlock _ _ | handover =>
      have hm := hinv.meterCu_eq
      have hsub : cs.meterCu - cs.pot = cs.st.vm.cu.toInt := by omega
      simp [runColdYields, ChordState.toColdState, hph, hsub, int64_ofInt_toInt]
  | fuel + 1, cs, hinv => by
    unfold runChordStitched
    have hcs1 :
        let cs1 := match cs.phase with
          | .atHead blkIdx => stepChordHead blocks ms cs blkIdx
          | _ => cs
        ChordInv blocks ms cs1 ∧ cs1.toColdState = cs.toColdState := by
      cases hph : cs.phase with
      | atHead blkIdx =>
        dsimp only
        exact stepChordHead_inv hmeter hph hinv
      | _ =>
        dsimp only
        exact ⟨hinv, rfl⟩
    generalize (match cs.phase with
      | .atHead blkIdx => stepChordHead blocks ms cs blkIdx
      | _ => cs) = cs1 at hcs1 ⊢
    obtain ⟨hinv1, hcoldEq⟩ := hcs1
    rw [← hcoldEq]
    dsimp only
    cases hph1 : cs1.phase with
    | halted code vm =>
      simp [runColdYields, ChordState.toColdState, hph1]
    | handover =>
      have hinv1' : ChordPhaseInv blocks ms cs1.st cs1.meterCu cs1.pot .handover := by
        unfold ChordInv at hinv1; rwa [hph1] at hinv1
      have hcu : Int64.ofInt cs1.meterCu = cs1.st.vm.cu := by
        rw [hinv1'.2]; exact int64_ofInt_toInt _
      simp [ChordState.toColdState, hph1, hcu]
    | atHead blkIdx =>
      have hm := hinv1.meterCu_eq
      have hsub : cs1.meterCu - cs1.pot = cs1.st.vm.cu.toInt := by omega
      simp [ChordState.toColdState, hph1, hsub, int64_ofInt_toInt]
    | inSpan rem done nextSt nextMeterCu nextPot nextPhase sv =>
      have hinv1' : ChordPhaseInv blocks ms cs1.st cs1.meterCu cs1.pot
          (.inSpan rem done nextSt nextMeterCu nextPot nextPhase sv) := by
        unfold ChordInv at hinv1; rwa [hph1] at hinv1
      obtain ⟨hremLt, h1, h2, h3, h4, hphKind, hnextInv⟩ := hinv1'
      cases rem with
      | zero =>
        dsimp only
        have hcold1 : cs1.toColdState = .inContSpan 0 done nextSt sv := by
          unfold ChordState.toColdState; rw [hph1]
        have hcoldNext : ({ st := nextSt, meterCu := nextMeterCu, pot := nextPot, phase := nextPhase } : ChordState).toColdState =
            .running nextSt := by
          unfold ChordState.toColdState
          cases nextPhase with
          | atHead _ | inBlock _ _ | handover => rfl
          | inSpan _ _ _ _ _ _ _ => exact False.elim hphKind
          | halted _ _ => exact False.elim hphKind
        rw [hcold1, runColdYields, ← hcoldNext]
        exact runChordStitched_eq_cold ir blocks callee ms sys hmeter fuel _ hnextInv
      | succ r =>
        dsimp only
        have hcold1 : cs1.toColdState = .inContSpan (r + 1) done nextSt sv := by
          unfold ChordState.toColdState; rw [hph1]
        rw [hcold1, runColdYields]
        have hinvNext : ChordInv blocks ms
            { cs1 with phase := .inSpan r (done + 1) nextSt nextMeterCu nextPot nextPhase sv } :=
          ⟨by omega, h1, h2, h3, h4, hphKind, hnextInv⟩
        exact runChordStitched_eq_cold ir blocks callee ms sys hmeter fuel _ hinvNext
    | inBlock blkIdx cuUsed =>
      dsimp only
      have hsp := stepChordInBlock_spec sys hmeter hph1 hinv1
      generalize stepChordInBlock ir blocks ms (buildIdx ir blocks) sys cs1 blkIdx cuUsed = res at hsp ⊢
      rcases res with ⟨cs2, consumed, y?⟩
      obtain ⟨hinv2, hbranch⟩ := hsp
      have hcold1 : cs1.toColdState = .running cs1.st := by
        unfold ChordState.toColdState; rw [hph1]
      cases consumed with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hbranch ⊢
        obtain ⟨hcs2Eq, _⟩ := hbranch
        subst hcs2Eq
        have hm := hinv1.meterCu_eq
        have hcu : Int64.ofInt cs1.flushToHandover.meterCu = cs1.st.vm.cu := by
          unfold ChordState.flushToHandover; dsimp only
          have hsub : cs1.meterCu - cs1.pot = cs1.st.vm.cu.toInt := by omega
          rw [hsub]; exact int64_ofInt_toInt _
        rw [hcold1]
        unfold ChordState.flushToHandover at hcu ⊢
        dsimp only at hcu ⊢
        simp [hcu]
      | true =>
        simp only [↓reduceIte] at hbranch ⊢
        obtain ⟨hstepCold, hyEq, hnoHaltSpan, hhaltPhase⟩ := hbranch
        rw [hyEq, hcold1, runColdYields]
        dsimp only
        rw [runChordStitched_eq_cold ir blocks callee ms sys hmeter fuel cs2 hinv2]
        unfold packedColdStep at hstepCold
        dsimp only at hstepCold
        cases hst : stepPackedIr ir sys cs1.st with
        | cont st' =>
          rw [hst] at hstepCold
          injection hstepCold with hc2
          rw [← hc2]
          cases stepSyscallYield? ir cs1.st <;> rfl
        | contSpan extra st' sv =>
          rw [hst] at hstepCold
          cases extra with
          | zero =>
            dsimp only at hstepCold ⊢
            injection hstepCold with hc2
            rw [← hc2]
            cases stepSyscallYield? ir cs1.st <;> rfl
          | succ rem =>
            dsimp only at hstepCold ⊢
            injection hstepCold with hc2
            rw [← hc2]
            cases stepSyscallYield? ir cs1.st <;> rfl
        | halt c vm' =>
          have hph2 := hhaltPhase c vm' hst
          have hc2 : cs2.toColdState = .halted c vm' := by
            unfold ChordState.toColdState; rw [hph2]
          rw [hc2]
          have hr0 : runColdYields ir sys fuel (.halted c vm') = ([], .halt c vm') := by
            cases fuel <;> rfl
          rw [hr0]
          cases stepSyscallYield? ir cs1.st <;> rfl
        | haltSpan extra c vm' sv =>
          exact False.elim (hnoHaltSpan extra c vm' sv hst)

/-- **Exact Syscall-Yield & Outcome Soundness of Stitched Chord Metering (`chord_syscall_yieldObsEq_sound`):**
    Under `MeterOk`, stitched chord-to-cold execution agrees identically on all syscall invocations
    `(hash, vm)` (including bit-exact `vm.cu`, strictly separating pre-syscall `ExitCode.outOfCompute`
    from in-syscall `ExitCode.syscallAbort`) AND satisfies `YieldObsEq` and `OutcomeObsEq` against
    `packedSemantics.runFuel` for every `fuel` and every initial `cu` budget! -/
theorem chord_syscall_yieldObsEq_sound (ir : PackedIrProg) (blocks : Array MachBlock)
    (callee : Nat → Bool) (ms : Array MeterAt) (sys : SyscallHandler)
    (hmeter : MeterOk ir blocks callee ms) (fuel : Nat) (vm : VmState) :
    runChordStitchedFuel ir blocks ms sys fuel vm = runPackedYieldsFuel ir sys fuel vm ∧
    YieldObsEq (runChordStitchedFuel ir blocks ms sys fuel vm)
      (runPackedYieldsFuel ir sys fuel vm) ∧
    OutcomeObsEq (runChordStitchedFuel ir blocks ms sys fuel vm).2
      (packedSemantics.runFuel ir sys fuel vm) := by
  have heq : runChordStitchedFuel ir blocks ms sys fuel vm = runPackedYieldsFuel ir sys fuel vm := by
    unfold runChordStitchedFuel runPackedYieldsFuel
    rw [runChordStitched_eq_cold ir blocks callee ms sys hmeter fuel _
          (chordInit_inv ir blocks ms vm)]
    have hinitCold : (ChordState.init ir blocks ms vm).toColdState = .running { vm := vm } := by
      unfold ChordState.init
      dsimp only
      split <;> rfl
    rw [hinitCold, runColdYields_running_eq]
  refine ⟨heq, ⟨congrArg Prod.fst heq, ?_⟩, ?_⟩
  · rw [heq]; exact OutcomeObsEq.refl _
  · rw [heq, runPackedYieldsFuel_snd]; exact OutcomeObsEq.refl _

/-! ## 4. Target-Independent `Skew.compose` with `VerifiedTarget` (`X64Safe` & `Arm64Safe`) -/

/-- Native host machine computation category `Comp` over `StepN HM`. -/
def HostComp {MState : Type} (HM : HostMachine MState) : Comp where
  State := MState
  Run ms ms' := { k : Nat // StepN HM k ms ms' }
  stay ms := ⟨0, .zero ms⟩
  seq a b := ⟨a.1 + b.1, a.2.trans b.2⟩
  stay_seq _ := Subtype.ext (Nat.zero_add _)
  seq_stay _ := rfl
  assoc _ _ _ := Subtype.ext (Nat.add_assoc _ _ _)

/-- Native host instruction-step `Effect` on `HostComp HM`. -/
def hostStepsEffect {MState : Type} (HM : HostMachine MState) : Effect (HostComp HM) Nat :=
  ⟨0, (· + ·), Nat.zero_add, Nat.add_zero, fun r => r.1, fun _ _ => rfl⟩

/-- Extract `ColdState` from any state of `chordHandover.concrete` (`ChordState ⊕ ColdState`). -/
def stitchedToCold {ir : PackedIrProg} {blocks : Array MachBlock} {callee : Nat → Bool}
    {ms : Array MeterAt} {sys : SyscallHandler} {hmeter : MeterOk ir blocks callee ms} :
    (chordHandover ir blocks callee ms sys hmeter).concrete.State → ColdState
  | .inl cs => cs.toColdState
  | .inr cold => cold

/-- Upper `Skew` layer `U : Skew (runs (sbpfPhaseStep T.prog sys)) chordHandover.concrete`,
    bridging `Sbpf` bytecode execution to `SkewMeter`'s chord-stitched machine on `T.ir o`. -/
def sbpfToSkewMeterSkew (T : Text) (o : OptPreset) (callee : Nat → Bool) (sys : SyscallHandler) :
    let ir := T.ir o
    let plan := planFor ir
    let ms := checkedMeter ir plan.blocks callee
    let hmeter := canonicalPlan_checkedMeter_ok callee (T.wf o) (T.canon o)
    Skew (runs (KindHandoverStitch.sbpfPhaseStep T.prog sys))
      (chordHandover ir plan.blocks callee ms sys hmeter).concrete :=
  let ir := T.ir o
  let plan := planFor ir
  let ms := checkedMeter ir plan.blocks callee
  let hmeter := canonicalPlan_checkedMeter_ok callee (T.wf o) (T.canon o)
  let A := runs (KindHandoverStitch.sbpfPhaseStep T.prog sys)
  let M := (chordHandover ir plan.blocks callee ms sys hmeter).concrete
  { B := {
      State := A.State × M.State
      Run := fun x y => A.Run x.1 y.1 × M.Run x.2 y.2
      stay := fun x => (A.stay x.1, M.stay x.2)
      seq := fun a b => (A.seq a.1 b.1, M.seq a.2 b.2)
      stay_seq := fun a => Prod.ext (A.stay_seq a.1) (M.stay_seq a.2)
      seq_stay := fun a => Prod.ext (A.seq_stay a.1) (M.seq_stay a.2)
      assoc := fun a b c => Prod.ext (A.assoc a.1 b.1 c.1) (M.assoc a.2 b.2 c.2)
    }
    up := ⟨Prod.fst, Prod.fst, fun _ => rfl, fun _ _ => rfl⟩
    down := ⟨Prod.snd, Prod.snd, fun _ => rfl, fun _ _ => rfl⟩
    RealizePt := { vm : VmState // T.Starts vm }
    ObservePt := { p : (ExitCode × VmState) × M.State //
      ∃ vmIr, stitchedToCold p.2 = .halted p.1.1 vmIr ∧
        Trjitt.EndToEnd.VmExitObsEq p.1.1 vmIr p.1.2 }
    realizeAt := fun r => (.inl r.1, .inl (ChordState.init ir plan.blocks ms r.1))
    observeAt := fun ob => (.inr ob.1.1, ob.1.2) }

/-- Lower `Skew` layer `L : Skew chordHandover.concrete (HostComp (vt.hostMachine host))`,
    bridging `SkewMeter`'s chord-stitched machine to any `VerifiedTarget` native host machine. -/
def skewMeterToTargetSkew {Arch MState : Type}
    (vt : VerifiedTarget Arch MState packedSemantics)
    (T : Text) (o : OptPreset) (callee : Nat → Bool) {s : Arch}
    (hcode : vt.codeFits s (vt.compile s (T.ir o) (planFor (T.ir o))))
    {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    (host : vt.Host s (vt.compile s (T.ir o) (planFor (T.ir o))) (T.ir o).version (T.ir o).cfg sys) :
    let ir := T.ir o
    let plan := planFor ir
    let ms := checkedMeter ir plan.blocks callee
    let hmeter := canonicalPlan_checkedMeter_ok callee (T.wf o) (T.canon o)
    Skew (chordHandover ir plan.blocks callee ms sys hmeter).concrete
      (HostComp (vt.hostMachine host)) :=
  let ir := T.ir o
  let plan := planFor ir
  let ms := checkedMeter ir plan.blocks callee
  let hmeter := canonicalPlan_checkedMeter_ok callee (T.wf o) (T.canon o)
  let M := (chordHandover ir plan.blocks callee ms sys hmeter).concrete
  let C := HostComp (vt.hostMachine host)
  let sim := vt.compile_sim s ir plan sys host (T.wf o) (T.canon o) hsys hcode
  { B := {
      State := M.State × C.State
      Run := fun x y => M.Run x.1 y.1 × C.Run x.2 y.2
      stay := fun x => (M.stay x.1, C.stay x.2)
      seq := fun a b => (M.seq a.1 b.1, C.seq a.2 b.2)
      stay_seq := fun a => Prod.ext (M.stay_seq a.1) (C.stay_seq a.2)
      seq_stay := fun a => Prod.ext (M.seq_stay a.1) (C.seq_stay a.2)
      assoc := fun a b c => Prod.ext (M.assoc a.1 b.1 c.1) (C.assoc a.2 b.2 c.2)
    }
    up := ⟨Prod.fst, Prod.fst, fun _ => rfl, fun _ _ => rfl⟩
    down := ⟨Prod.snd, Prod.snd, fun _ => rfl, fun _ _ => rfl⟩
    RealizePt := { p : VmState × MState // T.Starts p.1 ∧ vt.adequacy.abiEntryRel host p.1 p.2 }
    ObservePt := { p : M.State × MState //
      ∃ code vmIr, stitchedToCold p.1 = .halted code vmIr ∧ sim.haltRel code vmIr p.2 }
    realizeAt := fun r => (.inl (ChordState.init ir plan.blocks ms r.1.1), r.1.2)
    observeAt := fun ob => ob.1 }

/-- **Composite 3-layer `Skew.compose` stack (`skewMeterTargetSkew`):**
    `Sbpf.runFuel` (`A`) `←` `SkewMeter` (`chordStitchedSkew`, `M`) `←` `VerifiedTarget` (`C`). -/
def skewMeterTargetSkew {Arch MState : Type}
    (vt : VerifiedTarget Arch MState packedSemantics)
    (T : Text) (o : OptPreset) (callee : Nat → Bool) {s : Arch}
    (hcode : vt.codeFits s (vt.compile s (T.ir o) (planFor (T.ir o))))
    {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    (host : vt.Host s (vt.compile s (T.ir o) (planFor (T.ir o))) (T.ir o).version (T.ir o).cfg sys) :
    Skew (runs (KindHandoverStitch.sbpfPhaseStep T.prog sys))
      (HostComp (vt.hostMachine host)) :=
  Skew.compose
    (sbpfToSkewMeterSkew T o callee sys)
    (skewMeterToTargetSkew vt T o callee hcode hsys host)
    (fun _ => True) (fun _ => True)

private theorem sbpfRunFuel_to_phaseIter (P : VerifiedProgram) (sys : SyscallHandler) :
    ∀ (fuel : Nat) (vm vmF : VmState) (code : ExitCode),
      Sbpf.runFuel P sys fuel vm = .halt code vmF →
      ¬ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) →
      ∃ k, 1 ≤ k ∧ k ≤ fuel + 1 ∧
        iter (KindHandoverStitch.sbpfPhaseStep P sys) k (.inl vm) = some (.inr (code, vmF))
  | 0, vm, vmF, code, hrun, hnot => by
    simp only [Sbpf.runFuel] at hrun
    injection hrun with hc hv; subst hc; subst hv
    have hle : vm.cu ≤ 0 := by
      by_cases h : vm.cu ≤ 0
      · exact h
      · exact False.elim (hnot ⟨rfl, h⟩)
    refine ⟨1, Nat.le_refl 1, Nat.le_refl 1, ?_⟩
    simp [iter, KindHandoverStitch.sbpfPhaseStep, stepInsn, hle]
  | n + 1, vm, vmF, code, hrun, hnot => by
    simp only [Sbpf.runFuel] at hrun
    cases hs : stepInsn P sys vm with
    | halt c st' =>
      rw [hs] at hrun
      injection hrun with hc hv; subst hc; subst hv
      refine ⟨1, Nat.le_refl 1, by omega, ?_⟩
      simp [iter, KindHandoverStitch.sbpfPhaseStep, hs]
    | cont st' =>
      rw [hs] at hrun
      obtain ⟨k, hk1, hk2, hiter⟩ := sbpfRunFuel_to_phaseIter P sys n st' vmF code hrun hnot
      refine ⟨k + 1, by omega, by omega, ?_⟩
      show ((KindHandoverStitch.sbpfPhaseStep P sys (.inl vm)).bind (iter (KindHandoverStitch.sbpfPhaseStep P sys) k)) =
        some (.inr (code, vmF))
      simp [KindHandoverStitch.sbpfPhaseStep, hs, hiter]

private theorem packedRunState_to_coldIter (ir : PackedIrProg) (sys : SyscallHandler) :
    ∀ (fuel : Nat) (st : PackedIrState) (code : ExitCode) (v : VmState),
      PackedIrStateValid st →
      packedSemantics.runState ir sys fuel st = .halt code v →
      ¬ (code = .outOfCompute ∧ ¬ v.cu ≤ 0) →
      ∃ k, 1 ≤ k ∧ k ≤ fuel + 1 ∧
        iter (packedColdStep ir sys) k (.running st) = some (.halted code v) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro st code v hv hrun hnot
    cases fuel with
    | zero =>
      simp only [PackedSemantics.runState] at hrun
      injection hrun with hc hveq; subst hc; subst hveq
      have hle : st.vm.cu ≤ 0 := by
        by_cases h : st.vm.cu ≤ 0
        · exact h
        · exact False.elim (hnot ⟨rfl, h⟩)
      refine ⟨1, Nat.le_refl 1, Nat.le_refl 1, ?_⟩
      simp [iter, packedColdStep, stepPackedIr_cu_le_zero ir sys st hle]
    | succ f =>
      rw [PackedSemantics.runState] at hrun
      dsimp only [packedSemantics] at hrun
      have hvStep := stepPackedIr_preserves_valid ir sys (st' := st) hv
      cases hs : stepPackedIr ir sys st with
      | halt c vm' =>
        rw [hs] at hrun
        injection hrun with hc hveq; subst hc; subst hveq
        refine ⟨1, Nat.le_refl 1, by omega, ?_⟩
        simp [iter, packedColdStep, hs]
      | cont st' =>
        rw [hs] at hrun
        have hv' := (stepPackedIr_preserves_valid ir sys hv).1 hs
        obtain ⟨k, hk1, hk2, hiter⟩ := ih f (Nat.lt_succ_self f) st' code v hv' hrun hnot
        refine ⟨k + 1, by omega, by omega, ?_⟩
        show ((packedColdStep ir sys (.running st)).bind (iter (packedColdStep ir sys) k)) =
          some (.halted code v)
        simp [packedColdStep, hs, hiter]
      | contSpan extra st' sv =>
        rw [hs] at hrun
        have ⟨hv', hshort⟩ := (stepPackedIr_preserves_valid ir sys hv).2.1 extra sv hs
        by_cases hle : extra ≤ f
        · simp only [hle, ↓reduceIte] at hrun
          obtain ⟨k, hk1, hk2, hiter⟩ := ih (f - extra) (by omega) st' code v hv' hrun hnot
          have hspanIter : ∀ (rem done : Nat),
              iter (packedColdStep ir sys) (rem + 1) (.inContSpan rem done st' sv) =
                some (.running st') := by
            intro rem
            induction rem with
            | zero => intro _; rfl
            | succ r ihr =>
              intro d
              show ((packedColdStep ir sys (.inContSpan (r + 1) d st' sv)).bind (iter (packedColdStep ir sys) (r + 1))) =
                some (.running st')
              simp only [packedColdStep, Option.bind_some]
              exact ihr (d + 1)
          cases extra with
          | zero =>
            refine ⟨k + 1, by omega, by omega, ?_⟩
            show ((packedColdStep ir sys (.running st)).bind (iter (packedColdStep ir sys) k)) =
              some (.halted code v)
            simp [packedColdStep, hs, hiter]
          | succ rem =>
            refine ⟨(rem + 2) + k, by omega, by omega, ?_⟩
            rw [iter_add]
            have hfirst : iter (packedColdStep ir sys) (rem + 2) (.running st) =
                some (.running st') := by
              show ((packedColdStep ir sys (.running st)).bind (iter (packedColdStep ir sys) (rem + 1))) =
                some (.running st')
              simp only [packedColdStep, hs, Option.bind_some]
              exact hspanIter rem 1
            rw [hfirst]; exact hiter
        · simp only [hle, ↓reduceIte] at hrun
          injection hrun with hc hveq; subst hc; subst hveq
          exact False.elim (hnot ⟨rfl, hshort (f + 1) (by omega) (by omega)⟩)
      | haltSpan extra c vm' sv =>
        rw [hs] at hrun
        have hshort := hvStep.2.2 extra c vm' sv hs
        by_cases hle : extra ≤ f
        · simp only [hle, ↓reduceIte] at hrun
          injection hrun with hc hveq; subst hc; subst hveq
          have hspanHalt : ∀ (rem done : Nat),
              iter (packedColdStep ir sys) (rem + 1) (.inHaltSpan rem done c vm' sv) =
                some (.halted c vm') := by
            intro rem
            induction rem with
            | zero => intro _; rfl
            | succ r ihr =>
              intro d
              show ((packedColdStep ir sys (.inHaltSpan (r + 1) d c vm' sv)).bind (iter (packedColdStep ir sys) (r + 1))) =
                some (.halted c vm')
              simp only [packedColdStep, Option.bind_some]
              exact ihr (d + 1)
          cases extra with
          | zero =>
            refine ⟨1, Nat.le_refl 1, by omega, ?_⟩
            simp [iter, packedColdStep, hs]
          | succ rem =>
            refine ⟨rem + 2, by omega, by omega, ?_⟩
            show ((packedColdStep ir sys (.running st)).bind (iter (packedColdStep ir sys) (rem + 1))) =
              some (.halted c vm')
            simp only [packedColdStep, hs, Option.bind_some]
            exact hspanHalt rem 1
        · simp only [hle, ↓reduceIte] at hrun
          injection hrun with hc hveq; subst hc; subst hveq
          exact False.elim (hnot ⟨rfl, hshort (f + 1) (by omega) (by omega)⟩)

/-- **The meter's own stitched run to a halt.** If the cold stepper halts from `vm`, the stitched machine has a run
    from its initial state to that halt whose fast part is the fast machine's own path: it starts with the fast machine's
    steps wherever `ChordState.init` enters it, and crosses only at the rest state that those steps reach. -/
theorem ownStitchedHaltRun (ir : PackedIrProg) (blocks : Array MachBlock)
    (callee : Nat → Bool) (ms : Array MeterAt) (sys : SyscallHandler)
    (hmeter : MeterOk ir blocks callee ms) (vm : VmState) {code : ExitCode} {v : VmState}
    {kCold : Nat}
    (hcold : iter (packedColdStep ir sys) kCold (.running { vm := vm }) = some (.halted code v)) :
    ∃ f : (chordHandover ir blocks callee ms sys hmeter).concrete.Run
        (.inl (ChordState.init ir blocks ms vm)) (.inr (.halted code v)),
      chordOwnTest ir blocks callee ms sys hmeter f := by
  obtain ⟨z, p, hown, hz, hpot, hrest, hstep, _, hit⟩ :=
    chord_own_run_to_halt (sys := sys) hmeter (3 * kCold + (ChordState.init ir blocks ms vm).phase.rank) kCold
      (ChordState.init ir blocks ms vm) (Nat.le_refl _) (chordInit_inv ir blocks ms vm)
      (by rw [chordInit_toColdState]; exact hcold)
  exact ⟨⟨⟨z, hz, hpot, hrest⟩, p, ⟨kCold - p.abstractSteps, hit⟩⟩, ⟨hown, hstep⟩, trivial, trivial⟩

/-- **Target-independent end-to-end composition of `SkewMeter` with any `VerifiedTarget` (`skewMeter_target_sound`):**
    Connects `Sbpf.runFuel` -> `SkewMeter` (`checkedMeter` + `chordStitchedSkew`) -> `vt.hostMachine`
    via `Skew.compose`, certifying `MeterOk`, `YieldObsEq` (exact pre-syscall `vm.cu` & OOC-vs-abort
    separation), an explicit composite `Skew.compose` `BothRun` bridge witness, and native `Reads`.
    The two projections carry the same middle run. It is the meter's own (`chordOwnTest`): the fast machine's steps from where
    `ChordState.init` enters it to the rest state it reaches, and the cold stepper from there. It is entered at a
    block head (`canonicalPlan_init_atHead`), so that run has at least one step of the fast machine.
    The image that the host runs is `vt.compile s ir plan`. It does not take `callee` or the chord meter, so the
    bridge ties it to the chord machine by the outcome and the yields of the IR, not charge by charge. -/
theorem skewMeter_target_sound {Arch MState : Type}
    (vt : VerifiedTarget Arch MState packedSemantics)
    (T : Text) (o : OptPreset) (callee : Nat → Bool) {s : Arch}
    (hcode : vt.codeFits s (vt.compile s (T.ir o) (planFor (T.ir o))))
    {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    (host : vt.Host s (vt.compile s (T.ir o) (planFor (T.ir o))) (T.ir o).version (T.ir o).cfg sys)
    {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {m : MState}
    (hvm : T.Starts vm) (hm : vt.adequacy.abiEntryRel host vm m)
    (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    let ir := T.ir o
    let plan := planFor ir
    let ms := checkedMeter ir plan.blocks callee
    let S := skewMeterTargetSkew vt T o callee hcode hsys host
    MeterOk ir plan.blocks callee ms ∧
    (∃ vmIr,
      (runChordStitchedFuel ir plan.blocks ms sys fuel vm).2 = .halt code vmIr ∧
      YieldObsEq (runChordStitchedFuel ir plan.blocks ms sys fuel vm)
        (runPackedYieldsFuel ir sys fuel vm) ∧
      Trjitt.EndToEnd.VmExitObsEq code vmIr vmF) ∧
    ((∃ (r0 : S.RealizePt) (oF : S.ObservePt)
        (g : S.B.Run (S.realizeAt r0) (S.observeAt oF))
        (kHost : Nat) (m' : MState),
        StepN (vt.hostMachine host) kHost m m' ∧
        S.up.at_ (S.realizeAt r0) = .inl vm ∧
        S.up.at_ (S.observeAt oF) = .inr (code, vmF) ∧
        S.down.at_ (S.realizeAt r0) = m ∧
        S.down.at_ (S.observeAt oF) = m' ∧
        1 ≤ kHost ∧
        (S.down.run g).1 = kHost ∧
        chordOwnTest ir plan.blocks callee ms sys (canonicalPlan_checkedMeter_ok callee (T.wf o) (T.canon o))
          ((skewMeterToTargetSkew vt T o callee hcode hsys host).up.run g.l) ∧
        HEq g.u.2 g.l.1 ∧
        (∃ j, (ChordState.init ir plan.blocks ms vm).phase = .atHead j) ∧
        vt.adequacy.atCleanReturn s m' ∧
        Reads (vt.adequacy.readExitCode s m') (vt.adequacy.readRemCu s m')
          (vt.adequacy.readHaltPc s m') (vt.adequacy.readRetR0 s m') code vmF) ∨
     (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0)) := by
  let ir := T.ir o
  let plan := planFor ir
  let ms := checkedMeter ir plan.blocks callee
  have hmeter : MeterOk ir plan.blocks callee ms :=
    canonicalPlan_checkedMeter_ok callee (T.wf o) (T.canon o)
  obtain ⟨v, hv, obs⟩ := T.runs o hsys hvm hrun
  have hchord := chord_syscall_yieldObsEq_sound ir plan.blocks callee ms sys hmeter fuel vm
  have hchordOut : (runChordStitchedFuel ir plan.blocks ms sys fuel vm).2 = .halt code v := by
    rw [hchord.1, runPackedYieldsFuel_snd, hv]
  refine ⟨hmeter, ⟨v, hchordOut, hchord.2.1, obs⟩, ?_⟩
  have hentry := vt.adequacy.sim_accepts_abi_entry s ir plan sys host
    (T.wf o) (T.canon o) hsys hcode vm m (T.entry_state o hvm) hm
  rcases verifiedTarget_whole_run s ir plan sys host
      (T.wf o) (T.canon o) hsys hcode fuel vm m hentry hv with
    ⟨kHost, m', hk1, hStepN, hhalt⟩ | ⟨hc, hn⟩
  · by_cases htrunc : code = .outOfCompute ∧ ¬ vmF.cu ≤ 0
    · exact .inr htrunc
    · have hnotV : ¬ (code = .outOfCompute ∧ ¬ v.cu ≤ 0) := by
        intro ⟨hc, hnv⟩
        exact htrunc ⟨hc, by rw [← obs.2.1]; exact hnv⟩
      obtain ⟨kSbpf, _, _, hSbpfIter⟩ :=
        sbpfRunFuel_to_phaseIter T.prog sys fuel vm vmF code hrun htrunc
      obtain ⟨kCold, _, _, hColdIter⟩ :=
        packedRunState_to_coldIter ir sys fuel { vm := vm } code v
          (packedIrStateValid_init vm) hv hnotV
      obtain ⟨fM, hown⟩ := ownStitchedHaltRun ir plan.blocks callee ms sys hmeter vm hColdIter
      let U := sbpfToSkewMeterSkew T o callee sys
      let L := skewMeterToTargetSkew vt T o callee hcode hsys host
      let M := (chordHandover ir plan.blocks callee ms sys hmeter).concrete
      let S := skewMeterTargetSkew vt T o callee hcode hsys host
      let ru : U.RealizePt := ⟨vm, hvm⟩
      let rl : L.RealizePt := ⟨(vm, m), hvm, hm⟩
      let r0 : S.RealizePt := ⟨rl, ru, ⟨M.stay _, trivial⟩⟩
      let ou : U.ObservePt := ⟨((code, vmF), .inr (.halted code v)), v, rfl, obs⟩
      let ol : L.ObservePt := ⟨(.inr (.halted code v), m'), code, v, rfl, hhalt⟩
      let oF : S.ObservePt := ⟨ol, ou, ⟨M.stay (.inr (.halted code v)), trivial⟩⟩
      let gu : U.B.Run (U.realizeAt ru) (U.observeAt ou) := (⟨kSbpf, hSbpfIter⟩, fM)
      let gl : L.B.Run (L.realizeAt rl) (L.observeAt ol) := (fM, ⟨kHost, hStepN⟩)
      have hcellEq : M.seq (M.seq (M.stay _) (L.up.run gl)) (M.stay (.inr (.halted code v))) = U.down.run gu := by
        change M.seq (M.seq (M.stay _) fM) (M.stay (.inr (.halted code v))) = fM
        rw [M.stay_seq, M.seq_stay]
      obtain ⟨cell⟩ := (Skew.cell_out (M := M) (M.stay _) (M.stay (.inr (.halted code v))) (U.down.run gu) (L.up.run gl)).mpr hcellEq
      let g : S.B.Run (S.realizeAt r0) (S.observeAt oF) := ⟨gu, gl, cell⟩
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ :=
        vt.adequacy.sim_observes_halt s ir plan sys host
          (T.wf o) (T.canon o) hsys hcode code v m' hhalt
      exact .inl ⟨r0, oF, g, kHost, m', hStepN, rfl, rfl, rfl, rfl, hk1, rfl, hown,
        heq_of_eq (rfl : fM = fM),
        canonicalPlan_init_atHead callee (T.wf o) (T.canon o) hsys.pcWf (T.entry_state o hvm), r1,
        Reads.of_obs ⟨r2, r3, r4, r5, r6⟩ obs⟩
  · exact .inr ⟨hc, by rw [← obs.2.1]; exact hn⟩

/-- **x86-64 (`X64Safe.target`) specialization of `skewMeter_target_sound` (`skewMeter_x64_sound`).** -/
theorem skewMeter_x64_sound (T : Text) (o : OptPreset) (callee : Nat → Bool)
    {s : X64AdequacyBundle.Site}
    (hcode : X64Safe.target.codeFits s (X64Safe.target.compile s (T.ir o) (planFor (T.ir o))))
    {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    (host : X64Safe.target.Host s (X64Safe.target.compile s (T.ir o) (planFor (T.ir o)))
      (T.ir o).version (T.ir o).cfg sys)
    {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {m : X64AdequacyBundle.HostedState}
    (hvm : T.Starts vm) (hm : X64Safe.target.adequacy.abiEntryRel host vm m)
    (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    let ir := T.ir o
    let plan := planFor ir
    let ms := checkedMeter ir plan.blocks callee
    let S := skewMeterTargetSkew X64Safe.target T o callee hcode hsys host
    MeterOk ir plan.blocks callee ms ∧
    (∃ vmIr,
      (runChordStitchedFuel ir plan.blocks ms sys fuel vm).2 = .halt code vmIr ∧
      YieldObsEq (runChordStitchedFuel ir plan.blocks ms sys fuel vm)
        (runPackedYieldsFuel ir sys fuel vm) ∧
      Trjitt.EndToEnd.VmExitObsEq code vmIr vmF) ∧
    ((∃ (r0 : S.RealizePt) (oF : S.ObservePt)
        (g : S.B.Run (S.realizeAt r0) (S.observeAt oF))
        (kHost : Nat) (m' : X64AdequacyBundle.HostedState),
        StepN (X64Safe.target.hostMachine host) kHost m m' ∧
        S.up.at_ (S.realizeAt r0) = .inl vm ∧
        S.up.at_ (S.observeAt oF) = .inr (code, vmF) ∧
        S.down.at_ (S.realizeAt r0) = m ∧
        S.down.at_ (S.observeAt oF) = m' ∧
        1 ≤ kHost ∧
        (S.down.run g).1 = kHost ∧
        chordOwnTest ir plan.blocks callee ms sys (canonicalPlan_checkedMeter_ok callee (T.wf o) (T.canon o))
          ((skewMeterToTargetSkew X64Safe.target T o callee hcode hsys host).up.run g.l) ∧
        HEq g.u.2 g.l.1 ∧
        (∃ j, (ChordState.init ir plan.blocks ms vm).phase = .atHead j) ∧
        X64Adequacy.atCleanReturn s.abi m'.1.1 ∧
        Reads (X64Adequacy.readExitCode s.abi m'.1.1) (X64Adequacy.readRemCu s.abi m'.1.1)
          (X64Adequacy.readHaltPc s.abi m'.1.1) (X64Adequacy.readRetR0 s.abi m'.1.1) code vmF) ∨
     (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0)) :=
  skewMeter_target_sound X64Safe.target T o callee hcode hsys host hvm hm hrun

/-- **ARM64 (`Arm64Safe.target`) specialization of `skewMeter_target_sound` (`skewMeter_arm64_sound`).** -/
theorem skewMeter_arm64_sound (T : Text) (o : OptPreset) (callee : Nat → Bool)
    {s : Arm64AdequacyBundle.Arm64Site}
    (hcode : Arm64Safe.target.codeFits s (Arm64Safe.target.compile s (T.ir o) (planFor (T.ir o))))
    {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    (host : Arm64Safe.target.Host s (Arm64Safe.target.compile s (T.ir o) (planFor (T.ir o)))
      (T.ir o).version (T.ir o).cfg sys)
    {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {m : Arm64AdequacyBundle.ArmHostedState}
    (hvm : T.Starts vm) (hm : Arm64Safe.target.adequacy.abiEntryRel host vm m)
    (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    let ir := T.ir o
    let plan := planFor ir
    let ms := checkedMeter ir plan.blocks callee
    let S := skewMeterTargetSkew Arm64Safe.target T o callee hcode hsys host
    MeterOk ir plan.blocks callee ms ∧
    (∃ vmIr,
      (runChordStitchedFuel ir plan.blocks ms sys fuel vm).2 = .halt code vmIr ∧
      YieldObsEq (runChordStitchedFuel ir plan.blocks ms sys fuel vm)
        (runPackedYieldsFuel ir sys fuel vm) ∧
      Trjitt.EndToEnd.VmExitObsEq code vmIr vmF) ∧
    ((∃ (r0 : S.RealizePt) (oF : S.ObservePt)
        (g : S.B.Run (S.realizeAt r0) (S.observeAt oF))
        (kHost : Nat) (m' : Arm64AdequacyBundle.ArmHostedState),
        StepN (Arm64Safe.target.hostMachine host) kHost m m' ∧
        S.up.at_ (S.realizeAt r0) = .inl vm ∧
        S.up.at_ (S.observeAt oF) = .inr (code, vmF) ∧
        S.down.at_ (S.realizeAt r0) = m ∧
        S.down.at_ (S.observeAt oF) = m' ∧
        1 ≤ kHost ∧
        (S.down.run g).1 = kHost ∧
        chordOwnTest ir plan.blocks callee ms sys (canonicalPlan_checkedMeter_ok callee (T.wf o) (T.canon o))
          ((skewMeterToTargetSkew Arm64Safe.target T o callee hcode hsys host).up.run g.l) ∧
        HEq g.u.2 g.l.1 ∧
        (∃ j, (ChordState.init ir plan.blocks ms vm).phase = .atHead j) ∧
        Arm64AdequacyBundle.atCleanReturn s m' ∧
        Reads (Arm64AdequacyBundle.readExitCode s m') (Arm64AdequacyBundle.readRemCu s m')
          (Arm64AdequacyBundle.readHaltPc s m') (Arm64AdequacyBundle.readRetR0 s m') code vmF) ∨
     (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0)) :=
  skewMeter_target_sound Arm64Safe.target T o callee hcode hsys host hvm hm hrun

/-! ## 5. Concrete Non-Vacuous Loop + Diamond + Syscall + Exit Witness Program -/

/-- Helper to populate an array of `IrOpView`s into a flat `PackedIrProg` via structural recursion. -/
private def writeWitnessSlots (ops : Array IrOpView) : Nat → PackedIrProg → PackedIrProg
  | 0, p => p
  | i + 1, p =>
    let p' := writeWitnessSlots ops i p
    p'.setSlot i ops[i]!

private def setWitnessLeaders : List Nat → BitSet → BitSet
  | [], bs => bs
  | l :: ls, bs => setWitnessLeaders ls (bs.set l)

/-- 10-slot concrete witness program featuring:
    - `B0` (`pc 0..1`, `cost = 1`): entry `r0 := 0`
    - `B1` (`pc 1..2`, `cost = 1`): loop header `if r1 != 0 goto B3 (pc 5) else B2 (pc 2)`
    - `B2` (`pc 2..5`, `cost = 3`): heavy diamond branch (`r0 += 10; r0 += 20; goto B4 (pc 6)`) — **spanning-tree edge (`charge = 0, test = false`)**
    - `B3` (`pc 5..6`, `cost = 1`): light diamond branch (`r0 += 5`) — **chord refund edge (`charge = -2, test = false`)**
    - `B4` (`pc 6..8`, `cost = 2`): loop latch (`r2 -= 1; if r2 != 0 goto B1 (pc 1) else B5 (pc 8)`) — **spanning-tree edge (`charge = 0, test = false`)**
    - `B5` (`pc 8..9`, `cost = 1`): `.callSyscall 7` — **`behind = 0` (`pot = 0`)**
    - `B6` (`pc 9..10`, `cost = 1`): `.exit` — **`behind = 0` (`pot = 0`)** -/
def witnessOps : Array IrOpView := #[
  .alu64Imm .mov 0 0,
  .jcc64Imm .ne 1 3 0,
  .alu64Imm .add 0 10,
  .alu64Imm .add 0 20,
  .ja 1,
  .alu64Imm .add 0 5,
  .alu64Imm .add 2 (-1),
  .jcc64Imm .ne 2 (-7) 0,
  .callSyscall 7,
  .exit
]

def witnessIr : PackedIrProg :=
  let base : PackedIrProg := {
    version  := .v2
    cfg      := {}
    entryPc  := 0
    numSlots := 10
    slots    := zeroByteArray (16 * 10)
    leaders  := setWitnessLeaders [0, 1, 2, 5, 6, 8, 9] (BitSet.empty 10)
    rawText  := zeroByteArray (8 * 10)
  }
  writeWitnessSlots witnessOps witnessOps.size base

private def mkWitnessBlock (bid sp ep cu : UInt32) : MachBlock :=
  { blockId := bid, startPc := sp, endPc := ep, blockMaxCu := cu,
    liveIn := 0x07FF, liveOut := 0x07FF, slices := #[] }

def witnessBlocks : Array MachBlock := #[
  mkWitnessBlock 0 0 1 1,
  mkWitnessBlock 1 1 2 1,
  mkWitnessBlock 2 2 5 3,
  mkWitnessBlock 3 5 6 1,
  mkWitnessBlock 4 6 8 2,
  mkWitnessBlock 5 8 9 1,
  mkWitnessBlock 6 9 10 1
]

def witnessMeter : Array MeterAt :=
  checkedMeter witnessIr witnessBlocks (fun _ => false)

def witnessVm (r1 r2 : UInt64) (cu : Int64) : VmState :=
  { regs := #[0, r1, r2, 0, 0, 0, 0, 0, 0, 0, 0x200001000]
    pc := 0
    cu := cu
    frames := #[]
    mem := canonicalEmptyGuestMem .v2 }

def witnessPassSys : SyscallHandler :=
  fun _ st => .cont st

def witnessAbortSys : SyscallHandler :=
  fun _ st => .halt .syscallAbort st

private def outcomeExit : StepOutcome → Option ExitCode
  | .halt c _ => some c
  | .cont _ => none

private def outcomeVm : StepOutcome → VmState
  | .halt _ vm | .cont vm => vm

private theorem halt_exists_of_outcomeExit {o : StepOutcome} {c : ExitCode} {P : VmState → Prop}
    (hc : outcomeExit o = some c) (hp : P (outcomeVm o)) :
    ∃ vmF, o = .halt c vmF ∧ P vmF := by
  cases o with
  | cont _ => cases hc
  | halt c' vmF => injection hc with heq; subst heq; exact ⟨vmF, rfl, hp⟩

set_option maxRecDepth 8192 in
/-- **Non-vacuous concrete witness verification (`witness_skewMeter_sound`):**
    1. `checkMeter` accepts `planMeter` directly on `witnessIr` / `witnessBlocks`, and `MeterOk` holds;
    2. Spanning-tree blocks `B2` (`pc 2..5`) and `B4` (`pc 6..8`) receive `charge = 0` and `test = false`,
       while chord block `B3` (`pc 5..6`) receives `charge = -2` and `test = false`;
    3. `.callSyscall 7` (`B5`) and `.exit` (`B6`) both enforce `behind = 0` (`pot = 0`);
    4. Full `YieldObsEq` holds for every `sys`, `fuel`, and `vm`, and concrete executions demonstrate:
       - 2-iteration hot loop + syscall + `.ok` exit with exact pre-syscall `cu = 6` and final `r0 = 60, cu = 5`;
       - mid-loop chord-to-cold handover halting `ExitCode.outOfCompute` at exact `pc = 4, cu = 0`;
       - consensus separation between `cu = 5` (`ExitCode.outOfCompute` before `.callSyscall 7`, `0` syscalls)
         and `cu = 6` (`ExitCode.syscallAbort` inside `witnessAbortSys`, `1` syscall with `cu = 0`). -/
theorem witness_skewMeter_sound :
    checkMeter witnessIr witnessBlocks (fun _ => false)
      (planMeter witnessIr witnessBlocks (fun _ => false)) = true ∧
    MeterOk witnessIr witnessBlocks (fun _ => false) witnessMeter ∧
    -- Spanning-tree edges run free (`charge = 0, test = false`), chord refunds `-2`:
    witnessMeter[2]!.phi = -5 ∧ witnessMeter[2]!.charge = 0 ∧ witnessMeter[2]!.test = false ∧
    witnessMeter[3]!.phi = -5 ∧ witnessMeter[3]!.charge = -2 ∧ witnessMeter[3]!.test = false ∧
    witnessMeter[4]!.phi = -2 ∧ witnessMeter[4]!.charge = 0 ∧ witnessMeter[4]!.test = false ∧
    -- Exact `behind = 0` (`pot = 0`) at `.callSyscall` (`B5`) and `.exit` (`B6`):
    witnessMeter[5]!.behind witnessBlocks[5]!.blockMaxCu.toNat = 0 ∧
    witnessMeter[6]!.behind witnessBlocks[6]!.blockMaxCu.toNat = 0 ∧
    -- Universal `YieldObsEq` on `witnessIr`:
    (∀ (sys : SyscallHandler) (fuel : Nat) (vm : VmState),
      YieldObsEq (runChordStitchedFuel witnessIr witnessBlocks witnessMeter sys fuel vm)
        (runPackedYieldsFuel witnessIr sys fuel vm)) ∧
    -- Concrete execution 1: 2 fast loop iterations + `.callSyscall 7` (`cu = 6`) + `.exit` (`r0 = 60, cu = 5`):
    (let r := runChordStitchedFuel witnessIr witnessBlocks witnessMeter witnessPassSys 30 (witnessVm 0 2 20)
     r.1.length = 1 ∧ (r.1.head!.2).cu = 6 ∧
     ∃ vmF, r.2 = .halt .ok vmF ∧ vmF.getReg 0 = 60 ∧ vmF.cu = 5) ∧
    -- Concrete execution 2: mid-loop chord test (`3 < 6`) hands over to `packedColdStep` -> `.outOfCompute` at `pc = 4`:
    (let r := runChordStitchedFuel witnessIr witnessBlocks witnessMeter witnessPassSys 30 (witnessVm 0 2 10)
     r.1 = [] ∧ ∃ vmF, r.2 = .halt .outOfCompute vmF ∧ vmF.pc = 4 ∧ vmF.cu = 0) ∧
    -- Concrete execution 3: `cu = 5` halts `.outOfCompute` before `.callSyscall` (`0` syscalls),
    -- whereas `cu = 6` invokes `witnessAbortSys` with `cu = 0` and halts `.syscallAbort`!
    ((runChordStitchedFuel witnessIr witnessBlocks witnessMeter witnessAbortSys 30 (witnessVm 1 1 5)).1 = [] ∧
     (∃ vmF, (runChordStitchedFuel witnessIr witnessBlocks witnessMeter witnessAbortSys 30 (witnessVm 1 1 5)).2 =
       .halt .outOfCompute vmF ∧ vmF.pc = 8 ∧ vmF.cu = 0) ∧
     (runChordStitchedFuel witnessIr witnessBlocks witnessMeter witnessAbortSys 30 (witnessVm 1 1 6)).1.length = 1 ∧
     ((runChordStitchedFuel witnessIr witnessBlocks witnessMeter witnessAbortSys 30 (witnessVm 1 1 6)).1.head!.2).cu = 0 ∧
     (∃ vmF, (runChordStitchedFuel witnessIr witnessBlocks witnessMeter witnessAbortSys 30 (witnessVm 1 1 6)).2 =
       .halt .syscallAbort vmF ∧ vmF.pc = 8)) := by
  have hchk : checkMeter witnessIr witnessBlocks (fun _ => false)
      (planMeter witnessIr witnessBlocks (fun _ => false)) = true := by decide
  have hmok : MeterOk witnessIr witnessBlocks (fun _ => false) witnessMeter := by
    unfold witnessMeter checkedMeter
    simp only [hchk, ↓reduceIte]
    exact checkMeter_ok _ _ _ _ hchk
  refine ⟨hchk, hmok,
    by decide, by decide, by decide,
    by decide, by decide, by decide,
    by decide, by decide, by decide,
    by decide, by decide,
    fun sys fuel vm => (chord_syscall_yieldObsEq_sound witnessIr witnessBlocks (fun _ => false)
      witnessMeter sys hmok fuel vm).2.1,
    ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, halt_exists_of_outcomeExit (by decide) ⟨by decide, by decide⟩⟩
  · refine ⟨by decide, halt_exists_of_outcomeExit (by decide) ⟨by decide, by decide⟩⟩
  · refine ⟨by decide, halt_exists_of_outcomeExit (by decide) ⟨by decide, by decide⟩,
      by decide, by decide, halt_exists_of_outcomeExit (by decide) (by decide)⟩

#trjitt_verify_axioms minCuOf_pos
#trjitt_verify_axioms minCuOf_le_maxCu
#trjitt_verify_axioms scanBlock_sure_pos
#trjitt_verify_axioms plainMeter_ok
#trjitt_verify_axioms checkMeter_ok
#trjitt_verify_axioms checkedMeter_sound
#trjitt_verify_axioms BlockMeterOk.host_behind_zero
#trjitt_verify_axioms BlockMeterOk.call_behind_zero
#trjitt_verify_axioms BlockMeterOk.callx_behind_zero
#trjitt_verify_axioms BlockMeterOk.exit_behind_zero
#trjitt_verify_axioms canonicalPlan_checkedMeter_ok
#trjitt_verify_axioms chordInit_enters_fast_head
#trjitt_verify_axioms stepChordInBlock_spec
#trjitt_verify_axioms chordFastStep_preserves_inv
#trjitt_verify_axioms chord_stitch_splitInterprets
#trjitt_verify_axioms chord_stitch_observesWithin
#trjitt_verify_axioms chord_stitchToBase_observesWithin
#trjitt_verify_axioms chordRest_cu
/-- An optional entry flush cannot witness a scheduled run, for any
target, meter plan or budget. A handover chosen by the machine itself
is a `.step` and remains admissible. -/
theorem entry_flush_not_scheduled {ir : PackedIrProg} {blocks : Array MachBlock}
    {ms : Array MeterAt} {sys : SyscallHandler} {x z : ChordState}
    (ok : match x.phase with | .inSpan .. | .halted .. => False | _ => True)
    (tail : ChordPath ir blocks ms sys x.flushToHandover z) :
    ¬ (ChordPath.cons (.flush ok) tail).Own := fun h => h.1

namespace ChargeExample

private def vm := { witnessVm 0 0 5 with pc := 8 }
private def bs := #[mkWitnessBlock 0 8 9 1]
private def ms := plainMeter witnessIr bs
private def x := ChordState.init witnessIr bs ms vm
private def tick := chordFastStep witnessIr bs ms witnessPassSys
private def y := (tick x).getD x
private def z := (tick y).getD y
private def cold := packedColdStep witnessIr witnessPassSys z.toColdState
private def haltOk : Option ColdState → Bool
  | some (.halted .ok _) => true
  | _ => false
private def finalVm : Option ColdState → VmState
  | some (.halted _ v) => v
  | _ => default
private def crossed : ChordPhase → Bool
  | .handover => true
  | _ => false

private theorem tick_eq {a : Option ChordState} {b} (h : a.isSome = true) :
    a = some (a.getD b) := by cases a <;> first | rfl | cases h

private theorem halt_eq {a : Option ColdState} (h : haltOk a = true) :
    a = some (.halted .ok (finalVm a)) := by
  unfold haltOk at h
  split at h
  · rfl
  · cases h

private theorem crossed_eq {p} (h : crossed p = true) : p = .handover := by
  cases p <;> first | rfl | cases h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- After charging the syscall block the machine is inside it. An empty
    extension cannot return to an observation point. -/
theorem charged_flush :
    tick x = some y ∧ y.pot = -1 ∧
    ∃ (o : { t : ChordState // ChordInv bs ms t ∧ t.pot = 0 ∧ t.IsRest })
      (k : ChordPath witnessIr bs ms witnessPassSys y o.1), 0 < k.cost ∧ k.cost ≤ 255 := by
  have hm : MeterOk witnessIr bs (fun _ => false) ms :=
    plainMeter_ok _ _ _ (by
      intro i hi
      change i < 1 at hi
      have : i = 0 := by omega
      subst i
      exact Nat.zero_lt_succ 0)
  have e : tick x = some y := tick_eq (b := x) (by decide +kernel)
  have pot : y.pot = -1 := by decide +kernel
  have path : ChordPath witnessIr bs ms witnessPassSys x y := .cons (.step e) (.stay _)
  have inv : ChordInv bs ms y := path.preserves_inv hm (chordInit_inv witnessIr bs ms vm)
  obtain ⟨⟨t, ht, hz, hr⟩, k, hk⟩ := chord_flush_255 witnessIr bs ms witnessPassSys inv
  refine ⟨e, pot, ⟨t, ht, hz, hr⟩, k, ?_, hk⟩
  have pos : ∀ {u v} (p : ChordPath witnessIr bs ms witnessPassSys u v),
      u.pot ≠ v.pot → 0 < p.cost := by
    intro u v p ne
    cases p with
    | stay => exact False.elim (ne rfl)
    | cons => simp only [ChordPath.cost]; omega
  exact pos k (by rw [pot, hz]; decide)

#trjitt_verify_axioms charged_flush
#trjitt_verify_axioms chord_flush_255

end ChargeExample
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
open ChargeExample in
/-- The one-block fast image charges one unit at the syscall header.
Returning to pc 9 leaves the image and the cold exit debits another unit. -/
theorem charged_then_cold :
    ∃ (hm : MeterOk witnessIr bs (fun _ => false) ms)
      (c : (chordHandover witnessIr bs (fun _ => false) ms witnessPassSys hm).Cross)
      (p : ChordPath witnessIr bs ms witnessPassSys x c.1)
      (v : VmState),
      c.1.phase = .handover ∧ p.Own ∧ p.abstractSteps = 1 ∧ p.debits = [1, 0] ∧
      iter (packedColdStep witnessIr witnessPassSys) 1 c.1.toColdState = some (.halted .ok v) ∧
      coldDebits witnessIr witnessPassSys 1 c.1.toColdState = [1] ∧
      v.cu = 3 ∧ p.debits.sum + (coldDebits witnessIr witnessPassSys 1 c.1.toColdState).sum =
        vm.cu.toInt - v.cu.toInt := by
  have hm : MeterOk witnessIr bs (fun _ => false) ms :=
    plainMeter_ok _ _ _ (by
      intro i hi
      change i < 1 at hi
      have : i = 0 := by omega
      subst i
      exact Nat.zero_lt_succ 0)
  have e₁ : tick x = some y := tick_eq (b := x) (by decide +kernel)
  have e₂ : tick y = some z := tick_eq (b := y) (by decide +kernel)
  let p : ChordPath witnessIr bs ms witnessPassSys x z :=
    .cons (.step e₁) (.cons (.step e₂) (.stay _))
  have inv := ChordPath.preserves_inv hm (chordInit_inv witnessIr bs ms vm) p
  have rest : z.phase = .handover := crossed_eq (by decide +kernel)
  have hpot : z.pot = 0 := by decide +kernel
  have fast : p.debits = [1, 0] := by
    change [x.meterCu - y.meterCu, y.meterCu - z.meterCu] = [1, 0]
    decide +kernel
  have slow : coldDebits witnessIr witnessPassSys 1 z.toColdState = [1] := by decide +kernel
  have ret : cold = some (.halted .ok (finalVm cold)) := halt_eq (by decide +kernel)
  have hc : (finalVm cold).cu = 3 := by decide +kernel
  have ticks : p.abstractSteps = 1 := by
    change chordStepAbstractTicks witnessIr bs ms witnessPassSys x +
      (chordStepAbstractTicks witnessIr bs ms witnessPassSys y + 0) = 1
    decide +kernel
  refine ⟨hm, ⟨z, inv, hpot, .inl rest⟩, p, finalVm cold, rest, ⟨trivial, trivial, trivial⟩, ticks, fast, ?_, slow, hc, ?_⟩
  · change iter (packedColdStep witnessIr witnessPassSys) 1 z.toColdState = _
    rw [iter, show packedColdStep witnessIr witnessPassSys z.toColdState = _ from ret]
    rfl
  · change p.debits.sum + (coldDebits witnessIr witnessPassSys 1 z.toColdState).sum = _
    rw [fast, slow, hc]
    decide

#trjitt_verify_axioms entry_flush_not_scheduled
#trjitt_verify_axioms charged_then_cold
#trjitt_verify_axioms chord_stitch_effect_conservation_sound
#trjitt_verify_axioms chordFastStep_silent_rank
#trjitt_verify_axioms canonicalPlan_init_atHead
#trjitt_verify_axioms chord_own_run_to_halt
#trjitt_verify_axioms ownStitchedHaltRun
#trjitt_verify_axioms chord_syscall_yieldObsEq_sound
#trjitt_verify_axioms skewMeter_target_sound
#trjitt_verify_axioms skewMeter_x64_sound
#trjitt_verify_axioms skewMeter_arm64_sound
#trjitt_verify_axioms witness_skewMeter_sound

end Trjitt.Ir.SkewMeter


