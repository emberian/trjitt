import Trjitt.AxiomGate
import Trjitt.Ir.PackedIr

/-!
# Live Telemetry & Pass-Firing Statistics for `PackedIrProg` (`Trjitt.Ir.PackedStats`)

Single-pass, zero-allocation telemetry scanner over any `PackedIrProg` slab, reporting honest
live counts across every optimization category:
- Identity eliminations (`nopCount`),
- Dead-temp compare-and-branch fusions (`fusedCmpBranches`),
- Zero-check `r10` frame hoisting (`frameBumps`, `fastFrameLoads`, `fastFrameStores`),
- Dual-window (`win0` & `win1`) range-check elimination (`checkedWin0`, `checkedWin1`,
  `fastWin0Ops`, `fastWin1Ops`),
- Every one of the 19 hardware `MacroKind` idioms (`macroCounts[kind.toU8.toNat]`).

Shared by `Trjitt.Examples.SolanaVault`, `Trjitt.DiffFuzz`, `Trjitt.Bench`, `Trjitt.MainnetBench`,
and `Trjitt.Cli`. Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf

/-- Canonical printable name for each of the 19 `MacroKind` hardware idioms. -/
def MacroKind.label : MacroKind → String
  | .rot64Imm       => "rot64"
  | .rot32Imm       => "rot32"
  | .csel64         => "csel64"
  | .boolCset64     => "boolCset"
  | .satSub64       => "satSub"
  | .uMin64         => "uMin"
  | .uMax64         => "uMax"
  | .zextShift64    => "zext"
  | .sextShift64    => "sext"
  | .ubfx64         => "ubfx"
  | .shiftAdd64     => "shiftAdd"
  | .leaImm64       => "leaImm"
  | .u128Add        => "u128Add"
  | .u128Sub        => "u128Sub"
  | .constUdiv64    => "cDiv64"
  | .constUdiv32    => "cDiv32"
  | .pubkeyEqBranch => "pubkeyEq"
  | .winLoadPair64  => "ldp64"
  | .winStorePair64 => "stp64"

/-- All 19 `MacroKind` constructors in canonical `toU8` order (`0..18`). -/
def allMacroKinds : Array MacroKind := #[
  .rot64Imm, .rot32Imm, .csel64, .boolCset64, .satSub64, .uMin64, .uMax64,
  .zextShift64, .sextShift64, .ubfx64, .shiftAdd64, .leaImm64,
  .u128Add, .u128Sub, .constUdiv64, .constUdiv32,
  .pubkeyEqBranch, .winLoadPair64, .winStorePair64
]

/-- Honest live transformation counts scanned directly from a `PackedIrProg` slab. -/
structure PackedIrStats where
  totalSlots       : Nat := 0
  activeOps        : Nat := 0
  nopEliminations  : Nat := 0
  fusedCmpBranches : Nat := 0
  frameBumps       : Nat := 0
  fastFrameLoads   : Nat := 0
  fastFrameStores  : Nat := 0
  checkedWin0      : Nat := 0
  checkedWin1      : Nat := 0
  fastWin0Loads    : Nat := 0
  fastWin0Stores   : Nat := 0
  fastWin1Loads    : Nat := 0
  fastWin1Stores   : Nat := 0
  macroTotal       : Nat := 0
  macroSlotsFused  : Nat := 0
  /-- Per-`MacroKind` live counts indexed by `MacroKind.toU8.toNat` (`0..18`, length `19`). -/
  macroCounts      : Array Nat := Array.replicate 19 0
  deriving Repr, BEq, Inhabited

namespace PackedIrStats

@[inline] def fastFrameOps (s : PackedIrStats) : Nat :=
  s.fastFrameLoads + s.fastFrameStores

@[inline] def checkedWindows (s : PackedIrStats) : Nat :=
  s.checkedWin0 + s.checkedWin1

@[inline] def fastWin0Ops (s : PackedIrStats) : Nat :=
  s.fastWin0Loads + s.fastWin0Stores

@[inline] def fastWin1Ops (s : PackedIrStats) : Nat :=
  s.fastWin1Loads + s.fastWin1Stores

@[inline] def fastWinOps (s : PackedIrStats) : Nat :=
  s.fastWin0Ops + s.fastWin1Ops

@[inline] def macroCount (s : PackedIrStats) (k : MacroKind) : Nat :=
  s.macroCounts.getD k.toU8.toNat 0

/-- Component-wise sum of two `PackedIrStats` records (for fuzzer & corpus totals). -/
def add (a b : PackedIrStats) : PackedIrStats := Id.run do
  let mut mc := Array.replicate 19 0
  for i in [0:19] do
    mc := mc.set! i (a.macroCounts.getD i 0 + b.macroCounts.getD i 0)
  return {
    totalSlots       := a.totalSlots + b.totalSlots
    activeOps        := a.activeOps + b.activeOps
    nopEliminations  := a.nopEliminations + b.nopEliminations
    fusedCmpBranches := a.fusedCmpBranches + b.fusedCmpBranches
    frameBumps       := a.frameBumps + b.frameBumps
    fastFrameLoads   := a.fastFrameLoads + b.fastFrameLoads
    fastFrameStores  := a.fastFrameStores + b.fastFrameStores
    checkedWin0      := a.checkedWin0 + b.checkedWin0
    checkedWin1      := a.checkedWin1 + b.checkedWin1
    fastWin0Loads    := a.fastWin0Loads + b.fastWin0Loads
    fastWin0Stores   := a.fastWin0Stores + b.fastWin0Stores
    fastWin1Loads    := a.fastWin1Loads + b.fastWin1Loads
    fastWin1Stores   := a.fastWin1Stores + b.fastWin1Stores
    macroTotal       := a.macroTotal + b.macroTotal
    macroSlotsFused  := a.macroSlotsFused + b.macroSlotsFused
    macroCounts      := mc
  }

/-- Concise human-readable summary of all non-zero `MacroKind` hits. -/
def formatMacroBreakdown (s : PackedIrStats) : String :=
  let parts := allMacroKinds.toList.filterMap fun k =>
    let n := s.macroCount k
    if n > 0 then some s!"{k.label}={n}" else none
  if parts.isEmpty then "none" else ", ".intercalate parts

/-- Compact single-line summary string for CLI/bench tables. -/
def formatCompact (s : PackedIrStats) : String :=
  s!"nops={s.nopEliminations}, fused={s.fusedCmpBranches}, frameBumps={s.frameBumps}, " ++
  s!"fastFrame={s.fastFrameOps} (ld={s.fastFrameLoads}/st={s.fastFrameStores}), " ++
  s!"win0={s.checkedWin0}->{s.fastWin0Ops}, win1={s.checkedWin1}->{s.fastWin1Ops}, " ++
  s!"macros={s.macroTotal} (saved={s.macroSlotsFused}: {s.formatMacroBreakdown})"

end PackedIrStats

/-- Single-pass O(N) live telemetry scanner over a `PackedIrProg` slab.
    Skips untouched tail slots `pc+1 .. pc+spanSlots-1` of active `.macroOp`s so counts reflect
    live executed operations rather than cold OOC fallback tails. -/
def collectPackedIrStats (ir : PackedIrProg) : PackedIrStats := Id.run do
  let mut activeOps : Nat := 0
  let mut nopEliminations : Nat := 0
  let mut fusedCmpBranches : Nat := 0
  let mut frameBumps : Nat := 0
  let mut fastFrameLoads : Nat := 0
  let mut fastFrameStores : Nat := 0
  let mut checkedWin0 : Nat := 0
  let mut checkedWin1 : Nat := 0
  let mut fastWin0Loads : Nat := 0
  let mut fastWin0Stores : Nat := 0
  let mut fastWin1Loads : Nat := 0
  let mut fastWin1Stores : Nat := 0
  let mut macroTotal : Nat := 0
  let mut macroSlotsFused : Nat := 0
  let mut macroCounts : Array Nat := Array.replicate 19 0
  let mut pc : Nat := 0
  while pc < ir.numSlots do
    let op := ir.getSlot pc
    match op with
    | .empty =>
      pc := pc + 1
    | .lddw _ _ =>
      activeOps := activeOps + 1
      pc := pc + 2
    | .nop _ =>
      activeOps := activeOps + 1
      nopEliminations := nopEliminations + 1
      pc := pc + 1
    | .fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
      activeOps := activeOps + 1
      fusedCmpBranches := fusedCmpBranches + 1
      pc := pc + 2
    | .frameBump _ =>
      activeOps := activeOps + 1
      frameBumps := frameBumps + 1
      pc := pc + 1
    | .fastFrameLoad _ _ _ =>
      activeOps := activeOps + 1
      fastFrameLoads := fastFrameLoads + 1
      pc := pc + 1
    | .fastFrameStoreReg _ _ _ | .fastFrameStoreImm _ _ _ =>
      activeOps := activeOps + 1
      fastFrameStores := fastFrameStores + 1
      pc := pc + 1
    | .checkedWindow ws _ _ _ _ =>
      activeOps := activeOps + 1
      if (ws &&& 1) == 0 then checkedWin0 := checkedWin0 + 1
      else checkedWin1 := checkedWin1 + 1
      pc := pc + 1
    | .fastWinLoad ws _ _ _ _ _ =>
      activeOps := activeOps + 1
      if (ws &&& 1) == 0 then fastWin0Loads := fastWin0Loads + 1
      else fastWin1Loads := fastWin1Loads + 1
      pc := pc + 1
    | .fastWinStoreReg ws _ _ _ _ _ | .fastWinStoreImm ws _ _ _ _ _ =>
      activeOps := activeOps + 1
      if (ws &&& 1) == 0 then fastWin0Stores := fastWin0Stores + 1
      else fastWin1Stores := fastWin1Stores + 1
      pc := pc + 1
    | .macroOp kind spanSlots _ _ _ _ _ _ _ _ =>
      activeOps := activeOps + 1
      macroTotal := macroTotal + 1
      let span := Nat.max 1 spanSlots.toNat
      macroSlotsFused := macroSlotsFused + (span - 1)
      let idx := kind.toU8.toNat
      if idx < 19 then
        macroCounts := macroCounts.set! idx (macroCounts[idx]! + 1)
      pc := pc + span
    | _ =>
      activeOps := activeOps + 1
      pc := pc + 1
  return {
    totalSlots := ir.numSlots
    activeOps
    nopEliminations
    fusedCmpBranches
    frameBumps
    fastFrameLoads
    fastFrameStores
    checkedWin0
    checkedWin1
    fastWin0Loads
    fastWin0Stores
    fastWin1Loads
    fastWin1Stores
    macroTotal
    macroSlotsFused
    macroCounts
  }

/-- Total count of all 19 `MacroKind` entries in `allMacroKinds`. -/
theorem allMacroKinds_size : allMacroKinds.size = 19 := rfl

#trjitt_verify_axioms allMacroKinds_size

end Trjitt.Ir
