-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate
import Trjitt.FastByteSlab
import Trjitt.ArenaSlabs
import Trjitt.SkewSpan
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedCodec
import Trjitt.Ir.PackedSem
import Trjitt.Ir.OpMeta
import Trjitt.Ir.CfgSummary
import Trjitt.Ir.PassBase
import Trjitt.Ir.DomWindowHoist
import Trjitt.Ir.OperandWfPasses
import Trjitt.Ir.FrameBoundsPasses
import Trjitt.Ir.OpHeadsPasses
import Trjitt.Ir.MacroTails
import Trjitt.Ir.TargetIrWf
import Trjitt.Ir.TargetIrWfPasses
import Trjitt.Backend.VerifiedTarget
import Trjitt.Backend.X64Inst
import Trjitt.Backend.Arm64Inst
import Trjitt.ExportsProved

/-!
# Target-Independent Dominator Window Check Elision & `SkewSpan.stitchSkew` Deopt (`Trjitt.Ir.SkewElide`)

Eliminates redundant `host_delta` / `LiveWindow` bounds checks across affine pointer expressions
(`v + c` over all 11 registers `r0..r10`, including `r10` frame-origin tracking, `.alu64Imm .add`,
`.alu64Imm .sub` guarded by `!ir.version.swapSubImm`, `.alu64Imm .mov`, `.lddw`, `.alu64Reg .mov`,
`.alu64Reg .add` constant folding, `.macroOp .leaImm64`, and `.frameBump`) and across RPO immediate
dominators (`DomWindowHoist.computeRpoIdom`) with **0% cold-block duplication**:

1. **Total 1-Pass RPO-Dominator Planner (`ElideVal`, `ElideFact`, `ElidePlan`, `planElide`):**
   - Uses total structurally-recursive `Nat` loops and flat unboxed `ByteArray` slabs (`8` bytes
     per slot decision word: `dKind = 1` check `[v + min, v + min + span)`, `dKind = 2` elide check
     and reuse live `win0`/`win1` at `delta`, `dKind = 3` reload spilled `host_delta` from scratch
     slot `0..3` at `delta`).
   - Emits zero duplicate cold blocks: any `dKind = 1` window miss (e.g. unmapped growth gap,
     cross-region span, or read-only account on a writable store) or indirect `callReg` bypass
     stops cleanly at a `Skew.ObservePt` before any state mutation and crosses via
     `SkewSpan.Handover` / `Skew.stitchSkew` to a single shared cold deopt stepper (`packedDeoptStep`).
2. **Certified Dominator-Elided Machine & `SkewSpan` Laws (`ElideState`, `elideFastStep`, `checkElide`, `checkedElide`):**
   - `checkedElide_sound`: proves that on every certified `dKind = 2` or `dKind = 3` access, the
     cached `LiveWindow` in `win0`/`win1` or `spills` is present and `WinValid` at
     `[baseVal + origOff, baseVal + origOff + w.bytes)` with matching `writable` permission, so
     direct `readRegionBytes` / `writeRegionBytes` at `hostOff + delta` equals `GuestMem` without
     re-checking bounds.
   - Mechanizes `elide_stitch_splitInterprets`, `elide_stitch_observesWithin`,
     `elide_stitch_boundedLive`, `elide_stitch_effect_conservation_sound`, and unconditional
     `elide_runFuel_obsEq_sound` (`OutcomeObsEq` to `packedSemantics.runFuel` for all `sys`, `fuel`, `vm`).
3. **Verified `PackedIrProg` Reindexing Pass (`skewElidePass`) & `VerifiedTarget` Composition:**
   - Proves `WinReindexRel (skewElidePass.run p) p` and `skewElidePass_targetIrWf`, composes via
     `Skew.compose` with any `VerifiedTarget Arch MState packedSemantics` (`skewElide_target_sound`),
     instantiates explicitly on `X64Safe.target` (`skewElide_x64_sound`) and `Arm64Safe.target`
     (`skewElide_arm64_sound`), and exhibits a concrete non-vacuous witness (`witness_skewElide_sound`).
-/

set_option autoImplicit false

namespace Trjitt.Ir.SkewElide

open Trjitt.Sbpf
open Trjitt.FastByteSlab
open Trjitt.ArenaSlabs
open Trjitt.SkewSpan
open Trjitt.Ir
open Trjitt.Backend

/-! ## 1. Total Range Combinators, 64-Bit Decision Codec, & Symbolic Affine Values -/

@[inline] private def forRangeGo {α : Type} (f : Nat → α → α) : Nat → Nat → α → α
  | 0, _, acc => acc
  | rem + 1, i, acc => forRangeGo f rem (i + 1) (f i acc)

@[inline] private def forRange {α : Type} (n : Nat) (init : α) (f : Nat → α → α) : α :=
  forRangeGo f n 0 init

@[inline] private def forRangeFrom {α : Type} (start stop : Nat) (init : α) (f : Nat → α → α) : α :=
  forRangeGo f (stop - start) start init

private theorem forRangeGo_all_true (P : Nat → Bool) :
    ∀ (rem start : Nat) (acc : Bool),
      forRangeGo (fun i b => b && P i) rem start acc = true →
      acc = true ∧ ∀ k, start ≤ k → k < start + rem → P k = true
  | 0, _, acc, h => ⟨h, fun _ h1 h2 => by omega⟩
  | rem + 1, start, acc, h => by
    unfold forRangeGo at h
    obtain ⟨hacc1, hrest⟩ := forRangeGo_all_true P rem (start + 1) (acc && P start) h
    simp only [Bool.and_eq_true] at hacc1
    refine ⟨hacc1.1, fun k hk1 hk2 => ?_⟩
    by_cases he : k = start
    · subst he; exact hacc1.2
    · exact hrest k (by omega) (by omega)

private theorem forRange_all_true (n : Nat) (P : Nat → Bool)
    (h : forRange n true (fun i b => b && P i) = true) :
    ∀ k < n, P k = true := by
  intro k hk
  exact (forRangeGo_all_true P n 0 true h).2 k (Nat.zero_le k) (by omega)

/-- Sign-extend `Int32` to `Int64` aligning definitionally with `sext32To64`. -/
@[inline] def i32ToI64 (x : Int32) : Int64 :=
  Int64.ofInt x.toInt

/-- Sign-extend `Int16` to `Int64` aligning definitionally with `sextInt64`. -/
@[inline] def i16ToI64 (x : Int16) : Int64 :=
  Int64.ofInt x.toInt

theorem i32ToI64_toUInt64 (x : Int32) : (i32ToI64 x).toUInt64 = sext32To64 x := rfl

theorem i16ToI64_toUInt64 (x : Int16) : (i16ToI64 x).toUInt64 = sextInt64 x.toInt := rfl

theorem int64_add_toUInt64 (a b : Int64) : (a + b).toUInt64 = a.toUInt64 + b.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  rfl

theorem int64_sub_toUInt64 (a b : Int64) : (a - b).toUInt64 = a.toUInt64 - b.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  rfl

/-- Maximum byte span of one merged dominator window check (`128 ≤ 255`, fits in 8-bit `dSpan`/`dDelta`). -/
abbrev maxElideSpan : Int64 := 128

/-- Number of spilled `host_delta` scratch slots (`0..3`, with `7` denoting unspilled). -/
abbrev numSpillWords : Nat := 4

/-- Sentinel value / fact ID (`0xFFFFFFFF` = untracked / empty). -/
abbrev noneId : UInt32 := 0xFFFFFFFF

/-- Symbolic value ID for known 64-bit constants (`0 + c`). -/
abbrev idConst : UInt32 := 0

/-- Symbolic value ID for the entry stack-frame pointer `r10` (`r10_0 + c`). -/
abbrev idFrame : UInt32 := 1

/-- Unspilled word sentinel (`7`). -/
abbrev noSpillWord : UInt8 := 7

/-- Pack a 64-bit per-slot check-elision decision word:
    - `kind` (`0` = none/deopt, `1` = check `[v + min, v + min + span)`,
      `2` = elide check & reuse live `win0`/`win1` at `delta`,
      `3` = reload spilled `host_delta` from `word` into `win0`/`win1` at `delta`)
    - `h` (`0` = `win0`, `1` = `win1`)
    - `word` (`0..3` = spill slot, `7` = unspilled)
    - `spill` (`true` if `dKind = 1` saves the checked capability into `word`)
    - `wr` (`true` if `dKind = 1` checks writable permission)
    - `span` (`0..255` checked byte span)
    - `delta` (`0..255` byte offset from checked window base)
    - `min` (`Int32` signed offset from base register at check site). -/
@[inline] def enc (kind h word : UInt8) (spill wr : Bool) (span delta : UInt16) (min : Int32) : UInt64 :=
  (kind.toUInt64 &&& (3 : UInt64)) |||
  ((h.toUInt64 &&& (1 : UInt64)) <<< 2) |||
  ((word.toUInt64 &&& (7 : UInt64)) <<< 3) |||
  ((if spill then (1 : UInt64) else 0) <<< 6) |||
  ((if wr then (1 : UInt64) else 0) <<< 7) |||
  ((span.toUInt64 &&& (0xff : UInt64)) <<< 8) |||
  ((delta.toUInt64 &&& (0xff : UInt64)) <<< 16) |||
  (min.toUInt32.toUInt64 <<< 32)

@[inline] def dKind (d : UInt64) : UInt8 := (d &&& (3 : UInt64)).toUInt8
@[inline] def dH (d : UInt64) : UInt8 := if ((d >>> 2) &&& (1 : UInt64)) == (1 : UInt64) then 1 else 0
@[inline] def dWord (d : UInt64) : UInt8 := ((d >>> 3) &&& (7 : UInt64)).toUInt8
@[inline] def dSpill (d : UInt64) : Bool := ((d >>> 6) &&& (1 : UInt64)) == (1 : UInt64)
@[inline] def dWr (d : UInt64) : Bool := ((d >>> 7) &&& (1 : UInt64)) == (1 : UInt64)
@[inline] def dSpan (d : UInt64) : UInt32 := ((d >>> 8) &&& (0xff : UInt64)).toUInt32
@[inline] def dDelta (d : UInt64) : UInt16 := ((d >>> 16) &&& (0xff : UInt64)).toUInt16
@[inline] def dMin (d : UInt64) : Int32 := Int32.ofUInt32 (d >>> 32).toUInt32

theorem dH_lt_two (d : UInt64) : (dH d).toNat < 2 := by
  unfold dH
  split <;> decide

/-- Symbolic affine pointer expression `E(id) + off` (`id = noneId` means unknown/untracked;
    `id = idConst = 0` has `E(0) = 0`; `id = idFrame = 1` tracks entry `r10`). -/
structure ElideVal where
  id  : UInt32 := noneId
  off : Int64  := 0
  deriving Repr, DecidableEq, Inhabited

instance : BEq ElideVal := ⟨fun a b => decide (a = b)⟩

instance : LawfulBEq ElideVal where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

/-- Checked window interval capability fact `[E(id) + anchorOff, E(id) + anchorOff + span)`.
    `id = noneId` denotes an inactive/empty slot (`0` `Option` boxing!). -/
structure ElideFact where
  id        : UInt32 := noneId
  anchorOff : Int64  := 0
  span      : UInt32 := 0
  wr        : Bool   := false
  key       : UInt32 := noneId
  ownOff    : Int64  := 0
  blk       : UInt32 := noneId
  word      : UInt8  := noSpillWord
  deriving Repr, DecidableEq, Inhabited

instance : BEq ElideFact := ⟨fun a b => decide (a = b)⟩

instance : LawfulBEq ElideFact where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

namespace ElideFact

@[inline] def empty : ElideFact := {}

@[inline] def isActive (f : ElideFact) : Bool :=
  f.id != noneId

/-- Operational equivalence of two certified window facts (ignoring planner-internal `key`/`ownOff`/`blk`/`word`). -/
@[inline] def sameSpec (a b : ElideFact) : Bool :=
  a.id == b.id && a.anchorOff == b.anchorOff && a.span == b.span && a.wr == b.wr

theorem sameSpec_refl (f : ElideFact) : f.sameSpec f = true := by
  simp [sameSpec]

theorem sameSpec_eq {a b : ElideFact} (h : a.sameSpec b = true) :
    a.id = b.id ∧ a.anchorOff = b.anchorOff ∧ a.span = b.span ∧ a.wr = b.wr := by
  simp only [sameSpec, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

end ElideFact

/-- Unboxed 4-slot spilled `ElideFact` tuple (`0` `Array (Option ...)`!). -/
structure ElideFactSlots where
  s0 : ElideFact := {}
  s1 : ElideFact := {}
  s2 : ElideFact := {}
  s3 : ElideFact := {}
  deriving Repr, BEq, DecidableEq, Inhabited

namespace ElideFactSlots

@[inline] def get (s : ElideFactSlots) (w : UInt8) : ElideFact :=
  match w with
  | 0 => s.s0
  | 1 => s.s1
  | 2 => s.s2
  | 3 => s.s3
  | _ => {}

@[inline] def set (s : ElideFactSlots) (w : UInt8) (f : ElideFact) : ElideFactSlots :=
  match w with
  | 0 => { s with s0 := f }
  | 1 => { s with s1 := f }
  | 2 => { s with s2 := f }
  | 3 => { s with s3 := f }
  | _ => s

end ElideFactSlots

/-- Abstract per-slot certificate state tracking all 11 guest registers `r0..r10`,
    active `win0`/`win1` capabilities, and 4 spilled `host_delta` slots (`0` `Option`!). -/
structure ElideAbsState where
  regs   : Array ElideVal := Array.replicate 11 {}
  win0   : ElideFact      := {}
  win1   : ElideFact      := {}
  spills : ElideFactSlots := {}
  deriving Repr, BEq, DecidableEq, Inhabited

namespace ElideAbsState

@[inline] def getReg (s : ElideAbsState) (r : Reg) : ElideVal :=
  if r.toNat < 11 && r.toNat < s.regs.size then s.regs[r.toNat]! else {}

@[inline] def setReg (s : ElideAbsState) (r : Reg) (v : ElideVal) : ElideAbsState :=
  if r.toNat < 11 && r.toNat < s.regs.size then
    { s with regs := s.regs.set! r.toNat v }
  else s

@[inline] def getWin (s : ElideAbsState) (h : UInt8) : ElideFact :=
  if h == 0 then s.win0 else s.win1

@[inline] def setWin (s : ElideAbsState) (h : UInt8) (f : ElideFact) : ElideAbsState :=
  if h == 0 then { s with win0 := f } else { s with win1 := f }

@[inline] def setSpillIf (s : ElideAbsState) (spill : Bool) (word : UInt8) (f : ElideFact) : ElideAbsState :=
  if spill && word < 4 then { s with spills := s.spills.set word f } else s

@[inline] def factUsesId (f : ElideFact) (id : UInt32) : Bool :=
  f.isActive && f.id == id

/-- Whether `id` appears in any active window or spill fact of `s`. -/
@[inline] def anyFactUsesId (s : ElideAbsState) (id : UInt32) : Bool :=
  factUsesId s.win0 id || factUsesId s.win1 id ||
  factUsesId s.spills.s0 id || factUsesId s.spills.s1 id ||
  factUsesId s.spills.s2 id || factUsesId s.spills.s3 id

/-- Whether any register `r' < 11` with `r' ≠ excl` has `(s.getReg r').id == id`. -/
def otherRegUsesId (s : ElideAbsState) (excl : Nat) (id : UInt32) : Bool :=
  forRange 11 false fun i acc =>
    acc || (decide (i ≠ excl) && (s.getReg i.toUInt8).id == id)

end ElideAbsState

/-- Complete 1-pass dominator check-elision plan (`0%` cold-block duplication):
    - `dec`: flat `8 * numSlots` `ByteArray` of 64-bit decision words (`enc`).
    - `slotAbs`: per-slot abstract affine-register & window-capability certificate.
    - `slotActive`: unboxed `BitSet` marking certified fast-path slots. -/
structure ElidePlan where
  dec        : ByteArray           := ByteArray.empty
  slotAbs    : Array ElideAbsState := #[]
  slotActive : BitSet              := BitSet.empty 0
  deriving Inhabited

@[inline] def ElidePlan.at (p : ElidePlan) (pc : Nat) : UInt64 :=
  baReadU64LE p.dec (8 * pc)

/-- Canonical entry-root abstract state for `ir.entryPc`: `r0..r9` get fresh distinct IDs `2..11`,
    `r10` gets `⟨idFrame, 0⟩` (`idFrame = 1`), and all window/spill facts are empty. -/
def mkEntryRootAbs : ElideAbsState :=
  let regs := forRange 11 (Array.replicate 11 ({} : ElideVal)) fun i arr =>
    if i == 10 then arr.set! 10 ⟨idFrame, 0⟩
    else arr.set! i ⟨(i + 2).toUInt32, 0⟩
  { regs := regs, win0 := {}, win1 := {}, spills := {} }

/-- Empty fallback plan (`dKind = 0` everywhere, `slotActive` empty) accepted trivially by `checkElide`. -/
def emptyElidePlan (ir : PackedIrProg) : ElidePlan where
  dec        := zeroByteArray (8 * ir.numSlots)
  slotAbs    := Array.replicate ir.numSlots {}
  slotActive := BitSet.empty ir.numSlots

/-! ## 2. Total 1-Pass RPO-Dominator Affine-Pointer & `host_delta` Check-Elision Planner -/

@[inline] private def bumpNextId (next : UInt32) : UInt32 :=
  if next < 0xFFFFFFE0 then next + 1 else 0xFFFFFFE0

/-- Assign fresh symbolic IDs `(next, 0)` to every architectural register `r0..r10` set in `mask`. -/
private def freshDefsByMask (mask : UInt16) (regs : Array ElideVal) (next : UInt32) :
    Array ElideVal × UInt32 :=
  forRange 11 (regs, next) fun i (r, n) =>
    if ((mask >>> i.toUInt16) &&& 1) == 1 then
      (if i < r.size then r.set! i ⟨n, 0⟩ else r, bumpNextId n)
    else (r, n)

@[inline] private def getRegVal (regs : Array ElideVal) (x : Reg) : ElideVal :=
  if x.toNat < 11 && x.toNat < regs.size then regs[x.toNat]! else {}

@[inline] private def putRegVal (regs : Array ElideVal) (x : Reg) (v : ElideVal) : Array ElideVal :=
  if x.toNat < 11 && x.toNat < regs.size then regs.set! x.toNat v else regs

/-- Total symbolic affine transfer function across ALL registers `r0..r10`:
    - `r10` (`idFrame = 1`) tracked explicitly in `regs[10]` (updated affinely by `.frameBump`
      and `v1`/`v2` `add64`/`sub64 r10, imm`, and invalidated/re-numbered on any non-affine write
      or across dirty join edges!),
    - `.alu64Imm .add d imm`,
    - `.alu64Imm .sub d imm` (guarded by `!ver.swapSubImm`),
    - `.alu64Imm .mov d imm`, `.lddw d imm64`,
    - `.alu64Reg .mov d s`, `.alu64Reg .add d s` (with constant folding),
    - `.macroOp .leaImm64`, and `.frameBump delta`. -/
def stepPlannerVal (ver : Version) (op : IrOpView) (regs : Array ElideVal) (next : UInt32) :
    Array ElideVal × UInt32 :=
  match op with
  | .lddw d imm64 =>
    if d.toNat < 11 then (putRegVal regs d ⟨idConst, Int64.ofUInt64 imm64⟩, next)
    else freshDefsByMask op.defRegMask regs next
  | .alu64Imm .mov d imm =>
    if d.toNat < 11 then (putRegVal regs d ⟨idConst, i32ToI64 imm⟩, next)
    else freshDefsByMask op.defRegMask regs next
  | .alu64Imm .add d imm =>
    if d.toNat < 11 then
      let v := getRegVal regs d
      if v.id != noneId then (putRegVal regs d ⟨v.id, v.off + i32ToI64 imm⟩, next)
      else freshDefsByMask op.defRegMask regs next
    else freshDefsByMask op.defRegMask regs next
  | .alu64Imm .sub d imm =>
    if !ver.swapSubImm && d.toNat < 11 then
      let v := getRegVal regs d
      if v.id != noneId then (putRegVal regs d ⟨v.id, v.off - i32ToI64 imm⟩, next)
      else freshDefsByMask op.defRegMask regs next
    else freshDefsByMask op.defRegMask regs next
  | .alu64Reg .mov d s =>
    if d.toNat < 11 && s.toNat < 11 then
      let v := getRegVal regs s
      if v.id != noneId then (putRegVal regs d v, next)
      else freshDefsByMask op.defRegMask regs next
    else freshDefsByMask op.defRegMask regs next
  | .alu64Reg .add d s =>
    if d.toNat < 11 && s.toNat < 11 then
      let a := getRegVal regs d
      let b := getRegVal regs s
      if b.id == idConst && a.id != noneId then
        (putRegVal regs d ⟨a.id, a.off + b.off⟩, next)
      else if a.id == idConst && b.id != noneId then
        (putRegVal regs d ⟨b.id, a.off + b.off⟩, next)
      else freshDefsByMask op.defRegMask regs next
    else freshDefsByMask op.defRegMask regs next
  | .macroOp .leaImm64 _ _ _ d s _ _ arg0 _ =>
    if d.toNat < 11 && s.toNat < 11 then
      let v := getRegVal regs s
      let disp := i32ToI64 (Int32.ofUInt32 arg0)
      if v.id != noneId then (putRegVal regs d ⟨v.id, v.off + disp⟩, next)
      else freshDefsByMask op.defRegMask regs next
    else freshDefsByMask op.defRegMask regs next
  | .frameBump delta =>
    let v := getRegVal regs 10
    if v.id != noneId then (putRegVal regs 10 ⟨v.id, v.off + i32ToI64 delta⟩, next)
    else freshDefsByMask op.defRegMask regs next
  | _ => freshDefsByMask op.defRegMask regs next

/-- Whether `id` is live in `regs[0..10]` (or is `idConst`). Notice `idFrame` is checked via
    `regs[0..10]` rather than unconditionally true, so re-numbering `r10` drops stale frame facts! -/
@[inline] private def holdsId (regs : Array ElideVal) (id : UInt32) : Bool :=
  id != noneId && (id == idConst || forRange 11 false fun i acc => acc || (getRegVal regs i.toUInt8).id == id)

/-- Extract memory access `(isMem, base, origOff, widthBytes, isStore)` for single-slot windowable ops. -/
@[inline] private def extractElideMemOp (rawGaps : Bool) (op : IrOpView) :
    Bool × Reg × Int16 × Nat × Bool :=
  match op with
  | .fastWinLoad _ w _ base off _     => (!rawGaps && base.toNat < 11, base, off, w.bytes.toNat, false)
  | .fastWinStoreReg _ w base _ off _ => (!rawGaps && base.toNat < 11, base, off, w.bytes.toNat, true)
  | .fastWinStoreImm _ w base off _ _ => (!rawGaps && base.toNat < 11, base, off, w.bytes.toNat, true)
  | .ldx w _ base off                 => (!rawGaps && base.toNat < 11, base, off, w.bytes.toNat, false)
  | .stx w base _ off                 => (!rawGaps && base.toNat < 11, base, off, w.bytes.toNat, true)
  | .stImm w base off _               => (!rawGaps && base.toNat < 11, base, off, w.bytes.toNat, true)
  | _                                 => (false, 0, 0, 0, false)

/-- Whether `op` is supported on the fast dominator-elided machine without handing over to cold deopt. -/
@[inline] private def isFastSupportedOp (rawGaps : Bool) (op : IrOpView) : Bool :=
  match op with
  | .alu64Imm _ dst _ | .alu32Imm _ dst _ | .endian _ dst | .lddw dst _ => dst.toNat < 11
  | .alu64Reg _ dst src | .alu32Reg _ dst src => dst.toNat < 11 && src.toNat < 11
  | .frameBump _ => true
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _ => true
  | .exit => true
  | .macroOp .leaImm64 _ cuT _ r0 r1 _ _ _ _ =>
    r0.toNat < 11 && r1.toNat < 11 && decodeMacroCu cuT ≤ 16
  | .fastWinLoad _ _ dst base _ _ | .ldx _ dst base _ =>
    !rawGaps && dst.toNat < 11 && base.toNat < 11
  | .fastWinStoreReg _ _ base _ _ _ | .fastWinStoreImm _ _ base _ _ _
  | .stx _ base _ _ | .stImm _ base _ _ =>
    !rawGaps && base.toNat < 11
  | _ => false

/-- Intra-block access preview event for 1-pass lookahead span coalescing. -/
private structure AccessPreview where
  pc      : UInt32
  val     : ElideVal
  origOff : Int16
  bytes   : Nat
  isStore : Bool
  deriving Inhabited

/-- Total structurally-recursive intra-block preview collector over `[cur, ep)`. -/
private def collectBlockPreviewsLoop (ir : PackedIrProg) (ep : Nat) :
    Nat → Nat → Array ElideVal → UInt32 → Array AccessPreview → Array AccessPreview
  | 0, _, _, _, acc => acc
  | fuel + 1, cur, regs, next, acc =>
    if cur < ep then
      let op := ir.getSlot cur
      let rawGaps := ir.cfg.enableStackFrameGaps
      let (isMem, base, off, bytes, isSt) := extractElideMemOp rawGaps op
      let acc' :=
        if isMem then acc.push { pc := cur.toUInt32, val := getRegVal regs base, origOff := off, bytes, isStore := isSt }
        else acc
      if isFastSupportedOp rawGaps op then
        let (regs', next') := stepPlannerVal ir.version op regs next
        collectBlockPreviewsLoop ir ep fuel (cur + op.slotStride) regs' next' acc'
      else
        acc'
    else acc

/-- Look ahead across subsequent accesses in the same block to coalesce `[v + a, v + z)` within `maxElideSpan`. -/
private def coalesceIntraBlockSpan (previews : Array AccessPreview) (startIdx : Nat)
    (vid : UInt32) (lo0 hi0 : Int64) (wr0 : Bool) : Int64 × Int64 × Bool :=
  let stop := min previews.size (startIdx + 128)
  forRangeFrom startIdx stop (lo0, hi0, wr0) fun idx (a, z, wr) =>
    let p := previews[idx]!
    if p.val.id == vid then
      let l2 := p.val.off + i16ToI64 p.origOff
      let h2 := l2 + Int64.ofNat p.bytes
      let a2 := if l2 < a then l2 else a
      let z2 := if h2 > z then h2 else z
      let spanI : Int := z2.toInt - a2.toInt
      if 0 ≤ spanI && spanI ≤ maxElideSpan.toInt then (a2, z2, wr || p.isStore)
      else (a, z, wr)
    else (a, z, wr)

/-- Mutable planner state during the RPO block walk. -/
private structure PlannerWalkState where
  abs        : ElideAbsState := {}
  lastH      : UInt8         := 0
  nextId     : UInt32        := 16
  dec        : ByteArray     := ByteArray.empty
  want       : ByteArray     := ByteArray.empty
  slotAbs    : Array ElideAbsState := #[]
  slotActive : BitSet        := BitSet.empty 0

/-- Find an active matching `ElideFact` in `abs` (`win0`, `win1`, or `spills[0..3]`) covering
    `[v.off + origOff, v.off + origOff + bytes)` with required write permission.
    Returns `(hitKind, hitSlotOrWord, fact, deltaU16)` (`hitKind = 0` on miss). -/
private def findCoveringFact (abs : ElideAbsState) (v : ElideVal) (origOff : Int16)
    (bytes : Nat) (isStore : Bool) : UInt8 × UInt8 × ElideFact × UInt16 :=
  if v.id == noneId then (0, 0, {}, 0)
  else
    let accOff : Int64 := v.off + i16ToI64 origOff
    let checkFact (f : ElideFact) : Option UInt16 :=
      if f.isActive && f.id == v.id && (!isStore || f.wr) then
        let d64 : Int64 := accOff - f.anchorOff
        let dI : Int := d64.toInt
        if 0 ≤ dI && dI + (bytes : Int) ≤ (f.span.toNat : Int) && dI < 256 then
          some dI.toNat.toUInt16
        else none
      else none
    match checkFact abs.win0 with
    | some d => (2, 0, abs.win0, d)
    | none =>
      match checkFact abs.win1 with
      | some d => (2, 1, abs.win1, d)
      | none =>
        match checkFact abs.spills.s0 with
        | some d => (3, 0, abs.spills.s0, d)
        | none =>
          match checkFact abs.spills.s1 with
          | some d => (3, 1, abs.spills.s1, d)
          | none =>
            match checkFact abs.spills.s2 with
            | some d => (3, 2, abs.spills.s2, d)
            | none =>
              match checkFact abs.spills.s3 with
              | some d => (3, 3, abs.spills.s3, d)
              | none => (0, 0, {}, 0)

/-- Find an active fact on `v.id` that COULD cover `[lo, hi)` if grown within `maxElideSpan`
    (used during the RPO pre-pass `final = false` to record cross-dominator `want` growth!). -/
private def findGrowableFact (abs : ElideAbsState) (vid : UInt32) : ElideFact :=
  if abs.win0.isActive && abs.win0.id == vid then abs.win0
  else if abs.win1.isActive && abs.win1.id == vid then abs.win1
  else if abs.spills.s0.isActive && abs.spills.s0.id == vid then abs.spills.s0
  else if abs.spills.s1.isActive && abs.spills.s1.id == vid then abs.spills.s1
  else if abs.spills.s2.isActive && abs.spills.s2.id == vid then abs.spills.s2
  else if abs.spills.s3.isActive && abs.spills.s3.id == vid then abs.spills.s3
  else {}

/-- Choose a spill slot `0..3` not currently occupied by a live fact on another held value ID
    (`noSpillWord = 7` if all 4 slots are occupied by live facts). -/
private def pickSpillWord (abs : ElideAbsState) : UInt8 :=
  let busy (f : ElideFact) : Bool := f.isActive && holdsId abs.regs f.id
  if !busy abs.spills.s0 then 0
  else if !busy abs.spills.s1 then 1
  else if !busy abs.spills.s2 then 2
  else if !busy abs.spills.s3 then 3
  else noSpillWord

/-- Walk one basic block `[cur, ep)` in RPO order, recording per-slot certificates & 64-bit decisions. -/
private def planBlockSlotsLoop (ir : PackedIrProg) (blk : UInt32) (ep : Nat)
    (previews : Array AccessPreview) (grow : ByteArray) (final : Bool) :
    Nat → Nat → Nat → PlannerWalkState → PlannerWalkState × Bool
  | 0, _, _, st => (st, true)
  | fuel + 1, cur, prevIdx, st =>
    if cur < ep then
      let op := ir.getSlot cur
      let rawGaps := ir.cfg.enableStackFrameGaps
      if !isFastSupportedOp rawGaps op then
        -- Unsupported / handover op (e.g. `callImm`, `callSyscall`, `callReg`): stop certifying block suffix
        -- so `elideFastStep` hands over cleanly at `cur`!
        (st, false)
      else
        let slotAbs' := if cur < st.slotAbs.size then st.slotAbs.set! cur st.abs else st.slotAbs
        let slotAct' := if final then st.slotActive.set cur else st.slotActive
        let st0 := { st with slotAbs := slotAbs', slotActive := slotAct' }
        let (isMem, base, origOff, bytes, isSt) := extractElideMemOp rawGaps op
        let (st1, nextPrevIdx) : PlannerWalkState × Nat :=
          if isMem then
            let v := st0.abs.getReg base
            let pIdx := prevIdx + 1
            if v.id == noneId then
              (st0, pIdx)
            else
              let (hitKind, hitIdx, hitF, hitDelta) := findCoveringFact st0.abs v origOff bytes isSt
              if hitKind == 2 then
                let d := enc 2 hitIdx noSpillWord false false 0 hitDelta 0
                let dec' := baWriteU64LE st0.dec (8 * cur) d
                ({ st0 with dec := dec', lastH := hitIdx }, pIdx)
              else if hitKind == 3 then
                let h : UInt8 :=
                  if !st0.abs.win0.isActive then 0
                  else if !st0.abs.win1.isActive then 1
                  else 1 - st0.lastH
                let d := enc 3 h hitIdx false false 0 hitDelta 0
                let dec1 := baWriteU64LE st0.dec (8 * cur) d
                -- Mark the originating `dKind = 1` check at `hitF.key` with `dSpill = true` (bit 6 = `0x40`)
                -- AND ensure `spills[hitIdx]` was populated at `hitF.key`!
                let dec2 :=
                  if hitF.key != noneId && 8 * hitF.key.toNat + 8 ≤ dec1.size then
                    let oldD := baReadU64LE dec1 (8 * hitF.key.toNat)
                    baWriteU64LE dec1 (8 * hitF.key.toNat) (oldD ||| 0x40)
                  else dec1
                let abs' := st0.abs.setWin h hitF
                ({ st0 with abs := abs', dec := dec2, lastH := h }, pIdx)
              else
                -- Emit a `dKind = 1` window check, coalescing intra-block lookahead + cross-dominator `grow`!
                let lo0 : Int64 := v.off + i16ToI64 origOff
                let hi0 : Int64 := lo0 + Int64.ofNat bytes
                let (a1, z1, wr1) := coalesceIntraBlockSpan previews pIdx v.id lo0 hi0 isSt
                let g := if 8 * cur + 8 ≤ grow.size then baReadU64LE grow (8 * cur) else 0
                let (a2, z2, wr2) : Int64 × Int64 × Bool :=
                  if g != 0 then
                    let gLo := lo0 - Int64.ofNat (g &&& (0xffff : UInt64)).toNat
                    let gHi := lo0 + Int64.ofNat ((g >>> 16) &&& (0xffff : UInt64)).toNat
                    let gWr := ((g >>> 32) &&& (1 : UInt64)) == (1 : UInt64)
                    let candA := if gLo < a1 then gLo else a1
                    let candZ := if gHi > z1 then gHi else z1
                    let spI := candZ.toInt - candA.toInt
                    if 0 ≤ spI && spI ≤ maxElideSpan.toInt then (candA, candZ, wr1 || gWr)
                    else (a1, z1, wr1)
                  else (a1, z1, wr1)
                -- In pre-pass (`!final`), notify any earlier dominator check on `v.id` if growing it covers `[lo0, hi0)`
                let want' :=
                  if !final then
                    let gf := findGrowableFact st0.abs v.id
                    if gf.isActive && gf.key != noneId && 8 * gf.key.toNat + 8 ≤ st0.want.size then
                      let uLo := if lo0.toInt < gf.anchorOff.toInt then lo0.toInt else gf.anchorOff.toInt
                      let gfHiI := gf.anchorOff.toInt + (gf.span.toNat : Int)
                      let uHi := if hi0.toInt > gfHiI then hi0.toInt else gfHiI
                      if 0 ≤ uHi - uLo && uHi - uLo ≤ maxElideSpan.toInt then
                        let oldW := baReadU64LE st0.want (8 * gf.key.toNat)
                        let oldL := (oldW &&& (0xffff : UInt64)).toNat
                        let oldR := ((oldW >>> 16) &&& (0xffff : UInt64)).toNat
                        let oldWr := ((oldW >>> 32) &&& (1 : UInt64)) == (1 : UInt64)
                        let reqL := (gf.ownOff.toInt - uLo).toNat
                        let reqR := (uHi - gf.ownOff.toInt).toNat
                        let newL := Nat.max oldL reqL
                        let newR := Nat.max oldR reqR
                        let newWr := oldWr || isSt
                        if newL + newR ≤ maxElideSpan.toInt.toNat then
                          let wWord : UInt64 :=
                            (newL.toUInt64 &&& (0xffff : UInt64)) |||
                            ((newR.toUInt64 &&& (0xffff : UInt64)) <<< 16) |||
                            ((if newWr then (1 : UInt64) else 0) <<< 32)
                          baWriteU64LE st0.want (8 * gf.key.toNat) wWord
                        else st0.want
                      else st0.want
                    else st0.want
                  else st0.want
                let minI : Int := a2.toInt - v.off.toInt
                let spanI : Int := z2.toInt - a2.toInt
                let deltaI : Int := lo0.toInt - a2.toInt
                if -2147483648 ≤ minI && minI ≤ 2147483647 &&
                   0 < spanI && spanI < 256 && 0 ≤ deltaI && deltaI + (bytes : Int) ≤ spanI then
                  let min32 : Int32 := Int32.ofInt minI
                  let anchorOff : Int64 := v.off + i32ToI64 min32
                  if (lo0 - anchorOff) == (UInt64.ofNat deltaI.toNat).toInt64 then
                    let word := pickSpillWord st0.abs
                    let spillNow : Bool := word < 4
                    let h : UInt8 :=
                      if !st0.abs.win0.isActive then 0
                      else if !st0.abs.win1.isActive then 1
                      else 1 - st0.lastH
                    let span16 : UInt16 := spanI.toNat.toUInt16
                    let delta16 : UInt16 := deltaI.toNat.toUInt16
                    let d := enc 1 h word spillNow wr2 span16 delta16 min32
                    let dec' := baWriteU64LE st0.dec (8 * cur) d
                    let newF : ElideFact := {
                      id := v.id, anchorOff := anchorOff, span := spanI.toNat.toUInt32,
                      wr := wr2, key := cur.toUInt32, ownOff := lo0, blk := blk, word := word
                    }
                    let abs1 := (st0.abs.setWin h newF).setSpillIf spillNow word newF
                    ({ st0 with abs := abs1, dec := dec', want := want', lastH := h }, pIdx)
                  else ({ st0 with want := want' }, pIdx)
                else ({ st0 with want := want' }, pIdx)
          else (st0, prevIdx)
        let (regs', next') := stepPlannerVal ir.version op st1.abs.regs st1.nextId
        let st2 := { st1 with abs := { st1.abs with regs := regs' }, nextId := next' }
        planBlockSlotsLoop ir blk ep previews grow final fuel (cur + op.slotStride) nextPrevIdx st2
    else (st, true)

/-- Scan block `[sp, ep)` to collect static intra-function CFG successors `(s0, s1)` and whether
    the block contains any window-allocating memory op or non-fast op (`hasMemOrStop`). -/
private def scanElideBlockEdges (ir : PackedIrProg) (cfg : CfgSummary) :
    Nat → Nat → Nat → Bool → UInt32 × UInt32 × Bool
  | 0, _, endPc, hm => (cfg.blockOfPc endPc, noBlockId, hm)
  | fuel + 1, cur, endPc, hm =>
    if cur < endPc then
      let op := ir.getSlot cur
      let rawGaps := ir.cfg.enableStackFrameGaps
      let (isMem, _, _, _, _) := extractElideMemOp rawGaps op
      let hm' := hm || isMem || !isFastSupportedOp rawGaps op
      if !isFastSupportedOp rawGaps op then
        (noBlockId, noBlockId, true)
      else
        let nextPc := cur + op.slotStride
        match op with
        | .ja off =>
          (cfg.blockOfPc (jumpTargetPc cur off), noBlockId, hm')
        | .jcc64Imm _ _ off _ | .jcc32Imm _ _ off _
        | .jcc64Reg _ _ _ off | .jcc32Reg _ _ _ off =>
          let s0 := cfg.blockOfPc (jumpTargetPc cur off)
          let ft := cfg.blockOfPc nextPc
          let s1 := if ft == s0 then noBlockId else ft
          (s0, s1, hm')
        | .exit =>
          (noBlockId, noBlockId, hm')
        | _ =>
          scanElideBlockEdges ir cfg fuel nextPc endPc hm'
    else
      (cfg.blockOfPc endPc, noBlockId, hm)

/-- Meet two `ElideFact`s across CFG join predecessors (keeping the fact iff both match identically). -/
@[inline] private def meetFact (a b : ElideFact) : ElideFact :=
  if a.isActive && b.isActive && a.sameSpec b && a.key == b.key && a.word == b.word then a else {}

/-- Compute block entry `ElideAbsState` at block `b` from visited RPO predecessors / `idom[b]`:
    - At `entryBlk` (or any root `d == noBlockId`): fresh root registers (`r10 = ⟨idFrame, 0⟩` at `entryBlk`).
    - When all static predecessors `p` of `b` have already exited on the fast path (`allPredsReady`):
      exact meet across all predecessors `p` (preserving `win0`, `win1`, `spills[0..3]`, and affine
      `regs[0..10]` across diamonds like `B0 → B1 → B2` and `B0 → B2`!).
    - At a loop header (`!allPredsReady`, `d = idom[b] < nb`): inherit registers in `domCleanMask[b]`
      from `blkOut[d]` (assigning fresh IDs to modified loop registers, including `r10` if modified!)
      with empty window/spill assumptions so back-edges always satisfy `certEntails`. -/
private def computeBlockEntryAbs (nb : Nat) (entryBlk : UInt32) (dom : RpoDomInfo)
    (preds : CsrPreds) (blkDone : BitSet) (blkOut : Array ElideAbsState)
    (b : Nat) (nextIdIn : UInt32) : ElideAbsState × UInt32 :=
  if b == entryBlk.toNat then
    (mkEntryRootAbs, bumpNextId (nextIdIn + 16))
  else
    let d := dom.getIdom b
    let eStart := preds.edgeStart b
    let eEnd := preds.edgeEnd b
    if d == noBlockId || d.toNat ≥ nb || eStart ≥ eEnd then
      let (regs, next') := freshDefsByMask allRegsMask (Array.replicate 11 {}) nextIdIn
      ({ regs := regs }, next')
    else
      let allPredsReady :=
        forRangeFrom eStart eEnd true fun k ok =>
          let p := preds.edgeAt k
          ok && decide (p < nb) && blkDone.test p
      if allPredsReady then
        let p0 := preds.edgeAt eStart
        let baseOut := blkOut[p0]!
        let (regs, next') :=
          forRange 11 (Array.replicate 11 ({} : ElideVal), nextIdIn) fun r (arr, nxt) =>
            let v0 := baseOut.getReg r.toUInt8
            let sameAll :=
              v0.id != noneId &&
              forRangeFrom (eStart + 1) eEnd true fun k ok =>
                let p := preds.edgeAt k
                ok && (blkOut[p]!.getReg r.toUInt8 == v0)
            if sameAll then (arr.set! r v0, nxt)
            else (arr.set! r ⟨nxt, 0⟩, bumpNextId nxt)
        let (w0, w1, sp0, sp1, sp2, sp3) :=
          forRangeFrom (eStart + 1) eEnd
            (baseOut.win0, baseOut.win1, baseOut.spills.s0, baseOut.spills.s1, baseOut.spills.s2, baseOut.spills.s3)
            fun k (a0, a1, s0, s1, s2, s3) =>
              let po := blkOut[preds.edgeAt k]!
              (meetFact a0 po.win0, meetFact a1 po.win1,
               meetFact s0 po.spills.s0, meetFact s1 po.spills.s1,
               meetFact s2 po.spills.s2, meetFact s3 po.spills.s3)
        ({ regs := regs, win0 := w0, win1 := w1, spills := { s0 := sp0, s1 := sp1, s2 := sp2, s3 := sp3 } }, next')
      else
        -- Loop header with unvisited back-edge: keep `domCleanMask[b]` registers from `blkOut[d]`
        let dn := d.toNat
        if blkDone.test dn then
          let dOut := blkOut[dn]!
          let cleanM := dom.getDomCleanMask b
          let (regs, next') :=
            forRange 11 (Array.replicate 11 ({} : ElideVal), nextIdIn) fun r (arr, nxt) =>
              let v := dOut.getReg r.toUInt8
              if ((cleanM &&& ((1 : UInt16) <<< r.toUInt16)) != 0) && v.id != noneId then
                (arr.set! r v, nxt)
              else
                (arr.set! r ⟨nxt, 0⟩, bumpNextId nxt)
          ({ regs := regs }, next')
        else
          let (regs, next') := freshDefsByMask allRegsMask (Array.replicate 11 {}) nextIdIn
          ({ regs := regs }, next')

/-- Single RPO sweep over all basic blocks (`final = false` collects cross-dominator `want` growth;
    `final = true` emits final 64-bit `dec` slab + per-slot `slotAbs` & `slotActive`). -/
private def runElideRpoSweep (ir : PackedIrProg) (cfg : CfgSummary) (dom : RpoDomInfo)
    (preds : CsrPreds) (entryBlk : UInt32) (grow : ByteArray) (final : Bool) : ElidePlan × ByteArray :=
  let nb := cfg.numBlocks
  let ns := ir.numSlots
  let initWalk : PlannerWalkState := {
    abs        := {}
    lastH      := 0
    nextId     := 16
    dec        := zeroByteArray (8 * ns)
    want       := if final then ByteArray.empty else zeroByteArray (8 * ns)
    slotAbs    := Array.replicate ns {}
    slotActive := BitSet.empty ns
  }
  let (finWalk, _, _) :=
    forRange nb (initWalk, BitSet.empty nb, Array.replicate nb ({} : ElideAbsState))
      fun rpoIdx (ws, blkDone, blkOut) =>
        let b := (dom.getRpoBlock rpoIdx).toNat
        if b < nb && b < cfg.blockStart.size && b < cfg.blockEnd.size then
          let sp := cfg.blockStart[b]!.toNat
          let ep := cfg.blockEnd[b]!.toNat
          let (inAbs, next1) := computeBlockEntryAbs nb entryBlk dom preds blkDone blkOut b ws.nextId
          let previews := collectBlockPreviewsLoop ir ep (ep - sp) sp inAbs.regs next1 #[]
          let (ws', completed) :=
            planBlockSlotsLoop ir b.toUInt32 ep previews grow final (ep - sp) sp 0
              { ws with abs := inAbs, nextId := next1 }
          let blkDone' := if completed then blkDone.set b else blkDone
          let blkOut' := if completed then blkOut.set! b ws'.abs else blkOut
          (ws', blkDone', blkOut')
        else (ws, blkDone, blkOut)
  ({ dec := finWalk.dec, slotAbs := finWalk.slotAbs, slotActive := finWalk.slotActive }, finWalk.want)

/-- **Total 1-Pass RPO-Dominator Check-Elision Planner (`planElide`):**
    Reuses `DomWindowHoist.computeRpoIdom` over `(ir, cfg, flow)` in flat unboxed `ByteArray` slabs
    with `0` `partial`, `0` `for ... in`, `0` `Array (Option ...)`, and `0%` cold-block duplication. -/
def planElide (ir : PackedIrProg) (cfg : CfgSummary) (flow : ExactFlow) : ElidePlan :=
  if ir.cfg.enableStackFrameGaps || cfg.numBlocks == 0 || ir.numSlots == 0 then
    emptyElidePlan ir
  else
    let nb := cfg.numBlocks
    let dom := computeRpoIdom ir cfg flow
    let entryBlk := cfg.blockOfPc ir.entryPc
    let succ0Init := fillU32Loop noBlockId nb 0 (zeroByteArray (4 * nb))
    let succ1Init := fillU32Loop noBlockId nb 0 (zeroByteArray (4 * nb))
    let bound := min nb (min cfg.blockStart.size cfg.blockEnd.size)
    let (succ0, succ1) :=
      forRange bound (succ0Init, succ1Init) fun b (s0B, s1B) =>
        let sp := cfg.blockStart[b]!.toNat
        let ep := cfg.blockEnd[b]!.toNat
        let (s0, s1, _) := scanElideBlockEdges ir cfg (ep - sp) sp ep false
        (baWriteU32LE s0B (4 * b) s0, baWriteU32LE s1B (4 * b) s1)
    let s0Fn (b : Nat) : Nat :=
      let s := baReadU32LE succ0 (4 * b)
      if s != noBlockId && s.toNat < nb then s.toNat else nb
    let s1Fn (b : Nat) : Nat :=
      let s := baReadU32LE succ1 (4 * b)
      if s != noBlockId && s.toNat < nb then s.toNat else nb
    let preds := CsrPreds.build2 nb s0Fn s1Fn
    let (_, grow) := runElideRpoSweep ir cfg dom preds entryBlk ByteArray.empty false
    let (plan, _) := runElideRpoSweep ir cfg dom preds entryBlk grow true
    plan

/-- Convenience planner entry point building `CfgSummary` and `ExactFlow` for `ir`. -/
def planElideOf (ir : PackedIrProg) : ElidePlan :=
  let cfg := buildCfgSummary ir
  let flow := buildExactFlow ir cfg
  planElide ir cfg flow

/-! ## 3. Decidable Certificate Checker (`checkElide`) & Certified Planner (`checkedElide`) -/

/-- Check whether `dst` is a valid entry-root abstract state (zero pre-assumed window/spill facts,
    and every tracked register has `off == 0`, `id != idConst`, and a pairwise-distinct `id`). -/
def isEntryRootCert (dst : ElideAbsState) : Bool :=
  !dst.win0.isActive && !dst.win1.isActive &&
  !dst.spills.s0.isActive && !dst.spills.s1.isActive &&
  !dst.spills.s2.isActive && !dst.spills.s3.isActive &&
  forRange 11 true fun r ok =>
    let dv := dst.getReg r.toUInt8
    ok && (dv.id == noneId ||
      (dv.id != idConst && dv.off == 0 && !dst.otherRegUsesId r dv.id))

/-- Check that abstract state `src` entails `dst` across a CFG / slot transition:
    - Each active fact in `dst` (`win0`, `win1`, `spills[0..3]`) is active in `src` with `sameSpec`.
    - Each tracked register `r < 11` in `dst` either matches `src.getReg r` identically OR is a
      freshly rebound SSA root (`dv.id != idConst && dv.off == 0` occurring in no other register
      and no active fact of `dst`). -/
def certEntails (src dst : ElideAbsState) : Bool :=
  let factOk (sf df : ElideFact) : Bool :=
    !df.isActive || (sf.isActive && sf.sameSpec df)
  factOk src.win0 dst.win0 &&
  factOk src.win1 dst.win1 &&
  factOk src.spills.s0 dst.spills.s0 &&
  factOk src.spills.s1 dst.spills.s1 &&
  factOk src.spills.s2 dst.spills.s2 &&
  factOk src.spills.s3 dst.spills.s3 &&
  forRange 11 true fun r ok =>
    let dv := dst.getReg r.toUInt8
    let sv := src.getReg r.toUInt8
    ok && (dv.id == noneId ||
      (sv == dv && !forRange 11 false fun r' acc =>
        let dv' := dst.getReg r'.toUInt8
        acc || (decide (r' ≠ r) && dv'.id == dv.id && src.getReg r'.toUInt8 != dv')) ||
      (sv != dv && dv.id != idConst && dv.off == 0 &&
       !dst.otherRegUsesId r dv.id && !dst.anyFactUsesId dv.id))

/-- Check a successor PC edge from post-op abstract state `absAfter`. -/
@[inline] def checkNextEdge (ir : PackedIrProg) (plan : ElidePlan) (tgt : Nat)
    (absAfter : ElideAbsState) : Bool :=
  if tgt ≥ ir.numSlots then true
  else if !plan.slotActive.test tgt then true
  else if tgt < plan.slotAbs.size then
    certEntails absAfter plan.slotAbs[tgt]!
  else false

/-- Abstract register transfer verified by `checkSlotAt` for `.alu64Imm`. -/
def absAfterAlu64Imm (ver : Version) (abs : ElideAbsState) (aop : AluOp) (dst : Reg) (imm : Int32) :
    ElideAbsState :=
  match aop with
  | .mov => abs.setReg dst ⟨idConst, i32ToI64 imm⟩
  | .add =>
    let v := abs.getReg dst
    if v.id != noneId then abs.setReg dst ⟨v.id, v.off + i32ToI64 imm⟩
    else abs.setReg dst {}
  | .sub =>
    if !ver.swapSubImm then
      let v := abs.getReg dst
      if v.id != noneId then abs.setReg dst ⟨v.id, v.off - i32ToI64 imm⟩
      else abs.setReg dst {}
    else abs.setReg dst {}
  | _ => abs.setReg dst {}

/-- Abstract register transfer verified by `checkSlotAt` for `.alu64Reg`. -/
def absAfterAlu64Reg (abs : ElideAbsState) (aop : AluOp) (dst src : Reg) : ElideAbsState :=
  match aop with
  | .mov => abs.setReg dst (abs.getReg src)
  | .add =>
    let a := abs.getReg dst
    let b := abs.getReg src
    if b.id == idConst && a.id != noneId then abs.setReg dst ⟨a.id, a.off + b.off⟩
    else if a.id == idConst && b.id != noneId then abs.setReg dst ⟨b.id, a.off + b.off⟩
    else abs.setReg dst {}
  | _ => abs.setReg dst {}

/-- Check a memory access decision `d` (`dKind ∈ {0, 1, 2, 3}`) at `pc`. -/
def checkMemDecision (ir : PackedIrProg) (plan : ElidePlan) (pc : Nat) (abs : ElideAbsState)
    (d : UInt64) (w : MemWidth) (base : Reg) (origOff : Int16) (isStore : Bool)
    (loadDst : Option Reg) : Bool :=
  let kind := dKind d
  if kind == 0 then true
  else
    let dstOk : Bool := match loadDst with | some dst => decide (dst.toNat < 11) | none => true
    let finish (abs1 : ElideAbsState) : Bool :=
      let abs2 := match loadDst with | some dst => abs1.setReg dst {} | none => abs1
      checkNextEdge ir plan (pc + 1) abs2
    let v := abs.getReg base
    let h := dH d
    let delta := dDelta d
    dstOk && decide (base.toNat < 11) &&
    if kind == 1 then
      let word := dWord d
      let spill := dSpill d
      let wr := dWr d
      let span := dSpan d
      let min32 := dMin d
      let anchorOff := v.off + i32ToI64 min32
      let newF : ElideFact := { id := v.id, anchorOff := anchorOff, span := span, wr := wr }
      (v.id != noneId) && (!isStore || wr) &&
      decide (delta.toNat + w.bytes.toNat ≤ span.toNat) &&
      ((v.off + i16ToI64 origOff) - anchorOff == (UInt64.ofNat delta.toNat).toInt64) &&
      finish ((abs.setWin h newF).setSpillIf spill word newF)
    else if kind == 2 then
      let f := abs.getWin h
      (v.id != noneId) && f.isActive && (v.id == f.id) && (!isStore || f.wr) &&
      decide (delta.toNat + w.bytes.toNat ≤ f.span.toNat) &&
      ((v.off + i16ToI64 origOff) - f.anchorOff == (UInt64.ofNat delta.toNat).toInt64) &&
      finish abs
    else
      -- `kind == 3`
      let word := dWord d
      let f := abs.spills.get word
      decide (word < 4) && (v.id != noneId) && f.isActive && (v.id == f.id) &&
      (!isStore || f.wr) &&
      decide (delta.toNat + w.bytes.toNat ≤ f.span.toNat) &&
      ((v.off + i16ToI64 origOff) - f.anchorOff == (UInt64.ofNat delta.toNat).toInt64) &&
      finish (abs.setWin h f)

/-- Check one active fast-path slot `pc < ir.numSlots`. -/
def checkSlotAt (ir : PackedIrProg) (plan : ElidePlan) (pc : Nat) : Bool :=
  if pc ≥ plan.slotAbs.size then false
  else
    let abs := plan.slotAbs[pc]!
    let op := ir.getSlot pc
    let d := plan.at pc
    match op with
    | .alu64Imm aop dst imm =>
      dst.toNat < 11 && checkNextEdge ir plan (pc + 1) (absAfterAlu64Imm ir.version abs aop dst imm)
    | .alu64Reg aop dst src =>
      dst.toNat < 11 && src.toNat < 11 &&
      checkNextEdge ir plan (pc + 1) (absAfterAlu64Reg abs aop dst src)
    | .alu32Imm _ dst _ | .endian _ dst =>
      dst.toNat < 11 && checkNextEdge ir plan (pc + 1) (abs.setReg dst {})
    | .alu32Reg _ dst src =>
      dst.toNat < 11 && src.toNat < 11 && checkNextEdge ir plan (pc + 1) (abs.setReg dst {})
    | .lddw dst imm64 =>
      dst.toNat < 11 &&
      checkNextEdge ir plan (pc + 2) (abs.setReg dst ⟨idConst, Int64.ofUInt64 imm64⟩)
    | .frameBump delta =>
      let v := abs.getReg 10
      let abs' := if v.id != noneId then abs.setReg 10 ⟨v.id, v.off + i32ToI64 delta⟩ else abs.setReg 10 {}
      checkNextEdge ir plan (pc + 1) abs'
    | .macroOp .leaImm64 spanSlots cuTaken _ r0 r1 _ _ arg0 _ =>
      let span := if spanSlots == 0 then 1 else spanSlots.toNat
      let ct := decodeMacroCu cuTaken
      r0.toNat < 11 && r1.toNat < 11 && decide (ct ≤ 16) &&
      let v := abs.getReg r1
      let disp := i32ToI64 (Int32.ofUInt32 arg0)
      let abs' := if v.id != noneId then abs.setReg r0 ⟨v.id, v.off + disp⟩ else abs.setReg r0 {}
      checkNextEdge ir plan (pc + span) abs'
    | .ja off =>
      checkNextEdge ir plan (jumpTargetPc pc off) abs
    | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
      checkNextEdge ir plan (jumpTargetPc pc off) abs && checkNextEdge ir plan (pc + 1) abs
    | .exit => true
    | .ldx w dst base origOff | .fastWinLoad _ w dst base origOff _ =>
      checkMemDecision ir plan pc abs d w base origOff false (some dst)
    | .stx w base _ origOff | .fastWinStoreReg _ w base _ origOff _
    | .stImm w base origOff _ | .fastWinStoreImm _ w base origOff _ _ =>
      checkMemDecision ir plan pc abs d w base origOff true none
    | _ =>
      -- Any other op (`callImm`, `callSyscall`, `callReg`, etc.) hands over cleanly at `ObservePt`!
      true

/-- **Decidable Certificate Checker (`checkElide`):**
    Verifies in `O(numSlots)` time that `ir` has contiguous frames (`!enableStackFrameGaps`),
    `ir.entryPc` (if active) starts from an unconstrained `isEntryRootCert`, and every active
    fast-path slot satisfies `checkSlotAt`. -/
def checkElide (ir : PackedIrProg) (plan : ElidePlan) : Bool :=
  !ir.cfg.enableStackFrameGaps &&
  (plan.slotAbs.size == ir.numSlots) &&
  decide (8 * ir.numSlots ≤ plan.dec.size) &&
  (if ir.entryPc < ir.numSlots && plan.slotActive.test ir.entryPc then
     isEntryRootCert plan.slotAbs[ir.entryPc]!
   else true) &&
  forRange ir.numSlots true fun pc ok =>
    ok && (!plan.slotActive.test pc || checkSlotAt ir plan pc)

/-- **Certified Dominator Check-Elision Planner (`checkedElide`):**
    Runs `planElideOf ir`, checks it via `checkElide`, and falls back to `emptyElidePlan ir`
    only if `ir.cfg.enableStackFrameGaps` is enabled or a check fails. -/
def checkedElide (ir : PackedIrProg) : ElidePlan :=
  let p := planElideOf ir
  if checkElide ir p then p else emptyElidePlan ir

private theorem bitSet_empty_test_false (n i : Nat) : (BitSet.empty n).test i = false := by
  unfold BitSet.empty BitSet.test
  dsimp only
  split
  · rw [Trjitt.Ir.zeroByteArray_get!]
    have h0 : ((0 : UInt8) >>> (i % 8).toUInt8) = 0 := by
      apply UInt8.eq_of_toBitVec_eq; simp
    rw [h0]; rfl
  · rfl

theorem checkElide_emptyElidePlan (ir : PackedIrProg)
    (hnoGaps : ir.cfg.enableStackFrameGaps = false) :
    checkElide ir (emptyElidePlan ir) = true := by
  unfold checkElide emptyElidePlan
  have hsz : (zeroByteArray (8 * ir.numSlots)).size = 8 * ir.numSlots :=
    zeroByteArray_size (8 * ir.numSlots)
  have hfor : ∀ rem start,
      forRangeGo (fun (_ : Nat) (ok : Bool) => ok) rem start true = true := by
    intro rem
    induction rem with
    | zero => intro _; rfl
    | succ r ih => intro s; unfold forRangeGo; exact ih (s + 1)
  simp [hnoGaps, hsz, bitSet_empty_test_false, forRange, hfor]

theorem checkedElide_valid (ir : PackedIrProg)
    (hnoGaps : ir.cfg.enableStackFrameGaps = false) :
    checkElide ir (checkedElide ir) = true := by
  unfold checkedElide
  dsimp only
  split
  · assumption
  · exact checkElide_emptyElidePlan ir hnoGaps

/-! ## 4. Target-Independent Dominator-Window Machine & Shared Cold Deopt Stepper -/

/-- Unboxed 4-slot runtime `LiveWindow` scratch spill bank (`0` `Array (Option ...)`!). -/
structure ElideSpills where
  s0 : Option LiveWindow := none
  s1 : Option LiveWindow := none
  s2 : Option LiveWindow := none
  s3 : Option LiveWindow := none
  deriving Repr, BEq, DecidableEq, Inhabited

namespace ElideSpills

@[inline] def get (sp : ElideSpills) (w : UInt8) : Option LiveWindow :=
  match w with
  | 0 => sp.s0
  | 1 => sp.s1
  | 2 => sp.s2
  | 3 => sp.s3
  | _ => none

@[inline] def set (sp : ElideSpills) (w : UInt8) (lw : Option LiveWindow) : ElideSpills :=
  match w with
  | 0 => { sp with s0 := lw }
  | 1 => { sp with s1 := lw }
  | 2 => { sp with s2 := lw }
  | 3 => { sp with s3 := lw }
  | _ => sp

end ElideSpills

/-- In-flight multi-tick macro state (for `.macroOp .leaImm64` with `cuTaken ≥ 2`). -/
structure ElidePending where
  rem     : Nat
  nextVm  : VmState
  shortVm : Nat → VmState
  elapsed : Nat

/-- Runtime state of the target-independent dominator-window execution machine, carrying
    persistent `win0`, `win1`, and `4` spill slots across dominated CFG edges. -/
structure ElideState where
  vm          : VmState
  win0        : Option LiveWindow := none
  win1        : Option LiveWindow := none
  spills      : ElideSpills       := {}
  pending     : Option ElidePending := none
  halted      : Option ExitCode   := none
  enteredFast : Bool              := true

namespace ElideState

@[inline] def getWin (s : ElideState) (h : UInt8) : Option LiveWindow :=
  if h == 0 then s.win0 else s.win1

@[inline] def setWin (s : ElideState) (h : UInt8) (lw : Option LiveWindow) : ElideState :=
  if h == 0 then { s with win0 := lw } else { s with win1 := lw }

@[inline] def setSpillIf (s : ElideState) (spill : Bool) (word : UInt8) (lw : Option LiveWindow) :
    ElideState :=
  if spill && word < 4 then { s with spills := s.spills.set word lw } else s

@[inline] def isObservePt (s : ElideState) : Prop :=
  s.pending.isNone = true

def toStepOutcome (s : ElideState) : StepOutcome :=
  match s.halted with
  | some c => .halt c s.vm
  | none =>
    match s.pending with
    | some p => .halt .outOfCompute (p.shortVm p.elapsed)
    | none   => .halt .outOfCompute s.vm

end ElideState

/-- Initialize `ElideState` at guest state `vm` (entering fast path iff `vm.pc == ir.entryPc` and `11 ≤ vm.regs.size`,
    and `!ir.cfg.enableStackFrameGaps`). -/
@[inline] def elideInit (ir : PackedIrProg) (vm : VmState) : ElideState where
  vm          := vm
  enteredFast := !ir.cfg.enableStackFrameGaps && (vm.pc == ir.entryPc) && decide (11 ≤ vm.regs.size)

/-- Execute a memory load on `ElideState` under 64-bit decision word `d`:
    - `dKind = 1`: checks `[base + dMin, base + dMin + dSpan)` via `checkWindow`; returns `none`
      (clean `ObservePt` handover!) on window miss, else reads directly from `hostOff + dDelta`!
    - `dKind = 2`: reuses `win0`/`win1` directly at `hostOff + dDelta` (ZERO bounds re-check, ZERO `GuestMem.load` fallback!).
    - `dKind = 3`: reloads `spills[dWord]` into `win0`/`win1` and reads directly at `hostOff + dDelta`! -/
def execElideLoad (st : ElideState) (vm1 : VmState) (nextPc : Nat) (d : UInt64)
    (w : MemWidth) (dst base : Reg) : Option ElideState :=
  let kind := dKind d
  let h := dH d
  let delta := (dDelta d).toNat
  if kind == 1 then
    let word := dWord d
    let spill := dSpill d
    let wr := dWr d
    let span := (dSpan d).toNat
    let minOff := (dMin d).toInt
    match checkWindow vm1.mem base (vm1.getReg base) minOff span wr with
    | none => none
    | some lw =>
      if delta + w.bytes.toNat ≤ lw.span then
        let val := readRegionBytes (getRegion vm1.mem lw.region) w (lw.hostOff + delta)
        let st1 := (st.setWin h (some lw)).setSpillIf spill word (some lw)
        some { st1 with vm := { vm1.setReg dst val with pc := nextPc } }
      else none
  else if kind == 2 then
    match st.getWin h with
    | none => none
    | some lw =>
      if delta + w.bytes.toNat ≤ lw.span then
        let val := readRegionBytes (getRegion vm1.mem lw.region) w (lw.hostOff + delta)
        some { st with vm := { vm1.setReg dst val with pc := nextPc } }
      else none
  else if kind == 3 then
    let word := dWord d
    match st.spills.get word with
    | none => none
    | some lw =>
      if delta + w.bytes.toNat ≤ lw.span then
        let val := readRegionBytes (getRegion vm1.mem lw.region) w (lw.hostOff + delta)
        let st1 := st.setWin h (some lw)
        some { st1 with vm := { vm1.setReg dst val with pc := nextPc } }
      else none
  else none

/-- Execute a memory store on `ElideState` under 64-bit decision word `d` (direct `writeRegionBytes`
    at `hostOff + dDelta` on `dKind = 1, 2, 3`, returning `none` for clean deopt handover on `dKind = 1` miss). -/
def execElideStore (st : ElideState) (vm1 : VmState) (nextPc : Nat) (d : UInt64)
    (w : MemWidth) (base : Reg) (val : UInt64) : Option ElideState :=
  let kind := dKind d
  let h := dH d
  let delta := (dDelta d).toNat
  if kind == 1 then
    let word := dWord d
    let spill := dSpill d
    let wr := dWr d
    let span := (dSpan d).toNat
    let minOff := (dMin d).toInt
    if !wr then none
    else
      match checkWindow vm1.mem base (vm1.getReg base) minOff span true with
      | none => none
      | some lw =>
        if lw.writable && delta + w.bytes.toNat ≤ lw.span then
          let mem' := writeRegionBytes vm1.mem lw.region (lw.hostOff + delta) w val
          let st1 := (st.setWin h (some lw)).setSpillIf spill word (some lw)
          some { st1 with vm := { vm1 with mem := mem', pc := nextPc } }
        else none
  else if kind == 2 then
    match st.getWin h with
    | none => none
    | some lw =>
      if lw.writable && delta + w.bytes.toNat ≤ lw.span then
        let mem' := writeRegionBytes vm1.mem lw.region (lw.hostOff + delta) w val
        some { st with vm := { vm1 with mem := mem', pc := nextPc } }
      else none
  else if kind == 3 then
    let word := dWord d
    match st.spills.get word with
    | none => none
    | some lw =>
      if lw.writable && delta + w.bytes.toNat ≤ lw.span then
        let mem' := writeRegionBytes vm1.mem lw.region (lw.hostOff + delta) w val
        let st1 := st.setWin h (some lw)
        some { st1 with vm := { vm1 with mem := mem', pc := nextPc } }
      else none
  else none

/-- **1-Step Target-Independent Dominator-Elided Stepper (`elideFastStep`):**
    Carries `win0`, `win1`, and `spills` across dominated CFG edges. Stops cleanly (`none` at an
    `ObservePt`, with `0` state mutation!) whenever a `dKind = 1` check misses or an indirect
    `callReg` / `callSyscall` / uncertified edge requires crossing to `packedDeoptStep`. -/
def elideFastStep (ir : PackedIrProg) (plan : ElidePlan) : ElideState → Option ElideState
  | st =>
    if st.halted.isSome then none
    else
      match st.pending with
      | some p =>
        match p.rem with
        | 0 => some { st with vm := p.nextVm, pending := none }
        | r + 1 => some { st with pending := some { p with rem := r, elapsed := p.elapsed + 1 } }
      | none =>
        if !st.enteredFast then none
        else if st.vm.cu ≤ 0 then
          some { st with halted := some .outOfCompute }
        else if st.vm.pc ≥ ir.numSlots then
          some { st with vm := { st.vm with cu := st.vm.cu - 1 }, halted := some .executionOverrun }
        else
          let pc := st.vm.pc
          if !plan.slotActive.test pc then none
          else
            let op := ir.getSlot pc
            let d := plan.at pc
            let vm1 := { st.vm with cu := st.vm.cu - 1 }
            match op with
            | .alu64Imm aop dst imm =>
              if dst.toNat < 11 then
                match evalAlu64 ir.version aop true (vm1.getReg dst) (sext32To64 imm) with
                | none => none
                | some v => some { st with vm := { vm1.setReg dst v with pc := pc + 1 } }
              else none
            | .alu64Reg aop dst src =>
              if dst.toNat < 11 && src.toNat < 11 then
                match evalAlu64 ir.version aop false (vm1.getReg dst) (vm1.getReg src) with
                | none => none
                | some v => some { st with vm := { vm1.setReg dst v with pc := pc + 1 } }
              else none
            | .alu32Imm aop dst imm =>
              if dst.toNat < 11 then
                match evalAlu32 ir.version aop true (vm1.getReg dst) (sext32To64 imm) with
                | none => none
                | some v => some { st with vm := { vm1.setReg dst v with pc := pc + 1 } }
              else none
            | .alu32Reg aop dst src =>
              if dst.toNat < 11 && src.toNat < 11 then
                match evalAlu32 ir.version aop false (vm1.getReg dst) (vm1.getReg src) with
                | none => none
                | some v => some { st with vm := { vm1.setReg dst v with pc := pc + 1 } }
              else none
            | .endian k dst =>
              if dst.toNat < 11 then
                some { st with vm := { vm1.setReg dst (evalEndian k (vm1.getReg dst)) with pc := pc + 1 } }
              else none
            | .lddw dst imm64 =>
              if dst.toNat < 11 then
                some { st with vm := { vm1.setReg dst imm64 with pc := pc + 2 } }
              else none
            | .frameBump delta =>
              some { st with vm := { vm1.setReg 10 (vm1.getReg 10 + sext32To64 delta) with pc := pc + 1 } }
            | .macroOp .leaImm64 spanSlots cuTaken _ r0 r1 _ _ arg0 _ =>
              let span := if spanSlots == 0 then 1 else spanSlots.toNat
              let ct := decodeMacroCu cuTaken
              if r0.toNat < 11 && r1.toNat < 11 && ct ≤ 16 then
                if st.vm.cu.toInt < (ct : Int) then none
                else
                  let val := st.vm.getReg r1 + sext32To64 (Int32.ofUInt32 arg0)
                  let nextVm := { ({ st.vm with cu := st.vm.cu - Int64.ofInt ct }).setReg r0 val with pc := pc + span }
                  if ct ≤ 1 then
                    some { st with vm := nextVm }
                  else
                    let sv (j : Nat) : VmState := { st.vm with cu := st.vm.cu - Int64.ofInt j, pc := pc + j }
                    some { st with pending := some ⟨ct - 2, nextVm, sv, 1⟩ }
              else none
            | .ja off =>
              some { st with vm := { vm1 with pc := jumpTargetPc pc off } }
            | .jcc64Imm cond dst off imm =>
              let tgt := if evalJcc64 cond (vm1.getReg dst) (sext32To64 imm) then jumpTargetPc pc off else pc + 1
              some { st with vm := { vm1 with pc := tgt } }
            | .jcc64Reg cond dst src off =>
              let tgt := if evalJcc64 cond (vm1.getReg dst) (vm1.getReg src) then jumpTargetPc pc off else pc + 1
              some { st with vm := { vm1 with pc := tgt } }
            | .jcc32Imm cond dst off imm =>
              let tgt := if evalJcc32 cond (vm1.getReg dst) (sext32To64 imm) then jumpTargetPc pc off else pc + 1
              some { st with vm := { vm1 with pc := tgt } }
            | .jcc32Reg cond dst src off =>
              let tgt := if evalJcc32 cond (vm1.getReg dst) (vm1.getReg src) then jumpTargetPc pc off else pc + 1
              some { st with vm := { vm1 with pc := tgt } }
            | .exit =>
              if vm1.frames.size == 0 then
                some { st with vm := vm1, halted := some .ok }
              else none
            | .ldx w dst base _ | .fastWinLoad _ w dst base _ _ =>
              if dst.toNat < 11 && base.toNat < 11 then
                execElideLoad st vm1 (pc + 1) d w dst base
              else none
            | .stx w base src _ | .fastWinStoreReg _ w base src _ _ =>
              if base.toNat < 11 then
                execElideStore st vm1 (pc + 1) d w base (vm1.getReg src)
              else none
            | .stImm w base _ imm | .fastWinStoreImm _ w base _ _ imm =>
              if base.toNat < 11 then
                execElideStore st vm1 (pc + 1) d w base (sext32To64 imm)
              else none
            | _ => none

/-- Phase states of the **single shared cold deopt stepper** (`packedDeoptStep`), stepping
    `stepPackedIr` directly with `0%` cold-block duplication and exact sub-span fuel accounting. -/
inductive PackedPhaseState where
  | running     (st : PackedIrState)
  | pendingCont (rem : Nat) (next : PackedIrState) (shortVm : Nat → VmState) (elapsed : Nat)
  | pendingHalt (rem : Nat) (code : ExitCode) (finalVm : VmState) (shortVm : Nat → VmState) (elapsed : Nat)
  | halted      (code : ExitCode) (vm : VmState)

namespace PackedPhaseState

def toStepOutcome : PackedPhaseState → StepOutcome
  | .running st              => .halt .outOfCompute st.vm
  | .pendingCont _ _ sv el   => .halt .outOfCompute (sv el)
  | .pendingHalt _ _ _ sv el => .halt .outOfCompute (sv el)
  | .halted c vm             => .halt c vm

end PackedPhaseState

/-- **Single Shared Cold Deopt Stepper (`packedDeoptStep`):**
    Deterministic 1-tick transition over `stepPackedIr` (`runs (packedDeoptStep ir sys)`). -/
def packedDeoptStep (ir : PackedIrProg) (sys : SyscallHandler) :
    PackedPhaseState → Option PackedPhaseState
  | .running st =>
    some <| match stepPackedIr ir sys st with
      | .halt c vm'           => .halted c vm'
      | .cont st'             => .running st'
      | .contSpan 0 st' _     => .running st'
      | .contSpan (e + 1) st' sv => .pendingCont e st' sv 1
      | .haltSpan 0 c vm' _   => .halted c vm'
      | .haltSpan (e + 1) c vm' sv => .pendingHalt e c vm' sv 1
  | .pendingCont 0 st' _ _         => some (.running st')
  | .pendingCont (r + 1) st' sv el => some (.pendingCont r st' sv (el + 1))
  | .pendingHalt 0 c vm' _ _         => some (.halted c vm')
  | .pendingHalt (r + 1) c vm' sv el => some (.pendingHalt r c vm' sv (el + 1))
  | .halted _ _ => none

/-- Deterministic `PackedIrProg` computation `Comp` via `SkewSpan.runs`. -/
abbrev packedPhaseComp (ir : PackedIrProg) (sys : SyscallHandler) : Comp :=
  runs (packedDeoptStep ir sys)

/-- Project any `ElideState` onto its exact corresponding `PackedPhaseState` (`win0 = none, win1 = none`
    for `stepPackedIr`). At an `ObservePt` (`pending = none`), this is `.halted c st.vm` or
    `.running (PackedIrState.clearWins st.vm false)` with zero state corruption! -/
def ElideState.toPhaseState (st : ElideState) : PackedPhaseState :=
  match st.halted with
  | some c => .halted c st.vm
  | none =>
    match st.pending with
    | none => .running (PackedIrState.clearWins st.vm false)
    | some p => .pendingCont p.rem (PackedIrState.clearWins p.nextVm false) p.shortVm p.elapsed

/-- Fuel-bounded execution of `packedDeoptStep`, matching `packedSemantics.runState` bit-for-bit. -/
def runDeoptPhase (ir : PackedIrProg) (sys : SyscallHandler) : Nat → PackedPhaseState → StepOutcome
  | 0, ps => ps.toStepOutcome
  | fuel + 1, ps =>
    match ps with
    | .halted c vm => .halt c vm
    | _ =>
      match packedDeoptStep ir sys ps with
      | some ps' => runDeoptPhase ir sys fuel ps'
      | none     => ps.toStepOutcome

private theorem runDeoptPhase_pendingCont (ir : PackedIrProg) (sys : SyscallHandler)
    (st' : PackedIrState) (sv : Nat → VmState) :
    ∀ (rem fuel el : Nat),
      runDeoptPhase ir sys fuel (.pendingCont rem st' sv el) =
        if rem + 1 ≤ fuel then
          runDeoptPhase ir sys (fuel - (rem + 1)) (.running st')
        else
          .halt .outOfCompute (sv (el + fuel))
  | 0, 0, el => by simp [runDeoptPhase, PackedPhaseState.toStepOutcome]
  | 0, f + 1, el => by
    have hle : 0 + 1 ≤ f + 1 := by omega
    have hsub : f + 1 - (0 + 1) = f := by omega
    simp only [hle, ↓reduceIte, hsub]
    rfl
  | r + 1, 0, el => by simp [runDeoptPhase, PackedPhaseState.toStepOutcome]
  | r + 1, f + 1, el => by
    change runDeoptPhase ir sys f (.pendingCont r st' sv (el + 1)) = _
    rw [runDeoptPhase_pendingCont ir sys st' sv r f (el + 1)]
    by_cases h : r + 1 ≤ f
    · have h2 : r + 1 + 1 ≤ f + 1 := by omega
      have hsub : f - (r + 1) = f + 1 - (r + 1 + 1) := by omega
      simp only [h, h2, ↓reduceIte]
      rw [hsub]
    · have h2 : ¬ (r + 1 + 1 ≤ f + 1) := by omega
      have hadd : el + 1 + f = el + (f + 1) := by omega
      simp only [h, h2, ↓reduceIte]
      rw [hadd]

private theorem runDeoptPhase_pendingHalt (ir : PackedIrProg) (sys : SyscallHandler)
    (c : ExitCode) (vm' : VmState) (sv : Nat → VmState) :
    ∀ (rem fuel el : Nat),
      runDeoptPhase ir sys fuel (.pendingHalt rem c vm' sv el) =
        if rem + 1 ≤ fuel then
          .halt c vm'
        else
          .halt .outOfCompute (sv (el + fuel))
  | 0, 0, el => by simp [runDeoptPhase, PackedPhaseState.toStepOutcome]
  | 0, f + 1, el => by
    have hle : 0 + 1 ≤ f + 1 := by omega
    simp only [hle, ↓reduceIte]
    unfold runDeoptPhase
    dsimp only [packedDeoptStep]
    cases f <;> rfl
  | r + 1, 0, el => by simp [runDeoptPhase, PackedPhaseState.toStepOutcome]
  | r + 1, f + 1, el => by
    unfold runDeoptPhase
    dsimp only [packedDeoptStep]
    rw [runDeoptPhase_pendingHalt ir sys c vm' sv r f (el + 1)]
    by_cases h : r + 1 ≤ f
    · have h2 : r + 1 + 1 ≤ f + 1 := by omega
      simp only [h, h2, ↓reduceIte]
    · have h2 : ¬ (r + 1 + 1 ≤ f + 1) := by omega
      have hadd : el + 1 + f = el + (f + 1) := by omega
      simp only [h, h2, ↓reduceIte]
      rw [hadd]

/-- **Exact Operational Equivalence of `runDeoptPhase` and `packedSemantics.runState`:** -/
theorem runDeoptPhase_eq_runState (ir : PackedIrProg) (sys : SyscallHandler) :
    ∀ (fuel : Nat) (st : PackedIrState),
      runDeoptPhase ir sys fuel (.running st) = packedSemantics.runState ir sys fuel st := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro st
    cases fuel with
    | zero =>
      rw [PackedSemantics.runState]
      rfl
    | succ f =>
      rw [PackedSemantics.runState]
      dsimp only [packedSemantics, runDeoptPhase, packedDeoptStep]
      cases hstep : stepPackedIr ir sys st with
      | halt c vm' =>
        cases f <;> rfl
      | cont st' =>
        exact ih f (Nat.lt_succ_self f) st'
      | contSpan extra st' sv =>
        cases extra with
        | zero =>
          simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
          exact ih f (Nat.lt_succ_self f) st'
        | succ e =>
          rw [runDeoptPhase_pendingCont]
          by_cases hle : e + 1 ≤ f
          · simp only [hle, ↓reduceIte]
            exact ih (f - (e + 1)) (by omega) st'
          · simp only [hle, ↓reduceIte, Nat.one_add]
      | haltSpan extra c vm' sv =>
        cases extra with
        | zero =>
          simp only [Nat.zero_le, ↓reduceIte]
          cases f <;> rfl
        | succ e =>
          rw [runDeoptPhase_pendingHalt]
          by_cases hle : e + 1 ≤ f
          · simp [hle]
          · simp [hle, Nat.one_add]

/-! ### 4.1 Semantic Soundness of `checkElide` (`CapMatchesFact`, `AbsInv`, `checkedElide_sound`) -/

/-- Semantic capability invariant linking a certified `ElideFact` under ghost SSA valuation `E`
    to a live runtime `LiveWindow` `lw` over `vm.mem` (independent of subsequent mutations to `vm.regs`!). -/
def CapMatchesFact (E : UInt32 → UInt64) (vm : VmState) (f : ElideFact) (lw : LiveWindow) : Prop :=
  let winStart := E f.id + f.anchorOff.toUInt64
  f.id ≠ noneId ∧
  lw.baseVal + sextInt64 lw.minOff = winStart ∧
  lw.span = f.span.toNat ∧
  lw.writable = f.wr ∧
  lw.span < UInt64.size ∧
  winStart.toNat + lw.span < UInt64.size ∧
  (getRegion vm.mem lw.region).offsetOf winStart (UInt64.ofNat lw.span) = some lw.hostOff ∧
  (lw.writable = true → (getRegion vm.mem lw.region).writable = true ∧ lw.region ≠ .rodata) ∧
  (match lw.region with
   | .stack  => True
   | .input  => regionDisjoint vm.mem.stack winStart lw.span = true
   | .heap   => regionDisjoint vm.mem.stack winStart lw.span = true ∧
                regionDisjoint vm.mem.input winStart lw.span = true
   | .rodata => regionDisjoint vm.mem.stack winStart lw.span = true ∧
                regionDisjoint vm.mem.input winStart lw.span = true ∧
                regionDisjoint vm.mem.heap  winStart lw.span = true)

private theorem memRegion_offsetOf_layout {r1 r2 : MemRegion} {vaddr len : UInt64}
    (hv : r1.vaddr = r2.vaddr) (hsz : r1.data.size = r2.data.size) :
    r1.offsetOf vaddr len = r2.offsetOf vaddr len := by
  unfold MemRegion.offsetOf; rw [hv, hsz]

private theorem regionDisjoint_layout {r1 r2 : MemRegion} {winStart : UInt64} {span : Nat}
    (hv : r1.vaddr = r2.vaddr) (hsz : r1.data.size = r2.data.size) :
    regionDisjoint r1 winStart span = regionDisjoint r2 winStart span := by
  unfold regionDisjoint; rw [hv, hsz]

theorem capMatchesFact_of_memLayoutEq {E : UInt32 → UInt64} {vm1 vm2 : VmState}
    {f : ElideFact} {lw : LiveWindow}
    (hc : CapMatchesFact E vm1 f lw) (hlay : MemLayoutEq vm1.mem vm2.mem) :
    CapMatchesFact E vm2 f lw := by
  unfold CapMatchesFact at hc ⊢
  rcases hc with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rcases hlay with ⟨s1, s2, s3, i1, i2, i3, p1, p2, p3, r1, r2, r3⟩
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_, ?_⟩
  · cases hr : lw.region
    · rw [hr] at h7; exact (memRegion_offsetOf_layout s1 s2).symm.trans h7
    · rw [hr] at h7; exact (memRegion_offsetOf_layout i1 i2).symm.trans h7
    · rw [hr] at h7; exact (memRegion_offsetOf_layout p1 p2).symm.trans h7
    · rw [hr] at h7; exact (memRegion_offsetOf_layout r1 r2).symm.trans h7
  · intro hw
    obtain ⟨hw1, hw2⟩ := h8 hw
    refine ⟨?_, hw2⟩
    cases hr : lw.region
    · rw [hr] at hw1; exact s3.symm.trans hw1
    · rw [hr] at hw1; exact i3.symm.trans hw1
    · rw [hr] at hw1; exact p3.symm.trans hw1
    · rw [hr] at hw1; exact r3.symm.trans hw1
  · cases hr : lw.region
    · trivial
    · rw [hr] at h9; exact (regionDisjoint_layout s1 s2).symm.trans h9
    · rw [hr] at h9
      exact ⟨(regionDisjoint_layout s1 s2).symm.trans h9.1,
             (regionDisjoint_layout i1 i2).symm.trans h9.2⟩
    · rw [hr] at h9
      exact ⟨(regionDisjoint_layout s1 s2).symm.trans h9.1,
             (regionDisjoint_layout i1 i2).symm.trans h9.2.1,
             (regionDisjoint_layout p1 p2).symm.trans h9.2.2⟩

theorem capMatchesFact_sameSpec {E : UInt32 → UInt64} {vm : VmState}
    {f1 f2 : ElideFact} {lw : LiveWindow}
    (hc : CapMatchesFact E vm f1 lw) (hs : f1.sameSpec f2 = true) (hact : f2.isActive = true) :
    CapMatchesFact E vm f2 lw := by
  obtain ⟨e1, e2, e3, e4⟩ := ElideFact.sameSpec_eq hs
  have hne : f2.id ≠ noneId := bne_iff_ne.mp hact
  unfold CapMatchesFact at hc ⊢
  rw [← e1, ← e2, ← e3, ← e4]
  exact ⟨e1 ▸ hne, hc.2⟩

theorem capMatchesFact_congr_env {E E' : UInt32 → UInt64} {vm : VmState}
    {f : ElideFact} {lw : LiveWindow}
    (hc : CapMatchesFact E vm f lw) (heq : E' f.id = E f.id) :
    CapMatchesFact E' vm f lw := by
  unfold CapMatchesFact at hc ⊢
  rw [heq]
  exact hc

/-- Extract exact field equations from `checkWindow`. -/
private theorem checkWindow_fields {m : GuestMem} {baseReg : Reg} {baseVal : UInt64}
    {minOff : Int} {span : Nat} {writable : Bool} {lw : LiveWindow}
    (h : checkWindow m baseReg baseVal minOff span writable = some lw) :
    lw.baseReg = baseReg ∧ lw.baseVal = baseVal ∧ lw.minOff = minOff ∧
    lw.span = span ∧ lw.writable = writable := by
  dsimp only [checkWindow] at h
  split at h
  · split at h
    · cases hs : m.stack.offsetOf (baseVal + sextInt64 minOff) (UInt64.ofNat span) with
      | some _ =>
        rw [hs] at h; dsimp only at h; split at h
        · injection h with h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · cases h
      | none =>
        rw [hs] at h; dsimp only at h; split at h
        · cases hi : m.input.offsetOf (baseVal + sextInt64 minOff) (UInt64.ofNat span) with
          | some _ =>
            rw [hi] at h; dsimp only at h; split at h
            · injection h with h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            · cases h
          | none =>
            rw [hi] at h; dsimp only at h; split at h
            · cases hh : m.heap.offsetOf (baseVal + sextInt64 minOff) (UInt64.ofNat span) with
              | some _ =>
                rw [hh] at h; dsimp only at h; split at h
                · injection h with h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
                · cases h
              | none =>
                rw [hh] at h; dsimp only at h; split at h
                · rename_i hro
                  cases hr : m.rodata.offsetOf (baseVal + sextInt64 minOff) (UInt64.ofNat span) with
                  | some _ =>
                    rw [hr] at h; dsimp only at h; injection h with h; subst h
                    have hnw : writable = false := by
                      cases writable
                      · rfl
                      · simp at hro
                    exact ⟨rfl, rfl, rfl, rfl, hnw.symm⟩
                  | none => rw [hr] at h; cases h
                · cases h
            · cases h
        · cases h
    · cases h
  · cases h

theorem capMatchesFact_of_checkWindow {E : UInt32 → UInt64} {vm : VmState}
    {base : Reg} {vid : UInt32} {voff : Int64} {min32 : Int32} {span : UInt32} {wr : Bool}
    {lw : LiveWindow}
    (hne : vid ≠ noneId)
    (hreg : vm.getReg base = E vid + voff.toUInt64)
    (hcw : checkWindow vm.mem base (vm.getReg base) min32.toInt span.toNat wr = some lw) :
    CapMatchesFact E vm { id := vid, anchorOff := voff + i32ToI64 min32, span := span, wr := wr } lw := by
  have hv := checkWindow_valid vm base min32.toInt span.toNat wr lw hcw
  obtain ⟨_, hbv, hmin, hsp, hwr⟩ := checkWindow_fields hcw
  have hws : lw.baseVal + sextInt64 lw.minOff = E vid + (voff + i32ToI64 min32).toUInt64 := by
    rw [hbv, hmin, hreg]
    change (E vid + voff.toUInt64) + (i32ToI64 min32).toUInt64 = E vid + (voff + i32ToI64 min32).toUInt64
    rw [int64_add_toUInt64, UInt64.add_assoc]
  unfold WinValid at hv
  rcases hv with ⟨_, h1, h2, h3, h4, h5⟩
  unfold CapMatchesFact
  dsimp only
  rw [hws] at h2 h3 h5
  exact ⟨hne, hws, hsp, hwr, h1, h2, h3, h4, h5⟩

/-- Re-anchor a cached `LiveWindow` to the current base register `(base, origOff, delta)` at an
    elided `dKind = 2` or `dKind = 3` access site, producing a full `WinValid` witness! -/
@[inline] def reanchorWin (vm : VmState) (lw : LiveWindow) (base : Reg)
    (origOff : Int16) (delta : UInt16) : LiveWindow :=
  { lw with
    baseReg := base
    baseVal := vm.getReg base
    minOff  := origOff.toInt - (delta.toNat : Int) }

private theorem reanchor_winStart_eq {E_id : UInt64} {c_u anchor : Int64}
    {origOff : Int16} {delta : UInt16}
    (hd : (c_u + i16ToI64 origOff) - anchor = (UInt64.ofNat delta.toNat).toInt64) :
    (E_id + c_u.toUInt64) + sextInt64 (origOff.toInt - (delta.toNat : Int)) =
      E_id + anchor.toUInt64 := by
  have hsext : sextInt64 (origOff.toInt - (delta.toNat : Int)) =
      (i16ToI64 origOff).toUInt64 - UInt64.ofNat delta.toNat := by
    apply UInt64.eq_of_toBitVec_eq
    change BitVec.ofInt 64 (origOff.toInt - (delta.toNat : Int)) =
      (BitVec.ofInt 64 origOff.toInt) - BitVec.ofNat 64 delta.toNat
    rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_natCast,
        BitVec.sub_eq_add_neg]
  have hdU : (c_u.toUInt64 + (i16ToI64 origOff).toUInt64) - anchor.toUInt64 =
      UInt64.ofNat delta.toNat := by
    have h1 := congrArg Int64.toUInt64 hd
    rwa [int64_sub_toUInt64, int64_add_toUInt64] at h1
  rw [hsext, ← hdU]
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub]
  generalize E_id.toBitVec = e
  generalize c_u.toUInt64.toBitVec = c
  generalize (i16ToI64 origOff).toUInt64.toBitVec = o
  generalize anchor.toUInt64.toBitVec = a
  have hstep1 : o - (c + o - a) = a - c := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    rw [← BitVec.add_assoc o (-c + -o) a, BitVec.add_comm (-c) (-o),
        ← BitVec.add_assoc o (-o) (-c), ← BitVec.sub_eq_add_neg o o,
        BitVec.sub_self, BitVec.zero_add, BitVec.add_comm (-c) a]
  rw [hstep1, BitVec.add_assoc e c (a - c)]
  have hstep2 : c + (a - c) = a := by
    rw [BitVec.add_comm c (a - c), BitVec.sub_eq_add_neg, BitVec.add_assoc,
        BitVec.add_comm (-c) c, ← BitVec.sub_eq_add_neg c c, BitVec.sub_self, BitVec.add_zero]
  rw [hstep2]

/-- **Core Elision Adequacy Theorem (`capMatchesFact_reanchor_winValid`):**
    Whenever `CapMatchesFact E vm f lw` holds and register `base` has affine value `E f.id + c_u`
    satisfying `(c_u + origOff) - f.anchorOff = delta` and `delta + w.bytes ≤ f.span`:
    1. `WinValid vm (reanchorWin vm lw base origOff delta)` holds!
    2. Direct `readRegionBytes` at `lw.hostOff + delta.toNat` equals `vm.mem.load`!
    3. When `f.wr = true`, direct `writeRegionBytes` at `lw.hostOff + delta.toNat` equals `vm.mem.store`! -/
theorem capMatchesFact_reanchor_winValid {E : UInt32 → UInt64} {vm : VmState}
    {f : ElideFact} {lw : LiveWindow} {base : Reg} {c_u : Int64}
    {origOff : Int16} {delta : UInt16} {w : MemWidth}
    (hcap : CapMatchesFact E vm f lw)
    (hreg : vm.getReg base = E f.id + c_u.toUInt64)
    (hdelta : (c_u + i16ToI64 origOff) - f.anchorOff = (UInt64.ofNat delta.toNat).toInt64)
    (hbound : delta.toNat + w.bytes.toNat ≤ f.span.toNat) :
    let lw' := reanchorWin vm lw base origOff delta
    WinValid vm lw' ∧
    lw.span = f.span.toNat ∧
    lw.writable = f.wr ∧
    some (readRegionBytes (getRegion vm.mem lw.region) w (lw.hostOff + delta.toNat)) =
      vm.mem.load w (vm.getReg base + sextInt64 origOff.toInt) ∧
    (f.wr = true → ∀ val,
      some (writeRegionBytes vm.mem lw.region (lw.hostOff + delta.toNat) w val) =
        vm.mem.store w (vm.getReg base + sextInt64 origOff.toInt) val) := by
  dsimp only
  rcases hcap with ⟨_, _, hsp, hwr, hsp64, hnw, hoff, hwrV, hdisj⟩
  have hws' : (vm.getReg base + sextInt64 (origOff.toInt - (delta.toNat : Int))) =
      E f.id + f.anchorOff.toUInt64 := by
    rw [hreg]
    exact reanchor_winStart_eq hdelta
  have hwin : WinValid vm (reanchorWin vm lw base origOff delta) := by
    unfold WinValid reanchorWin
    dsimp only
    rw [hws']
    exact ⟨rfl, hsp64, hnw, hoff, hwrV, hdisj⟩
  have hleSpan : delta.toNat + w.bytes.toNat ≤ lw.span := by rw [hsp]; exact hbound
  have hminEq : origOff.toInt - (delta.toNat : Int) + (delta.toNat : Int) = origOff.toInt := by omega
  have hload : some (readRegionBytes (getRegion vm.mem lw.region) w (lw.hostOff + delta.toNat)) =
      vm.mem.load w (vm.getReg base + sextInt64 origOff.toInt) := by
    have hex := execFastWinLoad_eq_load vm (some (reanchorWin vm lw base origOff delta))
      (fun x hx => by injection hx with hx; subst hx; exact hwin) w base origOff delta
    unfold execFastWinLoad reanchorWin at hex
    dsimp only at hex
    have hcond : ((base == base) && (vm.getReg base == vm.getReg base) &&
        decide (origOff.toInt - (delta.toNat : Int) + (delta.toNat : Int) = origOff.toInt) &&
        decide (delta.toNat + w.bytes.toNat ≤ lw.span)) = true := by
      simp [hminEq, hleSpan]
    rw [hcond] at hex
    simpa using hex
  refine ⟨hwin, hsp, hwr, hload, fun hfwr val => ?_⟩
  have hlwWr : lw.writable = true := hwr.trans hfwr
  have hex := execFastWinStore_eq_store vm (some (reanchorWin vm lw base origOff delta))
    (fun x hx => by injection hx with hx; subst hx; exact hwin) w base origOff delta val
  unfold execFastWinStore reanchorWin at hex
  dsimp only at hex
  have hcond : (lw.writable && (base == base) && (vm.getReg base == vm.getReg base) &&
      decide (origOff.toInt - (delta.toNat : Int) + (delta.toNat : Int) = origOff.toInt) &&
      decide (delta.toNat + w.bytes.toNat ≤ lw.span)) = true := by
    simp [hlwWr, hminEq, hleSpan]
  rw [hcond] at hex
  simpa using hex

/-- Slot-level abstract-to-concrete capability match (`f.isActive → ∃ lw, slot = some lw ∧ CapMatchesFact`). -/
def SlotMatchesFact (E : UInt32 → UInt64) (vm : VmState) (f : ElideFact)
    (slot : Option LiveWindow) : Prop :=
  f.isActive = true → ∃ lw, slot = some lw ∧ CapMatchesFact E vm f lw

/-- Full abstract state invariant relating `st : ElideState` to `abs : ElideAbsState` under ghost SSA valuation `E`. -/
structure AbsInv (E : UInt32 → UInt64) (st : ElideState) (abs : ElideAbsState) : Prop where
  constZero : E idConst = 0
  regsSz    : abs.regs.size = 11
  regInv    : ∀ r : Reg, r.toNat < 11 → (abs.getReg r).id ≠ noneId →
                st.vm.getReg r = E (abs.getReg r).id + (abs.getReg r).off.toUInt64
  win0Inv   : SlotMatchesFact E st.vm abs.win0 st.win0
  win1Inv   : SlotMatchesFact E st.vm abs.win1 st.win1
  s0Inv     : SlotMatchesFact E st.vm abs.spills.s0 st.spills.s0
  s1Inv     : SlotMatchesFact E st.vm abs.spills.s1 st.spills.s1
  s2Inv     : SlotMatchesFact E st.vm abs.spills.s2 st.spills.s2
  s3Inv     : SlotMatchesFact E st.vm abs.spills.s3 st.spills.s3

private theorem otherRegUsesId_false_spec {s : ElideAbsState} {excl : Nat} {id : UInt32}
    (h : s.otherRegUsesId excl id = false) :
    ∀ j < 11, j ≠ excl → (s.getReg j.toUInt8).id ≠ id := by
  unfold ElideAbsState.otherRegUsesId at h
  suffices ∀ rem start acc,
      forRangeGo (fun i a => a || (decide (i ≠ excl) && (s.getReg i.toUInt8).id == id)) rem start acc = false →
      acc = false ∧ ∀ j, start ≤ j → j < start + rem → j ≠ excl → (s.getReg j.toUInt8).id ≠ id by
    exact fun j hj hne => (this 11 0 false h).2 j (Nat.zero_le j) (by omega) hne
  intro rem
  induction rem with
  | zero => intro _ acc ha; exact ⟨ha, fun _ h1 h2 => by omega⟩
  | succ r ih =>
    intro start acc ha
    unfold forRangeGo at ha
    obtain ⟨ha1, hrest⟩ := ih (start + 1) _ ha
    simp only [Bool.or_eq_false_iff] at ha1
    refine ⟨ha1.1, fun j hj1 hj2 hne => ?_⟩
    by_cases he : j = start
    · subst he
      have h2 := ha1.2
      rw [decide_eq_true hne, Bool.true_and, beq_eq_false_iff_ne] at h2
      exact h2
    · exact hrest j (by omega) (by omega) hne

private theorem anyFactUsesId_false_spec {s : ElideAbsState} {id : UInt32}
    (h : s.anyFactUsesId id = false) :
    (s.win0.isActive = true → s.win0.id ≠ id) ∧
    (s.win1.isActive = true → s.win1.id ≠ id) ∧
    (s.spills.s0.isActive = true → s.spills.s0.id ≠ id) ∧
    (s.spills.s1.isActive = true → s.spills.s1.id ≠ id) ∧
    (s.spills.s2.isActive = true → s.spills.s2.id ≠ id) ∧
    (s.spills.s3.isActive = true → s.spills.s3.id ≠ id) := by
  unfold ElideAbsState.anyFactUsesId ElideAbsState.factUsesId at h
  simp only [Bool.or_eq_false_iff] at h
  rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, hs0⟩, hs1⟩, hs2⟩, hs3⟩
  have go : ∀ {f : ElideFact}, (f.isActive && (f.id == id)) = false → f.isActive = true → f.id ≠ id := by
    intro f hf ha
    rw [ha, Bool.true_and, beq_eq_false_iff_ne] at hf
    exact hf
  exact ⟨go h0, go h1, go hs0, go hs1, go hs2, go hs3⟩

/-- Core registers+facts invariant (without forcing `abs.regs.size = 11` since `getReg` bounds-checks `< 11 && < regs.size`). -/
structure CertInv (E : UInt32 → UInt64) (st : ElideState) (abs : ElideAbsState) : Prop where
  constZero : E idConst = 0
  regInv    : ∀ r : Reg, r.toNat < 11 → (abs.getReg r).id ≠ noneId →
                st.vm.getReg r = E (abs.getReg r).id + (abs.getReg r).off.toUInt64
  win0Inv   : SlotMatchesFact E st.vm abs.win0 st.win0
  win1Inv   : SlotMatchesFact E st.vm abs.win1 st.win1
  s0Inv     : SlotMatchesFact E st.vm abs.spills.s0 st.spills.s0
  s1Inv     : SlotMatchesFact E st.vm abs.spills.s1 st.spills.s1
  s2Inv     : SlotMatchesFact E st.vm abs.spills.s2 st.spills.s2
  s3Inv     : SlotMatchesFact E st.vm abs.spills.s3 st.spills.s3

/-- `AbsInv` is `CertInv` and eleven registers. -/
theorem AbsInv.toCertInv {E : UInt32 → UInt64} {st : ElideState} {abs : ElideAbsState} (h : AbsInv E st abs) :
    CertInv E st abs :=
  ⟨h.constZero, h.regInv, h.win0Inv, h.win1Inv, h.s0Inv, h.s1Inv, h.s2Inv, h.s3Inv⟩

theorem CertInv.toAbsInv {E : UInt32 → UInt64} {st : ElideState} {abs : ElideAbsState} (h : CertInv E st abs)
    (hsz : abs.regs.size = 11) : AbsInv E st abs :=
  ⟨h.constZero, hsz, h.regInv, h.win0Inv, h.win1Inv, h.s0Inv, h.s1Inv, h.s2Inv, h.s3Inv⟩

/-- At an `isEntryRootCert` entry state, `CertInv` holds for EVERY `st : ElideState`, under a valuation that
    reads each tracked register's root from `st`. The test does not look at the size of `dst.regs`, so this
    is `CertInv` and not `AbsInv` (`absInv_of_isEntryRootCert`, `isEntryRootCert_ignores_regs_size`). -/
theorem certInv_of_isEntryRootCert (st : ElideState) (dst : ElideAbsState)
    (hroot : isEntryRootCert dst = true) :
    ∃ E, CertInv E st dst := by
  unfold isEntryRootCert at hroot
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hroot
  rcases hroot with ⟨⟨⟨⟨⟨⟨hw0, hw1⟩, hs0⟩, hs1⟩, hs2⟩, hs3⟩, hregs⟩
  have hrAll := forRange_all_true 11 _ hregs
  -- Define ghost valuation mapping each register's root ID to `st.vm.getReg r`
  let E (id : UInt32) : UInt64 :=
    if id == idConst then 0
    else
      forRange 11 0 fun i acc =>
        if (dst.getReg i.toUInt8).id == id then st.vm.getReg i.toUInt8 else acc
  refine ⟨E, rfl, fun r hr hne => ?_,
    (fun h => by rw [hw0] at h; cases h),
    (fun h => by rw [hw1] at h; cases h),
    (fun h => by rw [hs0] at h; cases h),
    (fun h => by rw [hs1] at h; cases h),
    (fun h => by rw [hs2] at h; cases h),
    (fun h => by rw [hs3] at h; cases h)⟩
  have hri := hrAll r.toNat hr
  have hrU8 : r.toNat.toUInt8 = r := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change r.toNat % 256 = r.toNat
    exact Nat.mod_eq_of_lt (by omega)
  rw [hrU8] at hri
  have hneB : ((dst.getReg r).id == noneId) = false := beq_false_of_ne hne
  simp only [hneB, Bool.false_or, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.not_eq_true'] at hri
  rcases hri with ⟨⟨hnotC, hoff0⟩, hnoOther⟩
  have huniq := otherRegUsesId_false_spec hnoOther
  have hnotCB : ((dst.getReg r).id == idConst) = false := beq_false_of_ne hnotC
  have hfind : forRange 11 (0 : UInt64) (fun i acc =>
      if (dst.getReg i.toUInt8).id == (dst.getReg r).id then st.vm.getReg i.toUInt8 else acc) =
      st.vm.getReg r := by
    suffices ∀ rem start (acc : UInt64),
        start + rem ≤ 11 →
        forRangeGo (fun i a =>
          if (dst.getReg i.toUInt8).id == (dst.getReg r).id then st.vm.getReg i.toUInt8 else a)
          rem start acc =
          (if start ≤ r.toNat ∧ r.toNat < start + rem then st.vm.getReg r else acc) by
      have h0 := this 11 0 0 (by omega)
      simpa [forRange, hr] using h0
    intro rem
    induction rem with
    | zero =>
      intro start acc _
      unfold forRangeGo
      split
      · omega
      · rfl
    | succ k ih =>
      intro start acc hle
      unfold forRangeGo
      rw [ih (start + 1) _ (by omega)]
      by_cases hlt : start + 1 ≤ r.toNat ∧ r.toNat < start + 1 + k
      · have h1 : start ≤ r.toNat ∧ r.toNat < start + (k + 1) := by omega
        simp [hlt, h1]
      · by_cases he : start = r.toNat
        · subst he
          have h1 : r.toNat ≤ r.toNat ∧ r.toNat < r.toNat + (k + 1) := by omega
          simp [hlt, h1, hrU8]
        · have h1 : ¬ (start ≤ r.toNat ∧ r.toNat < start + (k + 1)) := by omega
          have hneId := huniq start (by omega) he
          have hneIdB : ((dst.getReg start.toUInt8).id == (dst.getReg r).id) = false :=
            beq_false_of_ne hneId
          simp [hlt, h1, hneIdB]
  have hE : E (dst.getReg r).id = st.vm.getReg r := by
    dsimp only [E]
    rw [hnotCB]
    exact hfind
  rw [hE, hoff0]
  show st.vm.getReg r = st.vm.getReg r + 0
  simp

/-- **An accepted entry root with eleven registers gives the full `AbsInv`**, for every `st`. The size is a premise because
    the test does not see it (`isEntryRootCert_ignores_regs_size`). -/
theorem absInv_of_isEntryRootCert (st : ElideState) (dst : ElideAbsState) (hsz : dst.regs.size = 11)
    (hroot : isEntryRootCert dst = true) :
    ∃ E, AbsInv E st dst := by
  obtain ⟨E, h⟩ := certInv_of_isEntryRootCert st dst hroot
  exact ⟨E, h.toAbsInv hsz⟩

/-- **The entry test does not look at the size of `regs`.** A state with no register at all passes it, since `getReg`
    answers "unknown" past the end of the array, and that state is no `AbsInv` state. The default state has eleven
    registers and passes too. -/
theorem isEntryRootCert_ignores_regs_size :
    isEntryRootCert { regs := #[] } = true ∧ ({ regs := #[] } : ElideAbsState).regs.size ≠ 11 ∧
    isEntryRootCert {} = true ∧ ({} : ElideAbsState).regs.size = 11 := by
  decide

/-- **Soundness of `certEntails` (`certEntails_sound`):**
    Transports `CertInv E st src` across any CFG / slot edge certified by `certEntails src dst = true`,
    existentially rebinding fresh SSA root IDs at dirty join / post-load registers! -/
theorem certEntails_sound {E : UInt32 → UInt64} {st : ElideState} {src dst : ElideAbsState}
    (hinv : CertInv E st src) (hent : certEntails src dst = true) :
    ∃ E' : UInt32 → UInt64, CertInv E' st dst := by
  unfold certEntails at hent
  simp only [Bool.and_eq_true] at hent
  rcases hent with ⟨⟨⟨⟨⟨⟨hf0, hf1⟩, hfs0⟩, hfs1⟩, hfs2⟩, hfs3⟩, hregs⟩
  have hrAll := forRange_all_true 11 _ hregs
  -- Rebind any freshly introduced root register `i < 11` (`src.getReg i != dst.getReg i`)
  let E' (id : UInt32) : UInt64 :=
    forRange 11 (E id) fun i acc =>
      let dv := dst.getReg i.toUInt8
      let sv := src.getReg i.toUInt8
      if dv.id != noneId && sv != dv && dv.id == id then st.vm.getReg i.toUInt8 else acc
  have hE'_keep : ∀ (id : UInt32),
      (∀ (i : Nat), i < 11 → (dst.getReg i.toUInt8).id ≠ noneId →
        src.getReg i.toUInt8 ≠ dst.getReg i.toUInt8 → (dst.getReg i.toUInt8).id ≠ id) →
      E' id = E id := by
    intro id hno
    suffices ∀ rem start (acc : UInt64),
        start + rem ≤ 11 →
        forRangeGo (fun i a =>
          let dv := dst.getReg i.toUInt8
          let sv := src.getReg i.toUInt8
          if dv.id != noneId && sv != dv && dv.id == id then st.vm.getReg i.toUInt8 else a)
          rem start acc = acc from this 11 0 (E id) (by omega)
    intro rem
    induction rem with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro start acc hle
      unfold forRangeGo
      dsimp only
      have hcond : (((dst.getReg start.toUInt8).id != noneId) &&
          (src.getReg start.toUInt8 != dst.getReg start.toUInt8) &&
          ((dst.getReg start.toUInt8).id == id)) = false := by
        cases hc : (((dst.getReg start.toUInt8).id != noneId) &&
            (src.getReg start.toUInt8 != dst.getReg start.toUInt8) &&
            ((dst.getReg start.toUInt8).id == id)) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hc
          exact absurd hc.2 (hno start (by omega) hc.1.1 hc.1.2)
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (start + 1) acc (by omega)
  -- Helper decoding `hrAll i hi` for any `i < 11` with `(dst.getReg i).id ≠ noneId`
  have hcase : ∀ (i : Nat), i < 11 → (dst.getReg i.toUInt8).id ≠ noneId →
      (src.getReg i.toUInt8 = dst.getReg i.toUInt8 ∧
       ∀ j < 11, j ≠ i → (dst.getReg j.toUInt8).id = (dst.getReg i.toUInt8).id →
         src.getReg j.toUInt8 = dst.getReg j.toUInt8) ∨
      (src.getReg i.toUInt8 ≠ dst.getReg i.toUInt8 ∧
       (dst.getReg i.toUInt8).id ≠ idConst ∧
       (dst.getReg i.toUInt8).off = 0 ∧
       (∀ j < 11, j ≠ i → (dst.getReg j.toUInt8).id ≠ (dst.getReg i.toUInt8).id) ∧
       dst.anyFactUsesId (dst.getReg i.toUInt8).id = false) := by
    intro i hi hne
    have hri := hrAll i hi
    have hneB : ((dst.getReg i.toUInt8).id == noneId) = false := beq_false_of_ne hne
    simp only [hneB, Bool.false_or] at hri
    rcases Bool.or_eq_true_iff.mp hri with hleft | hright
    · left
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hleft
      refine ⟨hleft.1, fun j hj hji hid => ?_⟩
      have hno : ∀ rem start acc,
          forRangeGo (fun r' a =>
            a || (decide (r' ≠ i) && ((dst.getReg r'.toUInt8).id == (dst.getReg i.toUInt8).id) &&
              (src.getReg r'.toUInt8 != dst.getReg r'.toUInt8))) rem start acc = false →
          acc = false ∧ ∀ q, start ≤ q → q < start + rem → q ≠ i →
            (dst.getReg q.toUInt8).id = (dst.getReg i.toUInt8).id →
            src.getReg q.toUInt8 = dst.getReg q.toUInt8 := by
        intro rem
        induction rem with
        | zero => intro _ a ha; exact ⟨ha, fun _ h1 h2 => by omega⟩
        | succ k ih =>
          intro start a ha
          unfold forRangeGo at ha
          obtain ⟨ha1, hrest⟩ := ih (start + 1) _ ha
          simp only [Bool.or_eq_false_iff] at ha1
          refine ⟨ha1.1, fun q hq1 hq2 hqi hqid => ?_⟩
          by_cases he : q = start
          · subst he
            have h2 := ha1.2
            have hqb : ((dst.getReg q.toUInt8).id == (dst.getReg i.toUInt8).id) = true := beq_iff_eq.mpr hqid
            rw [decide_eq_true hqi, hqb, Bool.true_and, Bool.true_and] at h2
            cases hbeq : (src.getReg q.toUInt8 == dst.getReg q.toUInt8) with
            | true => exact beq_iff_eq.mp hbeq
            | false => simp [bne, hbeq] at h2
          · exact hrest q (by omega) (by omega) hqi hqid
      exact (hno 11 0 false hleft.2).2 j (Nat.zero_le j) (by omega) hji hid
    · right
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.not_eq_true'] at hright
      rcases hright with ⟨⟨⟨⟨hneSV, hneC⟩, hoff0⟩, hnoOth⟩, hnoFact⟩
      exact ⟨hneSV, hneC, hoff0, otherRegUsesId_false_spec hnoOth, hnoFact⟩
  have hconst : E' idConst = 0 := by
    rw [hE'_keep idConst]
    · exact hinv.constZero
    · intro i hi hne hneSV hid
      rcases hcase i hi hne with ⟨heq, _⟩ | ⟨_, hneC, _⟩
      · exact hneSV heq
      · exact hneC hid
  have hfactTr : ∀ {sf df : ElideFact} {slot : Option LiveWindow},
      (!df.isActive || (sf.isActive && sf.sameSpec df)) = true →
      (df.isActive = true → ∀ (i : Nat), i < 11 → (dst.getReg i.toUInt8).id ≠ noneId →
        src.getReg i.toUInt8 ≠ dst.getReg i.toUInt8 → (dst.getReg i.toUInt8).id ≠ df.id) →
      SlotMatchesFact E st.vm sf slot →
      SlotMatchesFact E' st.vm df slot := by
    intro sf df slot hok hnoReb hslot hdf
    simp only [hdf, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hok
    obtain ⟨lw, hlw, hcap⟩ := hslot hok.1
    have hEeq : E' df.id = E df.id := hE'_keep df.id (hnoReb hdf)
    exact ⟨lw, hlw, capMatchesFact_congr_env (capMatchesFact_sameSpec hcap hok.2 hdf) hEeq⟩
  have hnoRebFact : ∀ (df : ElideFact),
      (∀ id, dst.anyFactUsesId id = false → df.isActive = true → df.id ≠ id) →
      df.isActive = true → ∀ (i : Nat), i < 11 → (dst.getReg i.toUInt8).id ≠ noneId →
        src.getReg i.toUInt8 ≠ dst.getReg i.toUInt8 → (dst.getReg i.toUInt8).id ≠ df.id := by
    intro df hdisj hdf i hi hne hneSV hid
    rcases hcase i hi hne with ⟨heq, _⟩ | ⟨_, _, _, _, hnoF⟩
    · exact hneSV heq
    · exact hdisj (dst.getReg i.toUInt8).id hnoF hdf hid.symm
  refine ⟨E', hconst, fun r hr hne => ?_,
    hfactTr hf0 (hnoRebFact dst.win0 (fun _ h => (anyFactUsesId_false_spec h).1)) hinv.win0Inv,
    hfactTr hf1 (hnoRebFact dst.win1 (fun _ h => (anyFactUsesId_false_spec h).2.1)) hinv.win1Inv,
    hfactTr hfs0 (hnoRebFact dst.spills.s0 (fun _ h => (anyFactUsesId_false_spec h).2.2.1)) hinv.s0Inv,
    hfactTr hfs1 (hnoRebFact dst.spills.s1 (fun _ h => (anyFactUsesId_false_spec h).2.2.2.1)) hinv.s1Inv,
    hfactTr hfs2 (hnoRebFact dst.spills.s2 (fun _ h => (anyFactUsesId_false_spec h).2.2.2.2.1)) hinv.s2Inv,
    hfactTr hfs3 (hnoRebFact dst.spills.s3 (fun _ h => (anyFactUsesId_false_spec h).2.2.2.2.2)) hinv.s3Inv⟩
  have hrU8 : r.toNat.toUInt8 = r := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change r.toNat % 256 = r.toNat
    exact Nat.mod_eq_of_lt (by omega)
  have hne' : (dst.getReg r.toNat.toUInt8).id ≠ noneId := by rwa [hrU8]
  rcases hcase r.toNat hr hne' with ⟨heqSV, hnoConflict⟩ | ⟨hneSV, _, hoff0, huniq, _⟩
  · rw [hrU8] at heqSV hnoConflict
    have hEeq : E' (dst.getReg r).id = E (dst.getReg r).id := by
      apply hE'_keep
      intro j hj _ hneJ hidJ
      by_cases hjr : j = r.toNat
      · subst hjr; rw [hrU8] at hneJ; exact hneJ heqSV
      · exact hneJ (hnoConflict j hj hjr hidJ)
    rw [hEeq, ← heqSV]
    exact hinv.regInv r hr (by rw [heqSV]; exact hne)
  · rw [hrU8] at hneSV hoff0 huniq
    have hfind : E' (dst.getReg r).id = st.vm.getReg r := by
      suffices ∀ rem start (acc : UInt64),
          start + rem ≤ 11 →
          forRangeGo (fun i a =>
            let dv := dst.getReg i.toUInt8
            let sv := src.getReg i.toUInt8
            if dv.id != noneId && sv != dv && dv.id == (dst.getReg r).id then st.vm.getReg i.toUInt8 else a)
            rem start acc =
            (if start ≤ r.toNat ∧ r.toNat < start + rem then st.vm.getReg r else acc) by
        simpa [E', forRange, hr] using this 11 0 (E (dst.getReg r).id) (by omega)
      intro rem
      induction rem with
      | zero =>
        intro _ _ _
        unfold forRangeGo
        split
        · omega
        · rfl
      | succ k ih =>
        intro start acc hle
        unfold forRangeGo
        dsimp only
        rw [ih (start + 1) _ (by omega)]
        by_cases hlt : start + 1 ≤ r.toNat ∧ r.toNat < start + 1 + k
        · have h1 : start ≤ r.toNat ∧ r.toNat < start + (k + 1) := by omega
          simp [hlt, h1]
        · by_cases he : start = r.toNat
          · subst he
            have h1 : r.toNat ≤ r.toNat ∧ r.toNat < r.toNat + (k + 1) := by omega
            have hc : (((dst.getReg r).id != noneId) && (src.getReg r != dst.getReg r) &&
                ((dst.getReg r).id == (dst.getReg r).id)) = true := by
              simp [bne_iff_ne.mpr hne, bne_iff_ne.mpr hneSV]
            rw [hrU8, hc]
            simp [h1]
          · have h1 : ¬ (start ≤ r.toNat ∧ r.toNat < start + (k + 1)) := by omega
            have hneId := huniq start (by omega) he
            have hneIdB : ((dst.getReg start.toUInt8).id == (dst.getReg r).id) = false :=
              beq_false_of_ne hneId
            simp [hlt, h1, hneIdB]
    rw [hfind, hoff0]
    show st.vm.getReg r = st.vm.getReg r + 0
    simp

/-! ### 4.2 Operational Machine Invariant & 1-Step Lockstep Simulation (`checkedElide_sound`) -/

/-- Certified operational machine invariant for `st : ElideState` on `(ir, plan)`. -/
structure ElideMachineInv (ir : PackedIrProg) (plan : ElidePlan) (st : ElideState) : Prop where
  noGaps   : st.enteredFast = true → ir.cfg.enableStackFrameGaps = false
  regsWf   : st.enteredFast = true → RegsWf st.vm
  pendSpec : ∀ p, st.pending = some p →
               st.halted = none ∧ st.enteredFast = true ∧ p.rem ≤ 15 ∧
               RegsWf p.nextVm ∧
               (p.nextVm.pc < ir.numSlots → plan.slotActive.test p.nextVm.pc = true →
                 ∃ E, CertInv E { st with vm := p.nextVm, pending := none } plan.slotAbs[p.nextVm.pc]!)
  certAt   : st.halted = none → st.pending = none → st.enteredFast = true →
               st.vm.pc < ir.numSlots → plan.slotActive.test st.vm.pc = true →
               ∃ E, CertInv E st plan.slotAbs[st.vm.pc]!

/-- Bridge relation pairing `ps : PackedPhaseState` with `st : ElideState`. -/
def ElideBridgeRel (ir : PackedIrProg) (plan : ElidePlan)
    (ps : PackedPhaseState) (st : ElideState) : Prop :=
  ps = st.toPhaseState ∧ ElideMachineInv ir plan st

theorem elideInit_inv (ir : PackedIrProg) (plan : ElidePlan) (vm : VmState)
    (hchk : checkElide ir plan = true) :
    ElideBridgeRel ir plan (.running (PackedIrState.clearWins vm false)) (elideInit ir vm) := by
  refine ⟨rfl, ?_⟩
  have hchkParts : ir.cfg.enableStackFrameGaps = false ∧
      plan.slotAbs.size = ir.numSlots ∧
      (ir.entryPc < ir.numSlots → plan.slotActive.test ir.entryPc = true →
        isEntryRootCert plan.slotAbs[ir.entryPc]! = true) := by
    unfold checkElide at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hg, hsz⟩, _⟩, hif⟩, _⟩
    refine ⟨hg, hsz, fun h1 h2 => ?_⟩
    simp [h1, h2] at hif
    exact hif
  refine {
    noGaps   := fun _ => hchkParts.1
    regsWf   := fun he => by
      unfold elideInit at he; dsimp only at he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he
      exact he.2
    pendSpec := fun _ hp => by cases hp
    certAt   := fun _ _ he hlt hact => by
      unfold elideInit at he; dsimp only at he
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      have hpc : vm.pc = ir.entryPc := he.1.2
      dsimp only [elideInit] at hlt hact
      change ∃ E, CertInv E (elideInit ir vm) plan.slotAbs[vm.pc]!
      rw [hpc] at hlt hact ⊢
      exact certInv_of_isEntryRootCert (elideInit ir vm) _ (hchkParts.2.2 hlt hact)
  }

private theorem absState_getReg_setReg_self (abs : ElideAbsState) (dst : Reg) (v : ElideVal)
    (hd : dst.toNat < 11) (hsz : dst.toNat < abs.regs.size) :
    (abs.setReg dst v).getReg dst = v := by
  unfold ElideAbsState.setReg ElideAbsState.getReg
  simp [hd, hsz, array_set_bang_size, getElem_bang_set_bang_self]

private theorem absState_getReg_setReg_ne (abs : ElideAbsState) (dst r : Reg) (v : ElideVal)
    (hne : r ≠ dst) :
    (abs.setReg dst v).getReg r = abs.getReg r := by
  unfold ElideAbsState.setReg ElideAbsState.getReg
  by_cases hd : dst.toNat < 11 && dst.toNat < abs.regs.size
  · simp only [hd, ↓reduceIte, array_set_bang_size]
    by_cases hr : r.toNat < 11 && r.toNat < abs.regs.size
    · simp only [hr, ↓reduceIte]
      have hneN : dst.toNat ≠ r.toNat := fun h => hne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.symm))
      exact getElem_bang_set_bang_ne abs.regs dst.toNat r.toNat v hneN
    · simp [hr]
  · simp [hd]

private theorem certInv_vm_nonMem_update {E : UInt32 → UInt64} {st : ElideState} {abs : ElideAbsState}
    {vm' : VmState} (hinv : CertInv E st abs)
    (hmem : vm'.mem = st.vm.mem)
    (hregs : ∀ r : Reg, r.toNat < 11 → (abs.getReg r).id ≠ noneId →
      vm'.getReg r = E (abs.getReg r).id + (abs.getReg r).off.toUInt64) :
    CertInv E { st with vm := vm' } abs := by
  have hlay : MemLayoutEq st.vm.mem vm'.mem := hmem ▸ memLayoutEq_refl st.vm.mem
  have tr : ∀ {f slot}, SlotMatchesFact E st.vm f slot → SlotMatchesFact E vm' f slot :=
    fun hs hf => let ⟨lw, h1, h2⟩ := hs hf; ⟨lw, h1, capMatchesFact_of_memLayoutEq h2 hlay⟩
  exact ⟨hinv.constZero, hregs, tr hinv.win0Inv, tr hinv.win1Inv,
         tr hinv.s0Inv, tr hinv.s1Inv, tr hinv.s2Inv, tr hinv.s3Inv⟩

private theorem setWin_vm (st : ElideState) (h : UInt8) (lw : Option LiveWindow) :
    (st.setWin h lw).vm = st.vm := by
  unfold ElideState.setWin; split <;> rfl

private theorem setSpillIf_vm (st : ElideState) (sp : Bool) (w : UInt8) (lw : Option LiveWindow) :
    (st.setSpillIf sp w lw).vm = st.vm := by
  unfold ElideState.setSpillIf; split <;> rfl

private theorem setWin_meta (st : ElideState) (h : UInt8) (lw : Option LiveWindow) :
    (st.setWin h lw).pending = st.pending ∧
    (st.setWin h lw).halted = st.halted ∧
    (st.setWin h lw).enteredFast = st.enteredFast := by
  unfold ElideState.setWin; split <;> exact ⟨rfl, rfl, rfl⟩

private theorem setSpillIf_meta (st : ElideState) (sp : Bool) (w : UInt8) (lw : Option LiveWindow) :
    (st.setSpillIf sp w lw).pending = st.pending ∧
    (st.setSpillIf sp w lw).halted = st.halted ∧
    (st.setSpillIf sp w lw).enteredFast = st.enteredFast := by
  unfold ElideState.setSpillIf; split <;> exact ⟨rfl, rfl, rfl⟩

private theorem regsWf_setReg_pc {vm : VmState} (hrwf : RegsWf vm)
    (cu' : Int64) (dst : Reg) (val : UInt64) (pc' : Nat) :
    RegsWf { ({ vm with cu := cu' }).setReg dst val with pc := pc' } := by
  have h1 : RegsWf ({ vm with cu := cu' }.setReg dst val) :=
    setReg_preserves_regsWf { vm with cu := cu' } dst val hrwf
  exact h1

private theorem certInv_setReg_untracked {E : UInt32 → UInt64} {st : ElideState} {abs : ElideAbsState}
    (hinv : CertInv E st abs) (cu' : Int64) (dst : Reg) (val : UInt64) (nextPc : Nat)
    (hd : dst.toNat < 11) :
    CertInv E { st with vm := { ({ st.vm with cu := cu' }).setReg dst val with pc := nextPc } }
      (abs.setReg dst {}) := by
  let vm' : VmState := { ({ st.vm with cu := cu' }).setReg dst val with pc := nextPc }
  have hlay : MemLayoutEq st.vm.mem vm'.mem := memLayoutEq_refl st.vm.mem
  have tr : ∀ {f slot}, SlotMatchesFact E st.vm f slot → SlotMatchesFact E vm' f slot :=
    fun hs hf => let ⟨lw, h1, h2⟩ := hs hf; ⟨lw, h1, capMatchesFact_of_memLayoutEq h2 hlay⟩
  have hset : (abs.setReg dst {}).win0 = abs.win0 ∧ (abs.setReg dst {}).win1 = abs.win1 ∧
      (abs.setReg dst {}).spills = abs.spills := by
    unfold ElideAbsState.setReg; split <;> exact ⟨rfl, rfl, rfl⟩
  refine ⟨hinv.constZero, fun r hr hne => ?_,
    hset.1 ▸ tr hinv.win0Inv, hset.2.1 ▸ tr hinv.win1Inv,
    (congrArg ElideFactSlots.s0 hset.2.2) ▸ tr hinv.s0Inv,
    (congrArg ElideFactSlots.s1 hset.2.2) ▸ tr hinv.s1Inv,
    (congrArg ElideFactSlots.s2 hset.2.2) ▸ tr hinv.s2Inv,
    (congrArg ElideFactSlots.s3 hset.2.2) ▸ tr hinv.s3Inv⟩
  by_cases he : r = dst
  · subst he
    by_cases hsz : r.toNat < abs.regs.size
    · rw [absState_getReg_setReg_self abs r {} hr hsz] at hne
      exact absurd rfl hne
    · unfold ElideAbsState.setReg ElideAbsState.getReg at hne
      simp [hr, hsz] at hne
  · rw [absState_getReg_setReg_ne abs dst r {} he] at hne ⊢
    change ({ st.vm with cu := cu' }.setReg dst val).getReg r = _
    rw [vmState_getReg_setReg_ne { st.vm with cu := cu' } dst r val he]
    exact hinv.regInv r hr hne

private theorem certInv_setReg_affine {E : UInt32 → UInt64} {st : ElideState} {abs : ElideAbsState}
    (hinv : CertInv E st abs) (hrwf : RegsWf st.vm)
    (cu' : Int64) (dst : Reg) (val : UInt64) (ev : ElideVal) (nextPc : Nat)
    (hd : dst.toNat < 11)
    (hval : ev.id ≠ noneId → val = E ev.id + ev.off.toUInt64) :
    CertInv E { st with vm := { ({ st.vm with cu := cu' }).setReg dst val with pc := nextPc } }
      (abs.setReg dst ev) := by
  let vm' : VmState := { ({ st.vm with cu := cu' }).setReg dst val with pc := nextPc }
  have hlay : MemLayoutEq st.vm.mem vm'.mem := memLayoutEq_refl st.vm.mem
  have tr : ∀ {f slot}, SlotMatchesFact E st.vm f slot → SlotMatchesFact E vm' f slot :=
    fun hs hf => let ⟨lw, h1, h2⟩ := hs hf; ⟨lw, h1, capMatchesFact_of_memLayoutEq h2 hlay⟩
  have hset : (abs.setReg dst ev).win0 = abs.win0 ∧ (abs.setReg dst ev).win1 = abs.win1 ∧
      (abs.setReg dst ev).spills = abs.spills := by
    unfold ElideAbsState.setReg; split <;> exact ⟨rfl, rfl, rfl⟩
  refine ⟨hinv.constZero, fun r hr hne => ?_,
    hset.1 ▸ tr hinv.win0Inv, hset.2.1 ▸ tr hinv.win1Inv,
    (congrArg ElideFactSlots.s0 hset.2.2) ▸ tr hinv.s0Inv,
    (congrArg ElideFactSlots.s1 hset.2.2) ▸ tr hinv.s1Inv,
    (congrArg ElideFactSlots.s2 hset.2.2) ▸ tr hinv.s2Inv,
    (congrArg ElideFactSlots.s3 hset.2.2) ▸ tr hinv.s3Inv⟩
  by_cases he : r = dst
  · subst he
    by_cases hsz : r.toNat < abs.regs.size
    · rw [absState_getReg_setReg_self abs r ev hr hsz] at hne ⊢
      change ({ st.vm with cu := cu' }.setReg r val).getReg r = _
      rw [vmState_getReg_setReg_self _ r val (by unfold RegsWf at hrwf; show r.toNat < st.vm.regs.size; omega)]
      exact hval hne
    · unfold ElideAbsState.setReg ElideAbsState.getReg at hne
      simp [hr, hsz] at hne
  · rw [absState_getReg_setReg_ne abs dst r ev he] at hne ⊢
    change ({ st.vm with cu := cu' }.setReg dst val).getReg r = _
    rw [vmState_getReg_setReg_ne _ dst r val he]
    exact hinv.regInv r hr hne

private theorem checkNextEdge_inv {ir : PackedIrProg} {plan : ElidePlan} {E : UInt32 → UInt64}
    {st' : ElideState} {absAfter : ElideAbsState}
    (hinv : CertInv E st' absAfter)
    (hedge : checkNextEdge ir plan st'.vm.pc absAfter = true)
    (hlt : st'.vm.pc < ir.numSlots)
    (hact : plan.slotActive.test st'.vm.pc = true) :
    ∃ E', CertInv E' st' plan.slotAbs[st'.vm.pc]! := by
  unfold checkNextEdge at hedge
  have hnge : ¬ st'.vm.pc ≥ ir.numSlots := by omega
  simp only [hnge, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hedge
  split at hedge
  · exact certEntails_sound hinv hedge
  · cases hedge

private theorem certInv_setWin_setSpill {E : UInt32 → UInt64} {st : ElideState} {abs : ElideAbsState}
    (hinv : CertInv E st abs) (h : UInt8) (spill : Bool) (word : UInt8)
    (f : ElideFact) (lw : LiveWindow) (hcap : CapMatchesFact E st.vm f lw) :
    CertInv E ((st.setWin h (some lw)).setSpillIf spill word (some lw))
      ((abs.setWin h f).setSpillIf spill word f) := by
  have hslot : SlotMatchesFact E st.vm f (some lw) := fun _ => ⟨lw, rfl, hcap⟩
  have hvm : (st.setWin h (some lw)).vm = st.vm := by unfold ElideState.setWin; split <;> rfl
  have hslotW : SlotMatchesFact E (st.setWin h (some lw)).vm f (some lw) := hvm.symm ▸ hslot
  have hw : CertInv E (st.setWin h (some lw)) (abs.setWin h f) := by
    unfold ElideState.setWin ElideAbsState.setWin
    split
    · exact ⟨hinv.constZero, hinv.regInv, hslot, hinv.win1Inv, hinv.s0Inv, hinv.s1Inv, hinv.s2Inv, hinv.s3Inv⟩
    · exact ⟨hinv.constZero, hinv.regInv, hinv.win0Inv, hslot, hinv.s0Inv, hinv.s1Inv, hinv.s2Inv, hinv.s3Inv⟩
  unfold ElideState.setSpillIf ElideAbsState.setSpillIf
  split
  · rename_i hsp
    have hlt4 : word < 4 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hsp).2
    have hcases : word = 0 ∨ word = 1 ∨ word = 2 ∨ word = 3 := by
      have hn : word.toNat < 4 := hlt4
      have : word.toNat = 0 ∨ word.toNat = 1 ∨ word.toNat = 2 ∨ word.toNat = 3 := by omega
      rcases this with h0 | h1 | h2 | h3
      · exact Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0))
      · exact Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)))
      · exact Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h2))))
      · exact Or.inr (Or.inr (Or.inr (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h3))))
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨hw.constZero, hw.regInv, hw.win0Inv, hw.win1Inv, hslotW, hw.s1Inv, hw.s2Inv, hw.s3Inv⟩
    · exact ⟨hw.constZero, hw.regInv, hw.win0Inv, hw.win1Inv, hw.s0Inv, hslotW, hw.s2Inv, hw.s3Inv⟩
    · exact ⟨hw.constZero, hw.regInv, hw.win0Inv, hw.win1Inv, hw.s0Inv, hw.s1Inv, hslotW, hw.s3Inv⟩
    · exact ⟨hw.constZero, hw.regInv, hw.win0Inv, hw.win1Inv, hw.s0Inv, hw.s1Inv, hw.s2Inv, hslotW⟩
  · exact hw

private theorem getSpill_inv {E : UInt32 → UInt64} {st : ElideState} {abs : ElideAbsState}
    (hinv : CertInv E st abs) (word : UInt8) (hlt : word < 4) :
    SlotMatchesFact E st.vm (abs.spills.get word) (st.spills.get word) := by
  have hn : word.toNat < 4 := hlt
  have : word.toNat = 0 ∨ word.toNat = 1 ∨ word.toNat = 2 ∨ word.toNat = 3 := by omega
  rcases this with h0 | h1 | h2 | h3
  · have hw : word = 0 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0); subst hw; exact hinv.s0Inv
  · have hw : word = 1 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1); subst hw; exact hinv.s1Inv
  · have hw : word = 2 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h2); subst hw; exact hinv.s2Inv
  · have hw : word = 3 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h3); subst hw; exact hinv.s3Inv

private theorem getWin_inv {E : UInt32 → UInt64} {st : ElideState} {abs : ElideAbsState}
    (hinv : CertInv E st abs) (h : UInt8) :
    SlotMatchesFact E st.vm (abs.getWin h) (st.getWin h) := by
  unfold ElideAbsState.getWin ElideState.getWin
  split
  · exact hinv.win0Inv
  · exact hinv.win1Inv

/-- Characterizes single-slot memory load/store operations handled by `checkMemDecision`. -/
def IsElideMemOp (op : IrOpView) (w : MemWidth) (base : Reg) (origOff : Int16)
    (isStore : Bool) : Prop :=
  match op with
  | .ldx w' _ base' off' | .fastWinLoad _ w' _ base' off' _ =>
    w' = w ∧ base' = base ∧ off' = origOff ∧ isStore = false
  | .stx w' base' _ off' | .fastWinStoreReg _ w' base' _ off' _
  | .stImm w' base' off' _ | .fastWinStoreImm _ w' base' off' _ _ =>
    w' = w ∧ base' = base ∧ off' = origOff ∧ isStore = true
  | _ => False

private theorem checkElide_slotAt {ir : PackedIrProg} {plan : ElidePlan}
    (hchk : checkElide ir plan = true) {pc : Nat}
    (hlt : pc < ir.numSlots) (hact : plan.slotActive.test pc = true) :
    checkSlotAt ir plan pc = true := by
  unfold checkElide at hchk
  simp only [Bool.and_eq_true] at hchk
  have hall := forRange_all_true ir.numSlots _ hchk.2 pc hlt
  simpa [hact] using hall

/-- **Certificate Soundness on Elided Window Accesses (`checkedElide_sound`):**
    Under `checkElide ir plan = true`, at every reachable active state `st` (`ElideMachineInv`)
    where slot `pc = st.vm.pc` is a memory load/store (`IsElideMemOp`) with `dKind = 2` (elided
    check reusing `win0`/`win1`) or `dKind = 3` (reloading spilled `host_delta` from `spills[0..3]`):
    1. The cached `LiveWindow` capability `lw` IS PRESENT (`some lw`, never misses or deopts!),
    2. Re-anchoring `lw` to `(base, origOff, dDelta)` yields a `WinValid st.vm lw'` capability
       covering `[baseVal + origOff, baseVal + origOff + w.bytes)` with matching `writable`
       permission (`isStore = true → lw.writable = true`), and
    3. Direct `readRegionBytes` / `writeRegionBytes` at `lw.hostOff + dDelta` agrees identically
       with `GuestMem.load` / `GuestMem.store`! -/
theorem checkedElide_sound {ir : PackedIrProg} {plan : ElidePlan} {st : ElideState}
    (hchk : checkElide ir plan = true)
    (hinv : ElideMachineInv ir plan st)
    (hrun : st.halted = none) (hpend : st.pending = none) (hent : st.enteredFast = true)
    (hlt : st.vm.pc < ir.numSlots) (hact : plan.slotActive.test st.vm.pc = true)
    {w : MemWidth} {base : Reg} {origOff : Int16} {isStore : Bool}
    (hop : IsElideMemOp (ir.getSlot st.vm.pc) w base origOff isStore)
    (helide : dKind (plan.at st.vm.pc) = 2 ∨ dKind (plan.at st.vm.pc) = 3) :
    let d := plan.at st.vm.pc
    let slot := if dKind d == 2 then st.getWin (dH d) else st.spills.get (dWord d)
    ∃ lw : LiveWindow,
      slot = some lw ∧
      (dDelta d).toNat + w.bytes.toNat ≤ lw.span ∧
      (isStore = true → lw.writable = true) ∧
      WinValid st.vm (reanchorWin st.vm lw base origOff (dDelta d)) ∧
      some (readRegionBytes (getRegion st.vm.mem lw.region) w (lw.hostOff + (dDelta d).toNat)) =
        st.vm.mem.load w (st.vm.getReg base + sextInt64 origOff.toInt) ∧
      (isStore = true → ∀ val,
        some (writeRegionBytes st.vm.mem lw.region (lw.hostOff + (dDelta d).toNat) w val) =
          st.vm.mem.store w (st.vm.getReg base + sextInt64 origOff.toInt) val) := by
  obtain ⟨E, hcert⟩ := hinv.certAt hrun hpend hent hlt hact
  have hsl := checkElide_slotAt hchk hlt hact
  unfold checkSlotAt at hsl
  split at hsl
  · cases hsl
  obtain ⟨loadDst, hmem⟩ : ∃ loadDst,
      checkMemDecision ir plan st.vm.pc plan.slotAbs[st.vm.pc]! (plan.at st.vm.pc)
        w base origOff isStore loadDst = true := by
    generalize hget : ir.getSlot st.vm.pc = op at hop hsl
    cases op <;> try exact False.elim hop
    all_goals
      rcases hop with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨_, hsl⟩
  unfold checkMemDecision at hmem
  dsimp only at hmem ⊢
  rcases helide with hk2 | hk3
  · have hnk0 : (dKind (plan.at st.vm.pc) == 0) = false := by rw [hk2]; decide
    have hnk1 : (dKind (plan.at st.vm.pc) == 1) = false := by rw [hk2]; decide
    have hk2B : (dKind (plan.at st.vm.pc) == 2) = true := by rw [hk2]; decide
    simp only [hk2B, hnk0, hnk1, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hmem ⊢
    rcases hmem with ⟨⟨_, hbaseLt⟩, ⟨⟨⟨⟨⟨hvid, hfAct⟩, hveq⟩, hwrOk⟩, hspanOk⟩, hdeltaOk⟩, _⟩
    obtain ⟨lw, hlw, hcap⟩ := getWin_inv hcert (dH (plan.at st.vm.pc)) hfAct
    have hreg := hcert.regInv base hbaseLt hvid
    rw [hveq] at hreg
    obtain ⟨hwinV, hspEq, hwrEq, hldEq, hstEq⟩ :=
      capMatchesFact_reanchor_winValid hcap hreg hdeltaOk hspanOk
    refine ⟨lw, hlw, by rw [hspEq]; exact hspanOk, fun hst => ?_, hwinV, hldEq, fun hst => ?_⟩
    · simp [hst] at hwrOk; exact hwrEq.trans hwrOk
    · simp [hst] at hwrOk; exact hstEq hwrOk
  · have hnk2 : (dKind (plan.at st.vm.pc) == 2) = false := by rw [hk3]; decide
    have hnk0 : (dKind (plan.at st.vm.pc) == 0) = false := by rw [hk3]; decide
    have hnk1 : (dKind (plan.at st.vm.pc) == 1) = false := by rw [hk3]; decide
    simp only [hnk2, hnk0, hnk1, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hmem ⊢
    rcases hmem with ⟨⟨_, hbaseLt⟩, ⟨⟨⟨⟨⟨⟨hwlt, hvid⟩, hfAct⟩, hveq⟩, hwrOk⟩, hspanOk⟩, hdeltaOk⟩, _⟩
    obtain ⟨lw, hlw, hcap⟩ := getSpill_inv hcert (dWord (plan.at st.vm.pc)) hwlt hfAct
    have hreg := hcert.regInv base hbaseLt hvid
    rw [hveq] at hreg
    obtain ⟨hwinV, hspEq, hwrEq, hldEq, hstEq⟩ :=
      capMatchesFact_reanchor_winValid hcap hreg hdeltaOk hspanOk
    refine ⟨lw, hlw, by rw [hspEq]; exact hspanOk, fun hst => ?_, hwinV, hldEq, fun hst => ?_⟩
    · simp [hst] at hwrOk; exact hwrEq.trans hwrOk
    · simp [hst] at hwrOk; exact hstEq hwrOk

/-- Whenever `elideFastStep` stops (`= none`) on a non-halted state, `st.pending = none` (`ObservePt`)! -/
theorem elideFastStep_none_isObserve (ir : PackedIrProg) (plan : ElidePlan) (st : ElideState)
    (hrun : st.halted = none) (hstop : elideFastStep ir plan st = none) :
    st.pending = none := by
  unfold elideFastStep at hstop
  simp only [hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hstop
  cases hp : st.pending with
  | none => rfl
  | some p =>
    rw [hp] at hstop
    dsimp only at hstop
    cases hr : p.rem <;> simp [hr] at hstop

private theorem execElideLoad_sim {ir : PackedIrProg} {plan : ElidePlan} {st st' : ElideState}
    {E : UInt32 → UInt64} (hcert : CertInv E st plan.slotAbs[st.vm.pc]!)
    {w : MemWidth} {dst base : Reg} {origOff : Int16}
    (hdLt : dst.toNat < 11) (hbLt : base.toNat < 11)
    (hmem : checkMemDecision ir plan st.vm.pc plan.slotAbs[st.vm.pc]! (plan.at st.vm.pc)
              w base origOff false (some dst) = true)
    (hex : execElideLoad st { st.vm with cu := st.vm.cu - 1 } (st.vm.pc + 1) (plan.at st.vm.pc) w dst base = some st') :
    let vm1 := { st.vm with cu := st.vm.cu - 1 }
    ∃ v, vm1.mem.load w (vm1.getReg base + sextInt64 origOff.toInt) = some v ∧
      st'.vm = { vm1.setReg dst v with pc := st.vm.pc + 1 } ∧
      st'.pending = st.pending ∧ st'.halted = st.halted ∧ st'.enteredFast = st.enteredFast ∧
      (st'.vm.pc < ir.numSlots → plan.slotActive.test st'.vm.pc = true →
        ∃ E', CertInv E' st' plan.slotAbs[st'.vm.pc]!) := by
  dsimp only
  let vm1 := { st.vm with cu := st.vm.cu - 1 }
  generalize plan.at st.vm.pc = d at hex hmem
  generalize plan.slotAbs[st.vm.pc]! = abs at hcert hmem
  have hcert1 : CertInv E { st with vm := vm1 } abs :=
    certInv_vm_nonMem_update hcert rfl (fun r hr hne => hcert.regInv r hr hne)
  unfold execElideLoad at hex; dsimp only at hex
  unfold checkMemDecision at hmem; dsimp only at hmem
  by_cases hk1 : (dKind d == 1) = true
  · have hk0 : (dKind d == 0) = false := by
      have he : dKind d = 1 := beq_iff_eq.mp hk1
      rw [he]; decide
    simp only [hk1, hk0, Bool.false_eq_true, ↓reduceIte] at hex
    simp only [hk1, hk0, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at hmem
    rcases hmem with ⟨_, ⟨⟨⟨hvid, _⟩, hspanOk⟩, hdeltaOk⟩, hedge⟩
    cases hcw : checkWindow vm1.mem base (vm1.getReg base) (dMin d).toInt (dSpan d).toNat (dWr d) with
    | none => rw [hcw] at hex; cases hex
    | some lw =>
      rw [hcw] at hex; dsimp only at hex
      split at hex
      · injection hex with hex; subst hex
        have hreg := hcert1.regInv base hbLt hvid
        have hcap := capMatchesFact_of_checkWindow hvid hreg hcw
        obtain ⟨_, _, _, hldEq, _⟩ :=
          capMatchesFact_reanchor_winValid hcap hreg hdeltaOk hspanOk
        let rval := readRegionBytes (getRegion vm1.mem lw.region) w (lw.hostOff + (dDelta d).toNat)
        let st1 := (st.setWin (dH d) (some lw)).setSpillIf (dSpill d) (dWord d) (some lw)
        have hmw := setWin_meta st (dH d) (some lw)
        have hms := setSpillIf_meta (st.setWin (dH d) (some lw)) (dSpill d) (dWord d) (some lw)
        refine ⟨rval, hldEq.symm, rfl, hms.1.trans hmw.1, hms.2.1.trans hmw.2.1, hms.2.2.trans hmw.2.2,
          fun hlt' hact' => ?_⟩
        have hc1 := certInv_setWin_setSpill hcert (dH d) (dSpill d) (dWord d) _ lw hcap
        have hvm1Eq : st1.vm = st.vm := (setSpillIf_vm _ _ _ _).trans (setWin_vm _ _ _)
        have hc2 := certInv_setReg_untracked hc1 (st.vm.cu - 1) dst rval (st.vm.pc + 1) hdLt
        rw [hvm1Eq] at hc2
        exact checkNextEdge_inv hc2 hedge hlt' hact'
      · cases hex
  · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at hex hmem
    by_cases hk2 : (dKind d == 2) = true
    · have hk0 : (dKind d == 0) = false := by
        have he : dKind d = 2 := beq_iff_eq.mp hk2
        rw [he]; decide
      simp only [hk2, hk0, Bool.false_eq_true, ↓reduceIte] at hex
      simp only [hk2, hk0, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hmem
      rcases hmem with ⟨_, ⟨⟨⟨⟨⟨hvid, hfAct⟩, hveq⟩, _⟩, hspanOk⟩, hdeltaOk⟩, hedge⟩
      obtain ⟨lw, hlw, hcap⟩ := getWin_inv hcert1 (dH d) hfAct
      change st.getWin (dH d) = some lw at hlw
      rw [hlw] at hex; dsimp only at hex
      split at hex
      · injection hex with hex; subst hex
        have hreg := hcert1.regInv base hbLt hvid
        rw [hveq] at hreg
        obtain ⟨_, _, _, hldEq, _⟩ :=
          capMatchesFact_reanchor_winValid hcap hreg hdeltaOk hspanOk
        let rval := readRegionBytes (getRegion vm1.mem lw.region) w (lw.hostOff + (dDelta d).toNat)
        refine ⟨rval, hldEq.symm, rfl, rfl, rfl, rfl, fun hlt' hact' => ?_⟩
        have hc2 := certInv_setReg_untracked hcert (st.vm.cu - 1) dst rval (st.vm.pc + 1) hdLt
        exact checkNextEdge_inv hc2 hedge hlt' hact'
      · cases hex
    · simp only [hk2, Bool.false_eq_true, ↓reduceIte] at hex hmem
      by_cases hk3 : (dKind d == 3) = true
      · have hk0 : (dKind d == 0) = false := by
          have he : dKind d = 3 := beq_iff_eq.mp hk3
          rw [he]; decide
        simp only [hk3, hk0, Bool.false_eq_true, ↓reduceIte] at hex
        simp only [hk0, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hmem
        rcases hmem with ⟨_, ⟨⟨⟨⟨⟨⟨hwlt, hvid⟩, hfAct⟩, hveq⟩, _⟩, hspanOk⟩, hdeltaOk⟩, hedge⟩
        obtain ⟨lw, hlw, hcap⟩ := getSpill_inv hcert1 (dWord d) hwlt hfAct
        change st.spills.get (dWord d) = some lw at hlw
        rw [hlw] at hex; dsimp only at hex
        split at hex
        · injection hex with hex; subst hex
          have hreg := hcert1.regInv base hbLt hvid
          rw [hveq] at hreg
          obtain ⟨_, _, _, hldEq, _⟩ :=
            capMatchesFact_reanchor_winValid hcap hreg hdeltaOk hspanOk
          let rval := readRegionBytes (getRegion vm1.mem lw.region) w (lw.hostOff + (dDelta d).toNat)
          have hmw := setWin_meta st (dH d) (some lw)
          refine ⟨rval, hldEq.symm, rfl, hmw.1, hmw.2.1, hmw.2.2, fun hlt' hact' => ?_⟩
          have hc1 := certInv_setWin_setSpill hcert (dH d) false (dWord d) _ lw hcap
          have hvm1Eq : ((st.setWin (dH d) (some lw)).setSpillIf false (dWord d) (some lw)).vm = st.vm :=
            (setSpillIf_vm _ _ _ _).trans (setWin_vm _ _ _)
          have hc2 := certInv_setReg_untracked hc1 (st.vm.cu - 1) dst rval (st.vm.pc + 1) hdLt
          have hst1Eq : (st.setWin (dH d) (some lw)).setSpillIf false (dWord d) (some lw) =
              st.setWin (dH d) (some lw) := rfl
          rw [hvm1Eq, hst1Eq] at hc2
          exact checkNextEdge_inv hc2 hedge hlt' hact'
        · cases hex
      · simp [hk3] at hex

private theorem execElideStore_sim {ir : PackedIrProg} {plan : ElidePlan} {st st' : ElideState}
    {E : UInt32 → UInt64} (hcert : CertInv E st plan.slotAbs[st.vm.pc]!)
    {w : MemWidth} {base : Reg} {origOff : Int16} {val : UInt64}
    (hbLt : base.toNat < 11)
    (hmem : checkMemDecision ir plan st.vm.pc plan.slotAbs[st.vm.pc]! (plan.at st.vm.pc)
              w base origOff true none = true)
    (hex : execElideStore st { st.vm with cu := st.vm.cu - 1 } (st.vm.pc + 1) (plan.at st.vm.pc) w base val = some st') :
    let vm1 := { st.vm with cu := st.vm.cu - 1 }
    ∃ mem', vm1.mem.store w (vm1.getReg base + sextInt64 origOff.toInt) val = some mem' ∧
      st'.vm = { vm1 with mem := mem', pc := st.vm.pc + 1 } ∧
      st'.pending = st.pending ∧ st'.halted = st.halted ∧ st'.enteredFast = st.enteredFast ∧
      (st'.vm.pc < ir.numSlots → plan.slotActive.test st'.vm.pc = true →
        ∃ E', CertInv E' st' plan.slotAbs[st'.vm.pc]!) := by
  dsimp only
  let vm1 := { st.vm with cu := st.vm.cu - 1 }
  generalize plan.at st.vm.pc = d at hex hmem
  generalize plan.slotAbs[st.vm.pc]! = abs at hcert hmem
  have hcert1 : CertInv E { st with vm := vm1 } abs :=
    certInv_vm_nonMem_update hcert rfl (fun r hr hne => hcert.regInv r hr hne)
  unfold execElideStore at hex; dsimp only at hex
  unfold checkMemDecision at hmem; dsimp only at hmem
  have trStore : ∀ {st1 : ElideState} {abs1 : ElideAbsState} {rid off},
      CertInv E st1 abs1 → st1.vm = st.vm →
      CertInv E { st1 with vm := { vm1 with mem := writeRegionBytes vm1.mem rid off w val, pc := st.vm.pc + 1 } } abs1 := by
    intro st1 abs1 rid off hc hvm
    have hlay : MemLayoutEq st1.vm.mem (writeRegionBytes vm1.mem rid off w val) := by
      rw [hvm]; exact memLayoutEq_writeRegionBytes st.vm.mem rid off w val
    have trF : ∀ {f slot}, SlotMatchesFact E st1.vm f slot →
        SlotMatchesFact E { vm1 with mem := writeRegionBytes vm1.mem rid off w val, pc := st.vm.pc + 1 } f slot :=
      fun hs hf => let ⟨lw, h1, h2⟩ := hs hf; ⟨lw, h1, capMatchesFact_of_memLayoutEq h2 hlay⟩
    exact ⟨hc.constZero, fun r hr hne => by
        change st.vm.getReg r = _; rw [← hvm]; exact hc.regInv r hr hne,
      trF hc.win0Inv, trF hc.win1Inv, trF hc.s0Inv, trF hc.s1Inv, trF hc.s2Inv, trF hc.s3Inv⟩
  by_cases hk1 : (dKind d == 1) = true
  · have hk0 : (dKind d == 0) = false := by
      have he : dKind d = 1 := beq_iff_eq.mp hk1
      rw [he]; decide
    simp only [hk1, hk0, Bool.false_eq_true, ↓reduceIte] at hex
    cases hwrB : dWr d with
    | false => simp [hwrB] at hex
    | true =>
      simp only [hwrB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hex
      simp only [hk1, hk0, hwrB, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or,
        Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at hmem
      rcases hmem with ⟨_, ⟨⟨⟨hvid, _⟩, hspanOk⟩, hdeltaOk⟩, hedge⟩
      cases hcw : checkWindow vm1.mem base (vm1.getReg base) (dMin d).toInt (dSpan d).toNat true with
      | none => rw [hcw] at hex; cases hex
      | some lw =>
        rw [hcw] at hex; dsimp only at hex
        split at hex
        · injection hex with hex; subst hex
          have hreg := hcert1.regInv base hbLt hvid
          have hcap := capMatchesFact_of_checkWindow hvid hreg hcw
          obtain ⟨_, _, _, _, hstEq⟩ :=
            capMatchesFact_reanchor_winValid hcap hreg hdeltaOk hspanOk
          have hmw := setWin_meta st (dH d) (some lw)
          have hms := setSpillIf_meta (st.setWin (dH d) (some lw)) (dSpill d) (dWord d) (some lw)
          refine ⟨_, (hstEq rfl val).symm, rfl, hms.1.trans hmw.1, hms.2.1.trans hmw.2.1, hms.2.2.trans hmw.2.2,
            fun hlt' hact' => ?_⟩
          have hc1 := certInv_setWin_setSpill hcert (dH d) (dSpill d) (dWord d) _ lw hcap
          have hvmEq : ((st.setWin (dH d) (some lw)).setSpillIf (dSpill d) (dWord d) (some lw)).vm = st.vm :=
            (setSpillIf_vm _ _ _ _).trans (setWin_vm _ _ _)
          exact checkNextEdge_inv (trStore hc1 hvmEq) hedge hlt' hact'
        · cases hex
  · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at hex hmem
    by_cases hk2 : (dKind d == 2) = true
    · have hk0 : (dKind d == 0) = false := by
        have he : dKind d = 2 := beq_iff_eq.mp hk2
        rw [he]; decide
      simp only [hk2, hk0, Bool.false_eq_true, ↓reduceIte] at hex
      simp only [hk2, hk0, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or,
        Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hmem
      rcases hmem with ⟨_, ⟨⟨⟨⟨⟨hvid, hfAct⟩, hveq⟩, hfWr⟩, hspanOk⟩, hdeltaOk⟩, hedge⟩
      obtain ⟨lw, hlw, hcap⟩ := getWin_inv hcert1 (dH d) hfAct
      change st.getWin (dH d) = some lw at hlw
      rw [hlw] at hex; dsimp only at hex
      split at hex
      · injection hex with hex; subst hex
        have hreg := hcert1.regInv base hbLt hvid
        rw [hveq] at hreg
        obtain ⟨_, _, _, _, hstEq⟩ :=
          capMatchesFact_reanchor_winValid hcap hreg hdeltaOk hspanOk
        refine ⟨_, (hstEq hfWr val).symm, rfl, rfl, rfl, rfl, fun hlt' hact' => ?_⟩
        exact checkNextEdge_inv (trStore hcert rfl) hedge hlt' hact'
      · cases hex
    · simp only [hk2, Bool.false_eq_true, ↓reduceIte] at hex hmem
      by_cases hk3 : (dKind d == 3) = true
      · have hk0 : (dKind d == 0) = false := by
          have he : dKind d = 3 := beq_iff_eq.mp hk3
          rw [he]; decide
        simp only [hk3, hk0, Bool.false_eq_true, ↓reduceIte] at hex
        simp only [hk0, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or,
          Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hmem
        rcases hmem with ⟨_, ⟨⟨⟨⟨⟨⟨hwlt, hvid⟩, hfAct⟩, hveq⟩, hfWr⟩, hspanOk⟩, hdeltaOk⟩, hedge⟩
        obtain ⟨lw, hlw, hcap⟩ := getSpill_inv hcert1 (dWord d) hwlt hfAct
        change st.spills.get (dWord d) = some lw at hlw
        rw [hlw] at hex; dsimp only at hex
        split at hex
        · injection hex with hex; subst hex
          have hreg := hcert1.regInv base hbLt hvid
          rw [hveq] at hreg
          obtain ⟨_, _, _, _, hstEq⟩ :=
            capMatchesFact_reanchor_winValid hcap hreg hdeltaOk hspanOk
          have hmw := setWin_meta st (dH d) (some lw)
          refine ⟨_, (hstEq hfWr val).symm, rfl, hmw.1, hmw.2.1, hmw.2.2, fun hlt' hact' => ?_⟩
          have hc1 := certInv_setWin_setSpill hcert (dH d) false (dWord d) _ lw hcap
          have hvmEq : ((st.setWin (dH d) (some lw)).setSpillIf false (dWord d) (some lw)).vm = st.vm :=
            (setSpillIf_vm _ _ _ _).trans (setWin_vm _ _ _)
          have hst1Eq : (st.setWin (dH d) (some lw)).setSpillIf false (dWord d) (some lw) =
              st.setWin (dH d) (some lw) := rfl
          rw [hst1Eq] at hc1 hvmEq
          exact checkNextEdge_inv (trStore hc1 hvmEq) hedge hlt' hact'
        · cases hex
      · simp [hk3] at hex

/-- **1-Step Exact Lockstep Simulation (`elideFastStep_sim`):**
    Every fast step of `elideFastStep` under `checkElide ir plan = true` matches `packedDeoptStep`
    1-for-1 and preserves `ElideBridgeRel`! -/
theorem elideFastStep_sim {ir : PackedIrProg} {plan : ElidePlan} (sys : SyscallHandler)
    (hchk : checkElide ir plan = true)
    {ps : PackedPhaseState} {st st' : ElideState}
    (hrel : ElideBridgeRel ir plan ps st)
    (hfast : elideFastStep ir plan st = some st') :
    ∃ ps', packedDeoptStep ir sys ps = some ps' ∧ ElideBridgeRel ir plan ps' st' := by
  obtain ⟨rfl, hinv⟩ := hrel
  unfold elideFastStep at hfast
  cases hhalt : st.halted with
  | some c => simp [hhalt] at hfast
  | none =>
    simp only [hhalt, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hfast
    cases hpend : st.pending with
    | some p =>
      rw [hpend] at hfast; dsimp only at hfast
      obtain ⟨_, hent, hrem, hrwfNext, hnextCert⟩ := hinv.pendSpec p hpend
      cases hremC : p.rem with
      | zero =>
        rw [hremC] at hfast; dsimp only at hfast
        injection hfast with hfast; subst hfast
        refine ⟨.running (PackedIrState.clearWins p.nextVm false), ?_, ?_⟩
        · simp [ElideState.toPhaseState, hhalt, hpend, hremC, packedDeoptStep]
        · refine ⟨by simp [ElideState.toPhaseState, hhalt], ?_⟩
          exact {
            noGaps   := fun he => hinv.noGaps he
            regsWf   := fun _ => hrwfNext
            pendSpec := fun _ hp => by simp at hp
            certAt   := fun _ _ _ hlt hact => by
              dsimp only at hlt hact
              have hnc := hnextCert hlt hact
              simpa [hhalt] using hnc
          }
      | succ r =>
        rw [hremC] at hfast; dsimp only at hfast
        injection hfast with hfast; subst hfast
        refine ⟨.pendingCont r (PackedIrState.clearWins p.nextVm false) p.shortVm (p.elapsed + 1), ?_, ?_⟩
        · simp [ElideState.toPhaseState, hhalt, hpend, hremC, packedDeoptStep]
        · refine ⟨by simp [ElideState.toPhaseState, hhalt], ?_⟩
          exact {
            noGaps   := fun he => hinv.noGaps he
            regsWf   := fun he => hinv.regsWf he
            pendSpec := fun p' hp' => by
              dsimp only at hp'
              injection hp' with hp'; subst hp'
              refine ⟨by simp [hhalt], hent, by show r ≤ 15; rw [hremC] at hrem; omega,
                hrwfNext, fun hlt' hact' => ?_⟩
              have hnc := hnextCert hlt' hact'
              simpa [hhalt] using hnc
            certAt   := fun _ hp' => by simp at hp'
          }
    | none =>
      rw [hpend] at hfast; dsimp only at hfast
      cases hent : st.enteredFast with
      | false => simp [hent] at hfast
      | true =>
        have hnoGaps := hinv.noGaps hent
        have hrwf := hinv.regsWf hent
        simp only [hent, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfast
        by_cases hcu : st.vm.cu ≤ 0
        · simp only [hcu, ↓reduceIte] at hfast
          injection hfast with hfast; subst hfast
          refine ⟨.halted .outOfCompute st.vm, ?_, ?_⟩
          · simp [ElideState.toPhaseState, hhalt, hpend, packedDeoptStep, stepPackedIr, hcu, PackedIrState.clearWins]
          · refine ⟨by simp [ElideState.toPhaseState], ?_⟩
            exact {
              noGaps   := fun _ => hnoGaps
              regsWf   := fun _ => hrwf
              pendSpec := fun _ hp => by simp [hpend] at hp
              certAt   := fun hh => by simp at hh
            }
        · simp only [hcu, ↓reduceIte] at hfast
          by_cases hpcOob : st.vm.pc ≥ ir.numSlots
          · simp only [hpcOob, ↓reduceIte] at hfast
            injection hfast with hfast; subst hfast
            refine ⟨.halted .executionOverrun { st.vm with cu := st.vm.cu - 1 }, ?_, ?_⟩
            · simp [ElideState.toPhaseState, hhalt, hpend, packedDeoptStep, stepPackedIr, hcu, hpcOob, PackedIrState.clearWins]
            · refine ⟨by simp [ElideState.toPhaseState], ?_⟩
              exact {
                noGaps   := fun _ => hnoGaps
                regsWf   := fun _ => hrwf
                pendSpec := fun _ hp => by simp [hpend] at hp
                certAt   := fun hh => by simp at hh
              }
          · simp only [hpcOob, ↓reduceIte] at hfast
            have hlt : st.vm.pc < ir.numSlots := by omega
            cases hact : plan.slotActive.test st.vm.pc with
            | false => simp [hact] at hfast
            | true =>
              simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfast
              have hslot := checkElide_slotAt hchk hlt hact
              obtain ⟨E, hcert⟩ := hinv.certAt hhalt hpend hent hlt hact
              have hszOk : st.vm.pc < plan.slotAbs.size := by
                unfold checkSlotAt at hslot
                split at hslot
                · cases hslot
                · omega
              unfold checkSlotAt at hslot
              have hngeSz : ¬ st.vm.pc ≥ plan.slotAbs.size := by omega
              simp only [hngeSz, ↓reduceIte] at hslot
              have hdeoptBase : packedDeoptStep ir sys st.toPhaseState =
                  packedDeoptStep ir sys (.running (PackedIrState.clearWins st.vm false)) := by
                simp [ElideState.toPhaseState, hhalt, hpend]
              rw [hdeoptBase]
              have hstepBase : stepPackedIr ir sys (PackedIrState.clearWins st.vm false) =
                  stepOpView ir sys (ir.getSlot st.vm.pc) (PackedIrState.clearWins st.vm false) false := by
                unfold stepPackedIr
                simp [PackedIrState.clearWins, hcu, hpcOob]
              have mkContInv : ∀ (vm' : VmState) (absAfter : ElideAbsState),
                  RegsWf vm' →
                  CertInv E { st with vm := vm' } absAfter →
                  checkNextEdge ir plan vm'.pc absAfter = true →
                  ElideBridgeRel ir plan (.running (PackedIrState.clearWins vm' false))
                    (ElideState.mk vm' st.win0 st.win1 st.spills none none true) := by
                intro vm' absAfter hrwf' hc' hedge'
                have hstEq : ElideState.mk vm' st.win0 st.win1 st.spills none none true =
                    { st with vm := vm' } := by
                  cases st
                  dsimp only at hhalt hpend hent ⊢
                  subst hhalt; subst hpend; subst hent
                  rfl
                refine ⟨rfl, ?_⟩
                exact {
                  noGaps   := fun _ => hnoGaps
                  regsWf   := fun _ => hrwf'
                  pendSpec := fun _ hp => by simp at hp
                  certAt   := fun _ _ _ hlt' hact' => by
                    rw [hstEq]
                    exact checkNextEdge_inv hc' hedge' hlt' hact'
                }
              have hvm1Reg : ∀ r : Reg, ({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg r = st.vm.getReg r :=
                fun _ => rfl
              generalize hop : ir.getSlot st.vm.pc = op at hfast hslot hstepBase
              cases op with
              | alu64Imm aop dst imm =>
                dsimp only at hfast hslot
                split at hfast
                · rename_i hdLt
                  rw [hvm1Reg dst] at hfast
                  cases hev : evalAlu64 ir.version aop true (st.vm.getReg dst) (sext32To64 imm) with
                  | none => rw [hev] at hfast; cases hfast
                  | some val =>
                    rw [hev] at hfast; dsimp only at hfast
                    injection hfast with hfast; subst hfast
                    simp only [Bool.and_eq_true] at hslot
                    refine ⟨_, ?_, mkContInv _ _ (regsWf_setReg_pc hrwf (st.vm.cu - 1) dst val (st.vm.pc + 1)) ?_ hslot.2⟩
                    · rw [packedDeoptStep, hstepBase]
                      simp only [VmState.getReg] at hev
                      simp [stepOpView, IrOpView.slotSpan, VmState.getReg, hev,
                            PackedIrState.setReg, PackedIrState.clearWins, PackedIrState.invalidateWin]
                    · unfold absAfterAlu64Imm
                      cases aop <;>
                        try (exact certInv_setReg_untracked hcert (st.vm.cu - 1) dst val (st.vm.pc + 1) hdLt)
                      · -- `.add`
                        dsimp only
                        split
                        · rename_i hvid
                          refine certInv_setReg_affine hcert hrwf (st.vm.cu - 1) dst val _ (st.vm.pc + 1) hdLt fun _ => ?_
                          simp only [evalAlu64] at hev
                          injection hev with hev; subst hev
                          have hr := hcert.regInv dst hdLt (bne_iff_ne.mp hvid)
                          rw [hr, int64_add_toUInt64, i32ToI64_toUInt64, UInt64.add_assoc]
                        · exact certInv_setReg_untracked hcert (st.vm.cu - 1) dst val (st.vm.pc + 1) hdLt
                      · -- `.sub`
                        dsimp only
                        split
                        · rename_i hnswap
                          have hswF : ir.version.swapSubImm = false := by simpa using hnswap
                          split
                          · rename_i hvid
                            refine certInv_setReg_affine hcert hrwf (st.vm.cu - 1) dst val _ (st.vm.pc + 1) hdLt fun _ => ?_
                            simp only [evalAlu64, hswF, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hev
                            injection hev with hev; subst hev
                            have hr := hcert.regInv dst hdLt (bne_iff_ne.mp hvid)
                            rw [hr, int64_sub_toUInt64, i32ToI64_toUInt64]
                            apply UInt64.eq_of_toBitVec_eq
                            simp [UInt64.toBitVec_add, UInt64.toBitVec_sub, BitVec.sub_eq_add_neg, BitVec.add_assoc]
                          · exact certInv_setReg_untracked hcert (st.vm.cu - 1) dst val (st.vm.pc + 1) hdLt
                        · exact certInv_setReg_untracked hcert (st.vm.cu - 1) dst val (st.vm.pc + 1) hdLt
                      · -- `.mov`
                        refine certInv_setReg_affine hcert hrwf (st.vm.cu - 1) dst val _ (st.vm.pc + 1) hdLt fun _ => ?_
                        simp only [evalAlu64] at hev
                        injection hev with hev; subst hev
                        rw [hcert.constZero, i32ToI64_toUInt64, UInt64.zero_add]
                · cases hfast
              | alu64Reg aop dst src =>
                dsimp only at hfast hslot
                split at hfast
                · rename_i hdsLt
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdsLt
                  have hdLt : dst.toNat < 11 := hdsLt.1
                  have hsLt : src.toNat < 11 := hdsLt.2
                  rw [hvm1Reg dst, hvm1Reg src] at hfast
                  cases hev : evalAlu64 ir.version aop false (st.vm.getReg dst) (st.vm.getReg src) with
                  | none => rw [hev] at hfast; cases hfast
                  | some val =>
                    rw [hev] at hfast; dsimp only at hfast
                    injection hfast with hfast; subst hfast
                    simp only [Bool.and_eq_true] at hslot
                    refine ⟨_, ?_, mkContInv _ _ (regsWf_setReg_pc hrwf (st.vm.cu - 1) dst val (st.vm.pc + 1)) ?_ hslot.2⟩
                    · rw [packedDeoptStep, hstepBase]
                      simp only [VmState.getReg] at hev
                      simp [stepOpView, IrOpView.slotSpan, VmState.getReg, hev,
                            PackedIrState.setReg, PackedIrState.clearWins, PackedIrState.invalidateWin]
                    · unfold absAfterAlu64Reg
                      cases aop <;>
                        try (exact certInv_setReg_untracked hcert (st.vm.cu - 1) dst val (st.vm.pc + 1) hdLt)
                      · -- `.add`
                        dsimp only
                        split
                        · rename_i hcond1
                          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond1
                          refine certInv_setReg_affine hcert hrwf (st.vm.cu - 1) dst val _ (st.vm.pc + 1) hdLt fun _ => ?_
                          simp only [evalAlu64] at hev
                          injection hev with hev; subst hev
                          have ha := hcert.regInv dst hdLt hcond1.2
                          have hb := hcert.regInv src hsLt (by rw [hcond1.1]; decide)
                          rw [hcond1.1, hcert.constZero, UInt64.zero_add] at hb
                          rw [ha, hb, int64_add_toUInt64, UInt64.add_assoc]
                        · split
                          · rename_i hcond2
                            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond2
                            refine certInv_setReg_affine hcert hrwf (st.vm.cu - 1) dst val _ (st.vm.pc + 1) hdLt fun _ => ?_
                            simp only [evalAlu64] at hev
                            injection hev with hev; subst hev
                            have ha := hcert.regInv dst hdLt (by rw [hcond2.1]; decide)
                            have hb := hcert.regInv src hsLt hcond2.2
                            rw [hcond2.1, hcert.constZero, UInt64.zero_add] at ha
                            rw [ha, hb, int64_add_toUInt64]
                            apply UInt64.eq_of_toBitVec_eq
                            simp only [UInt64.toBitVec_add, Int64.toUInt64]
                            have hswap : ∀ (x y z : BitVec 64), x + (y + z) = y + (x + z) :=
                              fun x y z => by rw [← BitVec.add_assoc x y z, BitVec.add_comm x y, BitVec.add_assoc y x z]
                            exact hswap _ _ _
                          · exact certInv_setReg_untracked hcert (st.vm.cu - 1) dst val (st.vm.pc + 1) hdLt
                      · -- `.mov`
                        refine certInv_setReg_affine hcert hrwf (st.vm.cu - 1) dst val _ (st.vm.pc + 1) hdLt fun hvid => ?_
                        simp only [evalAlu64] at hev
                        injection hev with hev; subst hev
                        exact hcert.regInv src hsLt hvid
                · cases hfast
              | alu32Imm aop dst imm =>
                dsimp only at hfast hslot
                split at hfast
                · rename_i hdLt
                  rw [hvm1Reg dst] at hfast
                  cases hev : evalAlu32 ir.version aop true (st.vm.getReg dst) (sext32To64 imm) with
                  | none => rw [hev] at hfast; cases hfast
                  | some val =>
                    rw [hev] at hfast; dsimp only at hfast
                    injection hfast with hfast; subst hfast
                    simp only [Bool.and_eq_true] at hslot
                    refine ⟨_, ?_, mkContInv _ _ (regsWf_setReg_pc hrwf (st.vm.cu - 1) dst val (st.vm.pc + 1))
                      (certInv_setReg_untracked hcert (st.vm.cu - 1) dst val (st.vm.pc + 1) hdLt) hslot.2⟩
                    rw [packedDeoptStep, hstepBase]
                    simp only [VmState.getReg] at hev
                    simp [stepOpView, IrOpView.slotSpan, VmState.getReg, hev,
                          PackedIrState.setReg, PackedIrState.clearWins, PackedIrState.invalidateWin]
                · cases hfast
              | alu32Reg aop dst src =>
                dsimp only at hfast hslot
                split at hfast
                · rename_i hdsLt
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdsLt
                  rw [hvm1Reg dst, hvm1Reg src] at hfast
                  cases hev : evalAlu32 ir.version aop false (st.vm.getReg dst) (st.vm.getReg src) with
                  | none => rw [hev] at hfast; cases hfast
                  | some val =>
                    rw [hev] at hfast; dsimp only at hfast
                    injection hfast with hfast; subst hfast
                    simp only [Bool.and_eq_true] at hslot
                    refine ⟨_, ?_, mkContInv _ _ (regsWf_setReg_pc hrwf (st.vm.cu - 1) dst val (st.vm.pc + 1))
                      (certInv_setReg_untracked hcert (st.vm.cu - 1) dst val (st.vm.pc + 1) hdsLt.1) hslot.2⟩
                    rw [packedDeoptStep, hstepBase]
                    simp only [VmState.getReg] at hev
                    simp [stepOpView, IrOpView.slotSpan, VmState.getReg, hev,
                          PackedIrState.setReg, PackedIrState.clearWins, PackedIrState.invalidateWin]
                · cases hfast
              | endian k dst =>
                dsimp only at hfast hslot
                split at hfast
                · rename_i hdLt
                  injection hfast with hfast; subst hfast
                  simp only [Bool.and_eq_true] at hslot
                  refine ⟨_, ?_, mkContInv _ _
                    (regsWf_setReg_pc hrwf (st.vm.cu - 1) dst (evalEndian k (st.vm.getReg dst)) (st.vm.pc + 1))
                    (certInv_setReg_untracked hcert (st.vm.cu - 1) dst _ (st.vm.pc + 1) hdLt) hslot.2⟩
                  rw [packedDeoptStep, hstepBase]
                  simp [stepOpView, IrOpView.slotSpan, VmState.getReg,
                        PackedIrState.setReg, PackedIrState.clearWins, PackedIrState.invalidateWin]
                · cases hfast
              | lddw dst imm64 =>
                dsimp only at hfast hslot
                split at hfast
                · rename_i hdLt
                  injection hfast with hfast; subst hfast
                  simp only [Bool.and_eq_true] at hslot
                  refine ⟨_, ?_, mkContInv _ _
                    (regsWf_setReg_pc hrwf (st.vm.cu - 1) dst imm64 (st.vm.pc + 2)) ?_ hslot.2⟩
                  · rw [packedDeoptStep, hstepBase]
                    simp [stepOpView, IrOpView.slotSpan,
                          PackedIrState.setReg, PackedIrState.clearWins, PackedIrState.invalidateWin]
                  · refine certInv_setReg_affine hcert hrwf (st.vm.cu - 1) dst imm64 _ (st.vm.pc + 2) hdLt fun _ => ?_
                    rw [hcert.constZero, UInt64.zero_add]
                · cases hfast
              | frameBump delta =>
                dsimp only at hfast hslot
                injection hfast with hfast; subst hfast
                refine ⟨_, ?_, mkContInv _ _
                  (regsWf_setReg_pc hrwf (st.vm.cu - 1) 10 (st.vm.getReg 10 + sext32To64 delta) (st.vm.pc + 1))
                  ?_ hslot⟩
                · rw [packedDeoptStep, hstepBase]
                  simp [stepOpView, IrOpView.slotSpan, VmState.getReg,
                        PackedIrState.setReg, PackedIrState.clearWins, PackedIrState.invalidateWin]
                · split
                  · rename_i hvid
                    refine certInv_setReg_affine hcert hrwf (st.vm.cu - 1) 10 _ _ (st.vm.pc + 1) (by decide) fun _ => ?_
                    have hr := hcert.regInv 10 (by decide) (bne_iff_ne.mp hvid)
                    change st.vm.getReg 10 + sext32To64 delta = _
                    rw [hr, int64_add_toUInt64, i32ToI64_toUInt64, UInt64.add_assoc]
                  · exact certInv_setReg_untracked hcert (st.vm.cu - 1) 10 _ (st.vm.pc + 1) (by decide)
              | macroOp kind spanSlots cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 =>
                cases kind <;> try (cases hfast; done)
                -- `.leaImm64`
                dsimp only at hfast hslot
                split at hfast
                · rename_i hbounds
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
                  rcases hbounds with ⟨⟨hr0, hr1⟩, hct16⟩
                  split at hfast
                  · cases hfast
                  · rename_i hcuGe
                    simp only [Bool.and_eq_true] at hslot
                    let span := if spanSlots == 0 then 1 else spanSlots.toNat
                    have hctPos : 1 ≤ decodeMacroCu cuTaken := by
                      unfold decodeMacroCu
                      by_cases hz : cuTaken = 0
                      · subst hz; decide
                      · have hzb : (cuTaken == 0) = false := beq_false_of_ne hz
                        have hnz : cuTaken.toNat ≠ 0 :=
                          fun h => hz (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
                        rw [hzb]
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        omega
                    let val := st.vm.getReg r1 + sext32To64 (Int32.ofUInt32 arg0)
                    let nextVm := { ({ st.vm with cu := st.vm.cu - Int64.ofInt (decodeMacroCu cuTaken) }).setReg r0 val with pc := st.vm.pc + span }
                    have hnextInv : CertInv E { st with vm := nextVm }
                        (if (plan.slotAbs[st.vm.pc]!.getReg r1).id != noneId then
                           plan.slotAbs[st.vm.pc]!.setReg r0 ⟨(plan.slotAbs[st.vm.pc]!.getReg r1).id,
                             (plan.slotAbs[st.vm.pc]!.getReg r1).off + i32ToI64 (Int32.ofUInt32 arg0)⟩
                         else plan.slotAbs[st.vm.pc]!.setReg r0 {}) := by
                      split
                      · rename_i hvid
                        refine certInv_setReg_affine hcert hrwf (st.vm.cu - Int64.ofInt (decodeMacroCu cuTaken)) r0 val _
                          (st.vm.pc + span) hr0 fun _ => ?_
                        have hr1Eq := hcert.regInv r1 hr1 (bne_iff_ne.mp hvid)
                        dsimp only [val]
                        rw [hr1Eq, int64_add_toUInt64, i32ToI64_toUInt64, UInt64.add_assoc]
                      · exact certInv_setReg_untracked hcert (st.vm.cu - Int64.ofInt (decodeMacroCu cuTaken)) r0 val
                          (st.vm.pc + span) hr0
                    have hrwfNext : RegsWf nextVm :=
                      regsWf_setReg_pc hrwf (st.vm.cu - Int64.ofInt (decodeMacroCu cuTaken)) r0 val (st.vm.pc + span)
                    split at hfast
                    · rename_i hct1
                      injection hfast with hfast; subst hfast
                      have hctEq1 : decodeMacroCu cuTaken = 1 := by omega
                      have hmax1 : Nat.max 1 (decodeMacroCu cuTaken) = 1 := by rw [hctEq1]; rfl
                      refine ⟨_, ?_, mkContInv nextVm _ hrwfNext hnextInv hslot.2⟩
                      rw [packedDeoptStep, hstepBase]
                      simp only [stepOpView, stepMacroOp, stepMacroFixed,
                        stepMacroCond, PackedIrState.clearWins]
                      rw [hmax1]
                      have hcu1 : ¬ (st.vm.cu.toInt < ((1 : Nat) : Int)) := by
                        simpa [hctEq1] using hcuGe
                      simp only [hcu1, Nat.le_refl, ↓reduceIte, PackedIrState.setReg,
                        PackedIrState.invalidateWin]
                      rfl
                    · rename_i hctGt1
                      injection hfast with hfast; subst hfast
                      have hmaxEq : Nat.max 1 (decodeMacroCu cuTaken) = decodeMacroCu cuTaken :=
                        Nat.max_eq_right hctPos
                      have hextraEq : decodeMacroCu cuTaken - 1 = (decodeMacroCu cuTaken - 2) + 1 := by omega
                      refine ⟨.pendingCont (decodeMacroCu cuTaken - 2)
                        (PackedIrState.clearWins nextVm false)
                        (fun j => { st.vm with cu := st.vm.cu - Int64.ofInt j, pc := st.vm.pc + j }) 1, ?_, ?_⟩
                      · rw [packedDeoptStep, hstepBase]
                        simp only [stepOpView, stepMacroOp, stepMacroFixed,
                          stepMacroCond, PackedIrState.clearWins]
                        rw [hmaxEq]
                        simp only [hcuGe, hctGt1, ↓reduceIte, hextraEq, PackedIrState.setReg,
                          PackedIrState.invalidateWin]
                        rfl
                      · refine ⟨rfl, ?_⟩
                        exact {
                          noGaps   := fun _ => hnoGaps
                          regsWf   := fun _ => hrwf
                          pendSpec := fun p' hp' => by
                            dsimp only at hp'
                            injection hp' with hp'; subst hp'
                            refine ⟨rfl, rfl, by show decodeMacroCu cuTaken - 2 ≤ 15; omega,
                              hrwfNext, fun hlt' hact' => ?_⟩
                            have hnc := checkNextEdge_inv hnextInv hslot.2 hlt' hact'
                            have hstEq : ElideState.mk nextVm st.win0 st.win1 st.spills none none true =
                                { st with vm := nextVm } := by
                              cases st
                              dsimp only at hhalt hpend hent ⊢
                              subst hhalt; subst hpend; subst hent
                              rfl
                            rwa [hstEq]
                          certAt   := fun _ hp' => by simp at hp'
                        }
                · cases hfast
              | ja off =>
                dsimp only at hfast hslot
                injection hfast with hfast; subst hfast
                refine ⟨_, ?_, mkContInv { st.vm with cu := st.vm.cu - 1, pc := jumpTargetPc st.vm.pc off } _
                  hrwf (certInv_vm_nonMem_update hcert rfl hcert.regInv) hslot⟩
                rw [packedDeoptStep, hstepBase]
                simp [stepOpView, PackedIrState.clearWins]
              | jcc64Imm cond dst off imm =>
                dsimp only at hfast hslot
                injection hfast with hfast; subst hfast
                simp only [Bool.and_eq_true] at hslot
                let tgt := if evalJcc64 cond (st.vm.getReg dst) (sext32To64 imm) then jumpTargetPc st.vm.pc off else st.vm.pc + 1
                refine ⟨_, ?_, mkContInv { st.vm with cu := st.vm.cu - 1, pc := tgt } _
                  hrwf (certInv_vm_nonMem_update hcert rfl hcert.regInv)
                  (by dsimp only [tgt]; cases evalJcc64 cond (st.vm.getReg dst) (sext32To64 imm) <;> simp [hslot.1, hslot.2])⟩
                rw [packedDeoptStep, hstepBase]
                simp [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins, VmState.getReg, tgt]
                rfl
              | jcc64Reg cond dst src off =>
                dsimp only at hfast hslot
                injection hfast with hfast; subst hfast
                simp only [Bool.and_eq_true] at hslot
                let tgt := if evalJcc64 cond (st.vm.getReg dst) (st.vm.getReg src) then jumpTargetPc st.vm.pc off else st.vm.pc + 1
                refine ⟨_, ?_, mkContInv { st.vm with cu := st.vm.cu - 1, pc := tgt } _
                  hrwf (certInv_vm_nonMem_update hcert rfl hcert.regInv)
                  (by dsimp only [tgt]; cases evalJcc64 cond (st.vm.getReg dst) (st.vm.getReg src) <;> simp [hslot.1, hslot.2])⟩
                rw [packedDeoptStep, hstepBase]
                simp [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins, VmState.getReg, tgt]
                rfl
              | jcc32Imm cond dst off imm =>
                dsimp only at hfast hslot
                injection hfast with hfast; subst hfast
                simp only [Bool.and_eq_true] at hslot
                let tgt := if evalJcc32 cond (st.vm.getReg dst) (sext32To64 imm) then jumpTargetPc st.vm.pc off else st.vm.pc + 1
                refine ⟨_, ?_, mkContInv { st.vm with cu := st.vm.cu - 1, pc := tgt } _
                  hrwf (certInv_vm_nonMem_update hcert rfl hcert.regInv)
                  (by dsimp only [tgt]; cases evalJcc32 cond (st.vm.getReg dst) (sext32To64 imm) <;> simp [hslot.1, hslot.2])⟩
                rw [packedDeoptStep, hstepBase]
                simp [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins, VmState.getReg, tgt]
                rfl
              | jcc32Reg cond dst src off =>
                dsimp only at hfast hslot
                injection hfast with hfast; subst hfast
                simp only [Bool.and_eq_true] at hslot
                let tgt := if evalJcc32 cond (st.vm.getReg dst) (st.vm.getReg src) then jumpTargetPc st.vm.pc off else st.vm.pc + 1
                refine ⟨_, ?_, mkContInv { st.vm with cu := st.vm.cu - 1, pc := tgt } _
                  hrwf (certInv_vm_nonMem_update hcert rfl hcert.regInv)
                  (by dsimp only [tgt]; cases evalJcc32 cond (st.vm.getReg dst) (st.vm.getReg src) <;> simp [hslot.1, hslot.2])⟩
                rw [packedDeoptStep, hstepBase]
                simp [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins, VmState.getReg, tgt]
                rfl
              | exit =>
                dsimp only at hfast hslot
                split at hfast
                · rename_i hfr0
                  injection hfast with hfast; subst hfast
                  have hfrGt : ¬ (st.vm.frames.size > 0) := by
                    have hz : st.vm.frames.size = 0 := beq_iff_eq.mp hfr0
                    omega
                  refine ⟨.halted .ok { st.vm with cu := st.vm.cu - 1 }, ?_, ?_⟩
                  · rw [packedDeoptStep, hstepBase]
                    simp [stepOpView, PackedIrState.clearWins, hfrGt]
                  · refine ⟨by simp [ElideState.toPhaseState], ?_⟩
                    exact {
                      noGaps   := fun _ => hnoGaps
                      regsWf   := fun _ => hrwf
                      pendSpec := fun _ hp => by simp [hpend] at hp
                      certAt   := fun hh => by simp at hh
                    }
                · cases hfast
              | ldx w dst base origOff =>
                dsimp only at hfast hslot
                split at hfast
                · rename_i hdb
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdb
                  obtain ⟨v, hld, hvm', hp', hh', he', hcert'⟩ :=
                    execElideLoad_sim hcert hdb.1 hdb.2 hslot hfast
                  have hp0 : st'.pending = none := hp'.trans hpend
                  refine ⟨.running (PackedIrState.clearWins st'.vm false), ?_, ?_⟩
                  · rw [packedDeoptStep, hstepBase]
                    simp [stepOpView, IrOpView.slotSpan,
                          GuestMem.loadWithCfg, hnoGaps, PackedIrState.clearWins,
                          PackedIrState.setReg, PackedIrState.invalidateWin, VmState.getReg] at hld ⊢
                    rw [hld, hvm']
                  · refine ⟨by simp [ElideState.toPhaseState, hh', hhalt, hp0], ?_⟩
                    exact {
                      noGaps   := fun _ => hnoGaps
                      regsWf   := fun _ => by rw [hvm']; exact regsWf_setReg_pc hrwf (st.vm.cu - 1) dst v (st.vm.pc + 1)
                      pendSpec := fun _ hp => by rw [hp0] at hp; cases hp
                      certAt   := fun _ _ _ => hcert'
                    }
                · cases hfast
              | fastWinLoad ws w dst base origOff delta0 =>
                dsimp only at hfast hslot
                split at hfast
                · rename_i hdb
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdb
                  obtain ⟨v, hld, hvm', hp', hh', he', hcert'⟩ :=
                    execElideLoad_sim hcert hdb.1 hdb.2 hslot hfast
                  have hp0 : st'.pending = none := hp'.trans hpend
                  refine ⟨.running (PackedIrState.clearWins st'.vm false), ?_, ?_⟩
                  · rw [packedDeoptStep, hstepBase]
                    simp [stepOpView, IrOpView.slotSpan,
                          hnoGaps, PackedIrState.clearWins, PackedIrState.getWin,
                          execFastWinLoad, PackedIrState.setReg, PackedIrState.invalidateWin, VmState.getReg] at hld ⊢
                    rw [hld, hvm']
                  · refine ⟨by simp [ElideState.toPhaseState, hh', hhalt, hp0], ?_⟩
                    exact {
                      noGaps   := fun _ => hnoGaps
                      regsWf   := fun _ => by rw [hvm']; exact regsWf_setReg_pc hrwf (st.vm.cu - 1) dst v (st.vm.pc + 1)
                      pendSpec := fun _ hp => by rw [hp0] at hp; cases hp
                      certAt   := fun _ _ _ => hcert'
                    }
                · cases hfast
              | stx w base src origOff =>
                dsimp only at hfast hslot
                split at hfast
                · rename_i hbLt
                  obtain ⟨mem', hst, hvm', hp', hh', he', hcert'⟩ :=
                    execElideStore_sim hcert hbLt hslot hfast
                  have hp0 : st'.pending = none := hp'.trans hpend
                  refine ⟨.running (PackedIrState.clearWins st'.vm false), ?_, ?_⟩
                  · rw [packedDeoptStep, hstepBase]
                    simp [stepOpView, IrOpView.slotSpan,
                          GuestMem.storeWithCfg, hnoGaps, PackedIrState.clearWins, VmState.getReg] at hst ⊢
                    rw [hst, hvm']
                  · refine ⟨by simp [ElideState.toPhaseState, hh', hhalt, hp0], ?_⟩
                    exact {
                      noGaps   := fun _ => hnoGaps
                      regsWf   := fun _ => by rw [hvm']; exact hrwf
                      pendSpec := fun _ hp => by rw [hp0] at hp; cases hp
                      certAt   := fun _ _ _ => hcert'
                    }
                · cases hfast
              | fastWinStoreReg ws w base src origOff delta0 =>
                dsimp only at hfast hslot
                split at hfast
                · rename_i hbLt
                  obtain ⟨mem', hst, hvm', hp', hh', he', hcert'⟩ :=
                    execElideStore_sim hcert hbLt hslot hfast
                  have hp0 : st'.pending = none := hp'.trans hpend
                  refine ⟨.running (PackedIrState.clearWins st'.vm false), ?_, ?_⟩
                  · rw [packedDeoptStep, hstepBase]
                    simp [stepOpView, IrOpView.slotSpan,
                          hnoGaps, PackedIrState.clearWins, PackedIrState.getWin,
                          execFastWinStore, GuestMem.storeWithCfg, VmState.getReg] at hst ⊢
                    rw [hst, hvm']
                  · refine ⟨by simp [ElideState.toPhaseState, hh', hhalt, hp0], ?_⟩
                    exact {
                      noGaps   := fun _ => hnoGaps
                      regsWf   := fun _ => by rw [hvm']; exact hrwf
                      pendSpec := fun _ hp => by rw [hp0] at hp; cases hp
                      certAt   := fun _ _ _ => hcert'
                    }
                · cases hfast
              | stImm w base origOff imm =>
                dsimp only at hfast hslot
                split at hfast
                · rename_i hbLt
                  obtain ⟨mem', hst, hvm', hp', hh', he', hcert'⟩ :=
                    execElideStore_sim hcert hbLt hslot hfast
                  have hp0 : st'.pending = none := hp'.trans hpend
                  refine ⟨.running (PackedIrState.clearWins st'.vm false), ?_, ?_⟩
                  · rw [packedDeoptStep, hstepBase]
                    simp [stepOpView, IrOpView.slotSpan,
                          GuestMem.storeWithCfg, hnoGaps, PackedIrState.clearWins, VmState.getReg] at hst ⊢
                    rw [hst, hvm']
                  · refine ⟨by simp [ElideState.toPhaseState, hh', hhalt, hp0], ?_⟩
                    exact {
                      noGaps   := fun _ => hnoGaps
                      regsWf   := fun _ => by rw [hvm']; exact hrwf
                      pendSpec := fun _ hp => by rw [hp0] at hp; cases hp
                      certAt   := fun _ _ _ => hcert'
                    }
                · cases hfast
              | fastWinStoreImm ws w base origOff delta0 imm =>
                dsimp only at hfast hslot
                split at hfast
                · rename_i hbLt
                  obtain ⟨mem', hst, hvm', hp', hh', he', hcert'⟩ :=
                    execElideStore_sim hcert hbLt hslot hfast
                  have hp0 : st'.pending = none := hp'.trans hpend
                  refine ⟨.running (PackedIrState.clearWins st'.vm false), ?_, ?_⟩
                  · rw [packedDeoptStep, hstepBase]
                    simp [stepOpView, IrOpView.slotSpan,
                          hnoGaps, PackedIrState.clearWins, PackedIrState.getWin,
                          execFastWinStore, GuestMem.storeWithCfg, VmState.getReg] at hst ⊢
                    rw [hst, hvm']
                  · refine ⟨by simp [ElideState.toPhaseState, hh', hhalt, hp0], ?_⟩
                    exact {
                      noGaps   := fun _ => hnoGaps
                      regsWf   := fun _ => by rw [hvm']; exact hrwf
                      pendSpec := fun _ hp => by rw [hp0] at hp; cases hp
                      certAt   := fun _ _ _ => hcert'
                    }
                · cases hfast
              | empty | callImm _ | callSyscall _ | callReg _ | nop _
              | fastFrameLoad _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
              | checkedWindow _ _ _ _ _ | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
                cases hfast

/-- Multi-step lockstep simulation of `iter (elideFastStep ir plan)` by `iter (packedDeoptStep ir sys)`. -/
theorem iter_elideFastStep_sim {ir : PackedIrProg} {plan : ElidePlan} (sys : SyscallHandler)
    (hchk : checkElide ir plan = true) :
    ∀ (n : Nat) {ps : PackedPhaseState} {st z : ElideState},
      ElideBridgeRel ir plan ps st →
      iter (elideFastStep ir plan) n st = some z →
      iter (packedDeoptStep ir sys) n ps = some z.toPhaseState ∧
      ElideBridgeRel ir plan z.toPhaseState z
  | 0, ps, st, z, hrel, hit => by
    simp only [iter, Option.some.injEq] at hit
    subst hit
    rw [hrel.1]
    exact ⟨rfl, rfl, hrel.2⟩
  | n + 1, ps, st, z, hrel, hit => by
    simp only [iter] at hit
    cases h1 : elideFastStep ir plan st with
    | none => rw [h1] at hit; cases hit
    | some st1 =>
      rw [h1] at hit; dsimp only [Option.bind] at hit
      obtain ⟨ps1, hps1, hrel1⟩ := elideFastStep_sim sys hchk hrel h1
      obtain ⟨hrest, hrelZ⟩ := iter_elideFastStep_sim sys hchk n hrel1 hit
      simp only [iter, hps1, Option.bind]
      exact ⟨hrest, hrelZ⟩

/-! ## 5. `Trjitt.SkewSpan` Monotonic Handover (`elideStitchedSkew`) & Stitched Execution Laws -/

/-- Computation `Comp` of the fast dominator-elided machine via `SkewSpan.runs`. -/
def elideFastComp (ir : PackedIrProg) (plan : ElidePlan) : Comp :=
  runs (elideFastStep ir plan)

/-- Bridge `Comp` coupling `packedPhaseComp ir sys` and `elideFastComp ir plan` with exact 1:1 step count. -/
def elideFastBridge (ir : PackedIrProg) (plan : ElidePlan) (sys : SyscallHandler) : Comp where
  State := { p : PackedPhaseState × ElideState // ElideBridgeRel ir plan p.1 p.2 }
  Run x y := { r : (packedPhaseComp ir sys).Run x.1.1 y.1.1 × (elideFastComp ir plan).Run x.1.2 y.1.2 //
               r.1.1 = r.2.1 }
  stay x := ⟨((packedPhaseComp ir sys).stay _, (elideFastComp ir plan).stay _), rfl⟩
  seq a b := ⟨((packedPhaseComp ir sys).seq a.1.1 b.1.1, (elideFastComp ir plan).seq a.1.2 b.1.2),
    by show a.1.1.1 + b.1.1.1 = a.1.2.1 + b.1.2.1; rw [a.2, b.2]⟩
  stay_seq a := Subtype.ext (Prod.ext ((packedPhaseComp ir sys).stay_seq _) ((elideFastComp ir plan).stay_seq _))
  seq_stay a := Subtype.ext (Prod.ext ((packedPhaseComp ir sys).seq_stay _) ((elideFastComp ir plan).seq_stay _))
  assoc a b c := Subtype.ext (Prod.ext ((packedPhaseComp ir sys).assoc _ _ _) ((elideFastComp ir plan).assoc _ _ _))

/-- Fast partial `Skew` implementation `F : Skew (packedPhaseComp ir sys) (elideFastComp ir plan)`. -/
def elideFastSkew (ir : PackedIrProg) (plan : ElidePlan) (hchk : checkElide ir plan = true)
    (sys : SyscallHandler) : Skew (packedPhaseComp ir sys) (elideFastComp ir plan) where
  B := elideFastBridge ir plan sys
  up := ⟨fun x => x.1.1, fun f => f.1.1, fun _ => rfl, fun _ _ => rfl⟩
  down := ⟨fun x => x.1.2, fun f => f.1.2, fun _ => rfl, fun _ _ => rfl⟩
  RealizePt := VmState
  ObservePt := { s : ElideState // s.pending = none ∧ ElideMachineInv ir plan s }
  realizeAt vm := ⟨(.running (PackedIrState.clearWins vm false), elideInit ir vm),
    elideInit_inv ir plan vm hchk⟩
  observeAt o := ⟨(o.1.toPhaseState, o.1), rfl, o.2.2⟩

/-- Base cold-deopt `Skew` implementation `G : Skew (packedPhaseComp ir sys) (packedPhaseComp ir sys)`
    stepping `stepPackedIr` directly with `0%` cold-block duplication. -/
def deoptBaseSkew (ir : PackedIrProg) (sys : SyscallHandler) :
    Skew (packedPhaseComp ir sys) (packedPhaseComp ir sys) where
  B := packedPhaseComp ir sys
  up := ⟨id, id, fun _ => rfl, fun _ _ => rfl⟩
  down := ⟨id, id, fun _ => rfl, fun _ _ => rfl⟩
  RealizePt := PackedPhaseState
  ObservePt := PackedPhaseState
  realizeAt := id
  observeAt := id

/-- **Zero-Corruption Monotonic Handover Interface (`elideHandover`):**
    Crosses from any clean fast `ObservePt` (`pending = none`, `halted = none`, e.g. on a `dKind = 1`
    window miss across an unmapped growth gap or on an indirect `callReg`) directly to
    `.running (PackedIrState.clearWins s.vm false)` in `deoptBaseSkew` with `0` abstract slack (`stay`)! -/
def elideHandover (ir : PackedIrProg) (plan : ElidePlan) (hchk : checkElide ir plan = true)
    (sys : SyscallHandler) :
    Handover (elideFastSkew ir plan hchk sys) (deoptBaseSkew ir sys) where
  Cross := { s : ElideState // s.pending = none ∧ s.halted = none ∧ ElideMachineInv ir plan s }
  src c := ⟨c.1, c.2.1, c.2.2.2⟩
  dst c := .running (PackedIrState.clearWins c.1.vm false)
  bridge c := ⟨0, by
    show some c.1.toPhaseState = some (.running (PackedIrState.clearWins c.1.vm false))
    simp [ElideState.toPhaseState, c.2.1, c.2.2.1]⟩

/-- **The Stitched Dominator-Elided + Shared Cold-Deopt `Skew` Implementation (`elideStitchedSkew`):** -/
def elideStitchedSkew (ir : PackedIrProg) (plan : ElidePlan) (hchk : checkElide ir plan = true)
    (sys : SyscallHandler) :
    Skew (packedPhaseComp ir sys) (elideHandover ir plan hchk sys).concrete :=
  Skew.stitchSkew (elideFastSkew ir plan hchk sys) (deoptBaseSkew ir sys)
    (elideHandover ir plan hchk sys)

/-- `SplitInterprets` for `elideFastSkew`. -/
def elideFast_splitInterprets (ir : PackedIrProg) (plan : ElidePlan)
    (hchk : checkElide ir plan = true) (sys : SyscallHandler) :
    (elideFastSkew ir plan hchk sys).SplitInterprets where
  lift r o f :=
    let ⟨hiterA, _⟩ := iter_elideFastStep_sim sys hchk f.1 (elideInit_inv ir plan r hchk) f.2
    ⟨⟨(⟨f.1, hiterA⟩, f), rfl⟩, rfl⟩
  agrees g h eq := by
    apply Subtype.ext
    have hdown : g.1.2.1 = h.1.2.1 := congrArg Subtype.val eq
    exact g.2.trans (hdown.trans h.2.symm)

/-- `SplitInterprets` for `deoptBaseSkew`. -/
def deoptBase_splitInterprets (ir : PackedIrProg) (sys : SyscallHandler) :
    (deoptBaseSkew ir sys).SplitInterprets where
  lift _ _ f := ⟨f, rfl⟩
  agrees _ _ h := h

/-- **Split Interpretability of `elideStitchedSkew` (`elide_stitch_splitInterprets`).** -/
def elide_stitch_splitInterprets (ir : PackedIrProg) (plan : ElidePlan)
    (hchk : checkElide ir plan = true) (sys : SyscallHandler) :
    (elideStitchedSkew ir plan hchk sys).SplitInterprets :=
  Skew.stitchSkew_splitInterprets (elideHandover ir plan hchk sys)
    (elideFast_splitInterprets ir plan hchk sys)
    (deoptBase_splitInterprets ir sys)

private theorem drain_pending_fast (ir : PackedIrProg) (plan : ElidePlan) :
    ∀ (rem el : Nat) (st : ElideState) (nextVm : VmState) (sv : Nat → VmState),
      st.halted = none →
      st.pending = some ⟨rem, nextVm, sv, el⟩ →
      iter (elideFastStep ir plan) (rem + 1) st =
        some { st with vm := nextVm, pending := none }
  | 0, el, st, nextVm, sv, hh, hp => by
    simp [iter, elideFastStep, hh, hp]
  | r + 1, el, st, nextVm, sv, hh, hp => by
    have h1 : elideFastStep ir plan st =
        some { st with pending := some ⟨r, nextVm, sv, el + 1⟩ } := by
      simp [elideFastStep, hh, hp]
    rw [show r + 1 + 1 = 1 + (r + 1) by omega, iter_add]
    have hi1 : iter (elideFastStep ir plan) 1 st =
        some { st with pending := some ⟨r, nextVm, sv, el + 1⟩ } := by
      simp [iter, h1]
    rw [hi1]; dsimp only [Option.bind]
    exact drain_pending_fast ir plan r (el + 1) _ nextVm sv hh rfl

/-- Any fast prefix from entry can complete an in-flight macro and reach
    an observation point within 16 additional ticks. -/
theorem elideFast_observes_16 (ir : PackedIrProg) (plan : ElidePlan)
    (hchk : checkElide ir plan = true) (sys : SyscallHandler) :
    (elideFastSkew ir plan hchk sys).Observes
      (fun r => (steps (elideFastStep ir plan)).of r ≤ 16) := by
  let F := elideFastSkew ir plan hchk sys
  intro r z f
  have hf2 : iter (elideFastStep ir plan) f.1 (elideInit ir r) = some z := f.2
  obtain ⟨hiterA, hrelZ⟩ := iter_elideFastStep_sim sys hchk f.1 (elideInit_inv ir plan r hchk) hf2
  cases hp : z.pending with
  | none =>
    let o : F.ObservePt := ⟨z, hp, hrelZ.2⟩
    let g : F.B.Run (F.realizeAt r) (F.observeAt o) := ⟨(⟨f.1, hiterA⟩, f), rfl⟩
    exact ⟨o, g, (elideFastComp ir plan).stay z, Nat.zero_le 16, rfl⟩
  | some p =>
    obtain ⟨hhZ, _, hrem15, _, _⟩ := hrelZ.2.pendSpec p hp
    let z' : ElideState := { z with vm := p.nextVm, pending := none }
    have hdrain := drain_pending_fast ir plan p.rem p.elapsed z p.nextVm p.shortVm hhZ hp
    let k : (elideFastComp ir plan).Run z z' := ⟨p.rem + 1, hdrain⟩
    have hfk : iter (elideFastStep ir plan) (f.1 + (p.rem + 1)) (elideInit ir r) = some z' := by
      rw [iter_add, hf2]; exact hdrain
    obtain ⟨hiterA', hrelZ'⟩ := iter_elideFastStep_sim sys hchk (f.1 + (p.rem + 1))
      (elideInit_inv ir plan r hchk) hfk
    let o : F.ObservePt := ⟨z', rfl, hrelZ'.2⟩
    let g : F.B.Run (F.realizeAt r) (F.observeAt o) :=
      ⟨(⟨f.1 + (p.rem + 1), hiterA'⟩, ⟨f.1 + (p.rem + 1), hfk⟩), rfl⟩
    exact ⟨o, g, k, by show p.rem + 1 ≤ 16; omega, rfl⟩

theorem elideFast_observesWithin (ir : PackedIrProg) (plan : ElidePlan)
    (hchk : checkElide ir plan = true) (sys : SyscallHandler) :
    (elideFastSkew ir plan hchk sys).ObservesWithin
      (fun _ => True) (fun r => (steps (elideFastStep ir plan)).of r) :=
  ⟨16, (elideFast_observes_16 ir plan hchk sys).mono fun _ h => ⟨trivial, h⟩⟩

/-- Bounded-slack observability of `deoptBaseSkew` (`K₂ = 0` ticks). -/
theorem deoptBase_observesWithin (ir : PackedIrProg) (sys : SyscallHandler) :
    (deoptBaseSkew ir sys).ObservesWithin
      (fun _ => True) (fun r => (steps (packedDeoptStep ir sys)).of r) :=
  ⟨0, fun _ z f => ⟨z, f, (packedPhaseComp ir sys).stay z, ⟨trivial, Nat.le_refl 0⟩,
    ((packedPhaseComp ir sys).seq_stay f).symm⟩⟩

/-- **Bounded-Slack Observability of `elideStitchedSkew` (`elide_stitch_observesWithin`).** -/
theorem elide_stitch_observesWithin (ir : PackedIrProg) (plan : ElidePlan)
    (hchk : checkElide ir plan = true) (sys : SyscallHandler) :
    (elideStitchedSkew ir plan hchk sys).ObservesWithin
      (stitchTest (fun _ => True) (fun _ => True) (fun _ => True))
      (stitchCost (fun r => (steps (elideFastStep ir plan)).of r)
                  (fun r => (steps (packedDeoptStep ir sys)).of r)
                  (fun _ => 0)) :=
  Skew.stitchSkew_observesWithin (elideHandover ir plan hchk sys)
    (elideFast_splitInterprets ir plan hchk sys).lift
    (elideFast_observesWithin ir plan hchk sys)
    (deoptBase_observesWithin ir sys)

/-- Positive-step `Skew.Progress` measure on any `runs stepFn` computation. -/
def posStepProgress {S : Type} (stepFn : S → Option S) : Skew.Progress (runs stepFn) where
  is r := 1 ≤ r.1
  before f g hg := by show 1 ≤ f.1 + g.1; omega

/-- **Bounded Liveness of `elideStitchedSkew` (`elide_stitch_boundedLive`).** -/
theorem elide_stitch_boundedLive (ir : PackedIrProg) (plan : ElidePlan)
    (hchk : checkElide ir plan = true) (sys : SyscallHandler) :
    let H := elideHandover ir plan hchk sys
    (elideStitchedSkew ir plan hchk sys).BoundedLive
      (posStepProgress (packedDeoptStep ir sys))
      (stitchProgress (elideFastComp ir plan) (packedPhaseComp ir sys)
        (fun c => (elideFastSkew ir plan hchk sys).down.at_ ((elideFastSkew ir plan hchk sys).observeAt (H.src c)))
        (fun c => (deoptBaseSkew ir sys).down.at_ ((deoptBaseSkew ir sys).realizeAt (H.dst c)))
        (posStepProgress (elideFastStep ir plan))
        (posStepProgress (packedDeoptStep ir sys))) := by
  intro H
  refine Skew.stitchSkew_boundedLive H (elideFast_splitInterprets ir plan hchk sys).lift ?_ ?_
  · intro r z f hf
    obtain ⟨hiterA, hrelZ⟩ := iter_elideFastStep_sim sys hchk f.1 (elideInit_inv ir plan r hchk) f.2
    refine ⟨⟨(z.toPhaseState, z), hrelZ⟩, ⟨(⟨f.1, hiterA⟩, f), rfl⟩,
            (elideFastComp ir plan).stay z, rfl, hf⟩
  · intro r z f hf
    exact ⟨z, f, (packedPhaseComp ir sys).stay z, rfl, hf⟩

/-- The abstract steps that a fast run stands for are as many as its own: the fast machine and `packedDeoptStep`
    go in lockstep. -/
theorem elideFast_read_steps (ir : PackedIrProg) (plan : ElidePlan)
    (hchk : checkElide ir plan = true) (sys : SyscallHandler) (vm : VmState)
    (o : (elideFastSkew ir plan hchk sys).ObservePt)
    (f : (elideFastComp ir plan).Run (elideInit ir vm) o.1) :
    (steps (packedDeoptStep ir sys)).of ((elideFast_splitInterprets ir plan hchk sys).read vm o f) = f.1 :=
  ((elideFast_splitInterprets ir plan hchk sys).lift vm o f).1.2.trans
    (congrArg Subtype.val ((elideFast_splitInterprets ir plan hchk sys).lift vm o f).2)

/-- **Effect / Step-Count Conservation Across Fast-to-Cold Deopt Handover (`elide_stitch_effect_conservation_sound`).**
    For a fast run `f₁` to a cut-point `c` and a cold run `f₂` from it, both given, the abstract steps of the
    switched run are the sum of the two. This is the additive law of the stitch; that the executable runner
    `elideRunPhase` hands over at such a cut, after as many steps as `f₁` has and with the rest of its fuel,
    is `elideRunFuel_handover_accounts`. -/
theorem elide_stitch_effect_conservation_sound (ir : PackedIrProg) (plan : ElidePlan)
    (hchk : checkElide ir plan = true) (sys : SyscallHandler)
    (vm : VmState) (o₂ : PackedPhaseState)
    (c : (elideHandover ir plan hchk sys).Cross)
    (f₁ : (elideFastComp ir plan).Run (elideInit ir vm) c.1)
    (f₂ : (packedPhaseComp ir sys).Run (.running (PackedIrState.clearWins c.1.vm false)) o₂) :
    (steps (packedDeoptStep ir sys)).of
      ((elide_stitch_splitInterprets ir plan hchk sys).read (.inl vm) (.inr o₂) ⟨c, f₁, f₂⟩) =
    (steps (packedDeoptStep ir sys)).of
      ((elideFast_splitInterprets ir plan hchk sys).read vm
        ((elideHandover ir plan hchk sys).src c) f₁) +
    (steps (packedDeoptStep ir sys)).of
      ((deoptBase_splitInterprets ir sys).read
        ((elideHandover ir plan hchk sys).dst c) o₂ f₂) := by
  refine Skew.stitchSkew_effect_conservation_sound
    (elideHandover ir plan hchk sys)
    (steps (packedDeoptStep ir sys))
    (elideFast_splitInterprets ir plan hchk sys)
    (deoptBase_splitInterprets ir sys)
    (fun _ => rfl) vm o₂ c f₁ f₂

/-- Executable stitched runner: runs `elideFastStep` along dominated fast edges and crosses cleanly
    at `ObservePt` into `runDeoptPhase` (`packedDeoptStep`) on any window miss or cold op. -/
def elideRunPhase (ir : PackedIrProg) (plan : ElidePlan) (sys : SyscallHandler) :
    Nat → ElideState → StepOutcome
  | 0, st => st.toStepOutcome
  | fuel + 1, st =>
    match st.halted with
    | some c => .halt c st.vm
    | none =>
      match elideFastStep ir plan st with
      | some st' => elideRunPhase ir plan sys fuel st'
      | none     => runDeoptPhase ir sys (fuel + 1) st.toPhaseState

/-- Whole-program stitched dominator-elided runner (`elideRunFuel`). -/
@[inline] def elideRunFuel (ir : PackedIrProg) (plan : ElidePlan) (sys : SyscallHandler)
    (fuel : Nat) (vm : VmState) : StepOutcome :=
  if checkElide ir plan then
    elideRunPhase ir plan sys fuel (elideInit ir vm)
  else
    runDeoptPhase ir sys fuel (.running (PackedIrState.clearWins vm false))

private theorem elideRunPhase_eq_deopt (ir : PackedIrProg) (plan : ElidePlan)
    (sys : SyscallHandler) (hchk : checkElide ir plan = true) :
    ∀ (fuel : Nat) (ps : PackedPhaseState) (st : ElideState),
      ElideBridgeRel ir plan ps st →
      elideRunPhase ir plan sys fuel st = runDeoptPhase ir sys fuel ps
  | 0, _, st, ⟨rfl, _⟩ => by
    unfold elideRunPhase runDeoptPhase ElideState.toStepOutcome
      ElideState.toPhaseState PackedPhaseState.toStepOutcome
    cases st.halted with
    | some _ => rfl
    | none => cases st.pending <;> rfl
  | fuel + 1, _, st, hrel => by
    unfold elideRunPhase
    cases hh : st.halted with
    | some c =>
      rw [hrel.1]
      simp [ElideState.toPhaseState, hh, runDeoptPhase]
    | none =>
      cases hf : elideFastStep ir plan st with
      | none =>
        rw [hrel.1]
      | some st' =>
        obtain ⟨ps', hps', hrel'⟩ := elideFastStep_sim sys hchk hrel hf
        rw [hrel.1] at hps' ⊢
        unfold runDeoptPhase
        cases hpsC : st.toPhaseState with
        | halted c vm' =>
          unfold ElideState.toPhaseState at hpsC
          rw [hh] at hpsC
          cases hp : st.pending <;> simp [hp] at hpsC
        | running _ | pendingCont _ _ _ _ | pendingHalt _ _ _ _ _ =>
          rw [hpsC] at hps'
          simp only [hps']
          exact elideRunPhase_eq_deopt ir plan sys hchk fuel ps' st' hrel'

/-- **How the stitched runner spends its fuel.** From any state, either it stays in the fast machine for all of
    its run (`n` steps, to the end of the fuel or to a halt), or it takes exactly `n` fast steps to a state `z`
    where the fast machine stops of itself, and goes on in the cold stepper from `z` with the `fuel - n` units
    that are left. -/
theorem elideRunPhase_split (ir : PackedIrProg) (plan : ElidePlan) (sys : SyscallHandler) :
    ∀ (fuel : Nat) (st : ElideState),
      (∃ n z, n ≤ fuel ∧ iter (elideFastStep ir plan) n st = some z ∧ (n = fuel ∨ z.halted ≠ none) ∧
        elideRunPhase ir plan sys fuel st = z.toStepOutcome) ∨
      (∃ n z, n < fuel ∧ iter (elideFastStep ir plan) n st = some z ∧ z.halted = none ∧
        elideFastStep ir plan z = none ∧
        elideRunPhase ir plan sys fuel st = runDeoptPhase ir sys (fuel - n) z.toPhaseState)
  | 0, st => .inl ⟨0, st, Nat.le_refl 0, rfl, .inl rfl, rfl⟩
  | fuel + 1, st => by
    cases hh : st.halted with
    | some c =>
      refine .inl ⟨0, st, Nat.zero_le _, rfl, .inr (by rw [hh]; exact fun h => nomatch h), ?_⟩
      unfold elideRunPhase ElideState.toStepOutcome
      rw [hh]
    | none =>
      cases hf : elideFastStep ir plan st with
      | none =>
        refine .inr ⟨0, st, Nat.succ_pos _, rfl, hh, hf, ?_⟩
        unfold elideRunPhase
        rw [hh, hf]
        rfl
      | some st' =>
        have hrun : elideRunPhase ir plan sys (fuel + 1) st = elideRunPhase ir plan sys fuel st' := by
          rw [elideRunPhase, hh, hf]
        have hit : ∀ n z, iter (elideFastStep ir plan) n st' = some z →
            iter (elideFastStep ir plan) (n + 1) st = some z := by
          intro n z h
          show (elideFastStep ir plan st).bind (iter (elideFastStep ir plan) n) = some z
          rw [hf]; exact h
        rcases elideRunPhase_split ir plan sys fuel st' with
          ⟨n, z, hn, hi, hend, hr⟩ | ⟨n, z, hn, hi, hz, hnone, hr⟩
        · exact .inl ⟨n + 1, z, by omega, hit n z hi, hend.imp (fun h => by omega) id, hrun.trans hr⟩
        · exact .inr ⟨n + 1, z, by omega, hit n z hi, hz, hnone, by rw [hrun, hr, Nat.add_sub_add_right]⟩

/-- **The runner's handover is a cut of the stitch, and its fuel is the two run lengths.** Under a checked plan
    the executable runner `elideRunFuel`, from `vm` with `fuel` units, either never leaves the fast machine, or
    hands over: there are `n < fuel`, a cut-point `c` of `elideHandover` and a fast run `f₁` of exactly `n` steps
    from `elideInit ir vm` to `c`, the fast machine stops at `c` of itself, and the runner's result is the cold
    stepper's from `c` with the `fuel - n` units left. For every cold run `f₂` from `c`, the abstract steps of the
    switched run `⟨c, f₁, f₂⟩` are `n + f₂.1`: the units the runner spent before the handover, and the cold steps. -/
theorem elideRunFuel_handover_accounts (ir : PackedIrProg) (plan : ElidePlan)
    (hchk : checkElide ir plan = true) (sys : SyscallHandler) (fuel : Nat) (vm : VmState) :
    (∃ n z, n ≤ fuel ∧ iter (elideFastStep ir plan) n (elideInit ir vm) = some z ∧ (n = fuel ∨ z.halted ≠ none) ∧
      elideRunFuel ir plan sys fuel vm = z.toStepOutcome) ∨
    (∃ (n : Nat) (c : (elideHandover ir plan hchk sys).Cross)
        (f₁ : (elideFastComp ir plan).Run (elideInit ir vm) c.1),
      n < fuel ∧ f₁.1 = n ∧ elideFastStep ir plan c.1 = none ∧
      elideRunFuel ir plan sys fuel vm =
        runDeoptPhase ir sys (fuel - n) ((elideHandover ir plan hchk sys).dst c) ∧
      ∀ (o₂ : PackedPhaseState)
        (f₂ : (packedPhaseComp ir sys).Run (.running (PackedIrState.clearWins c.1.vm false)) o₂),
        (steps (packedDeoptStep ir sys)).of
          ((elide_stitch_splitInterprets ir plan hchk sys).read (.inl vm) (.inr o₂) ⟨c, f₁, f₂⟩) = n + f₂.1) := by
  have hrf : elideRunFuel ir plan sys fuel vm = elideRunPhase ir plan sys fuel (elideInit ir vm) := by
    unfold elideRunFuel
    simp only [hchk, ↓reduceIte]
  rcases elideRunPhase_split ir plan sys fuel (elideInit ir vm) with
    ⟨n, z, hn, hi, hend, hr⟩ | ⟨n, z, hn, hi, hz, hnone, hr⟩
  · exact .inl ⟨n, z, hn, hi, hend, hrf.trans hr⟩
  · have hp := elideFastStep_none_isObserve ir plan z hz hnone
    have hinv : ElideMachineInv ir plan z :=
      (iter_elideFastStep_sim sys hchk n (elideInit_inv ir plan vm hchk) hi).2.2
    have hdst : z.toPhaseState = .running (PackedIrState.clearWins z.vm false) := by
      simp [ElideState.toPhaseState, hp, hz]
    refine .inr ⟨n, ⟨z, hp, hz, hinv⟩, ⟨n, hi⟩, hn, rfl, hnone, ?_, fun o₂ f₂ => ?_⟩
    · rw [hrf, hr, hdst]; rfl
    · have e1 := elide_stitch_effect_conservation_sound ir plan hchk sys vm o₂ ⟨z, hp, hz, hinv⟩ ⟨n, hi⟩ f₂
      have e2 := elideFast_read_steps ir plan hchk sys vm ⟨z, hp, hinv⟩ ⟨n, hi⟩
      exact e1.trans (congrArg (· + f₂.1) e2)

theorem elideRunFuel_eq_packedRunFuel (ir : PackedIrProg) (plan : ElidePlan)
    (sys : SyscallHandler) (fuel : Nat) (vm : VmState) :
    elideRunFuel ir plan sys fuel vm = packedSemantics.runFuel ir sys fuel vm := by
  unfold elideRunFuel PackedSemantics.runFuel
  have hinit : ({ vm := vm } : PackedIrState) = PackedIrState.clearWins vm false := rfl
  rw [hinit, ← runDeoptPhase_eq_runState ir sys fuel (PackedIrState.clearWins vm false)]
  split
  · rename_i hchk
    exact elideRunPhase_eq_deopt ir plan sys hchk fuel _ _ (elideInit_inv ir plan vm hchk)
  · rfl

/-- **Universal Observable Equivalence of Stitched Dominator-Elided Execution (`elide_runFuel_obsEq_sound`):**
    Stitched dominator-elided execution (`elideRunFuel` with `checkedElide ir`) + shared cold deopt
    stepper (`packedDeoptStep`) is `OutcomeObsEq` to `packedSemantics.runFuel` for ALL `ir`, `sys`,
    `fuel`, and `vm` (`0` preconditions, `0%` cold-block duplication)! -/
theorem elide_runFuel_obsEq_sound (ir : PackedIrProg) (sys : SyscallHandler)
    (fuel : Nat) (vm : VmState) :
    OutcomeObsEq (elideRunFuel ir (checkedElide ir) sys fuel vm)
                 (packedSemantics.runFuel ir sys fuel vm) :=
  OutcomeObsEq.of_eq (elideRunFuel_eq_packedRunFuel ir (checkedElide ir) sys fuel vm)

/-! ## 6. Verified `PackedIrProg` Reindexing Pass (`skewElidePass`) & `VerifiedTarget` Composition -/

/-- Whether slot `q` lies inside the tail `[pc + 1, pc + (p.getSlot pc).tailLen)` of any macro
    that reads its tail slots (`winLoadPair64`, `winStorePair64`, `pubkeyEqBranch`).
    Since `tailLen ≤ 16`, checking offsets `1..15` before `q` is exact and `O(1)`. -/
def inMacroTail (p : PackedIrProg) (q : Nat) : Bool :=
  forRange 15 false fun i acc =>
    let d := i + 1
    acc || (decide (d ≤ q) && decide (d < (p.getSlot (q - d)).tailLen))

private theorem inMacroTail_true_of_tail {p : PackedIrProg} {pc k : Nat}
    (hk1 : 1 ≤ k) (hk2 : k < (p.getSlot pc).tailLen) :
    inMacroTail p (pc + k) = true := by
  have hmax : (p.getSlot pc).tailLen ≤ 16 := by
    unfold IrOpView.tailLen
    cases p.getSlot pc <;> try simp
    rename_i kind _ _ _ _ _ _ _ _ _
    cases kind <;> simp
  have hk15 : k - 1 < 15 := by omega
  unfold inMacroTail
  suffices ∀ rem start acc,
      start ≤ k - 1 → k - 1 < start + rem →
      forRangeGo (fun i a =>
        let d := i + 1
        a || (decide (d ≤ pc + k) && decide (d < (p.getSlot (pc + k - d)).tailLen)))
        rem start acc = true from
    this 15 0 false (Nat.zero_le _) hk15
  intro rem
  induction rem with
  | zero => intro start _ h1 h2; omega
  | succ r ih =>
    intro start acc h1 h2
    unfold forRangeGo
    by_cases he : start = k - 1
    · subst he
      have hd : k - 1 + 1 = k := by omega
      have hsub : pc + k - k = pc := by omega
      have hle : k ≤ pc + k := by omega
      have htrue : (acc || (decide (k - 1 + 1 ≤ pc + k) &&
          decide (k - 1 + 1 < (p.getSlot (pc + k - (k - 1 + 1))).tailLen))) = true := by
        rw [hd, hsub]
        simp [hle, hk2]
      rw [htrue]
      suffices ∀ m s,
          forRangeGo (fun i a =>
            let d := i + 1
            a || (decide (d ≤ pc + k) && decide (d < (p.getSlot (pc + k - d)).tailLen)))
            m s true = true from this r (k - 1 + 1)
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m' ihm => intro s; unfold forRangeGo; simp [ihm (s + 1)]
    · exact ih (start + 1) _ (by omega) (by omega)

/-- Erased-`Prop` accumulator preserving both `WinReindexRel prog p` and macro-tail slots. -/
private structure SkewReindexAcc (p : PackedIrProg) where
  prog      : PackedIrProg
  rel       : WinReindexRel prog p
  keepTails : ∀ q, inMacroTail p q = true → prog.getSlot q = p.getSlot q

private def skewReindexWrite {p : PackedIrProg} (acc : SkewReindexAcc p)
    (pc : Nat) (op2 : IrOpView)
    (hsz : 16 * pc + 16 ≤ p.slots.size)
    (hnt : inMacroTail p pc = false)
    (hwf : op2.WellFormed)
    (hslot : WinReindexSlotRel op2 (p.getSlot pc)) : SkewReindexAcc p :=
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
            exact acc.rel.slotRel q }
    keepTails := fun q hq => by
      have hne : q ≠ pc := fun he => by subst he; rw [hnt] at hq; cases hq
      rw [PackedIrProg.getSlot_setSlot_ne acc.prog pc q op2 (Ne.symm hne)]
      exact acc.keepTails q hq }

private def applySkewElideLoop (p : PackedIrProg) (hsz : p.slots.size = 16 * p.numSlots)
    (plan : ElidePlan) : Nat → Nat → SkewReindexAcc p → SkewReindexAcc p
  | 0, _, acc => acc
  | rem + 1, pc, acc =>
    let acc' :=
      if hpc : pc < p.numSlots then
        if hnt : inMacroTail p pc = false then
          let d := plan.at pc
          let k := dKind d
          if k == 1 || k == 2 || k == 3 then
            let ws' : UInt8 := if dH d == 1 then 1 else 0
            have hws : ws'.toNat < 2 := by dsimp only [ws']; split <;> decide
            let delta' : UInt16 := dDelta d
            have hslot : 16 * pc + 16 ≤ p.slots.size := by rw [hsz]; omega
            match hop : p.getSlot pc with
            | .fastWinLoad ws1 w dst base origOff delta1 =>
              if ws' != ws1 || delta' != delta1 then
                skewReindexWrite acc pc (.fastWinLoad ws' w dst base origOff delta') hslot hnt hws
                  (Or.inr (Or.inl ⟨ws', ws1, w, dst, base, origOff, delta', delta1, hws, hop, rfl⟩))
              else acc
            | .fastWinStoreReg ws1 w base src origOff delta1 =>
              if ws' != ws1 || delta' != delta1 then
                skewReindexWrite acc pc (.fastWinStoreReg ws' w base src origOff delta') hslot hnt hws
                  (Or.inr (Or.inr (Or.inl ⟨ws', ws1, w, base, src, origOff, delta', delta1, hws, hop, rfl⟩)))
              else acc
            | .fastWinStoreImm ws1 w base origOff delta1 imm =>
              if ws' != ws1 || delta' != delta1 then
                skewReindexWrite acc pc (.fastWinStoreImm ws' w base origOff delta' imm) hslot hnt hws
                  (Or.inr (Or.inr (Or.inr ⟨ws', ws1, w, base, origOff, delta', delta1, imm, hws, hop, rfl⟩)))
              else acc
            | _ => acc
          else acc
        else acc
      else acc
    applySkewElideLoop p hsz plan rem (pc + 1) acc'

private def runSkewElideAcc (p : PackedIrProg) : SkewReindexAcc p :=
  let init : SkewReindexAcc p := ⟨p, WinReindexRel.refl p, fun _ _ => rfl⟩
  if hsz : p.slots.size = 16 * p.numSlots then
    let plan := planElideOf p
    applySkewElideLoop p hsz plan p.numSlots 0 init
  else init

/-- **Verified `PackedIrProg` Affine-Dominator Window-Reindexing Pass (`skewElidePass`):**
    Rewrites `.fastWin*` `(winSlot, delta)` across `r0..r10` (`idFrame = 1`), `.alu64Imm .sub`,
    `.alu64Imm .add`, `.leaImm64`, and RPO dominator chains! -/
def skewElidePass : VerifiedPackedPass packedSemantics.runFuel where
  name       := "skewElide"
  run p      := (runSkewElideAcc p).prog
  entryPc_eq := fun p => (runSkewElideAcc p).rel.hdr.entryPc_eq
  wf         := fun p => (runSkewElideAcc p).rel.wf
  sound      := fun p sys _ fuel vm _ => winReindexRel_sound (runSkewElideAcc p).rel sys fuel vm

/-- Exact `WinReindexRel` witness for `skewElidePass`. -/
theorem skewElidePass_rel (p : PackedIrProg) : WinReindexRel (skewElidePass.run p) p :=
  (runSkewElideAcc p).rel

private theorem skewElidePass_keepTails (p : PackedIrProg) (q : Nat)
    (hq : inMacroTail p q = true) : (skewElidePass.run p).getSlot q = p.getSlot q :=
  (runSkewElideAcc p).keepTails q hq

private theorem winReindexSlotRel_fits {op2 op1 : IrOpView}
    (h : WinReindexSlotRel op2 op1) (hf : op1.fits = true) : op2.fits = true := by
  rcases h with rfl | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
  · exact hf
  all_goals rfl

private theorem winReindexSlotRel_frameOpOk {op2 op1 : IrOpView}
    (h : WinReindexSlotRel op2 op1) {ver : Version} {cfg : AgaveConfig}
    (hf : FrameOpOk ver cfg op1) : FrameOpOk ver cfg op2 := by
  rcases h with rfl | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
  · exact hf
  all_goals trivial

private theorem skewElidePass_shaped (p : PackedIrProg) (h : TargetIrWf p) :
    ∀ q, q < p.numSlots → Shaped (skewElidePass.run p) q := by
  intro q hq
  have hslot := (skewElidePass_rel p).slotRel q
  have hfits : ((skewElidePass.run p).getSlot q).fits = true :=
    winReindexSlotRel_fits hslot (h.fits q hq)
  refine ⟨?_, hfits⟩
  rcases hslot with heq | ⟨_, _, _, _, _, _, _, _, _, _, heq⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, heq⟩
  · rw [heq]
    exact (h.tails q hq).congr fun k hk1 hk2 =>
      skewElidePass_keepTails p (q + k) (inMacroTail_true_of_tail hk1 hk2)
  · rw [heq]; trivial
  · rw [heq]; trivial
  · rw [heq]; trivial

theorem skewElidePass_calls (p : PackedIrProg) : KeepsCalls (skewElidePass.run p) p :=
  .of_slots (skewElidePass_rel p).hdr
    (fun q _ => winReindexSlotRel_flow ((skewElidePass_rel p).slotRel q))
    (fun q _ => winReindexSlotRel_calls ((skewElidePass_rel p).slotRel q))

/-- **`skewElidePass` Preserves `TargetIrWf` (`skewElidePass_targetIrWf`):**
    Both `X64Safe.target` and `Arm64Safe.target` compile `skewElidePass.run p` directly to
    verified native x86-64 and ARMv8-A machine code! -/
theorem skewElidePass_targetIrWf (p : PackedIrProg) (h : TargetIrWf p) :
    TargetIrWf (skewElidePass.run p) :=
  let rel := skewElidePass_rel p
  h.of_pass
    (.of_hdr rel.hdr)
    (rel.wf h.toPackedIrWf)
    (OperandWf.of_slots rel.hdr.version_eq rel.hdr.numSlots_eq
      (fun q _ hok => winReindexSlotRel_operandOk (rel.slotRel q) _ _ _ hok) h.operands)
    (skewElidePass_shaped p h)
    (fun q hq => winReindexSlotRel_frameOpOk (rel.slotRel q) (h.frames q hq))
    (skewElidePass_calls p)
    (by rw [rel.hdr.entryPc_eq]; exact (winReindexSlotRel_flow (rel.slotRel p.entryPc)).empty)
    (fun F => F.of_hdr h.toPackedIrWf rel.hdr (fun q _ => winReindexSlotRel_flow (rel.slotRel q)))

theorem skewElidePass_canonPlanWf (p : PackedIrProg) (h : TargetIrWf p) :
    CanonicalPlanWf packedSemantics (skewElidePass.run p)
      (ExportsProved.planFor (skewElidePass.run p)) :=
  let h' := skewElidePass_targetIrWf p h
  buildMachPlan_canonicalWf (skewElidePass.run p) h'.toPackedIrWf h'.numSlots_lt

/-! ### 6.1 Vertical `Skew.compose` with Any `VerifiedTarget` (`X64Safe.target` & `Arm64Safe.target`) -/

/-- Host ISA execution `Comp` (`StepN M k ms ms'`) for any `HostMachine MState`. -/
def hostComp {MState : Type} (M : HostMachine MState) : Comp where
  State := MState
  Run a b := { k : Nat // StepN M k a b }
  stay ms := ⟨0, .zero ms⟩
  seq r1 r2 := ⟨r1.1 + r2.1, r1.2.trans r2.2⟩
  stay_seq _ := Subtype.ext (Nat.zero_add _)
  seq_stay _ := Subtype.ext (Nat.add_zero _)
  assoc _ _ _ := Subtype.ext (Nat.add_assoc _ _ _)

private def PhaseStateValid : PackedPhaseState → Prop
  | .running st => PackedIrStateValid st
  | .pendingCont _ next _ _ => PackedIrStateValid next
  | .pendingHalt _ _ _ _ _ => True
  | .halted _ _ => True

private theorem packedDeoptStep_winReindex_congr {p2 p1 : PackedIrProg}
    (hrel : WinReindexRel p2 p1) (sys : SyscallHandler)
    (ps : PackedPhaseState) (hv : PhaseStateValid ps) :
    packedDeoptStep p2 sys ps = packedDeoptStep p1 sys ps := by
  cases ps with
  | running st =>
    dsimp only [packedDeoptStep]
    rw [winReindexRel_step_eq hrel sys st hv]
  | pendingCont rem _ _ _ => cases rem <;> rfl
  | pendingHalt rem _ _ _ _ => cases rem <;> rfl
  | halted _ _ => rfl

private theorem packedDeoptStep_preserves_phaseValid (p : PackedIrProg) (sys : SyscallHandler)
    {ps ps' : PackedPhaseState} (hv : PhaseStateValid ps)
    (hs : packedDeoptStep p sys ps = some ps') :
    PhaseStateValid ps' := by
  cases ps with
  | running st =>
    unfold packedDeoptStep at hs
    injection hs with hs
    cases hstep : stepPackedIr p sys st with
    | halt c vm' => rw [hstep] at hs; subst hs; trivial
    | cont st' =>
      rw [hstep] at hs; subst hs
      exact (stepPackedIr_preserves_valid p sys hv).1 hstep
    | contSpan extra st' sv =>
      rw [hstep] at hs
      have hv' := ((stepPackedIr_preserves_valid p sys hv).2.1 extra sv hstep).1
      cases extra <;> (dsimp only at hs; subst hs; exact hv')
    | haltSpan extra c vm' sv =>
      rw [hstep] at hs
      cases extra <;> (dsimp only at hs; subst hs; trivial)
  | pendingCont rem next sv el =>
    unfold packedDeoptStep at hs
    cases rem <;> (injection hs with hs; subst hs; exact hv)
  | pendingHalt rem c vm' sv el =>
    unfold packedDeoptStep at hs
    cases rem <;> (injection hs with hs; subst hs; trivial)
  | halted _ _ => cases hs

private theorem iter_packedDeoptStep_winReindex {p2 p1 : PackedIrProg}
    (hrel : WinReindexRel p2 p1) (sys : SyscallHandler) :
    ∀ (n : Nat) {ps z : PackedPhaseState},
      PhaseStateValid ps →
      iter (packedDeoptStep p2 sys) n ps = some z →
      iter (packedDeoptStep p1 sys) n ps = some z ∧ PhaseStateValid z
  | 0, ps, z, hv, hit => by
    simp only [iter, Option.some.injEq] at hit
    subst hit
    exact ⟨rfl, hv⟩
  | n + 1, ps, z, hv, hit => by
    simp only [iter] at hit ⊢
    have hcongr : packedDeoptStep p2 sys ps = packedDeoptStep p1 sys ps :=
      packedDeoptStep_winReindex_congr hrel sys ps hv
    rw [← hcongr]
    cases h1 : packedDeoptStep p2 sys ps with
    | none => rw [h1] at hit; cases hit
    | some ps1 =>
      rw [h1] at hit; dsimp only [Option.bind] at hit ⊢
      have hv1 := packedDeoptStep_preserves_phaseValid p2 sys hv h1
      exact iter_packedDeoptStep_winReindex hrel sys n hv1 hit

/-- Upper `Skew` bridge `U : Skew (packedPhaseComp ir sys) (packedPhaseComp (skewElidePass.run ir) sys)`
    implementing `ir` by `skewElidePass.run ir`. -/
def skewElidePassSkew (ir : PackedIrProg) (sys : SyscallHandler) :
    Skew (packedPhaseComp ir sys) (packedPhaseComp (skewElidePass.run ir) sys) where
  B :=
    { State := { ps : PackedPhaseState // PhaseStateValid ps }
      Run := fun x y =>
        (packedPhaseComp ir sys).Run x.1 y.1 ×
        (packedPhaseComp (skewElidePass.run ir) sys).Run x.1 y.1
      stay := fun x =>
        ((packedPhaseComp ir sys).stay x.1, (packedPhaseComp (skewElidePass.run ir) sys).stay x.1)
      seq := fun a b =>
        ((packedPhaseComp ir sys).seq a.1 b.1, (packedPhaseComp (skewElidePass.run ir) sys).seq a.2 b.2)
      stay_seq := fun _ => Prod.ext ((packedPhaseComp ir sys).stay_seq _)
                             ((packedPhaseComp (skewElidePass.run ir) sys).stay_seq _)
      seq_stay := fun _ => Prod.ext ((packedPhaseComp ir sys).seq_stay _)
                             ((packedPhaseComp (skewElidePass.run ir) sys).seq_stay _)
      assoc := fun _ _ _ => Prod.ext ((packedPhaseComp ir sys).assoc _ _ _)
                              ((packedPhaseComp (skewElidePass.run ir) sys).assoc _ _ _) }
  up := ⟨fun x => x.1, Prod.fst, fun _ => rfl, fun _ _ => rfl⟩
  down := ⟨fun x => x.1, Prod.snd, fun _ => rfl, fun _ _ => rfl⟩
  RealizePt := VmState
  ObservePt := ExitCode × VmState
  realizeAt vm := ⟨.running { vm := vm }, packedIrStateValid_init vm⟩
  observeAt p := ⟨.halted p.1 p.2, trivial⟩

/-- Lower `Skew` bridge `L : Skew (packedPhaseComp ir' sys) (hostComp (vt.hostMachine host))`
    wrapping any `VerifiedTarget Arch MState packedSemantics`. -/
def verifiedTargetSkew {Arch MState : Type}
    (vt : VerifiedTarget Arch MState packedSemantics)
    (arch : Arch) (ir' : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler)
    (host : vt.Host arch (vt.compile arch ir' plan) ir'.version ir'.cfg sys)
    (hir' : TargetIrWf ir') (hplan : CanonicalPlanWf packedSemantics ir' plan)
    (hsys : TargetSyscallWf sys) (hfit : vt.codeFits arch (vt.compile arch ir' plan)) :
    Skew (packedPhaseComp ir' sys) (hostComp (vt.hostMachine host)) :=
  let sim := vt.compile_sim arch ir' plan sys host hir' hplan hsys hfit
  { B :=
      { State := PackedPhaseState × MState
        Run := fun x y =>
          (packedPhaseComp ir' sys).Run x.1 y.1 × (hostComp (vt.hostMachine host)).Run x.2 y.2
        stay := fun x =>
          ((packedPhaseComp ir' sys).stay x.1, (hostComp (vt.hostMachine host)).stay x.2)
        seq := fun a b =>
          ((packedPhaseComp ir' sys).seq a.1 b.1, (hostComp (vt.hostMachine host)).seq a.2 b.2)
        stay_seq := fun _ => Prod.ext ((packedPhaseComp ir' sys).stay_seq _)
                               ((hostComp (vt.hostMachine host)).stay_seq _)
        seq_stay := fun _ => Prod.ext ((packedPhaseComp ir' sys).seq_stay _)
                               ((hostComp (vt.hostMachine host)).seq_stay _)
        assoc := fun _ _ _ => Prod.ext ((packedPhaseComp ir' sys).assoc _ _ _)
                                ((hostComp (vt.hostMachine host)).assoc _ _ _) }
    up := ⟨Prod.fst, Prod.fst, fun _ => rfl, fun _ _ => rfl⟩
    down := ⟨Prod.snd, Prod.snd, fun _ => rfl, fun _ _ => rfl⟩
    RealizePt := { p : VmState × MState // EntryState ir' p.1 ∧ vt.adequacy.abiEntryRel host p.1 p.2 }
    ObservePt := { p : ExitCode × VmState × MState // sim.haltRel p.1 p.2.1 p.2.2 }
    realizeAt := fun r => (.running { vm := r.1.1 }, r.1.2)
    observeAt := fun o => (.halted o.1.1 o.1.2.1, o.1.2.2) }

/-- **Vertical `Skew.compose` of `SkewElide` with Any `VerifiedTarget` (`skewElideTargetCompose`):** -/
def skewElideTargetCompose {Arch MState : Type}
    (vt : VerifiedTarget Arch MState packedSemantics)
    (arch : Arch) (ir : PackedIrProg) (hir : TargetIrWf ir)
    (sys : SyscallHandler) (hsys : TargetSyscallWf sys)
    (host : vt.Host arch
      (vt.compile arch (skewElidePass.run ir) (ExportsProved.planFor (skewElidePass.run ir)))
      (skewElidePass.run ir).version (skewElidePass.run ir).cfg sys)
    (hfit : vt.codeFits arch
      (vt.compile arch (skewElidePass.run ir) (ExportsProved.planFor (skewElidePass.run ir)))) :
    Skew (packedPhaseComp ir sys) (hostComp (vt.hostMachine host)) :=
  Skew.compose
    (skewElidePassSkew ir sys)
    (verifiedTargetSkew vt arch (skewElidePass.run ir)
      (ExportsProved.planFor (skewElidePass.run ir)) sys host
      (skewElidePass_targetIrWf ir hir)
      (skewElidePass_canonPlanWf ir hir) hsys hfit)
    (fun _ => True) (fun _ => True)

private theorem runState_halt_to_iter_valid (p : PackedIrProg) (sys : SyscallHandler) :
    ∀ (fuel : Nat) (st : PackedIrState) {code : ExitCode} {vmF : VmState},
      PackedIrStateValid st →
      packedSemantics.runState p sys fuel st = .halt code vmF →
      (code ≠ .outOfCompute ∨ vmF.cu ≤ 0) →
      ∃ n, 1 ≤ n ∧ iter (packedDeoptStep p sys) n (.running st) = some (.halted code vmF) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro st code vmF hv hrun hnontrunc
    cases fuel with
    | zero =>
      simp only [PackedSemantics.runState] at hrun
      injection hrun with hc hvm; subst hc; subst hvm
      rcases hnontrunc with hne | hle
      · exact absurd rfl hne
      · refine ⟨1, Nat.le_refl 1, ?_⟩
        simp [iter, packedDeoptStep, stepPackedIr_cu_le_zero p sys st hle]
    | succ f =>
      rw [PackedSemantics.runState] at hrun
      dsimp only [packedSemantics] at hrun
      have hdrainC : ∀ (st' : PackedIrState) (sv : Nat → VmState) (rem el : Nat),
          iter (packedDeoptStep p sys) (rem + 1) (.pendingCont rem st' sv el) =
            some (.running st') := by
        intro st' sv rem
        induction rem with
        | zero => intro _; simp [iter, packedDeoptStep]
        | succ r ihr =>
          intro el
          rw [show r + 1 + 1 = 1 + (r + 1) by omega, iter_add]
          have h0 : iter (packedDeoptStep p sys) 1 (.pendingCont (r + 1) st' sv el) =
              some (.pendingCont r st' sv (el + 1)) := by simp [iter, packedDeoptStep]
          rw [h0]; exact ihr (el + 1)
      have hdrainH : ∀ (c : ExitCode) (vm' : VmState) (sv : Nat → VmState) (rem el : Nat),
          iter (packedDeoptStep p sys) (rem + 1) (.pendingHalt rem c vm' sv el) =
            some (.halted c vm') := by
        intro c vm' sv rem
        induction rem with
        | zero => intro _; simp [iter, packedDeoptStep]
        | succ r ihr =>
          intro el
          rw [show r + 1 + 1 = 1 + (r + 1) by omega, iter_add]
          have h0 : iter (packedDeoptStep p sys) 1 (.pendingHalt (r + 1) c vm' sv el) =
              some (.pendingHalt r c vm' sv (el + 1)) := by simp [iter, packedDeoptStep]
          rw [h0]; exact ihr (el + 1)
      cases hstep : stepPackedIr p sys st with
      | halt c vm' =>
        rw [hstep] at hrun
        injection hrun with hc hvm; subst hc; subst hvm
        exact ⟨1, Nat.le_refl 1, by simp [iter, packedDeoptStep, hstep]⟩
      | cont st' =>
        rw [hstep] at hrun
        have hv' := (stepPackedIr_preserves_valid p sys hv).1 hstep
        obtain ⟨n, hn1, hiter⟩ := ih f (Nat.lt_succ_self f) st' hv' hrun hnontrunc
        refine ⟨1 + n, by omega, ?_⟩
        rw [iter_add]
        have hi1 : iter (packedDeoptStep p sys) 1 (.running st) = some (.running st') := by
          simp [iter, packedDeoptStep, hstep]
        rw [hi1]; exact hiter
      | contSpan extra st' sv =>
        rw [hstep] at hrun
        have hvSpan := (stepPackedIr_preserves_valid p sys hv).2.1 extra sv hstep
        by_cases hd : extra ≤ f
        · simp only [hd, ↓reduceIte] at hrun
          obtain ⟨n, hn1, hiter⟩ := ih (f - extra) (by omega) st' hvSpan.1 hrun hnontrunc
          cases extra with
          | zero =>
            refine ⟨1 + n, by omega, ?_⟩
            rw [iter_add]
            have hi1 : iter (packedDeoptStep p sys) 1 (.running st) = some (.running st') := by
              simp [iter, packedDeoptStep, hstep]
            rw [hi1]; exact hiter
          | succ e =>
            refine ⟨1 + (e + 1) + n, by omega, ?_⟩
            rw [iter_add, iter_add]
            have hi1 : iter (packedDeoptStep p sys) 1 (.running st) =
                some (.pendingCont e st' sv 1) := by
              simp [iter, packedDeoptStep, hstep]
            rw [hi1]; dsimp only [Option.bind]
            rw [hdrainC st' sv e 1]; exact hiter
        · simp only [hd, ↓reduceIte] at hrun
          injection hrun with hc hvm; subst hc; subst hvm
          have hncu := hvSpan.2 (f + 1) (by omega) (by omega)
          rcases hnontrunc with hne | hle
          · exact absurd rfl hne
          · exact absurd hle hncu
      | haltSpan extra c vm' sv =>
        rw [hstep] at hrun
        have hvSpan := (stepPackedIr_preserves_valid p sys (st' := st) hv).2.2 extra c vm' sv hstep
        by_cases hd : extra ≤ f
        · simp only [hd, ↓reduceIte] at hrun
          injection hrun with hc hvm; subst hc; subst hvm
          cases extra with
          | zero =>
            exact ⟨1, Nat.le_refl 1, by simp [iter, packedDeoptStep, hstep]⟩
          | succ e =>
            refine ⟨1 + (e + 1), by omega, ?_⟩
            rw [iter_add]
            have hi1 : iter (packedDeoptStep p sys) 1 (.running st) =
                some (.pendingHalt e c vm' sv 1) := by
              simp [iter, packedDeoptStep, hstep]
            rw [hi1]; dsimp only [Option.bind]
            exact hdrainH c vm' sv e 1
        · simp only [hd, ↓reduceIte] at hrun
          injection hrun with hc hvm; subst hc; subst hvm
          have hncu := hvSpan (f + 1) (by omega) (by omega)
          rcases hnontrunc with hne | hle
          · exact absurd rfl hne
          · exact absurd hle hncu

/-- **End-to-End `Skew.compose` Soundness on Any `VerifiedTarget` (`skewElide_target_sound`):**
    Composing `SkewElide` (`elideRunFuel` + `skewElidePass`) via `Skew.compose` (`skewElideTargetCompose`)
    with ANY `VerifiedTarget Arch MState packedSemantics` produces a genuine composite `Skew` bridge
    run `g` whose lower leg executes `1 ≤ k` native ISA steps (`StepN`) to a clean ABI return reading
    back the exact guest result (`ExportsProved.Reads`), and whose upper leg accounts for the full
    guest execution! -/
theorem skewElide_target_sound {Arch MState : Type}
    [vt : VerifiedTarget Arch MState packedSemantics]
    (arch : Arch) (ir : PackedIrProg) (hir : TargetIrWf ir)
    (sys : SyscallHandler) (hsys : TargetSyscallWf sys)
    (host : vt.Host arch
      (vt.compile arch (skewElidePass.run ir) (ExportsProved.planFor (skewElidePass.run ir)))
      (skewElidePass.run ir).version (skewElidePass.run ir).cfg sys)
    (hfit : vt.codeFits arch
      (vt.compile arch (skewElidePass.run ir) (ExportsProved.planFor (skewElidePass.run ir))))
    {fuel : Nat} {vm vmFinal : VmState} {code : ExitCode} {ms : MState}
    (he : EntryState ir vm)
    (habi : vt.adequacy.abiEntryRel host vm ms)
    (hrun : elideRunFuel ir (checkedElide ir) sys fuel vm = .halt code vmFinal) :
    let CS := skewElideTargetCompose vt arch ir hir sys hsys host hfit
    let he' : EntryState (skewElidePass.run ir) vm := he.transport (skewElidePass.entryPc_eq ir)
    let r : CS.RealizePt := ⟨⟨(vm, ms), he', habi⟩, vm, ⟨(packedPhaseComp _ sys).stay _, trivial⟩⟩
    (∃ (o : CS.ObservePt) (g : CS.B.Run (CS.realizeAt r) (CS.observeAt o)) (ms' : MState),
      1 ≤ (CS.down.run g).1 ∧
      CS.down.at_ (CS.observeAt o) = ms' ∧
      CS.up.at_ (CS.observeAt o) = .halted code vmFinal ∧
      StepN (vt.hostMachine host) (CS.down.run g).1 ms ms' ∧
      vt.adequacy.atCleanReturn arch ms' ∧
      ExportsProved.Reads
        (vt.adequacy.readExitCode arch ms')
        (vt.adequacy.readRemCu arch ms')
        (vt.adequacy.readHaltPc arch ms')
        (vt.adequacy.readRetR0 arch ms') code vmFinal) ∨
    (code = .outOfCompute ∧ ¬ vmFinal.cu ≤ 0) := by
  intro CS he' r
  have hir' := skewElidePass_targetIrWf ir hir
  have hplan := skewElidePass_canonPlanWf ir hir
  have hrun0 : packedSemantics.runFuel ir sys fuel vm = .halt code vmFinal := by
    rw [← elideRunFuel_eq_packedRunFuel ir (checkedElide ir) sys fuel vm]
    exact hrun
  have hrun' : packedSemantics.runFuel (skewElidePass.run ir) sys fuel vm = .halt code vmFinal := by
    unfold PackedSemantics.runFuel at hrun0 ⊢
    rw [winReindexRel_runState_eq (skewElidePass_rel ir) sys fuel { vm := vm }
      (packedIrStateValid_init vm)]
    exact hrun0
  have hsimEntry := vt.adequacy.sim_accepts_abi_entry arch (skewElidePass.run ir)
    (ExportsProved.planFor (skewElidePass.run ir)) sys host hir' hplan hsys hfit vm ms he' habi
  rcases verifiedTarget_whole_run arch (skewElidePass.run ir)
      (ExportsProved.planFor (skewElidePass.run ir)) sys host hir' hplan hsys hfit
      fuel vm ms hsimEntry hrun' with ⟨k, ms', hk, hsteps, hhalt⟩ | htrunc
  · by_cases hnontrunc : code ≠ .outOfCompute ∨ vmFinal.cu ≤ 0
    · obtain ⟨n, _, hiter'⟩ :=
        runState_halt_to_iter_valid (skewElidePass.run ir) sys fuel { vm := vm }
          (packedIrStateValid_init vm) hrun' hnontrunc
      obtain ⟨hiter0, _⟩ :=
        iter_packedDeoptStep_winReindex (skewElidePass_rel ir) sys n
          (ps := .running { vm := vm }) (packedIrStateValid_init vm) hiter'
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ :=
        vt.adequacy.sim_observes_halt arch (skewElidePass.run ir)
          (ExportsProved.planFor (skewElidePass.run ir)) sys host hir' hplan hsys hfit
          code vmFinal ms' hhalt
      let U := skewElidePassSkew ir sys
      let L := verifiedTargetSkew vt arch (skewElidePass.run ir)
          (ExportsProved.planFor (skewElidePass.run ir)) sys host hir' hplan hsys hfit
      let ol : L.ObservePt := ⟨(code, vmFinal, ms'), hhalt⟩
      let ou : U.ObservePt := (code, vmFinal)
      let o : CS.ObservePt := ⟨ol, ou, ⟨(packedPhaseComp _ sys).stay _, trivial⟩⟩
      let run0 : (packedPhaseComp ir sys).Run (.running { vm := vm }) (.halted code vmFinal) :=
        ⟨n, hiter0⟩
      let run' : (packedPhaseComp (skewElidePass.run ir) sys).Run
          (.running { vm := vm }) (.halted code vmFinal) := ⟨n, hiter'⟩
      let gu : U.B.Run (U.realizeAt vm) (U.observeAt ou) := (run0, run')
      let gl : L.B.Run (L.realizeAt ⟨(vm, ms), he', habi⟩) (L.observeAt ol) := (run', ⟨k, hsteps⟩)
      obtain ⟨cell⟩ :=
        (Skew.cell_out ((packedPhaseComp (skewElidePass.run ir) sys).stay _)
          ((packedPhaseComp (skewElidePass.run ir) sys).stay _) run' run').mpr
          (((packedPhaseComp (skewElidePass.run ir) sys).stay_seq run').trans
            ((packedPhaseComp (skewElidePass.run ir) sys).seq_stay run').symm)
      let g : CS.B.Run (CS.realizeAt r) (CS.observeAt o) := ⟨gu, gl, cell⟩
      exact Or.inl ⟨o, g, ms', hk, rfl, rfl, hsteps, r1, ⟨r2, r3, r4, r5, r6⟩⟩
    · have hc : code = .outOfCompute := Classical.byContradiction fun hne => hnontrunc (Or.inl hne)
      have hcu : ¬ vmFinal.cu ≤ 0 := fun hle => hnontrunc (Or.inr hle)
      exact Or.inr ⟨hc, hcu⟩
  · exact Or.inr htrunc

/-- x86-64 exit agreement for the reindexed program, with the positive-CU
    exception of `skewElide_target_sound`. This gives no native access trace. -/
theorem skewElide_x64_sound
    (s : X64AdequacyBundle.Site) (ir : PackedIrProg) (hir : TargetIrWf ir)
    (sys : SyscallHandler) (hsys : TargetSyscallWf sys)
    (host : X64AdequacyBundle.Host s
      (X64Safe.target.compile s (skewElidePass.run ir) (ExportsProved.planFor (skewElidePass.run ir)))
      (skewElidePass.run ir).version (skewElidePass.run ir).cfg sys)
    (hfit : X64Safe.target.codeFits s
      (X64Safe.target.compile s (skewElidePass.run ir) (ExportsProved.planFor (skewElidePass.run ir))))
    {fuel : Nat} {vm vmFinal : VmState} {code : ExitCode} {ms : X64AdequacyBundle.HostedState}
    (he : EntryState ir vm)
    (habi : X64AdequacyBundle.Entered host vm ms)
    (hrun : elideRunFuel ir (checkedElide ir) sys fuel vm = .halt code vmFinal) :
    let CS := skewElideTargetCompose X64Safe.target s ir hir sys hsys host hfit
    let he' : EntryState (skewElidePass.run ir) vm := he.transport (skewElidePass.entryPc_eq ir)
    let r : CS.RealizePt := ⟨⟨(vm, ms), he', habi⟩, vm, ⟨(packedPhaseComp _ sys).stay _, trivial⟩⟩
    (∃ (o : CS.ObservePt) (g : CS.B.Run (CS.realizeAt r) (CS.observeAt o))
       (ms' : X64AdequacyBundle.HostedState),
      1 ≤ (CS.down.run g).1 ∧
      CS.down.at_ (CS.observeAt o) = ms' ∧
      CS.up.at_ (CS.observeAt o) = .halted code vmFinal ∧
      StepN host.machine (CS.down.run g).1 ms ms' ∧
      X64Adequacy.atCleanReturn s.abi ms'.1.1 ∧
      ExportsProved.Reads
        (X64Adequacy.readExitCode s.abi ms'.1.1)
        (X64Adequacy.readRemCu s.abi ms'.1.1)
        (X64Adequacy.readHaltPc s.abi ms'.1.1)
        (X64Adequacy.readRetR0 s.abi ms'.1.1) code vmFinal) ∨
    (code = .outOfCompute ∧ ¬ vmFinal.cu ≤ 0) :=
  skewElide_target_sound (vt := X64Safe.target) s ir hir sys hsys host hfit he habi hrun

/-- ARM64 exit agreement for the reindexed program, with the positive-CU
    exception of `skewElide_target_sound`. This gives no native access trace. -/
theorem skewElide_arm64_sound
    (s : Arm64AdequacyBundle.Arm64Site) (ir : PackedIrProg) (hir : TargetIrWf ir)
    (sys : SyscallHandler) (hsys : TargetSyscallWf sys)
    (host : Arm64AdequacyBundle.Arm64Host s
      (Arm64Safe.target.compile s (skewElidePass.run ir) (ExportsProved.planFor (skewElidePass.run ir)))
      (skewElidePass.run ir).version (skewElidePass.run ir).cfg sys)
    (hfit : Arm64Safe.target.codeFits s
      (Arm64Safe.target.compile s (skewElidePass.run ir) (ExportsProved.planFor (skewElidePass.run ir))))
    {fuel : Nat} {vm vmFinal : VmState} {code : ExitCode} {ms : Arm64AdequacyBundle.ArmHostedState}
    (he : EntryState ir vm)
    (habi : Arm64AdequacyBundle.Entered host vm ms)
    (hrun : elideRunFuel ir (checkedElide ir) sys fuel vm = .halt code vmFinal) :
    let CS := skewElideTargetCompose Arm64Safe.target s ir hir sys hsys host hfit
    let he' : EntryState (skewElidePass.run ir) vm := he.transport (skewElidePass.entryPc_eq ir)
    let r : CS.RealizePt := ⟨⟨(vm, ms), he', habi⟩, vm, ⟨(packedPhaseComp _ sys).stay _, trivial⟩⟩
    (∃ (o : CS.ObservePt) (g : CS.B.Run (CS.realizeAt r) (CS.observeAt o))
       (ms' : Arm64AdequacyBundle.ArmHostedState),
      1 ≤ (CS.down.run g).1 ∧
      CS.down.at_ (CS.observeAt o) = ms' ∧
      CS.up.at_ (CS.observeAt o) = .halted code vmFinal ∧
      StepN host.machine (CS.down.run g).1 ms ms' ∧
      Arm64AdequacyBundle.atCleanReturn s ms' ∧
      ExportsProved.Reads
        (Arm64AdequacyBundle.readExitCode s ms')
        (Arm64AdequacyBundle.readRemCu s ms')
        (Arm64AdequacyBundle.readHaltPc s ms')
        (Arm64AdequacyBundle.readRetR0 s ms') code vmFinal) ∨
    (code = .outOfCompute ∧ ¬ vmFinal.cu ≤ 0) :=
  skewElide_target_sound (vt := Arm64Safe.target) s ir hir sys hsys host hfit he habi hrun

/-! ## 7. Concrete Non-Vacuous Witness (`r10`, `.alu64Imm .sub`, Cross-Dominator `dKind = 2`, & `stitchSkew` Gap Deopt) -/

/-- Append an 8-byte little-endian `UInt64` onto `buf` without nested `set!` chains,
    keeping `ByteArray` literals flat for `O(1)` kernel evaluation. -/
private def pushWitnessU64LE (buf : ByteArray) (v : UInt64) : ByteArray :=
  (((((((buf.push (v &&& (0xFF : UInt64)).toUInt8)
    |>.push ((v >>> 8) &&& (0xFF : UInt64)).toUInt8)
    |>.push ((v >>> 16) &&& (0xFF : UInt64)).toUInt8)
    |>.push ((v >>> 24) &&& (0xFF : UInt64)).toUInt8)
    |>.push ((v >>> 32) &&& (0xFF : UInt64)).toUInt8)
    |>.push ((v >>> 40) &&& (0xFF : UInt64)).toUInt8)
    |>.push ((v >>> 48) &&& (0xFF : UInt64)).toUInt8)
    |>.push ((v >>> 56) &&& (0xFF : UInt64)).toUInt8

/-- Pack a list of `IrOpView`s into a flat `16 * ops.length`-byte unboxed `ByteArray` slab. -/
private def packWitnessSlots (ops : List IrOpView) : ByteArray :=
  ops.foldl (fun buf op =>
    let (lo, hi) := op.encodeSlot
    pushWitnessU64LE (pushWitnessU64LE buf lo) hi) ByteArray.empty

/-- 9-slot diamond CFG witness program (`Version.v3`, `enableStackFrameGaps = false`):
    - **Block 0 (`pc 0..3`, dominator):**
      * `pc 0`: `.fastWinLoad 0 .b8 1 10 (-32) 0` — loads `[r10 - 32]` (`r10` = `idFrame = 1`) into `r1`,
      * `pc 1`: `.alu64Reg .mov 2 10` — copies `r10` (`⟨idFrame, 0⟩`) into `r2`,
      * `pc 2`: `.alu64Imm .sub 2 16` — subtracts `16` (`!Version.v3.swapSubImm`), giving `r2 = ⟨idFrame, -16⟩`,
      * `pc 3`: `.jcc64Imm .eq 3 1 0` — branches to Block 2 (`pc 5`) or falls through to Block 1 (`pc 4`).
    - **Block 1 (`pc 4..5`, side branch `0 → 1 → 2`):**
      * `pc 4`: `.alu64Imm .add 1 5` — modifies `r1`, keeping `r2` and `r10` clean in `domCleanMask[2]` and `win0` live!
    - **Block 2 (`pc 5..9`, diamond join `idom[2] = 0`):**
      * `pc 5`: `.fastWinLoad 0 .b8 4 2 (-8) 0` — accesses `[r2 - 8] = [r10 - 24]`; `planElide` widens `pc 0` to
        `dKind = 1, dSpan = 16, dMin = -32` and elides `pc 5` across the diamond join to **`dKind = 2, dDelta = 8`**!
      * `pc 6`: `.alu64Reg .mov 0 1`, `pc 7`: `.alu64Reg .add 0 4`, `pc 8`: `.exit`. -/
def witnessProg : PackedIrProg :=
  let ops : List IrOpView := [
    .fastWinLoad 0 .b8 1 10 (-32) 0,
    .alu64Reg .mov 2 10,
    .alu64Imm .sub 2 16,
    .jcc64Imm .eq 3 1 0,
    .alu64Imm .add 1 5,
    .fastWinLoad 0 .b8 4 2 (-8) 0,
    .alu64Reg .mov 0 1,
    .alu64Reg .add 0 4,
    .exit
  ]
  { version  := .v3
    cfg      := .forVersion .v3
    entryPc  := 0
    numSlots := 9
    slots    := packWitnessSlots ops
    leaders  := (((BitSet.empty 9).set 0).set 4).set 5
    rawText  := zeroByteArray 72 }

set_option maxRecDepth 16384 in
private theorem witnessProg_strides : ∀ q ≤ 9, Backend.Reach.Strides witnessProg 0 q := by
  intro q hq
  induction q with
  | zero => exact .refl _
  | succ k ih =>
    have hprev := ih (by omega)
    have hst : (witnessProg.getSlot k).slotStride = 1 := by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hsn := hprev.snoc
    rwa [hst] at hsn

set_option maxRecDepth 16384 in
private theorem witnessProg_noCallReg : ¬ ∃ pc r, pc < witnessProg.numSlots ∧ witnessProg.getSlot pc = .callReg r := by
  rintro ⟨pc, r, hpc, hs⟩
  have h9 : pc < 9 := hpc
  have hc : (witnessProg.getSlot pc).isCall = true := by rw [hs]; rfl
  have : pc = 0 ∨ pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4 ∨ pc = 5 ∨ pc = 6 ∨ pc = 7 ∨ pc = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Bool.noConfusion ((rfl : false = (witnessProg.getSlot _).isCall).trans hc)

set_option maxRecDepth 16384 in
/-- `witnessProg` satisfies the full `TargetIrWf` backend contract, and so does `skewElidePass.run witnessProg`! -/
theorem witnessProg_targetIrWf :
    TargetIrWf witnessProg ∧ TargetIrWf (skewElidePass.run witnessProg) := by
  have hwf : TargetIrWf witnessProg := {
    slotsSize := rfl
    rawSize   := zeroByteArray_size 72
    entryLt   := by decide
    entryLead := rfl
    operands  := fun pc hpc => by
      have h9 : pc < 9 := hpc
      have : pc = 0 ∨ pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4 ∨ pc = 5 ∨ pc = 6 ∨ pc = 7 ∨ pc = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    tails     := fun pc hpc => by
      have hrt : (witnessProg.getSlot pc).readsTail = false := by
        have h9 : pc < 9 := hpc
        have : pc = 0 ∨ pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4 ∨ pc = 5 ∨ pc = 6 ∨ pc = 7 ∨ pc = 8 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      exact TailOk.of_not hrt
    fits      := fun pc hpc => by
      have h9 : pc < 9 := hpc
      have : pc = 0 ∨ pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4 ∨ pc = 5 ∨ pc = 6 ∨ pc = 7 ∨ pc = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    frames    := fun pc hpc => by
      have hfr : (witnessProg.getSlot pc).isFrameOp = false := by
        have h9 : pc < 9 := hpc
        have : pc = 0 ∨ pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4 ∨ pc = 5 ∨ pc = 6 ∨ pc = 7 ∨ pc = 8 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      exact FrameOpOk.of_not_frameOp hfr
    rawOps    := fun hx => absurd hx witnessProg_noCallReg
    text      := fun hx => absurd hx witnessProg_noCallReg
    heads     := fun _ => Backend.Reach.HeadsWf.of_edges (by decide)
      (fun _ => .refl _)
      (fun i hi _ => witnessProg_strides i (by show i ≤ 9; have : i < 9 := hi; omega))
      (fun _ i _ _ _ _ hi => witnessProg_strides i (by show i ≤ 9; have : i < 9 := hi; omega))
    slots_lt      := by decide
    noGaps        := rfl
    callDepth_pos := by decide
    callDepth_lt  := by decide
    frameSize_lt  := by decide
  }
  exact ⟨hwf, skewElidePass_targetIrWf witnessProg hwf⟩

/-- Hot witness `VmState`: 32-byte mapped stack `[0x200000000, 0x200000020)` with `40` at `[r10 - 32]`
    and `2` at `[r10 - 24]`, taking side branch `Block 0 → Block 1 → Block 2` (`r3 = 1`). -/
def witnessVmHot : VmState :=
  let stk := pushWitnessU64LE (pushWitnessU64LE (pushWitnessU64LE (pushWitnessU64LE ByteArray.empty 40) 2) 0) 0
  { regs   := #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0x200000020]
    pc     := 0
    cu     := 100
    frames := #[]
    mem    := { canonicalEmptyGuestMem .v3 with
                stack := { vaddr := 0x200000000, data := stk, writable := true } } }

/-- Gap-deopt witness `VmState`: ONLY 8 bytes mapped at `[0x200000000, 0x200000008)` (holding `40`
    for `[r10 - 32]`), followed immediately at `0x200000008` by an unmapped 10,240-byte gap so the
    widened 16-byte `dKind = 1` check at `pc = 0` misses cleanly and crosses via `stitchSkew` to
    `packedDeoptStep`, which executes `pc 0..4` (`r1` becomes `45`) and faults at `pc = 5`! -/
def witnessVmGap : VmState :=
  let stk := pushWitnessU64LE ByteArray.empty 40
  { regs   := #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0x200000020]
    pc     := 0
    cu     := 100
    frames := #[]
    mem    := { canonicalEmptyGuestMem .v3 with
                stack := { vaddr := 0x200000000, data := stk, writable := true } } }

set_option maxRecDepth 16384 in
/-- **Concrete Non-Vacuous Witness Theorem (`witness_skewElide_sound`):**
    1. `checkElide` accepts `planElideOf witnessProg` (`checkElide = true`),
    2. `pc = 0` emits `dKind = 1, dSpan = 16, dMin = -32` on `r10`, and `pc = 5` across `.alu64Imm .sub 2 16`
       and the diamond join (`0 → 1 → 2` and `0 → 2`) emits **`dKind = 2, dDelta = 8`** (eliding the check!),
    3. `skewElidePass.run witnessProg` rewrites slot `5` to `delta = 8` while preserving `TargetIrWf`,
    4. On `witnessVmHot`, `elideFastStep` completes purely on the fast path in 9 ticks without deopt (`r0 = 47`),
    5. On `witnessVmGap`, `elideFastStep` stops cleanly at `pc = 0` (`ObservePt`, `0` state corruption) on the
       unmapped gap, crosses via `elideHandover` / `stitchSkew` into `packedDeoptStep`, executes `pc 0..4`
       (`r1 = 45`), and halts with `.accessViolation` at `pc = 5` — matching `packedSemantics.runFuel`! -/
theorem witness_skewElide_sound :
    let plan := checkedElide witnessProg
    checkElide witnessProg (planElideOf witnessProg) = true ∧
    dKind (plan.at 0) = 1 ∧
    dSpan (plan.at 0) = 16 ∧
    dMin (plan.at 0) = -32 ∧
    dKind (plan.at 5) = 2 ∧
    dDelta (plan.at 5) = 8 ∧
    (skewElidePass.run witnessProg).getSlot 5 = .fastWinLoad 0 .b8 4 2 (-8) 8 ∧
    TargetIrWf (skewElidePass.run witnessProg) ∧
    (∃ sFin,
      iter (elideFastStep witnessProg plan) 9 (elideInit witnessProg witnessVmHot) = some sFin ∧
      sFin.halted = some .ok ∧
      sFin.vm.getReg 0 = 47) ∧
    elideFastStep witnessProg plan (elideInit witnessProg witnessVmGap) = none ∧
    (∃ vmFault,
      elideRunFuel witnessProg plan defaultSyscallHandler 20 witnessVmGap =
        .halt .accessViolation vmFault ∧
      packedSemantics.runFuel witnessProg defaultSyscallHandler 20 witnessVmGap =
        .halt .accessViolation vmFault ∧
      vmFault.pc = 5 ∧
      vmFault.getReg 1 = 45) := by
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          witnessProg_targetIrWf.2, ⟨_, rfl, rfl, rfl⟩, rfl,
          ⟨_, rfl,
           (elideRunFuel_eq_packedRunFuel witnessProg (checkedElide witnessProg)
             defaultSyscallHandler 20 witnessVmGap).symm,
           rfl, rfl⟩⟩

/-- A two-tick address computation. The first tick leaves work pending,
    and the observation extension finishes it with one more tick. -/
private def pendingProg : PackedIrProg :=
  { witnessProg with
    numSlots := 3
    leaders := (BitSet.empty 3).set 0
    slots := packWitnessSlots [.macroOp .leaImm64 2 2 2 0 1 0 0 7 0, .empty, .exit]
    rawText := zeroByteArray 24 }

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem pending_flush :
    let plan := planElideOf pendingProg
    checkElide pendingProg plan = true ∧
    ∃ s t, elideFastStep pendingProg plan (elideInit pendingProg witnessVmHot) = some s ∧
      s.pending.isSome = true ∧ iter (elideFastStep pendingProg plan) 1 s = some t ∧
      t.pending = none ∧ t.vm.pc = 2 ∧ t.vm.getReg 0 = 7 ∧ t.vm.cu = 98 := by
  dsimp only
  exact ⟨rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#trjitt_verify_axioms elideFast_observes_16
#trjitt_verify_axioms pending_flush

/-! ## 8. Axiom-Purity Gates (`[propext, Classical.choice, Quot.sound]` Only) -/

#trjitt_verify_axioms dH_lt_two
#trjitt_verify_axioms checkElide_emptyElidePlan
#trjitt_verify_axioms checkedElide_valid
#trjitt_verify_axioms runDeoptPhase_eq_runState
#trjitt_verify_axioms capMatchesFact_of_checkWindow
#trjitt_verify_axioms capMatchesFact_reanchor_winValid
#trjitt_verify_axioms certEntails_sound
#trjitt_verify_axioms checkedElide_sound
#trjitt_verify_axioms elideFastStep_none_isObserve
#trjitt_verify_axioms elideFastStep_sim
#trjitt_verify_axioms iter_elideFastStep_sim
#trjitt_verify_axioms elide_stitch_splitInterprets
#trjitt_verify_axioms elide_stitch_observesWithin
#trjitt_verify_axioms elide_stitch_boundedLive
#trjitt_verify_axioms certInv_of_isEntryRootCert
#trjitt_verify_axioms absInv_of_isEntryRootCert
#trjitt_verify_axioms isEntryRootCert_ignores_regs_size
#trjitt_verify_axioms elide_stitch_effect_conservation_sound
#trjitt_verify_axioms elideRunPhase_split
#trjitt_verify_axioms elideRunFuel_handover_accounts
#trjitt_verify_axioms elideRunFuel_eq_packedRunFuel
#trjitt_verify_axioms elide_runFuel_obsEq_sound
#trjitt_verify_axioms skewElidePass
#trjitt_verify_axioms skewElidePass_rel
#trjitt_verify_axioms skewElidePass_targetIrWf
#trjitt_verify_axioms skewElidePass_canonPlanWf
#trjitt_verify_axioms skewElide_target_sound
#trjitt_verify_axioms skewElide_x64_sound
#trjitt_verify_axioms skewElide_arm64_sound
#trjitt_verify_axioms witnessProg_targetIrWf
#trjitt_verify_axioms witness_skewElide_sound

end Trjitt.Ir.SkewElide
