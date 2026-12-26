-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindSynth
import Trjitt.Decompile.KindUndoText
import Trjitt.Decompile.KindDirty
import Trjitt.Decompile.KindInput
import Trjitt.ElfReloc
import Trjitt.LegacyRegistry

/-!
# From runs of a program to code that needs no check

`keepKind` runs a program as often as it is told, and has code synthesized for what the runs did (`KindSynth.lean`). The code comes with the proof of what it is
worth: `KindKept.lean` says it for the runtime's own system calls. `trjitt_cabi_keep_kind` is the C interface's `trjitt_kind_build`.
-/

namespace Trjitt.Decompile.Kind
open Sbpf SvmSyscalls

/-- A program as it is loaded. -/
structure Loaded where
  prog : VerifiedProgram
  ro : ByteArray
  roAt : UInt64

def loadElf (elf : ByteArray) : Except String Loaded := do
  let rel ← Trjitt.ElfReloc.loadRelocatedElf elf
  let some ver := Version.ofFlags rel.eFlags | throw "version"
  match verifyProgramWithConfig ver rel.text rel.entryPc { textVaddr := rel.textVaddr } with
  | .error _ => throw "verifier"
  | .ok prog => return { prog, ro := rel.rodata, roAt := rel.rodataVaddr }

def loadCodeWithRegistries (code ro : ByteArray) (entryPc : UInt64) (sbpfVer : UInt32)
    (textVaddr roAt : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (syscallKeys funcKeysAndPcs : ByteArray) : Except String Loaded := do
  let some ver := Version.ofFlags sbpfVer | throw "version"
  let resolved := Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code
  let cfg : AgaveConfig := {
    textVaddr
    maxCallDepth := maxCallDepth.toNat
    stackFrameSize := if stackFrameSize == 0 then 4096 else stackFrameSize.toNat
    enableStackFrameGaps := enableStackFrameGaps != 0 }
  match verifyProgramWithConfig ver resolved entryPc.toNat cfg with
  | .error _ => throw "verifier"
  | .ok prog => return { prog, ro, roAt }

/-- No region of the input or an account ends where another one starts (`Solid`): then the code may move bytes itself that a system call moved. The host keeps to that. -/
def Launch.gaps (l : Launch) : Bool :=
  let all := (0x400000000, l.input.size) :: l.exts.toList.map fun e => (e.vaddr.toNat, e.data.size)
  let ends : Std.HashSet Nat := all.foldl (fun s r => s.insert (r.1 + r.2)) {}
  all.all fun r => r.2 = 0 || !ends.contains r.1

/-- What is to be kept: the sizes of the stack and the heap, and runs to learn from. -/
structure KindJob where
  lims : Lims
  sysvars : SysvarTable
  runs : Array Launch
  /-- What calls into other programs may change. -/
  changes : Changes := everywhere

structure KeptKind (P : Loaded) (L : Lims) (W : Changes) where
  synth : Synth P.prog L (runtimeSpec W)
  /-- Runs that ended well, and their instructions. -/
  runs : Nat
  steps : Nat

/-- A kind, and what is known of its runs. -/
structure Kept (P : Loaded) (W : Changes) where
  lims : Lims
  kind : KeptKind P lims W

/-- What is known of a run: the program's read-only data, which is the same for ever, and of what the host promises that which some run read. -/
def KindJob.known (J : KindJob) (P : Loaded) (seen : Seen) : Lims := { J.lims with facts := (P.roAt.toNat, P.ro) :: J.lims.facts.flatMap seen.read }

private def successfulRuns (P : Loaded) (J : KindJob) : Seen × Nat :=
  J.runs.foldl (init := (Seen.new P.prog, 0)) fun (s, good) l =>
    -- a run goes on with the clock that it saw: with an older one, what was written since lies in its future
    let sys := solanaBuiltinSyscallHandler { vm := P.prog.cfg, sysvars := l.sysvars ++ J.sysvars }
    let (s', out) := trace P.prog sys l.units.toNat (l.state P.prog J.lims P.ro P.roAt) s l.calls
    match out with
    | .halt .ok _ => (s', good + 1)
    | _ => (s, good)

def keepSeen (P : Loaded) (J : KindJob) (seen : Seen) (good : Nat) : Except String (Kept P J.changes) :=
  if good = 0 then .error "no run ends well" else
  let L := J.known P seen
  match synthesize P.prog L (runtimeSpec J.changes) seen true with
  | .ok k => .ok ⟨L, k, good, seen.steps⟩
  | .error e => match synthesize P.prog L (runtimeSpec J.changes) seen false with
    | .ok k => .ok ⟨L, k, good, seen.steps⟩
    | .error e' => .error s!"{e}; with one copy of every function: {e'}"

def keepKind (P : Loaded) (J : KindJob) : Except String (Kept P J.changes) :=
  let (seen, good) := successfulRuns P J
  keepSeen P J seen good

/-! ## As words -/

structure Words where
  w : ByteArray
  i : Nat := 0

abbrev RdM := StateT Words (Except String)

def rdWord : RdM UInt64 := do
  let r ← get
  if 8 * r.i + 8 > r.w.size then throw "the job is too short"
  set { r with i := r.i + 1 }
  return readU64LE r.w (8 * r.i)

def rdBytes (n : Nat) : RdM ByteArray := do
  let r ← get
  if 8 * r.i + n > r.w.size then throw "the job is too short"
  set { r with i := r.i + (n + 7) / 8 }
  return r.w.extract (8 * r.i) (8 * r.i + n)

/-- 1; the sizes of the stack and the heap; how many sysvars and how many runs. A sysvar: its key, its length, its bytes. A run: `r2`, the units, how
many further regions; the length of the input, its bytes; for a region its address, its length, whether it may be written, its bytes. In version 2 then the number of calls into other programs, and
for each what it returned, the units that were left, the number of changed ranges, and for each of them its address, its length and its bytes; in version 3 then the program that its return data
is from, the length of that data and its bytes. In version 3 a run ends with the number of sysvars that it saw with other bytes than those above, each written as there. In version 3 behind all runs also the
number of facts, for each its address, its length and its bytes; and the number of ranges that calls into other programs may change, for each its address and its length. -/
def rdJob : RdM KindJob := do
  let version ← rdWord
  unless 1 ≤ version && version ≤ 3 do throw "version of the job"
  let stack := (← rdWord).toNat
  let heap := (← rdWord).toNat
  let nv := (← rdWord).toNat
  let nr := (← rdWord).toNat
  let mut sysvars := []
  for _ in List.range nv do
    let key ← rdBytes 32
    let n := (← rdWord).toNat
    sysvars := (key, ← rdBytes n) :: sysvars
  let mut runs := #[]
  for _ in List.range nr do
    let r2 ← rdWord
    let units ← rdWord
    let ne := (← rdWord).toNat
    let n := (← rdWord).toNat
    let input ← rdBytes n
    let mut exts := #[]
    for _ in List.range ne do
      let vaddr ← rdWord
      let len := (← rdWord).toNat
      let writable := (← rdWord) != 0
      exts := exts.push { vaddr, writable, data := ← rdBytes len : MemRegion }
    -- what the programs did that it called
    let mut calls := []
    if version ≥ 2 then
      for _ in List.range (← rdWord).toNat do
        let r0 ← rdWord
        let left ← rdWord
        let mut patches := []
        for _ in List.range (← rdWord).toNat do
          let a ← rdWord
          let n := (← rdWord).toNat
          patches := (a, ← rdBytes n) :: patches
        let program ← if version = 3 then rdBytes 32 else pure .empty
        let data ← if version = 3 then rdBytes (← rdWord).toNat else pure .empty
        calls := { r0, units := left, patches := patches.reverse, data, program : Callee } :: calls
    let mut saw := []
    if version = 3 then
      for _ in List.range (← rdWord).toNat do
        let key ← rdBytes 32
        let n := (← rdWord).toNat
        saw := (key, ← rdBytes n) :: saw
    runs := runs.push { input, r2, units, exts, calls := calls.reverse, sysvars := saw : Launch }
  let mut facts := []
  let mut changes := everywhere
  if version = 3 then
    for _ in List.range (← rdWord).toNat do
      let a ← rdWord
      let n := (← rdWord).toNat
      facts := (a.toNat, ← rdBytes n) :: facts
    changes := []
    for _ in List.range (← rdWord).toNat do
      let a ← rdWord
      changes := (a, (← rdWord).toNat) :: changes
  return { lims := { stack, heap, solid := runs.all (·.gaps) }, sysvars, runs, changes := changes.reverse }

def pushW (b : ByteArray) (v : UInt64) : ByteArray := (List.range 8).foldl (fun b i => b.push (v >>> (8 * i).toUInt64).toUInt8) b

/-- How far up the stack and the heap checked stores may go from the start, then the lines of the stack: 66 words. -/
def Dirty.words (d : Dirty) : List UInt64 := d.stack :: d.heap :: d.lines.toList

/-- 1; the version of the code; where it leaves the result and the units, and the journal's start and number of pairs; how many runs it was made from, their
instructions, nodes, operations; the size of the code; the address and the size of the program's read-only data; 1 if the host keeps a copy of the accounts, and 2 if no region may end where another starts;
what `r10` starts with; how many ranges of the stack are the code's own; `Dirty.words`; for each of the ranges its address and its length; the code; the data; how many facts the host has to compare, and for each its address, its length and its bytes. -/
private def imageWords (P : Loaded) (L : Lims) (Q : VerifiedProgram) (text : ByteArray) (Y : Lay) (runs steps nodes ops : Nat) : ByteArray :=
  let ver : UInt64 := match Q.version with | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3
  ([1, ver, Y.ret, Y.units, Y.jnl, Y.pairs.toUInt64, runs.toUInt64, steps.toUInt64, nodes.toUInt64, ops.toUInt64, text.size.toUInt64, P.roAt, P.ro.size.toUInt64,
    (if Y.free then 1 else 0) + (if L.solid then 2 else 0), Y.fp, Y.own.length.toUInt64] ++ (dirtyOf Q Y).words ++ Y.own.flatMap fun r => [r.1.toUInt64, (r.2 - r.1).toUInt64]).foldl pushW .empty ++ text ++ P.ro ++
    -- what the host compares; the program's own data is its own
    let facts := L.facts.filter fun f => f.1 != P.roAt.toNat
    facts.foldl (fun b f => pushW (pushW b f.1.toUInt64) f.2.size.toUInt64 ++ f.2) (pushW .empty facts.length.toUInt64)

def KeptKind.words {P : Loaded} {L : Lims} {W : Changes} (k : KeptKind P L W) : ByteArray :=
  imageWords P L k.synth.code k.synth.text k.synth.lay k.runs k.steps k.synth.nodes k.synth.ops

/-- A single unobserved successor, preferring the longest shared prefix.
    The successor can be the entry to a loop. A cut at a visited loop
    head would also stop every hot iteration. This is advice only.
    `synthesizeCut` checks the state even on the unseen edge. -/
private def forwardSite (P : VerifiedProgram) (seen : Seen) : Option (Nat × Seen) := Id.run do
  let root := chainKey []
  let mut best := none
  let mut last := 0
  for pc in [:P.numSlots] do
    let side := seen.sides.getD (pc, root) 0
    if side == 0 then continue
    match P.insns[pc]! with
    | some (.jcc64Imm _ _ off _) | some (.jcc64Reg _ _ _ off)
    | some (.jcc32Imm _ _ off _) | some (.jcc32Reg _ _ _ off) =>
      let taken := jumpTargetPc pc off
      let dst := if side == 2 then pc + 1 else taken
      if (side == 2 || side == 4) && dst != P.entryPc && dst < P.numSlots && seen.count[dst]! == 0 && seen.last[pc]! > last then
        best := some (pc, dst)
        last := seen.last[pc]!
    | _ => pure ()
  if let some (pc, dst) := best then
    return some (dst, { seen with sides := seen.sides.insert (pc, root) 6 })
  return none

private def forwardWords (P : Loaded) (J : KindJob) : Except String (ByteArray × ByteArray) := do
  let (seen, good) := successfulRuns P J
  if let some (pc, advice) := forwardSite P.prog seen then
    let cut : HandoverCut := ⟨pc, (seen.deep / 4096 + 1) * 4096, []⟩
    let L := { J.known P seen with cut := some cut }
    if let .ok k := synthesizeCut P.prog L cut (runtimeSpec J.changes) advice then
      if !k.lay.free then
        let info := pushW (pushW .empty pc.toUInt64) (cut.hoBase - 0x200000000)
        return (info, imageWords P L k.code k.text k.lay good seen.steps k.nodes k.ops)
  return (.empty, (← keepSeen P J seen good).kind.words)

@[export trjitt_cabi_keep_forward_code]
def keepForwardCodeCAbi (code ro : ByteArray) (entryPc : UInt64) (sbpfVer : UInt32)
    (textVaddr roAt : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (syscallKeys funcKeysAndPcs job : ByteArray) : ByteArray × ByteArray :=
  let r := do
    let P ← loadCodeWithRegistries code ro entryPc sbpfVer textVaddr roAt
      maxCallDepth stackFrameSize enableStackFrameGaps syscallKeys funcKeysAndPcs
    let (J, _) ← rdJob.run { w := job }
    forwardWords P J
  match r with
  | .ok pair => pair
  | .error e => (.empty, pushW .empty 0 ++ e.toUTF8)

/-- `KeptKind.words`, or 0 and why there is none. -/
@[export trjitt_cabi_keep_kind]
def keepKindCAbi (elf job : ByteArray) : ByteArray :=
  let r : Except String ByteArray := do
    let P ← loadElf elf
    let (J, _) ← rdJob.run { w := job }
    return (← keepKind P J).kind.words
  match r with
  | .ok b => b
  | .error e => pushW .empty 0 ++ e.toUTF8

/-- Registry-aware `keepKind` from relocated `(code, rodata)` + v0..v2 dual registries without requiring an ELF wrapper. -/
@[export trjitt_cabi_keep_kind_code]
def keepKindCodeCAbi (code ro : ByteArray) (entryPc : UInt64) (sbpfVer : UInt32)
    (textVaddr roAt : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (syscallKeys funcKeysAndPcs job : ByteArray) : ByteArray :=
  let r : Except String ByteArray := do
    let P ← loadCodeWithRegistries code ro entryPc sbpfVer textVaddr roAt
      maxCallDepth stackFrameSize enableStackFrameGaps syscallKeys funcKeysAndPcs
    let (J, _) ← rdJob.run { w := job }
    return (← keepKind P J).kind.words
  match r with
  | .ok b => b
  | .error e => pushW .empty 0 ++ e.toUTF8

/-- The program that takes the accounts back (`KindUndo.lean`). -/
@[export trjitt_cabi_undo_text]
def undoTextCAbi (_ : Unit) : ByteArray := undoText

/-- `Dirty.words` for a text that nobody synthesized: `tests/kind_memory.c` makes up its own. `lay`: `Lay.fp`, `units`, `ret`, `jnl`, `pairs`, and a range of the code's own words. -/
@[export trjitt_kind_dirty_of]
def dirtyCAbi (text lay : ByteArray) : ByteArray :=
  let w := fun i => readU64LE lay (8 * i)
  match verifyProgramWithConfig .v0 text 0 (codeConfig .v0) with
  | .error _ => .empty
  | .ok Q => (dirtyOf Q { fp := w 0, units := w 1, ret := w 2, jnl := w 3, pairs := (w 4).toNat, own := [((w 5).toNat, (w 6).toNat)] }).words.foldl pushW .empty

end Trjitt.Decompile.Kind
