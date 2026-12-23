-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindSynth
import Trjitt.Decompile.KindUndoText
import Trjitt.ElfReloc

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

/-- What is to be kept: the sizes of the stack and the heap, and runs to learn from. -/
structure KindJob where
  lims : Lims
  sysvars : SysvarTable
  runs : Array Launch

structure KeptKind (P : Loaded) (L : Lims) where
  synth : Synth P.prog L builtinSpec
  /-- Runs that ended well, and their instructions. -/
  runs : Nat
  steps : Nat

def keepKind (P : Loaded) (J : KindJob) : Except String (KeptKind P J.lims) :=
  let sys := solanaBuiltinSyscallHandler { vm := P.prog.cfg, sysvars := J.sysvars }
  let (seen, good) := J.runs.foldl (init := (Seen.new P.prog, 0)) fun (s, good) l =>
    let (s', out) := trace P.prog sys l.units.toNat (l.state P.prog J.lims P.ro P.roAt) s
    match out with
    | .halt .ok _ => (s', good + 1)
    | _ => (s, good)
  if good = 0 then .error "no run ends well without calling another program" else
  match synthesize P.prog J.lims builtinSpec seen true with
  | .ok k => .ok ⟨k, good, seen.steps⟩
  | .error e => match synthesize P.prog J.lims builtinSpec seen false with
    | .ok k => .ok ⟨k, good, seen.steps⟩
    | .error e' => .error s!"{e}; with one copy of every function: {e'}"

/-! ## As words -/

structure Rd where
  w : ByteArray
  i : Nat := 0

abbrev RdM := StateT Rd (Except String)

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
many further regions; the length of the input, its bytes; for a region its address, its length, whether it may be written, its bytes. -/
def rdJob : RdM KindJob := do
  unless (← rdWord) = 1 do throw "version of the job"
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
    runs := runs.push { input, r2, units, exts : Launch }
  return { lims := { stack, heap }, sysvars, runs }

def pushW (b : ByteArray) (v : UInt64) : ByteArray := (List.range 8).foldl (fun b i => b.push (v >>> (8 * i).toUInt64).toUInt8) b

/-- 1; the version of the code; where it leaves the result and the units, and the journal's start and number of pairs; how many runs it was made from, their
instructions, nodes, operations; the size of the code; the address and the size of the program's read-only data; the code; the data. -/
def KeptKind.words {P : Loaded} {L : Lims} (k : KeptKind P L) : ByteArray :=
  let ver : UInt64 := match k.synth.code.version with | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3
  let Y := k.synth.lay
  ([1, ver, Y.ret, Y.units, Y.jnl, Y.pairs.toUInt64, k.runs.toUInt64, k.steps.toUInt64, k.synth.nodes.toUInt64, k.synth.ops.toUInt64, k.synth.text.size.toUInt64, P.roAt, P.ro.size.toUInt64].foldl pushW .empty) ++ k.synth.text ++ P.ro

/-- `KeptKind.words`, or 0 and why there is none. -/
@[export trjitt_cabi_keep_kind]
def keepKindCAbi (elf job : ByteArray) : ByteArray :=
  let r : Except String ByteArray := do
    let P ← loadElf elf
    let (J, _) ← rdJob.run { w := job }
    return (← keepKind P J).words
  match r with
  | .ok b => b
  | .error e => pushW .empty 0 ++ e.toUTF8

/-- The program that takes the accounts back (`KindUndo.lean`). -/
@[export trjitt_cabi_undo_text]
def undoTextCAbi (_ : Unit) : ByteArray := undoText

end Trjitt.Decompile.Kind
