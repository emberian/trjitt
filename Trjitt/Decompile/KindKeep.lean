-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindBuild
import Trjitt.Decompile.KindLower
import Trjitt.Decompile.KindUndoText
import Trjitt.ElfReloc

/-!
# From runs of a program to code that is checked

`keepKind` makes a merged graph of some runs, writes its code, and has both checked. It gives nothing that `certifyKind` and `codeOk` did not accept;
`KindKept.lean` says what that is worth. `trjitt_cabi_keep_kind` is the C interface's `trjitt_kind_build`.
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

structure KeptKind where
  cert : KCert
  text : ByteArray
  code : VerifiedProgram
  notes : Notes
  /-- Runs that ended well, their instructions, the graph's nodes and operations. -/
  runs : Nat
  steps : Nat
  nodes : Nat
  ops : Nat

/-- A certificate, its code and the notes, if they are accepted. -/
def acceptKind (P : VerifiedProgram) (L : Lims) (cert : KCert) (text : ByteArray) (notes : Notes) : Except String VerifiedProgram :=
  match verifyProgramWithConfig P.version text 0 (.forVersion P.version) with
  | .error e => .error s!"verifier: {repr e}"
  | .ok Q =>
    if certifyKind P L builtinSpec cert = true then
      if codeOk Q L builtinSpec P.version cert.graph notes = true ∧ text.size / 8 < 2 ^ 23 then .ok Q else .error "the code is not the graph"
    else .error "the graph is not certified"

/-- One graph of what was seen. `apart`: with a copy of a function for every chain of calls that leads to it. -/
def tryKind (P : Loaded) (J : KindJob) (seen : Seen) (good : Nat) (apart : Bool) : Except String KeptKind :=
  let B := build P.prog J.lims builtinSpec seen apart 40 [] 0
  if B.ops > 20000 then .error "too large" else
  match lowerKind J.lims builtinSpec B.cert B.roams with
  | .error e => .error e
  | .ok (text, notes, graph) =>
    let cert := { B.cert with graph }
    match acceptKind P.prog J.lims cert text notes with
    | .error e => .error e
    | .ok code => .ok { cert, text, code, notes, runs := good, steps := seen.steps, nodes := B.nodes, ops := B.ops }

def keepKind (P : Loaded) (J : KindJob) : Except String KeptKind :=
  let sys := solanaBuiltinSyscallHandler { vm := P.prog.cfg, sysvars := J.sysvars }
  let (seen, good) := J.runs.foldl (init := (Seen.new P.prog, 0)) fun (s, good) l =>
    let (s', out) := trace P.prog sys l.units.toNat (l.state P.prog J.lims P.ro P.roAt) s
    match out with
    | .halt .ok _ => (s', good + 1)
    | _ => (s, good)
  if good = 0 then .error "no run ends well without calling another program" else
  match tryKind P J seen good true with
  | .ok k => .ok k
  | .error e => match tryKind P J seen good false with
    | .ok k => .ok k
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
def KeptKind.words (P : Loaded) (k : KeptKind) : ByteArray :=
  let ver : UInt64 := match k.code.version with | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3
  let Y := k.notes.lay
  ([1, ver, Y.ret, Y.units, Y.jnl, Y.pairs.toUInt64, k.runs.toUInt64, k.steps.toUInt64, k.nodes.toUInt64, k.ops.toUInt64, k.text.size.toUInt64, P.roAt, P.ro.size.toUInt64].foldl pushW .empty) ++ k.text ++ P.ro

/-- `KeptKind.words`, or 0 and why there is none. -/
@[export trjitt_cabi_keep_kind]
def keepKindCAbi (elf job : ByteArray) : ByteArray :=
  let r : Except String (Loaded × KeptKind) := do
    let P ← loadElf elf
    let (J, _) ← rdJob.run { w := job }
    return (P, ← keepKind P J)
  match r with
  | .ok (P, k) => k.words P
  | .error e => pushW .empty 0 ++ e.toUTF8

/-- The program that takes the accounts back (`KindUndo.lean`). -/
@[export trjitt_cabi_undo_text]
def undoTextCAbi (_ : Unit) : ByteArray := undoText

end Trjitt.Decompile.Kind
