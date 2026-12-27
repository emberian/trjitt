-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Frontend.MultiTargetRuns
import Trjitt.Backend.Arm64IsaAuditSound

/-!
# Matched inputs, emitted bytes, and dynamic machine steps

Run with tests/run_lean.sh tests/MultiTargetCompiler.lean. An optional directory
receives RV64 byte images and complete register traces for rv64_multitarget.py.
Count from the ABI entry up to the first return. There are no guest syscalls.
One private RV64 ECALL counts as one machine step, excluding host internals.
-/

set_option autoImplicit false

namespace Trjitt.MultiTargetCompiler
open Sbpf Ir Backend StructuredImp StructuredImp.Nested
open VerifiedFrontend (Cpu Pipeline)
open Arm64ProgramSim (callState codeAt ctxAt frameBase)

/-- The false edge here falls off the program. An explicit ja 0 would
jump out of range. The pass must preserve the final conditional. -/
private def lastBranch : PackedIrProg :=
  let p : PackedIrProg := {
    version := .v0, entryPc := 0, numSlots := 2, leaders := (BitSet.empty 2).set 0,
    slots := zeroByteArray 32, rawText := zeroByteArray 16 }
  (p.setSlot 0 (.alu64Imm .mov 1 0)).setSlot 1 (.jcc64Imm .ne 1 (-2) 0)

example : (KnownBitsElide.knownBitsElide.run lastBranch).getSlot 1 =
    .jcc64Imm .ne 1 (-2) 0 := by decide +kernel

open Rv64.Loop in
set_option maxRecDepth 32000 in
/-- Both exported presets return on an input which takes a back edge.
The verified guest stops successfully, eliminating the fuel escape. -/
theorem rv64_preset_returns (o : OptPreset) :
    let ir := Rv64.Loop.source.ir o
    ∃ k t, 1 ≤ k ∧ StepN (Rv64.machine (Rv64.runtime ir defaultSyscallHandler)) k
      (Rv64.start (Rv64.compile ir) initial) t ∧ Rv64.atCleanReturn t ∧
      Rv64.readExitCode t = 0 ∧ Rv64.readRemCu t = 5 ∧
      Rv64.readHaltPc t = 2 ∧ Rv64.readRetR0 t = 2 := by
  have fit : (Rv64.emit (Rv64.Loop.source.ir o)).size ≠ 0 := by
    cases o
    · change (Rv64.emit Rv64.Loop.ir).size ≠ 0; rw [shape.2.2.2.2]; decide
    · decide +kernel
  have g := guest
  unfold guestOK at g
  cases h : Sbpf.runFuel prog defaultSyscallHandler 5 initial with
  | cont v => rw [h] at g; cases g
  | halt c v =>
    rw [h] at g
    cases c <;> try contradiction
    simp only [Bool.and_eq_true,beq_iff_eq] at g
    obtain ⟨⟨pc,cu⟩,ret⟩ := g
    have entry : Rv64.Loop.source.Starts initial := ⟨by show 11 ≤ initial.regs.size; decide +kernel,by decide +kernel,rfl⟩
    rcases ExportsProved.image_rv64_ends Rv64.Loop.source o fit defaultSyscallHandler_targetWf
        entry h with ⟨k,t,hk,steps,clean,reads,_⟩ | ⟨bad,_⟩
    · exact ⟨k,t,hk,steps,clean,reads.exit (by decide),reads.cu.trans cu,
        (reads.haltPc (by decide)).trans (congrArg Nat.toUInt64 pc),(reads.r0 rfl).trans ret⟩
    · contradiction

#trjitt_verify_axioms rv64_preset_returns

private def budget := 20000

structure Stats where
  steps : Nat
  status : UInt32
  r0 : UInt64
  cu : Int64
  pc : UInt64
  ecalls : Nat := 0
  deriving Repr

private def x64 (art : CompiledArtifact) : IO Stats := do
  let a := X64Target.arch
  let abi := X64EntryLive.callAbi layout.maxCallDepth
  let mut m := X64Adequacy.abiEntry abi art.code 0 (input.vm 0)
  let mut cursor := 0
  for k in [:budget] do
    if m.cpu.rip == abi.retAddr then
      return ⟨k, X64Adequacy.readExitCode abi m, X64Adequacy.readRetR0 abi m,
        X64Adequacy.readRemCu abi m, X64Adequacy.readHaltPc abi m, 0⟩
    match (ZellicX86.step a.profile m).runStream a.oracle cursor with
    | (.running t none, pos) => m := t; cursor := pos
    | _ => throw (IO.userError s!"Zellic stopped or produced an event at {m.cpu.rip.toNat}, step {k}")
  throw (IO.userError "x64 step limit")

private def arm (art : CompiledArtifact) : IO Stats := do
  let d := 2^31 - 1
  let site : Arm64AdequacyBundle.Arm64Site := ⟨codeAt, ctxAt, frameBase d, 0⟩
  let mut m := callState d art.code 0 (input.vm 0)
  for k in [:budget] do
    if r .ERR m ≠ .None then throw (IO.userError s!"LNSym error at step {k}, pc {(r .PC m).toNat}")
    if r .PC m == site.ra then
      unless r (.GPR 31#5) m == site.fb + 192#64 do throw (IO.userError "ARM SP not restored")
      let t : Arm64AdequacyBundle.ArmHostedState := (m, .of (input.vm 0))
      return ⟨k, Arm64AdequacyBundle.readExitCode site t, Arm64AdequacyBundle.readRetR0 site t,
        Arm64AdequacyBundle.readRemCu site t, Arm64AdequacyBundle.readHaltPc site t, 0⟩
    match Arm64IsaAuditSound.branch? m with
    | some t => m := t
    | none => m := Arm64ExtStepper.stepi_arm64_ext m
  throw (IO.userError "ARM step limit")

private def bank (m : Rv64.Machine) : String :=
  let regs := (List.range 32).map fun j => toString (m.read (BitVec.ofNat 5 j))
  String.intercalate " " (regs ++ [toString m.pc])

private def rv (ir : PackedIrProg) (art : CompiledArtifact)
    (out : Option IO.FS.Handle) : IO Stats := do
  let env := Rv64.env ir.cfg defaultSyscallHandler (Rv64.links art)
  let mut m := Rv64.start art (input.vm 0)
  let mut calls := 0
  for k in [:budget] do
    if let some file := out then file.putStrLn (bank m)
    if m.pc == Rv64.addr Rv64.returnWord then
      unless m.read 1 == m.pc && m.read 10 == Rv64.contextAddr && m.host.stack.isEmpty do
        throw (IO.userError "RV64 unclean return")
      let .halt .ok v := packedSemantics.runFuel ir defaultSyscallHandler 128 (input.vm 0)
        | throw (IO.userError "missing packed reference")
      unless m.host.vm.regs == v.regs && m.host.vm.mem.stack.data == v.mem.stack.data &&
          m.host.vm.frames.isEmpty && m.host.vm.returnData == v.returnData do
        throw (IO.userError "RV64 final guest context disagrees with packed execution")
      return ⟨k, Rv64.readExitCode m, Rv64.readRetR0 m, Rv64.readRemCu m, Rv64.readHaltPc m, calls⟩
    if Rv64.fetch m.mem m.pc == Rv64.encodeRv64 .ecall then calls := calls + 1
    let some t := Rv64.stepRv64 (Rv64.oracle env) m
      | throw (IO.userError s!"RV64 fault at {m.pc}, step {k}")
    m := t
  throw (IO.userError "RV64 step limit")

private def edits (p q : PackedIrProg) : Nat :=
  ((List.range p.numSlots).filter fun i => p.getSlot i != q.getSlot i).length

private def row {P S Fuel Err : Type} (f : VerifiedFrontend P S Fuel Err) (src : P)
    (label : String) (out : Option System.FilePath) : IO Unit := do
  let .stop .ok ref := eval source (handler defaultSyscallHandler) 64 input
    | throw (IO.userError "StructuredImp did not return")
  let .ok p := f.lower src | throw (IO.userError s!"{label} did not lower")
  let a := OptPreset.full.pass.run p
  let b := GeneralMiddleend.knownBitsElidePass.run a
  let c := LoopLicm.loopLicmPass.run b
  let d := cfgGvnConstPropPass.run c
  IO.println s!"# {label} changed slots full={edits p a} knownBits={edits a b} licm={edits b c} gvn={edits c d}"
  if label == "imp" then
    unless edits p a > 0 && edits a b > 0 && edits b c > 0 && edits c d > 0 do
      throw (IO.userError "a middleend stage no longer fires on the nested kernel")
  let bits := Pipeline.full.append GeneralMiddleend.knownBitsElidePass GeneralMiddleend.bits_wf
  let licm := bits.append LoopLicm.loopLicmPass GeneralMiddleend.licm_wf
  for (mode, o, expected) in ([("raw", .identity, p), ("quick", .quick, OptPreset.quick.pass.run p),
      ("full", .full, a), ("bits", bits, b), ("licm", licm, c), ("general", .general, d)] :
      List (String × Pipeline × PackedIrProg)) do
    let ir := o.pass.run p
    unless ir.slots == expected.slots && ir.leaders.bytes == expected.leaders.bytes do
      throw (IO.userError s!"{label}/{mode} pipeline disagrees with individual passes")
    let .halt .ok vm := packedSemantics.runFuel ir defaultSyscallHandler 128 (input.vm 0)
      | throw (IO.userError "packed execution failed")
    unless vm.getReg 0 == ref.read 0 && vm.cu == ref.cu && vm.pc == 26 &&
        vm.mem.stack.data == ref.mem.stack.data do
      throw (IO.userError s!"{label} {mode} packed result changed")
    for cpu in [Cpu.x64, .arm64, .rv64] do
      let .ok art := f.compileTo cpu o 1 #[] src | throw (IO.userError "frontend error")
      unless art.code.size > 0 do throw (IO.userError "empty image")
      let stats ← match cpu with
        | .x64 => x64 art
        | .arm64 => arm art
        | .rv64 => do
          unless art.code == Rv64.emit ir do throw (IO.userError "RV64 image check failed")
          if let some dir := out then
            IO.FS.writeBinFile (dir / s!"{label}-{mode}.bin") art.code
            IO.FS.withFile (dir / s!"{label}-{mode}.trace") .write fun file => rv ir art (some file)
          else rv ir art none
      let name := match cpu with | .x64 => "x86-64" | .arm64 => "ARMv8-A" | .rv64 => "RV64IM"
      unless stats.steps > 0 && stats.status == ExitCode.ok.toUInt32 && stats.r0 == vm.getReg 0 &&
          stats.cu == vm.cu && stats.pc == vm.pc.toUInt64 do
        throw (IO.userError s!"{label}/{mode}/{name}: {repr stats}")
      IO.println s!"{label},{mode},{name},{art.code.size},{stats.steps},{stats.ecalls},{stats.r0},{stats.cu},{stats.pc}"

def run (out : Option System.FilePath) : IO Unit := do
  let .stop .ok t := eval source (handler defaultSyscallHandler) 64 input
    | throw (IO.userError "StructuredImp did not return")
  let .halt .ok vm := Sbpf.runFuel sbpf.prog defaultSyscallHandler 128 (input.vm 0)
    | throw (IO.userError "sBPF did not return")
  unless t.read 0 == 38 && t.cu == 18 && t.regs == vm.regs && t.cu == vm.cu &&
      t.mem.stack.data == vm.mem.stack.data do throw (IO.userError "source mismatch")
  IO.println "source,pipeline,cpu,bytes,steps,ecalls,r0,cu,halt_pc"
  row compiler source "imp" out
  row sbpfFrontend sbpf "sbpf" out
end Trjitt.MultiTargetCompiler

def main (args : List String) : IO Unit := do
  match args with
  | [] => Trjitt.MultiTargetCompiler.run none
  | [dir] => Trjitt.MultiTargetCompiler.run (some dir)
  | _ => throw (IO.userError "expected at most one output directory")
