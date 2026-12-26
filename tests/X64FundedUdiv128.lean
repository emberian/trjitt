-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64FundedUdiv128
import Trjitt.Decompile.Udiv128Host
import Trjitt.ElfReloc

/-!
Exercise the raw matcher and compare the funded expression with both source runners.
Pass triples of ELF, direct call PC and target PC. Equal normalized keys share a number.

With no argument the matcher must refuse a function that only returns, and in each of
`corpus/mainnet/raydium_cpmm.so` and `corpus/mainnet/jupiter_v6.so` that is there, every division
the certifier finds is run from the first direct call of it.
-/
open Trjitt Sbpf Ir Backend Decompile.Summary Decompile.Udiv128 Backend.X64FundedUdiv128

private def vectors : List (UInt64 × UInt64 × UInt64) :=
  [(0,0,1), (3,0,3), (7,0,2), (1,1,2), (0,1,0x100000000),
   (0x5fffffffa8000000,1,0x3ffffffff), (0x60000003a7fffffe,1,0x3ffffffff),
   (0,0x3fffffffffffffff,0x4000000000000000),
   (0x1d340ab5c7a56bf1,0x88c3e85445d22fca,0xf6a1eb4f226cbbde),
   (0xffffffffffffffff,0xfffffffffffffffe,0xffffffffffffffff)]

private def check (p : VerifiedProgram) (src : PackedIrProg) (pc f : Nat) (s : Spec) : IO Unit := do
  let fx := compileEffects p f s.bound
  let mem := canonicalStackGuestMem p.version 16384
  let mut costs := #[]
  for (lo,hi,d) in vectors do
    let r := if s.regs then #[77,lo,hi,d,0,5,6,7,8,9,0x200001000]
             else #[77,0x200000fe0,lo,hi,d,0,6,7,8,9,0x200001000]
    let c : VmState := { regs := r, pc, cu := Int64.ofInt (s.bound + 1), frames := #[], mem }
    let e := enterCall p c f
    let t := returnedState p.cfg s fx e
    let n := debit s (regs e)
    costs := costs.push n
    unless fits s (regs e) && n ≤ s.bound do throw (IO.userError "guard")
    for actual in [Sbpf.runFuel p defaultSyscallHandler (n+1) c,
        packedSemantics.runFuel src defaultSyscallHandler (n+1) c] do
      let .halt .outOfCompute u := actual | throw (IO.userError "unexpected result")
      unless t.regs == u.regs && t.mem.stack.data == u.mem.stack.data &&
          t.cu == u.cu && t.pc == u.pc && t.pc == pc+1 && u.frames.isEmpty && t.frames.isEmpty do
        throw (IO.userError s!"return mismatch at {pc} ({hi}, {lo}, {d})")
  IO.println s!"body {costs}"

private def loadIr (file : String) : IO PackedIrProg := do
  let .ok l := ElfReloc.loadRelocatedElf (← IO.FS.readBinFile file) | throw (IO.userError s!"load {file}")
  let some ver := Version.ofFlags l.eFlags | throw (IO.userError s!"version {file}")
  let .ok ir := FastFrontend.verifyAndLiftPacked ver {textVaddr := l.textVaddr} l.text l.entryPc
    | throw (IO.userError s!"verify {file}")
  return ir

/-- The divisions the certifier finds in a program, each with the first direct call of it. -/
private def divisionCalls (ir : PackedIrProg) : List (Nat × Nat) :=
  match verifyProgramWithConfig ir.version ir.rawText ir.entryPc ir.cfg with
  | .error _ => []
  | .ok p =>
    (intrinsics p).filterMap fun (f, s) =>
      if s.kind = .div then
        ((List.range p.numSlots).find? fun pc => p.insns[pc]! == some (Insn.callImm f)).map fun pc => (pc, f)
      else none

/-- `mov64 r0, 0; exit`: nothing here divides. -/
private def returnsAtOnce : ByteArray := ⟨#[0xb7, 0, 0, 0, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]⟩

private def refuses : IO Unit := do
  let .ok ir := FastFrontend.verifyAndLiftPacked .v0 (AgaveConfig.forVersion .v0) returnsAtOnce 0
    | throw (IO.userError "the text of two instructions does not verify")
  unless (recognize ir 0).isNone && (recognize ir 1).isNone do
    throw (IO.userError "matched a function that only returns")
  IO.println "refused a function that only returns"

private def corpus : List String := ["corpus/mainnet/raydium_cpmm.so", "corpus/mainnet/jupiter_v6.so"]

def main (args : List String) : IO UInt32 := do
  let (keysOnly,files) := match args with
    | "--keys" :: fs => (true,fs)
    | fs => (false,fs)
  let mut jobs : Array (PackedIrProg × Nat × Nat) := #[]
  if files.isEmpty then
    refuses
    for file in corpus do
      if ← System.FilePath.pathExists ⟨file⟩ then
        let ir ← loadIr file
        let calls := divisionCalls ir
        if calls.isEmpty then throw (IO.userError s!"no certified division with a direct call in {file}")
        for (pc, f) in calls do
          IO.println s!"{file}: division at {f}, called at {pc}"
          jobs := jobs.push (ir, pc, f)
      else IO.println s!"absent: {file}"
    if jobs.isEmpty then
      IO.println "no corpus file (scripts/fetch_mainnet_corpus.py): only the refusal was tested"
      return 0
  else
    let v := files.toArray
    unless v.size % 3 == 0 do throw (IO.userError "expected ELF CALL TARGET triples")
    for j in [:v.size:3] do
      jobs := jobs.push (← loadIr v[j]!, v[j+1]!.toNat!, v[j+2]!.toNat!)
  let mut ids : Array ByteArray := #[]
  for (ir, pc, f) in jobs do
    let some (p,s) := recognize ir f | throw (IO.userError s!"rejected {f}")
    let some key := templateKey p ir.rawText f | throw (IO.userError s!"key {f}")
    unless ids.contains key do ids := ids.push key
    IO.println s!"matched {f} {s.bound} {ids.idxOf key} {key.size}"
    unless keysOnly do check p ir pc f s
  IO.println s!"{jobs.size} targets, {ids.size} templates"
  return 0
