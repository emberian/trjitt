-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64FundedUdiv128
import Trjitt.ElfReloc

/-!
Exercise the raw matcher and compare the funded expression with both source runners.
Pass triples of ELF, direct call PC and target PC. Equal normalized keys share a number.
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

def main (args : List String) : IO Unit := do
  let (keysOnly,files) := match args with
    | "--keys" :: fs => (true,fs)
    | fs => (false,fs)
  let mut ids : Array ByteArray := #[]
  let v := files.toArray
  unless v.size > 0 && v.size % 3 == 0 do throw (IO.userError "expected ELF CALL TARGET triples")
  for j in [:v.size:3] do
    let pc := v[j+1]!.toNat!
    let f := v[j+2]!.toNat!
    let .ok l := ElfReloc.loadRelocatedElf (← IO.FS.readBinFile v[j]!) | throw (IO.userError "load")
    let some ver := Version.ofFlags l.eFlags | throw (IO.userError "version")
    let .ok ir := FastFrontend.verifyAndLiftPacked ver {textVaddr := l.textVaddr} l.text l.entryPc
      | throw (IO.userError "verify")
    let some (p,s) := recognize ir f | throw (IO.userError s!"rejected {f}")
    let some key := templateKey p ir.rawText f | throw (IO.userError s!"key {f}")
    unless ids.contains key do ids := ids.push key
    IO.println s!"matched {f} {s.bound} {ids.idxOf key} {key.size}"
    unless keysOnly do check p ir pc f s
  IO.println s!"{v.size / 3} targets, {ids.size} templates"
