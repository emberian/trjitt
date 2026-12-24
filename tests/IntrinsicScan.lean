-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Udiv128Host
import Trjitt.ElfReloc

/-!
Which 128-bit helpers the certifier finds in programs: `tests/run_lean.sh tests/IntrinsicScan.lean ELF...`.
With `--expect N` first, it fails unless `N` of the programs have a certified division.
-/
open Trjitt Sbpf Trjitt.Decompile.Udiv128

def load (elf : ByteArray) : Except String VerifiedProgram :=
  match Trjitt.ElfReloc.loadRelocatedElf elf with
  | .error e => .error e
  | .ok rel => match Version.ofFlags rel.eFlags with
    | none => .error "version"
    | some ver => match verifyProgramWithConfig ver rel.text rel.entryPc { textVaddr := rel.textVaddr } with
      | .error _ => .error "verifier"
      | .ok p => .ok p

def main (args : List String) : IO UInt32 := do
  let (want, files) := match args with
    | "--expect" :: n :: fs => (n.toNat?, fs)
    | fs => (none, fs)
  let mut found := 0
  for f in files do
    match load (← IO.FS.readBinFile f) with
    | .error e => IO.println s!"{f}: {e}"
    | .ok p =>
      let l := intrinsics p
      let zero := scanZero p l
      IO.println s!"{f}: {(targets p).length} functions called"
      for (pc, s) in l do
        IO.println s!"  pc {pc}: {((reprStr s.kind).splitOn ".").getLast!}, {if s.regs then "registers" else "memory"}, {s.depth} frames below, at most {s.bound} instructions{if zero.contains pc then ", zero divisor known" else ""}"
      if l.any (·.2.kind = .divmod) then found := found + 1
  IO.println s!"{found} of {files.length} programs have a certified division"
  return if want.all (· == found) then 0 else 1
