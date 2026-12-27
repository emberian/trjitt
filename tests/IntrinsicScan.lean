-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Udiv128Host
import Trjitt.ElfReloc

/-!
Which 128-bit helpers the certifier finds in programs: `tests/run_lean.sh tests/IntrinsicScan.lean ELF...`.
With `--expect N` first, it fails unless `N` of the programs have a certified division.
Add `--funded` before the filenames to exercise the VM on a divmod certified for both divisor cases.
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

private def fundedCases (p : VerifiedProgram) : IO Unit := do
  let listed := scan p
  let zero := scanZero p listed
  let some (f, s) := listed.find? (fun x => x.2.kind == .divmod && zero.contains x.1)
    | throw (IO.userError "no divmod with zero certificate")
  unless !s.regs && s.depth == 1 && s.bound ≤ 1000000 && !p.cfg.enableStackFrameGaps &&
      (bump p).toNat == 4096 && 2 < p.cfg.maxCallDepth && certZero p listed f s do
    throw (IO.userError "unexpected divmod calling convention")
  for (a, b) in ([(7, 3), (7, 0), (0, 0)] : List (UInt64 × UInt64)) do
    let entry := DivisionExample.input f a b
    let cost := s.steps (regs entry)
    let mut st := entry
    let mut finished := false
    for i in [:s.bound] do
      match stepInsn p defaultSyscallHandler st with
      | .halt c _ =>
        unless a == 7 && b == 0 && c == .divByZeroOrOverflow do
          throw (IO.userError s!"unexpected halt at {st.pc}")
        finished := true
      | .cont t =>
        st := t
        if t.frames.isEmpty then
          let words := [0, 8, 16, 24].map (readU64LE t.mem.stack.data)
          let want : List UInt64 := if b == 0 then [1, 0, 0, 0] else [2, 0, 1, 0]
          unless (a == 0 || b != 0) && words == want && (b == 0 || cost == i + 1) &&
              t.cu == entry.cu - Int64.ofInt (i + 1) do
            throw (IO.userError s!"wrong result or cost at {st.pc}")
          finished := true
      if finished then
        IO.println s!"  divmod {f} on {a}/{b} checked in {i + 1} instructions"
        break
    unless finished do throw (IO.userError "divmod exceeded certified bound")

def main (args : List String) : IO UInt32 := do
  let (want, files) := match args with
    | "--expect" :: n :: fs => (n.toNat?, fs)
    | fs => (none, fs)
  let (funded, files) := match files with
    | "--funded" :: fs => (true, fs)
    | fs => (false, fs)
  let mut found := 0
  for f in files do
    match load (← IO.FS.readBinFile f) with
    | .error e => IO.println s!"{f}: {e}"
    | .ok p =>
      if funded then fundedCases p
      let l := intrinsics p
      let zero := scanZero p l
      IO.println s!"{f}: {(targets p).length} functions called"
      for (pc, s) in l do
        IO.println s!"  pc {pc}: {((reprStr s.kind).splitOn ".").getLast!}, {if s.regs then "registers" else "memory"}, {s.depth} frames below, at most {s.bound} instructions{if zero.contains pc then ", zero divisor known" else ""}"
      if l.any (·.2.kind = .divmod) then found := found + 1
  IO.println s!"{found} of {files.length} programs have a certified division"
  return if want.all (· == found) then 0 else 1
