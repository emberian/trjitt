-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FastFrontend
import Trjitt.LegacyRegistry
import Trjitt.ElfReloc

/-!
Where the compiler starts blocks, for `tests/block_profile_icache.c`: `lean --run tests/BlockLeaders.lean OUT [ELF...]`.
Small programs around every opcode in every version, with a function registry and without, and the given programs. The byte swaps
take 16, 32 or 64 as their immediate and are refused with any other; every other opcode is given 2. Each that the
frontend accepts is written as 32-bit words: version, entry, functions, slots, (key, slot) of each function, text, one bit a slot.
-/
open Trjitt Sbpf Trjitt.Ir.FastFrontend

def word (b : ByteArray) (w : UInt32) : ByteArray :=
  b.push w.toUInt8 |>.push (w >>> 8).toUInt8 |>.push (w >>> 16).toUInt8 |>.push (w >>> 24).toUInt8

/-- The program in the file's form, or nothing when the frontend refuses it. -/
def record (out : ByteArray) (ver : UInt32) (funcs : List (UInt32 × UInt32)) (text : ByteArray) (entry : Nat) (vaddr : UInt64) : Option ByteArray := do
  let v ← Version.ofFlags ver
  let registry := funcs.foldl (fun b (k, pc) => word (word b k) pc) .empty
  let p ← (verifyRawToPackedExact v { textVaddr := vaddr }
    (if funcs.isEmpty then text else LegacyRegistry.resolveLegacyCalls v .empty registry text) entry).toOption
  let mut b := word (word (word (word out ver) entry.toUInt32) funcs.length.toUInt32) p.numSlots.toUInt32 ++ registry ++ text
  for i in [0:(p.numSlots + 31) / 32] do
    let mut w : UInt32 := 0
    for j in [0:32] do
      if 32 * i + j < p.numSlots && p.leaders.test (32 * i + j) then w := w ||| (1 <<< j.toUInt32)
    b := word b w
  return b

def insn (op regs : UInt8) (off : UInt16) (imm : UInt32) : List UInt8 :=
  [op, regs, off.toUInt8, (off >>> 8).toUInt8, imm.toUInt8, (imm >>> 8).toUInt8, (imm >>> 16).toUInt8, (imm >>> 24).toUInt8]

def main (args : List String) : IO UInt32 := do
  let out :: elfs := args | return 2
  let mut b := ByteArray.empty
  let mut n := 0
  let nop := insn 0xb7 0 0 0
  for ver in ([0, 1, 2, 3] : List UInt32) do
    for op in [0:256] do
      for regs in ([0x00, 0x10, 0x01] : List UInt8) do
        for off in ([0, 2] : List UInt16) do
          for funcs in ([[], [(2, 5), (0x71e3cf81, 0)]] : List (List (UInt32 × UInt32))) do
            for imm in (if op = 0xd4 || op = 0xdc then [16, 32, 64] else [2] : List UInt32) do
             let text := nop ++ insn op.toUInt8 regs off imm ++ (if op = 0x18 then insn 0 0 0 0 else nop) ++ nop ++ nop ++ nop ++ nop ++ insn (if ver = 3 then 0x9d else 0x95) 0 0 0
             for last in [text, text.take 56 ++ insn 0x95 0 0 0] do
               if let some b' := record b ver funcs ⟨last.toArray⟩ 0 0x100000000 then b := b'; n := n + 1; break
  IO.println s!"{n} small programs"
  for f in elfs do
    match Trjitt.ElfReloc.loadRelocatedElf (← IO.FS.readBinFile f) with
    | .error e => IO.eprintln s!"{f}: {e}"; return 1
    | .ok rel => match record b rel.eFlags [] rel.text rel.entryPc rel.textVaddr with
      | some b' => b := b'; IO.println s!"{f}: version {rel.eFlags}, {rel.text.size / 8} slots"
      | none => IO.eprintln s!"{f}: refused"; return 1
  IO.FS.writeBinFile out b
  return if n < 500 then 1 else 0
