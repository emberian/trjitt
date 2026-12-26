-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64MemSym

/-! Writes the words of the ARM64 memory routine, without and with a fixed frame, for `tests/arm64_image_mem.c`:
`lake env lean --run tests/Arm64ImageMem.lean out0.bin out1.bin`. -/

open Trjitt.Backend.Arm64MemRoutine

def bytes (ws : List (BitVec 32)) : ByteArray :=
  ws.foldl (fun b w => (List.range 4).foldl (fun b i => b.push (w.toNat >>> (8 * i)).toUInt8) b) ByteArray.empty

def main (args : List String) : IO Unit := do
  let [plain, fixed] := args | throw (.userError "two output files")
  IO.FS.writeBinFile plain (bytes (memWords .v3 false))
  IO.FS.writeBinFile fixed (bytes (memWords .v2 true))
