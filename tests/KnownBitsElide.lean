-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.KnownBitsElide
import Trjitt.Ir.OptPreset
import Trjitt.Ir.FastFrontend

/-! Check the exported pass after each preset on actual sBPF text. -/

open Trjitt.Sbpf Trjitt.Ir

private def observe (preset : OptPreset) (text : ByteArray) (want : IrOpView) : IO Unit := do
  let .ok ir := FastFrontend.verifyAndLiftPacked .v0 {} text 0
    | throw (IO.userError "invalid sBPF fixture")
  let before := preset.pass.run ir
  let after := (VerifiedPackedPass.compose preset.pass KnownBitsElide.knownBitsElide).run ir
  unless after.getSlot 1 == want do
    throw (IO.userError s!"{repr preset}: {repr (before.getSlot 1)} became {repr (after.getSlot 1)}, wanted {repr want}")
  unless after.numSlots == ir.numSlots && after.rawText == ir.rawText &&
      after.leaders.bytes == before.leaders.bytes do
    throw (IO.userError "slot count, raw text or leaders changed")

def main : IO Unit := do
  -- r1 = 0. Both paths terminate, with distinct r0 values.
  let head : Array UInt8 := #[0xb7,1,0,0,0,0,0,0]
  let tail : Array UInt8 := #[0xb7,0,0,0,2,0,0,0, 0x95,0,0,0,0,0,0,0,
                0xb7,0,0,0,3,0,0,0, 0x95,0,0,0,0,0,0,0]
  for preset in [OptPreset.quick, OptPreset.full] do
    observe preset (ByteArray.mk (head ++ #[0x15,1,2,0,0,0,0,0] ++ tail)) (.ja 2)
    observe preset (ByteArray.mk (head ++ #[0x55,1,2,0,0,0,0,0] ++ tail)) (.ja 0)
    observe preset (ByteArray.mk (head ++ #[0x15,2,2,0,0,0,0,0] ++ tail)) (.jcc64Imm .eq 2 2 0)
