-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.TextImage
import Trjitt.Backend.TargetBytesProofs

/-! Images for the meter cases of tests/skew_image.py: the lifted text without the optimizer,
where a block's debit includes the instructions behind a load. -/
open Trjitt.Backend

def texts : List (String × ByteArray) :=
  let data : ByteArray := ⟨#[0x79, 0x20, 0, 0, 0, 0, 0, 0]⟩      -- r0 := account data
  let header : ByteArray := ⟨#[0x79, 0x13, 0, 0, 0, 0, 0, 0]⟩    -- r3 := header
  let exit : ByteArray := ⟨#[0x95, 0, 0, 0, 0, 0, 0, 0]⟩
  [("data", data ++ exit), ("data-header", data ++ header ++ exit), ("header-data", header ++ data ++ exit)]

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (.userError "expected output directory")
  for (target, arch) in [("arm64", (1 : UInt32)), ("x64", 2)] do
    for (label, text) in texts do
      let .ok p := Trjitt.Sbpf.verifyProgramWithConfig .v3 text 0 { maxCallDepth := 1, stackFrameSize := 16 }
        | throw (.userError "text rejected")
      let ir := Trjitt.Ir.liftVerifiedProgramWithRaw p text
      let b := (compileFor arch #[] ir (buildMachPlan ir (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg ir))).code
      if b.isEmpty then throw (.userError "empty image")
      IO.FS.writeBinFile (dir ++ "/" ++ target ++ "-meter-" ++ label ++ ".bin") b
