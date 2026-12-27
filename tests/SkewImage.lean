-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.SkewImageWitness

open Trjitt.Backend.SkewImageWitness

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (.userError "expected output directory")
  for (target, arch) in [("arm64", 1), ("x64", 2)] do
    for (label, preset) in [("quick", Trjitt.Ir.OptPreset.quick), ("full", .full)] do
      match image arch preset with
      | .ok b =>
        if b.isEmpty then throw (.userError "empty image")
        IO.FS.writeBinFile (dir ++ "/" ++ target ++ "-" ++ label ++ ".bin") b
      | .error e => throw (.userError (reprStr e))
