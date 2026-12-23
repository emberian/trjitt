-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.Decompile.FissionTreeWitness

/-! The recordings that `FissionTapeWitness.lean` and `FissionTreeWitness.lean` start from are certified, and broken
    ones are not. Run with
    lake env lean --load-dynlib=.lake/build/lib/libleansvm_jit.so --run tests/FissionWitness.lean -/

open Trjitt.Decompile.FissionCert Trjitt.Decompile.FissionCert.Witness

def main : IO UInt32 := do
  let mut bad : UInt32 := 0
  for (name, c, want) in [("recording at 10", certOf tape 6 #[] 0, true), ("recording at 3", certOf low 4 #[] 1, true),
      ("no guard", certOf noGuard 6 #[] 0, false), ("another store", certOf badStore 6 #[] 0, false), ("too wide a range", certOf badWindow 6 #[] 0, false),
      ("other units", certOf tape 7 #[] 0, false), ("another result", certOf low 4 #[] 2, false)] do
    let got := certify? #[prog] c
    let ok := got.isOk == want
    IO.println s!"{if ok then "ok  " else "FAIL"} {name}: {match got with | .ok _ => "certified" | .error e => "refused, " ++ e}"
    if !ok then bad := 1
  for (name, t, ends, want) in [("tree", tree, #[(#[], 0), (#[], 1)], true), ("tree with another result", tree, #[(#[], 0), (#[], 2)], false),
      ("tree with its sides exchanged", swapped, #[(#[], 0), (#[], 1)], false)] do
    let ok := certifyFissionTree #[prog] (treeCert t ends) == want
    IO.println s!"{if ok then "ok  " else "FAIL"} {name}"
    if !ok then bad := 1
  return bad
