-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.FissionTreeWitness
import Trjitt.Decompile.FissionMerge

/-! The recordings that `FissionTapeWitness.lean` and `FissionTreeWitness.lean` start from are certified, and broken
    ones are not. Run with
    tests/run_lean.sh tests/FissionWitness.lean -/

open Trjitt.Decompile.FissionCert Trjitt.Decompile.FissionCert.Witness Trjitt.Decompile.FissionCert.Record

/-- The witness program's accounts, with the word `v`. -/
def accountsAt (v : UInt8) : Store :=
  let word (b : UInt8) : ByteArray := ⟨#[b, 0, 0, 0, 0, 0, 0, 0]⟩
  { slots := #[word 0, word 1 ++ word v] }

def main : IO UInt32 := do
  let mut bad : UInt32 := 0
  for (name, c, want) in [("recording at 10", certOf tape 6 #[] 0, true), ("recording at 3", certOf low 4 #[] 1, true),
      ("no guard", certOf noGuard 6 #[] 0, false), ("another store", certOf badStore 6 #[] 0, false), ("too wide a range", certOf badWindow 6 #[] 0, false),
      ("other units", certOf tape 7 #[] 0, false), ("another result", certOf low 4 #[] 2, false),
      ("an error where there is none", certOf tape 6 #[] 1, false), ("no error where there is one", certOf low 4 #[] 0, false)] do
    let got := certify? #[prog] c
    let ok := got.isOk == want
    IO.println s!"{if ok then "ok  " else "FAIL"} {name}: {match got with | .ok _ => "certified" | .error e => "refused, " ++ e}"
    if !ok then bad := 1
  for (name, t, ends, want) in [("tree", tree, #[(#[], 0), (#[], 1)], true), ("tree with another result", tree, #[(#[], 0), (#[], 2)], false),
      ("tree with its sides exchanged", swapped, #[(#[], 0), (#[], 1)], false)] do
    let ok := certifyFissionTree #[prog] (treeCert t ends) == want
    IO.println s!"{if ok then "ok  " else "FAIL"} {name}"
    if !ok then bad := 1
  -- recorded in Lean at both endings, and put into one tree
  let rec' := #[10, 3].mapM fun v => record #[prog] shape (accountsAt v) 1000
  match rec' with
  | .error e => IO.println s!"FAIL recorder: {e}"; bad := 1
  | .ok cs =>
    let C := mergeCerts cs
    let gives (v : UInt8) := (evalTree #[prog] C.tape C.tree (shape.start (accountsAt v).get)).map fun r => (r.1, r.2.1 at', r.2.2)
    for (name, ok) in [("recorded paths are certified", cs.all fun c => certifyFissionTape #[prog] c), ("their tree is certified", certifyFissionTree #[prog] C),
        ("it follows words that were not recorded", gives 200 == some (0, 201, 6) && gives 4 == some (1, 4, 4) && gives 5 == some (0, 6, 6)),
        ("a recording without its guards is refused", cs.all fun c => !certifyFissionTape #[prog] { c with tape := { c.tape with ops := c.tape.ops.map fun o => match o with | .guard .. => .nop | o => o } })] do
      IO.println s!"{if ok then "ok  " else "FAIL"} {name}"
      if !ok then bad := 1
  return bad
