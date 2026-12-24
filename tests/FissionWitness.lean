-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.FissionTreeWitness
import Trjitt.Decompile.FissionMerge
import Trjitt.Decompile.FissionInvoke

/-! The recordings that `FissionTapeWitness.lean` and `FissionTreeWitness.lean` start from are certified, and broken
    ones are not. Run with
    tests/run_lean.sh tests/FissionWitness.lean -/

open Trjitt.Decompile.FissionCert Trjitt.Decompile.FissionCert.Witness Trjitt.Decompile.FissionCert.Record

/-- The witness program's accounts, with the word `v`. -/
def accountsAt (v : UInt8) : Store :=
  let word (b : UInt8) : ByteArray := ⟨#[b, 0, 0, 0, 0, 0, 0, 0]⟩
  { slots := #[word 0, word 1 ++ word v] }

/-- It asks how deep in calls it is, writes that into the account, and returns the account's word. -/
def deepProg : Prog :=
  { prog with p := { prog.p with numSlots := 9, insns := #[
    some (.alu64Reg .mov 6 1), some (.callSyscall 0x85532d94), some (.stx .b8 6 0 10432), some (.alu64Reg .mov 1 6), some (.alu64Imm .add 1 10432),
    some (.alu64Imm .mov 2 8), some (.callSyscall 0xa226d3eb), some (.alu64Imm .mov 0 0), some .exit] } }

/-- A path of it as an invocation: `says` is the depth on the tape, `depth` the one it is entered at. -/
def deepCert (says : UInt64) (depth : Nat) (ret : Option (Nat × ByteArray)) (ops : Array FissionOp) : Cert :=
  { tape := { consts := #[says, 209], ops, calls := #[], ros := #[] }, shape := { shape with depth, ret }, wins := #[], limit := 1000, code := 0 }
def deepOps : Array FissionOp := #[.store .b8 0 at', .store .b8 0 retAt, .out 1 0]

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
  let self := (shape.acct 0).key.getD .empty
  for (name, c, want) in [("a call at depth 3 and what it returns", deepCert 3 3 (some (8, self)) deepOps, true), ("the same for a transaction's own", deepCert 1 1 (some (8, self)) deepOps, true),
      ("another depth than it is entered at", deepCert 1 2 (some (8, self)) deepOps, false), ("return data that is not stored", deepCert 3 3 (some (8, self)) #[.store .b8 0 at', .out 1 0], false),
      ("return data of another length", deepCert 3 3 (some (4, self)) deepOps, false), ("return data of another program", deepCert 3 3 (some (8, .mk (.replicate 32 1))) deepOps, false),
      ("return data that nobody asked for", deepCert 3 3 none #[.store .b8 0 at', .out 1 0], true)] do
    let got := certify? #[deepProg] c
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
