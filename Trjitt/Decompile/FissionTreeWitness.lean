-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.Decompile.FissionTree
import Trjitt.Decompile.FissionTapeWitness

/-!
# A tree that is accepted, and trees that are refused

The program of `FissionTapeWitness.lean` adds one to a word that is at least 5, and returns 1
otherwise. Its tree has a leaf for each ending, so it never misses (`tree_total`). Exchange the two
sides of the branch and it is refused, whatever hints come with it (`swapped_refused`).
`tests/FissionWitness.lean` runs the check on both.
-/

namespace Trjitt.Decompile.FissionCert.Witness
open Sbpf SvmSyscalls Trjitt.Decompile.FissionCert

/-- Value numbers: 0 to 3 constants (5, 1, the units of each ending), 4 the word, 5 the comparison, 6 the branch. -/
def shared : FissionTape := { consts := #[5, 1, 6, 4], ops := #[], calls := #[], ros := #[] }

def adds : Tree := .op (.bin .add 4 1) (.op (.store .b8 7 at') (.op (.out 2 0) (.leaf 0)))
def fails : Tree := .op (.out 3 0) (.leaf 1)
def tree : Tree := .op (.load .b8 at') (.op (.bin .ltu 4 0) (.branch 5 fails adds))
def swapped : Tree := .op (.load .b8 at') (.op (.bin .ltu 4 0) (.branch 5 adds fails))

def treeCert (T : Tree) (ends : Array (Array WinHint × UInt64)) : TreeCert :=
  { tape := shared, tree := T, shape := shape, limit := 1000, ends := ends }

/-- What the tree gives at some words: the leaf, the word that is left, the units. -/
theorem tree_follows :
    ((evalTree #[prog] shared tree (mem 10)).map fun r => (r.1, r.2.1 at', r.2.2)) = some (0, 11, 6) ∧
    ((evalTree #[prog] shared tree (mem 3)).map fun r => (r.1, r.2.1 at', r.2.2)) = some (1, 3, 4) := by decide +kernel

/-- It holds for every state of the accounts. -/
theorem tree_total (M : Mem) : (evalTree #[prog] shared tree M).isSome = true := by
  simp only [evalTree, tree, runTree, tstep, Option.bind_some, Option.isSome_map]
  split <;> simp [adds, fails, runTree, tstep]

/-- With its sides exchanged it adds one to 3, which the program leaves alone: it is not certified, whatever hints
come with it, when the recording at 3 is. -/
theorem swapped_refused (hlow : certifyFissionTape #[prog] (certOf low 4 #[] 1) = true) : ∀ ends, certifyFissionTree #[prog] (treeCert swapped ends) = false := by
  intro ends
  have hl : (0, { shared with ops := (#[.load .b8 at', .bin .ltu 4 0, .guard 5 true, .bin .add 4 1, .store .b8 7 at', .out 2 0] : Array FissionOp) })
      ∈ swapped.leaves shared := by
    simp [Tree.leaves, swapped, adds, fails, Tree.paths]
  cases hc : certifyFissionTree #[prog] (treeCert swapped ends) with
  | false => rfl
  | true =>
    have h := List.all_eq_true.mp hc _ hl
    exfalso
    have he : (evalTape #[prog] { shared with ops := #[.load .b8 at', .bin .ltu 4 0, .guard 5 true, .bin .add 4 1, .store .b8 7 at', .out 2 0] } (mem 3)).map
        (fun q => (q.1 at', lamOf q.1 1, q.2)) = some (4, 1, 6) := by decide +kernel
    have hw : (evalTape #[prog] (certOf low 4 #[] 1).tape (mem 3)).map (fun q => q.2) = some 4 := by decide +kernel
    rw [Option.map_eq_some_iff] at he hw
    obtain ⟨⟨M', u⟩, he, hx⟩ := he
    obtain ⟨⟨A, v⟩, ha, hy⟩ := hw
    simp only [Prod.mk.injEq] at hx
    dsimp only at hy
    have := (certified_agree hlow h rfl rfl (base := builtins) (builtins_ok 3) (distinct 3) ha he).1
    rw [hy, hx.2.2] at this
    exact absurd this (by decide)

end Trjitt.Decompile.FissionCert.Witness
