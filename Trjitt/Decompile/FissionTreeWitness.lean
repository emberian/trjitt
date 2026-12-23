-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.Decompile.FissionTree
import Trjitt.Decompile.FissionTapeWitness

/-!
# A tree that is accepted, and trees that are refused

The program of `FissionTapeWitness.lean` adds one to a word that is at least 5, and returns 1
otherwise. Its tree has a leaf for each ending, so it never misses (`tree_total`). Exchange the two
sides of the branch and it is refused, whatever hints come with it (`swapped_refused`).
-/

namespace Trjitt.Decompile.FissionCert.Witness
open Sbpf SvmSyscalls Trjitt.Decompile.FissionCert

/-- Value numbers: 0 to 3 constants (5, 1, the units of each ending), 4 the word, 5 the comparison, 6 the branch. -/
def shared : FissionTape := { consts := #[5, 1, 6, 4], ops := #[], calls := #[], ros := #[] }

def adds : Tree := .op (.bin .add 4 1) (.op (.store .b8 7 8) (.op (.out 2 0) (.leaf 0)))
def fails : Tree := .op (.out 3 0) (.leaf 1)
def tree : Tree := .op (.load .b8 8) (.op (.bin .ltu 4 0) (.branch 5 fails adds))
def swapped : Tree := .op (.load .b8 8) (.op (.bin .ltu 4 0) (.branch 5 adds fails))

def treeCert (T : Tree) (ends : Array (Array WinHint × UInt64)) (limit : Nat) : TreeCert :=
  { tape := shared, tree := T, frames := #[frame], limit := limit, start := 1000, ends := ends }

-- Both endings are proved, each on its leaf.
#guard certifyFissionTree #[prog] (treeCert tree #[(#[], 0), (#[], 1)] 1000)
-- A leaf that names the wrong error is not.
#guard certifyFissionTree #[prog] (treeCert tree #[(#[], 0), (#[], 2)] 1000) = false

/-- What the tree gives at some words, and the program: the leaf, and the word that is left. -/
theorem tree_follows :
    ((evalTree #[prog] shared tree (mem 10)).map fun r => (r.1, r.2.1 8, r.2.2)) = some (0, 11, 6) ∧ ending 10 = some (0, 11) ∧
    ((evalTree #[prog] shared tree (mem 3)).map fun r => (r.1, r.2.1 8, r.2.2)) = some (1, 3, 4) ∧ ending 3 = some (1, 3) := by decide +kernel

/-- It holds for every state of the accounts. -/
theorem tree_total (M : Mem) : (evalTree #[prog] shared tree M).isSome = true := by
  simp only [evalTree, tree, runTree, tstep, Option.bind_some, Option.isSome_map]
  split <;> simp [adds, fails, runTree, tstep]

/-- With its sides exchanged it adds one to 3, which the program leaves alone. -/
theorem swapped_refused : ∀ ends limit, certifyFissionTree #[prog] (treeCert swapped ends limit) = false := by
  intro ends limit
  have hl : (0, { shared with ops := (#[.load .b8 8, .bin .ltu 4 0, .guard 5 true, .bin .add 4 1, .store .b8 7 8, .out 2 0] : Array FissionOp) })
      ∈ swapped.leaves shared := by
    simp [Tree.leaves, swapped, adds, fails, Tree.paths]
  cases hc : certifyFissionTree #[prog] (treeCert swapped ends limit) with
  | false => rfl
  | true =>
    have h := List.all_eq_true.mp hc _ hl
    exfalso
    have he : (evalTape #[prog] { shared with ops := #[.load .b8 8, .bin .ltu 4 0, .guard 5 true, .bin .add 4 1, .store .b8 7 8, .out 2 0] } (mem 3)).map
        (fun q => q.1 8) = some 4 := by decide +kernel
    rw [Option.map_eq_some_iff] at he
    obtain ⟨⟨M', u⟩, he, hx⟩ := he
    dsimp only at hx
    obtain ⟨-, hp⟩ := certifyFissionTape_sound h (sys := fun P => solanaBuiltinSyscallHandler { vm := P.p.cfg, sysvars := [(SYSVAR_CLOCK_ID, zeroByteArray 40)] })
      (M := mem 3) (fun P _ => honest_builtin P _ _ (zeroByteArray_size _) fun j hj => by
        rw [ArenaSlabs.zeroByteArray_get!]
        have : clockAt + j ≠ 8 := by unfold clockAt; omega
        simp [mem, this]) he (fuel := 1000) (Nat.le_refl _)
    have hr : ending 3 = some (1, 3) := tape_follows.2.2.2.2.2
    unfold ending at hr
    rcases hp with hp | ⟨hp, rfl, -⟩
    · change runFrames _ #[prog] 1000 0 [frame] (mem 3) (Int64.ofInt (1000 : Nat)) = _ at hp
      rw [hp] at hr
      cases hr
    · exact absurd hx (by decide)

end Trjitt.Decompile.FissionCert.Witness
