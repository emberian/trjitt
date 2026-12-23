-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.Decompile.FissionTapeSound

/-!
# Trees of tapes

Runs of one program on one kind of input share a beginning and part ways at a guard. A `Tree` holds
several tapes with their common beginnings once: where two tapes expect different outcomes of a
comparison it branches, and a side nobody recorded is a `miss`.

* `evalTree`: the tree on the accounts' memory. `none` is a miss, and then nothing is written. Else
  the leaf it ended in, the memory and the units.
* `Tree.leaves`: the tapes in it, one for each leaf.
* `evalTree_leaf`: what the tree gives, the tape of the leaf it ended in gives too.
* `certifyFissionTree`, `certifyFissionTree_sound`: a tree is checked leaf by leaf, by the checker for
  single tapes. Wherever such a tree does not miss, it does what the programs do.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls

/-- `op`: one operation, then the rest. `branch a yes no`: value `a` is not zero, or is. As a guard
does, a branch takes up a value number. `leaf i`: a recorded path ends. -/
inductive Tree where
  | op (o : FissionOp) (k : Tree)
  | branch (a : Nat) (yes no : Tree)
  | leaf (i : Nat)
  | miss
  deriving Repr, Inhabited

/-- `t` gives the callees and the read-only data that operations name; its own operations are not used. -/
def runTree (Ps : Array Prog) (t : FissionTape) (M : Mem) : Tree → TSt → Option (Nat × TSt)
  | .op o k, s => (tstep Ps t M s o).bind (runTree Ps t M k)
  | .branch a yes no, s => if s.v a != 0 then runTree Ps t M yes (s.push 0) else runTree Ps t M no (s.push 0)
  | .leaf i, s => some (i, s)
  | .miss, _ => none

/-- **The tree on the accounts' memory**: `none` when no recorded path holds, else the leaf, the
memory it leaves and the compute units. -/
def evalTree (Ps : Array Prog) (t : FissionTape) (T : Tree) (M : Mem) : Option (Nat × Mem × UInt64) :=
  (runTree Ps t M T { vals := t.consts }).map fun (i, s) => (i, applyStores M s.stores, s.units)

/-- The operations on the way to each leaf. -/
def Tree.paths : Tree → List (Nat × List FissionOp)
  | .op o k => k.paths.map fun (i, l) => (i, o :: l)
  | .branch a yes no => (yes.paths.map fun (i, l) => (i, .guard a true :: l)) ++ no.paths.map fun (i, l) => (i, .guard a false :: l)
  | .leaf i => [(i, [])]
  | .miss => []

/-- The tapes in a tree, with their leaves. -/
def Tree.leaves (t : FissionTape) (T : Tree) : List (Nat × FissionTape) :=
  T.paths.map fun (i, l) => (i, { t with ops := l.toArray })

theorem tstep_ops (Ps : Array Prog) (t : FissionTape) (M : Mem) (x : Array FissionOp) (s : TSt) (o : FissionOp) :
    tstep Ps { t with ops := x } M s o = tstep Ps t M s o := by
  cases o <;> rfl

theorem trun_ops (Ps : Array Prog) (t : FissionTape) (M : Mem) (x : Array FissionOp) :
    ∀ (l : List FissionOp) (s : TSt), trun Ps { t with ops := x } M l s = trun Ps t M l s
  | [], _ => rfl
  | o :: l, s => by
    unfold trun
    rw [tstep_ops]
    congr 1
    funext s'
    exact trun_ops Ps t M x l s'

theorem runTree_path {Ps : Array Prog} {t : FissionTape} {M : Mem} :
    ∀ {T : Tree} {s : TSt} {i : Nat} {r : TSt}, runTree Ps t M T s = some (i, r) → ∃ l, (i, l) ∈ T.paths ∧ trun Ps t M l s = some r
  | .leaf j, s, i, r, h => by
    simp only [runTree, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp [Tree.paths], rfl⟩
  | .miss, _, _, _, h => by simp [runTree] at h
  | .op o k, s, i, r, h => by
    simp only [runTree, Option.bind_eq_some_iff] at h
    obtain ⟨s', hs, hk⟩ := h
    obtain ⟨l, hl, hr⟩ := runTree_path hk
    refine ⟨o :: l, ?_, ?_⟩
    · simp only [Tree.paths, List.mem_map]
      exact ⟨(i, l), hl, rfl⟩
    · simp only [trun, hs, Option.bind_some, hr]
  | .branch a yes no, s, i, r, h => by
    simp only [runTree] at h
    split at h
    · next hv =>
      obtain ⟨l, hl, hr⟩ := runTree_path h
      refine ⟨.guard a true :: l, ?_, ?_⟩
      · simp only [Tree.paths, List.mem_append, List.mem_map]
        exact .inl ⟨(i, l), hl, rfl⟩
      · simp only [trun, tstep, hv, ite_true, Option.bind_some, hr]
    · next hv =>
      obtain ⟨l, hl, hr⟩ := runTree_path h
      have hv' : (s.v a != 0) = false := by simpa using hv
      refine ⟨.guard a false :: l, ?_, ?_⟩
      · simp only [Tree.paths, List.mem_append, List.mem_map]
        exact .inr ⟨(i, l), hl, rfl⟩
      · simp only [trun, tstep, hv', ite_true, Option.bind_some, hr]

/-- **What a tree gives, one of its tapes gives.** -/
theorem evalTree_leaf {Ps : Array Prog} {t : FissionTape} {T : Tree} {M M' : Mem} {i : Nat} {u : UInt64}
    (h : evalTree Ps t T M = some (i, M', u)) : ∃ q, (i, q) ∈ T.leaves t ∧ evalTape Ps q M = some (M', u) := by
  unfold evalTree at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨j, s⟩, hr, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨l, hl, ht⟩ := runTree_path hr
  refine ⟨{ t with ops := l.toArray }, ?_, ?_⟩
  · simp only [Tree.leaves, List.mem_map]
    exact ⟨(j, l), hl, rfl⟩
  · unfold evalTape
    simp only [trun_ops, ht, Option.map_some]

/-- A tree's certificate: what all its tapes share, and for each leaf the hints about windows and
the error the programs end in (0: none). -/
structure TreeCert where
  tape : FissionTape
  tree : Tree
  shape : FissionCert.Shape
  limit : Nat
  ends : Array (Array WinHint × UInt64)

/-- The certificate of one leaf's tape. -/
def TreeCert.at' (c : TreeCert) (i : Nat) (q : FissionTape) : Cert :=
  { tape := q, shape := c.shape, wins := (c.ends.getD i default).1, limit := c.limit, code := (c.ends.getD i default).2 }

def certifyFissionTree (Ps : Array Prog) (c : TreeCert) : Bool :=
  (c.tree.leaves c.tape).all fun (i, q) => certifyFissionTape Ps (c.at' i q)

/-- **A certified tree does what the programs do.** On every state of the accounts for which the tree
does not miss, with system calls that keep their contracts and accounts of different addresses, the transaction
runs on the reference machine, with its inner calls, to the accounts and the units the tree gives, or fails with
the error its leaf names. -/
theorem certifyFissionTree_sound {Ps : Array Prog} {c : TreeCert} (hc : certifyFissionTree Ps c = true) {base : Handlers} {M M' : Mem}
    {i : Nat} {u : UInt64} (hS : ∀ P ∈ Ps, ∀ n, BaseOk c.shape M P (base P n)) (hD : Distinct c.shape M) (ht : evalTree Ps c.tape c.tree M = some (i, M', u)) {fuel : Nat}
    (hfuel : c.limit ≤ fuel) : ∃ q, (i, q) ∈ c.tree.leaves c.tape ∧ u.toNat ≤ c.limit ∧ Promise base Ps fuel (c.at' i q) M M' u := by
  obtain ⟨q, hq, he⟩ := evalTree_leaf ht
  have hq' := List.all_eq_true.mp hc (i, q) hq
  exact ⟨q, hq, certifyFissionTape_sound (c := c.at' i q) hq' hS hD he hfuel⟩

end Trjitt.Decompile.FissionCert
