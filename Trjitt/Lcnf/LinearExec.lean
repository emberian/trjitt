import Std.Data.TreeSet.Lemmas
import Std.Data.TreeMap.Lemmas
import Std.Data.HashSet.Lemmas
import Trjitt.AxiomGate
import Trjitt.Lcnf.LowerToSbpf

/-!
# Linear-Time `@[csimp]` Execution Kernels for `Trjitt.Lcnf` (`Trjitt.Lcnf.LinearExec`)

Eliminates `O(N^2)` and `O(N^3)` `List`/`Array` appends, repeated liveness re-traversals,
and linear membership scans across `Trjitt.Lcnf.{Syntax,LinearCheck,LowerToSbpf}` using
universally (`∀`) kernel-verified `@[csimp]` replacements:

1. **LCNF Syntax Utilities (`Trjitt.Lcnf.Syntax`):**
   - `noDupNatLinear` (`@[csimp]` for `noDupNat`): `O(N^2)` `!(xs.contains x)` → `O(N)` `HashSet`.
   - `argsVarsLinear` (`@[csimp]` for `argsVars`): tail-recursive `O(N)` time, `O(1)` stack.
   - `removeVarsLinear` (`@[csimp]` for `removeVars`): `O(|xs| * |bound|)` → `O(|xs| + |bound|)` `HashSet`.

2. **QTT & Linear State-Token Checker (`Trjitt.Lcnf.LinearCheck`):**
   - `checkQttLinearCodeLinear` / `checkQttLinearArmsLinear` / `checkLinearTokenLinear` /
     `checkQttLinearFunLinear` (`@[csimp]`): replaces `O(N^2)` `manyVars.contains` list scans,
     `manyParamIds ++ manyVars` list copies, `O(D)` `jpSigs.find?`, and `O(P^2)` `noDupNat`
     with persistent `Std.TreeSet Nat` + `Std.TreeMap Nat (List LcnfParam)` (`O(N log N)`).

3. **Quantitative LCNF → sBPF Compiler (`Trjitt.Lcnf.LowerToSbpf`):**
   - `slotsLenLinear` (`@[csimp]` for `slotsLen`): tail-recursive `O(N)` time, `O(1)` stack.
   - `flattenInsnsLinear` (`@[csimp]` for `flattenInsns`): eliminates `O(N^2)` `insnSlotsArr i ++ flattenInsns is`
     suffix array copying via single pre-sized `Array.emptyWithCapacity` + tail-recursive `Array.push`.
   - `computeLeadersLinear` (`@[csimp]` for `computeLeaders`): tail-recursive `O(N)` time, `O(1)` stack.
   - `buildVerifiedProgramLinear` (`@[csimp]` for `buildVerifiedProgram`): routes straight through
     `flattenInsnsLinear` and `computeLeadersLinear`.
   - `jpMapProtectedRegsLinear` (`@[csimp]` for `jpMapProtectedRegs`): tail-recursive accumulator.
   - `liveManyVarsLinear` / `liveManyVarsArmsLinear` (`@[csimp]` for `liveManyVars` / `liveManyVarsArms`):
     eliminates `O(N^2)` bottom-up `removeVars` + `++` via top-down `TreeSet` + `TreeMap` (`O(N log N)`).
   - `compileCodeLinear` & `compileLcnfToSbpfLinear` (`@[csimp]` for `compileCode` / `compileLcnfToSbpf`):
     eliminates `O(N^3)` repeated `liveManyVars` calls per `letVal`/`letMemLoad`, `O(N * D)`
     `jpMapProtectedRegs` scans, and `O(N^2)` `jpInsns ++ bodyInsns` / `elseInsns ++ thenInsns` /
     `restInsns ++ armInsns` + `slotsLen` rescans via a single bottom-up `annotateLive` pass +
     single RC=1 `Array Insn` emitter with `O(1)` in-place branch-offset patching and 7-bit
     `UInt8` protected-register bitmask!

Strictly standard Lean kernel axioms (`[propext, Classical.choice, Quot.sound]`);
ZERO `sorry`, ZERO `bv_decide`, ZERO `native_decide`.
-/

namespace Trjitt.Lcnf.LinearExec

open Trjitt.Sbpf
open Trjitt.Lcnf

/-! ## 1. Pure-Kernel `Nat` / `TreeSet` / `TreeMap` / `HashSet` / `Array` Bridges -/

section Bridges

abbrev NatTreeSet := Std.TreeSet Nat compare

private theorem nat_compare_eq_iff (a b : Nat) :
    (compare a b == Ordering.eq) = (a == b) := by
  simp only [Ord.compare, compareOfLessAndEq]
  split
  · rename_i hlt
    have hne : a ≠ b := Nat.ne_of_lt hlt
    simp [beq_eq_false_iff_ne.mpr hne]
  · split
    · rename_i _ heq
      subst heq; simp
    · rename_i _ hne
      simp [beq_eq_false_iff_ne.mpr hne]

private theorem nat_compare_eq_Prop (a b : Nat) :
    compare a b = Ordering.eq ↔ a = b := by
  have h := nat_compare_eq_iff a b
  rw [Bool.eq_iff_iff] at h
  simpa only [beq_iff_eq] using h

private theorem nat_compare_ne_iff (a b : Nat) :
    (compare a b != Ordering.eq) = (a != b) := by
  simp only [bne, nat_compare_eq_iff]

private theorem treeSet_contains_insert (t : NatTreeSet) (k a : Nat) :
    (t.insert k).contains a = ((k == a) || t.contains a) := by
  rw [Std.TreeSet.contains_insert, nat_compare_eq_iff]

private theorem treeSet_contains_erase (t : NatTreeSet) (k a : Nat) :
    (t.erase k).contains a = ((k != a) && t.contains a) := by
  rw [Std.TreeSet.contains_erase, nat_compare_ne_iff]

private theorem treeSet_contains_union (t1 t2 : NatTreeSet) (a : Nat) :
    (t1 ∪ t2).contains a = (t1.contains a || t2.contains a) :=
  Std.TreeSet.contains_union

private theorem treeMap_getElem?_insert {β : Type} (t : Std.TreeMap Nat β compare)
    (k a : Nat) (v : β) :
    (t.insert k v)[a]? = if (k == a) = true then some v else t[a]? := by
  rw [Std.TreeMap.getElem?_insert]
  by_cases h : k = a
  · subst h
    have hc : compare k k = Ordering.eq := (nat_compare_eq_Prop k k).mpr rfl
    simp only [hc, ↓reduceIte, beq_self_eq_true]
  · have hc : compare k a ≠ Ordering.eq := fun heq => h ((nat_compare_eq_Prop k a).mp heq)
    simp only [hc, ↓reduceIte, beq_eq_false_iff_ne.mpr h, Bool.false_eq_true]

private theorem list_all_congr_eq {α : Type} {p q : α → Bool} (h : ∀ x, p x = q x) :
    ∀ (xs : List α), xs.all p = xs.all q
  | [] => rfl
  | x :: xs => by simp only [List.all_cons, h x, list_all_congr_eq h xs]

private theorem list_toArray_append {α : Type} (a b : List α) :
    (a ++ b).toArray = a.toArray ++ b.toArray := by
  apply Array.ext'
  simp

private theorem array_push_append_list {α : Type} (acc : Array α) (x : α) (xs : List α) :
    acc.push x ++ xs.toArray = acc ++ ([x] ++ xs).toArray := by
  apply Array.ext'
  simp

private theorem array_append_list_push {α : Type} (acc : Array α) (xs : List α) (x : α) :
    (acc ++ xs.toArray).push x = acc ++ (xs ++ [x]).toArray := by
  apply Array.ext'
  simp

private theorem list_all_not_beq_eq_not_contains (x : Nat) :
    ∀ (xs : List Nat), xs.all (fun y => !(x == y)) = !(xs.contains x)
  | [] => rfl
  | y :: ys => by
    simp only [List.all_cons, List.contains_cons, Bool.not_or]
    have hcomm : (x == y) = (y == x) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact eq_comm
    rw [hcomm, list_all_not_beq_eq_not_contains x ys]

private theorem list_all_and {α : Type} (p q : α → Bool) :
    ∀ (xs : List α), xs.all (fun a => p a && q a) = (xs.all p && xs.all q)
  | [] => rfl
  | x :: xs => by
    simp only [List.all_cons, list_all_and p q xs]
    cases p x <;> cases q x <;> simp

private theorem list_contains_append {α : Type} [BEq α] (xs ys : List α) (a : α) :
    (xs ++ ys).contains a = (xs.contains a || ys.contains a) := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.cons_append, List.contains_cons, ih, Bool.or_assoc]

private theorem array_emptyWithCapacity_eq {α : Type} (n : Nat) :
    (Array.emptyWithCapacity n : Array α) = #[] := by
  apply Array.ext
  · simp
  · intro i hi; simp at hi

/-- Push every element of a `List` onto an `Array` in-place (tail-recursive, RC=1). -/
def pushList {α : Type} (acc : Array α) : List α → Array α
  | [] => acc
  | x :: xs => pushList (acc.push x) xs

private theorem pushList_eq_append {α : Type} (acc : Array α) :
    ∀ (xs : List α), pushList acc xs = acc ++ xs.toArray
  | [] => by simp [pushList]
  | x :: xs => by
    unfold pushList
    rw [pushList_eq_append (acc.push x) xs]
    apply Array.ext
    · simp only [Array.size_append, Array.size_push, List.size_toArray, List.length_cons]
      omega
    · intro i h1 h2
      simp only [Array.size_append, Array.size_push, List.size_toArray] at h1
      by_cases hlt : i < acc.size
      · rw [Array.getElem_append_left (by simp [Array.size_push]; omega),
            Array.getElem_push_lt hlt, Array.getElem_append_left hlt]
      · by_cases heq : i = acc.size
        · subst heq
          rw [Array.getElem_append_left (by simp [Array.size_push]),
              Array.getElem_push_eq, Array.getElem_append_right (Nat.le_refl _)]
          simp
        · have hgt : acc.size + 1 ≤ i := by omega
          rw [Array.getElem_append_right (by simp [Array.size_push]; omega),
              Array.getElem_append_right (by omega)]
          have hsub : i - (acc.push x).size = i - acc.size - 1 := by
            simp [Array.size_push]; omega
          simp only [List.getElem_toArray]
          have hsub2 : i - acc.size = (i - (acc.push x).size) + 1 := by
            simp [Array.size_push]; omega
          simp [hsub2]

private theorem pushList_toList {α : Type} (acc : Array α) (xs : List α) :
    (pushList acc xs).toList = acc.toList ++ xs := by
  rw [pushList_eq_append, Array.toList_append, List.toList_toArray]

private theorem array_set_bang_push_append {α : Type} [Inhabited α]
    (acc : Array α) (x y : α) (rest : Array α) :
    (acc.push x ++ rest).set! acc.size y = acc.push y ++ rest := by
  rw [Array.set!_eq_setIfInBounds]
  apply Array.ext
  · simp [Array.size_append, Array.size_push]
  · intro i hi1 hi2
    have hi1' : i < (acc.push x ++ rest).size := by simpa [Array.size_setIfInBounds] using hi1
    rw [Array.getElem_setIfInBounds (hj := hi1')]
    by_cases heq : acc.size = i
    · subst heq
      simp only [↓reduceIte]
      rw [Array.getElem_append_left (by simp [Array.size_push]), Array.getElem_push_eq]
    · simp only [heq, ↓reduceIte]
      by_cases hlt' : i < acc.size
      · rw [Array.getElem_append_left (by simp [Array.size_push]; omega),
            Array.getElem_append_left (by simp [Array.size_push]; omega),
            Array.getElem_push_lt hlt', Array.getElem_push_lt hlt']
      · rw [Array.getElem_append_right (by simp [Array.size_push]; omega),
            Array.getElem_append_right (by simp [Array.size_push]; omega)]
        simp [Array.size_push]

end Bridges

/-! ## 2. `Trjitt.Lcnf.Syntax`: `@[csimp]` Linear `noDupNat`, `argsVars`, `removeVars` -/

section LcnfSyntaxLinear

/-! ### 2.1 `O(N)` `noDupNatLinear` (`@[csimp]` for `noDupNat`) -/

def noDupNatLoop (seen : Std.HashSet Nat) : List Nat → Bool
  | [] => true
  | x :: xs =>
    if seen.contains x then false
    else noDupNatLoop (seen.insert x) xs

def noDupNatLinear (xs : List Nat) : Bool :=
  noDupNatLoop (Std.HashSet.emptyWithCapacity xs.length) xs

private theorem noDupNatLoop_eq (seen : Std.HashSet Nat) :
    ∀ (xs : List Nat),
      noDupNatLoop seen xs = (xs.all (fun y => !seen.contains y) && noDupNat xs)
  | [] => rfl
  | x :: xs => by
    unfold noDupNatLoop noDupNat
    cases hcx : seen.contains x with
    | true =>
      simp only [↓reduceIte, List.all_cons, hcx, Bool.not_true, Bool.false_and]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.all_cons, hcx, Bool.not_false, Bool.true_and]
      rw [noDupNatLoop_eq (seen.insert x) xs]
      have hall : xs.all (fun y => !(seen.insert x).contains y) =
          (!(xs.contains x) && xs.all (fun y => !seen.contains y)) := by
        have h1 : xs.all (fun y => !(seen.insert x).contains y) =
            xs.all (fun y => !(x == y) && !seen.contains y) :=
          list_all_congr_eq (fun y => by rw [Std.HashSet.contains_insert, Bool.not_or]) xs
        rw [h1, list_all_and, list_all_not_beq_eq_not_contains]
      rw [hall]
      cases xs.contains x <;> cases xs.all (fun y => !seen.contains y) <;> cases noDupNat xs <;> rfl

@[csimp] theorem noDupNat_eq_linear : @Trjitt.Lcnf.noDupNat = @noDupNatLinear := by
  funext xs
  unfold noDupNatLinear
  rw [noDupNatLoop_eq]
  have hall : xs.all (fun y => !(Std.HashSet.emptyWithCapacity xs.length : Std.HashSet Nat).contains y) = true := by
    rw [List.all_eq_true]
    intro y _
    simp [Std.HashSet.contains_emptyWithCapacity]
  rw [hall, Bool.true_and]

/-! ### 2.2 Tail-Recursive `O(N)` `argsVarsLinear` (`@[csimp]` for `argsVars`) -/

def argsVarsLoop (revAcc : List Nat) : List LcnfArg → List Nat
  | [] => revAcc.reverse
  | .var id :: rest => argsVarsLoop (id :: revAcc) rest
  | _ :: rest => argsVarsLoop revAcc rest

def argsVarsLinear (as : List LcnfArg) : List Nat :=
  argsVarsLoop [] as

private theorem argsVarsLoop_eq (revAcc : List Nat) :
    ∀ (as : List LcnfArg), argsVarsLoop revAcc as = revAcc.reverse ++ argsVars as
  | [] => by simp [argsVarsLoop, argsVars]
  | a :: rest => by
    cases a with
    | var id =>
      unfold argsVarsLoop argsVars argVars
      rw [argsVarsLoop_eq (id :: revAcc) rest]
      simp [List.reverse_cons, List.append_assoc]
    | litU64 _ =>
      unfold argsVarsLoop argsVars argVars
      rw [argsVarsLoop_eq revAcc rest]; simp
    | erased =>
      unfold argsVarsLoop argsVars argVars
      rw [argsVarsLoop_eq revAcc rest]; simp

@[csimp] theorem argsVars_eq_linear : @Trjitt.Lcnf.argsVars = @argsVarsLinear := by
  funext as
  unfold argsVarsLinear
  rw [argsVarsLoop_eq]; rfl

/-! ### 2.3 `O(|xs| + |bound|)` `removeVarsLinear` (`@[csimp]` for `removeVars`) -/

def listToHashSet (acc : Std.HashSet Nat) : List Nat → Std.HashSet Nat
  | [] => acc
  | x :: xs => listToHashSet (acc.insert x) xs

private theorem listToHashSet_contains (acc : Std.HashSet Nat) :
    ∀ (bs : List Nat) (x : Nat),
      (listToHashSet acc bs).contains x = (bs.contains x || acc.contains x)
  | [], x => by simp [listToHashSet]
  | b :: bs, x => by
    unfold listToHashSet
    rw [listToHashSet_contains (acc.insert b) bs x, Std.HashSet.contains_insert, List.contains_cons]
    have hcomm : (b == x) = (x == b) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact eq_comm
    rw [hcomm]
    cases bs.contains x <;> cases (x == b) <;> cases acc.contains x <;> rfl

def removeVarsLinear (bound : List Nat) (xs : List Nat) : List Nat :=
  match bound with
  | [] => xs
  | [b] => xs.filter (fun id => id != b)
  | _ =>
    let bset := listToHashSet (Std.HashSet.emptyWithCapacity bound.length) bound
    xs.filter (fun id => !bset.contains id)

@[csimp] theorem removeVars_eq_linear : @Trjitt.Lcnf.removeVars = @removeVarsLinear := by
  funext bound xs
  unfold removeVars removeVarsLinear
  cases bound with
  | nil =>
    dsimp only
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      rw [List.filter_cons]
      simp only [List.contains_nil, Bool.not_false, ↓reduceIte]
      exact congrArg (x :: ·) ih
  | cons b1 rest =>
    cases rest with
    | nil =>
      apply List.filter_congr
      intro id _
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, bne]
    | cons b2 rest2 =>
      apply List.filter_congr
      intro id _
      rw [listToHashSet_contains, Std.HashSet.contains_emptyWithCapacity, Bool.or_false]

/-! ### 2.4 Free-Variable Filtering Helpers (Shared by `liveManyVarsLinear`) -/

@[inline] def pushArgIfFree (bound : NatTreeSet) (a : LcnfArg) (revAcc : List Nat) : List Nat :=
  match a with
  | .var id => if bound.contains id then revAcc else id :: revAcc
  | _ => revAcc

@[inline] def pushRhsIfFree (bound : NatTreeSet) (rhs : LcnfLetRhs) (revAcc : List Nat) : List Nat :=
  match rhs with
  | .arg a => pushArgIfFree bound a revAcc
  | .primOp _ l r => pushArgIfFree bound r (pushArgIfFree bound l revAcc)
  | .endian _ a => pushArgIfFree bound a revAcc
  | .erasedProof => revAcc

def pushArgsIfFree (bound : NatTreeSet) : List LcnfArg → List Nat → List Nat
  | [], revAcc => revAcc
  | a :: rest, revAcc => pushArgsIfFree bound rest (pushArgIfFree bound a revAcc)

private theorem pushArgIfFree_rev (bound : NatTreeSet) (a : LcnfArg) (revAcc : List Nat) :
    (pushArgIfFree bound a revAcc).reverse =
      revAcc.reverse ++ (argVars a).filter (fun id => !bound.contains id) := by
  cases a with
  | var id =>
    unfold pushArgIfFree argVars
    cases h : bound.contains id with
    | true =>
      simp only [h, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.filter_cons,
        List.filter_nil, List.append_nil]
    | false =>
      simp only [h, Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.filter_cons,
        List.filter_nil, List.reverse_cons]
  | litU64 _ => simp [pushArgIfFree, argVars]
  | erased => simp [pushArgIfFree, argVars]

private theorem pushRhsIfFree_rev (bound : NatTreeSet) (rhs : LcnfLetRhs) (revAcc : List Nat) :
    (pushRhsIfFree bound rhs revAcc).reverse =
      revAcc.reverse ++ (rhsVars rhs).filter (fun id => !bound.contains id) := by
  cases rhs with
  | arg a => exact pushArgIfFree_rev bound a revAcc
  | primOp _ l r =>
    unfold pushRhsIfFree rhsVars
    rw [pushArgIfFree_rev, pushArgIfFree_rev, List.filter_append, List.append_assoc]
  | endian _ a => exact pushArgIfFree_rev bound a revAcc
  | erasedProof => simp [pushRhsIfFree, rhsVars]

private theorem pushArgsIfFree_rev (bound : NatTreeSet) :
    ∀ (args : List LcnfArg) (revAcc : List Nat),
      (pushArgsIfFree bound args revAcc).reverse =
        revAcc.reverse ++ (argsVars args).filter (fun id => !bound.contains id)
  | [], revAcc => by simp [pushArgsIfFree, argsVars]
  | a :: rest, revAcc => by
    unfold pushArgsIfFree argsVars
    rw [pushArgsIfFree_rev bound rest, pushArgIfFree_rev, List.filter_append, List.append_assoc]

private theorem filter_removeVars_insert1 (bound : NatTreeSet) (x : Nat) (xs : List Nat) :
    (removeVars [x] xs).filter (fun id => !bound.contains id) =
      xs.filter (fun id => !(bound.insert x).contains id) := by
  unfold removeVars
  rw [List.filter_filter]
  apply List.filter_congr
  intro id _
  rw [treeSet_contains_insert]
  have hcomm : (x == id) = (id == x) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact eq_comm
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.not_or, hcomm]
  exact Bool.and_comm _ _

end LcnfSyntaxLinear

/-! ## 3. `Trjitt.Lcnf.LinearCheck`: `@[csimp]` `O(N log N)` QTT & Linear-Token Checker -/

section LinearCheckLinear

abbrev JpParamTree := Std.TreeMap Nat (List LcnfParam) compare

def listToNatTreeSet (s : NatTreeSet) : List Nat → NatTreeSet
  | [] => s
  | x :: xs => listToNatTreeSet (s.insert x) xs

private theorem listToNatTreeSet_contains (s : NatTreeSet) :
    ∀ (xs : List Nat) (id : Nat),
      (listToNatTreeSet s xs).contains id = (xs.contains id || s.contains id)
  | [], id => by simp [listToNatTreeSet]
  | x :: xs, id => by
    unfold listToNatTreeSet
    rw [listToNatTreeSet_contains (s.insert x) xs id, treeSet_contains_insert, List.contains_cons]
    have hcomm : (x == id) = (id == x) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact eq_comm
    rw [hcomm]
    cases xs.contains id <;> cases (id == x) <;> cases s.contains id <;> rfl

def insertManyParamIds (s : NatTreeSet) : List LcnfParam → NatTreeSet
  | [] => s
  | p :: ps =>
    if p.qty == .many then insertManyParamIds (s.insert p.id) ps
    else insertManyParamIds s ps

private theorem insertManyParamIds_contains (s : NatTreeSet) :
    ∀ (ps : List LcnfParam) (id : Nat),
      (insertManyParamIds s ps).contains id = ((manyParamIds ps).contains id || s.contains id)
  | [], id => by simp [insertManyParamIds, manyParamIds, manyParams]
  | p :: ps, id => by
    unfold insertManyParamIds
    cases hq : p.qty with
    | many =>
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [insertManyParamIds_contains (s.insert p.id) ps id, treeSet_contains_insert]
      simp only [manyParamIds, manyParams, List.filter_cons, hq, beq_self_eq_true, ↓reduceIte,
        List.map_cons, List.contains_cons]
      have hcomm : (p.id == id) = (id == p.id) := by
        rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact eq_comm
      rw [hcomm]
      cases ((ps.filter (fun p => p.qty == .many)).map (·.id)).contains id <;>
        cases (id == p.id) <;> cases s.contains id <;> rfl
    | zero =>
      have hzm : (LcnfQty.zero == LcnfQty.many) = false := by decide
      simp only [hzm, Bool.false_eq_true, ↓reduceIte]
      rw [insertManyParamIds_contains s ps id]
      change ((manyParamIds ps).contains id || s.contains id) =
        (((List.filter (fun p => p.qty == .many) (p :: ps)).map (·.id)).contains id || s.contains id)
      simp only [List.filter_cons, hq, hzm, Bool.false_eq_true, ↓reduceIte, manyParamIds, manyParams]
    | one =>
      have hom : (LcnfQty.one == LcnfQty.many) = false := by decide
      simp only [hom, Bool.false_eq_true, ↓reduceIte]
      rw [insertManyParamIds_contains s ps id]
      change ((manyParamIds ps).contains id || s.contains id) =
        (((List.filter (fun p => p.qty == .many) (p :: ps)).map (·.id)).contains id || s.contains id)
      simp only [List.filter_cons, hq, hom, Bool.false_eq_true, ↓reduceIte, manyParamIds, manyParams]

def jpSigsToParamTree (sigs : List JpSig) : JpParamTree :=
  sigs.foldr (fun s m => m.insert s.jpId s.params) (∅ : JpParamTree)

private theorem jpSigsToParamTree_get? :
    ∀ (sigs : List JpSig) (id : Nat),
      (jpSigsToParamTree sigs)[id]? = (sigs.find? (fun s => s.jpId == id)).map (·.params)
  | [], id => by simp [jpSigsToParamTree]
  | sig :: rest, id => by
    simp only [jpSigsToParamTree, List.foldr_cons, treeMap_getElem?_insert, List.find?]
    cases h : (sig.jpId == id) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact jpSigsToParamTree_get? rest id

@[inline] def checkManyArgTree (manySet : NatTreeSet) : LcnfArg → Bool
  | .var id   => manySet.contains id
  | .litU64 _ => true
  | .erased   => false

@[inline] def checkManyRhsTree (manySet : NatTreeSet) : LcnfLetRhs → Bool
  | .arg a        => checkManyArgTree manySet a
  | .primOp _ l r => checkManyArgTree manySet l && checkManyArgTree manySet r
  | .endian _ a   => checkManyArgTree manySet a
  | .erasedProof  => false

def checkJpArgsTree (manySet : NatTreeSet) (liveTok : Nat) : List LcnfParam → List LcnfArg → Bool
  | [], [] => true
  | p :: ps, a :: as =>
    let ok := match p.qty with
      | .zero => true
      | .one  => checkOneArg liveTok a
      | .many => checkManyArgTree manySet a
    ok && checkJpArgsTree manySet liveTok ps as
  | _, _ => false

def checkJpParamsTree (manySet : NatTreeSet) (params : List LcnfParam) : Option Nat :=
  if noDupNatLinear (params.map (·.id)) &&
     params.all (fun p => match p.qty with
       | .zero => !(manySet.contains p.id)
       | .one  => !(manySet.contains p.id)
       | .many => true) then
    uniqueOneParamId? params
  else
    none

mutual
/-- `O(N log N)` persistent-`TreeSet`/`TreeMap` QTT + single-threaded linear-token checker. -/
def checkQttLinearCodeTree (manySet : NatTreeSet) (liveTok : Nat) (jpTree : JpParamTree) :
    LcnfCode → Bool
  | .letVal param rhs body =>
    match param.qty with
    | .zero =>
      checkZeroRhs rhs &&
      !(manySet.contains param.id) &&
      param.id != liveTok &&
      checkQttLinearCodeTree manySet liveTok jpTree body
    | .one =>
      match rhs with
      | .arg a =>
        checkOneArg liveTok a &&
        !(manySet.contains param.id) &&
        checkQttLinearCodeTree manySet param.id jpTree body
      | _ => false
    | .many =>
      checkManyRhsTree manySet rhs &&
      param.id != liveTok &&
      checkQttLinearCodeTree (manySet.insert param.id) liveTok jpTree body
  | .letMemLoad valParam tokOut _ addr _ tokIn body =>
    valParam.qty == .many &&
    tokOut.qty == .one &&
    valParam.id != tokOut.id &&
    checkManyArgTree manySet addr &&
    checkOneArg liveTok tokIn &&
    !(manySet.contains tokOut.id) &&
    checkQttLinearCodeTree (manySet.insert valParam.id) tokOut.id jpTree body
  | .letMemStore tokOut _ addr _ val tokIn body =>
    tokOut.qty == .one &&
    checkManyArgTree manySet addr &&
    checkManyArgTree manySet val &&
    checkOneArg liveTok tokIn &&
    !(manySet.contains tokOut.id) &&
    checkQttLinearCodeTree manySet tokOut.id jpTree body
  | .assertGuard _ lhs rhs _ tok body =>
    checkManyArgTree manySet lhs &&
    checkManyArgTree manySet rhs &&
    checkOneArg liveTok tok &&
    checkQttLinearCodeTree manySet liveTok jpTree body
  | .jpDecl jpId params jpBody body =>
    match checkJpParamsTree manySet params with
    | none => false
    | some tokP =>
      let jpManySet := insertManyParamIds manySet params
      checkQttLinearCodeTree jpManySet tokP jpTree jpBody &&
      checkQttLinearCodeTree manySet liveTok (jpTree.insert jpId params) body
  | .jpLoop jpId params initArgs loopBody =>
    match checkJpParamsTree manySet params with
    | none => false
    | some tokP =>
      let loopManySet := insertManyParamIds manySet params
      checkJpArgsTree manySet liveTok params initArgs &&
      checkQttLinearCodeTree loopManySet tokP (jpTree.insert jpId params) loopBody
  | .jmp jpId args =>
    match jpTree[jpId]? with
    | none    => false
    | some ps => checkJpArgsTree manySet liveTok ps args
  | .ifCond _ lhs rhs thenB elseB =>
    checkManyArgTree manySet lhs &&
    checkManyArgTree manySet rhs &&
    checkQttLinearCodeTree manySet liveTok jpTree thenB &&
    checkQttLinearCodeTree manySet liveTok jpTree elseB
  | .casesTag scrut arms defArm =>
    checkManyArgTree manySet scrut &&
    checkQttLinearArmsTree manySet liveTok jpTree arms &&
    checkQttLinearCodeTree manySet liveTok jpTree defArm
  | .abortWith _ tok =>
    checkOneArg liveTok tok
  | .ret rv tok =>
    checkManyArgTree manySet rv &&
    checkOneArg liveTok tok
termination_by structural c => c

def checkQttLinearArmsTree (manySet : NatTreeSet) (liveTok : Nat) (jpTree : JpParamTree) :
    List (UInt64 × LcnfCode) → Bool
  | [] => true
  | (_, arm) :: rest =>
    checkQttLinearCodeTree manySet liveTok jpTree arm &&
    checkQttLinearArmsTree manySet liveTok jpTree rest
termination_by structural arms => arms
end

def checkQttLinearCodeLinear (manyVars : List Nat) (liveTok : Nat) (jpSigs : List JpSig)
    (c : LcnfCode) : Bool :=
  checkQttLinearCodeTree (listToNatTreeSet ∅ manyVars) liveTok (jpSigsToParamTree jpSigs) c

def checkQttLinearArmsLinear (manyVars : List Nat) (liveTok : Nat) (jpSigs : List JpSig)
    (arms : List (UInt64 × LcnfCode)) : Bool :=
  checkQttLinearArmsTree (listToNatTreeSet ∅ manyVars) liveTok (jpSigsToParamTree jpSigs) arms

def checkLinearTokenLinear (tokId : Nat) (code : LcnfCode) (manyVars : List Nat := []) : Bool :=
  let mset := listToNatTreeSet ∅ manyVars
  !(mset.contains tokId) && checkQttLinearCodeTree mset tokId (∅ : JpParamTree) code

def checkQttLinearFunLinear (f : LcnfFun) : Bool :=
  if noDupNatLinear (f.params.map (·.id)) then
    match uniqueOneParamId? f.params with
    | none       => false
    | some tokId => checkQttLinearCodeTree (insertManyParamIds ∅ f.params) tokId (∅ : JpParamTree) f.body
  else
    false

private theorem checkManyArgTree_eq {manySet : NatTreeSet} {manyVars : List Nat}
    (hm : ∀ id, manySet.contains id = manyVars.contains id) (a : LcnfArg) :
    checkManyArgTree manySet a = checkManyArg manyVars a := by
  cases a with
  | var id => exact hm id
  | litU64 _ => rfl
  | erased => rfl

private theorem checkManyRhsTree_eq {manySet : NatTreeSet} {manyVars : List Nat}
    (hm : ∀ id, manySet.contains id = manyVars.contains id) (rhs : LcnfLetRhs) :
    checkManyRhsTree manySet rhs = checkManyRhs manyVars rhs := by
  cases rhs with
  | arg a => exact checkManyArgTree_eq hm a
  | primOp _ l r => simp [checkManyRhsTree, checkManyRhs, checkManyArgTree_eq hm]
  | endian _ a => exact checkManyArgTree_eq hm a
  | erasedProof => rfl

private theorem checkJpArgsTree_eq {manySet : NatTreeSet} {manyVars : List Nat}
    (hm : ∀ id, manySet.contains id = manyVars.contains id) (liveTok : Nat) :
    ∀ (ps : List LcnfParam) (as : List LcnfArg),
      checkJpArgsTree manySet liveTok ps as = checkJpArgs manyVars liveTok ps as
  | [], [] => rfl
  | p :: ps, a :: as => by
    unfold checkJpArgsTree checkJpArgs
    rw [checkJpArgsTree_eq hm liveTok ps as]
    cases p.qty with
    | zero => rfl
    | one => rfl
    | many => rw [checkManyArgTree_eq hm a]
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

private theorem checkJpParamsTree_eq {manySet : NatTreeSet} {manyVars : List Nat}
    (hm : ∀ id, manySet.contains id = manyVars.contains id) (params : List LcnfParam) :
    checkJpParamsTree manySet params = checkJpParams manyVars params := by
  unfold checkJpParamsTree checkJpParams
  have hnd : noDupNatLinear (params.map (·.id)) = noDupNat (params.map (·.id)) :=
    (congrFun noDupNat_eq_linear _).symm
  have hall : params.all (fun p => match p.qty with
        | .zero => !(manySet.contains p.id)
        | .one  => !(manySet.contains p.id)
        | .many => true) =
      params.all (fun p => match p.qty with
        | .zero => !(manyVars.contains p.id)
        | .one  => !(manyVars.contains p.id)
        | .many => true) :=
    list_all_congr_eq (fun p => by cases p.qty <;> simp only [hm]) params
  rw [hnd, hall]
  rfl

private theorem manySet_insert_rel {manySet : NatTreeSet} {manyVars : List Nat}
    (hm : ∀ id, manySet.contains id = manyVars.contains id) (x : Nat) :
    ∀ id, (manySet.insert x).contains id = (x :: manyVars).contains id := by
  intro id
  rw [treeSet_contains_insert, List.contains_cons, hm id]
  have hcomm : (x == id) = (id == x) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact eq_comm
  rw [hcomm]

private theorem manySet_insertParams_rel {manySet : NatTreeSet} {manyVars : List Nat}
    (hm : ∀ id, manySet.contains id = manyVars.contains id) (params : List LcnfParam) :
    ∀ id, (insertManyParamIds manySet params).contains id = (manyParamIds params ++ manyVars).contains id := by
  intro id
  rw [insertManyParamIds_contains, list_contains_append, hm id]

private theorem jpTree_insert_rel {jpTree : JpParamTree} {jpSigs : List JpSig}
    (hj : ∀ id, jpTree[id]? = (jpSigs.find? (fun s => s.jpId == id)).map (·.params))
    (jpId : Nat) (params : List LcnfParam) (manyVars : List Nat) :
    ∀ id, (jpTree.insert jpId params)[id]? =
      (({ jpId, params, manyVars } :: jpSigs).find? (fun s => s.jpId == id)).map (·.params) := by
  intro id
  rw [treeMap_getElem?_insert]
  simp only [List.find?]
  cases h : (jpId == id) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hj id

mutual
private theorem checkQttLinearCodeTree_eq (c : LcnfCode) :
    ∀ (manySet : NatTreeSet) (manyVars : List Nat) (liveTok : Nat)
      (jpTree : JpParamTree) (jpSigs : List JpSig),
      (∀ id, manySet.contains id = manyVars.contains id) →
      (∀ id, jpTree[id]? = (jpSigs.find? (fun s => s.jpId == id)).map (·.params)) →
      checkQttLinearCodeTree manySet liveTok jpTree c =
        checkQttLinearCode manyVars liveTok jpSigs c := by
  cases c with
  | letVal param rhs body =>
    intro manySet manyVars liveTok jpTree jpSigs hm hj
    unfold checkQttLinearCodeTree checkQttLinearCode
    cases param.qty with
    | zero =>
      simp only [hm param.id, checkQttLinearCodeTree_eq body manySet manyVars liveTok jpTree jpSigs hm hj]
    | one =>
      cases rhs with
      | arg a =>
        simp only [hm param.id, checkQttLinearCodeTree_eq body manySet manyVars param.id jpTree jpSigs hm hj]
      | primOp _ _ _ | endian _ _ | erasedProof => rfl
    | many =>
      simp only [checkManyRhsTree_eq hm rhs,
        checkQttLinearCodeTree_eq body (manySet.insert param.id) (param.id :: manyVars) liveTok
          jpTree jpSigs (manySet_insert_rel hm param.id) hj]
  | letMemLoad valParam tokOut w addr off tokIn body =>
    intro manySet manyVars liveTok jpTree jpSigs hm hj
    unfold checkQttLinearCodeTree checkQttLinearCode
    simp only [checkManyArgTree_eq hm addr, hm tokOut.id,
      checkQttLinearCodeTree_eq body (manySet.insert valParam.id) (valParam.id :: manyVars)
        tokOut.id jpTree jpSigs (manySet_insert_rel hm valParam.id) hj]
  | letMemStore tokOut w addr off val tokIn body =>
    intro manySet manyVars liveTok jpTree jpSigs hm hj
    unfold checkQttLinearCodeTree checkQttLinearCode
    simp only [checkManyArgTree_eq hm addr, checkManyArgTree_eq hm val, hm tokOut.id,
      checkQttLinearCodeTree_eq body manySet manyVars tokOut.id jpTree jpSigs hm hj]
  | assertGuard cond lhs rhs errCode tok body =>
    intro manySet manyVars liveTok jpTree jpSigs hm hj
    unfold checkQttLinearCodeTree checkQttLinearCode
    simp only [checkManyArgTree_eq hm lhs, checkManyArgTree_eq hm rhs,
      checkQttLinearCodeTree_eq body manySet manyVars liveTok jpTree jpSigs hm hj]
  | jpDecl jpId params jpBody body =>
    intro manySet manyVars liveTok jpTree jpSigs hm hj
    unfold checkQttLinearCodeTree checkQttLinearCode
    rw [checkJpParamsTree_eq hm params]
    cases checkJpParams manyVars params with
    | none => rfl
    | some tokP =>
      simp only [
        checkQttLinearCodeTree_eq jpBody (insertManyParamIds manySet params)
          (manyParamIds params ++ manyVars) tokP jpTree jpSigs
          (manySet_insertParams_rel hm params) hj,
        checkQttLinearCodeTree_eq body manySet manyVars liveTok
          (jpTree.insert jpId params) ({ jpId, params, manyVars } :: jpSigs)
          hm (jpTree_insert_rel hj jpId params manyVars)]
  | jpLoop jpId params initArgs loopBody =>
    intro manySet manyVars liveTok jpTree jpSigs hm hj
    unfold checkQttLinearCodeTree checkQttLinearCode
    rw [checkJpParamsTree_eq hm params]
    cases checkJpParams manyVars params with
    | none => rfl
    | some tokP =>
      simp only [checkJpArgsTree_eq hm liveTok params initArgs,
        checkQttLinearCodeTree_eq loopBody (insertManyParamIds manySet params)
          (manyParamIds params ++ manyVars) tokP
          (jpTree.insert jpId params) ({ jpId, params, manyVars } :: jpSigs)
          (manySet_insertParams_rel hm params) (jpTree_insert_rel hj jpId params manyVars)]
  | jmp jpId args =>
    intro manySet manyVars liveTok jpTree jpSigs hm hj
    unfold checkQttLinearCodeTree checkQttLinearCode
    rw [hj jpId]
    cases jpSigs.find? (fun s => s.jpId == jpId) with
    | none => rfl
    | some sig => exact checkJpArgsTree_eq hm liveTok sig.params args
  | ifCond cond lhs rhs thenB elseB =>
    intro manySet manyVars liveTok jpTree jpSigs hm hj
    unfold checkQttLinearCodeTree checkQttLinearCode
    simp only [checkManyArgTree_eq hm lhs, checkManyArgTree_eq hm rhs,
      checkQttLinearCodeTree_eq thenB manySet manyVars liveTok jpTree jpSigs hm hj,
      checkQttLinearCodeTree_eq elseB manySet manyVars liveTok jpTree jpSigs hm hj]
  | casesTag scrut arms defArm =>
    intro manySet manyVars liveTok jpTree jpSigs hm hj
    unfold checkQttLinearCodeTree checkQttLinearCode
    simp only [checkManyArgTree_eq hm scrut,
      checkQttLinearArmsTree_eq arms manySet manyVars liveTok jpTree jpSigs hm hj,
      checkQttLinearCodeTree_eq defArm manySet manyVars liveTok jpTree jpSigs hm hj]
  | abortWith _ _ =>
    intro _ _ _ _ _ _ _; rfl
  | ret rv tok =>
    intro manySet manyVars liveTok jpTree jpSigs hm _
    unfold checkQttLinearCodeTree checkQttLinearCode
    rw [checkManyArgTree_eq hm rv]
termination_by structural c

private theorem checkQttLinearArmsTree_eq (arms : List (UInt64 × LcnfCode)) :
    ∀ (manySet : NatTreeSet) (manyVars : List Nat) (liveTok : Nat)
      (jpTree : JpParamTree) (jpSigs : List JpSig),
      (∀ id, manySet.contains id = manyVars.contains id) →
      (∀ id, jpTree[id]? = (jpSigs.find? (fun s => s.jpId == id)).map (·.params)) →
      checkQttLinearArmsTree manySet liveTok jpTree arms =
        checkQttLinearArms manyVars liveTok jpSigs arms := by
  cases arms with
  | nil => intro _ _ _ _ _ _ _; rfl
  | cons hd rest =>
    intro manySet manyVars liveTok jpTree jpSigs hm hj
    unfold checkQttLinearArmsTree checkQttLinearArms
    simp only [
      checkQttLinearCodeTree_eq hd.2 manySet manyVars liveTok jpTree jpSigs hm hj,
      checkQttLinearArmsTree_eq rest manySet manyVars liveTok jpTree jpSigs hm hj]
termination_by structural arms
end

@[csimp] theorem checkQttLinearCode_eq_linear :
    @Trjitt.Lcnf.checkQttLinearCode = @checkQttLinearCodeLinear := by
  funext manyVars liveTok jpSigs c
  unfold checkQttLinearCodeLinear
  exact (checkQttLinearCodeTree_eq c _ manyVars liveTok _ jpSigs
    (fun id => by rw [listToNatTreeSet_contains, Std.TreeSet.contains_emptyc, Bool.or_false])
    (jpSigsToParamTree_get? jpSigs)).symm

@[csimp] theorem checkQttLinearArms_eq_linear :
    @Trjitt.Lcnf.checkQttLinearArms = @checkQttLinearArmsLinear := by
  funext manyVars liveTok jpSigs arms
  unfold checkQttLinearArmsLinear
  exact (checkQttLinearArmsTree_eq arms _ manyVars liveTok _ jpSigs
    (fun id => by rw [listToNatTreeSet_contains, Std.TreeSet.contains_emptyc, Bool.or_false])
    (jpSigsToParamTree_get? jpSigs)).symm

@[csimp] theorem checkLinearToken_eq_linear :
    @Trjitt.Lcnf.checkLinearToken = @checkLinearTokenLinear := by
  funext tokId code manyVars
  unfold checkLinearToken checkLinearTokenLinear
  dsimp only
  have hm : ∀ id, (listToNatTreeSet ∅ manyVars).contains id = manyVars.contains id := fun id => by
    rw [listToNatTreeSet_contains, Std.TreeSet.contains_emptyc, Bool.or_false]
  rw [hm tokId, checkQttLinearCodeTree_eq code _ manyVars tokId ∅ [] hm
    (fun _ => by simp)]

@[csimp] theorem checkQttLinearFun_eq_linear :
    @Trjitt.Lcnf.checkQttLinearFun = @checkQttLinearFunLinear := by
  funext f
  unfold checkQttLinearFun checkQttLinearFunLinear
  have hnd : noDupNatLinear (f.params.map (·.id)) = noDupNat (f.params.map (·.id)) :=
    (congrFun noDupNat_eq_linear _).symm
  rw [hnd]
  split
  · cases uniqueOneParamId? f.params with
    | none => rfl
    | some tokId =>
      exact (checkQttLinearCodeTree_eq f.body _ (manyParamIds f.params) tokId ∅ []
        (fun id => by rw [insertManyParamIds_contains, Std.TreeSet.contains_emptyc, Bool.or_false])
        (fun _ => by simp)).symm
  · rfl

end LinearCheckLinear

/-! ## 4. `Trjitt.Lcnf.LowerToSbpf`: `@[csimp]` `O(N)` Flattening, Leaders, Liveness & Compiler -/

section LowerToSbpfLinear

/-! ### 4.1 Tail-Recursive `slotsLenLinear` & Single-Buffer `O(N)` `flattenInsnsLinear` -/

def slotsLenLoop (acc : Nat) : List Insn → Nat
  | []      => acc
  | i :: is => slotsLenLoop (acc + i.slots) is

def slotsLenLinear (code : List Insn) : Nat :=
  slotsLenLoop 0 code

private theorem slotsLenLoop_eq (acc : Nat) :
    ∀ (code : List Insn), slotsLenLoop acc code = acc + slotsLen code
  | []      => by simp [slotsLenLoop, slotsLen]
  | i :: is => by
    unfold slotsLenLoop slotsLen
    rw [slotsLenLoop_eq (acc + i.slots) is, Nat.add_assoc]

@[csimp] theorem slotsLen_eq_linear : @Trjitt.Lcnf.slotsLen = @slotsLenLinear := by
  funext code
  unfold slotsLenLinear
  rw [slotsLenLoop_eq, Nat.zero_add]

/-- Single-buffer tail-recursive instruction-slot flattener (zero `Array ++` suffix copies!). -/
def flattenInsnsLoop (acc : Array (Option Insn)) : List Insn → Array (Option Insn)
  | [] => acc
  | i :: is =>
    match i with
    | .lddw _ _ => flattenInsnsLoop ((acc.push (some i)).push none) is
    | _         => flattenInsnsLoop (acc.push (some i)) is

def flattenInsnsLinear (code : List Insn) : Array (Option Insn) :=
  flattenInsnsLoop (Array.emptyWithCapacity (slotsLenLinear code)) code

private theorem array_push_eq_append {α : Type} (acc : Array α) (x : α) :
    acc.push x = acc ++ #[x] := by
  simp

private theorem array_push_push_eq_append {α : Type} (acc : Array α) (x y : α) :
    (acc.push x).push y = acc ++ #[x, y] := by
  apply Array.ext'
  simp

private theorem flattenInsnsLoop_eq (acc : Array (Option Insn)) :
    ∀ (code : List Insn), flattenInsnsLoop acc code = acc ++ flattenInsns code
  | [] => by simp [flattenInsnsLoop, flattenInsns]
  | i :: is => by
    unfold flattenInsnsLoop flattenInsns insnSlotsArr
    cases i with
    | lddw dst imm =>
      dsimp only
      rw [flattenInsnsLoop_eq ((acc.push (some (.lddw dst imm))).push none) is,
          array_push_push_eq_append, Array.append_assoc]
    | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _
    | endian _ _ | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _
    | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _
    | callImm _ | callSyscall _ | callReg _ | exit =>
      dsimp only
      rw [flattenInsnsLoop_eq (acc.push _) is, array_push_eq_append, Array.append_assoc]

/-- **`@[csimp]` Universal `O(N)` Replacement for `LowerToSbpf.flattenInsns`:**
    Replaces `O(N^2)` `insnSlotsArr i ++ flattenInsns is` suffix copies with a single
    pre-sized `Array.emptyWithCapacity` + tail-recursive `Array.push` loop. -/
@[csimp] theorem flattenInsns_eq_flattenInsnsLinear :
    @Trjitt.Lcnf.flattenInsns = @flattenInsnsLinear := by
  funext code
  unfold flattenInsnsLinear
  rw [flattenInsnsLoop_eq, array_emptyWithCapacity_eq, Array.empty_append]

/-! ### 4.2 Tail-Recursive `computeLeadersLinear` & `buildVerifiedProgramLinear` -/

@[inline] private def markLeader (numSlots : Nat) (a : Array Bool) (p : Nat) : Array Bool :=
  if p < numSlots then a.set! p true else a

private def stepComputeLeader (insns : Array (Option Insn)) (k : Nat) (acc : Array Bool) : Array Bool :=
  let numSlots := insns.size
  if hk : k < numSlots then
    match insns[k] with
    | none => acc
    | some insn =>
      let mark (a : Array Bool) (p : Nat) : Array Bool :=
        if p < numSlots then a.set! p true else a
      match insn with
      | .ja off =>
        mark (mark acc (jumpTargetPc k off)) (k + 1)
      | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off
      | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
        mark (mark acc (jumpTargetPc k off)) (k + 1)
      | .callImm tgt =>
        mark (mark acc tgt) (k + 1)
      | .callSyscall _ | .callReg _ | .exit =>
        mark acc (k + 1)
      | _ => acc
  else acc

def computeLeadersLoop (insns : Array (Option Insn)) : Nat → Nat → Array Bool → Array Bool
  | 0, _, acc => acc
  | r + 1, cur, acc => computeLeadersLoop insns r (cur + 1) (stepComputeLeader insns cur acc)

def computeLeadersLinear (insns : Array (Option Insn)) : Array Bool :=
  let numSlots := insns.size
  let init := if numSlots > 0 then (Array.replicate numSlots false).set! 0 true else #[]
  computeLeadersLoop insns numSlots 0 init

private theorem computeLeaders_go_succ (insns : Array (Option Insn)) (k : Nat) (init : Array Bool) :
    Trjitt.Lcnf.computeLeaders.go insns (k + 1) init =
      stepComputeLeader insns k (Trjitt.Lcnf.computeLeaders.go insns k init) :=
  rfl

private theorem computeLeadersLoop_eq (insns : Array (Option Insn)) (init : Array Bool) :
    ∀ (rem cur : Nat),
      computeLeadersLoop insns rem cur (Trjitt.Lcnf.computeLeaders.go insns cur init) =
        Trjitt.Lcnf.computeLeaders.go insns (cur + rem) init
  | 0, cur => by simp [computeLeadersLoop]
  | r + 1, cur => by
    unfold computeLeadersLoop
    rw [← computeLeaders_go_succ insns cur init, computeLeadersLoop_eq insns init r (cur + 1)]
    congr 1; omega

@[csimp] theorem computeLeaders_eq_linear :
    @Trjitt.Lcnf.computeLeaders = @computeLeadersLinear := by
  funext insns
  unfold Trjitt.Lcnf.computeLeaders computeLeadersLinear
  dsimp only
  let init := if insns.size > 0 then (Array.replicate insns.size false).set! 0 true else #[]
  have h := computeLeadersLoop_eq insns init insns.size 0
  rw [Nat.zero_add] at h
  exact h.symm

def buildVerifiedProgramLinear (code : List Insn) : VerifiedProgram :=
  let insns := flattenInsnsLinear code
  let isLeader := computeLeadersLinear insns
  let (blocks, pcToBlock) := buildBlocks insns isLeader
  { version   := .v3
    entryPc   := 0
    numSlots  := insns.size
    insns
    isLeader
    blocks
    pcToBlock }

@[csimp] theorem buildVerifiedProgram_eq_linear :
    @Trjitt.Lcnf.buildVerifiedProgram = @buildVerifiedProgramLinear := by
  funext code
  unfold Trjitt.Lcnf.buildVerifiedProgram buildVerifiedProgramLinear
  rw [flattenInsns_eq_flattenInsnsLinear, computeLeaders_eq_linear]

/-! ### 4.3 Tail-Recursive `jpMapProtectedRegsLinear` & 7-Bit Register Bitmask Allocation -/

private def pushCapturedRegs (revAcc : List Reg) : RegMap → List Reg
  | [] => revAcc
  | (_, r) :: rest => pushCapturedRegs (r :: revAcc) rest

def jpMapProtectedRegsLoop (revAcc : List Reg) : JpMap → List Reg
  | [] => revAcc.reverse
  | jp :: rest => jpMapProtectedRegsLoop (pushCapturedRegs revAcc jp.capturedMap) rest

def jpMapProtectedRegsLinear (jpMap : JpMap) : List Reg :=
  jpMapProtectedRegsLoop [] jpMap

private theorem pushCapturedRegs_rev (revAcc : List Reg) :
    ∀ (m : RegMap), (pushCapturedRegs revAcc m).reverse = revAcc.reverse ++ m.map Prod.snd
  | [] => by simp [pushCapturedRegs]
  | (_, r) :: rest => by
    unfold pushCapturedRegs
    rw [pushCapturedRegs_rev (r :: revAcc) rest]
    simp [List.reverse_cons, List.append_assoc]

private theorem jpMapProtectedRegsLoop_eq (revAcc : List Reg) :
    ∀ (jpMap : JpMap),
      jpMapProtectedRegsLoop revAcc jpMap = revAcc.reverse ++ jpMapProtectedRegs jpMap
  | [] => by simp [jpMapProtectedRegsLoop, jpMapProtectedRegs]
  | jp :: rest => by
    unfold jpMapProtectedRegsLoop jpMapProtectedRegs
    rw [List.foldr_cons]
    change jpMapProtectedRegsLoop (pushCapturedRegs revAcc jp.capturedMap) rest =
      revAcc.reverse ++ (jp.capturedMap.map Prod.snd ++ jpMapProtectedRegs rest)
    rw [jpMapProtectedRegsLoop_eq _ rest, pushCapturedRegs_rev, List.append_assoc]

@[csimp] theorem jpMapProtectedRegs_eq_linear :
    @Trjitt.Lcnf.jpMapProtectedRegs = @jpMapProtectedRegsLinear := by
  funext jpMap
  unfold jpMapProtectedRegsLinear
  rw [jpMapProtectedRegsLoop_eq]; rfl

/-- Single-bit `UInt8` mask for user-allocatable sBPF registers `r0..r6` (`0` for `r ≥ 7`). -/
@[inline] def userRegBit (r : Reg) : UInt8 :=
  if r < 7 then (1 : UInt8) <<< r else 0

def regsBitmaskAux (m : UInt8) : List Reg → UInt8
  | []      => m
  | r :: rs => regsBitmaskAux (m ||| userRegBit r) rs

def regsBitmask (rs : List Reg) : UInt8 :=
  regsBitmaskAux 0 rs

def regMapBitmaskAux (m : UInt8) : RegMap → UInt8
  | []            => m
  | (_, r) :: rest => regMapBitmaskAux (m ||| userRegBit r) rest

@[inline] def allocFreeRegMask (mask : UInt8) : Option Reg :=
  if (mask &&& 1) == 0 then some 0
  else if (mask &&& 2) == 0 then some 1
  else if (mask &&& 4) == 0 then some 2
  else if (mask &&& 8) == 0 then some 3
  else if (mask &&& 16) == 0 then some 4
  else if (mask &&& 32) == 0 then some 5
  else if (mask &&& 64) == 0 then some 6
  else none

def allocFreeRegsMask : Nat → UInt8 → Option (List Reg)
  | 0, _ => some []
  | k + 1, mask => do
    let r ← allocFreeRegMask mask
    let rs ← allocFreeRegsMask k (mask ||| userRegBit r)
    return r :: rs

private theorem regsBitmaskAux_or (m : UInt8) :
    ∀ (rs : List Reg), regsBitmaskAux m rs = m ||| regsBitmask rs
  | [] => by simp [regsBitmaskAux, regsBitmask]
  | r :: rs => by
    change regsBitmaskAux (m ||| userRegBit r) rs = m ||| regsBitmaskAux (0 ||| userRegBit r) rs
    rw [regsBitmaskAux_or (m ||| userRegBit r) rs, regsBitmaskAux_or (0 ||| userRegBit r) rs]
    simp [UInt8.or_assoc]

private theorem regsBitmask_append (a b : List Reg) :
    regsBitmask (a ++ b) = regsBitmask a ||| regsBitmask b := by
  induction a with
  | nil => simp [regsBitmask, regsBitmaskAux]
  | cons r rs ih =>
    change regsBitmaskAux (0 ||| userRegBit r) (rs ++ b) =
      regsBitmaskAux (0 ||| userRegBit r) rs ||| regsBitmask b
    rw [regsBitmaskAux_or, regsBitmaskAux_or, ih]
    simp [UInt8.or_assoc]

private theorem regMapBitmaskAux_eq (m : UInt8) :
    ∀ (rm : RegMap), regMapBitmaskAux m rm = m ||| regsBitmask (rm.map Prod.snd)
  | [] => by simp [regMapBitmaskAux, regsBitmask, regsBitmaskAux]
  | (_, r) :: rest => by
    change regMapBitmaskAux (m ||| userRegBit r) rest =
      m ||| regsBitmaskAux (0 ||| userRegBit r) (rest.map Prod.snd)
    rw [regMapBitmaskAux_eq (m ||| userRegBit r) rest, regsBitmaskAux_or]
    simp [UInt8.or_assoc]

private theorem u8_eq_of_toNat {a b : UInt8} (h : a.toNat = b.toNat) : a = b :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem userRegBit_and_eq_zero_iff (r : Reg) (hr : r < 7) (x : Reg) :
    ((userRegBit x &&& userRegBit r) == 0) = !(r == x) := by
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by
    have : r.toNat < 7 := hr
    match hv : r.toNat with
    | 0 => left; exact u8_eq_of_toNat hv
    | 1 => right; left; exact u8_eq_of_toNat hv
    | 2 => right; right; left; exact u8_eq_of_toNat hv
    | 3 => right; right; right; left; exact u8_eq_of_toNat hv
    | 4 => right; right; right; right; left; exact u8_eq_of_toNat hv
    | 5 => right; right; right; right; right; left; exact u8_eq_of_toNat hv
    | 6 => right; right; right; right; right; right; exact u8_eq_of_toNat hv
    | n + 7 => omega
  by_cases hx : x < 7
  · have hx_cases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
      have : x.toNat < 7 := hx
      match hv : x.toNat with
      | 0 => left; exact u8_eq_of_toNat hv
      | 1 => right; left; exact u8_eq_of_toNat hv
      | 2 => right; right; left; exact u8_eq_of_toNat hv
      | 3 => right; right; right; left; exact u8_eq_of_toNat hv
      | 4 => right; right; right; right; left; exact u8_eq_of_toNat hv
      | 5 => right; right; right; right; right; left; exact u8_eq_of_toNat hv
      | 6 => right; right; right; right; right; right; exact u8_eq_of_toNat hv
      | n + 7 => omega
    rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hx_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hne : r ≠ x := fun h => hx (h ▸ hr)
    simp [userRegBit, hx, beq_eq_false_iff_ne.mpr hne]

private theorem u8_or_and_eq_zero (a b c : UInt8) :
    (((a ||| b) &&& c) == 0) = (((a &&& c) == 0) && ((b &&& c) == 0)) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h
    have hbv : (a.toBitVec ||| b.toBitVec) &&& c.toBitVec = 0#8 := congrArg UInt8.toBitVec h
    constructor <;> (apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi)
    · have := congrArg (fun v => v.getLsbD i) hbv
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at this ⊢
      cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> simp_all
    · have := congrArg (fun v => v.getLsbD i) hbv
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at this ⊢
      cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> simp_all
  · rintro ⟨h1, h2⟩
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb1 : (a.toBitVec &&& c.toBitVec).getLsbD i = (0#8).getLsbD i :=
      congrArg (fun v => v.toBitVec.getLsbD i) h1
    have hb2 : (b.toBitVec &&& c.toBitVec).getLsbD i = (0#8).getLsbD i :=
      congrArg (fun v => v.toBitVec.getLsbD i) h2
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb1 hb2
    simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases ha : a.toBitVec.getLsbD i <;> cases hb : b.toBitVec.getLsbD i <;> cases hc : c.toBitVec.getLsbD i <;>
      simp_all

private theorem regsBitmask_bit_zero_iff (r : Reg) (hr : r < 7) :
    ∀ (used : List Reg), ((regsBitmask used &&& userRegBit r) == 0) = !(used.contains r)
  | [] => by simp [regsBitmask, regsBitmaskAux]
  | x :: xs => by
    unfold regsBitmask regsBitmaskAux
    rw [regsBitmaskAux_or, u8_or_and_eq_zero, u8_or_and_eq_zero]
    simp only [UInt8.zero_and, beq_self_eq_true, Bool.true_and]
    rw [userRegBit_and_eq_zero_iff r hr x, regsBitmask_bit_zero_iff r hr xs,
        List.contains_cons, Bool.not_or]

private theorem allocFreeRegMask_eq (used : List Reg) :
    allocFreeRegMask (regsBitmask used) = allocFreeReg used := by
  unfold allocFreeRegMask allocFreeReg userRegs
  have h0 := regsBitmask_bit_zero_iff 0 (by decide) used
  have h1 := regsBitmask_bit_zero_iff 1 (by decide) used
  have h2 := regsBitmask_bit_zero_iff 2 (by decide) used
  have h3 := regsBitmask_bit_zero_iff 3 (by decide) used
  have h4 := regsBitmask_bit_zero_iff 4 (by decide) used
  have h5 := regsBitmask_bit_zero_iff 5 (by decide) used
  have h6 := regsBitmask_bit_zero_iff 6 (by decide) used
  change ((regsBitmask used &&& 1) == 0) = !(used.contains 0) at h0
  change ((regsBitmask used &&& 2) == 0) = !(used.contains 1) at h1
  change ((regsBitmask used &&& 4) == 0) = !(used.contains 2) at h2
  change ((regsBitmask used &&& 8) == 0) = !(used.contains 3) at h3
  change ((regsBitmask used &&& 16) == 0) = !(used.contains 4) at h4
  change ((regsBitmask used &&& 32) == 0) = !(used.contains 5) at h5
  change ((regsBitmask used &&& 64) == 0) = !(used.contains 6) at h6
  simp only [List.find?, h0, h1, h2, h3, h4, h5, h6]
  cases used.contains 0 <;> cases used.contains 1 <;> cases used.contains 2 <;>
    cases used.contains 3 <;> cases used.contains 4 <;> cases used.contains 5 <;>
    cases used.contains 6 <;> rfl

private theorem allocFreeRegsMask_eq :
    ∀ (k : Nat) (used : List Reg),
      allocFreeRegsMask k (regsBitmask used) = allocFreeRegs k used
  | 0, _ => rfl
  | k + 1, used => by
    unfold allocFreeRegsMask allocFreeRegs
    rw [allocFreeRegMask_eq used]
    cases hr : allocFreeReg used with
    | none => rfl
    | some r =>
      have hmask : (regsBitmask used ||| userRegBit r) = regsBitmask (r :: used) := by
        change regsBitmask used ||| userRegBit r = regsBitmaskAux (0 ||| userRegBit r) used
        rw [regsBitmaskAux_or]
        simp [UInt8.or_comm]
      simp only [bind, Option.bind, hmask, allocFreeRegsMask_eq k (r :: used)]

/-! ### 4.4 `O(N log N)` Top-Down `liveManyVarsLinear` (`@[csimp]` for `liveManyVars`, `liveManyVarsArms`) -/

def jpPairsToParamTree (jpParams : List (Nat × List LcnfParam)) : JpParamTree :=
  jpParams.foldr (fun p m => m.insert p.1 p.2) (∅ : JpParamTree)

private theorem jpPairsToParamTree_get? :
    ∀ (jpParams : List (Nat × List LcnfParam)) (id : Nat),
      (jpPairsToParamTree jpParams)[id]? = (jpParams.find? (fun p => p.1 == id)).map Prod.snd
  | [], id => by simp [jpPairsToParamTree]
  | p :: rest, id => by
    simp only [jpPairsToParamTree, List.foldr_cons, treeMap_getElem?_insert, List.find?]
    cases h : (p.1 == id) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact jpPairsToParamTree_get? rest id

mutual
def liveManyVarsAcc (jpTree : JpParamTree) (bound : NatTreeSet) (revAcc : List Nat) :
    LcnfCode → List Nat
  | .letVal p rhs body =>
    match p.qty with
    | .zero | .one => liveManyVarsAcc jpTree bound revAcc body
    | .many =>
      liveManyVarsAcc jpTree (bound.insert p.id) (pushRhsIfFree bound rhs revAcc) body
  | .letMemLoad vp _ _ addr _ _ body =>
    liveManyVarsAcc jpTree (bound.insert vp.id) (pushArgIfFree bound addr revAcc) body
  | .letMemStore _ _ addr _ val _ body =>
    let acc1 := pushArgIfFree bound val (pushArgIfFree bound addr revAcc)
    liveManyVarsAcc jpTree bound acc1 body
  | .assertGuard _ l r _ _ body =>
    let acc1 := pushArgIfFree bound r (pushArgIfFree bound l revAcc)
    liveManyVarsAcc jpTree bound acc1 body
  | .jpDecl jpId params jpBody body =>
    let acc1 := liveManyVarsAcc jpTree (insertManyParamIds bound params) revAcc jpBody
    liveManyVarsAcc (jpTree.insert jpId params) bound acc1 body
  | .jpLoop jpId params initArgs loopBody =>
    let acc1 := pushArgsIfFree bound (selectManyArgs params initArgs) revAcc
    liveManyVarsAcc (jpTree.insert jpId params) (insertManyParamIds bound params) acc1 loopBody
  | .jmp jpId args =>
    match jpTree[jpId]? with
    | some ps => pushArgsIfFree bound (selectManyArgs ps args) revAcc
    | none    => revAcc
  | .ifCond _ l r t f =>
    let acc1 := pushArgIfFree bound r (pushArgIfFree bound l revAcc)
    let acc2 := liveManyVarsAcc jpTree bound acc1 t
    liveManyVarsAcc jpTree bound acc2 f
  | .casesTag scrut arms defArm =>
    let acc1 := pushArgIfFree bound scrut revAcc
    let acc2 := liveManyVarsArmsAcc jpTree bound acc1 arms
    liveManyVarsAcc jpTree bound acc2 defArm
  | .abortWith _ _ => revAcc
  | .ret rv _ => pushArgIfFree bound rv revAcc
termination_by structural c => c

def liveManyVarsArmsAcc (jpTree : JpParamTree) (bound : NatTreeSet) (revAcc : List Nat) :
    List (UInt64 × LcnfCode) → List Nat
  | [] => revAcc
  | (_, arm) :: rest =>
    liveManyVarsArmsAcc jpTree bound (liveManyVarsAcc jpTree bound revAcc arm) rest
termination_by structural arms => arms
end

def liveManyVarsLinear (jpParams : List (Nat × List LcnfParam)) (c : LcnfCode) : List Nat :=
  (liveManyVarsAcc (jpPairsToParamTree jpParams) (∅ : NatTreeSet) [] c).reverse

def liveManyVarsArmsLinear (jpParams : List (Nat × List LcnfParam))
    (arms : List (UInt64 × LcnfCode)) : List Nat :=
  (liveManyVarsArmsAcc (jpPairsToParamTree jpParams) (∅ : NatTreeSet) [] arms).reverse

private theorem filter_removeVars_manyParams (bound : NatTreeSet) (ps : List LcnfParam) (xs : List Nat) :
    (removeVars (manyParamIds ps) xs).filter (fun id => !bound.contains id) =
      xs.filter (fun id => !(insertManyParamIds bound ps).contains id) := by
  unfold removeVars
  rw [List.filter_filter]
  apply List.filter_congr
  intro id _
  rw [insertManyParamIds_contains, Bool.not_or, Bool.and_comm]

private theorem jpPairsTree_insert_rel {jpTree : JpParamTree}
    {jpParams : List (Nat × List LcnfParam)}
    (hj : ∀ id, jpTree[id]? = (jpParams.find? (fun p => p.1 == id)).map Prod.snd)
    (jpId : Nat) (params : List LcnfParam) :
    ∀ id, (jpTree.insert jpId params)[id]? =
      (((jpId, params) :: jpParams).find? (fun p => p.1 == id)).map Prod.snd := by
  intro id
  rw [treeMap_getElem?_insert]
  simp only [List.find?]
  cases h : (jpId == id) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hj id

mutual
private theorem liveManyVarsAcc_rev (c : LcnfCode) :
    ∀ (jpTree : JpParamTree) (jpParams : List (Nat × List LcnfParam))
      (bound : NatTreeSet) (revAcc : List Nat),
      (∀ id, jpTree[id]? = (jpParams.find? (fun p => p.1 == id)).map Prod.snd) →
      (liveManyVarsAcc jpTree bound revAcc c).reverse =
        revAcc.reverse ++ (liveManyVars jpParams c).filter (fun id => !bound.contains id) := by
  cases c with
  | letVal p rhs body =>
    intro jpTree jpParams bound revAcc hj
    unfold liveManyVarsAcc liveManyVars
    cases p.qty with
    | zero | one =>
      exact liveManyVarsAcc_rev body jpTree jpParams bound revAcc hj
    | many =>
      rw [liveManyVarsAcc_rev body jpTree jpParams (bound.insert p.id) _ hj,
          pushRhsIfFree_rev, List.filter_append, filter_removeVars_insert1, List.append_assoc]
  | letMemLoad vp tp w addr off tokIn body =>
    intro jpTree jpParams bound revAcc hj
    unfold liveManyVarsAcc liveManyVars
    rw [liveManyVarsAcc_rev body jpTree jpParams (bound.insert vp.id) _ hj,
        pushArgIfFree_rev, List.filter_append, filter_removeVars_insert1, List.append_assoc]
  | letMemStore tp w addr off val tokIn body =>
    intro jpTree jpParams bound revAcc hj
    unfold liveManyVarsAcc liveManyVars
    rw [liveManyVarsAcc_rev body jpTree jpParams bound _ hj,
        pushArgIfFree_rev, pushArgIfFree_rev,
        List.filter_append, List.filter_append]
    simp only [List.append_assoc]
  | assertGuard cond l r errCode tok body =>
    intro jpTree jpParams bound revAcc hj
    unfold liveManyVarsAcc liveManyVars
    rw [liveManyVarsAcc_rev body jpTree jpParams bound _ hj,
        pushArgIfFree_rev, pushArgIfFree_rev,
        List.filter_append, List.filter_append]
    simp only [List.append_assoc]
  | jpDecl jpId params jpBody body =>
    intro jpTree jpParams bound revAcc hj
    unfold liveManyVarsAcc liveManyVars
    rw [liveManyVarsAcc_rev body (jpTree.insert jpId params) ((jpId, params) :: jpParams) bound _
          (jpPairsTree_insert_rel hj jpId params),
        liveManyVarsAcc_rev jpBody jpTree jpParams (insertManyParamIds bound params) revAcc hj,
        List.filter_append, filter_removeVars_manyParams, List.append_assoc]
  | jpLoop jpId params initArgs loopBody =>
    intro jpTree jpParams bound revAcc hj
    unfold liveManyVarsAcc liveManyVars
    rw [liveManyVarsAcc_rev loopBody (jpTree.insert jpId params) ((jpId, params) :: jpParams)
          (insertManyParamIds bound params) _ (jpPairsTree_insert_rel hj jpId params),
        pushArgsIfFree_rev, List.filter_append, filter_removeVars_manyParams, List.append_assoc]
  | jmp jpId args =>
    intro jpTree jpParams bound revAcc hj
    unfold liveManyVarsAcc liveManyVars
    rw [hj jpId]
    cases jpParams.find? (fun p => p.1 == jpId) with
    | none => simp
    | some p => exact pushArgsIfFree_rev bound (selectManyArgs p.2 args) revAcc
  | ifCond cond l r t f =>
    intro jpTree jpParams bound revAcc hj
    unfold liveManyVarsAcc liveManyVars
    rw [liveManyVarsAcc_rev f jpTree jpParams bound _ hj,
        liveManyVarsAcc_rev t jpTree jpParams bound _ hj,
        pushArgIfFree_rev, pushArgIfFree_rev,
        List.filter_append, List.filter_append, List.filter_append]
    simp only [List.append_assoc]
  | casesTag scrut arms defArm =>
    intro jpTree jpParams bound revAcc hj
    unfold liveManyVarsAcc liveManyVars
    rw [liveManyVarsAcc_rev defArm jpTree jpParams bound _ hj,
        liveManyVarsArmsAcc_rev arms jpTree jpParams bound _ hj,
        pushArgIfFree_rev, List.filter_append, List.filter_append]
    simp only [List.append_assoc]
  | abortWith _ _ =>
    intro _ _ _ _ _; simp [liveManyVarsAcc, liveManyVars]
  | ret rv _ =>
    intro _ _ bound revAcc _
    unfold liveManyVarsAcc liveManyVars
    exact pushArgIfFree_rev bound rv revAcc
termination_by structural c

private theorem liveManyVarsArmsAcc_rev (arms : List (UInt64 × LcnfCode)) :
    ∀ (jpTree : JpParamTree) (jpParams : List (Nat × List LcnfParam))
      (bound : NatTreeSet) (revAcc : List Nat),
      (∀ id, jpTree[id]? = (jpParams.find? (fun p => p.1 == id)).map Prod.snd) →
      (liveManyVarsArmsAcc jpTree bound revAcc arms).reverse =
        revAcc.reverse ++ (liveManyVarsArms jpParams arms).filter (fun id => !bound.contains id) := by
  cases arms with
  | nil => intro _ _ _ _ _; simp [liveManyVarsArmsAcc, liveManyVarsArms]
  | cons hd rest =>
    intro jpTree jpParams bound revAcc hj
    unfold liveManyVarsArmsAcc liveManyVarsArms
    rw [liveManyVarsArmsAcc_rev rest jpTree jpParams bound _ hj,
        liveManyVarsAcc_rev hd.2 jpTree jpParams bound revAcc hj,
        List.filter_append, List.append_assoc]
termination_by structural arms
end

@[csimp] theorem liveManyVars_eq_linear :
    @Trjitt.Lcnf.liveManyVars = @liveManyVarsLinear := by
  funext jpParams c
  unfold liveManyVarsLinear
  rw [liveManyVarsAcc_rev c _ jpParams (∅ : NatTreeSet) [] (jpPairsToParamTree_get? jpParams)]
  have hf : (liveManyVars jpParams c).filter (fun id => !(∅ : NatTreeSet).contains id) =
      liveManyVars jpParams c := by
    induction liveManyVars jpParams c with
    | nil => rfl
    | cons x xs ih => simp [Std.TreeSet.contains_emptyc]
  rw [hf]; rfl

@[csimp] theorem liveManyVarsArms_eq_linear :
    @Trjitt.Lcnf.liveManyVarsArms = @liveManyVarsArmsLinear := by
  funext jpParams arms
  unfold liveManyVarsArmsLinear
  rw [liveManyVarsArmsAcc_rev arms _ jpParams (∅ : NatTreeSet) [] (jpPairsToParamTree_get? jpParams)]
  have hf : (liveManyVarsArms jpParams arms).filter (fun id => !(∅ : NatTreeSet).contains id) =
      liveManyVarsArms jpParams arms := by
    induction liveManyVarsArms jpParams arms with
    | nil => rfl
    | cons x xs ih => simp [Std.TreeSet.contains_emptyc]
  rw [hf]; rfl

/-! ### 4.5 `O(N)` Bottom-Up Liveness Annotation + Single-Array `compileCodeLinear` (`O(N^3)` → `O(N)`) -/

/-- Liveness-annotated `LcnfCode` produced by a single bottom-up `O(N)` pass so `emitAnnCode`
    NEVER re-traverses `body` with `liveManyVars` at every `letVal`/`letMemLoad`/`jpDecl`/`jpLoop`! -/
inductive AnnCode where
  | letVal      (param : LcnfParam) (rhs : LcnfLetRhs) (bodyLive : NatTreeSet) (body : AnnCode)
  | letMemLoad  (valParam : LcnfParam) (tokOut : LcnfParam)
                (w : MemWidth) (addr : LcnfArg) (off : Int16) (tokIn : LcnfArg)
                (bodyLive : NatTreeSet) (body : AnnCode)
  | letMemStore (tokOut : LcnfParam)
                (w : MemWidth) (addr : LcnfArg) (off : Int16) (val : LcnfArg) (tokIn : LcnfArg)
                (body : AnnCode)
  | assertGuard (cond : JmpCond) (lhs rhs : LcnfArg) (errCode : UInt64)
                (tok : LcnfArg) (body : AnnCode)
  | jpDecl      (jpId : Nat) (params : List LcnfParam)
                (jpLive : NatTreeSet) (bodyJoin : Bool) (jpBody : AnnCode) (body : AnnCode)
  | jpLoop      (jpId : Nat) (params : List LcnfParam) (initArgs : List LcnfArg)
                (loopLive : NatTreeSet) (loopBody : AnnCode)
  | jmp         (jpId : Nat) (args : List LcnfArg)
  | ifCond      (cond : JmpCond) (lhs rhs : LcnfArg) (thenBranch elseBranch : AnnCode)
  | casesTag    (scrut : LcnfArg) (arms : List (UInt64 × AnnCode)) (defaultArm : AnnCode)
  | abortWith   (errCode : UInt64) (tok : LcnfArg)
  | ret         (retVal : LcnfArg) (tok : LcnfArg)

@[inline] private def insertArgLive (s : NatTreeSet) : LcnfArg → NatTreeSet
  | .var id => s.insert id
  | _ => s

@[inline] private def insertRhsLive (s : NatTreeSet) : LcnfLetRhs → NatTreeSet
  | .arg a        => insertArgLive s a
  | .primOp _ l r => insertArgLive (insertArgLive s l) r
  | .endian _ a   => insertArgLive s a
  | .erasedProof  => s

private def insertArgsLive (s : NatTreeSet) : List LcnfArg → NatTreeSet
  | [] => s
  | a :: rest => insertArgsLive (insertArgLive s a) rest

private def eraseManyParams (s : NatTreeSet) : List LcnfParam → NatTreeSet
  | [] => s
  | p :: ps =>
    if p.qty == .many then eraseManyParams (s.erase p.id) ps
    else eraseManyParams s ps

private theorem insertArgLive_contains (s : NatTreeSet) (a : LcnfArg) (id : Nat) :
    (insertArgLive s a).contains id = ((argVars a).contains id || s.contains id) := by
  cases a with
  | var v =>
    unfold insertArgLive argVars
    rw [treeSet_contains_insert, List.contains_cons, List.contains_nil, Bool.or_false]
    have hcomm : (v == id) = (id == v) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact eq_comm
    rw [hcomm]
  | litU64 _ => simp [insertArgLive, argVars]
  | erased => simp [insertArgLive, argVars]

private theorem insertRhsLive_contains (s : NatTreeSet) (rhs : LcnfLetRhs) (id : Nat) :
    (insertRhsLive s rhs).contains id = ((rhsVars rhs).contains id || s.contains id) := by
  cases rhs with
  | arg a => exact insertArgLive_contains s a id
  | primOp _ l r =>
    unfold insertRhsLive rhsVars
    rw [insertArgLive_contains, insertArgLive_contains, list_contains_append]
    cases (argVars l).contains id <;> cases (argVars r).contains id <;> cases s.contains id <;> rfl
  | endian _ a => exact insertArgLive_contains s a id
  | erasedProof => simp [insertRhsLive, rhsVars]

private theorem insertArgsLive_contains (s : NatTreeSet) :
    ∀ (args : List LcnfArg) (id : Nat),
      (insertArgsLive s args).contains id = ((argsVars args).contains id || s.contains id)
  | [], id => by simp [insertArgsLive, argsVars]
  | a :: rest, id => by
    unfold insertArgsLive argsVars
    rw [insertArgsLive_contains (insertArgLive s a) rest id, insertArgLive_contains,
        list_contains_append]
    cases (argVars a).contains id <;> cases (argsVars rest).contains id <;> cases s.contains id <;> rfl

private theorem eraseManyParams_contains (s : NatTreeSet) :
    ∀ (ps : List LcnfParam) (id : Nat),
      (eraseManyParams s ps).contains id = (!(manyParamIds ps).contains id && s.contains id)
  | [], id => by simp [eraseManyParams, manyParamIds, manyParams]
  | p :: ps, id => by
    unfold eraseManyParams
    cases hq : p.qty with
    | many =>
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [eraseManyParams_contains (s.erase p.id) ps id, treeSet_contains_erase]
      simp only [manyParamIds, manyParams, List.filter_cons, hq, beq_self_eq_true, ↓reduceIte,
        List.map_cons, List.contains_cons, Bool.not_or, bne]
      have hcomm : (p.id == id) = (id == p.id) := by
        rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact eq_comm
      rw [hcomm]
      cases ((ps.filter (fun p => p.qty == .many)).map (·.id)).contains id <;>
        cases (id == p.id) <;> cases s.contains id <;> rfl
    | zero =>
      have hzm : (LcnfQty.zero == LcnfQty.many) = false := by decide
      simp only [hzm, Bool.false_eq_true, ↓reduceIte]
      rw [eraseManyParams_contains s ps id]
      change (!(manyParamIds ps).contains id && s.contains id) =
        (!((List.filter (fun p => p.qty == .many) (p :: ps)).map (·.id)).contains id && s.contains id)
      simp only [List.filter_cons, hq, hzm, Bool.false_eq_true, ↓reduceIte, manyParamIds, manyParams]
    | one =>
      have hom : (LcnfQty.one == LcnfQty.many) = false := by decide
      simp only [hom, Bool.false_eq_true, ↓reduceIte]
      rw [eraseManyParams_contains s ps id]
      change (!(manyParamIds ps).contains id && s.contains id) =
        (!((List.filter (fun p => p.qty == .many) (p :: ps)).map (·.id)).contains id && s.contains id)
      simp only [List.filter_cons, hq, hom, Bool.false_eq_true, ↓reduceIte, manyParamIds, manyParams]

private theorem removeVars_contains (bound xs : List Nat) (id : Nat) :
    (removeVars bound xs).contains id = (!(bound.contains id) && xs.contains id) := by
  unfold removeVars
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons, List.contains_cons]
    cases hbx : bound.contains x with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih]
      cases hEq : (id == x) with
      | true =>
        have : id = x := beq_iff_eq.mp hEq
        subst this
        simp only [hbx, Bool.not_true, Bool.false_and]
      | false => simp only [Bool.false_or]
    | false =>
      simp only [Bool.not_false, ↓reduceIte, List.contains_cons, ih]
      cases hEq : (id == x) with
      | true =>
        have : id = x := beq_iff_eq.mp hEq
        subst this
        simp only [hbx, Bool.not_false, Bool.true_or, Bool.true_and]
      | false => simp only [Bool.false_or]

mutual
/-- Single-pass bottom-up live-variable annotator (`O(N)` for bounded live sets, `O(N log S)` worst case). -/
def annotateLive (jpTree : JpParamTree) : LcnfCode → AnnCode × NatTreeSet
  | .letVal p rhs body =>
    let (annB, liveB) := annotateLive jpTree body
    match p.qty with
    | .zero | .one => (.letVal p rhs ∅ annB, liveB)
    | .many =>
      let liveHere := insertRhsLive (liveB.erase p.id) rhs
      (.letVal p rhs liveB annB, liveHere)
  | .letMemLoad vp tp w addr off tokIn body =>
    let (annB, liveB) := annotateLive jpTree body
    let liveHere := insertArgLive (liveB.erase vp.id) addr
    (.letMemLoad vp tp w addr off tokIn liveB annB, liveHere)
  | .letMemStore tp w addr off val tokIn body =>
    let (annB, liveB) := annotateLive jpTree body
    let liveHere := insertArgLive (insertArgLive liveB addr) val
    (.letMemStore tp w addr off val tokIn annB, liveHere)
  | .assertGuard cond l r errCode tok body =>
    let (annB, liveB) := annotateLive jpTree body
    let liveHere := insertArgLive (insertArgLive liveB l) r
    (.assertGuard cond l r errCode tok annB, liveHere)
  | .jpDecl jpId params jpBody body =>
    let (annJp, liveJpRaw) := annotateLive jpTree jpBody
    let jpLive := eraseManyParams liveJpRaw params
    let (annB, liveB) := annotateLive (jpTree.insert jpId params) body
    (.jpDecl jpId params jpLive (hasJoin body) annJp annB, jpLive ∪ liveB)
  | .jpLoop jpId params initArgs loopBody =>
    let (annL, liveLRaw) := annotateLive (jpTree.insert jpId params) loopBody
    let loopLive := eraseManyParams liveLRaw params
    let liveHere := insertArgsLive loopLive (selectManyArgs params initArgs)
    (.jpLoop jpId params initArgs loopLive annL, liveHere)
  | .jmp jpId args =>
    let live := match jpTree[jpId]? with
      | some ps => insertArgsLive ∅ (selectManyArgs ps args)
      | none    => ∅
    (.jmp jpId args, live)
  | .ifCond cond l r t f =>
    let (annT, liveT) := annotateLive jpTree t
    let (annF, liveF) := annotateLive jpTree f
    let liveHere := insertArgLive (insertArgLive (liveT ∪ liveF) l) r
    (.ifCond cond l r annT annF, liveHere)
  | .casesTag scrut arms defArm =>
    let (annArms, liveArms) := annotateLiveArms jpTree arms
    let (annDef, liveDef) := annotateLive jpTree defArm
    let liveHere := insertArgLive (liveArms ∪ liveDef) scrut
    (.casesTag scrut annArms annDef, liveHere)
  | .abortWith errCode tok =>
    (.abortWith errCode tok, ∅)
  | .ret rv tok =>
    (.ret rv tok, insertArgLive ∅ rv)
termination_by structural c => c

def annotateLiveArms (jpTree : JpParamTree) :
    List (UInt64 × LcnfCode) → List (UInt64 × AnnCode) × NatTreeSet
  | [] => ([], ∅)
  | (tag, arm) :: rest =>
    let (annArm, liveArm) := annotateLive jpTree arm
    let (annRest, liveRest) := annotateLiveArms jpTree rest
    ((tag, annArm) :: annRest, liveArm ∪ liveRest)
termination_by structural arms => arms
end

mutual
private theorem annotateLive_set_eq (c : LcnfCode) :
    ∀ (jpTree : JpParamTree) (jpParams : List (Nat × List LcnfParam)),
      (∀ id, jpTree[id]? = (jpParams.find? (fun p => p.1 == id)).map Prod.snd) →
      ∀ id, (annotateLive jpTree c).2.contains id = (liveManyVars jpParams c).contains id := by
  cases c with
  | letVal p rhs body =>
    intro jpTree jpParams hj id
    unfold annotateLive liveManyVars
    dsimp only
    cases p.qty with
    | zero | one =>
      exact annotateLive_set_eq body jpTree jpParams hj id
    | many =>
      dsimp only
      rw [insertRhsLive_contains, treeSet_contains_erase,
          annotateLive_set_eq body jpTree jpParams hj id,
          list_contains_append, removeVars_contains]
      have hcomm : (p.id == id) = (id == p.id) := by
        rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact eq_comm
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, bne, hcomm]
  | letMemLoad vp tp w addr off tokIn body =>
    intro jpTree jpParams hj id
    unfold annotateLive liveManyVars
    dsimp only
    rw [insertArgLive_contains, treeSet_contains_erase,
        annotateLive_set_eq body jpTree jpParams hj id,
        list_contains_append, removeVars_contains]
    have hcomm : (vp.id == id) = (id == vp.id) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact eq_comm
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, bne, hcomm]
  | letMemStore tp w addr off val tokIn body =>
    intro jpTree jpParams hj id
    unfold annotateLive liveManyVars
    dsimp only
    rw [insertArgLive_contains, insertArgLive_contains,
        annotateLive_set_eq body jpTree jpParams hj id,
        list_contains_append, list_contains_append]
    cases (argVars addr).contains id <;> cases (argVars val).contains id <;>
      cases (liveManyVars jpParams body).contains id <;> rfl
  | assertGuard cond l r errCode tok body =>
    intro jpTree jpParams hj id
    unfold annotateLive liveManyVars
    dsimp only
    rw [insertArgLive_contains, insertArgLive_contains,
        annotateLive_set_eq body jpTree jpParams hj id,
        list_contains_append, list_contains_append]
    cases (argVars l).contains id <;> cases (argVars r).contains id <;>
      cases (liveManyVars jpParams body).contains id <;> rfl
  | jpDecl jpId params jpBody body =>
    intro jpTree jpParams hj id
    unfold annotateLive liveManyVars
    dsimp only
    rw [treeSet_contains_union, eraseManyParams_contains,
        annotateLive_set_eq jpBody jpTree jpParams hj id,
        annotateLive_set_eq body (jpTree.insert jpId params) ((jpId, params) :: jpParams)
          (jpPairsTree_insert_rel hj jpId params) id,
        list_contains_append, removeVars_contains]
  | jpLoop jpId params initArgs loopBody =>
    intro jpTree jpParams hj id
    unfold annotateLive liveManyVars
    dsimp only
    rw [insertArgsLive_contains, eraseManyParams_contains,
        annotateLive_set_eq loopBody (jpTree.insert jpId params) ((jpId, params) :: jpParams)
          (jpPairsTree_insert_rel hj jpId params) id,
        list_contains_append, removeVars_contains]
  | jmp jpId args =>
    intro jpTree jpParams hj id
    unfold annotateLive liveManyVars
    dsimp only
    rw [hj jpId]
    cases jpParams.find? (fun p => p.1 == jpId) with
    | none => simp [Std.TreeSet.contains_emptyc]
    | some p =>
      simp only [Option.map_some]
      rw [insertArgsLive_contains, Std.TreeSet.contains_emptyc, Bool.or_false]
  | ifCond cond l r t f =>
    intro jpTree jpParams hj id
    unfold annotateLive liveManyVars
    dsimp only
    rw [insertArgLive_contains, insertArgLive_contains, treeSet_contains_union,
        annotateLive_set_eq t jpTree jpParams hj id,
        annotateLive_set_eq f jpTree jpParams hj id,
        list_contains_append, list_contains_append, list_contains_append]
    cases (argVars l).contains id <;> cases (argVars r).contains id <;>
      cases (liveManyVars jpParams t).contains id <;> cases (liveManyVars jpParams f).contains id <;> rfl
  | casesTag scrut arms defArm =>
    intro jpTree jpParams hj id
    unfold annotateLive liveManyVars
    dsimp only
    rw [insertArgLive_contains, treeSet_contains_union,
        annotateLiveArms_set_eq arms jpTree jpParams hj id,
        annotateLive_set_eq defArm jpTree jpParams hj id,
        list_contains_append, list_contains_append]
    cases (argVars scrut).contains id <;> cases (liveManyVarsArms jpParams arms).contains id <;>
      cases (liveManyVars jpParams defArm).contains id <;> rfl
  | abortWith _ _ =>
    intro _ _ _ _; simp [annotateLive, liveManyVars, Std.TreeSet.contains_emptyc]
  | ret rv _ =>
    intro _ _ _ id
    unfold annotateLive liveManyVars
    dsimp only
    rw [insertArgLive_contains, Std.TreeSet.contains_emptyc, Bool.or_false]
termination_by structural c

private theorem annotateLiveArms_set_eq (arms : List (UInt64 × LcnfCode)) :
    ∀ (jpTree : JpParamTree) (jpParams : List (Nat × List LcnfParam)),
      (∀ id, jpTree[id]? = (jpParams.find? (fun p => p.1 == id)).map Prod.snd) →
      ∀ id, (annotateLiveArms jpTree arms).2.contains id = (liveManyVarsArms jpParams arms).contains id := by
  cases arms with
  | nil => intro _ _ _ _; simp [annotateLiveArms, liveManyVarsArms, Std.TreeSet.contains_emptyc]
  | cons hd rest =>
    intro jpTree jpParams hj id
    unfold annotateLiveArms liveManyVarsArms
    dsimp only
    rw [treeSet_contains_union,
        annotateLive_set_eq hd.2 jpTree jpParams hj id,
        annotateLiveArms_set_eq rest jpTree jpParams hj id,
        list_contains_append]
termination_by structural arms
end

abbrev CompiledJpTree := Std.TreeMap Nat CompiledJp compare

def jpMapToCompiledTree (jpMap : JpMap) : CompiledJpTree :=
  jpMap.foldr (fun jp m => m.insert jp.jpId jp) (∅ : CompiledJpTree)

private theorem jpMapToCompiledTree_get? :
    ∀ (jpMap : JpMap) (id : Nat),
      (jpMapToCompiledTree jpMap)[id]? = jpMap.find? (fun j => j.jpId == id)
  | [], id => by simp [jpMapToCompiledTree]
  | jp :: rest, id => by
    simp only [jpMapToCompiledTree, List.foldr_cons, treeMap_getElem?_insert, List.find?]
    cases h : (jp.jpId == id) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact jpMapToCompiledTree_get? rest id

private theorem compiledJpTree_insert_rel {jpTree : CompiledJpTree} {jpMap : JpMap}
    (hj : ∀ id, jpTree[id]? = jpMap.find? (fun j => j.jpId == id)) (cjp : CompiledJp) :
    ∀ id, (jpTree.insert cjp.jpId cjp)[id]? = (cjp :: jpMap).find? (fun j => j.jpId == id) := by
  intro id
  rw [treeMap_getElem?_insert]
  simp only [List.find?]
  cases h : (cjp.jpId == id) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hj id

private theorem jpMapToParams_find? :
    ∀ (jpMap : JpMap) (id : Nat),
      ((jpMapToParams jpMap).find? (fun p => p.1 == id)).map Prod.snd =
        (jpMap.find? (fun j => j.jpId == id)).map (·.params)
  | [], _ => rfl
  | jp :: rest, id => by
    simp only [jpMapToParams, List.map_cons, List.find?]
    cases h : (jp.jpId == id) with
    | true => simp
    | false => exact jpMapToParams_find? rest id

private theorem sizeOf_lcnfArg_pos (a : LcnfArg) : 0 < sizeOf a := by
  cases a <;> simp <;> omega

mutual
/-- Single-buffer `O(N)` compiler over liveness-annotated `AnnCode`:
    - Zero `liveManyVars` re-traversals (`bodyLive` / `jpLive` / `loopLive` precomputed once!).
    - Zero `jpMapProtectedRegs` scans (`protMask : UInt8` maintained incrementally in `O(1)`).
    - Zero `List ++` or `slotsLen` rescans (single RC=1 `Array Insn` + in-place `set!` branch patching!). -/
def emitAnnCode (regMap : RegMap) (jpTree : CompiledJpTree) (protMask : UInt8) (fall : Option Nat)
    (pc : Nat) (acc : Array Insn) :
    AnnCode → Except CompileError (Array Insn × Nat)
  | .letVal param rhs bodyLive body =>
    match param.qty with
    | .zero | .one =>
      emitAnnCode regMap jpTree protMask fall pc acc body
    | .many => do
      let pruned := regMap.filter (fun p => p.1 != param.id && bodyLive.contains p.1)
      let usedMask := regMapBitmaskAux protMask pruned
      let some dst := allocFreeRegMask usedMask | throw .outOfRegisters
      let rhsInsns ← emitManyRhs regMap dst rhs
      let acc1 := pushList acc rhsInsns
      let pc1 := pc + slotsLenLinear rhsInsns
      emitAnnCode ((param.id, dst) :: pruned) jpTree protMask fall pc1 acc1 body
  | .letMemLoad valParam tokOut w addr off _ bodyLive body => do
    if valParam.qty != .many || tokOut.qty != .one then throw .illTyped
    let pruned := regMap.filter (fun p => p.1 != valParam.id && bodyLive.contains p.1)
    let usedMask := regMapBitmaskAux protMask pruned
    let some dst := allocFreeRegMask usedMask | throw .outOfRegisters
    let loadInsns ←
      match addr with
      | .var aId =>
        match regMapLookup regMap aId with
        | none      => throw (.unboundVar aId)
        | some rAdd => pure [.ldx w dst rAdd off]
      | .litU64 v => pure (emitLoadU64 8 v ++ [.ldx w dst 8 off])
      | .erased   => throw .illTyped
    let acc1 := pushList acc loadInsns
    let pc1 := pc + slotsLenLinear loadInsns
    emitAnnCode ((valParam.id, dst) :: pruned) jpTree protMask fall pc1 acc1 body
  | .letMemStore tokOut w addr off val _ body => do
    if tokOut.qty != .one then throw .illTyped
    let (addrPre, rAddr) ←
      match addr with
      | .var aId =>
        match regMapLookup regMap aId with
        | none    => throw (.unboundVar aId)
        | some rA => pure ([], rA)
      | .litU64 v => pure (emitLoadU64 8 v, (8 : Reg))
      | .erased   => throw .illTyped
    let (valPre, rVal) ←
      match val with
      | .var vId =>
        match regMapLookup regMap vId with
        | none    => throw (.unboundVar vId)
        | some rV => pure ([], rV)
      | .litU64 v => pure (emitLoadU64 9 v, (9 : Reg))
      | .erased   => throw .illTyped
    let storeInsns := addrPre ++ valPre ++ [.stx w rAddr rVal off]
    let acc1 := pushList acc storeInsns
    let pc1 := pc + slotsLenLinear storeInsns
    emitAnnCode regMap jpTree protMask fall pc1 acc1 body
  | .assertGuard cond lhs rhs errCode _ body => do
    let (pre, rL, src) ← emitCmpOperands regMap lhs rhs
    let abortSeq := emitLoadU64 0 errCode ++ [.exit]
    let off ← checkedInt16Off (slotsLenLinear abortSeq : Int)
    let prefixInsns := pre ++ [jccInsn cond rL off src] ++ abortSeq
    let acc1 := pushList acc prefixInsns
    let pc1 := pc + slotsLenLinear prefixInsns
    emitAnnCode regMap jpTree protMask fall pc1 acc1 body
  | .jpDecl jpId params jpLive bodyJoin jpBody body => do
    let capturedMap := regMap.filter (fun p => jpLive.contains p.1)
    let usedMask := regMapBitmaskAux protMask capturedMap
    let mIds := manyParamIds params
    let some paramRegs := allocFreeRegsMask mIds.length usedMask | throw .outOfRegisters
    let jpRegMap := mIds.zip paramRegs ++ capturedMap
    if bodyJoin then
      let jaIdx := acc.size
      let acc0 := acc.push (.ja 0)
      let pcJp := pc + 1
      let (acc1, pcBody) ← emitAnnCode jpRegMap jpTree protMask none pcJp acc0 jpBody
      let jpSlots := pcBody - pcJp
      let offOver ← checkedInt16Off (jpSlots : Int)
      let acc2 := acc1.set! jaIdx (.ja offOver)
      let cjp : CompiledJp :=
        { jpId, targetPc := pcJp, params, paramRegs, capturedMap }
      emitAnnCode regMap (jpTree.insert jpId cjp) usedMask (fallUnder jpId fall) pcBody acc2 body
    else
      let cjp0 : CompiledJp := { jpId, targetPc := pc, params, paramRegs, capturedMap }
      let (_, pcProbe) ← emitAnnCode regMap (jpTree.insert jpId cjp0) usedMask (some jpId) pc #[] body
      let cjp : CompiledJp := { jpId, targetPc := pcProbe, params, paramRegs, capturedMap }
      let (acc1, pcB) ← emitAnnCode regMap (jpTree.insert jpId cjp) usedMask (some jpId) pc acc body
      if pcB != pcProbe then throw .layoutMismatch
      emitAnnCode jpRegMap jpTree protMask fall pcProbe acc1 jpBody
  | .jpLoop jpId params initArgs loopLive loopBody => do
    let capturedMap := regMap.filter (fun p => loopLive.contains p.1)
    let usedMask := regMapBitmaskAux protMask capturedMap
    let mIds := manyParamIds params
    let some paramRegs := allocFreeRegsMask mIds.length usedMask | throw .outOfRegisters
    let initInsns ← emitArgParallelMoves regMap paramRegs (selectManyArgs params initArgs)
    let acc1 := pushList acc initInsns
    let pcHeader := pc + slotsLenLinear initInsns
    let cjp : CompiledJp :=
      { jpId, targetPc := pcHeader, params, paramRegs, capturedMap }
    let loopRegMap := mIds.zip paramRegs ++ capturedMap
    let protMask' := usedMask
    emitAnnCode loopRegMap (jpTree.insert jpId cjp) protMask' (fallUnder jpId fall) pcHeader acc1 loopBody
  | .jmp jpId args => do
    let some cjp := jpTree[jpId]? | throw (.unknownJoinPoint jpId)
    if args.length != cjp.params.length then throw .arityMismatch
    let moveInsns ← emitArgParallelMoves regMap cjp.paramRegs (selectManyArgs cjp.params args)
    let pcJa := pc + slotsLenLinear moveInsns
    if fall == some jpId then return (pushList acc moveInsns, pcJa)
    let off ← checkedInt16Off ((cjp.targetPc : Int) - ((pcJa : Int) + 1))
    let acc1 := (pushList acc moveInsns).push (.ja off)
    return (acc1, pcJa + 1)
  | .ifCond cond lhs rhs thenBranch elseBranch => do
    let (pre, rL, src) ← emitCmpOperands regMap lhs rhs
    let acc0 := pushList acc pre
    let jccIdx := acc0.size
    let acc1 := acc0.push (jccInsn cond rL 0 src)
    let pcElse := pc + slotsLenLinear pre + 1
    let (acc2, pcThen) ← emitAnnCode regMap jpTree protMask none pcElse acc1 elseBranch
    let elseSlots := pcThen - pcElse
    let off ← checkedInt16Off (elseSlots : Int)
    let acc3 := acc2.set! jccIdx (jccInsn cond rL off src)
    emitAnnCode regMap jpTree protMask fall pcThen acc3 thenBranch
  | .casesTag scrut arms defaultArm => do
    let sInsns ← emitLoadArg 8 regMap scrut
    let acc1 := pushList acc sInsns
    let pc0 := pc + slotsLenLinear sInsns
    emitCasesArms regMap jpTree protMask pc0 acc1 defaultArm arms
  | .abortWith errCode _ =>
    let insns := emitLoadU64 0 errCode ++ [.exit]
    return (pushList acc insns, pc + slotsLenLinear insns)
  | .ret retVal _ => do
    let rInsns ← emitLoadArg 0 regMap retVal
    let acc1 := (pushList acc rInsns).push .exit
    return (acc1, pc + slotsLenLinear rInsns + 1)
termination_by ann => sizeOf ann * 2 + 1
decreasing_by all_goals (simp_wf; try omega)

def emitCasesArms (regMap : RegMap) (jpTree : CompiledJpTree) (protMask : UInt8)
    (pc : Nat) (acc : Array Insn) (defAnn : AnnCode) :
    List (UInt64 × AnnCode) → Except CompileError (Array Insn × Nat)
  | [] => emitAnnCode regMap jpTree protMask none pc acc defAnn
  | (tagVal, armAnn) :: rest => do
    let imm32 := Int32.ofUInt32 tagVal.toUInt32
    if sext32To64 imm32 == tagVal then
      let jccIdx := acc.size
      let acc1 := acc.push (.jcc64Imm .eq 8 0 imm32)
      let pcAfterJcc := pc + 1
      let (acc2, pcArm) ← emitCasesArms regMap jpTree protMask pcAfterJcc acc1 defAnn rest
      let restSlots := pcArm - pcAfterJcc
      let off ← checkedInt16Off (restSlots : Int)
      let acc3 := acc2.set! jccIdx (.jcc64Imm .eq 8 off imm32)
      emitAnnCode regMap jpTree protMask none pcArm acc3 armAnn
    else
      let acc1 := acc.push (.lddw 9 tagVal)
      let jccIdx := acc1.size
      let acc2 := acc1.push (.jcc64Reg .eq 8 9 0)
      let pcAfterJcc := pc + 3
      let (acc3, pcArm) ← emitCasesArms regMap jpTree protMask pcAfterJcc acc2 defAnn rest
      let restSlots := pcArm - pcAfterJcc
      let off ← checkedInt16Off (restSlots : Int)
      let acc4 := acc3.set! jccIdx (.jcc64Reg .eq 8 9 off)
      emitAnnCode regMap jpTree protMask none pcArm acc4 armAnn
termination_by arms => sizeOf defAnn * 2 + sizeOf arms * 2 + 2
decreasing_by all_goals (simp_wf; try omega)
end

def compileCodeLinear (regMap : RegMap) (jpMap : JpMap) (fall : Option Nat) (pc : Nat) (c : LcnfCode) :
    Except CompileError (List Insn) := do
  let jpParamTree := jpPairsToParamTree (jpMapToParams jpMap)
  let ann := (annotateLive jpParamTree c).1
  let jpTree := jpMapToCompiledTree jpMap
  let protMask := regsBitmask (jpMapProtectedRegsLinear jpMap)
  let (arr, _) ← emitAnnCode regMap jpTree protMask fall pc #[] ann
  return arr.toList

private theorem emitAnn_append_assoc {α : Type} (a : Array α) (b c : List α) :
    (a ++ b.toArray) ++ c.toArray = a ++ (b ++ c).toArray := by
  rw [Array.append_assoc, list_toArray_append]

private theorem slotsLen_singleton (i : Insn) : slotsLen [i] = i.slots := by
  simp [slotsLen]

private theorem filter_live_congr (regMap : RegMap) (liveSet : NatTreeSet) (liveList : List Nat)
    (h : ∀ id, liveSet.contains id = liveList.contains id) (pId : Nat) :
    regMap.filter (fun p => p.1 != pId && liveSet.contains p.1) =
      regMap.filter (fun p => p.1 != pId && liveList.contains p.1) := by
  apply List.filter_congr
  intro p _; rw [h p.1]

private theorem filter_live_congr_plain (regMap : RegMap) (liveSet : NatTreeSet) (liveList : List Nat)
    (h : ∀ id, liveSet.contains id = liveList.contains id) :
    regMap.filter (fun p => liveSet.contains p.1) =
      regMap.filter (fun p => liveList.contains p.1) := by
  apply List.filter_congr
  intro p _; rw [h p.1]

private theorem regMapBitmaskAux_prot_eq (pruned : RegMap) (jpMap : JpMap) :
    regMapBitmaskAux (regsBitmask (jpMapProtectedRegs jpMap)) pruned =
      regsBitmask (pruned.map Prod.snd ++ jpMapProtectedRegs jpMap) := by
  rw [regMapBitmaskAux_eq, regsBitmask_append, UInt8.or_comm]

private theorem regsBitmask_jpMapProtectedRegs_cons (cjp : CompiledJp) (jpMap : JpMap) :
    regsBitmask (jpMapProtectedRegs (cjp :: jpMap)) =
      regsBitmask (cjp.capturedMap.map Prod.snd ++ jpMapProtectedRegs jpMap) := by
  rfl

private theorem compileCasesArms_of_err (regMap : RegMap) (jpMap : JpMap) (pc : Nat)
    (defInsns : List Insn) (arms : List (UInt64 × LcnfCode)) :
    ∀ e, compileCasesArms regMap jpMap pc defInsns arms = .error e → True := fun _ _ => trivial

mutual
private theorem emitAnnCode_spec (c : LcnfCode) :
    ∀ (regMap : RegMap) (jpMap : JpMap) (jpTree : CompiledJpTree) (jpPTree : JpParamTree)
      (protMask : UInt8) (fall : Option Nat) (pc : Nat) (acc : Array Insn),
      (∀ id, jpTree[id]? = jpMap.find? (fun j => j.jpId == id)) →
      (∀ id, jpPTree[id]? = ((jpMapToParams jpMap).find? (fun p => p.1 == id)).map Prod.snd) →
      protMask = regsBitmask (jpMapProtectedRegs jpMap) →
      match compileCode regMap jpMap fall pc c with
      | .error e => emitAnnCode regMap jpTree protMask fall pc acc (annotateLive jpPTree c).1 = .error e
      | .ok insns =>
        emitAnnCode regMap jpTree protMask fall pc acc (annotateLive jpPTree c).1 =
          .ok (acc ++ insns.toArray, pc + slotsLen insns) := by
  cases c with
  | letVal param rhs body =>
    intro regMap jpMap jpTree jpPTree protMask fall pc acc hj hjp hprot
    unfold annotateLive compileCode
    cases hq : param.qty with
    | zero | one =>
      dsimp only
      unfold emitAnnCode
      simp only [hq]
      exact emitAnnCode_spec body regMap jpMap jpTree jpPTree protMask fall pc acc hj hjp hprot
    | many =>
      subst hprot
      dsimp only
      unfold emitAnnCode
      simp only [hq]
      have hlive := annotateLive_set_eq body jpPTree (jpMapToParams jpMap) hjp
      rw [filter_live_congr regMap (annotateLive jpPTree body).2 _ hlive param.id,
          regMapBitmaskAux_prot_eq, allocFreeRegMask_eq]
      let pruned := regMap.filter (fun p =>
        p.1 != param.id && (liveManyVars (jpMapToParams jpMap) body).contains p.1)
      cases hdst : allocFreeReg (pruned.map Prod.snd ++ jpMapProtectedRegs jpMap) with
      | none => rfl
      | some dst =>
        dsimp only
        cases hrhs : emitManyRhs regMap dst rhs with
        | error e => simp only [bind, Except.bind]
        | ok rhsInsns =>
          simp only [bind, Except.bind, pure, Except.pure]
          have hsl : slotsLenLinear rhsInsns = slotsLen rhsInsns := (congrFun slotsLen_eq_linear _).symm
          rw [hsl, pushList_eq_append]
          have hih := emitAnnCode_spec body ((param.id, dst) :: pruned) jpMap jpTree jpPTree
            (regsBitmask (jpMapProtectedRegs jpMap))
            fall (pc + slotsLen rhsInsns) (acc ++ rhsInsns.toArray) hj hjp rfl
          cases hbody : compileCode ((param.id, dst) :: pruned) jpMap fall (pc + slotsLen rhsInsns) body with
          | error e =>
            simp only [hbody] at hih ⊢; exact hih
          | ok bodyInsns =>
            simp only [hbody] at hih ⊢
            rw [hih, emitAnn_append_assoc, Nat.add_assoc, ← slotsLen_append]
  | letMemLoad valParam tokOut w addr off tokIn body =>
    intro regMap jpMap jpTree jpPTree protMask fall pc acc hj hjp hprot
    subst hprot
    unfold annotateLive compileCode
    dsimp only
    unfold emitAnnCode
    by_cases hty : (valParam.qty != .many || tokOut.qty != .one) = true
    · simp only [hty, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    · simp only [hty, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      have hlive := annotateLive_set_eq body jpPTree (jpMapToParams jpMap) hjp
      rw [filter_live_congr regMap (annotateLive jpPTree body).2 _ hlive valParam.id,
          regMapBitmaskAux_prot_eq, allocFreeRegMask_eq]
      let pruned := regMap.filter (fun p =>
        p.1 != valParam.id && (liveManyVars (jpMapToParams jpMap) body).contains p.1)
      cases hdst : allocFreeReg (pruned.map Prod.snd ++ jpMapProtectedRegs jpMap) with
      | none => rfl
      | some dst =>
        dsimp only
        have hstep : ∀ (loadInsns : List Insn),
            match compileCode ((valParam.id, dst) :: pruned) jpMap fall (pc + slotsLen loadInsns) body with
            | .error e =>
              emitAnnCode ((valParam.id, dst) :: pruned) jpTree (regsBitmask (jpMapProtectedRegs jpMap)) fall
                (pc + slotsLenLinear loadInsns) (pushList acc loadInsns) (annotateLive jpPTree body).1 = .error e
            | .ok bodyInsns =>
              emitAnnCode ((valParam.id, dst) :: pruned) jpTree (regsBitmask (jpMapProtectedRegs jpMap)) fall
                (pc + slotsLenLinear loadInsns) (pushList acc loadInsns) (annotateLive jpPTree body).1 =
                .ok (acc ++ (loadInsns ++ bodyInsns).toArray, pc + slotsLen (loadInsns ++ bodyInsns)) := by
          intro loadInsns
          have hsl : slotsLenLinear loadInsns = slotsLen loadInsns := (congrFun slotsLen_eq_linear _).symm
          rw [hsl, pushList_eq_append]
          have hih := emitAnnCode_spec body ((valParam.id, dst) :: pruned) jpMap jpTree jpPTree
            (regsBitmask (jpMapProtectedRegs jpMap))
            fall (pc + slotsLen loadInsns) (acc ++ loadInsns.toArray) hj hjp rfl
          cases hbody : compileCode ((valParam.id, dst) :: pruned) jpMap fall (pc + slotsLen loadInsns) body with
          | error e => simp only [hbody] at hih ⊢; exact hih
          | ok bodyInsns =>
            simp only [hbody] at hih ⊢
            rw [hih, emitAnn_append_assoc, Nat.add_assoc, ← slotsLen_append]
        cases addr with
        | var aId =>
          cases hlu : regMapLookup regMap aId with
          | none => simp only [hlu, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
          | some rAdd =>
            simp only [hlu, bind, Except.bind, pure, Except.pure]
            have hs := hstep [.ldx w dst rAdd off]
            cases hbody : compileCode ((valParam.id, dst) :: pruned) jpMap fall (pc + slotsLen [.ldx w dst rAdd off]) body <;>
              simp only [hbody] at hs ⊢ <;> exact hs
        | litU64 v =>
          simp only [bind, Except.bind, pure, Except.pure]
          have hs := hstep (emitLoadU64 8 v ++ [.ldx w dst 8 off])
          cases hbody : compileCode ((valParam.id, dst) :: pruned) jpMap fall
              (pc + slotsLen (emitLoadU64 8 v ++ [.ldx w dst 8 off])) body <;>
            simp only [hbody] at hs ⊢ <;> exact hs
        | erased =>
          simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  | letMemStore tokOut w addr off val tokIn body =>
    intro regMap jpMap jpTree jpPTree protMask fall pc acc hj hjp hprot
    unfold annotateLive compileCode
    dsimp only
    unfold emitAnnCode
    by_cases hty : (tokOut.qty != .one) = true
    · simp only [hty, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    · simp only [hty, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      have hstep : ∀ (addrPre valPre : List Insn) (rAddr rVal : Reg),
          let storeInsns := addrPre ++ valPre ++ [.stx w rAddr rVal off]
          match compileCode regMap jpMap fall (pc + slotsLen storeInsns) body with
          | .error e =>
            emitAnnCode regMap jpTree protMask fall
              (pc + slotsLenLinear storeInsns) (pushList acc storeInsns) (annotateLive jpPTree body).1 = .error e
          | .ok bodyInsns =>
            emitAnnCode regMap jpTree protMask fall
              (pc + slotsLenLinear storeInsns) (pushList acc storeInsns) (annotateLive jpPTree body).1 =
              .ok (acc ++ (storeInsns ++ bodyInsns).toArray, pc + slotsLen (storeInsns ++ bodyInsns)) := by
        intro addrPre valPre rAddr rVal
        dsimp only
        let storeInsns := addrPre ++ valPre ++ [.stx w rAddr rVal off]
        have hsl : slotsLenLinear storeInsns = slotsLen storeInsns := (congrFun slotsLen_eq_linear _).symm
        rw [hsl, pushList_eq_append]
        have hih := emitAnnCode_spec body regMap jpMap jpTree jpPTree protMask fall
          (pc + slotsLen storeInsns) (acc ++ storeInsns.toArray) hj hjp hprot
        cases hbody : compileCode regMap jpMap fall (pc + slotsLen storeInsns) body with
        | error e => simp only [hbody] at hih ⊢; exact hih
        | ok bodyInsns =>
          simp only [hbody] at hih ⊢
          rw [hih, emitAnn_append_assoc, Nat.add_assoc, ← slotsLen_append]
      cases addr with
      | var aId =>
        cases hlu : regMapLookup regMap aId with
        | none => simp only [hlu, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
        | some rA =>
          simp only [hlu, bind, Except.bind, pure, Except.pure]
          cases val with
          | var vId =>
            cases hluV : regMapLookup regMap vId with
            | none => simp only [hluV, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
            | some rV =>
              simp only [hluV, bind, Except.bind, pure, Except.pure]
              have hs := hstep [] [] rA rV
              cases hbody : compileCode regMap jpMap fall (pc + slotsLen ([] ++ [] ++ [.stx w rA rV off])) body <;>
                simp only [hbody] at hs ⊢ <;> exact hs
          | litU64 v =>
            simp only [bind, Except.bind, pure, Except.pure]
            have hs := hstep [] (emitLoadU64 9 v) rA (9 : Reg)
            cases hbody : compileCode regMap jpMap fall (pc + slotsLen ([] ++ emitLoadU64 9 v ++ [.stx w rA (9 : Reg) off])) body <;>
              simp only [hbody] at hs ⊢ <;> exact hs
          | erased => simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      | litU64 vA =>
        simp only [bind, Except.bind, pure, Except.pure]
        cases val with
        | var vId =>
          cases hluV : regMapLookup regMap vId with
          | none => simp only [hluV, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
          | some rV =>
            simp only [hluV, bind, Except.bind, pure, Except.pure]
            have hs := hstep (emitLoadU64 8 vA) [] (8 : Reg) rV
            cases hbody : compileCode regMap jpMap fall (pc + slotsLen (emitLoadU64 8 vA ++ [] ++ [.stx w (8 : Reg) rV off])) body <;>
              simp only [hbody] at hs ⊢ <;> exact hs
        | litU64 v =>
          simp only [bind, Except.bind, pure, Except.pure]
          have hs := hstep (emitLoadU64 8 vA) (emitLoadU64 9 v) (8 : Reg) (9 : Reg)
          cases hbody : compileCode regMap jpMap fall (pc + slotsLen (emitLoadU64 8 vA ++ emitLoadU64 9 v ++ [.stx w (8 : Reg) (9 : Reg) off])) body <;>
            simp only [hbody] at hs ⊢ <;> exact hs
        | erased => simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      | erased =>
        simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  | assertGuard cond lhs rhs errCode tok body =>
    intro regMap jpMap jpTree jpPTree protMask fall pc acc hj hjp hprot
    unfold annotateLive compileCode
    dsimp only
    unfold emitAnnCode
    cases hops : emitCmpOperands regMap lhs rhs with
    | error e => simp only [bind, Except.bind]
    | ok t =>
      obtain ⟨pre, rL, src⟩ := t
      simp only [bind, Except.bind, pure, Except.pure]
      have hsl0 : slotsLenLinear (emitLoadU64 0 errCode ++ [.exit]) =
          slotsLen (emitLoadU64 0 errCode ++ [.exit]) := (congrFun slotsLen_eq_linear _).symm
      rw [hsl0]
      cases hoff : checkedInt16Off (slotsLen (emitLoadU64 0 errCode ++ [.exit]) : Int) with
      | error e => simp only [bind, Except.bind]
      | ok off =>
        simp only [bind, Except.bind, pure, Except.pure]
        let prefixInsns := pre ++ [jccInsn cond rL off src] ++ (emitLoadU64 0 errCode ++ [.exit])
        have hsl1 : slotsLenLinear prefixInsns = slotsLen prefixInsns := (congrFun slotsLen_eq_linear _).symm
        rw [hsl1, pushList_eq_append]
        have hih := emitAnnCode_spec body regMap jpMap jpTree jpPTree protMask fall
          (pc + slotsLen prefixInsns) (acc ++ prefixInsns.toArray) hj hjp hprot
        cases hbody : compileCode regMap jpMap fall (pc + slotsLen prefixInsns) body with
        | error e => simp only [hbody] at hih ⊢; exact hih
        | ok bodyInsns =>
          simp only [hbody] at hih ⊢
          rw [hih, emitAnn_append_assoc, Nat.add_assoc, ← slotsLen_append]
  | jpDecl jpId params jpBody body =>
    intro regMap jpMap jpTree jpPTree protMask fall pc acc hj hjp hprot
    unfold annotateLive compileCode
    dsimp only
    unfold emitAnnCode
    have hlive : ∀ id, (eraseManyParams (annotateLive jpPTree jpBody).2 params).contains id =
        (removeVars (manyParamIds params) (liveManyVars (jpMapToParams jpMap) jpBody)).contains id := by
      intro id
      rw [eraseManyParams_contains, removeVars_contains,
          annotateLive_set_eq jpBody jpPTree (jpMapToParams jpMap) hjp id]
    simp only [filter_live_congr_plain regMap _ _ hlive, hprot, regMapBitmaskAux_prot_eq,
      allocFreeRegsMask_eq]
    cases hpr : allocFreeRegs (manyParamIds params).length _ with
    | none => rfl
    | some paramRegs =>
      simp only [bind, Except.bind, pure, Except.pure]
      let capturedMap := regMap.filter (fun p =>
        (removeVars (manyParamIds params) (liveManyVars (jpMapToParams jpMap) jpBody)).contains p.1)
      let jpRegMap := (manyParamIds params).zip paramRegs ++ capturedMap
      have hins : ∀ t, ∀ id, (jpTree.insert jpId
          ({ jpId, targetPc := t, params, paramRegs, capturedMap } : CompiledJp))[id]? =
          (({ jpId, targetPc := t, params, paramRegs, capturedMap } : CompiledJp) :: jpMap).find?
            (fun j => j.jpId == id) := fun t =>
        compiledJpTree_insert_rel hj ({ jpId, targetPc := t, params, paramRegs, capturedMap } : CompiledJp)
      have hmaskB : ∀ t, regsBitmask (capturedMap.map Prod.snd ++ jpMapProtectedRegs jpMap) =
          regsBitmask (jpMapProtectedRegs
            (({ jpId, targetPc := t, params, paramRegs, capturedMap } : CompiledJp) :: jpMap)) :=
        fun t => (regsBitmask_jpMapProtectedRegs_cons
          ({ jpId, targetPc := t, params, paramRegs, capturedMap } : CompiledJp) jpMap).symm
      cases hbj : hasJoin body with
      | true =>
        simp only [↓reduceIte]
        have hihJp := emitAnnCode_spec jpBody jpRegMap jpMap jpTree jpPTree
          (regsBitmask (jpMapProtectedRegs jpMap)) none (pc + 1) (acc.push (.ja 0)) hj hjp rfl
        cases hjpRes : compileCode jpRegMap jpMap none (pc + 1) jpBody with
        | error e =>
          simp only [hjpRes] at hihJp ⊢; rw [hihJp]
        | ok jpInsns =>
          simp only [hjpRes] at hihJp ⊢
          rw [hihJp]
          simp only [bind, Except.bind, pure, Except.pure]
          have hsub : (pc + 1 + slotsLen jpInsns) - (pc + 1) = slotsLen jpInsns := by omega
          rw [hsub]
          cases hoff : checkedInt16Off (slotsLen jpInsns : Int) with
          | error e => rfl
          | ok offOver =>
            simp only [bind, Except.bind, pure, Except.pure]
            rw [array_set_bang_push_append]
            let cjp : CompiledJp :=
              { jpId, targetPc := pc + 1, params, paramRegs, capturedMap }
            have hacc2 : acc.push (Insn.ja offOver) ++ jpInsns.toArray =
                acc ++ ([Insn.ja offOver] ++ jpInsns).toArray :=
              array_push_append_list acc (Insn.ja offOver) jpInsns
            have hihB := emitAnnCode_spec body regMap (cjp :: jpMap) (jpTree.insert jpId cjp)
              (jpPTree.insert jpId params)
              (regsBitmask (capturedMap.map Prod.snd ++ jpMapProtectedRegs jpMap)) (fallUnder jpId fall)
              (pc + 1 + slotsLen jpInsns) (acc.push (Insn.ja offOver) ++ jpInsns.toArray)
              (hins _) (jpPairsTree_insert_rel hjp jpId params) (hmaskB _)
            cases hbodyRes : compileCode regMap (cjp :: jpMap) (fallUnder jpId fall)
                (pc + 1 + slotsLen jpInsns) body with
            | error e =>
              simp only [hbodyRes] at hihB ⊢; exact hihB
            | ok bodyInsns =>
              simp only [hbodyRes] at hihB ⊢
              rw [hihB, hacc2, emitAnn_append_assoc]
              have hsl : pc + 1 + slotsLen jpInsns + slotsLen bodyInsns =
                  pc + slotsLen ([Insn.ja offOver] ++ jpInsns ++ bodyInsns) := by
                simp [slotsLen_append, slotsLen, Insn.slots]; omega
              rw [hsl]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        let cjp0 : CompiledJp := { jpId, targetPc := pc, params, paramRegs, capturedMap }
        have hihP := emitAnnCode_spec body regMap (cjp0 :: jpMap) (jpTree.insert jpId cjp0)
          (jpPTree.insert jpId params)
          (regsBitmask (capturedMap.map Prod.snd ++ jpMapProtectedRegs jpMap)) (some jpId) pc #[]
          (hins _) (jpPairsTree_insert_rel hjp jpId params) (hmaskB _)
        cases hpRes : compileCode regMap (cjp0 :: jpMap) (some jpId) pc body with
        | error e => simp only [hpRes] at hihP ⊢; rw [hihP]
        | ok probe =>
          simp only [hpRes] at hihP ⊢
          rw [hihP]
          simp only [bind, Except.bind, pure, Except.pure]
          let cjp : CompiledJp :=
            { jpId, targetPc := pc + slotsLen probe, params, paramRegs, capturedMap }
          have hihB := emitAnnCode_spec body regMap (cjp :: jpMap) (jpTree.insert jpId cjp)
            (jpPTree.insert jpId params)
            (regsBitmask (capturedMap.map Prod.snd ++ jpMapProtectedRegs jpMap)) (some jpId) pc acc
            (hins _) (jpPairsTree_insert_rel hjp jpId params) (hmaskB _)
          cases hbRes : compileCode regMap (cjp :: jpMap) (some jpId) pc body with
          | error e => simp only [hbRes] at hihB ⊢; rw [hihB]
          | ok bodyInsns =>
            simp only [hbRes] at hihB ⊢
            rw [hihB]
            simp only [bind, Except.bind, pure, Except.pure]
            by_cases hlenEq : slotsLen bodyInsns = slotsLen probe
            · have hpcEq : (pc + slotsLen bodyInsns != pc + slotsLen probe) = false := by
                simp [hlenEq]
              have hlenB : (slotsLen bodyInsns != slotsLen probe) = false := by simp [hlenEq]
              simp only [hpcEq, hlenB, Bool.false_eq_true, ↓reduceIte]
              have hihJ := emitAnnCode_spec jpBody jpRegMap jpMap jpTree jpPTree
                (regsBitmask (jpMapProtectedRegs jpMap)) fall (pc + slotsLen probe)
                (acc ++ bodyInsns.toArray) hj hjp rfl
              cases hjRes : compileCode jpRegMap jpMap fall (pc + slotsLen probe) jpBody with
              | error e => simp only [hjRes] at hihJ ⊢; exact hihJ
              | ok jpInsns =>
                simp only [hjRes] at hihJ ⊢
                rw [hihJ, emitAnn_append_assoc, slotsLen_append, hlenEq, Nat.add_assoc]
            · have hpcNe : (pc + slotsLen bodyInsns != pc + slotsLen probe) = true := by
                simp only [bne_iff_ne, ne_eq]; omega
              have hlenB : (slotsLen bodyInsns != slotsLen probe) = true := by
                simp only [bne_iff_ne, ne_eq]; exact hlenEq
              simp only [hpcNe, hlenB, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
  | jpLoop jpId params initArgs loopBody =>
    intro regMap jpMap jpTree jpPTree protMask fall pc acc hj hjp hprot
    unfold annotateLive compileCode
    dsimp only
    unfold emitAnnCode
    have hlive : ∀ id,
        (eraseManyParams (annotateLive (jpPTree.insert jpId params) loopBody).2 params).contains id =
        (removeVars (manyParamIds params)
          (liveManyVars ((jpId, params) :: jpMapToParams jpMap) loopBody)).contains id := by
      intro id
      rw [eraseManyParams_contains, removeVars_contains,
          annotateLive_set_eq loopBody (jpPTree.insert jpId params)
            ((jpId, params) :: jpMapToParams jpMap) (jpPairsTree_insert_rel hjp jpId params) id]
    simp only [filter_live_congr_plain regMap _ _ hlive, hprot, regMapBitmaskAux_prot_eq,
      allocFreeRegsMask_eq]
    cases hpr : allocFreeRegs (manyParamIds params).length _ with
    | none => rfl
    | some paramRegs =>
      simp only [bind, Except.bind, pure, Except.pure]
      cases hinit : emitArgParallelMoves regMap paramRegs (selectManyArgs params initArgs) with
      | error e => simp only [bind, Except.bind]
      | ok initInsns =>
        simp only [bind, Except.bind, pure, Except.pure]
        have hsl : slotsLenLinear initInsns = slotsLen initInsns := (congrFun slotsLen_eq_linear _).symm
        rw [hsl, pushList_eq_append]
        let capturedMap := regMap.filter (fun p =>
          (removeVars (manyParamIds params)
            (liveManyVars ((jpId, params) :: jpMapToParams jpMap) loopBody)).contains p.1)
        let cjp : CompiledJp :=
          { jpId, targetPc := pc + slotsLen initInsns, params, paramRegs, capturedMap }
        let loopRegMap := (manyParamIds params).zip paramRegs ++ capturedMap
        have hih := emitAnnCode_spec loopBody loopRegMap (cjp :: jpMap) (jpTree.insert jpId cjp)
          (jpPTree.insert jpId params)
          (regsBitmask (capturedMap.map Prod.snd ++ jpMapProtectedRegs jpMap))
          (fallUnder jpId fall) (pc + slotsLen initInsns) (acc ++ initInsns.toArray)
          (compiledJpTree_insert_rel hj cjp)
          (jpPairsTree_insert_rel hjp jpId params)
          (regsBitmask_jpMapProtectedRegs_cons cjp jpMap).symm
        cases hbody : compileCode loopRegMap (cjp :: jpMap) (fallUnder jpId fall) (pc + slotsLen initInsns) loopBody with
        | error e => simp only [hbody] at hih ⊢; exact hih
        | ok bodyInsns =>
          simp only [hbody] at hih ⊢
          rw [hih, emitAnn_append_assoc, Nat.add_assoc, ← slotsLen_append]
  | jmp jpId args =>
    intro regMap jpMap jpTree jpPTree protMask fall pc acc hj _ _
    unfold annotateLive compileCode
    dsimp only
    unfold emitAnnCode
    rw [hj jpId]
    cases jpMap.find? (fun j => j.jpId == jpId) with
    | none => rfl
    | some cjp =>
      dsimp only
      by_cases har : (args.length != cjp.params.length) = true
      · simp only [har, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      · simp only [har, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
        cases hmv : emitArgParallelMoves regMap cjp.paramRegs (selectManyArgs cjp.params args) with
        | error e => simp only [bind, Except.bind]
        | ok moveInsns =>
          simp only [bind, Except.bind, pure, Except.pure]
          have hsl : slotsLenLinear moveInsns = slotsLen moveInsns := (congrFun slotsLen_eq_linear _).symm
          rw [hsl]
          by_cases hf : (fall == some jpId) = true
          · simp only [hf, ↓reduceIte, pure, Except.pure]
            rw [pushList_eq_append]
          · simp only [hf, Bool.false_eq_true, ↓reduceIte]
            cases hoff : checkedInt16Off ((cjp.targetPc : Int) - ((pc + slotsLen moveInsns : Nat) + 1)) with
            | error e => simp only [bind, Except.bind]
            | ok off =>
              simp only [bind, Except.bind, pure, Except.pure]
              rw [pushList_eq_append, array_append_list_push]
              have hsl2 : pc + slotsLen moveInsns + 1 = pc + slotsLen (moveInsns ++ [.ja off]) := by
                simp [slotsLen_append, slotsLen, Insn.slots]; omega
              rw [hsl2]
  | ifCond cond lhs rhs thenBranch elseBranch =>
    intro regMap jpMap jpTree jpPTree protMask fall pc acc hj hjp hprot
    unfold annotateLive compileCode
    dsimp only
    unfold emitAnnCode
    cases hops : emitCmpOperands regMap lhs rhs with
    | error e => simp only [bind, Except.bind]
    | ok t =>
      obtain ⟨pre, rL, src⟩ := t
      simp only [bind, Except.bind, pure, Except.pure]
      have hslP : slotsLenLinear pre = slotsLen pre := (congrFun slotsLen_eq_linear _).symm
      rw [hslP, pushList_eq_append]
      let acc0 := acc ++ pre.toArray
      let pcElse := pc + slotsLen pre + 1
      have hihE := emitAnnCode_spec elseBranch regMap jpMap jpTree jpPTree protMask none
        pcElse (acc0.push (jccInsn cond rL 0 src)) hj hjp hprot
      cases heRes : compileCode regMap jpMap none pcElse elseBranch with
      | error e => simp only [heRes] at hihE ⊢; rw [hihE]
      | ok elseInsns =>
        simp only [heRes] at hihE ⊢
        rw [hihE]
        simp only [bind, Except.bind, pure, Except.pure]
        have hsub : (pcElse + slotsLen elseInsns) - pcElse = slotsLen elseInsns := by omega
        rw [hsub]
        cases hoff : checkedInt16Off (slotsLen elseInsns : Int) with
        | error e => rfl
        | ok off =>
          simp only [bind, Except.bind, pure, Except.pure]
          rw [array_set_bang_push_append]
          have hihT := emitAnnCode_spec thenBranch regMap jpMap jpTree jpPTree protMask fall
            (pcElse + slotsLen elseInsns) (acc0.push (jccInsn cond rL off src) ++ elseInsns.toArray)
            hj hjp hprot
          cases htRes : compileCode regMap jpMap fall (pcElse + slotsLen elseInsns) thenBranch with
          | error e => simp only [htRes] at hihT ⊢; exact hihT
          | ok thenInsns =>
            simp only [htRes] at hihT ⊢
            rw [hihT]
            have harr : acc0.push (jccInsn cond rL off src) ++ elseInsns.toArray ++ thenInsns.toArray =
                acc ++ (pre ++ [jccInsn cond rL off src] ++ elseInsns ++ thenInsns).toArray := by
              apply Array.ext'
              simp [acc0, List.append_assoc]
            have hslAll : pcElse + slotsLen elseInsns + slotsLen thenInsns =
                pc + slotsLen (pre ++ [jccInsn cond rL off src] ++ elseInsns ++ thenInsns) := by
              simp only [pcElse, slotsLen_append, slotsLen_jccInsn]; omega
            rw [harr, hslAll]
  | casesTag scrut arms defaultArm =>
    intro regMap jpMap jpTree jpPTree protMask fall pc acc hj hjp hprot
    unfold annotateLive compileCode
    dsimp only
    unfold emitAnnCode
    cases hs : emitLoadArg 8 regMap scrut with
    | error e => simp only [bind, Except.bind]
    | ok sInsns =>
      simp only [bind, Except.bind, pure, Except.pure]
      have hslS : slotsLenLinear sInsns = slotsLen sInsns := (congrFun slotsLen_eq_linear _).symm
      rw [hslS, pushList_eq_append]
      have hih := emitCasesArms_spec arms defaultArm regMap jpMap jpTree jpPTree protMask
        (pc + slotsLen sInsns) (acc ++ sInsns.toArray) hj hjp hprot
      cases hdef : compileCode regMap jpMap none (pc + slotsLen sInsns + casesHeaderSlots arms) defaultArm with
      | error e =>
        simp only [hdef, bind, Except.bind] at hih ⊢; exact hih
      | ok defInsns =>
        simp only [hdef, bind, Except.bind] at hih ⊢
        cases harms : compileCasesArms regMap jpMap (pc + slotsLen sInsns) defInsns arms with
        | error e =>
          simp only [harms] at hih ⊢; exact hih
        | ok armsInsns =>
          simp only [harms] at hih ⊢
          rw [hih, emitAnn_append_assoc, Nat.add_assoc, ← slotsLen_append]
  | abortWith errCode tok =>
    intro _ _ _ _ _ _ pc acc _ _ _
    unfold annotateLive compileCode
    dsimp only
    unfold emitAnnCode
    simp only [pure, Except.pure]
    have hsl : slotsLenLinear (emitLoadU64 0 errCode ++ [.exit]) =
        slotsLen (emitLoadU64 0 errCode ++ [.exit]) := (congrFun slotsLen_eq_linear _).symm
    rw [hsl, pushList_eq_append]
  | ret retVal tok =>
    intro regMap _ _ _ _ _ pc acc _ _ _
    unfold annotateLive compileCode
    dsimp only
    unfold emitAnnCode
    cases hr : emitLoadArg 0 regMap retVal with
    | error e => simp only [bind, Except.bind]
    | ok rInsns =>
      simp only [bind, Except.bind, pure, Except.pure]
      have hsl : slotsLenLinear rInsns = slotsLen rInsns := (congrFun slotsLen_eq_linear _).symm
      rw [hsl, pushList_eq_append, array_append_list_push]
      have hsl2 : pc + slotsLen rInsns + 1 = pc + slotsLen (rInsns ++ [.exit]) := by
        simp [slotsLen_append, slotsLen, Insn.slots]; omega
      rw [hsl2]
termination_by sizeOf c * 2 + 1
decreasing_by all_goals (simp_wf; try omega)

private theorem emitCasesArms_spec (arms : List (UInt64 × LcnfCode)) (defaultArm : LcnfCode) :
    ∀ (regMap : RegMap) (jpMap : JpMap) (jpTree : CompiledJpTree) (jpPTree : JpParamTree)
      (protMask : UInt8) (pc : Nat) (acc : Array Insn),
      (∀ id, jpTree[id]? = jpMap.find? (fun j => j.jpId == id)) →
      (∀ id, jpPTree[id]? = ((jpMapToParams jpMap).find? (fun p => p.1 == id)).map Prod.snd) →
      protMask = regsBitmask (jpMapProtectedRegs jpMap) →
      match (do let defInsns ← compileCode regMap jpMap none (pc + casesHeaderSlots arms) defaultArm
                compileCasesArms regMap jpMap pc defInsns arms) with
      | .error e =>
        emitCasesArms regMap jpTree protMask pc acc (annotateLive jpPTree defaultArm).1
          (annotateLiveArms jpPTree arms).1 = .error e
      | .ok insns =>
        emitCasesArms regMap jpTree protMask pc acc (annotateLive jpPTree defaultArm).1
          (annotateLiveArms jpPTree arms).1 =
          .ok (acc ++ insns.toArray, pc + slotsLen insns) := by
  cases arms with
  | nil =>
    intro regMap jpMap jpTree jpPTree protMask pc acc hj hjp hprot
    simp only [annotateLiveArms, emitCasesArms, casesHeaderSlots, Nat.add_zero, compileCasesArms,
      bind, Except.bind, pure, Except.pure]
    have hdef := emitAnnCode_spec defaultArm regMap jpMap jpTree jpPTree protMask none pc acc hj hjp hprot
    cases h : compileCode regMap jpMap none pc defaultArm <;> simp only [h] at hdef ⊢ <;> exact hdef
  | cons hd rest =>
    rcases hd with ⟨tagVal, armCode⟩
    intro regMap jpMap jpTree jpPTree protMask pc acc hj hjp hprot
    unfold annotateLiveArms
    dsimp only
    unfold emitCasesArms
    dsimp only
    let imm32 := Int32.ofUInt32 tagVal.toUInt32
    by_cases hfit : (sext32To64 imm32 == tagVal) = true
    · simp only [imm32, hfit, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      let pcAfterJcc := pc + 1
      have hhdr : pc + casesHeaderSlots ((tagVal, armCode) :: rest) = pcAfterJcc + casesHeaderSlots rest := by
        simp only [casesHeaderSlots, casesArmHeaderSlots, imm32, hfit, ↓reduceIte, pcAfterJcc]; omega
      have hih := emitCasesArms_spec rest defaultArm regMap jpMap jpTree jpPTree protMask
        pcAfterJcc (acc.push (.jcc64Imm .eq 8 0 imm32)) hj hjp hprot
      simp only [hhdr]
      cases hdef : compileCode regMap jpMap none (pcAfterJcc + casesHeaderSlots rest) defaultArm with
      | error e =>
        simp only [hdef, bind, Except.bind] at hih ⊢
        rw [hih]
      | ok defInsns =>
        simp only [hdef, bind, Except.bind] at hih ⊢
        unfold compileCasesArms
        simp only [casesArmHeaderSlots, emitCasesArmBranch, imm32, hfit, ↓reduceIte] at hih ⊢
        dsimp only [pcAfterJcc] at hih ⊢
        cases hrest : compileCasesArms regMap jpMap (pc + 1) defInsns rest with
        | error e =>
          simp only [hrest, bind, Except.bind] at hih ⊢
          rw [hih]
        | ok restInsns =>
          simp only [hrest, bind, Except.bind] at hih ⊢
          rw [hih]
          simp only [bind, Except.bind, pure, Except.pure]
          have hsub : (pc + 1 + slotsLen restInsns) - (pc + 1) = slotsLen restInsns := by omega
          rw [hsub]
          cases hoff : checkedInt16Off (slotsLen restInsns : Int) with
          | error e => simp only [bind, Except.bind]
          | ok off =>
            simp only [bind, Except.bind, pure, Except.pure]
            rw [array_set_bang_push_append]
            have hihArm := emitAnnCode_spec armCode regMap jpMap jpTree jpPTree protMask none
              (pc + 1 + slotsLen restInsns)
              (acc.push (Insn.jcc64Imm .eq 8 off imm32) ++ restInsns.toArray) hj hjp hprot
            cases harm : compileCode regMap jpMap none (pc + 1 + slotsLen restInsns) armCode with
            | error e =>
              simp only [harm, bind, Except.bind] at hihArm ⊢; exact hihArm
            | ok armInsns =>
              simp only [harm, bind, Except.bind, pure, Except.pure] at hihArm ⊢
              rw [hihArm]
              have harr : acc.push (Insn.jcc64Imm .eq 8 off imm32) ++ restInsns.toArray ++ armInsns.toArray =
                  acc ++ ([Insn.jcc64Imm .eq 8 off imm32] ++ restInsns ++ armInsns).toArray := by
                apply Array.ext'
                simp [List.append_assoc]
              have hslAll : pc + 1 + slotsLen restInsns + slotsLen armInsns =
                  pc + slotsLen ([Insn.jcc64Imm .eq 8 off imm32] ++ restInsns ++ armInsns) := by
                simp only [slotsLen_append, slotsLen, Insn.slots]; omega
              rw [harr, hslAll]
    · have hfitF : (sext32To64 imm32 == tagVal) = false := Bool.eq_false_iff.mpr hfit
      simp only [imm32, hfitF, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      let acc1 := acc.push (.lddw 9 tagVal)
      let pcAfterJcc := pc + 3
      have hhdr : pc + casesHeaderSlots ((tagVal, armCode) :: rest) = pcAfterJcc + casesHeaderSlots rest := by
        simp only [casesHeaderSlots, casesArmHeaderSlots, imm32, hfitF, Bool.false_eq_true,
          ↓reduceIte, pcAfterJcc]; omega
      have hih := emitCasesArms_spec rest defaultArm regMap jpMap jpTree jpPTree protMask
        pcAfterJcc (acc1.push (.jcc64Reg .eq 8 9 0)) hj hjp hprot
      simp only [hhdr]
      cases hdef : compileCode regMap jpMap none (pcAfterJcc + casesHeaderSlots rest) defaultArm with
      | error e =>
        simp only [hdef, bind, Except.bind] at hih ⊢
        rw [hih]
      | ok defInsns =>
        simp only [hdef, bind, Except.bind] at hih ⊢
        unfold compileCasesArms
        simp only [casesArmHeaderSlots, emitCasesArmBranch, imm32, hfitF, Bool.false_eq_true,
          ↓reduceIte] at hih ⊢
        dsimp only [pcAfterJcc] at hih ⊢
        cases hrest : compileCasesArms regMap jpMap (pc + 3) defInsns rest with
        | error e =>
          simp only [hrest, bind, Except.bind] at hih ⊢
          rw [hih]
        | ok restInsns =>
          simp only [hrest, bind, Except.bind] at hih ⊢
          rw [hih]
          simp only [bind, Except.bind, pure, Except.pure]
          have hsub : (pc + 3 + slotsLen restInsns) - (pc + 3) = slotsLen restInsns := by omega
          rw [hsub]
          cases hoff : checkedInt16Off (slotsLen restInsns : Int) with
          | error e => simp only [bind, Except.bind]
          | ok off =>
            simp only [bind, Except.bind, pure, Except.pure]
            rw [array_set_bang_push_append]
            have hihArm := emitAnnCode_spec armCode regMap jpMap jpTree jpPTree protMask none
              (pc + 3 + slotsLen restInsns)
              (acc1.push (Insn.jcc64Reg .eq 8 9 off) ++ restInsns.toArray) hj hjp hprot
            cases harm : compileCode regMap jpMap none (pc + 3 + slotsLen restInsns) armCode with
            | error e =>
              simp only [harm, bind, Except.bind] at hihArm ⊢; exact hihArm
            | ok armInsns =>
              simp only [harm, bind, Except.bind, pure, Except.pure] at hihArm ⊢
              rw [hihArm]
              have harr : acc1.push (Insn.jcc64Reg .eq 8 9 off) ++ restInsns.toArray ++ armInsns.toArray =
                  acc ++ ([Insn.lddw 9 tagVal, Insn.jcc64Reg .eq 8 9 off] ++ restInsns ++ armInsns).toArray := by
                apply Array.ext'
                simp [acc1, List.append_assoc]
              have hslAll : pc + 3 + slotsLen restInsns + slotsLen armInsns =
                  pc + slotsLen ([Insn.lddw 9 tagVal, Insn.jcc64Reg .eq 8 9 off] ++ restInsns ++ armInsns) := by
                simp only [slotsLen_append, slotsLen, Insn.slots]; omega
              rw [harr, hslAll]
termination_by sizeOf defaultArm * 2 + sizeOf arms * 2 + 2
decreasing_by all_goals (simp_wf; try omega)
end

/-- **`@[csimp]` Universal `O(N)` Replacement for `LowerToSbpf.compileCode`:**
    Replaces `O(N^3)` repeated `liveManyVars` + `O(N * D)` `jpMapProtectedRegs` + `O(N^2)`
    `List ++` / `slotsLen` rescans with single-pass `annotateLive` + single-`Array` `emitAnnCode`! -/
@[csimp] theorem compileCode_eq_linear :
    @Trjitt.Lcnf.compileCode = @compileCodeLinear := by
  funext regMap jpMap fall pc c
  unfold compileCodeLinear
  have hprot : regsBitmask (jpMapProtectedRegsLinear jpMap) = regsBitmask (jpMapProtectedRegs jpMap) := by
    rw [← jpMapProtectedRegs_eq_linear]
  have hspec := emitAnnCode_spec c regMap jpMap (jpMapToCompiledTree jpMap)
    (jpPairsToParamTree (jpMapToParams jpMap))
    (regsBitmask (jpMapProtectedRegsLinear jpMap)) fall pc #[]
    (jpMapToCompiledTree_get? jpMap)
    (jpPairsToParamTree_get? (jpMapToParams jpMap))
    hprot
  cases hc : compileCode regMap jpMap fall pc c with
  | error e =>
    simp only [hc] at hspec
    simp only [hspec, bind, Except.bind]
  | ok insns =>
    simp only [hc] at hspec
    simp only [hspec, bind, Except.bind, pure, Except.pure, Array.empty_append]

def compileLcnfToSbpfLinear (f : LcnfFun) : Except CompileError VerifiedProgram := do
  if !checkQttLinearFunLinear f then throw .failedQttLinearCheck
  let mIds := manyParamIds f.params
  if mIds.length > 6 then throw .tooManyParams
  let regMap := initParamRegMapAux 1 mIds
  let insns ← compileCodeLinear regMap [] none 0 f.body
  if slotsLenLinear insns > 32767 then throw .programTooLarge
  return buildVerifiedProgramLinear insns

/-- **`@[csimp]` Universal `O(N)` Replacement for `LowerToSbpf.compileLcnfToSbpf`:**
    Routes end-to-end LCNF compilation through `checkQttLinearFunLinear` (`O(N log N)`),
    `compileCodeLinear` (`O(N)`), `slotsLenLinear` (`O(N)`), and `buildVerifiedProgramLinear`
    (`O(N)` single-buffer `flattenInsnsLinear` + tail-recursive `computeLeadersLinear`). -/
@[csimp] theorem compileLcnfToSbpf_eq_linear :
    @Trjitt.Lcnf.compileLcnfToSbpf = @compileLcnfToSbpfLinear := by
  funext f
  unfold Trjitt.Lcnf.compileLcnfToSbpf compileLcnfToSbpfLinear
  rw [checkQttLinearFun_eq_linear, compileCode_eq_linear, slotsLen_eq_linear,
      buildVerifiedProgram_eq_linear]

#trjitt_verify_axioms Trjitt.Lcnf.LinearExec.noDupNat_eq_linear
#trjitt_verify_axioms Trjitt.Lcnf.LinearExec.argsVars_eq_linear
#trjitt_verify_axioms Trjitt.Lcnf.LinearExec.removeVars_eq_linear
#trjitt_verify_axioms Trjitt.Lcnf.LinearExec.checkQttLinearFun_eq_linear
#trjitt_verify_axioms Trjitt.Lcnf.LinearExec.flattenInsns_eq_flattenInsnsLinear
#trjitt_verify_axioms Trjitt.Lcnf.LinearExec.liveManyVars_eq_linear
#trjitt_verify_axioms Trjitt.Lcnf.LinearExec.compileCode_eq_linear
#trjitt_verify_axioms Trjitt.Lcnf.LinearExec.compileLcnfToSbpf_eq_linear

end LowerToSbpfLinear

end Trjitt.Lcnf.LinearExec
