import Trjitt.Decompile.FissionTapeCert
import Trjitt.Decompile.TapeCode

/-!
# The values of a tape, guards aside

`evalTape` stops at the first guard that does not hold. Code for a tape need not test the guards in the tape's order, so the
proof about such code speaks of a table of values that has no guards in it: `Values T` says that `T` gives every operation the
value it has when all the ones before it are evaluated. `Passed` says of one operation that it lets the path go on.
`evalTape_of_passed`: when all of them do, the tape evaluates, to the stores and the units read off `T`.

Tapes that call a program function or read a program's data are not covered here (`plain`).
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert

/-- The value of an operation. -/
def opVal (M : Mem) (T : Nat → UInt64) : FissionOp → UInt64
  | .load w a => readM M a w
  | .bin op a b => op.eval (T a) (T b)
  | .un op a => op.eval (T a)
  | .range a _ _ => T a
  | .loadx w at' b => readM M (atx at' (T b)) w
  | _ => 0

/-- The operation lets the path go on. -/
def Passed (T : Nat → UInt64) : FissionOp → Prop
  | .guard a pol => (T a != 0) = pol
  | .range a b c => T a - T b ≤ T c
  | _ => True

/-- `T` gives constants and operations their values. -/
structure Values (t : FissionTape) (M : Mem) (T : Nat → UInt64) : Prop where
  const : ∀ k, k < t.consts.size → T k = t.consts.getD k 0
  op    : ∀ i, i < t.ops.size → T (t.consts.size + i) = opVal M T t.ops[i]!

/-- The stores of a tape in order, the newest first, and its units. -/
def storesOn (T : Nat → UInt64) : List FissionOp → List (Nat × MemWidth × UInt64)
  | [] => []
  | .store w a at' :: l => storesOn T l ++ [(at', w, T a)]
  | .storex w a b at' :: l => storesOn T l ++ [(atx at' (T b), w, T a)]
  | _ :: l => storesOn T l

def unitsOn (T : Nat → UInt64) : List FissionOp → UInt64 → UInt64
  | [], u => u
  | .out a slot :: l, u => unitsOn T l (if slot = 0 then T a else u)
  | _ :: l, u => unitsOn T l u

section
variable {Ps : Array Prog} {t : FissionTape} {M : Mem} {T : Nat → UInt64}

/-- A state that has got as far as operation `i` with the values of `T`. -/
structure At (t : FissionTape) (T : Nat → UInt64) (i : Nat) (s : TSt) : Prop where
  size : s.vals.size = t.consts.size + i
  vals : ∀ k, k < s.vals.size → s.vals.getD k 0 = T k

theorem At.v {i : Nat} {s : TSt} (h : At t T i s) {a : Nat} (ha : a < t.consts.size + i) : s.v a = T a :=
  h.vals a (by rw [h.size]; exact ha)

theorem At.push {i : Nat} {s : TSt} {x : UInt64} (h : At t T i s) (hx : x = T (t.consts.size + i)) : At t T (i + 1) (s.push x) where
  size := by simp [TSt.push, h.size]; omega
  vals := fun k hk => by
    simp only [TSt.push, Array.size_push] at hk
    simp only [TSt.push, Array.getD_eq_getD_getElem?, Array.getElem?_push]
    split
    · rename_i e; rw [e, h.size]; simpa using hx
    · have := h.vals k (by omega)
      simpa [Array.getD_eq_getD_getElem?] using this

/-- One operation that passes. -/
theorem step_passed (hV : Values t M T) (hok : tapeOk t = true) {i : Nat} (hi : i < t.ops.size) {s : TSt} (h : At t T i s)
    (hp : plainOp t.ops[i]! = true) (hg : Passed T t.ops[i]!) :
    ∃ s', tstep Ps t M s t.ops[i]! = some s' ∧ At t T (i + 1) s' ∧ s'.stores = storesOn T [t.ops[i]!] ++ s.stores ∧
      s'.units = unitsOn T [t.ops[i]!] s.units := by
  have hv := hV.op i hi
  have ref : ∀ a ∈ t.ops[i]!.refs, s.v a = T a := fun a ha => h.v (refs_of hok hi ha)
  revert ref hg hp hv
  cases t.ops[i]! with
  | nop => intro _ _ hv _; exact ⟨_, rfl, h.push (by rw [hv]; rfl), rfl, rfl⟩
  | load w a => intro _ _ hv _; exact ⟨_, rfl, h.push (by rw [hv]; rfl), rfl, rfl⟩
  | bin op a b =>
    intro _ _ hv ref
    exact ⟨_, rfl, h.push (by rw [hv, ref a (by simp [FissionOp.refs]), ref b (by simp [FissionOp.refs])]; rfl), rfl, rfl⟩
  | un op a =>
    intro _ _ hv ref
    exact ⟨_, rfl, h.push (by rw [hv, ref a (by simp [FissionOp.refs])]; rfl), rfl, rfl⟩
  | guard a pol =>
    intro _ hg hv ref
    have e : (s.v a != 0) = pol := by rw [ref a (by simp [FissionOp.refs])]; exact hg
    exact ⟨s.push 0, by simp only [tstep, ite_eq_left e], h.push (by rw [hv]; rfl), rfl, rfl⟩
  | range a b c =>
    intro _ hg hv ref
    have e : s.v a - s.v b ≤ s.v c := by
      rw [ref a (by simp [FissionOp.refs]), ref b (by simp [FissionOp.refs]), ref c (by simp [FissionOp.refs])]; exact hg
    exact ⟨s.push (s.v a), by simp only [tstep, ite_eq_left e], h.push (by rw [hv, ref a (by simp [FissionOp.refs])]; rfl), rfl, rfl⟩
  | store w a at' =>
    intro _ _ hv ref
    refine ⟨_, rfl, ?_, by simp [storesOn, ref a (by simp [FissionOp.refs])], rfl⟩
    have := h.push (x := 0) (by rw [hv]; rfl)
    exact ⟨this.size, this.vals⟩
  | storex w a b at' =>
    intro _ _ hv ref
    refine ⟨_, rfl, ?_, by simp [storesOn, ref a (by simp [FissionOp.refs]), ref b (by simp [FissionOp.refs])], rfl⟩
    have := h.push (x := 0) (by rw [hv]; rfl)
    exact ⟨this.size, this.vals⟩
  | out a slot =>
    intro _ _ hv ref
    refine ⟨_, rfl, ?_, rfl, by simp [unitsOn, ref a (by simp [FissionOp.refs])]⟩
    have := h.push (x := 0) (by rw [hv]; rfl)
    exact ⟨this.size, this.vals⟩
  | loadx w at' b =>
    intro _ _ hv ref
    exact ⟨_, rfl, h.push (by rw [hv, ref b (by simp [FissionOp.refs])]; rfl), rfl, rfl⟩
  | _ => intro hp; exact absurd hp (by simp [plainOp])

theorem storesOn_cons (o : FissionOp) (l : List FissionOp) : storesOn T (o :: l) = storesOn T l ++ storesOn T [o] := by
  cases o <;> simp [storesOn]

theorem unitsOn_cons (o : FissionOp) (l : List FissionOp) (u : UInt64) : unitsOn T (o :: l) u = unitsOn T l (unitsOn T [o] u) := by
  cases o <;> simp [unitsOn]

theorem run_passed (hV : Values t M T) (hok : tapeOk t = true) (hp : plain t = true) (hg : ∀ i, i < t.ops.size → Passed T t.ops[i]!) :
    ∀ (n i : Nat) (s : TSt), i + n = t.ops.size → At t T i s →
      ∃ s', trun Ps t M (t.ops.toList.drop i) s = some s' ∧ s'.stores = storesOn T (t.ops.toList.drop i) ++ s.stores ∧
        s'.units = unitsOn T (t.ops.toList.drop i) s.units ∧ At t T t.ops.size s' := by
  intro n
  induction n with
  | zero =>
    intro i s hi h
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    exact ⟨s, rfl, rfl, rfl, by rw [← hi]; exact h⟩
  | succ n ih =>
    intro i s hi h
    have hi' : i < t.ops.size := by omega
    have hp' : plainOp t.ops[i]! = true := by
      unfold plain at hp
      rw [Array.all_eq_true] at hp
      rw [getElem!_pos t.ops i hi']
      exact hp i hi'
    obtain ⟨s1, h1, h2, h3, h4⟩ := step_passed (Ps := Ps) hV hok hi' h hp' (hg i hi')
    obtain ⟨s2, g1, g2, g3, g4⟩ := ih (i + 1) s1 (by omega) h2
    have e : t.ops.toList.drop i = t.ops[i]! :: t.ops.toList.drop (i + 1) := by
      rw [getElem!_pos t.ops i hi', List.drop_eq_getElem_cons (by simpa using hi')]
      simp
    refine ⟨s2, ?_, ?_, ?_, g4⟩
    · rw [e, trun, h1]; exact g1
    · rw [e, storesOn_cons, g2, h3, List.append_assoc]
    · rw [e, unitsOn_cons, g3, h4]

/-- ... and its values are the table's. -/
theorem trun_of_passed (hV : Values t M T) (hok : tapeOk t = true) (hp : plain t = true) (hg : ∀ i, i < t.ops.size → Passed T t.ops[i]!) :
    ∃ fin, trun Ps t M t.ops.toList { vals := t.consts } = some fin ∧ At t T t.ops.size fin := by
  obtain ⟨s, h1, -, -, h4⟩ := run_passed (Ps := Ps) hV hok hp hg t.ops.size 0 { vals := t.consts } (by omega) ⟨rfl, fun k hk => (hV.const k hk).symm⟩
  exact ⟨s, h1, h4⟩

/-- **A tape all of whose guards pass evaluates**, to the stores and the units of the table. -/
theorem evalTape_of_passed (hV : Values t M T) (hok : tapeOk t = true) (hp : plain t = true) (hg : ∀ i, i < t.ops.size → Passed T t.ops[i]!) :
    evalTape Ps t M = some (applyStores M (storesOn T t.ops.toList), unitsOn T t.ops.toList 0) := by
  have h0 : At t T 0 { vals := t.consts } := ⟨rfl, fun k hk => (hV.const k hk).symm⟩
  obtain ⟨s, h1, h2, h3, -⟩ := run_passed (Ps := Ps) hV hok hp hg t.ops.size 0 _ (by omega) h0
  simp only [List.drop_zero, List.append_nil] at h1 h2 h3
  unfold evalTape
  rw [h1, Option.map_some, h2, h3]

end

#trjitt_verify_axioms evalTape_of_passed

end Trjitt.Decompile.TapeCode
