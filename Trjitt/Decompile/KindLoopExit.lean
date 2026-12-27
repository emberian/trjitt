-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindLoopSandwich

/-!
# Selecting a settlement entry

Use all normal edges of the caller, including untaken branches. In an
outlined walk the call itself is the region in the caller. Only a normal
return resumes there. Faults and exhaustion stay with the base machine.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

structure LoopExit where
  head : Nat
  after : Nat
  body : Array Bool
  deriving Inhabited

namespace LoopExit

def inside (c : LoopExit) (p : Nat) := c.body.getD p false

/-- Normal edges in the calling function. A call has its return edge. -/
def valid (c : LoopExit) (P : VerifiedProgram) : Bool :=
  c.inside c.head && !(c.inside c.after) && (outer P).getD c.head false &&
  (P.insns.getD c.after none).isSome &&
  (List.range c.body.size).all fun i =>
    !c.inside i || (decide (i < P.numSlots) && !(nextPcs P i).isEmpty &&
      (nextPcs P i).all fun j => c.inside j || j == c.after)

/-- A finite normal path, ending as soon as it leaves the region. -/
inductive Leaves (P : VerifiedProgram) (c : LoopExit) : Nat → Nat → Prop
  | out {p q} : c.inside p = true → q ∈ nextPcs P p → c.inside q = false → Leaves P c p q
  | step {p q r} : c.inside p = true → q ∈ nextPcs P p → Leaves P c q r → Leaves P c p r

/-- No unobserved normal edge can skip the exit. -/
theorem postdominates {P : VerifiedProgram} {c : LoopExit} (ok : c.valid P = true)
    {p q : Nat} (path : Leaves P c p q) : q = c.after := by
  induction path with
  | step _ _ _ ih => exact ih
  | @out p q hp edge hq =>
    have hlt : p < c.body.size := by
      apply Nat.lt_of_not_ge
      intro h
      simp [inside, Array.getD_eq_getD_getElem?, Nat.not_lt_of_ge h] at hp
    simp only [valid, Bool.and_eq_true] at ok
    have h := (List.all_eq_true.mp ok.2) p (List.mem_range.mpr hlt)
    simp only [hp, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    simpa [hq] using List.all_eq_true.mp h.2 q edge

/-- A loop reached from the entry without first going through its head
    has a side entrance. Exclude those PCs from the reverse traversal. -/
def avoiding (P : VerifiedProgram) (head : Nat) : Array Bool :=
  let rec go : Nat → List Nat → Array Bool → Array Bool
    | 0, _, v | _, [], v => v
    | n+1, p :: ps, v =>
      if p == head || v.getD p true then go n ps v
      else go n (nextPcs P p ++ ps) (v.set! p true)
  go (4 * P.numSlots + 4) [P.entryPc] (Array.replicate P.numSlots false)

/-- Recover a natural loop from its dominated latches, or a walk outlined
    as a direct call. Refuse multiple exit destinations. -/
private def candidate (P : VerifiedProgram) (head : Nat) : Option LoopExit := do
  let own := outer P
  guard (own.getD head false)
  let some i := P.insns.getD head none | none
  let pcs := List.range P.numSlots
  let body ← match i with
    | .callImm _ => pure ((Array.replicate P.numSlots false).set! head true)
    | _ => do
      let avoid := avoiding P head
      let before := pcs.foldl (init := Array.replicate P.numSlots ([] : List Nat)) fun a p =>
        if !own.getD p false then a else (nextPcs P p).foldl (fun b j => b.modify j (p :: ·)) a
      let tails := (before.getD head []).filter fun p => !avoid.getD p false
      guard (!tails.isEmpty)
      let body := loopBody before head tails
      guard (!pcs.any fun p => body.getD p false && avoid.getD p false)
      pure body
  let some after := pcs.findSome? fun p =>
    if body.getD p false then (nextPcs P p).find? fun q => !body.getD q false else none | none
  return ⟨head, after, body⟩

def atHead (P : VerifiedProgram) (head : Nat) : Option LoopExit :=
  (candidate P head).filter fun c => c.valid P

theorem selected {P : VerifiedProgram} {head : Nat} {c : LoopExit}
    (h : atHead P head = some c) : c.valid P = true :=
  (Option.filter_eq_some_iff.mp h).2

/-- In a caller, r6 through r10 are restored on return. -/
def writes (P : VerifiedProgram) (c : LoopExit) : List Nat := Id.run do
  let mut regs := []
  for i in [0:c.body.size] do
    if c.inside i then
      if let some insn := P.insns.getD i none then
        let rs := match insn with
          | .callImm _ | .callReg _ => List.range 6
          | _ => (regsOf insn).2
        for r in rs do
          if !regs.contains r then regs := r :: regs
  return regs

open TickWitness in
theorem tick_single_exit :
    let c : LoopExit := ⟨4, 7, #[false,false,false,false,true,true,true]⟩
    c.valid tickProg = true ∧ Leaves tickProg c 4 7 ∧
    (atHead tickProg 4).map (·.after) = some 7 ∧
    ({ c with after := 8 }).valid tickProg = false := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  exact .step (q := 5) rfl (by decide) (.step (q := 6) rfl (by decide) (.out rfl (by decide) rfl))

open TickWitness in
/-- A second normal exit at an unprofiled guard must rule out this cut. -/
theorem cold_exit_rejected :
    let P := { tickProg with insns := tickInsns.set! 4 (some (.jcc64Imm .eq 2 3 0)) }
    (atHead P 4).isNone = true := by decide +kernel

end LoopExit
end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.LoopExit.postdominates
#trjitt_verify_axioms Trjitt.Decompile.Kind.LoopExit.tick_single_exit
#trjitt_verify_axioms Trjitt.Decompile.Kind.LoopExit.selected
#trjitt_verify_axioms Trjitt.Decompile.Kind.LoopExit.cold_exit_rejected
