import Trjitt.Decompile.Token2022Examples

namespace Trjitt.Decompile.Token2022FullSpec
open Sbpf Layout Sym Token Token2022 Token2022Static

set_option maxRecDepth 48000
set_option maxHeartbeats 3000000

theorem known_witness (r : Route) : ∀ x ∈ known r, (fixture r).get! x.1 = x.2 := by
  have h : (known r).all (fun x => decide (x.1 < (offsets r).ix+42) &&
      decide (sampleByte r x.1 = x.2)) = true := by cases r <;> decide +kernel
  intro x hx
  have ha := List.all_eq_true.mp h x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
  exact (witness_read r _ ha.1).trans ha.2

theorem guards_witness (r : Route) :
    ∀ x ∈ guards r, x.holds (envOf (fixture r)) := by
  have h : (guards r).all (matchesTest (sparse r)) = true := by cases r <;> decide +kernel
  intro x hx
  have ok := List.all_eq_true.mp h x hx
  rw [← input_witness] at ok
  cases x <;> simp only [matchesTest,observe_eq,beq_iff_eq,Cond.holds] at ok ⊢
  · exact ok
  · cases ok

theorem pre_witness (r : Route) (steps cu : Nat) (rc : UInt64) :
    (path r steps cu rc).Pre r (fixture r) :=
  ⟨witness_size r, known_witness r, guards_witness r⟩

#trjitt_verify_axioms known_witness
#trjitt_verify_axioms guards_witness
#trjitt_verify_axioms pre_witness
end Trjitt.Decompile.Token2022FullSpec
