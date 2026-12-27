-- SPDX-License-Identifier: Apache-2.0
import Trjitt.CpiSolanaReadsWitness

/-!
# The account bytes marked by the two-program example

The bounds in `call_reads` and `call_writes` supply one direction. For the other,
follow the callee's load and store through the two layouts, then carry the marks
back through the caller's 17 instructions before the call.
-/
namespace Trjitt.CpiSolanaReads.Witness
open Sbpf Analysis Ir.SlotSpec SvmSyscalls RunReads CpiSolana ExportsProved
open Cpi (cpi enough)
open Decompile.FissionCert hiding Look Ended Result byteOf

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

private theorem callee_marks (y : SyscallHandler) (V : SysView) :
    runReads callee.prog V y 4021 entryB (.flat .input 96) ∧
    runWrites callee.prog V y 4021 entryB (.flat .input 168) := by
  obtain ⟨i0, i1, _, sz, cfg⟩ := callee_insns
  obtain ⟨pc, cu, regs⟩ := entryB_regs
  obtain ⟨load, store⟩ := spot_in (m := entryB.mem)
    (by rw [entryB_mem.2]) entryB_stack (by rw [entryB_mem.1]) entryB_size
  have a : entryB.getReg 1 + sextOff 96 = 0x400000060 := by
    unfold VmState.getReg
    rw [regs]
    decide
  have fuel : ¬ entryB.cu ≤ 0 := by rw [cu]; decide
  have pos : ¬ entryB.pc ≥ callee.prog.numSlots := by rw [pc, sz]; decide
  constructor
  · change runReads callee.prog V y (4020 + 1) entryB _
    rw [runReads]
    refine Or.inl ⟨fuel, pos, ?_⟩
    rw [pc, i0]
    refine ⟨.flat .input 96, ?_, 0, by decide, rfl⟩
    rw [cfg, a]
    exact load
  · let t : VmState := { entryB with regs := entryB.regs.set! 2 5, cu := 4019, pc := 1 }
    have firstStep : stepInsn callee.prog y entryB = .cont t := by
      have five : readAt entryB.mem .b1 (.flat .input 96) = 5 := by
        show (entryB.mem.input.data.get! 96).toUInt64 = 5
        rw [entryB_five]
        rfl
      rw [stepInsn_ldx callee.prog y entryB .b1 2 1 96 fuel pos (by rw [pc]; exact i0),
        load_eq, cfg, a, show MemWidth.b1.bytes = 1 from rfl, load]
      simp only [Option.map_some, five]
      unfold VmState.setReg
      simp only [pc, cu]
      rfl
    have b : t.getReg 1 + sextOff 168 = 0x4000000a8 := by
      show (entryB.regs.set! 2 5)[1]! + sextOff 168 = _
      rw [regs]
      decide
    change runWrites callee.prog V y (4019 + 1 + 1) entryB _
    rw [runWrites]
    right
    rw [firstStep]
    change runWrites callee.prog V y (4019 + 1) t _
    rw [runWrites]
    refine Or.inl ⟨by change ¬ (4019 : Int64) ≤ 0; decide,
      by change ¬ 1 ≥ callee.prog.numSlots; rw [sz]; decide, ?_⟩
    rw [show t.pc = 1 from rfl, i1]
    refine ⟨.flat .input 168, ?_, ?_, 0, by decide, rfl⟩
    · rw [cfg, b]
      exact store
    · rfl

/-- The early invocation marks the source through the callee and the destination
    through a successful return, without using the account-clearing alternative. -/
theorem call_marks :
    (view 1 (first early)).rd INVOKE_C called (.flat .input 96) ∧
    (view 1 (first early)).wr INVOKE_C called (.flat .input 168) := by
  obtain ⟨rd, wr⟩ := callee_marks (sys 0 (second early)) (view 0 (second early))
  obtain ⟨z, halt, _⟩ := callee_run (sys 0 (second early)) (view 0 (second early))
  obtain ⟨x, cont, _⟩ := call_goes
  simp only [view, viewOf, calls_it, ↓reduceIte]
  constructor
  · refine Or.inr (Or.inr ⟨second early, entryB, asks', .flat .input 96, ?_, ?_⟩)
    · rw [enough_entryB]
      exact rd
    · exact ⟨second early, entryB, 96, 96, 8, asks, rfl,
        second_lay (A := early) (j := 96) (by decide) (by decide),
        lay_pos (first_ok early) (first_lay (j := 96) (by decide) (by decide)), rfl⟩
  · refine ⟨⟨x, cont⟩, Or.inr ⟨second early, entryB, z, asks', ?_, ?_⟩⟩
    · rw [enough_entryB]
      exact halt
    · rw [enough_entryB]
      exact Or.inl ⟨168, 80, rfl, by rw [called_facts.2.2]; decide,
        first_lay (A := early) (j := 168) (by decide) (by decide),
        Or.inr ⟨168, lay_pos (second_ok early) (second_lay (j := 168) (by decide) (by decide)), wr⟩⟩

theorem call_marks_iff {o : Nat} (ho : o < 4096) :
    ((view 1 (first early)).rd INVOKE_C called (.flat .input (96 + o)) ↔ o = 0) ∧
    ((view 1 (first early)).wr INVOKE_C called (.flat .input (96 + o)) ↔ o = 72) :=
  ⟨⟨call_reads ho, by rintro rfl; exact call_marks.1⟩,
   ⟨call_writes ho, by rintro rfl; exact call_marks.2⟩⟩

private theorem lift_marks {P : VerifiedProgram} {y : SyscallHandler} {V : SysView}
    {p q : Spot} : ∀ (n k : Nat) {s : VmState}, quietly P y n s = true →
    runReads P V y k (after P y n s) p → runWrites P V y k (after P y n s) q →
    runReads P V y (n + k) s p ∧ runWrites P V y (n + k) s q
  | 0, k, s, _, hr, hw => by rw [Nat.zero_add]; exact ⟨hr, hw⟩
  | n + 1, k, s, h, hr, hw => by
    unfold quietly at h
    rw [Bool.and_eq_true] at h
    obtain ⟨t, _, step, _⟩ := quiet_step h.1
    have e : last (stepInsn P y s) = t := by rw [step]; rfl
    have next := h.2
    unfold after at hr hw
    rw [e] at next hr hw
    obtain ⟨r, w⟩ := lift_marks n k next hr hw
    rw [Nat.add_right_comm n 1 k]
    simp only [runReads, runWrites, step]
    exact ⟨Or.inr r, Or.inr w⟩

/-- Exactly one read and one write in the 4096 data bytes of the caller's run. -/
theorem caller_marks_iff {o : Nat} (ho : o < 4096) :
    (runReads caller.prog (view 1 (first early)) (sys 1 (first early)) 20 (start early)
      (.flat .input (96 + o)) ↔ o = 0) ∧
    (runWrites caller.prog (view 1 (first early)) (sys 1 (first early)) 20 (start early)
      (.flat .input (96 + o)) ↔ o = 72) := by
  let s := after caller.prog (sys 1 (first early)) 17 (start early)
  have hp : s.pc = 18 ∧ s.cu = 4983 := by
    dsimp only [s]
    decide +kernel
  have h1 : ¬ s.cu ≤ 0 := by rw [hp.2]; decide
  have h2 : ¬ s.pc ≥ caller.prog.numSlots := by rw [hp.1, caller_insns.2.2]; decide
  have h3 : caller.prog.insns[s.pc]! = some (.callSyscall INVOKE_C) := by
    rw [hp.1]; exact caller_insns.1
  obtain ⟨r, w⟩ := lift_marks (P := caller.prog) (y := sys 1 (first early))
    (V := view 1 (first early)) (p := .flat .input 96)
    (q := .flat .input 168) 17 3 steps_quiet
    (by change runReads _ _ _ 3 s _; rw [runReads]; refine Or.inl ⟨h1, h2, ?_⟩; rw [h3]; exact call_marks.1)
    (by change runWrites _ _ _ 3 s _; rw [runWrites]; refine Or.inl ⟨h1, h2, ?_⟩; rw [h3]; exact call_marks.2)
  obtain ⟨_, _, _, _, hr, hw⟩ := caller_run
  exact ⟨⟨hr o ho, by rintro rfl; exact r⟩, ⟨hw o ho, by rintro rfl; exact w⟩⟩

#trjitt_verify_axioms call_marks
#trjitt_verify_axioms call_marks_iff
#trjitt_verify_axioms caller_marks_iff

end Trjitt.CpiSolanaReads.Witness
