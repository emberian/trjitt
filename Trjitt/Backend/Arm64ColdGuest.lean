import Trjitt.Backend.Arm64ProgramSim
import Trjitt.Backend.X64ColdBroke

/-!
# The guest along an underfunded block

`Quiet p toks pc`: the run over the words `toks` from `pc` visits one-unit slots without window accesses. `quiet_of_success` reads that
off the pool builder; `fated_of_quiet` says that a guest that cannot pay for all of the words halts where the run over them does.
-/

namespace Trjitt.Backend.Arm64Cold

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend.ColdOp Trjitt.Backend.Arm64ProgramSim

set_option autoImplicit false

/-- A run over one-unit slots that do not read the window cache. -/
inductive Quiet (p : PackedIrProg) : Nat → List Token → Prop
  | stop (pc : Nat) : Quiet p pc []
  | next {pc stride : Nat} {tok : Token} {rest : List Token} (lt : pc < p.numSlots) (dec : decodeColdIrSlot p pc false = .ok (stride, some tok))
      (unit : unitSlot (p.getSlot pc) = true) (win : readsWin (p.getSlot pc) = false) (tail : Quiet p (pc + stride) rest) : Quiet p pc (tok :: rest)

theorem Quiet.path {p : PackedIrProg} {pc : Nat} {toks : List Token} (h : Quiet p pc toks) : ColdPath p pc toks := by
  induction h with
  | stop pc => exact .stop pc
  | next lt dec unit _ _ ih => exact .next lt dec unit ih

/-- **What an accepted run appends**: a reference per slot but the last, and the end mark. -/
theorem quiet_of_success {p : PackedIrProg} {first last cost : Nat} (positive : 0 < cost)
    (plain : ∀ pc, first ≤ pc → pc < last → unitSlot (p.getSlot pc) = true ∧ readsWin (p.getSlot pc) = false) (n : Nat) (pool : ColdPool) (pc count : Nat)
    (lo : first ≤ pc) (ok : (ColdPool.appendRun.go p last cost pool pc count n).2 = true) :
    ∃ toks, Quiet p pc toks ∧ count + toks.length + 1 = cost ∧ Issued pool toks (ColdPool.appendRun.go p last cost pool pc count n).1 := by
  obtain ⟨toks, path, len, iss⟩ := path_of_success positive (fun pc a b => (plain pc a b).1) n pool pc count lo ok
  refine ⟨toks, ?_, len, iss⟩
  clear iss
  induction n generalizing pool pc count toks with
  | zero => contradiction
  | succ n ih =>
    rw [ColdPool.appendRun.go] at ok
    split at ok
    · rename_i past
      simp [Nat.ne_of_gt positive] at ok
    rename_i inside
    have hi : pc < last := by omega
    cases path with
    | stop => exact .stop _
    | @next _ stride tok rest lt dec unit tail =>
      simp only [inline, dec] at ok
      split at ok
      · rename_i final
        split at ok
        · rename_i debit
          simp only [Bool.and_eq_true, beq_iff_eq] at debit
          simp only [List.length_cons] at len
          omega
        · cases ok
      · simp only [List.length_cons] at len
        exact .next lt dec unit (plain pc lo hi).2 (ih _ (pc + stride) (count + 1) (by omega) ok rest tail (by omega))

/-- **A guest that cannot pay for all of the words halts**, where the run over them does. -/
theorem fated_of_quiet {ir : PackedIrProg} {sys : SyscallHandler} (hop : OperandWf ir) (hgap : ir.cfg.enableStackFrameGaps = false) {pc : Nat} {toks : List Token} (hl : Quiet ir pc toks) :
    ∀ {s t : PackedIrState} {code : ExitCode} {vm : VmState}, SameVm s t → s.vm.pc = pc → s.vm.cu.toInt ≤ toks.length → replay ir sys toks s = .halt code vm → Fated ir sys code vm t := by
  induction hl with
  | stop pc =>
    intro s t code vm hsm hpc hcu hr
    cases hr
    rw [hsm.1] at hcu ⊢
    exact .now (stepPackedIr_cu_le_zero ir sys t (by rw [Int64.le_iff_toInt_le]; simpa using hcu))
  | @next pc stride tok rest lt dec hu hw _ ih =>
    intro s t code vm hsm hpc hcu hr
    have hsame := slot_same sys hop hgap lt hu dec hsm (by rw [← hsm.1]; exact hpc) (fun h => by rw [hw] at h; cases h)
    have hm := slot_moved sys hop lt hu dec hpc hsm.2.1
    rw [replay] at hr
    revert hsame hm hr
    cases stepToken ir sys tok s false with
    | cont s1 =>
      cases ht : stepPackedIr ir sys t with
      | cont t1 =>
        intro hr hs1 hm
        obtain ⟨hpos, h2, h3⟩ : ¬ s.vm.cu ≤ 0 ∧ s1.vm.pc = pc + stride ∧ s1.vm.cu = s.vm.cu - 1 := hm
        have hge : (1 : Int64) ≤ s.vm.cu := Int64.le_iff_toInt_le.mpr (by
          rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at hpos
          rw [show (1 : Int64).toInt = 1 by decide]; omega)
        refine .later (.inl ⟨ht, rfl⟩) (ih hs1 h2 ?_ hr)
        rw [h3, Int64.toInt_sub_of_le _ _ (by decide) hge, show (1 : Int64).toInt = 1 by decide]
        rw [List.length_cons] at hcu
        omega
      | halt => intro _ hs1; exact hs1.elim
      | contSpan => intro _ hs1; exact hs1.elim
      | haltSpan => intro _ hs1; exact hs1.elim
    | halt c v =>
      cases ht : stepPackedIr ir sys t with
      | halt c' v' =>
        intro hr hs1 _
        obtain ⟨rfl, rfl⟩ : c = c' ∧ v = v' := hs1
        cases hr
        exact .now ht
      | cont => intro _ hs1; exact hs1.elim
      | contSpan => intro _ hs1; exact hs1.elim
      | haltSpan => intro _ hs1; exact hs1.elim
    | contSpan => intro _ _ hm; exact hm.elim
    | haltSpan => intro _ _ hm; exact hm.elim

#trjitt_verify_axioms quiet_of_success
#trjitt_verify_axioms fated_of_quiet

end Trjitt.Backend.Arm64Cold
