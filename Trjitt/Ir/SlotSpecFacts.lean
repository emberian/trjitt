import Trjitt.AxiomGate
import Trjitt.Ir.PassBase
import Trjitt.Ir.SlotSpecCert

/-!
# Handler independence of a residual (`Trjitt.Ir.SlotSpec`)

If no slot of a program is a syscall from a set `D` (for instance the two cross-program
invocation syscalls) and no slot is an indirect call, then no run of that program ever calls
a handler for a hash in `D`: replacing those handlers by anything leaves every outcome
unchanged. For a pruned residual this is a fact about one call envelope that the whole
program does not have, because the slots that could reach those syscalls were pruned.
-/

namespace Trjitt.Ir.SlotSpec

open Trjitt.Sbpf Trjitt.Backend

/-- Slots allowed in a program that is independent of the handlers for `D`: plain
    instructions, direct calls, exit, no-ops, and syscalls outside `D`. No indirect call. -/
def factOp (D : UInt32 → Bool) : IrOpView → Bool
  | .empty | .alu64Imm _ _ _ | .alu64Reg _ _ _ | .alu32Imm _ _ _ | .alu32Reg _ _ _
  | .endian _ _ | .lddw _ _ | .ldx _ _ _ _ | .stx _ _ _ _ | .stImm _ _ _ _ | .ja _
  | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .callImm _ | .exit | .nop _ => true
  | .callSyscall h => !D h
  | _ => false

/-- Every slot of `R` satisfies `factOp D`. -/
def factScan (D : UInt32 → Bool) (R : PackedIrProg) : Bool :=
  allBelow (fun pc => factOp D (R.getSlot pc)) R.numSlots

theorem factOp_sys (D : UInt32 → Bool) (R : PackedIrProg) (sys sys' : SyscallHandler)
    (hsame : ∀ h, D h = false → sys' h = sys h) (op : IrOpView) (s : PackedIrState) (c : Bool)
    (hop : factOp D op = true) :
    stepOpView R sys' op s c = stepOpView R sys op s c := by
  cases op <;> first
    | rfl
    | (simp only [factOp, Bool.not_eq_true'] at hop
       simp only [stepOpView, hsame _ hop])
    | (simp only [factOp] at hop; cases hop)

theorem factOp_warm (D : UInt32 → Bool) (R : PackedIrProg) (sys : SyscallHandler)
    (op : IrOpView) (s : PackedIrState) (hop : factOp D op = true) :
    (∀ s', stepOpView R sys op s false = .cont s' → s'.coldMidBlock = false) ∧
    (∀ e s' sv, stepOpView R sys op s false = .contSpan e s' sv → s'.coldMidBlock = false) := by
  cases op <;> first
    | (simp only [factOp, Bool.false_eq_true] at hop; done)
    | (refine ⟨fun s' h => ?_, fun e s' sv h => ?_⟩ <;>
        simp only [stepOpView, stepMacroFixed, stepMacroCond] at h <;>
        (repeat' split at h) <;>
        first
          | (injection h with h; subst h; rfl)
          | (injection h with h1 h2 h3; subst h2; rfl)
          | cases h)

/-- Lockstep lifter for one program under two handlers. -/
theorem runState_obsEq_of_stepRel2 {p : PackedIrProg} {sys' sys : SyscallHandler}
    (Rel : PackedIrState → PackedIrState → Prop)
    (hvm : ∀ st1 st2, Rel st1 st2 → st1.vm = st2.vm)
    (hstep : ∀ st1 st2, Rel st1 st2 →
      StepOutcomeRel Rel (stepPackedIr p sys' st1) (stepPackedIr p sys st2)) :
    ∀ (fuel : Nat) (st1 st2 : PackedIrState), Rel st1 st2 →
      OutcomeObsEq (packedSemantics.runState p sys' fuel st1)
                   (packedSemantics.runState p sys fuel st2) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro st1 st2 hR
    cases fuel with
    | zero =>
      simp only [PackedSemantics.runState]
      rw [hvm st1 st2 hR]; exact OutcomeObsEq.refl _
    | succ f =>
      simp only [PackedSemantics.runState, packedSemantics]
      have hs := hstep st1 st2 hR
      cases h1 : stepPackedIr p sys' st1 <;> cases h2 : stepPackedIr p sys st2 <;>
        rw [h1, h2] at hs
      case cont.cont =>
        exact ih f (Nat.lt_succ_self f) _ _ hs
      case contSpan.contSpan =>
        obtain ⟨rfl, hR', hsv⟩ := hs
        dsimp only
        split
        · exact ih (f - _) (by omega) _ _ hR'
        · rw [hsv (f + 1)]; exact OutcomeObsEq.refl _
      case halt.halt =>
        obtain ⟨rfl, rfl⟩ := hs
        exact OutcomeObsEq.refl _
      case haltSpan.haltSpan =>
        obtain ⟨rfl, rfl, rfl, hsv⟩ := hs
        dsimp only
        split
        · exact OutcomeObsEq.refl _
        · rw [hsv (f + 1)]; exact OutcomeObsEq.refl _
      all_goals exact False.elim hs

/-- **Handler independence.** A program whose slots all satisfy `factOp D` produces the same
    outcome under any two handlers that agree outside `D`. -/
theorem syscall_independent (D : UInt32 → Bool) (R : PackedIrProg)
    (hscan : factScan D R = true) (sys sys' : SyscallHandler)
    (hsame : ∀ h, D h = false → sys' h = sys h) (fuel : Nat) (st : VmState) :
    OutcomeObsEq (packedSemantics.runFuel R sys' fuel st) (packedSemantics.runFuel R sys fuel st) := by
  have hall := allBelow_spec _ _ hscan
  refine runState_obsEq_of_stepRel2 (fun s2 s1 => s2 = s1 ∧ s1.coldMidBlock = false)
    (fun _ _ h => by rw [h.1]) ?_ fuel { vm := st } { vm := st } ⟨rfl, rfl⟩
  intro s2 s1 ⟨heq, hw⟩
  subst heq
  by_cases hcu : s2.vm.cu ≤ 0
  · simp only [stepPackedIr, hcu, ↓reduceIte]; exact ⟨rfl, rfl⟩
  by_cases hlt : s2.vm.pc < R.numSlots
  rotate_left
  · simp only [stepPackedIr, hcu, Nat.le_of_not_gt hlt, ↓reduceIte]; exact ⟨rfl, rfl⟩
  have hge : ¬ s2.vm.pc ≥ R.numSlots := Nat.not_le.mpr hlt
  have hcoldb : (s2.coldMidBlock && !R.isLeader s2.vm.pc) = false := by rw [hw]; rfl
  have h1 : ∀ sy : SyscallHandler, stepPackedIr R sy s2 =
      stepOpView R sy (R.getSlot s2.vm.pc) { s2 with coldMidBlock := false } false := by
    intro sy
    simp only [stepPackedIr, hcu, hge, hcoldb, ↓reduceIte, Bool.false_eq_true]
  have hop := hall s2.vm.pc hlt
  rw [h1 sys', h1 sys, factOp_sys D R sys sys' hsame _ _ false hop]
  obtain ⟨hc1, hc2⟩ := factOp_warm D R sys (R.getSlot s2.vm.pc) { s2 with coldMidBlock := false } hop
  cases ho : stepOpView R sys (R.getSlot s2.vm.pc) { s2 with coldMidBlock := false } false with
  | halt c vm => exact ⟨rfl, rfl⟩
  | cont s' => exact ⟨rfl, hc1 s' ho⟩
  | contSpan e s' sv => exact ⟨rfl, ⟨rfl, hc2 e s' sv ho⟩, fun _ => rfl⟩
  | haltSpan e c vm sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

/-- A model that answers no hash in `D` is sound for every handler that agrees outside `D`
    with one it is sound for. -/
theorem SysModel.Sound.agree {M : SysModel} {sys sys' : SyscallHandler} (h : M.Sound sys)
    (D : UInt32 → Bool) (hMD : ∀ hash t T, D hash = true → M hash t T = none)
    (hsame : ∀ hash, D hash = false → sys' hash = sys hash) : M.Sound sys' := by
  intro hash s t T t' T' hrel hm s' hs
  cases hD : D hash with
  | true => rw [hMD hash t T hD] at hm; cases hm
  | false =>
    rw [hsame hash hD] at hs
    exact h hash s t T t' T' hrel hm s' hs

#trjitt_verify_axioms syscall_independent
#trjitt_verify_axioms SysModel.Sound.agree

end Trjitt.Ir.SlotSpec
