import Trjitt.Ir.PassBase
import Trjitt.Ir.MacroLiveness

/-! Separate canonical callx entry points from direct native block starts.
    Only freshly lifted slots can opt in. After an indirect landing the existing
    raw interpreter follows branches until it reaches a canonical entry. -/
namespace Trjitt.Ir.DirectEntries

open Trjitt.Sbpf

private def decoded (p : PackedIrProg) (pc : Nat) :=
  decodeAtWithMode p.version p.rawText pc p.version.staticSyscalls

private def agrees (p : PackedIrProg) (pc : Nat) : Bool :=
  if p.getSlot pc == .empty then true
  else match decoded p pc with
    | .ok i => decide (p.getSlot pc = IrOpView.ofInsn i)
    | .error _ => false

/-- Check the packed source before changing any landing policy. Keep native
    rejoin points at calls, continuations, loop headers and long jumps.
    Retaining call sites also keeps the block-local call flag scan complete. -/
private def scan (p : PackedIrProg) : Nat → Nat → BitSet → Option BitSet
  | 0, _, bs => some bs
  | n+1, pc, bs =>
    if agrees p pc then
      let next := match p.getSlot pc with
        | .callImm dst => ((bs.set pc).set dst.toNat).set (pc+1)
        | .callReg _ | .callSyscall _ => (bs.set pc).set (pc+1)
        | .exit => bs.set (pc+1)
        | .ja off | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off
        | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
          if off.toInt ≤ 0 || off.toInt > 2 then bs.set (jumpTargetPc pc off) else bs
        | _ => bs
      scan p n (pc+1) next
    else none

private theorem scan_ok (p : PackedIrProg) (out : BitSet) :
    ∀ n pc bs, scan p n pc bs = some out →
      ∀ i, pc ≤ i → i < pc + n → agrees p i = true := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro pc bs h i hlo hhi
    rw [scan] at h
    split at h
    · rename_i ok
      by_cases he : pc = i
      · exact he ▸ ok
      · exact ih _ _ h i (by omega) (by omega)
    · contradiction

private def sameVm (s t : PackedIrState) := s.vm = t.vm

private theorem raw_step (p : PackedIrProg) (sys : SyscallHandler) (bs : BitSet)
    (i : Insn) (s t : PackedIrState) (he : s.vm = t.vm) (a b : Bool) :
    StepOutcomeRel sameVm
      (stepOpView { p with leaders := bs } sys (.ofInsn i) s a)
      (stepOpView p sys (.ofInsn i) t b) := by
  cases i <;> simp only [stepOpView, IrOpView.ofInsn, IrOpView.slotSpan, he,
    show ∀ k, ({ p with leaders := bs }).getSlot k = p.getSlot k from fun _ => rfl]
  all_goals repeat' first | split | exact rfl | exact ⟨rfl, rfl⟩

private theorem raw_slot (p : PackedIrProg) (sys : SyscallHandler) (bs : BitSet)
    (s : PackedIrState) (i : Insn) (hcu : ¬ s.vm.cu ≤ 0) (hlt : s.vm.pc < p.numSlots)
    (hne : (p.getSlot s.vm.pc == .empty) = false)
    (hslot : p.getSlot s.vm.pc = IrOpView.ofInsn i)
    (hd : decoded p s.vm.pc = .ok i) :
    ∃ (a : Bool) (u : PackedIrState), u.vm = s.vm ∧ stepPackedIr { p with leaders := bs } sys s =
      stepOpView { p with leaders := bs } sys (.ofInsn i) u a := by
  unfold decoded at hd
  rw [hslot] at hne
  simp only [stepPackedIr, hcu, Nat.not_le.mpr hlt, ↓reduceIte,
    show ∀ k, ({ p with leaders := bs }).getSlot k = p.getSlot k from fun _ => rfl, hne,
    Bool.false_eq_true, hd, hslot]
  split
  · exact ⟨true, s, rfl, rfl⟩
  · exact ⟨false, {s with coldMidBlock := false}, rfl, rfl⟩

private theorem run_eq (p : PackedIrProg) (sys : SyscallHandler) (bs : BitSet)
    (h : ∀ i < p.numSlots, agrees p i = true) (fuel : Nat) (vm : VmState) :
    OutcomeObsEq (packedSemantics.runFuel { p with leaders := bs } sys fuel vm)
      (packedSemantics.runFuel p sys fuel vm) := by
  refine runFuel_obsEq_of_stepRel sameVm (fun _ _ he => he) ?_ fuel vm rfl
  intro s t he
  unfold sameVm at he
  by_cases hc : s.vm.cu ≤ 0
  · simp only [stepPackedIr, ← he, hc, ↓reduceIte]; exact ⟨rfl,rfl⟩
  by_cases hl : s.vm.pc < p.numSlots
  · have ha := h s.vm.pc hl
    cases hem : (p.getSlot s.vm.pc == .empty) with
    | true =>
      have hemp : p.getSlot s.vm.pc = .empty := by
        cases hh : p.getSlot s.vm.pc <;> rw [hh] at hem <;> first | rfl | cases hem
      simp only [stepPackedIr, ← he, hc, Nat.not_le.mpr hl, ↓reduceIte,
        show ∀ k, ({ p with leaders := bs }).getSlot k = p.getSlot k from fun _ => rfl,
        hemp, stepOpView, show (IrOpView.empty == .empty) = true from rfl, ite_self]
      exact ⟨rfl,rfl⟩
    | false =>
      unfold agrees at ha
      simp only [hem, Bool.false_eq_true, ↓reduceIte] at ha
      cases hd : decoded p s.vm.pc with
      | error e => simp [hd] at ha
      | ok i =>
        simp only [hd, decide_eq_true_eq] at ha
        obtain ⟨a,u,hu,ha'⟩ := raw_slot p sys bs s i hc hl hem ha hd
        rw [he] at hc hl hem ha hd
        obtain ⟨b,v,hv,hb'⟩ := raw_slot p sys p.leaders t i hc hl hem ha hd
        rw [ha', show stepPackedIr p sys t = _ from hb']
        exact raw_step p sys bs i u v (hu.trans (he.trans hv.symm)) a b
  · simp only [stepPackedIr, ← he, hc, Nat.le_of_not_gt hl, ↓reduceIte]; exact ⟨rfl,rfl⟩

def landingSet (p : PackedIrProg) : BitSet :=
  if (scanProgFlags p).hasCallReg then
    match scan p p.numSlots 0 (BitSet.empty p.numSlots) with
    | some bs => if (bs.set 0 |>.set p.entryPc).test p.entryPc then (bs.set 0).set p.entryPc else p.leaders
    | none => p.leaders
  else p.leaders

def specialize : VerifiedPackedPass packedSemantics.runFuel where
  name := "directEntries"
  run p := { p with leaders := landingSet p }
  entryPc_eq _ := rfl
  wf p h := by
    refine ⟨h.slotsSize, h.rawSize, h.entryLt, ?_⟩
    change (landingSet p).test p.entryPc = true
    unfold landingSet
    split
    · split
      · split
        · assumption
        · exact h.entryLead
      · exact h.entryLead
    · exact h.entryLead
  sound p sys _ fuel vm _ := by
    unfold landingSet
    split
    · split
      · rename_i bs he
        split
        · exact run_eq p sys _ (fun i hi => scan_ok p bs _ _ _ he i (by omega) (by omega)) fuel vm
        · exact OutcomeObsEq.refl _
      · exact OutcomeObsEq.refl _
    · exact OutcomeObsEq.refl _

#trjitt_verify_axioms scan_ok
#trjitt_verify_axioms raw_step
#trjitt_verify_axioms raw_slot
#trjitt_verify_axioms run_eq
#trjitt_verify_axioms specialize

end Trjitt.Ir.DirectEntries
