-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatParts
import Trjitt.Tactics.OpenPrivate

/-!
# Two programs that agree step by step under facts

`p'` differs from `p` in slots only. `Inv q` holds of the machine whenever it comes to slot `q`; under it the slot of `p'` does what the slot of `p` does.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Fwd

open Trjitt.Sbpf Trjitt.FastByteSlab

open_private Trjitt.Ir.FusedPipeline.stepOpView_ofInsn_cold_step_fp Trjitt.Ir.FusedPipeline.decodeAtWithMode_call_rawOpcode_fp Trjitt.Ir.FusedPipeline.stepOpView_nonCall_frames_cold_fp from Trjitt.Ir.FusedPipeline

/-- `Inv q` holds in front of slot `q`, on every way there. -/
structure Lockstep (p' p : PackedIrProg) (Inv : Nat → VmState → Prop) : Prop where
  header : ProgHeaderEq p' p
  empty  : ∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty)
  entry  : ∀ vm, Inv p.entryPc vm
  behind : ∀ q < p.numSlots, q + 1 < p.numSlots → Returns p q → ∀ vm, Inv (q + 1) vm
  callee : ∀ q < p.numSlots, ∀ c, p.getSlot q = .callImm c → c.toNat < p.numSlots → p.getSlot c.toNat ≠ .empty → ∀ vm, Inv c.toNat vm
  lead   : HasCallx p → ∀ t < p.numSlots, p.isLeader t = true → ∀ vm, Inv t vm
  step   : ∀ q < p.numSlots, ∀ sys (st : PackedIrState), RegsWf st.vm → ¬ st.vm.cu ≤ 0 → st.vm.pc = q → PackedIrStateValid st → Inv q st.vm →
    stepOpView p' sys (p'.getSlot q) st false = stepOpView p sys (p.getSlot q) st false
  flow   : ∀ q < p.numSlots, (p.getSlot q).isCall = false → ∀ sys (st st' : PackedIrState), RegsWf st.vm → ¬ st.vm.cu ≤ 0 → st.vm.pc = q → st.coldMidBlock = false → Inv q st.vm →
    HasFlowEdge p q st'.vm.pc → st'.vm.pc < p.numSlots → (stepOpView p sys (p.getSlot q) st false = .cont st' ∨ ∃ e sv, stepOpView p sys (p.getSlot q) st false = .contSpan e st' sv) → Inv st'.vm.pc st'.vm

theorem push_get_lt {α : Type} [Inhabited α] (a : Array α) (v : α) (i : Nat) (hi : i < a.size) : (a.push v)[i]! = a[i]! := by
  rw [getElem!_pos _ i (by rw [Array.size_push]; omega), Array.getElem_push_lt hi, getElem!_pos _ i hi]
theorem push_get_eq {α : Type} [Inhabited α] (a : Array α) (v : α) : (a.push v)[a.size]! = v := by
  rw [getElem!_pos _ a.size (by rw [Array.size_push]; omega), Array.getElem_push_eq]
theorem pop_get {α : Type} [Inhabited α] (a : Array α) (i : Nat) (hi : i < a.size - 1) : a.pop[i]! = a[i]! := by
  have hi' : i < a.pop.size := by rw [Array.size_pop]; exact hi
  rw [getElem!_pos a.pop i hi', getElem!_pos a i (by omega), Array.getElem_pop]

theorem Lockstep.sound {p' p : PackedIrProg} {Inv : Nat → VmState → Prop} (h : Lockstep p' p Inv) (sys : SyscallHandler) (hsys : SyscallPcWf sys) (fuel : Nat) (vm : VmState)
    (hentry : EntryState p vm) : OutcomeObsEq (packedSemantics.runFuel p' sys fuel vm) (packedSemantics.runFuel p sys fuel vm) := by
  let R : PackedIrState → PackedIrState → Prop := fun st1 st2 =>
    st1 = st2 ∧ RegsWf st2.vm ∧ PackedIrStateValid st2 ∧ (st2.coldMidBlock = false → st2.vm.pc < p.numSlots → Inv st2.vm.pc st2.vm) ∧ (st2.coldMidBlock = true → HasCallx p) ∧
    ∀ i, i < st2.vm.frames.size → st2.vm.frames[i]!.returnPc < p.numSlots → ∀ vm, Inv st2.vm.frames[i]!.returnPc vm
  apply runFuel_obsEq_of_stepRel R (fun _ _ h => congrArg PackedIrState.vm h.1)
  · intro st st2 ⟨hstEq, hregs, hval, hinv, hcold, hframes⟩
    subst hstEq
    have hvalAll := fun st' => (stepPackedIr_preserves_valid p sys (st := st) (st' := st') hval).1
    have hvalSpan := fun st' e sv h => ((stepPackedIr_preserves_valid p sys (st := st) (st' := st') hval).2.1 e sv h).1
    unfold stepPackedIr at hvalAll ⊢
    rw [h.header.numSlots_eq, h.header.isLeader_eq, h.empty, h.header.version_eq, h.header.rawText_eq]
    split
    · exact ⟨rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl⟩
      · rename_i hcu hpcGe
        have hpcLt : st.vm.pc < p.numSlots := by omega
        rw [ite_eq_right hcu, ite_eq_right hpcGe] at hvalAll
        split
        · rename_i hcoldCond
          rw [ite_eq_left hcoldCond] at hvalAll
          have hcoldT : st.coldMidBlock = true := by simp only [Bool.and_eq_true] at hcoldCond; exact hcoldCond.1
          have hcx := hcold hcoldT
          split
          · exact ⟨rfl, rfl⟩
          · rename_i hne
            rw [ite_eq_right hne] at hvalAll
            cases hdec : decodeAtWithMode p.version p.rawText st.vm.pc p.version.staticSyscalls with
            | error _ => exact ⟨rfl, rfl⟩
            | ok insn =>
              rw [hdec] at hvalAll
              have hcongr : stepOpView p' sys (IrOpView.ofInsn insn) st true = stepOpView p sys (IrOpView.ofInsn insn) st true := by
                apply stepOpView_congr_prog p' p sys (IrOpView.ofInsn insn) st true h.header h.empty
                rintro ⟨_, _, _, _, _, _, _, _, _, _, hmac⟩
                cases insn <;> cases hmac
              dsimp only at hvalAll ⊢; rw [hcongr]
              have hcoldStep := fun st' => stepOpView_ofInsn_cold_step_fp p sys hsys insn (st := st) (st' := st') hregs
              cases hres : stepOpView p sys (IrOpView.ofInsn insn) st true with
              | halt c v => exact ⟨rfl, rfl⟩
              | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | contSpan e st' sv => exact False.elim ((hcoldStep st').2 e sv hres)
              | cont st' =>
                have hregStep := stepOpView_preserves_regsWf p sys hsys (IrOpView.ofInsn insn) (st := st) (st' := st') true hregs
                obtain ⟨hcold', hfrCase⟩ := (hcoldStep st').1 hres
                refine ⟨rfl, hregStep.1 hres, hvalAll st' hres, fun hcF hlt' => ?_, fun _ => hcx, fun i hi hretLt => ?_⟩
                · have hlead : p.isLeader st'.vm.pc = true := by
                    rw [hcF] at hcold'
                    cases hl : p.isLeader st'.vm.pc
                    · rw [hl] at hcold'; cases hcold'
                    · rfl
                  exact h.lead hcx _ hlt' hlead _
                · rcases hfrCase with hfeq | ⟨hpos, hfpop⟩ | ⟨hcall, f, hfret, hfpush⟩
                  · rw [hfeq] at hi hretLt ⊢; exact hframes i hi hretLt
                  · rw [hfpop, Array.size_pop] at hi
                    rw [hfpop, pop_get _ i hi] at hretLt ⊢
                    exact hframes i (by omega) hretLt
                  · rw [hfpush, Array.size_push] at hi
                    by_cases hilt : i < st.vm.frames.size
                    · rw [hfpush, push_get_lt _ _ i hilt] at hretLt ⊢
                      exact hframes i hilt hretLt
                    · have hieq : i = st.vm.frames.size := by omega
                      subst hieq
                      rw [hfpush, push_get_eq, hfret] at hretLt ⊢
                      have hraw := decodeAtWithMode_call_rawOpcode_fp p.version p.rawText st.vm.pc p.version.staticSyscalls insn hdec hcall
                      have hrawB : rawTextIsCallOpcode p st.vm.pc = true := by
                        unfold rawTextIsCallOpcode
                        simp only [hraw.1, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]; exact hraw.2
                      exact h.behind _ hpcLt hretLt (Or.inr ⟨hcx, fun e => hne (by rw [e]; rfl), hrawB⟩)
        · rename_i hnotCold
          rw [ite_eq_right hnotCold] at hvalAll
          let st0 : PackedIrState := { st with coldMidBlock := false }
          have hinv0 : Inv st.vm.pc st.vm := by
            cases hc : st.coldMidBlock with
            | false => exact hinv hc hpcLt
            | true =>
              have hlead : p.isLeader st.vm.pc = true := by
                cases hl : p.isLeader st.vm.pc
                · exfalso; apply hnotCold; simp [hc, hl]
                · rfl
              exact h.lead (hcold hc) _ hpcLt hlead _
          have hval0 : PackedIrStateValid st0 := hval
          rw [h.step st.vm.pc hpcLt sys st0 hregs hcu rfl hval0 hinv0]
          have hregStep := fun st' => stepOpView_preserves_regsWf p sys hsys (p.getSlot st.vm.pc) (st := st0) (st' := st') false hregs
          cases hres : stepOpView p sys (p.getSlot st.vm.pc) st0 false with
          | halt c v => exact ⟨rfl, rfl⟩
          | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
          | contSpan e st' sv =>
            have hval' : PackedIrStateValid st' := (hvalSpan st' e sv (by
              unfold stepPackedIr
              rw [ite_eq_right hcu, ite_eq_right hpcGe, ite_eq_right hnotCold]; exact hres))
            have hnoCall : (∀ t, p.getSlot st.vm.pc ≠ .callImm t) ∧ (∀ h, p.getSlot st.vm.pc ≠ .callSyscall h) ∧ (∀ r, p.getSlot st.vm.pc ≠ .callReg r) ∧ p.getSlot st.vm.pc ≠ .exit := by
              refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun ht => ?_⟩ <;> rw [ht] at hres <;> simp only [stepOpView] at hres
              · split at hres; · cases hres
                split at hres <;> cases hres
              · split at hres <;> cases hres
              · split at hres; · cases hres
                split at hres; · cases hres
                split at hres <;> cases hres
              · split at hres <;> cases hres
            have hnc : (p.getSlot st.vm.pc).isCall = false := by
              revert hnoCall; generalize p.getSlot st.vm.pc = op; intro hn
              cases op <;> first | rfl | exact absurd rfl (hn.1 _) | exact absurd rfl (hn.2.1 _) | exact absurd rfl (hn.2.2.1 _)
            have hfc := (stepOpView_nonCall_frames_cold_fp p sys (p.getSlot st.vm.pc)
              (st := st0) (st' := st') rfl hnoCall.1 hnoCall.2.1 hnoCall.2.2.1 hnoCall.2.2.2).2 e sv hres
            have hedge := (stepOpView_hasFlowEdge p sys st0 st' st.vm.pc rfl hnoCall.1 hnoCall.2.1 hnoCall.2.2.1 hnoCall.2.2.2).2 e sv hres
            refine ⟨rfl, ⟨rfl, (hregStep st').2 e sv hres, hval', fun _ hlt' => ?_, fun hc => ?_, ?_⟩, fun _ => rfl⟩
            · exact h.flow _ hpcLt hnc sys st0 st' hregs hcu rfl rfl hinv0 hedge hlt' (.inr ⟨e, sv, hres⟩)
            · rw [hfc.1] at hc; cases hc
            · rw [hfc.2]; exact hframes
          | cont st' =>
            have hreg' : RegsWf st'.vm := (hregStep st').1 hres
            have hval' : PackedIrStateValid st' := hvalAll st' hres
            have ret : ∀ (f : CallFrame) (hf : st'.vm.frames = st.vm.frames.push f), f.returnPc = st.vm.pc + 1 → (p.getSlot st.vm.pc).isCall = true →
                ∀ i, i < st'.vm.frames.size → st'.vm.frames[i]!.returnPc < p.numSlots → ∀ vm, Inv st'.vm.frames[i]!.returnPc vm := by
              intro f hf hr hcall i hi hlt
              rw [hf, Array.size_push] at hi
              by_cases hilt : i < st.vm.frames.size
              · rw [hf, push_get_lt _ _ i hilt] at hlt ⊢; exact hframes i hilt hlt
              · have hieq : i = st.vm.frames.size := by omega
                subst hieq
                rw [hf, push_get_eq, hr] at hlt ⊢
                exact h.behind _ hpcLt hlt (Or.inl hcall)
            cases hop : p.getSlot st.vm.pc with
            | callImm tgt =>
              rw [hop] at hres
              simp only [stepOpView, IrOpView.slotSpan] at hres
              split at hres; · cases hres
              rename_i hbad
              split at hres; · cases hres
              injection hres with hst'
              refine ⟨rfl, hreg', hval', fun _ hlt' => ?_, fun hc => ?_, ret _ (by rw [← hst']; rfl) rfl (by rw [hop]; rfl)⟩
              · have hpc : st'.vm.pc = tgt.toNat := by rw [← hst']; rfl
                rw [hpc] at hlt' ⊢
                exact h.callee _ hpcLt _ hop hlt' (fun e => hbad (by rw [show p.getSlot tgt.toNat = .empty from e, Bool.or_eq_true]; exact Or.inr rfl)) _
              · rw [← hst'] at hc; cases hc
            | callSyscall hash =>
              rw [hop] at hres
              simp only [stepOpView, IrOpView.slotSpan] at hres; dsimp only [st0] at hres
              cases hs : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
              | halt _ _ => rw [hs] at hres; cases hres
              | cont vm' =>
                rw [hs] at hres; injection hres with hst'
                have hsw := hsys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } vm' hregs hs
                refine ⟨rfl, hreg', hval', fun _ hlt' => ?_, fun hc => ?_, ?_⟩
                · have hpc : st'.vm.pc = st.vm.pc + 1 := by rw [← hst']; exact hsw.2.1
                  rw [hpc] at hlt' ⊢
                  exact h.behind _ hpcLt hlt' (Or.inl (by rw [hop]; rfl)) _
                · rw [← hst'] at hc; cases hc
                · have hfr : st'.vm.frames = st.vm.frames := by rw [← hst']; exact hsw.2.2
                  rw [hfr]; exact hframes
            | callReg r =>
              rw [hop] at hres
              have hcx : HasCallx p := ⟨_, r, hpcLt, hop⟩
              simp only [stepOpView, IrOpView.slotSpan] at hres
              split at hres; · cases hres
              split at hres; · cases hres
              split at hres; · cases hres
              injection hres with hst'
              refine ⟨rfl, hreg', hval', fun hcF hlt' => ?_, fun _ => hcx, ret _ (by rw [← hst']; rfl) rfl (by rw [hop]; rfl)⟩
              have hlead : p.isLeader st'.vm.pc = true := by
                have hc : st'.coldMidBlock = !p.isLeader st'.vm.pc := by rw [← hst']; rfl
                rw [hcF] at hc
                cases hl : p.isLeader st'.vm.pc
                · rw [hl] at hc; cases hc
                · rfl
              exact h.lead hcx _ hlt' hlead _
            | exit =>
              rw [hop] at hres
              simp only [stepOpView] at hres; dsimp only [st0] at hres
              split at hres
              · rename_i hpos
                injection hres with hst'
                have hpc : st'.vm.pc = st.vm.frames[st.vm.frames.size - 1]!.returnPc := by rw [← hst']; rfl
                have hfr : st'.vm.frames = st.vm.frames.pop := by rw [← hst']; rfl
                refine ⟨rfl, hreg', hval', fun _ hlt' => ?_, fun hc => ?_, fun i hi hretLt => ?_⟩
                · rw [hpc] at hlt' ⊢; exact hframes _ (by omega) hlt' _
                · rw [← hst'] at hc; cases hc
                · rw [hfr, Array.size_pop] at hi
                  rw [hfr, pop_get _ i hi] at hretLt ⊢
                  exact hframes i (by omega) hretLt
              · cases hres
            | _ =>
              have hnoCall : (∀ t, p.getSlot st.vm.pc ≠ .callImm t) ∧ (∀ h, p.getSlot st.vm.pc ≠ .callSyscall h) ∧ (∀ r, p.getSlot st.vm.pc ≠ .callReg r) ∧ p.getSlot st.vm.pc ≠ .exit := by
                rw [hop]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
              have hfc := (stepOpView_nonCall_frames_cold_fp p sys (p.getSlot st.vm.pc)
                (st := st0) (st' := st') rfl hnoCall.1 hnoCall.2.1 hnoCall.2.2.1 hnoCall.2.2.2).1 hres
              have hedge := (stepOpView_hasFlowEdge p sys st0 st' st.vm.pc rfl hnoCall.1 hnoCall.2.1 hnoCall.2.2.1 hnoCall.2.2.2).1 hres
              refine ⟨rfl, hreg', hval', fun _ hlt' => ?_, fun hc => ?_, ?_⟩
              · exact h.flow _ hpcLt (by rw [hop]; rfl) sys st0 st' hregs hcu rfl rfl hinv0 hedge hlt' (.inl hres)
              · rw [hfc.1] at hc; cases hc
              · rw [hfc.2]; exact hframes
  · refine ⟨rfl, hentry.regsWf, ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩, fun _ _ => ?_, fun h => (by cases h), fun i hi _ => ?_⟩
    · show Inv vm.pc vm
      rw [hentry.pc]; exact h.entry vm
    · have hi : i < vm.frames.size := hi
      rw [hentry.frames] at hi; simp at hi

#trjitt_verify_axioms Lockstep.sound

end Trjitt.Ir.FlatOptimizer.Fwd
