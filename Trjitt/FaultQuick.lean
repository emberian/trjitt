import Trjitt.Ir.OptPreset
import Trjitt.Tactics.OpenPrivate

/-!
# Exact results of the quick optimization pipeline

The three existing soundness proofs use `StepOutcomeRel`, which already
equates every field on a halt. Replay their lockstep arguments with an
equality conclusion before the projection to `OutcomeObsEq`. These are
the proofs from PassBase, DirectEntries, StackAliasFold and FusedPipeline,
kept here so upstream modules need no edits.
-/

set_option autoImplicit false

namespace Trjitt.Ir
open Trjitt.Sbpf Trjitt.Backend

theorem runState_eq_of_stepRel {p' p : PackedIrProg} {sys : SyscallHandler}
    (R : PackedIrState → PackedIrState → Prop)
    (hvm : ∀ st1 st2, R st1 st2 → st1.vm = st2.vm)
    (hstep : ∀ st1 st2, R st1 st2 →
      StepOutcomeRel R (stepPackedIr p' sys st1) (stepPackedIr p sys st2)) :
    ∀ (fuel : Nat) (st1 st2 : PackedIrState), R st1 st2 →
      (packedSemantics.runState p' sys fuel st1) =
                   (packedSemantics.runState p sys fuel st2) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro st1 st2 hR
    cases fuel with
    | zero =>
      simp only [PackedSemantics.runState]
      rw [hvm st1 st2 hR]
    | succ f =>
      simp only [PackedSemantics.runState, packedSemantics]
      have hs := hstep st1 st2 hR
      cases h1 : stepPackedIr p' sys st1 <;> cases h2 : stepPackedIr p sys st2 <;>
        rw [h1, h2] at hs
      case cont.cont =>
        exact ih f (Nat.lt_succ_self f) _ _ hs
      case contSpan.contSpan =>
        obtain ⟨rfl, hR', hsv⟩ := hs
        dsimp only
        split
        · exact ih (f - _) (by omega) _ _ hR'
        · rw [hsv (f + 1)]
      case halt.halt =>
        obtain ⟨rfl, rfl⟩ := hs
        rfl
      case haltSpan.haltSpan =>
        obtain ⟨rfl, rfl, rfl, hsv⟩ := hs
        dsimp only
        split
        · rfl
        · rw [hsv (f + 1)]
      all_goals exact False.elim hs

theorem runFuel_eq_of_stepRel {p' p : PackedIrProg} {sys : SyscallHandler}
    (R : PackedIrState → PackedIrState → Prop)
    (hvm : ∀ st1 st2, R st1 st2 → st1.vm = st2.vm)
    (hstep : ∀ st1 st2, R st1 st2 →
      StepOutcomeRel R (stepPackedIr p' sys st1) (stepPackedIr p sys st2))
    (fuel : Nat) (vm : VmState) (hinit : R { vm := vm } { vm := vm }) :
    (packedSemantics.runFuel p' sys fuel vm) =
                 (packedSemantics.runFuel p sys fuel vm) :=
  runState_eq_of_stepRel R hvm hstep fuel { vm := vm } { vm := vm } hinit

namespace DirectEntries

open_private Trjitt.Ir.DirectEntries.sameVm from Trjitt.Ir.DirectEntries
open_private Trjitt.Ir.DirectEntries.raw_step from Trjitt.Ir.DirectEntries
open_private Trjitt.Ir.DirectEntries.raw_slot from Trjitt.Ir.DirectEntries

theorem run_exact (p : PackedIrProg) (sys : SyscallHandler) (bs : BitSet)
    (h : ∀ i < p.numSlots, agrees p i = true) (fuel : Nat) (vm : VmState) :
    (packedSemantics.runFuel { p with leaders := bs } sys fuel vm) =
      (packedSemantics.runFuel p sys fuel vm) := by
  refine runFuel_eq_of_stepRel sameVm (fun _ _ he => he) ?_ fuel vm rfl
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

theorem split_exact (p : PackedIrProg) (sys : SyscallHandler) (fuel : Nat) (vm : VmState) :
    packedSemantics.runFuel (splitBlocks.run p) sys fuel vm = packedSemantics.runFuel p sys fuel vm := by
  change packedSemantics.runFuel {p with leaders := splitSet p p.leaders} sys fuel vm = _
  unfold splitSet
  dsimp only
  split
  · rename_i hc
    obtain ⟨out, ho⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2
    exact run_exact p sys _ (fun i hi => scan_ok p out _ _ _ ho i (by omega) (by omega)) fuel vm
  · rfl

end DirectEntries

namespace StackAliasFold

open_private Trjitt.Ir.StackAliasFold.foldBaseOff_spec from Trjitt.Ir.StackAliasFold
open_private Trjitt.Ir.StackAliasFold.nextAliasPair from Trjitt.Ir.StackAliasFold
open_private Trjitt.Ir.StackAliasFold.scanBarriersLoop from Trjitt.Ir.StackAliasFold
open_private Trjitt.Ir.StackAliasFold.buildBarriers from Trjitt.Ir.StackAliasFold
open_private Trjitt.Ir.StackAliasFold.isEntryBarrier from Trjitt.Ir.StackAliasFold
open_private Trjitt.Ir.StackAliasFold.foldStackAliasLoop from Trjitt.Ir.StackAliasFold
open_private Trjitt.Ir.StackAliasFold.aliasStateAt from Trjitt.Ir.StackAliasFold
open_private Trjitt.Ir.StackAliasFold.aliasCurEnv from Trjitt.Ir.StackAliasFold
open_private Trjitt.Ir.StackAliasFold.stepAliasOp_rewrite_spec from Trjitt.Ir.StackAliasFold
open_private Trjitt.Ir.StackAliasFold.foldStackAliasLoop_hdr from Trjitt.Ir.StackAliasFold
open_private Trjitt.Ir.StackAliasFold.foldStackAliasLoop_getSlot from Trjitt.Ir.StackAliasFold
open_private Trjitt.Ir.StackAliasFold.scanBarriersLoop_at from Trjitt.Ir.StackAliasFold
open_private Trjitt.Ir.StackAliasFold.buildBarriers_entry from Trjitt.Ir.StackAliasFold
open_private Trjitt.Ir.StackAliasFold.aliasCurEnv_of_barrier from Trjitt.Ir.StackAliasFold
open_private Trjitt.Ir.StackAliasFold.array_push_get!_lt_sa from Trjitt.Ir.StackAliasFold
open_private Trjitt.Ir.StackAliasFold.array_push_get!_eq_sa from Trjitt.Ir.StackAliasFold
open_private Trjitt.Ir.StackAliasFold.array_pop_get!_sa from Trjitt.Ir.StackAliasFold
open_private Trjitt.Ir.StackAliasFold.decodeAtWithMode_call_rawOpcode_sa from Trjitt.Ir.StackAliasFold
open_private Trjitt.Ir.StackAliasFold.stepOpView_ofInsn_cold_step_sa from Trjitt.Ir.StackAliasFold
open_private Trjitt.Ir.StackAliasFold.stepAliasOp_transfer_sound from Trjitt.Ir.StackAliasFold
open_private Trjitt.Ir.StackAliasFold.stepAliasOp_kind_eq_two from Trjitt.Ir.StackAliasFold

set_option maxHeartbeats 400000 in
theorem runStackAliasFold_exact (p : PackedIrProg) (sys : SyscallHandler)
    (hsys : SyscallPcWf sys) (fuel : Nat) (vm : VmState) (hentry : EntryState p vm) :
    (packedSemantics.runFuel (runStackAliasFold p) sys fuel vm) =
                 (packedSemantics.runFuel p sys fuel vm) := by
  unfold runStackAliasFold
  by_cases hszB : (p.slots.size == 16 * p.numSlots) = true
  · rw [ite_eq_left hszB]
    have hsz : p.slots.size = 16 * p.numSlots := beq_iff_eq.mp hszB
    cases hbar : buildBarriers p with
    | mk barr rest =>
      rcases rest with ⟨hcr, hmac⟩
      cases hmac with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        generalize hp'Eq : foldStackAliasLoop p barr hcr p.numSlots 0 AliasEnv.empty AliasEnv.empty p = p'
        have hhdr : ProgHeaderEq p' p := by
          rw [← hp'Eq]; exact foldStackAliasLoop_hdr p barr hcr p.numSlots 0 _ _ p (ProgHeaderEq.refl p)
        have hgetP' : ∀ q < p.numSlots,
            p'.getSlot q = ((stepAliasOp p.version (!hcr) (aliasCurEnv p barr hcr q) (p.getSlot q)).1).getD (p.getSlot q) := fun q hq => by
          rw [← hp'Eq, foldStackAliasLoop_getSlot p barr hcr hsz p.numSlots 0 _ _ p q (by omega) rfl rfl]
          rw [ite_eq_left (by omega)]
        have hemp : ∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty) := fun q => by
          by_cases hq : q < p.numSlots
          · rw [hgetP' q hq]
            cases hs : (stepAliasOp p.version (!hcr) (aliasCurEnv p barr hcr q) (p.getSlot q)).1 with
            | none => rfl
            | some op' =>
              dsimp only [Option.getD]
              rcases (stepAliasOp_rewrite_spec _ _ _ _ _ hs).2 with
                ⟨_, _, _, _, _, hop, _, rfl⟩ | ⟨_, _, _, _, _, hop, _, rfl⟩ | ⟨_, _, _, _, _, hop, _, rfl⟩ <;>
                rw [hop] <;> rfl
          · unfold PackedIrProg.getSlot PackedIrProg.getSlotRaw
            rw [hhdr.slotsSz_eq, ite_eq_right (by omega), ite_eq_right (by omega)]
        have hAtAll : ∀ q < p.numSlots,
            (∀ tgt, p.getSlot q = .callImm tgt → tgt.toNat < p.numSlots → barr.test tgt.toNat = true) ∧
            (∀ h, p.getSlot q = .callSyscall h → q + 1 < p.numSlots → barr.test (q + 1) = true) ∧
            (∀ r, p.getSlot q = .callReg r → hcr = true ∧ (q + 1 < p.numSlots → barr.test (q + 1) = true)) ∧
            (∀ k sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot q ≠ .macroOp k sp ct ca r0 r1 r2 r3 a0 a1) := fun q hq => by
          have hA := scanBarriersLoop_at p p.numSlots 0
            (((BitSet.empty p.numSlots).set 0).set p.entryPc) false false q
            (by simp [BitSet.size_set]) (Nat.zero_le q) (by omega)
          have hbar' := hbar; unfold buildBarriers at hbar'
          rw [hbar'] at hA; dsimp only at hA
          exact ⟨hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1,
                 fun k sp ct ca r0 r1 r2 r3 a0 a1 hop => absurd (hA.2.2.2.2.2.2.2.2.2.2 k sp ct ca r0 r1 r2 r3 a0 a1 hop) (by decide)⟩
        let R : PackedIrState → PackedIrState → Prop := fun st1 st2 =>
          st1 = st2 ∧
          RegsWf st2.vm ∧
          (st2.coldMidBlock = false → st2.vm.pc < p.numSlots →
            (aliasCurEnv p barr hcr st2.vm.pc).Holds st2.vm) ∧
          (st2.coldMidBlock = true → hcr = true) ∧
          (∀ i, i < st2.vm.frames.size → st2.vm.frames[i]!.returnPc < p.numSlots →
            (aliasCurEnv p barr hcr st2.vm.frames[i]!.returnPc).HoldsSaved st2.vm.frames[i]!)
        apply runFuel_eq_of_stepRel R (fun _ _ h => congrArg PackedIrState.vm h.1)
        · intro st st2 ⟨hstEq, hregs, hholds, hcrImp, hframes⟩
          subst hstEq
          unfold stepPackedIr
          rw [hhdr.numSlots_eq, hhdr.isLeader_eq, hemp, hhdr.version_eq, hhdr.rawText_eq]
          split; · exact ⟨rfl, rfl⟩
          split; · exact ⟨rfl, rfl⟩
          rename_i hcu hpcGe
          have hpcLt : st.vm.pc < p.numSlots := by omega
          split
          · rename_i hcoldCond
            have hcoldT : st.coldMidBlock = true := (Bool.and_eq_true _ _ |>.mp hcoldCond).1
            have hcrT : hcr = true := hcrImp hcoldT
            split; · exact ⟨rfl, rfl⟩
            cases hdec : decodeAtWithMode p.version p.rawText st.vm.pc p.version.staticSyscalls with
            | error _ => exact ⟨rfl, rfl⟩
            | ok insn =>
              have hcongr : stepOpView p' sys (IrOpView.ofInsn insn) st true =
                  stepOpView p sys (IrOpView.ofInsn insn) st true :=
                stepOpView_congr_prog p' p sys (IrOpView.ofInsn insn) st true hhdr hemp
                  (fun ⟨_, _, _, _, _, _, _, _, _, _, hmac⟩ => by cases insn <;> cases hmac)
              dsimp only; rw [hcongr]
              cases hres : stepOpView p sys (IrOpView.ofInsn insn) st true with
              | halt c v => exact ⟨rfl, rfl⟩
              | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | contSpan e st' sv =>
                exact False.elim ((stepOpView_ofInsn_cold_step_sa p sys hsys insn hregs).2 e sv hres)
              | cont st' =>
                obtain ⟨hcold', hfrCase⟩ := (stepOpView_ofInsn_cold_step_sa p sys hsys insn hregs).1 hres
                have hreg' := (stepOpView_preserves_regsWf p sys hsys (IrOpView.ofInsn insn) true hregs).1 hres
                refine ⟨rfl, hreg', fun hcF _ => ?_, fun _ => hcrT, fun i hi hretLt => ?_⟩
                · have hlead : p.isLeader st'.vm.pc = true := by
                    rw [hcF] at hcold'
                    cases hl : p.isLeader st'.vm.pc
                    · rw [hl] at hcold'; cases hcold'
                    · rfl
                  rw [aliasCurEnv_of_barrier p barr hcr st'.vm.pc (by unfold isEntryBarrier; simp [hcrT, hlead])]
                  exact AliasEnv.holds_empty _
                · rcases hfrCase with hfeq | ⟨_, hfpop⟩ | ⟨hcall, fr, hfret, hfpush⟩
                  · rw [hfeq] at hi hretLt ⊢; exact hframes i hi hretLt
                  · rw [hfpop, Array.size_pop] at hi
                    rw [hfpop, array_pop_get!_sa _ i hi] at hretLt ⊢
                    exact hframes i (by omega) hretLt
                  · rw [hfpush, Array.size_push] at hi
                    by_cases hilt : i < st.vm.frames.size
                    · rw [hfpush, array_push_get!_lt_sa _ _ i hilt] at hretLt ⊢
                      exact hframes i hilt hretLt
                    · have hieq : i = st.vm.frames.size := by omega
                      subst hieq
                      rw [hfpush, array_push_get!_eq_sa, hfret] at hretLt ⊢
                      have hraw := decodeAtWithMode_call_rawOpcode_sa p.version p.rawText st.vm.pc p.version.staticSyscalls insn hdec hcall
                      have hrawB : rawTextIsCallOpcode p st.vm.pc = true := by
                        unfold rawTextIsCallOpcode
                        simp only [hraw.1, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]; exact hraw.2
                      have hbarrRet : isEntryBarrier p barr hcr (st.vm.pc + 1) = true := by
                        unfold isEntryBarrier
                        simp [hcrT, hrawB]
                      rw [aliasCurEnv_of_barrier p barr hcr (st.vm.pc + 1) hbarrRet]
                      exact AliasEnv.holdsSaved_empty _
          · rename_i hnotCold
            let st0 : PackedIrState := { st with coldMidBlock := false }
            have hholds0 : (aliasCurEnv p barr hcr st.vm.pc).Holds st.vm := by
              cases hc : st.coldMidBlock with
              | false => exact hholds hc hpcLt
              | true =>
                have hlead : p.isLeader st.vm.pc = true := by
                  cases hl : p.isLeader st.vm.pc
                  · exfalso; apply hnotCold; simp [hc, hl]
                  · rfl
                rw [aliasCurEnv_of_barrier p barr hcr st.vm.pc (by unfold isEntryBarrier; simp [hcrImp hc, hlead])]
                exact AliasEnv.holds_empty _
            have hstepEq : stepOpView p' sys (p'.getSlot st.vm.pc) st0 false =
                stepOpView p sys (p.getSlot st.vm.pc) st0 false := by
              rw [hgetP' st.vm.pc hpcLt]
              cases hs : (stepAliasOp p.version (!hcr) (aliasCurEnv p barr hcr st.vm.pc) (p.getSlot st.vm.pc)).1 with
              | none =>
                exact stepOpView_congr_prog p' p sys (p.getSlot st.vm.pc) st0 false hhdr hemp
                  (fun ⟨k, sp, ct, ca, r0, r1, r2, r3, a0, a1, hm⟩ =>
                    absurd hm ((hAtAll st.vm.pc hpcLt).2.2.2 k sp ct ca r0 r1 r2 r3 a0 a1))
              | some op' =>
                dsimp only [Option.getD]
                rcases (stepAliasOp_rewrite_spec _ _ _ _ _ hs).2 with
                  ⟨w, dst, base, off, off', hop, hfb, rfl⟩ |
                  ⟨w, base, src, off, off', hop, hfb, rfl⟩ |
                  ⟨w, base, off, imm, off', hop, hfb, rfl⟩
                · obtain ⟨d, hg, hlo, hhi, rfl⟩ := foldBaseOff_spec hfb
                  have haddr : ({ st0.vm with cu := st0.vm.cu - 1 }).getReg base + sextInt64 off.toInt =
                      ({ st0.vm with cu := st0.vm.cu - 1 }).getReg 10 + sextInt64 (Int16.ofInt (d.toInt + off.toInt)).toInt := by
                    change st.vm.getReg base + _ = st.vm.getReg 10 + _
                    rw [hholds0 base d hg, stackAlias_addr_eq _ _ _ hlo hhi]
                  rw [hop]; simp only [stepOpView, hhdr.cfg_eq, hhdr.isLeader_eq, IrOpView.slotSpan, haddr]
                · obtain ⟨d, hg, hlo, hhi, rfl⟩ := foldBaseOff_spec hfb
                  have haddr : ({ st0.vm with cu := st0.vm.cu - 1 }).getReg base + sextInt64 off.toInt =
                      ({ st0.vm with cu := st0.vm.cu - 1 }).getReg 10 + sextInt64 (Int16.ofInt (d.toInt + off.toInt)).toInt := by
                    change st.vm.getReg base + _ = st.vm.getReg 10 + _
                    rw [hholds0 base d hg, stackAlias_addr_eq _ _ _ hlo hhi]
                  rw [hop]; simp only [stepOpView, hhdr.cfg_eq, hhdr.isLeader_eq, IrOpView.slotSpan, haddr]
                · obtain ⟨d, hg, hlo, hhi, rfl⟩ := foldBaseOff_spec hfb
                  have haddr : ({ st0.vm with cu := st0.vm.cu - 1 }).getReg base + sextInt64 off.toInt =
                      ({ st0.vm with cu := st0.vm.cu - 1 }).getReg 10 + sextInt64 (Int16.ofInt (d.toInt + off.toInt)).toInt := by
                    change st.vm.getReg base + _ = st.vm.getReg 10 + _
                    rw [hholds0 base d hg, stackAlias_addr_eq _ _ _ hlo hhi]
                  rw [hop]; simp only [stepOpView, hhdr.cfg_eq, hhdr.isLeader_eq, IrOpView.slotSpan, haddr]
            change StepOutcomeRel R (stepOpView p' sys (p'.getSlot st.vm.pc) st0 false)
              (stepOpView p sys (p.getSlot st.vm.pc) st0 false)
            rw [hstepEq]
            have hAtPc := hAtAll st.vm.pc hpcLt
            cases hop : p.getSlot st.vm.pc with
            | callImm tgt =>
              cases hres : stepOpView p sys (.callImm tgt) st0 false with
              | halt _ _ => exact ⟨rfl, rfl⟩
              | haltSpan _ _ _ _ => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | contSpan _ _ _ =>
                simp only [stepOpView] at hres; split at hres; · cases hres
                split at hres; · cases hres
                cases hres
              | cont st' =>
                simp only [stepOpView, IrOpView.slotSpan] at hres; dsimp only [st0] at hres
                split at hres; · cases hres
                split at hres; · cases hres
                injection hres with hst'; subst hst'
                refine ⟨rfl, setReg_preserves_regsWf _ _ _ hregs, fun _ hlt' => ?_, fun h => (by cases h), fun i hi hretLt => ?_⟩
                · dsimp only [PackedIrState.clearWins] at hlt' ⊢
                  rw [aliasCurEnv_of_barrier p barr hcr tgt.toNat (by unfold isEntryBarrier; simp [hAtPc.1 tgt hop hlt'])]
                  exact AliasEnv.holds_empty _
                · dsimp only [PackedIrState.clearWins] at hi hretLt ⊢
                  rw [Array.size_push] at hi
                  by_cases hilt : i < st.vm.frames.size
                  · rw [array_push_get!_lt_sa _ _ i hilt] at hretLt ⊢; exact hframes i hilt hretLt
                  · have hieq : i = st.vm.frames.size := by omega
                    subst hieq
                    rw [array_push_get!_eq_sa] at hretLt ⊢
                    dsimp only
                    by_cases hb1 : isEntryBarrier p barr hcr (st.vm.pc + 1) = true
                    · rw [aliasCurEnv_of_barrier p barr hcr (st.vm.pc + 1) hb1]
                      exact AliasEnv.holdsSaved_empty _
                    · have hb1F : isEntryBarrier p barr hcr (st.vm.pc + 1) = false := Bool.eq_false_iff.mpr hb1
                      unfold aliasCurEnv aliasStateAt
                      simp only [hb1F, Bool.false_eq_true, ↓reduceIte]
                      change (let (e0, e1) := aliasStateAt p barr hcr st.vm.pc
                              let cur0 := if isEntryBarrier p barr hcr st.vm.pc then AliasEnv.empty else e0
                              let s := stepAliasOp p.version (!hcr) cur0 (p.getSlot st.vm.pc)
                              (nextAliasPair s.2.1 s.2.2 e1).1).HoldsSaved _
                      have hcur0 : (if isEntryBarrier p barr hcr st.vm.pc then AliasEnv.empty else (aliasStateAt p barr hcr st.vm.pc).1) =
                          aliasCurEnv p barr hcr st.vm.pc := rfl
                      dsimp only; rw [hcur0, hop]
                      cases hcr with
                      | false =>
                        dsimp only [stepAliasOp, nextAliasPair, Bool.not_false, ↓reduceIte]
                        exact AliasEnv.holdsSaved_killCallerSaved hholds0 (st.vm.pc + 1)
                      | true =>
                        -- When `hcr = true`, `stepAliasOp` returns `kind = 0`, so `nextE0 = e1`!
                        -- `e1` is non-empty ONLY if `pc - 1` was `.lddw`, in which case `p.getSlot pc = .callImm ≠ .empty`
                        -- forced `scanBarriersLoop` to set `barr.test (pc + 1) = true`, contradicting `hb1`!
                        dsimp only [stepAliasOp, nextAliasPair, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        cases hpc0 : st.vm.pc with
                        | zero => exact AliasEnv.holdsSaved_empty _
                        | succ prev =>
                          unfold aliasStateAt; dsimp only [nextAliasPair]
                          by_cases hk2 :
                              ((stepAliasOp p.version (!true)
                                (if isEntryBarrier p barr true prev then AliasEnv.empty
                                 else (aliasStateAt p barr true prev).1)
                                (p.getSlot prev)).2.1 == 2) = true
                          · exfalso
                            obtain ⟨d, imm64, hopPrev⟩ := stepAliasOp_kind_eq_two _ _ _ _ (beq_iff_eq.mp hk2)
                            have hAtPrev := scanBarriersLoop_at p p.numSlots 0
                              (((BitSet.empty p.numSlots).set 0).set p.entryPc) false false prev
                              (by simp [BitSet.size_set]) (Nat.zero_le prev) (by omega)
                            have hbar' := hbar; unfold buildBarriers at hbar'
                            rw [hbar'] at hAtPrev; dsimp only at hAtPrev
                            have hneE : (p.getSlot (prev + 1) == .empty) = false := by rw [← hpc0, hop]; rfl
                            have hbPrev : barr.test (prev + 2) = true := hAtPrev.2.2.2.2.2.2.2.2.1 d imm64 hopPrev hneE (by rw [hpc0] at hretLt; omega)
                            have hbT : isEntryBarrier p barr true (st.vm.pc + 1) = true := by
                              unfold isEntryBarrier; rw [hpc0, show prev + 1 + 1 = prev + 2 by omega, hbPrev]; rfl
                            exact hb1 hbT
                          · rw [ite_eq_right hk2]; exact AliasEnv.holdsSaved_empty _
            | callSyscall hash =>
              cases hres : stepOpView p sys (.callSyscall hash) st0 false with
              | halt _ _ => exact ⟨rfl, rfl⟩
              | haltSpan _ _ _ _ => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | contSpan _ _ _ => simp only [stepOpView] at hres; split at hres <;> cases hres
              | cont st' =>
                simp only [stepOpView, IrOpView.slotSpan] at hres; dsimp only [st0] at hres
                cases hs : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
                | halt _ _ => rw [hs] at hres; cases hres
                | cont vm' =>
                  rw [hs] at hres; injection hres with hst'; subst hst'
                  obtain ⟨hwf', hpc', hfr'⟩ := hsys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } vm' hregs hs
                  refine ⟨rfl, hwf', fun _ hlt' => ?_, fun h => (by cases h), fun i hi hretLt => ?_⟩
                  · dsimp only [PackedIrState.clearWins] at hlt' ⊢; rw [hpc'] at hlt' ⊢
                    rw [aliasCurEnv_of_barrier p barr hcr (st.vm.pc + 1) (by unfold isEntryBarrier; simp [hAtPc.2.1 hash hop hlt'])]
                    exact AliasEnv.holds_empty _
                  · dsimp only [PackedIrState.clearWins] at hi hretLt ⊢; rw [hfr'] at hi hretLt ⊢
                    exact hframes i hi hretLt
            | callReg r =>
              cases hres : stepOpView p sys (.callReg r) st0 false with
              | halt _ _ => exact ⟨rfl, rfl⟩
              | haltSpan _ _ _ _ => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | contSpan _ _ _ =>
                simp only [stepOpView] at hres; split at hres; · cases hres
                split at hres; · cases hres
                split at hres; · cases hres
                cases hres
              | cont st' =>
                obtain ⟨hcrT, hbarrNext⟩ := hAtPc.2.2.1 r hop
                simp only [stepOpView, IrOpView.slotSpan] at hres; dsimp only [st0] at hres
                split at hres; · cases hres
                split at hres; · cases hres
                split at hres; · cases hres
                injection hres with hst'; subst hst'
                refine ⟨rfl, setReg_preserves_regsWf _ _ _ hregs, fun hcF _ => ?_, fun _ => hcrT, fun i hi hretLt => ?_⟩
                · dsimp only [PackedIrState.clearWins] at hcF ⊢
                  let tgt := (({ st.vm with cu := st.vm.cu - 1 }).getReg r - p.cfg.textVaddr).toNat / 8
                  have hlead : p.isLeader tgt = true := by
                    cases hl : p.isLeader tgt
                    · rw [hl] at hcF; cases hcF
                    · rfl
                  rw [aliasCurEnv_of_barrier p barr hcr tgt (by unfold isEntryBarrier; simp [hcrT, hlead])]
                  exact AliasEnv.holds_empty _
                · dsimp only [PackedIrState.clearWins] at hi hretLt ⊢
                  rw [Array.size_push] at hi
                  by_cases hilt : i < st.vm.frames.size
                  · rw [array_push_get!_lt_sa _ _ i hilt] at hretLt ⊢; exact hframes i hilt hretLt
                  · have hieq : i = st.vm.frames.size := by omega
                    subst hieq
                    rw [array_push_get!_eq_sa] at hretLt ⊢
                    rw [aliasCurEnv_of_barrier p barr hcr (st.vm.pc + 1) (by unfold isEntryBarrier; simp [hbarrNext hretLt])]
                    exact AliasEnv.holdsSaved_empty _
            | exit =>
              cases hres : stepOpView p sys .exit st0 false with
              | halt _ _ => exact ⟨rfl, rfl⟩
              | haltSpan _ _ _ _ => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | contSpan _ _ _ => simp only [stepOpView] at hres; split at hres <;> cases hres
              | cont st' =>
                simp only [stepOpView] at hres; dsimp only [st0] at hres
                split at hres; rotate_left; · cases hres
                rename_i hpos
                injection hres with hst'; subst hst'
                have hwf' : RegsWf
                    ((((({ st.vm with cu := st.vm.cu - 1 }.setReg 6 st.vm.frames.back!.savedR6).setReg 7 st.vm.frames.back!.savedR7).setReg 8 st.vm.frames.back!.savedR8).setReg 9 st.vm.frames.back!.savedR9).setReg 10 st.vm.frames.back!.savedR10) :=
                  setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _
                    (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ hregs))))
                refine ⟨rfl, hwf', fun _ hlt' => ?_, fun h => (by cases h), fun i hi hretLt => ?_⟩
                · dsimp only [PackedIrState.clearWins] at hlt' ⊢
                  have hback : st.vm.frames.back! = st.vm.frames[st.vm.frames.size - 1]! := by simp [Array.back!]
                  have hfrS := hframes (st.vm.frames.size - 1) (by omega) (by rw [← hback]; exact hlt')
                  rw [← hback] at hfrS
                  exact AliasEnv.holds_of_holdsSaved hregs hfrS st.vm.frames.back!.returnPc st.vm.frames.pop
                · dsimp only [PackedIrState.clearWins] at hi hretLt ⊢
                  rw [Array.size_pop] at hi
                  rw [array_pop_get!_sa _ i hi] at hretLt ⊢
                  exact hframes i (by omega) hretLt
            | _ =>
              have hni : ∀ t, p.getSlot st.vm.pc ≠ .callImm t := fun _ h => by rw [hop] at h; cases h
              have hns : ∀ h, p.getSlot st.vm.pc ≠ .callSyscall h := fun _ h => by rw [hop] at h; cases h
              have hnr : ∀ r, p.getSlot st.vm.pc ≠ .callReg r := fun _ h => by rw [hop] at h; cases h
              have hnx : p.getSlot st.vm.pc ≠ .exit := fun h => by rw [hop] at h; cases h
              have htr := stepAliasOp_transfer_sound p sys barr hcr hbar st.vm.pc hpcLt st rfl hregs hholds0 hni hns hnr hnx
              rw [← hop]
              cases hres : stepOpView p sys (p.getSlot st.vm.pc) st0 false with
              | halt _ _ => exact ⟨rfl, rfl⟩
              | haltSpan _ _ _ _ => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | cont st' =>
                have hfc := (stepOpView_nonCall_preserves_frames_and_cold p sys (p.getSlot st.vm.pc) rfl hni hns hnr hnx).1 hres
                have hreg' := (stepOpView_preserves_regsWf p sys hsys (p.getSlot st.vm.pc) false (st := st0) hregs).1 hres
                exact ⟨rfl, hreg', fun _ hlt' => htr.1 st' hres hlt', fun hc => absurd hfc.1 (by rw [hc]; decide),
                       fun i hi hret => by rw [hfc.2] at hi hret ⊢; exact hframes i hi hret⟩
              | contSpan e st' sv =>
                have hfc := (stepOpView_nonCall_preserves_frames_and_cold p sys (p.getSlot st.vm.pc) rfl hni hns hnr hnx).2 e sv hres
                have hreg' := (stepOpView_preserves_regsWf p sys hsys (p.getSlot st.vm.pc) false (st := st0) hregs).2 e sv hres
                exact ⟨rfl, ⟨rfl, hreg', fun _ hlt' => htr.2 e st' sv hres hlt', fun hc => absurd hfc.1 (by rw [hc]; decide),
                       fun i hi hret => by rw [hfc.2] at hi hret ⊢; exact hframes i hi hret⟩, fun _ => rfl⟩
        · refine ⟨rfl, hentry.regsWf, fun _ hlt => ?_, fun h => (by cases h), fun i hi => by (rw [hentry.frames] at hi; simp at hi)⟩
          rw [hentry.pc] at hlt ⊢
          have hbe : barr.test p.entryPc = true := by
            have hb := buildBarriers_entry p hlt; rw [hbar] at hb; exact hb
          rw [aliasCurEnv_of_barrier p barr hcr p.entryPc (by unfold isEntryBarrier; simp [hbe])]
          exact AliasEnv.holds_empty vm
  · rw [ite_eq_right hszB]

end StackAliasFold

namespace FusedPipeline

open Trjitt.Ir.DeadStoreAndCopyDce
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges

open_private Trjitt.Ir.FusedPipeline.buildFusedMacroProt from Trjitt.Ir.FusedPipeline
open_private Trjitt.Ir.FusedPipeline.buildFusedMacroProt_spec from Trjitt.Ir.FusedPipeline
open_private Trjitt.Ir.FusedPipeline.mprot_empty_of_noMacro from Trjitt.Ir.FusedPipeline
open_private Trjitt.Ir.FusedPipeline.fusedFrameWin_barriersOk from Trjitt.Ir.FusedPipeline
open_private Trjitt.Ir.FusedPipeline.FusedFrameWinAcc from Trjitt.Ir.FusedPipeline
open_private Trjitt.Ir.FusedPipeline.stepOpView_fusedFrameWinRel from Trjitt.Ir.FusedPipeline
open_private Trjitt.Ir.FusedPipeline.runQuickFrameWinAcc from Trjitt.Ir.FusedPipeline
open_private Trjitt.Ir.FusedPipeline.runOptimizePackedQuickLinear from Trjitt.Ir.FusedPipeline

open_private Trjitt.Ir.FusedPipeline.FusedFrameWinAcc.prog from Trjitt.Ir.FusedPipeline
open_private Trjitt.Ir.FusedPipeline.FusedFrameWinAcc.hdr from Trjitt.Ir.FusedPipeline
open_private Trjitt.Ir.FusedPipeline.FusedFrameWinAcc.slotRel from Trjitt.Ir.FusedPipeline

private theorem fusedFrameWinAcc_exact (p : PackedIrProg) (mprot : BitSet)
    (hmprot : FusedMacroProtectedSpec p mprot) (hsz : p.slots.size = 16 * p.numSlots)
    (acc : FusedFrameWinAcc p mprot) (sys : SyscallHandler) (fuel : Nat) (vm : VmState) :
    (packedSemantics.runFuel (prog acc) sys fuel vm) =
                 (packedSemantics.runFuel p sys fuel vm) := by
  obtain ⟨p', hhdr, hempty, htails, hrel, _⟩ := acc
  let R : PackedIrState → PackedIrState → Prop := fun st1 st2 =>
    st1 = st2 ∧ PackedIrStateValid st2
  apply runFuel_eq_of_stepRel R (fun _ _ h => congrArg PackedIrState.vm h.1)
  · intro st st2 ⟨hstEq, hval⟩
    subst hstEq
    have hstepEq : stepPackedIr p' sys st = stepPackedIr p sys st := by
      unfold stepPackedIr
      rw [hhdr.numSlots_eq, hhdr.isLeader_eq, hempty,
          hhdr.version_eq, hhdr.rawText_eq]
      split; · rfl
      split; · rfl
      rename_i hcu hpcGe
      have hpcLt : st.vm.pc < p.numSlots := by omega
      split
      · split; · rfl
        cases decodeAtWithMode p.version p.rawText st.vm.pc p.version.staticSyscalls with
        | error _ => rfl
        | ok insn =>
          exact stepOpView_congr_prog p' p sys (IrOpView.ofInsn insn) st true hhdr hempty
            (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases insn <;> cases h)
      · have hval0 : PackedIrStateValid { st with coldMidBlock := false } := hval
        exact stepOpView_fusedFrameWinRel p' p sys (p'.getSlot st.vm.pc) (p.getSlot st.vm.pc)
          { st with coldMidBlock := false } hhdr hempty
          (fun hm => by
            have hmp := hmprot st.vm.pc hpcLt hm
            have hslot : ∀ q, (q < p.numSlots → mprot.test q = true) → p'.getSlot q = p.getSlot q := fun q hq => by
              by_cases hltq : q < p.numSlots
              · exact htails q (hq hltq)
              · unfold PackedIrProg.getSlot PackedIrProg.getSlotRaw
                rw [hhdr.slotsSz_eq]
                have hge : ¬ (16 * q + 16 ≤ p.slots.size) := by rw [hsz]; omega
                simp [hge]
            exact ⟨hslot _ hmp.1, hslot _ hmp.2⟩)
          hval0 (hrel st.vm.pc hpcLt)
    rw [hstepEq]
    cases hres : stepPackedIr p sys st with
    | halt c v => exact ⟨rfl, rfl⟩
    | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
    | cont st' =>
      exact ⟨rfl, (stepPackedIr_preserves_valid p sys (st := st) (st' := st') hval).1 hres⟩
    | contSpan e st' sv =>
      exact ⟨rfl, ⟨rfl, ((stepPackedIr_preserves_valid p sys (st := st) (st' := st') hval).2.1 e sv hres).1⟩, fun _ => rfl⟩
  · exact ⟨rfl, ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩⟩

theorem quick_exact_halt (p : PackedIrProg) (sys : SyscallHandler) (hsys : SyscallPcWf sys)
    (fuel : Nat) (vm v : VmState) (c : ExitCode) (hc : c ≠ .outOfCompute) (hentry : EntryState p vm)
    (hr : packedSemantics.runFuel p sys fuel vm = .halt c v) :
    packedSemantics.runFuel (optimizePackedQuick.run p) sys fuel vm = .halt c v := by
  change packedSemantics.runFuel (runOptimizePackedQuickLinear p) sys fuel vm = .halt c v
  unfold runOptimizePackedQuickLinear
  split
  · rename_i h
    dsimp only
    let res := StackAliasFold.runStackAliasFoldWithBarriers p
    have hp1 : res.1 = StackAliasFold.runStackAliasFold p :=
      StackAliasFold.runStackAliasFoldWithBarriers_fst p
    have hhdr1 : ProgHeaderEq res.1 p := hp1 ▸ StackAliasFold.runStackAliasFold_hdr p
    have hsz1 : res.1.slots.size = 16 * res.1.numSlots := by
      rw [hhdr1.slotsSz_eq, hhdr1.numSlots_eq]; exact h.1
    cases hm : res.2.2 with
    | true =>
      simp only [↓reduceIte]
      have h2 := Eq.trans
        (fusedFrameWinAcc_exact res.1 (buildFusedMacroProt res.1) (buildFusedMacroProt_spec res.1) hsz1
          (runQuickFrameWinAcc res.1 (buildFusedMacroProt res.1) hsz1) sys fuel vm)
        (hp1 ▸ StackAliasFold.runStackAliasFold_exact p sys hsys fuel vm hentry)
      exact h2.trans hr
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hbar1 := StackAliasFold.runStackAliasFoldWithBarriers_barriers p hm
      have hmp1 := mprot_empty_of_noMacro (fun q hq => (hbar1.2 q hq).1)
      let acc2 := runQuickFrameWinAcc res.1 (BitSet.empty 0) hsz1
      have hbar2 := fusedFrameWin_barriersOk (hdr acc2) (slotRel acc2) hbar1
      have hentry2 : EntryState (prog acc2) vm :=
        EntryState.transport ((hdr acc2).entryPc_eq.trans hhdr1.entryPc_eq) hentry
      have hpre : packedSemantics.runFuel (prog acc2) sys fuel vm = .halt c v :=
        (Eq.trans
          (fusedFrameWinAcc_exact res.1 (BitSet.empty 0) hmp1 hsz1 acc2 sys fuel vm)
          (hp1 ▸ StackAliasFold.runStackAliasFold_exact p sys hsys fuel vm hentry)).trans hr
      exact QuickMacroFusion.runWithBarriers_exact_halt (prog acc2) res.2.1 hbar2.noMacro
        sys hsys fuel vm v c hc hentry2 hpre
  · exact hr

end FusedPipeline

theorem OptPreset.quick_exact_halt (p : PackedIrProg) (sys : SyscallHandler) (hsys : SyscallPcWf sys)
    (fuel : Nat) (vm v : VmState) (c : ExitCode) (hc : c ≠ .outOfCompute) (he : EntryState p vm)
    (hr : packedSemantics.runFuel p sys fuel vm = .halt c v) :
    packedSemantics.runFuel (OptPreset.quick.pass.run p) sys fuel vm = .halt c v :=
  FusedPipeline.quick_exact_halt (DirectEntries.splitBlocks.run p) sys hsys fuel vm v c hc
    (he.transport (DirectEntries.splitBlocks.entryPc_eq p))
    ((DirectEntries.split_exact p sys fuel vm).trans hr)

#trjitt_verify_axioms OptPreset.quick_exact_halt

end Trjitt.Ir
