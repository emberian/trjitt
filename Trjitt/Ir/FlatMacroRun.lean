-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatMacroHeads
import Trjitt.Ir.TargetIrWfPasses
import Trjitt.Ir.FlatParts

/-!
# A program with rules applied from left to right

`Run pc p2`: `p2` is `p` with rules applied to some slots in front of `pc`. Everything `Fused` asks for follows from that, by main's lemmas about its own rules.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.Backend.Reach

/-! ## What holds of each rule -/

section
variable {p : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} {flow : ExactFlow} {pc : Nat} {r : CertifiedSpanRule p fl m live pc}

theorem Matched.ways (M : Matched p fl m live flow pc r) : RuleFlow p fl flow pc r.op2 r.span r.clrInteriorLeaders := by
  obtain ⟨win, hw, _, h⟩ := M
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact matchRot64Imm_flow _ h
  · exact matchRot32Imm_flow _ h
  · exact matchZextShift64_flow _ h
  · exact matchSextShift64_flow _ h
  · exact matchUbfx64_flow _ h
  · exact matchShiftAdd64_flow _ h
  · exact matchLeaImm64_flow _ h
  · exact matchConstUdiv64_flow _ h
  · exact matchConstUdiv32_flow _ h
  · exact matchU128Add_flow h
  · exact matchU128Sub_flow h
  · exact matchSatSub64_flow h
  · exact matchUMin64_flow h
  · exact matchUMax64_flow h
  · exact matchBoolCset64_flow h
  · exact matchCsel64_flow h
  · exact matchWinLoadPair64_flow _ h
  · exact matchWinStorePair64_flow _ h
  · exact matchPubkeyEqBranch_flow _ h
  · exact matchFusedCmpBranch_flow _ h

theorem Matched.tail (M : Matched p fl m live flow pc r) : RuleTail r := by
  obtain ⟨win, hw, _, h⟩ := M
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact matchRot64Imm_tail h
  · exact matchRot32Imm_tail h
  · exact matchZextShift64_tail h
  · exact matchSextShift64_tail h
  · exact matchUbfx64_tail h
  · exact matchShiftAdd64_tail h
  · exact matchLeaImm64_tail h
  · exact matchConstUdiv64_tail h
  · exact matchConstUdiv32_tail h
  · exact matchU128Add_tail h
  · exact matchU128Sub_tail h
  · exact matchSatSub64_tail h
  · exact matchUMin64_tail h
  · exact matchUMax64_tail h
  · exact matchBoolCset64_tail h
  · exact matchCsel64_tail h
  · exact matchWinLoadPair64_tail h
  · exact matchWinStorePair64_tail h
  · exact matchPubkeyEqBranch_tail h
  · exact matchFusedCmpBranch_tail h

theorem Matched.operand (M : Matched p fl m live flow pc r) (hwf : OperandWf p) : r.op2.operandOk p.version p.numSlots pc = true := by
  obtain ⟨win, hw, _, h⟩ := M
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact matchRot64Imm_operandOk hwf h
  · exact matchRot32Imm_operandOk hwf h
  · exact matchZextShift64_operandOk hwf h
  · exact matchSextShift64_operandOk hwf h
  · exact matchUbfx64_operandOk hwf h
  · exact matchShiftAdd64_operandOk hwf h
  · exact matchLeaImm64_operandOk hwf h
  · exact matchConstUdiv64_operandOk hwf h
  · exact matchConstUdiv32_operandOk hwf h
  · exact matchU128Add_operandOk hwf h
  · exact matchU128Sub_operandOk hwf h
  · exact matchSatSub64_operandOk hwf h
  · exact matchUMin64_operandOk hwf h
  · exact matchUMax64_operandOk hwf h
  · exact matchBoolCset64_operandOk hwf h
  · exact matchCsel64_operandOk hwf h
  · exact matchWinLoadPair64_operandOk hwf h
  · exact matchWinStorePair64_operandOk hwf h
  · exact matchPubkeyEqBranch_operandOk hwf h
  · exact matchFusedCmpBranch_operandOk hwf h

/-- `p2` with the rule applied. -/
def apply (p2 : PackedIrProg) (r : CertifiedSpanRule p fl m live pc) : PackedIrProg :=
  if r.clrInteriorLeaders then { p2.setSlot pc r.op2 with leaders := clearLeadersSpan p.entryPc p2.leaders pc (r.span - 1) } else p2.setSlot pc r.op2

/-- The rules applied so far. -/
inductive Run (p : PackedIrProg) (fl : ProgFlags) (m : UInt16) (live : ByteArray) (flow : ExactFlow) : Nat → PackedIrProg → Prop
  | start : Run p fl m live flow 0 p
  | skip {pc : Nat} {p2 : PackedIrProg} (hp : pc < p.numSlots) (h : Run p fl m live flow pc p2) : Run p fl m live flow (pc + 1) p2
  | rule {pc : Nat} {p2 : PackedIrProg} (r : CertifiedSpanRule p fl m live pc) (hm : Matched p fl m live flow pc r)
      (hs : isDiamond r.op2 = true ∨ diamondInteriorSafe p flow pc r.span 0 = true) (h : Run p fl m live flow pc p2) : Run p fl m live flow (pc + r.span) (apply p2 r)

theorem apply_getSlot (p2 : PackedIrProg) (r : CertifiedSpanRule p fl m live pc) (q : Nat) : (apply p2 r).getSlot q = (p2.setSlot pc r.op2).getSlot q := by
  unfold apply; split <;> rfl
theorem apply_self {p2 : PackedIrProg} (r : CertifiedSpanRule p fl m live pc) (hs : p2.slots.size = 16 * p.numSlots) : (apply p2 r).getSlot pc = r.op2 := by
  have := r.pc_end_le; have := r.span_pos
  rw [apply_getSlot]; exact PackedIrProg.getSlot_setSlot_self p2 pc r.op2 (by omega) r.op2_wf
theorem apply_ne {p2 : PackedIrProg} (r : CertifiedSpanRule p fl m live pc) {q : Nat} (h : q ≠ pc) : (apply p2 r).getSlot q = p2.getSlot q := by
  rw [apply_getSlot]; exact PackedIrProg.getSlot_setSlot_ne p2 pc q r.op2 (Ne.symm h)

/-- What a run has done to slot `q`. -/
structure Rewritten (p : PackedIrProg) (fl : ProgFlags) (m : UInt16) (live : ByteArray) (flow : ExactFlow) (pc : Nat) (p2 : PackedIrProg) (q : Nat)
    (r : CertifiedSpanRule p fl m live q) : Prop where
  matched : Matched p fl m live flow q r
  safe    : isDiamond r.op2 = true ∨ diamondInteriorSafe p flow q r.span 0 = true
  op      : p2.getSlot q = r.op2
  le      : q + r.span ≤ pc
  rest    : ∀ k, 1 ≤ k → k < r.span → p2.getSlot (q + k) = p.getSlot (q + k)
  clears  : r.clrInteriorLeaders = true → ∀ k, 1 ≤ k → k < r.span → p2.isLeader (q + k) = true → q + k = p.entryPc

structure RunOk (p : PackedIrProg) (fl : ProgFlags) (m : UInt16) (live : ByteArray) (flow : ExactFlow) (pc : Nat) (p2 : PackedIrProg) : Prop where
  le      : pc ≤ p.numSlots
  hdr     : MacroHeaderEq p2 p fl.hasCallReg
  size    : p2.slots.size = p.slots.size
  bits    : p2.leaders.bytes.size = p.leaders.bytes.size
  entry   : p2.isLeader p.entryPc = p.isLeader p.entryPc
  leaders : ∀ i, p2.isLeader i = true → p.isLeader i = true
  empty   : ∀ q, (p2.getSlot q == .empty) = (p.getSlot q == .empty)
  ahead   : ∀ q, pc ≤ q → p2.getSlot q = p.getSlot q
  slots   : ∀ q < pc, p2.getSlot q = p.getSlot q ∨ ∃ r, Rewritten p fl m live flow pc p2 q r

theorem run_ok (hsz : p.slots.size = 16 * p.numSlots) {n : Nat} {p2 : PackedIrProg} (h : Run p fl m live flow n p2) : RunOk p fl m live flow n p2 := by
  induction h with
  | start => exact ⟨Nat.zero_le _, ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl, rfl, rfl, fun _ h => h, fun _ => rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | @skip n p2 hp _ I =>
    refine { I with le := hp, ahead := fun q hq => I.ahead q (by omega), slots := fun q hq => ?_ }
    by_cases e : q = n
    · subst e; exact .inl (I.ahead q (Nat.le_refl _))
    · exact (I.slots q (by omega)).imp id fun ⟨r, R⟩ => ⟨r, { R with le := by have := R.le; omega }⟩
  | @rule n p2 r hM hs _ I =>
    have hpos := r.span_pos
    have hle := r.pc_end_le
    have hs2 : p2.slots.size = 16 * p.numSlots := by rw [I.size, hsz]
    have self := apply_self (p2 := p2) r hs2
    have lead : ∀ i, (apply p2 r).isLeader i = true → p2.isLeader i = true ∧ (r.clrInteriorLeaders = true → n < i → i < n + r.span → i = p.entryPc) := fun i h => by
      unfold apply at h
      split at h
      · obtain ⟨a, b⟩ := clearLeadersSpan_test (show (clearLeadersSpan p.entryPc p2.leaders n (r.span - 1)).test i = true from h)
        exact ⟨a, fun _ h1 h2 => b h1 (by omega)⟩
      · rename_i hc
        exact ⟨by unfold PackedIrProg.isLeader at h ⊢; rwa [PackedIrProg.setSlot_leaders] at h, fun h => absurd h hc⟩
    refine ⟨hle, ⟨?_, ?_, ?_, ?_, ?_, fun hc => ?_⟩, ?_, ?_, ?_, fun i h => I.leaders i (lead i h).1, fun q => ?_, fun q hq => ?_, fun q hq => ?_⟩
    · unfold apply; split <;> (show (p2.setSlot n r.op2).version = _; rw [PackedIrProg.setSlot_version]; exact I.hdr.versionEq)
    · unfold apply; split <;> (show (p2.setSlot n r.op2).cfg = _; rw [PackedIrProg.setSlot_cfg]; exact I.hdr.cfgEq)
    · unfold apply; split <;> (show (p2.setSlot n r.op2).numSlots = _; rw [PackedIrProg.setSlot_numSlots]; exact I.hdr.numSlotsEq)
    · unfold apply; split <;> (show (p2.setSlot n r.op2).entryPc = _; rw [PackedIrProg.setSlot_entryPc]; exact I.hdr.entryPcEq)
    · unfold apply; split <;> (show (p2.setSlot n r.op2).rawText = _; rw [PackedIrProg.setSlot_rawText]; exact I.hdr.rawTextEq)
    · unfold apply
      split
      · rename_i c; rw [r.clr_noCallReg c] at hc; cases hc
      · rw [PackedIrProg.setSlot_leaders]; exact I.hdr.leadersEq hc
    · unfold apply; split <;> (show (p2.setSlot n r.op2).slots.size = _; rw [PackedIrProg.setSlot_slots_size]; exact I.size)
    · unfold apply
      split
      · show (clearLeadersSpan _ _ _ _).bytes.size = _
        rw [size_clearLeadersSpan]; exact I.bits
      · rw [PackedIrProg.setSlot_leaders]; exact I.bits
    · rw [← I.entry]
      unfold apply PackedIrProg.isLeader
      split
      · exact clearLeadersSpan_test_entry _ _ _ _
      · rw [PackedIrProg.setSlot_leaders]
    · by_cases e : q = n
      · subst e; rw [self, r.op2_nonEmpty, r.p1_nonEmpty]
      · rw [apply_ne r e]; exact I.empty q
    · rw [apply_ne r (by omega)]; exact I.ahead q (by omega)
    · by_cases c : q < n
      · refine (I.slots q c).imp (fun h => (apply_ne r (by omega)).trans h) fun ⟨r', R⟩ => ⟨r', R.matched, R.safe, (apply_ne r (by omega)).trans R.op, by have := R.le; omega, fun k h1 h2 => ?_, fun hc k h1 h2 hl => ?_⟩
        · have := R.le
          rw [apply_ne r (by omega)]; exact R.rest k h1 h2
        · exact R.clears hc k h1 h2 (lead _ hl).1
      · by_cases e : q = n
        · subst e
          exact .inr ⟨r, hM, hs, self, Nat.le_refl _, fun k h1 _ => by rw [apply_ne r (by omega)]; exact I.ahead _ (by omega), fun hc k h1 h2 hl => (lead _ hl).2 hc (by omega) (by omega)⟩
        · left; rw [apply_ne r e]; exact I.ahead q (by omega)
end

/-! ## The whole program -/

section
variable {p out : PackedIrProg} {L : ByteArray} {flow : ExactFlow}

theorem RunOk.scanned (I : RunOk p (scanProgFlags p) (exitMask p) L flow p.numSlots out) : Scanned p (scanProgFlags p) flow out where
  num := I.hdr.numSlotsEq
  entry := I.hdr.entryPcEq
  bits := I.bits
  leaders := I.leaders
  keep := I.hdr.leadersEq
  empty := I.empty
  slots := fun q => by
    by_cases hq : q < p.numSlots
    · refine (I.slots q hq).imp id fun ⟨r, R⟩ => ⟨r.span, r.pc_end_le, fun k h1 h2 hl => ?_, ?_⟩
      · obtain ⟨hc, d, -, -⟩ := R.matched.ways
        have a := I.leaders _ hl
        rcases hc with hc | hc
        · cases hf : (scanProgFlags p).hasCallReg with
          | false => rw [hf] at hc; exact .inl (R.clears hc k h1 h2 hl)
          | true =>
            refine .inr ⟨rfl, ?_⟩
            cases hi : noInteriorLeaders p q (r.span - 1) with
            | false => rfl
            | true => rw [noInterior_spec hi k h1 (by omega)] at a; cases a
        · rw [noInterior_spec hc k h1 (by omega)] at a; cases a
      · obtain ⟨-, d, hspan, hd⟩ := R.matched.ways
        refine ⟨d, by rw [R.op]; exact hspan, ?_⟩
        rcases hd with hd | ⟨rfl, hn⟩
        · exact hd
        · exact R.safe.resolve_left (by rw [hn]; decide)
    · exact .inl (I.ahead q (by omega))

/-- **From the rules applied to all that `Fused` promises.** -/
theorem RunOk.fused {s lead : ByteArray} (I : RunOk p (scanProgFlags p) (exitMask p) L flow p.numSlots { p with slots := s, leaders := ⟨p.numSlots, lead⟩ })
    (hsz : p.slots.size = 16 * p.numSlots) (hlt : p.entryPc < p.numSlots) (D : Degs p flow) (hm : (scanProgFlags p).hasMacroOp = false)
    (hl : ∀ q < p.numSlots, maskSub (slotLiveReq p (exitMask p) L q) (getSlotLive L p.numSlots q)) : Fused p L s lead := by
  have S := I.scanned
  have hh : SameHeader { p with slots := s, leaders := ⟨p.numSlots, lead⟩ } p := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨hh, I.size, fun hwf => ⟨I.size.trans hwf.slotsSize, hwf.rawSize, hwf.entryLt, I.entry.trans hwf.entryLead⟩, fun hf q hq => ?_, fun ho => ?_, fun q hq hf => ?_, ?_, I.empty,
    fun F => ?_, fun sys hsys fuel st hentry => ?_⟩
  · unfold Shaped
    rcases I.slots q hq with e | ⟨r, R⟩
    · rw [e]; exact ⟨.of_not (hf q hq).1, (hf q hq).2⟩
    · obtain ⟨t1, t2, t3⟩ := R.matched.tail
      rw [R.op]
      exact ⟨t1.congr fun k h1 h2 => R.rest k h1 (by omega), t3⟩
  · refine OperandWf.of_slots (p := p) rfl rfl (fun q hq h => ?_) ho
    rcases I.slots q hq with e | ⟨r, R⟩
    · rw [e]; exact h
    · rw [R.op]; exact R.matched.operand ho
  · rcases I.slots q hq with e | ⟨r, R⟩
    · rw [e]; exact hf
    · rw [R.op]; exact .of_not_frameOp r.op2_notFrame
  · refine .of_leaders hh (fun q _ hc => ?_) (fun hc => S.keep (scanProgFlags_callx hc)) (fun q _ => S.empty q) fun q _ h => S.down h (.refl _)
    refine (S.slots q).resolve_right fun ⟨n, G⟩ => ?_
    obtain ⟨d, G, -⟩ := G.span
    obtain ⟨h1, h2⟩ := G.noCall
    rcases hc with hc | hc
    · rw [h1] at hc; cases hc
    · rw [h2] at hc; cases hc
  · exact scanned_heads S D rfl hlt F
  · have hx : ((scanProgFlags p).hasIntCalls = false → exitMask p = exitUseMask) ∧ ((scanProgFlags p).hasIntCalls = true → exitMask p = 0x003F) := by
      unfold exitMask; constructor <;> intro h <;> simp [h]
    apply packedStepSim_runState (LiveRel p (scanProgFlags p) L (winSpecAt p)) (fun _ _ hR => liveRel_vmObsEq hR) _ fuel { vm := st } { vm := st }
      (liveRel_init p (scanProgFlags p) L (winSpecAt p) st hentry)
    intro s2 s1 hR
    by_cases hbd : s1.vm.cu ≤ 0 ∨ s1.vm.pc ≥ p.numSlots ∨ (s1.coldMidBlock && !p.isLeader s1.vm.pc) = true
    · exact liveStep_boundary_or_cold I.hdr I.empty hsys hR hbd
    · have hcu : ¬ s1.vm.cu ≤ 0 := fun h => hbd (.inl h)
      have hpc : s1.vm.pc < p.numSlots := Nat.lt_of_not_le fun h => hbd (.inr (.inl h))
      have hcold : ¬ (s1.coldMidBlock && !p.isLeader s1.vm.pc) = true := fun h => hbd (.inr (.inr h))
      rcases I.slots _ hpc with e | ⟨r, R⟩
      · exact liveStep_untouched_op I.hdr I.empty hsys rfl hm hx hcu hpc hcold (hl _ hpc) hR e (winSpecAt_winStepOk p hm _ hpc)
      · exact r.local_sim I.hdr hl hR hcu rfl hcold R.op R.rest
end

#trjitt_verify_axioms RunOk.fused

end Trjitt.Ir.FlatOptimizer
