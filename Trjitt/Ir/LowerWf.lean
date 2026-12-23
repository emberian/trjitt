import Trjitt.Ir.LowerIr
import Trjitt.Ir.TargetIrWfPasses

/-!
# A program with memory operations written out is one a backend compiles (`Trjitt.Ir.LowerWf`)

`lowerIr_lowered`: `lowerIr p` steps as `p` (`Lowered`). `lowerIr_targetIrWf`: it satisfies `TargetIrWf` if `p` does.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf Trjitt.Backend.Reach

variable {p : PackedIrProg} {deep : Bool} {pick : Nat → Bool}

/-! ## 1. The slots, case by case -/

/-- What `lowerIr` leaves in a slot, against what was there. -/
inductive SlotCase (p : PackedIrProg) (deep : Bool) (pick : Nat → Bool) (pc : Nat) : Prop
  /-- The same operation. -/
  | same (h : lowerAt p (headSet p) deep pick pc = p.getSlot pc)
      (h1 : (p.getSlot pc).readsTail = true → lowerAt p (headSet p) deep pick (pc + 1) = p.getSlot (pc + 1))
      (h3 : (p.getSlot pc).isKey = true → lowerAt p (headSet p) deep pick (pc + 3) = p.getSlot (pc + 3))
  /-- One access, written out. -/
  | single (h : lowerAt p (headSet p) deep pick pc = lowerOp (p.getSlot pc)) (hn : (p.getSlot pc).isPair = false) (hk : (p.getSlot pc).isKey = false)
  /-- A comparison control does not reach. -/
  | dead (h : lowerAt p (headSet p) deep pick pc = .nop 1) (hk : (p.getSlot pc).isKey = true) (hn : ¬ Strides p 0 pc)
  | loads (sp ct ca ws d1 d2 r3 : UInt8) (a0 a1 : UInt32) (ws' : UInt8) (b : Reg) (off : Int16) (d : UInt16)
      (e0 : p.getSlot pc = .macroOp .winLoadPair64 sp ct ca ws d1 d2 r3 a0 a1) (hsp : sp = 2)
      (e1 : p.getSlot (pc + 1) = .fastWinLoad ws' .b8 d2 b off d) (hb : d1 ≠ b) (ho : -32760 ≤ off.toInt)
      (f0 : lowerAt p (headSet p) deep pick pc = .ldx .b8 d1 b (Int16.ofInt (off.toInt - 8))) (f1 : lowerAt p (headSet p) deep pick (pc + 1) = .ldx .b8 d2 b off)
  | stores (sp ct ca ws s1 s2 r3 : UInt8) (a0 a1 : UInt32) (ws' : UInt8) (b : Reg) (off : Int16) (d : UInt16)
      (e0 : p.getSlot pc = .macroOp .winStorePair64 sp ct ca ws s1 s2 r3 a0 a1) (hsp : sp = 2)
      (e1 : p.getSlot (pc + 1) = .fastWinStoreReg ws' .b8 b s2 off d) (ho : -32760 ≤ off.toInt)
      (f0 : lowerAt p (headSet p) deep pick pc = .stx .b8 b s1 (Int16.ofInt (off.toInt - 8))) (f1 : lowerAt p (headSet p) deep pick (pc + 1) = .stx .b8 b s2 off)

theorem isKey_tail {op : IrOpView} (h : op.isKey = true) : op.readsTail = true := by
  cases op with
  | macroOp k => cases k <;> first | rfl | cases h
  | _ => cases h

theorem isPair_tail {op : IrOpView} (h : op.isPair = true) : op.readsTail = true := by
  cases op with
  | macroOp k => cases k <;> first | rfl | cases h
  | _ => cases h

theorem readsTail_cases {op : IrOpView} (h : op.readsTail = true) : op.isPair = true ∨ op.isKey = true := by
  cases op with
  | macroOp k => cases k <;> first | exact .inl rfl | exact .inr rfl | cases h
  | _ => cases h

/-- What stands behind a macro that reads it. -/
theorem tail_plain (ht : TailsWf p) {pc : Nat} (hpc : pc < p.numSlots) (h : (p.getSlot pc).readsTail = true) :
    (p.getSlot (pc + 1)).isPair = false ∧ ((p.getSlot pc).isKey = true → (p.getSlot (pc + 2)).isPair = false ∧ (p.getSlot (pc + 3)).isPair = false) := by
  have T := ht pc hpc
  generalize hop : p.getSlot pc = op at T h
  cases op with
  | macroOp k =>
    cases k <;> first | (cases h; done) | skip
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, e1, e2, e3, _⟩ := T
      rw [e1, e2, e3]; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨_, _, _, _, e1, _⟩ := T
      rw [e1]; exact ⟨rfl, fun h => by cases h⟩
    · obtain ⟨_, _, _, _, e1, _⟩ := T
      rw [e1]; exact ⟨rfl, fun h => by cases h⟩
  | _ => cases h

/-- Nor does it read what stands behind it. -/
theorem tail_quiet (ht : TailsWf p) {pc : Nat} (hpc : pc < p.numSlots) (h : (p.getSlot pc).readsTail = true) :
    (p.getSlot (pc + 1)).readsTail = false ∧ ((p.getSlot pc).isKey = true → (p.getSlot (pc + 3)).readsTail = false) := by
  have T := ht pc hpc
  generalize hop : p.getSlot pc = op at T h
  cases op with
  | macroOp k =>
    cases k <;> first | (cases h; done) | skip
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, e1, e2, e3, _⟩ := T
      rw [e1, e3]; exact ⟨rfl, fun _ => rfl⟩
    · obtain ⟨_, _, _, _, e1, _⟩ := T
      rw [e1]; exact ⟨rfl, fun h => by cases h⟩
    · obtain ⟨_, _, _, _, e1, _⟩ := T
      rw [e1]; exact ⟨rfl, fun h => by cases h⟩
  | _ => cases h

theorem slot_case (hsz : p.slots.size = 16 * p.numSlots) (ht : TailsWf p) (pc : Nat) : SlotCase p deep pick pc := by
  by_cases out : p.numSlots ≤ pc
  · have e := getSlot_out hsz out
    exact .same (by unfold lowerAt; rw [e]; simp [IrOpView.isKey, IrOpView.isPair, lowerOp]) (by rw [e]; exact fun h => by cases h) (by rw [e]; exact fun h => by cases h)
  have hpc : pc < p.numSlots := Nat.lt_of_not_le out
  by_cases hdead : (p.getSlot pc).isKey = true ∧ (headSet p).test pc = false
  · exact .dead (by unfold lowerAt; rw [hdead.1, hdead.2]; rfl) hdead.1 fun h => by
      rw [(headSet_iff hpc).mpr h] at hdead; exact absurd hdead.2 (by decide)
  have hlive : (p.getSlot pc).isKey = true → (headSet p).test pc = true := fun h => by
    cases e : (headSet p).test pc with
    | true => rfl
    | false => exact absurd ⟨h, e⟩ hdead
  have keyless : ∀ {x}, (p.getSlot x).readsTail = false → (p.getSlot x).isKey = false := fun {x} h => by
    cases e : (p.getSlot x).isKey with
    | false => rfl
    | true => rw [isKey_tail e] at h; cases h
  -- the slot behind a macro that stays
  have held1 : (p.getSlot pc).isKey = true ∨ ((p.getSlot pc).isPair = true ∧ (pick pc && pick (pc + 1)) = false) →
      lowerAt p (headSet p) deep pick (pc + 1) = p.getSlot (pc + 1) := fun h => by
    have hr : (p.getSlot pc).readsTail = true := h.elim isKey_tail fun h => isPair_tail h.1
    refine lowerAt_held (keyless (tail_quiet ht hpc hr).1) (tail_plain ht hpc hr).1 ?_
    unfold heldBack
    rw [Nat.add_sub_cancel]
    rcases h with h | ⟨h1, h2⟩
    · rw [h, hlive h]; simp
    · rw [h1, h2]; simp
  have held3 : (p.getSlot pc).isKey = true → lowerAt p (headSet p) deep pick (pc + 3) = p.getSlot (pc + 3) := fun h => by
    refine lowerAt_held (keyless ((tail_quiet ht hpc (isKey_tail h)).2 h)) ((tail_plain ht hpc (isKey_tail h)).2 h).2 ?_
    unfold heldBack
    rw [Nat.add_sub_cancel, h, hlive h]; simp
  cases hp : (p.getSlot pc).isPair with
  | false =>
    cases hk : (p.getSlot pc).isKey with
    | true =>
      refine .same ?_ (fun _ => held1 (.inl hk)) held3
      have : lowerOp (p.getSlot pc) = p.getSlot pc := by
        revert hk; cases p.getSlot pc <;> first | exact fun _ => rfl | exact fun h => by cases h
      unfold lowerAt; rw [hp, this, hk, hlive hk]; simp
    | false =>
      by_cases h : lowerAt p (headSet p) deep pick pc = lowerOp (p.getSlot pc)
      · exact .single h hp hk
      · refine .same ?_ (fun h => ?_) (fun h => by rw [hk] at h; cases h)
        · unfold lowerAt at h ⊢
          rw [hp, hk] at h ⊢
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h ⊢
          split at h
          · rename_i hc; rw [ite_eq_left hc]
          · exact absurd rfl h
        · rcases readsTail_cases h with h | h
          · rw [hp] at h; cases h
          · rw [hk] at h; cases h
  | true =>
    have hk : (p.getSlot pc).isKey = false := by
      revert hp; cases p.getSlot pc with
      | macroOp k => cases k <;> first | exact fun _ => rfl | exact fun h => by cases h
      | _ => exact fun _ => rfl
    cases hb : (pick pc && pick (pc + 1)) with
    | false =>
      refine .same ?_ (fun _ => held1 (.inr ⟨hp, hb⟩)) (fun h => by rw [hk] at h; cases h)
      unfold lowerAt; rw [hp, hb, hk]; simp
    | true =>
      have free : heldBack p (headSet p) pick (pc + 1) = false := by
        unfold heldBack
        rw [Nat.add_sub_cancel, hk, hb, hp]
        cases h2 : (decide (3 ≤ pc + 1) && ((headSet p).test (pc + 1 - 3) && (p.getSlot (pc + 1 - 3)).isKey)) with
        | false => simp
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          have := ((tail_plain ht (by omega) (isKey_tail h2.2.2)).2 h2.2.2).1
          rw [show pc + 1 - 3 + 2 = pc by omega, hp] at this; cases this
      have pk : pick (pc + 1) = true := by simp only [Bool.and_eq_true] at hb; exact hb.2
      have T := ht pc hpc
      have next : ∀ {op}, p.getSlot (pc + 1) = op → op.isKey = false → op.isPair = false → op.isFrame = false → lowerAt p (headSet p) deep pick (pc + 1) = lowerOp op := fun e h0 h1 h2 => by
        unfold lowerAt; rw [e, h0, h1, h2, pk, free]; simp
      generalize hop : p.getSlot pc = op at T hp
      cases op with
      | macroOp k sp ct ca r0 r1 r2 r3 a0 a1 =>
        cases k <;> first | (cases hp; done) | skip
        · obtain ⟨⟨h2, -⟩, b, off, d, e1, ⟨h3, -⟩, h4, -⟩ := T
          exact .loads _ _ _ _ _ _ _ _ _ _ _ _ _ hop h2 e1 h3 h4 (by unfold lowerAt; rw [hop, e1, hb]; rfl) (next e1 rfl rfl rfl)
        · obtain ⟨⟨h2, -⟩, b, off, d, e1, h4, -⟩ := T
          exact .stores _ _ _ _ _ _ _ _ _ _ _ _ _ hop h2 e1 h4 (by unfold lowerAt; rw [hop, e1, hb]; rfl) (next e1 rfl rfl rfl)
      | _ => cases hp

/-! ## 2. The steps -/

/-- **`lowerIr p` is `p` with memory operations written out.** -/
theorem lowerIr_lowered (hw : PackedIrWf p) (wf : OperandWf p) (ht : TailsWf p) : Lowered (lowerIr p deep pick) p := by
  have H := lowerIr_hdr (deep := deep) (pick := pick) hw.slotsSize
  have S := lowerIr_slot (deep := deep) (pick := pick) hw.slotsSize
  refine ⟨H.version, H.cfg, H.entry, H.num, H.leaders, H.raw, fun i => by rw [S]; exact lowerAt_empty, fun pc _ hs => ?_⟩
  have span2 : ∀ {k ct ca r0 r1 r2 r3 a0 a1}, p.getSlot pc = .macroOp k 2 ct ca r0 r1 r2 r3 a0 a1 → pc + 1 < p.numSlots := fun {k ct ca r0 r1 r2 r3 a0 a1} e => by
    have hlt : pc < p.numSlots := Nat.lt_of_not_le fun h => by rw [getSlot_out hw.slotsSize h] at e; cases e
    have := wf pc hlt
    rw [e] at this
    simp only [IrOpView.operandOk, Bool.and_eq_true, decide_eq_true_eq] at this
    have h2 := this.1.2
    rw [show macroSpan 2 = 2 from rfl] at h2; omega
  have jcc : ∀ a b c d, (lowerIr p deep pick).getSlot (pc + 1) = .jcc64Reg a b c d ↔ p.getSlot (pc + 1) = .jcc64Reg a b c d := fun a b c d => by
    rw [S]; exact lowerAt_jcc a b c d
  cases slot_case (deep := deep) (pick := pick) hw.slotsSize ht pc with
  | same h h1 h3 =>
    refine .inl ⟨.inl (by rw [S]; exact h), fun k sp ct ca r0 r1 r2 r3 a0 a1 e => ⟨jcc, fun hk => ?_, fun hk => ?_⟩⟩
    · rw [S]; refine h1 ?_
      rw [e]; rcases hk with rfl | rfl | rfl <;> rfl
    · rw [S]; subst hk; exact h3 (by rw [e]; rfl)
  | single h hn hk =>
    refine .inl ⟨.inr (by rw [S]; exact h), fun k sp ct ca r0 r1 r2 r3 a0 a1 e => ⟨jcc, fun hk' => ?_, fun hk' => ?_⟩⟩
    · rw [e] at hn hk; rcases hk' with rfl | rfl | rfl <;> first | (cases hn; done) | cases hk
    · rw [e] at hk; subst hk'; cases hk
  | dead _ _ hn => exact absurd hs hn
  | loads _ _ _ _ _ _ _ _ _ _ _ _ _ e0 hsp e1 hb ho f0 f1 =>
    subst hsp
    exact .inr (.inl ⟨span2 e0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e0, rfl, e1, hb, ho, by rw [S]; exact f0, by rw [S]; exact f1⟩)
  | stores _ _ _ _ _ _ _ _ _ _ _ _ _ e0 hsp e1 ho f0 f1 =>
    subst hsp
    exact .inr (.inr ⟨span2 e0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e0, rfl, e1, ho, by rw [S]; exact f0, by rw [S]; exact f1⟩)

/-! ## 3. Block starts -/

theorem lowerOp_flow (op : IrOpView) : (lowerOp op).slotStride = op.slotStride ∧ ((lowerOp op).isBlockTerminator = true → lowerOp op = op) := by
  cases op <;> first | exact ⟨rfl, fun _ => rfl⟩ | exact ⟨rfl, fun h => by cases h⟩

/-- Whole operations of `p` are whole operations of the lowered program. -/
theorem strides_up (hw : PackedIrWf p) (ht : TailsWf p) {a i : Nat} (h : Strides p a i) : Strides p 0 a → Strides (lowerIr p deep pick) a i := by
  have S := lowerIr_slot (deep := deep) (pick := pick) hw.slotsSize
  induction h with
  | refl => exact fun _ => .refl _
  | @step a b _ ih =>
    intro h0
    have ih := ih h0.snoc
    cases slot_case (deep := deep) (pick := pick) hw.slotsSize ht a with
    | same h => exact .step (by rw [S, h]; exact ih)
    | single h => exact .step (by rw [S, h, (lowerOp_flow _).1]; exact ih)
    | dead _ _ hn => exact absurd h0 hn
    | loads _ _ _ _ _ _ _ _ _ _ _ _ _ e0 hsp e1 hb ho f0 f1 | stores _ _ _ _ _ _ _ _ _ _ _ _ _ e0 hsp e1 ho f0 f1 =>
      subst hsp
      rw [e0] at ih
      exact .one (by rw [S, f0]; rfl) (.one (by rw [S, f1]; rfl) ih)

/-- An operation of the lowered program is one of `p`, or the second access of a pair. -/
theorem strides_down (hw : PackedIrWf p) (ht : TailsWf p) {a i : Nat} (h : Strides (lowerIr p deep pick) a i) :
    Strides p 0 a → Strides p 0 i ∨
      ∃ j, i = j + 1 ∧ Strides p 0 j ∧ (p.getSlot j).isPair = true ∧ ((lowerIr p deep pick).getSlot (j + 1)).slotStride = 1 ∧
        ((lowerIr p deep pick).getSlot (j + 1)).isBlockTerminator = false ∧ (p.getSlot j).slotStride = 2 ∧
        ((lowerIr p deep pick).getSlot (j + 1) == .empty) = false := by
  have S := lowerIr_slot (deep := deep) (pick := pick) hw.slotsSize
  have key : ∀ n a, i - a ≤ n → Strides (lowerIr p deep pick) a i → Strides p 0 a → Strides p 0 i ∨
      ∃ j, i = j + 1 ∧ Strides p 0 j ∧ (p.getSlot j).isPair = true ∧ ((lowerIr p deep pick).getSlot (j + 1)).slotStride = 1 ∧
        ((lowerIr p deep pick).getSlot (j + 1)).isBlockTerminator = false ∧ (p.getSlot j).slotStride = 2 ∧
        ((lowerIr p deep pick).getSlot (j + 1) == .empty) = false := by
    intro n
    induction n with
    | zero =>
      intro a hn h hb
      have := h.le
      obtain rfl : a = i := by omega
      exact .inl hb
    | succ n ih =>
      intro a hn h hb
      cases h with
      | refl => exact .inl hb
      | step h =>
        have hle := h.le
        cases slot_case (deep := deep) (pick := pick) hw.slotsSize ht a with
        | same e =>
          rw [S, e] at h hle
          have := (p.getSlot a).slotStride_pos
          exact ih _ (by omega) h hb.snoc
        | single e =>
          rw [S, e, (lowerOp_flow _).1] at h hle
          have := (p.getSlot a).slotStride_pos
          exact ih _ (by omega) h hb.snoc
        | dead _ _ hn => exact absurd hb hn
        | loads _ _ _ _ _ _ _ _ _ _ _ _ _ e0 hsp e1 _ ho f0 f1 | stores _ _ _ _ _ _ _ _ _ _ _ _ _ e0 hsp e1 ho f0 f1 =>
          subst hsp
          rw [S, f0] at h hle
          have h : Strides (lowerIr p deep pick) (a + 1) i := h
          cases h with
          | refl => exact .inr ⟨a, rfl, hb, by rw [e0]; rfl, by rw [S, f1]; rfl, by rw [S, f1]; rfl, by rw [e0]; rfl, by rw [S, f1]; rfl⟩
          | step h =>
            have hle := h.le
            rw [S, f1] at h hle
            have h : Strides (lowerIr p deep pick) (a + 1 + 1) i := h
            have e2 := hb.snoc
            rw [e0] at e2
            exact ih (a + 2) (by have : a + 1 + 1 ≤ i := hle; omega) h e2
  exact key _ a (Nat.le_refl _) h

/-- **Blocks of the lowered program start at operations.** -/
theorem lowerIr_heads (hw : PackedIrWf p) (ht : TailsWf p) (F : HeadsWf p) : HeadsWf (lowerIr p deep pick) := by
  have H := lowerIr_hdr (deep := deep) (pick := pick) hw.slotsSize
  have S := lowerIr_slot (deep := deep) (pick := pick) hw.slotsSize
  refine .of_edges (by rw [H.num, H.leaders]; exact F.bits) (fun h => ?_) (fun i hi h => ?_) fun q i hq hlt ht' hm hi => ?_
  · rw [H.entry]; exact strides_up hw ht (F.entry hw.entryLt) (.refl _)
  · refine strides_up hw ht (F.leader (H.num ▸ hi) ?_) (.refl _)
    unfold PackedIrProg.isLeader at h ⊢; rwa [H.leaders] at h
  · rw [H.num] at hlt hi
    rcases strides_down hw ht hq (.refl _) with hq | ⟨j, rfl, -, -, -, h, -⟩
    · have e : lowerAt p (headSet p) deep pick q = p.getSlot q := by
        rw [S] at ht'
        cases slot_case (deep := deep) (pick := pick) hw.slotsSize ht q with
        | same h => exact h
        | single h => rw [h] at ht' ⊢; exact (lowerOp_flow _).2 ht'
        | dead _ _ hn => exact absurd hq hn
        | loads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f0 | stores _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f0 => rw [f0] at ht'; cases ht'
      rw [S, e] at hm ht'
      exact strides_up hw ht (F.lands hq hlt ht' (mem_starts_congr (fun j _ => by rw [S]; exact lowerAt_empty) hi hm) hi) (.refl _)
    · rw [h] at ht'; cases ht'

/-! ## 4. The contract -/

theorem lowerOp_ok {ver : Version} {n pc : Nat} {op : IrOpView} (h : op.operandOk ver n pc = true) : (lowerOp op).operandOk ver n pc = true := by
  cases op <;> first
    | exact h
    | (simp only [lowerOp, IrOpView.operandOk, Bool.and_eq_true] at h ⊢
       first
         | exact ⟨h, rfl⟩
         | exact ⟨rfl, h⟩
         | rfl
         | exact ⟨h.1.2, h.2⟩
         | exact h.2)

theorem lowerOp_call (op : IrOpView) : (lowerOp op).isCall = op.isCall ∧ (op.isCall = true → lowerOp op = op) := by
  cases op <;> first | exact ⟨rfl, fun _ => rfl⟩ | exact ⟨rfl, fun h => by cases h⟩

/-- Calls stay where they are. -/
theorem lowerAt_call (hw : PackedIrWf p) (ht : TailsWf p) (pc : Nat) :
    (lowerAt p (headSet p) deep pick pc).isCall = (p.getSlot pc).isCall ∧ ((p.getSlot pc).isCall = true → lowerAt p (headSet p) deep pick pc = p.getSlot pc) := by
  cases slot_case (deep := deep) (pick := pick) hw.slotsSize ht pc with
  | same h => rw [h]; exact ⟨rfl, fun _ => rfl⟩
  | single h => rw [h]; exact lowerOp_call _
  | dead h hk =>
    have e : (p.getSlot pc).isCall = false := by
      revert hk; cases p.getSlot pc <;> first | exact fun _ => rfl | exact fun h => by cases h
    rw [h, e]; exact ⟨rfl, fun h => by cases h⟩
  | loads _ _ _ _ _ _ _ _ _ _ _ _ _ e0 _ _ _ _ f0 | stores _ _ _ _ _ _ _ _ _ _ _ _ _ e0 _ _ _ f0 => rw [e0, f0]; exact ⟨rfl, fun h => by cases h⟩

theorem lowerIr_operands (hw : PackedIrWf p) (wf : OperandWf p) (ht : TailsWf p) : OperandWf (lowerIr p deep pick) := fun pc hpc => by
  have H := lowerIr_hdr (deep := deep) (pick := pick) hw.slotsSize
  rw [H.num] at hpc ⊢
  rw [H.version, lowerIr_slot hw.slotsSize]
  have h := wf pc hpc
  cases slot_case (deep := deep) (pick := pick) hw.slotsSize ht pc with
  | same e => rw [e]; exact h
  | single e => rw [e]; exact lowerOp_ok h
  | dead e => rw [e]; rfl
  | loads _ _ _ _ _ _ _ _ _ _ _ _ _ e0 hsp e1 _ _ f0 | stores _ _ _ _ _ _ _ _ _ _ _ _ _ e0 hsp e1 _ f0 =>
    subst hsp
    rw [e0] at h
    simp only [IrOpView.operandOk, macroOperandOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have hlt : pc + 1 < p.numSlots := by have h2 := h.1.2; rw [show macroSpan 2 = 2 from rfl] at h2; omega
    have h1 := wf (pc + 1) hlt
    rw [e1] at h1
    simp only [IrOpView.operandOk, Bool.and_eq_true] at h1
    rw [f0]
    simp only [IrOpView.operandOk, Bool.and_eq_true]
    first
      | exact ⟨h.1.1.1.1.2, h1.2⟩
      | exact ⟨h1.1.2, h.1.1.1.1.2⟩

theorem lowerIr_frames (hw : PackedIrWf p) (ht : TailsWf p) (h : ∀ pc, pc < p.numSlots → FrameOpOk p.version p.cfg (p.getSlot pc)) {pc : Nat} (hpc : pc < p.numSlots) :
    FrameOpOk p.version p.cfg (lowerAt p (headSet p) deep pick pc) := by
  have h := h pc hpc
  cases slot_case (deep := deep) (pick := pick) hw.slotsSize ht pc with
  | same e => rw [e]; exact h
  | single e =>
    rw [e]; revert h
    cases p.getSlot pc <;> first | exact fun h => h | exact fun _ => trivial
  | dead e => rw [e]; trivial
  | loads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f0 | stores _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f0 => rw [f0]; trivial

/-- A slot of a pubkey comparison stays one: its load may lose the window. -/
theorem lowerAt_pk {a b : Reg} {oa ob : Int} {k pc : Nat} (h : pkSlotOk a b oa ob k (p.getSlot pc) = true) :
    pkSlotOk a b oa ob k (lowerAt p (headSet p) deep pick pc) = true := by
  have hp : (p.getSlot pc).isPair = false := by
    revert h; cases p.getSlot pc with
    | macroOp => intro h; cases h
    | _ => intro _; rfl
  have hk : (p.getSlot pc).isKey = false := by
    revert h; cases p.getSlot pc with
    | macroOp => intro h; cases h
    | _ => intro _; rfl
  unfold lowerAt
  rw [hp, hk]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split
  · exact h
  · revert h
    cases p.getSlot pc with
    | fastWinLoad ws w => cases w <;> exact id
    | _ => first | exact id | (intro h; cases h)

/-- The macros that stay still have their slots. -/
theorem lowerIr_tails (hw : PackedIrWf p) (ht : TailsWf p) : TailsWf (lowerIr p deep pick) := fun pc hpc => by
  have H := lowerIr_hdr (deep := deep) (pick := pick) hw.slotsSize
  have S := lowerIr_slot (deep := deep) (pick := pick) hw.slotsSize
  rw [H.num] at hpc
  rw [S]
  have T := ht pc hpc
  cases slot_case (deep := deep) (pick := pick) hw.slotsSize ht pc with
  | same e h1 h3 =>
    rw [e]
    by_cases hr : (p.getSlot pc).readsTail = true
    · have k1 := h1 hr
      have k2 : (p.getSlot pc).isKey = true → lowerAt p (headSet p) deep pick (pc + 2) = p.getSlot (pc + 2) := fun hk => by
        have T := T
        generalize p.getSlot pc = op at T hk
        cases op with
        | macroOp k =>
          cases k <;> first | (cases hk; done) | skip
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, e2, _⟩ := T
          unfold lowerAt; rw [e2]; simp [IrOpView.isKey, IrOpView.isPair, lowerOp]
        | _ => cases hk
      generalize p.getSlot pc = op at T hr h3 k2 ⊢
      cases op with
      | macroOp k =>
        cases k <;> first | (cases hr; done) | skip
        · obtain ⟨h0, a, b, tA, tB, x, y, tA', oa, ob, da, db, e1, e2, e3, r1, r2, r3, r4, r5⟩ := T
          exact ⟨h0, a, b, tA, tB, x, y, tA', oa, ob, da, db, by rw [S, k1]; exact e1, by rw [S, k2 rfl]; exact e2, by rw [S, h3 rfl]; exact e3,
            r1, r2, r3, r4, fun k l1 l2 => by rw [S]; exact lowerAt_pk (r5 k l1 l2)⟩
        · unfold TailOk at T ⊢; rw [S, k1]; exact T
        · unfold TailOk at T ⊢; rw [S, k1]; exact T
      | _ => cases hr
    · exact .of_not (by simpa using hr)
  | single e hn hk =>
    rw [e]
    refine .of_not ?_
    revert hn hk
    cases p.getSlot pc with
    | macroOp k =>
      cases k with
      | winLoadPair64 | winStorePair64 => intro h _; cases h
      | pubkeyEqBranch => intro _ h; cases h
      | _ => exact fun _ _ => rfl
    | _ => exact fun _ _ => rfl
  | dead e => rw [e]; trivial
  | loads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f0 | stores _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f0 => rw [f0]; trivial

theorem lowerIr_text (hw : PackedIrWf p) (ht : TailsWf p) (T : TextWf p) : TextWf (lowerIr p deep pick) := by
  have H := lowerIr_hdr (deep := deep) (pick := pick) hw.slotsSize
  have S := lowerIr_slot (deep := deep) (pick := pick) hw.slotsSize
  have A : ∀ x, afterB (lowerIr p deep pick) x = afterB p x := fun x => by unfold afterB PackedIrProg.isLeader; rw [H.num, H.leaders]
  refine ⟨fun pc hpc hs he => ?_, fun pc hpc hc => ?_, fun pc hpc he i hd => ?_, fun pc hpc he x hd => ?_⟩
  · rw [H.num] at hpc
    rcases strides_down hw ht hs (.refl _) with h | ⟨j, rfl, -, -, -, -, -, h⟩
    · have := lowerAt_empty (p := p) (hd := headSet p) (deep := deep) (pick := pick) (pc := pc)
      rw [← S, he] at this
      exact T.walk pc hpc h (Classical.byContradiction fun hne => by rw [ne_empty.mpr hne] at this; cases this)
    · rw [he] at h; cases h
  · rw [H.num] at hpc
    rw [S, (lowerAt_call hw ht pc).1] at hc
    rw [A]; exact T.calls pc hpc hc
  · rw [H.num] at hpc
    rw [S, lowerAt_empty] at he
    rw [H.version, H.raw] at hd
    have := T.words pc hpc he i hd
    revert this
    cases i <;> simp only [flowB, A] <;> exact fun h => h
  · rw [H.num] at hpc
    rw [S, lowerAt_empty] at he
    rw [H.version, H.raw] at hd
    obtain ⟨q, hq, y, e⟩ := T.sys pc hpc he x hd
    exact ⟨q, H.num ▸ hq, y, by rw [S, (lowerAt_call hw ht q).2 (by rw [e]; rfl)]; exact e⟩

/-- Every operation of the lowered program fits its slots. -/
theorem lowerIr_fits (hw : PackedIrWf p) (ht : TailsWf p) (h : ∀ pc, pc < p.numSlots → (p.getSlot pc).fits = true) {pc : Nat} (hpc : pc < p.numSlots) :
    (lowerAt p (headSet p) deep pick pc).fits = true := by
  have h := h pc hpc
  cases slot_case (deep := deep) (pick := pick) hw.slotsSize ht pc with
  | same e => rw [e]; exact h
  | single e => rw [e]; revert h; cases p.getSlot pc <;> first | exact fun h => h | exact fun _ => rfl
  | dead e => rw [e]; rfl
  | loads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f0 | stores _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f0 => rw [f0]; rfl

/-- **A backend compiles the lowered program.** -/
theorem lowerIr_targetIrWf (h : TargetIrWf p) : TargetIrWf (lowerIr p deep pick) := by
  have ht := h.tails
  have hw := h.toPackedIrWf
  have H := lowerIr_hdr (deep := deep) (pick := pick) hw.slotsSize
  have S := lowerIr_slot (deep := deep) (pick := pick) hw.slotsSize
  have cr : (∃ pc r, pc < (lowerIr p deep pick).numSlots ∧ (lowerIr p deep pick).getSlot pc = .callReg r) → ∃ pc r, pc < p.numSlots ∧ p.getSlot pc = .callReg r :=
    fun ⟨pc, r, hpc, e⟩ => ⟨pc, r, H.num ▸ hpc, by
      rw [S] at e
      have c := lowerAt_call (deep := deep) (pick := pick) hw ht pc
      rw [← c.2 (by rw [← c.1, e]; rfl)]; exact e⟩
  exact {
    slotsSize := by rw [H.size, H.num]; exact hw.slotsSize
    rawSize := by rw [H.raw, H.num]; exact hw.rawSize
    entryLt := by rw [H.entry, H.num]; exact hw.entryLt
    entryLead := by unfold PackedIrProg.isLeader; rw [H.leaders, H.entry]; exact hw.entryLead
    operands := lowerIr_operands hw h.operands ht
    tails := lowerIr_tails hw ht
    fits := fun pc hpc => by rw [S]; exact lowerIr_fits hw ht h.fits (H.num ▸ hpc)
    frames := fun pc hpc => by rw [H.version, H.cfg, S]; exact lowerIr_frames hw ht h.frames (H.num ▸ hpc)
    rawOps := fun hx => by rw [H.version, H.num, H.raw]; exact h.rawOps (cr hx)
    text := fun hx => lowerIr_text hw ht (h.text (cr hx))
    heads := fun he => lowerIr_heads hw ht (h.heads (by rw [H.entry, S, lowerAt_empty] at he; exact he))
    slots_lt := H.num ▸ h.slots_lt
    noGaps := by rw [H.cfg]; exact h.noGaps
    callDepth_pos := by rw [H.cfg]; exact h.callDepth_pos
    callDepth_lt := by rw [H.cfg]; exact h.callDepth_lt
    frameSize_lt := by rw [H.cfg]; exact h.frameSize_lt }

#trjitt_verify_axioms lowerIr_lowered
#trjitt_verify_axioms lowerIr_heads
#trjitt_verify_axioms lowerIr_tails
#trjitt_verify_axioms lowerIr_fits
#trjitt_verify_axioms lowerIr_targetIrWf

end Trjitt.Ir
