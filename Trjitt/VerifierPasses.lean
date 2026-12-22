import Trjitt.Ir.OpHeadsPasses
import Trjitt.Ir.TargetIrWf

/-!
# What the verifier's two passes establish

The decode pass leaves an instruction at every slot its walk meets (`decodeLoop_walk`). The leader pass marks the slot behind every call
(`markLoop_calls`). Branches stay inside the program (`checked_jump`), and so do call targets, up to the first slot behind it (`decoded_call`).
Together they give `TextWf` of the lifted program (`verifyProgramWithConfig_textWf`, `verifyProgram_textWf`).
-/

namespace Trjitt.Ir

open Trjitt.Sbpf
open Trjitt.Backend

/-! ## 1. The decode pass -/

/-- The pass leaves the slots in front of it alone. -/
theorem decodeLoop_keep {ver : Version} {text : ByteArray} {perm : Bool} {n : Nat} : ∀ (rem pc : Nat) (a b : Array (Option Insn)), n - pc = rem →
    verifyDecodeLoopWithMode ver text n pc a perm = .ok b → ∀ q, q < pc → b[q]! = a[q]! := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pc a b hr h q hq
    rw [verifyDecodeLoopWithMode] at h
    split at h
    · rename_i hlt
      split at h <;> try (cases h; done)
      rename_i insn _
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      have hp := insn.slots_pos
      rw [ih _ (by omega) (pc + insn.slots) _ b rfl h q (by omega), getElem_bang_set_bang_ne _ _ _ _ (by omega)]
    · injection h with h; rw [h]

/-- **Every slot the walk over a verified program meets holds an instruction.** -/
theorem decodeLoop_walk {ver : Version} {text : ByteArray} {perm : Bool} {ir : PackedIrProg} {b : Array (Option Insn)}
    (hslot : ∀ q, q < ir.numSlots → ir.getSlot q = match b[q]! with | none => .empty | some i => .ofInsn i) {pc e : Nat} (h : Reach.Strides ir pc e) :
    ∀ a : Array (Option Insn), a.size = ir.numSlots → verifyDecodeLoopWithMode ver text ir.numSlots pc a perm = .ok b → e < ir.numSlots →
      ir.getSlot e ≠ .empty := by
  induction h with
  | refl pc =>
    intro a ha hl hlt
    rw [verifyDecodeLoopWithMode, dif_pos hlt] at hl
    split at hl <;> try (cases hl; done)
    rename_i insn _
    split at hl <;> try (cases hl; done)
    split at hl <;> try (cases hl; done)
    split at hl <;> try (cases hl; done)
    have hp := insn.slots_pos
    rw [hslot pc hlt, decodeLoop_keep _ _ _ _ rfl hl pc (by omega), getElem_bang_set_bang_self _ _ _ (by omega)]
    exact ofInsn_ne_empty insn
  | @step pc e h ih =>
    intro a ha hl hlt
    have hle := h.le
    have hsp := (ir.getSlot pc).slotStride_pos
    rw [verifyDecodeLoopWithMode, dif_pos (by omega)] at hl
    split at hl <;> try (cases hl; done)
    rename_i insn _
    split at hl <;> try (cases hl; done)
    split at hl <;> try (cases hl; done)
    split at hl <;> try (cases hl; done)
    have hp := insn.slots_pos
    have es : (ir.getSlot pc).slotStride = insn.slots := by
      rw [hslot pc (by omega), decodeLoop_keep _ _ _ _ rfl hl pc (by omega), getElem_bang_set_bang_self _ _ _ (by omega)]
      exact IrOpView.slotStride_ofInsn insn
    rw [es] at ih
    exact ih _ (by rw [array_set_bang_size]; exact ha) hl hlt

/-! ## 2. The leader pass -/

/-- Leaders stay leaders. -/
structure Grows (a b : Array Bool) : Prop where
  size : b.size = a.size
  keep : ∀ j : Nat, a[j]! = true → b[j]! = true

theorem Grows.refl (a : Array Bool) : Grows a a := ⟨rfl, fun _ h => h⟩
theorem Grows.trans {a b c : Array Bool} (h : Grows a b) (k : Grows b c) : Grows a c := ⟨k.size.trans h.size, fun j x => k.keep j (h.keep j x)⟩
theorem Grows.set (a : Array Bool) (i : Nat) : Grows a (a.set! i true) := by
  refine ⟨array_set_bang_size _ _ _, fun j h => ?_⟩
  by_cases e : i = j
  · subst e
    by_cases hs : i < a.size
    · exact getElem_bang_set_bang_self _ _ _ hs
    · rw [getElem!_neg _ i hs] at h; cases h
  · rw [getElem_bang_set_bang_ne _ _ _ _ e]; exact h

/-- An instruction whose successor is always marked. -/
def callLike : Insn → Bool
  | .callImm _ | .callSyscall _ | .callReg _ => true
  | _ => false

theorem markStep_grows {n : Nat} {insns : Array (Option Insn)} {i : Nat} {l l' : Array Bool} {perm : Bool} (hl : l.size = n)
    (h : verifyMarkLeadersStepWithMode n insns i l perm = .ok l') :
    Grows l l' ∧ ∀ x, insns[i]! = some x → callLike x = true → i + 1 < n → l'[i + 1]! = true := by
  have nx : ∀ m : Array Bool, m.size = n → Grows m (if i + 1 < n then m.set! (i + 1) true else m) ∧
      (i + 1 < n → (if i + 1 < n then m.set! (i + 1) true else m)[i + 1]! = true) := fun m hm => by
    split
    · exact ⟨.set _ _, fun _ => getElem_bang_set_bang_self _ _ _ (by omega)⟩
    · exact ⟨.refl _, fun h => absurd h (by assumption)⟩
  have nt : ∀ t : Nat, Grows l (if i + 1 < n then (l.set! t true).set! (i + 1) true else l.set! t true) ∧
      (i + 1 < n → (if i + 1 < n then (l.set! t true).set! (i + 1) true else l.set! t true)[i + 1]! = true) := fun t =>
    ⟨(Grows.set l t).trans (nx _ (by rw [array_set_bang_size]; exact hl)).1, (nx _ (by rw [array_set_bang_size]; exact hl)).2⟩
  unfold verifyMarkLeadersStepWithMode at h
  cases hi : insns[i]! with
  | none => rw [hi] at h; injection h with h; subst h; exact ⟨.refl _, fun x hx => by cases hx⟩
  | some insn =>
    rw [hi] at h
    cases insn with
    | ja | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg =>
      dsimp only at h
      split at h
      · cases h
      · injection h with h; subst h
        exact ⟨(nt _).1, fun x hx hc => by injection hx with hx; subst hx; cases hc⟩
    | callImm t =>
      dsimp only at h
      split at h
      · injection h with h; subst h; exact ⟨(nx l hl).1, fun _ _ _ => (nx l hl).2⟩
      · split at h
        · cases h
        · injection h with h; subst h; exact ⟨(nt t).1, fun _ _ _ => (nt t).2⟩
    | callSyscall | callReg => injection h with h; subst h; exact ⟨(nx l hl).1, fun _ _ _ => (nx l hl).2⟩
    | exit => injection h with h; subst h; exact ⟨(nx l hl).1, fun x hx hc => by injection hx with hx; subst hx; cases hc⟩
    | _ => injection h with h; subst h; exact ⟨.refl _, fun x hx hc => by injection hx with hx; subst hx; cases hc⟩

theorem markLoop_calls {n : Nat} {insns : Array (Option Insn)} {perm : Bool} : ∀ (rem i : Nat) (l l' : Array Bool), l.size = n →
    verifyMarkLeadersLoopWithMode n insns perm rem i l = .ok l' →
    Grows l l' ∧ ∀ q x, i ≤ q → q < i + rem → insns[q]! = some x → callLike x = true → q + 1 < n → l'[q + 1]! = true
  | 0, i, l, l', _, h => by injection h with h; subst h; exact ⟨.refl _, fun q x h1 h2 => by omega⟩
  | rem + 1, i, l, l', hl, h => by
    unfold verifyMarkLeadersLoopWithMode at h
    split at h
    · cases h
    · rename_i m hs
      obtain ⟨a1, a2⟩ := markStep_grows hl hs
      obtain ⟨b1, b2⟩ := markLoop_calls rem (i + 1) m l' (a1.size.trans hl) h
      refine ⟨a1.trans b1, fun q x h1 h2 h3 h4 h5 => ?_⟩
      by_cases e : q = i
      · subst e; exact b1.keep _ (a2 x h3 h4 h5)
      · exact b2 q x (by omega) (by omega) h3 h4 h5

/-! ## 3. Branches and calls -/

theorem checked_jump {ver : Version} {pc n : Nat} {i : Insn} {perm : Bool} (h : checkInsnStaticWithMode ver pc n i perm = .ok ()) :
    ∀ d, (i = .ja d ∨ (∃ c r k, i = .jcc64Imm c r d k) ∨ (∃ c r s, i = .jcc64Reg c r s d) ∨ (∃ c r k, i = .jcc32Imm c r d k) ∨
      ∃ c r s, i = .jcc32Reg c r s d) → 0 ≤ (pc : Int) + 1 + d.toInt := by
  intro d hi
  have key : ∀ {x : Except VerifyError Unit}, (x = if (decide ((pc : Int) + 1 + d.toInt < 0) || decide ((pc : Int) + 1 + d.toInt ≥ n)) = true then
      .error (.jumpOutOfBounds pc ((pc : Int) + 1 + d.toInt)) else .ok ()) → x = .ok () → 0 ≤ (pc : Int) + 1 + d.toInt := fun e h => by
    rw [e] at h
    split at h
    · cases h
    · rename_i hc
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
      omega
  rcases hi with rfl | ⟨c, r, k, rfl⟩ | ⟨c, r, s, rfl⟩ | ⟨c, r, k, rfl⟩ | ⟨c, r, s, rfl⟩ <;>
    simp only [checkInsnStaticWithMode, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  · exact key rfl h
  all_goals
    (repeat' (split at h <;> try (cases h; done)))
    all_goals (rename_i hc; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc; omega)

/-- The verifier's call targets are slots, or the first slot behind the program. -/
theorem decoded_call {ver : Version} {text : ByteArray} {pc t : Nat} {perm : Bool} (h : decodeAtWithMode ver text pc perm = .ok (.callImm t)) :
    t ≤ text.size / 8 := by
  unfold decodeAtWithMode at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases h1 : readRawWord text pc with
  | none => rw [h1] at h; cases h
  | some w =>
    rw [h1] at h
    dsimp only at h
    generalize Int32.ofUInt32 w.imm = immS at h
    clear h1
    split at h
    all_goals first
      | (cases h; done)
      | (revert h; (repeat' split) <;> (intro h; first
          | (cases h; done)
          | (injection h with h; injection h with h; subst h
             first
               | exact Nat.le_refl _
               | (rename_i hc; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc; omega))))

/-! ## 4. The text and the block starts of the lifted program -/

/-- The walk over a lifted program meets instructions only. -/
theorem lift_walk {ver : Version} {prog : VerifiedProgram} {text : ByteArray} {perm : Bool} (hn : prog.numSlots = text.size / 8)
    (hdec : verifyDecodeLoopWithMode ver text (text.size / 8) 0 (Array.replicate (text.size / 8) none) perm = .ok prog.insns) {pc : Nat}
    (hpc : pc < prog.numSlots) (hs : Reach.Strides (liftVerifiedProgramWithRaw prog text) 0 pc) :
    (liftVerifiedProgramWithRaw prog text).getSlot pc ≠ .empty := by
  refine decodeLoop_walk (ver := ver) (text := text) (perm := perm) (b := prog.insns) (fun q hq => liftVerifiedProgramWithRaw_getSlot prog text q hq) hs
    (Array.replicate (text.size / 8) none) ?_ ?_ hpc
  · show _ = prog.numSlots; rw [hn]; simp
  · show verifyDecodeLoopWithMode ver text prog.numSlots 0 _ _ = _; rw [hn]; exact hdec

/-- **The text and the block starts of a lifted program fit its slots**, when the two passes accept it. -/
theorem lift_textWf (prog : VerifiedProgram) (text : ByteArray) {perm : Bool} (hn : prog.numSlots = text.size / 8) (hsz : text.size / 8 < 2 ^ 23)
    (hdec : verifyDecodeLoopWithMode prog.version text (text.size / 8) 0 (Array.replicate (text.size / 8) none) perm = .ok prog.insns)
    (mono : ∀ q i, decodeAtWithMode prog.version text q perm = .ok i → decodeAtWithMode prog.version text q prog.version.staticSyscalls = .ok i)
    {l0 : Array Bool} (hl0 : l0.size = text.size / 8)
    (hmk : verifyMarkLeadersLoopWithMode (text.size / 8) prog.insns perm (text.size / 8) 0 l0 = .ok prog.isLeader) :
    TextWf (liftVerifiedProgramWithRaw prog text) := by
  have hslot := liftVerifiedProgramWithRaw_getSlot prog text
  have checked := verifyDecodeLoopWithMode_all_checked prog.version text perm prog.insns hdec
  have after : ∀ q x, q < prog.numSlots → prog.insns[q]! = some x → callLike x = true → afterB (liftVerifiedProgramWithRaw prog text) (q + 1) = true := by
    intro q x hq hx hc
    unfold afterB
    by_cases e : q + 1 = prog.numSlots
    · rw [show decide (q + 1 = (liftVerifiedProgramWithRaw prog text).numSlots) = true from decide_eq_true e]; rfl
    · have hlt : q + 1 < prog.numSlots := by omega
      have := (markLoop_calls _ _ _ _ hl0 hmk).2 q x (Nat.zero_le _) (by omega) hx hc (by omega)
      have hL : (liftVerifiedProgramWithRaw prog text).isLeader (q + 1) = true :=
        liftSlotsLoop_leader_set prog prog.numSlots 0 _ _ (q + 1) (Nat.zero_le _) (by omega)
          (by show _ < (zeroByteArray _).size; rw [zeroByteArray_size]; omega) this
      rw [hL, Bool.or_true]
  -- what the text says at an occupied slot is what the slot holds
  have word : ∀ pc, pc < prog.numSlots → ((liftVerifiedProgramWithRaw prog text).getSlot pc == .empty) = false → ∀ i,
      decodeAtWithMode prog.version text pc prog.version.staticSyscalls = .ok i → prog.insns[pc]! = some i ∧
        checkInsnStaticWithMode prog.version pc (text.size / 8) i perm = .ok () := by
    intro pc hpc he i hi
    rw [hslot pc hpc] at he
    cases hx : prog.insns[pc]! with
    | none => rw [hx] at he; cases he
    | some x =>
      obtain ⟨c1, c2⟩ := checked pc x (by omega) hx
      have c1 := mono _ _ c1
      rw [hi] at c1; injection c1 with c1; subst c1
      exact ⟨rfl, c2⟩
  refine ⟨fun pc hpc hs => lift_walk hn hdec hpc hs, fun pc hpc hc => ?_, fun pc hpc he i hi => ?_, fun pc hpc he x hi => ?_⟩
  · rw [hslot pc hpc] at hc
    cases hx : prog.insns[pc]! with
    | none => rw [hx] at hc; cases hc
    | some x =>
      refine after pc x hpc hx ?_
      rw [hx] at hc
      cases x <;> first | rfl | cases hc
  · obtain ⟨w1, w2⟩ := word pc hpc he i hi
    have hj := checked_jump w2
    cases i with
    | ja d => exact decide_eq_true (hj d (.inl rfl))
    | jcc64Imm c r d k => exact decide_eq_true (hj d (.inr (.inl ⟨_, _, _, rfl⟩)))
    | jcc64Reg c r s d => exact decide_eq_true (hj d (.inr (.inr (.inl ⟨_, _, _, rfl⟩))))
    | jcc32Imm c r d k => exact decide_eq_true (hj d (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))))
    | jcc32Reg c r s d => exact decide_eq_true (hj d (.inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩)))))
    | callImm t =>
      have ht : t < 2 ^ 32 := by have : t ≤ text.size / 8 := decoded_call hi; omega
      show (decide (t < 2 ^ 32) && afterB (liftVerifiedProgramWithRaw prog text) (pc + 1)) = true
      rw [decide_eq_true ht, Bool.true_and]; exact after pc _ hpc w1 rfl
    | callReg r => exact after pc _ hpc w1 rfl
    | callSyscall r => exact after pc _ hpc w1 rfl
    | _ => rfl
  · obtain ⟨w1, -⟩ := word pc hpc he _ hi
    exact ⟨pc, hpc, x, by rw [hslot pc hpc, w1]; rfl⟩

/-- The two passes behind a program verified with a configuration. -/
theorem verifyProgramWithConfig_passes {ver : Version} {text : ByteArray} {entry : Nat} {cfg : AgaveConfig} {prog : VerifiedProgram}
    (h : verifyProgramWithConfig ver text entry cfg = .ok prog) : prog.version = ver ∧ prog.numSlots = text.size / 8 ∧
    verifyDecodeLoopWithMode ver text (text.size / 8) 0 (Array.replicate (text.size / 8) none) ver.staticSyscalls = .ok prog.insns ∧
    ∃ l0 : Array Bool, l0.size = text.size / 8 ∧ verifyMarkLeadersLoopWithMode (text.size / 8) prog.insns ver.staticSyscalls (text.size / 8) 0 l0 = .ok prog.isLeader := by
  dsimp only [verifyProgramWithConfig, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hdec : verifyDecodeLoopWithMode ver text (text.size / 8) 0 (Array.replicate (text.size / 8) none) ver.staticSyscalls with
  | error e => rw [hdec] at h; cases h
  | ok insns =>
    rw [hdec] at h; dsimp only at h
    cases hmk : verifyMarkLeadersLoopWithMode (text.size / 8) insns ver.staticSyscalls (text.size / 8) 0
        (((Array.replicate (text.size / 8) false).set! 0 true).set! entry true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp
      exact ⟨rfl, rfl, rfl, _, by simp, hmk⟩

/-- **A verified program's text and block starts fit its slots (`verifyProgramWithConfig`).** -/
theorem verifyProgramWithConfig_textWf {ver : Version} {text : ByteArray} {entry : Nat} {cfg : AgaveConfig} {prog : VerifiedProgram}
    (h : verifyProgramWithConfig ver text entry cfg = .ok prog) (hsz : text.size / 8 < 2 ^ 23) : TextWf (liftVerifiedProgramWithRaw prog text) := by
  obtain ⟨rfl, hn, hdec, l0, hl0, hmk⟩ := verifyProgramWithConfig_passes h
  exact lift_textWf prog text hn hsz hdec (fun _ _ h => h) hl0 hmk

/-- **A strictly verified program's text and block starts fit its slots (`verifyProgram`).** -/
theorem verifyProgram_textWf {ver : Version} {text : ByteArray} {entry : Nat} {prog : VerifiedProgram}
    (h : verifyProgram ver text entry = .ok prog) (hsz : text.size / 8 < 2 ^ 23) : TextWf (liftVerifiedProgramWithRaw prog text) := by
  dsimp only [verifyProgram, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hdec : verifyDecodeLoop ver text (text.size / 8) 0 (Array.replicate (text.size / 8) none) with
  | error e => rw [hdec] at h; cases h
  | ok insns =>
    rw [hdec] at h; dsimp only at h
    split at h; · cases h
    cases hmk : verifyMarkLeadersLoop (text.size / 8) insns (text.size / 8) 0
        (((Array.replicate (text.size / 8) false).set! 0 true).set! entry true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp
      exact lift_textWf _ text (perm := false) rfl hsz hdec (fun q i h => decodeAtWithMode_mono_permissive ver text q i h) (by simp) hmk

#trjitt_verify_axioms decodeLoop_walk
#trjitt_verify_axioms markLoop_calls
#trjitt_verify_axioms checked_jump
#trjitt_verify_axioms decoded_call
#trjitt_verify_axioms verifyProgramWithConfig_textWf
#trjitt_verify_axioms verifyProgram_textWf

end Trjitt.Ir
