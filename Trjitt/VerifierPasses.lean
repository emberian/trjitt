import Trjitt.Backend.MachPlanSliceProofs
import Trjitt.Ir.TargetIrWfPasses

/-!
# What the verifier's two passes establish

The decode pass leaves an instruction at every slot its walk meets (`decodeLoop_walk`). The leader pass marks the slot behind every call
(`markLoop_calls`). Branches stay inside the program (`checked_jump`), and so do call targets, up to the first slot behind it (`decoded_call`).
-/

namespace Trjitt.Backend.X64PlannerCover

open Trjitt.Sbpf Trjitt.Ir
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

#trjitt_verify_axioms decodeLoop_walk
#trjitt_verify_axioms markLoop_calls
#trjitt_verify_axioms checked_jump
#trjitt_verify_axioms decoded_call

end Trjitt.Backend.X64PlannerCover
