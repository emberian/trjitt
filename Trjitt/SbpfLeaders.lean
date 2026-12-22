import Trjitt.AxiomGate
import Trjitt.SbpfSem

/-!
# What the verifier's second pass establishes

`Marked`: branches go to instructions, and a leader is an instruction or follows one of a single word.
-/

namespace Trjitt.Sbpf

/-- Where a decoded branch goes. -/
def branchTarget (i : Nat) : Insn → Option Nat
  | .ja off | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
    some (jumpTargetPc i off)
  | _ => none

/-- What the second verifier pass establishes: branches go to instructions, and a leader was one before, is an
    instruction, or follows an instruction of one word. -/
structure Marked (insns : Array (Option Insn)) (lo hi : Nat) (l l' : Array Bool) : Prop where
  jumps   : ∀ i insn t, lo ≤ i → i < hi → insns[i]! = some insn → branchTarget i insn = some t → (insns[t]!).isSome = true
  leaders : ∀ j, l'[j]! = true → l[j]! = true ∨ (insns[j]!).isSome = true ∨
    ∃ i insn, insns[i]! = some insn ∧ insn.slots = 1 ∧ j = i + 1 ∧ i < hi

theorem set_bang_cases {l : Array Bool} {t j : Nat} (h : (l.set! t true)[j]! = true) : j = t ∨ l[j]! = true := by
  by_cases e : j = t
  · exact .inl e
  · rw [getElem_bang_set_bang_ne _ _ _ _ (Ne.symm e)] at h; exact .inr h

theorem markStep_marked {n : Nat} {insns : Array (Option Insn)} {i : Nat} {l l' : Array Bool} {perm : Bool}
    (h : verifyMarkLeadersStepWithMode n insns i l perm = .ok l') : Marked insns i (i + 1) l l' := by
  unfold verifyMarkLeadersStepWithMode at h
  cases hi : insns[i]! with
  | none =>
    rw [hi] at h; injection h with h; subst h
    refine ⟨fun k insn t h1 h2 h3 _ => ?_, fun j h => .inl h⟩
    obtain rfl : k = i := by omega
    rw [hi] at h3; cases h3
  | some insn =>
    rw [hi] at h
    dsimp only at h
    have next : ∀ {m : Array Bool} {j : Nat}, insn.slots = 1 →
        (if i + 1 < n then m.set! (i + 1) true else m)[j]! = true → m[j]! = true ∨ (∃ i' insn', insns[i']! = some insn' ∧
          insn'.slots = 1 ∧ j = i' + 1 ∧ i' < i + 1) := fun h1 h => by
      split at h
      · rcases set_bang_cases h with rfl | h
        · exact .inr ⟨i, insn, hi, h1, rfl, by omega⟩
        · exact .inl h
      · exact .inl h
    have jump : ∀ {t : Nat}, branchTarget i insn = some t → insn.slots = 1 →
        (match (if t ≥ n then Except.error (VerifyError.jumpOutOfBounds i t) else if (insns[t]!).isNone = true then
            .error (.jumpIntoLddwMiddle i t) else .ok () : Except VerifyError Unit) with
          | .error e => .error e
          | .ok () => .ok (if i + 1 < n then (l.set! t true).set! (i + 1) true else l.set! t true)) = Except.ok l' →
        Marked insns i (i + 1) l l' := fun {t} ht h1 h => by
      split at h
      · cases h
      · rename_i hc
        split at hc
        · cases hc
        split at hc
        · cases hc
        rename_i hsome
        have hsome : (insns[t]!).isSome = true := by
          cases hh : insns[t]! with
          | none => rw [hh] at hsome; exact absurd rfl hsome
          | some _ => rfl
        injection h with h; subst h
        refine ⟨fun k insn' t' g1 g2 g3 g4 => ?_, fun j hj => ?_⟩
        · obtain rfl : k = i := by omega
          rw [hi] at g3; injection g3 with g3; subst g3
          rw [ht] at g4; injection g4 with g4; subst g4
          exact hsome
        · rcases next h1 hj with hj | hj
          · rcases set_bang_cases hj with rfl | hj
            · exact .inr (.inl hsome)
            · exact .inl hj
          · exact .inr (.inr hj)
    have plain : branchTarget i insn = none → insn.slots = 1 →
        (if i + 1 < n then l.set! (i + 1) true else l) = l' → Marked insns i (i + 1) l l' := fun ht h1 h => by
      subst h
      refine ⟨fun k insn' t' g1 g2 g3 g4 => ?_, fun j hj => ?_⟩
      · obtain rfl : k = i := by omega
        rw [hi] at g3; injection g3 with g3; subst g3
        rw [ht] at g4; cases g4
      · rcases next h1 hj with hj | hj
        · exact .inl hj
        · exact .inr (.inr hj)
    cases insn with
    | ja off => exact jump rfl rfl h
    | jcc64Imm c dst off imm => exact jump rfl rfl h
    | jcc64Reg c dst src off => exact jump rfl rfl h
    | jcc32Imm c dst off imm => exact jump rfl rfl h
    | jcc32Reg c dst src off => exact jump rfl rfl h
    | callSyscall | callReg | exit => injection h with h; exact plain rfl rfl h
    | callImm t =>
      dsimp only at h
      split at h
      · injection h with h; exact plain rfl rfl h
      split at h
      · cases h
      · rename_i hc
        split at hc
        · cases hc
        split at hc
        · cases hc
        rename_i hsome
        injection h with h; subst h
        refine ⟨fun k insn' t' g1 g2 g3 g4 => ?_, fun j hj => ?_⟩
        · obtain rfl : k = i := by omega
          rw [hi] at g3; injection g3 with g3; subst g3
          cases g4
        · rcases next rfl hj with hj | hj
          · rcases set_bang_cases hj with rfl | hj
            · refine .inr (.inl ?_)
              cases hh : insns[j]! with
              | none => rw [hh] at hsome; exact absurd rfl hsome
              | some _ => rfl
            · exact .inl hj
          · exact .inr (.inr hj)
    | _ =>
      injection h with h; subst h
      refine ⟨fun k insn' t' g1 g2 g3 g4 => ?_, fun j hj => .inl hj⟩
      obtain rfl : k = i := by omega
      rw [hi] at g3; injection g3 with g3; subst g3
      cases g4

theorem markLoop_marked {n : Nat} {insns : Array (Option Insn)} {perm : Bool} : ∀ {rem i : Nat} {l l' : Array Bool},
    verifyMarkLeadersLoopWithMode n insns perm rem i l = .ok l' → Marked insns i (i + rem) l l'
  | 0, i, l, l', h => by
    injection h with h; subst h
    exact ⟨fun _ _ _ _ _ => by omega, fun _ h => .inl h⟩
  | rem + 1, i, l, l', h => by
    unfold verifyMarkLeadersLoopWithMode at h
    split at h
    · cases h
    · rename_i m hs
      have A := markStep_marked hs
      have B := markLoop_marked h
      refine ⟨fun k insn t h1 h2 h3 h4 => ?_, fun j hj => ?_⟩
      · by_cases e : k = i
        · subst e; exact A.jumps k insn t (Nat.le_refl _) (by omega) h3 h4
        · exact B.jumps k insn t (by omega) (by omega) h3 h4
      · rcases B.leaders j hj with h | h | ⟨a, b, c, d, e, g⟩
        · rcases A.leaders j h with h | h | ⟨a, b, c, d, e, g⟩
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr ⟨a, b, c, d, e, by omega⟩)
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨a, b, c, d, e, by omega⟩)

#trjitt_verify_axioms markLoop_marked

end Trjitt.Sbpf
