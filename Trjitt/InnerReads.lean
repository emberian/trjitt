-- SPDX-License-Identifier: Apache-2.0
import Trjitt.RunReads
import Trjitt.CpiSem

/-!
# What a call into another program reads

`run_reads` (`RunReads.lean`) leaves system calls to a promise. For a call into another program the promise follows from what the runtime around the call does and from the called
program's own run. `CallView` lists the parts, and `inner_like` puts them together, for calls that go as deep as they like:

* `ask`: what the runtime reads of the caller to start the program: the instruction, the account records and the pointers in them, the seeds. If it does the program's
  work by itself, also all that this work reads.
* `src`: where a byte in the called program's memory comes from. **What the called program reads counts as read there**, in the caller. What is only copied
  for it does not.
* `back`: what the runtime reads when the program is done, such as the lengths in the caller's account records.
* `wr`: where the bytes land that the called program stored.

So a host that shows the accounts of the called program with marks of their own, and marks what the runtime itself reads, has marked enough.
-/

namespace Trjitt.RunReads
open Sbpf Cpi

variable {γ : Type}

structure CallView (γ : Type) where
  /-- All other system calls, by depth and invocation. -/
  base : Nat → γ → SysView
  ask : γ → UInt32 → VmState → Spot → Prop
  /-- What the runtime stores in the caller when it does the work by itself. -/
  put : γ → UInt32 → VmState → Spot → Prop
  /-- `src c h vm p' p`: byte `p'` of the called program is made with byte `p` of its caller. -/
  src : γ → UInt32 → VmState → Spot → Spot → Prop
  back : γ → UInt32 → VmState → Spot → Prop
  /-- What is stored in the caller at the end, given where the called program stored. -/
  wr : γ → UInt32 → VmState → (Spot → Prop) → Spot → Prop

/-- **What is promised of the runtime**, for that of the early run, `K`, and that of the turn, `K'`. They differ in the accounts that they hold. -/
structure RuntimeLike (R : CallView γ) (K K' : Runtime γ) : Prop where
  calls : ∀ h, K'.calls h = K.calls h
  base : ∀ d c, SysLike (R.base d c) (K.base d c) (K'.base d c)
  /-- **Start.** With the same bytes at `R.ask` it refuses both, does both, or starts the same program in both, in states that differ only where the callers do. -/
  ask : ∀ c h s t, RunReads.Alike s t → (∀ p, R.ask c h s p → byteAt s.mem p = byteAt t.mem p) →
    match K.ask c h s, K'.ask c h t with
    | .refuse a, .refuse b => a = b
    | .answer x, .answer y => y = withMem x y.mem ∧ Follow (R.put c h s) s.mem t.mem x.mem y.mem
    | .run c₁ v, .run c₂ w => c₁ = c₂ ∧ RunReads.Alike v w ∧ ∀ p', (∀ p, R.src c h s p' p → byteAt s.mem p = byteAt t.mem p) → byteAt v.mem p' = byteAt w.mem p'
    | _, _ => False
  /-- **End.** The programs were started from `v`, `w` and left `x`, `y`: the same where they stored (`W`), and all else as it was. Then the callers get the same there, and keep the rest. -/
  back : ∀ c h s t c' v w x y W, RunReads.Alike s t → K.ask c h s = .run c' v → K'.ask c h t = .run c' w → y = withMem x y.mem → Follow W v.mem w.mem x.mem y.mem →
    (∀ p, R.back c h s p → byteAt s.mem p = byteAt t.mem p) →
    match K.back c h s c' (.of x), K'.back c h t c' (.of y) with
    | some a, some b => b = withMem a b.mem ∧ Follow (R.wr c h s W) s.mem t.mem a.mem b.mem
    | none, none => True
    | _, _ => False

/-- What the system calls of invocation `c` read and write, `d` calls deep. -/
def viewOf (P : γ → VerifiedProgram) (K : Runtime γ) (R : CallView γ) : Nat → γ → SysView
  | 0, c => ⟨fun h s p => K.calls h = false ∧ (R.base 0 c).rd h s p, fun h s p => K.calls h = false ∧ (R.base 0 c).wr h s p⟩
  | d + 1, c =>
    ⟨fun h s p => if K.calls h then
        R.ask c h s p ∨ R.back c h s p ∨ ∃ c' v, K.ask c h s = .run c' v ∧ ∃ p', runReads (P c') (viewOf P K R d c') (cpi P K d c') (enough v) v p' ∧ R.src c h s p' p
      else (R.base (d + 1) c).rd h s p,
     fun h s p => if K.calls h then
        (∃ s', cpi P K (d + 1) c h s = .cont s') ∧ ((∃ x, K.ask c h s = .answer x) ∧ R.put c h s p ∨
          ∃ c' v, K.ask c h s = .run c' v ∧ R.wr c h s (runWrites (P c') (viewOf P K R d c') (cpi P K d c') (enough v) v) p)
      else (R.base (d + 1) c).wr h s p⟩

/-- The caller ends with everything but the units as it was. -/
theorem goes_stop {W : Spot → Prop} {s t : VmState} (ha : RunReads.Alike s t) (hW : ∀ p, ¬ W p) (e : ExitCode) (cu : Int64) :
    Goes W s.mem t.mem (.halt e { s with cu := cu }) (.halt e { t with cu := cu }) :=
  ⟨rfl, by rw [ha.rest]; rfl, ha.layout, fun p h => (hW p h).elim, fun _ _ => ⟨rfl, rfl⟩⟩

/-- **Calls into other programs keep the promise, at every depth**: the early run on `K` and the turn on `K'` do the same if they agree in what `viewOf` says was read. -/
theorem inner_like {P : γ → VerifiedProgram} {R : CallView γ} {K K' : Runtime γ} (hK : RuntimeLike R K K') : ∀ (d : Nat) (c : γ), SysLike (viewOf P K R d c) (cpi P K d c) (cpi P K' d c)
  | 0, c => by
    intro h s t ha hr
    unfold cpi
    rw [hK.calls]
    cases hc : K.calls h with
    | true =>
      have g := goes_stop (W := (viewOf P K R 0 c).wr h s) ha (fun p hp => by have := hp.1; rw [hc] at this; cases this) .syscallAbort s.cu
      have e : ({ t with cu := s.cu } : VmState) = t := by
        have : t.cu = s.cu := by rw [ha.rest]; rfl
        rw [← this]
      rw [e] at g
      exact g
    | false =>
      have := hK.base 0 c h s t ha fun p hp => hr p ⟨hc, hp⟩
      have e : (viewOf P K R 0 c).wr h s = (R.base 0 c).wr h s := funext fun p => propext ⟨fun x => x.2, fun x => ⟨hc, x⟩⟩
      rw [e]; exact this
  | d + 1, c => by
    intro h s t ha hr
    have key : ∀ o, cpi P K (d + 1) c h s = o → Goes ((viewOf P K R (d + 1) c).wr h s) s.mem t.mem o (cpi P K' (d + 1) c h t) := by
      intro o ho
      unfold cpi at ho ⊢
      rw [hK.calls]
      cases hc : K.calls h with
      | false =>
        rw [hc] at ho
        simp only [Bool.false_eq_true, ↓reduceIte] at ho ⊢
        subst ho
        have e : (viewOf P K R (d + 1) c).wr h s = (R.base (d + 1) c).wr h s := funext fun p => by simp only [viewOf, hc, Bool.false_eq_true, ↓reduceIte]
        rw [e]
        exact hK.base (d + 1) c h s t ha fun p hp => hr p (by simp only [viewOf, hc, Bool.false_eq_true, ↓reduceIte]; exact hp)
      | true =>
        rw [hc] at ho
        simp only [↓reduceIte] at ho ⊢
        have hr' : ∀ p, (R.ask c h s p ∨ R.back c h s p ∨ ∃ c' v, K.ask c h s = .run c' v ∧ ∃ p', runReads (P c') (viewOf P K R d c') (cpi P K d c') (enough v) v p' ∧ R.src c h s p' p) →
            byteAt s.mem p = byteAt t.mem p := fun p hp => hr p (by simp only [viewOf, hc, ↓reduceIte]; exact hp)
        have hwr : ∀ p, (viewOf P K R (d + 1) c).wr h s p ↔ (∃ s', cpi P K (d + 1) c h s = .cont s') ∧ ((∃ x, K.ask c h s = .answer x) ∧ R.put c h s p ∨
          ∃ c' v, K.ask c h s = .run c' v ∧ R.wr c h s (runWrites (P c') (viewOf P K R d c') (cpi P K d c') (enough v) v) p) := fun p => by simp only [viewOf, hc, ↓reduceIte]
        have hcpi : cpi P K (d + 1) c h s = o := by unfold cpi; rw [hc]; simp only [↓reduceIte]; exact ho
        have stop : ∀ e x, o = .halt e x → ∀ p, ¬ (viewOf P K R (d + 1) c).wr h s p := fun e x he p hp => by
          obtain ⟨⟨s', h1⟩, -⟩ := (hwr p).mp hp
          rw [hcpi, he] at h1; cases h1
        have h1 := hK.ask c h s t ha fun p hp => hr' p (.inl hp)
        revert h1
        cases e1 : K.ask c h s with
        | refuse a =>
          cases e2 : K'.ask c h t with
          | refuse b =>
            intro h1
            rw [e1] at ho; dsimp only at ho ⊢
            subst h1; subst ho
            exact goes_stop ha (stop _ _ rfl) _ _
          | _ => exact fun h => h.elim
        | answer x =>
          cases e2 : K'.ask c h t with
          | answer y =>
            rintro ⟨h1, h2⟩
            rw [e1] at ho; dsimp only at ho ⊢
            subst ho
            refine ⟨h1, h2.congr fun p => ⟨fun hp => (hwr p).mpr ⟨⟨x, hcpi⟩, .inl ⟨⟨x, e1⟩, hp⟩⟩, fun hp => ?_⟩⟩
            rcases ((hwr p).mp hp).2 with ⟨-, h⟩ | ⟨c', v, h, -⟩
            · exact h
            · rw [e1] at h; cases h
          | _ => exact fun h => h.elim
        | run c' v =>
          cases e2 : K'.ask c h t with
          | run c₂ w =>
            rintro ⟨rfl, hvw, hsrc⟩
            rw [e1] at ho; dsimp only at ho ⊢
            have hen : enough w = enough v := by unfold enough; rw [hvw.rest]; rfl
            have ih := run_reads (prog := P c') (inner_like hK d c') (enough v) hvw fun p' hp' => hsrc p' fun p hp => hr' p (.inr (.inr ⟨c', v, e1, p', hp', hp⟩))
            rw [hen]
            revert ih
            generalize hW : runWrites (P c') (viewOf P K R d c') (cpi P K d c') (enough v) v = W
            have fail : ∀ cu, o = .halt .syscallAbort { s with cu := cu } → Goes ((viewOf P K R (d + 1) c).wr h s) s.mem t.mem o (.halt .syscallAbort { t with cu := cu }) := fun cu e => by
              have := goes_stop ha (stop _ _ e) .syscallAbort cu
              rwa [← e] at this
            cases hx : runFuel (P c') (cpi P K d c') (enough v) v with
            | cont x =>
              cases runFuel (P c') (cpi P K' d c') (enough v) w with
              | halt => exact fun h => h.elim
              | cont y =>
                rintro ⟨g1, -⟩
                have : y.cu = x.cu := by rw [g1]; rfl
                rw [hx] at ho
                simp only [Ended.of, Runtime.settle, this] at ho ⊢
                exact fail _ ho.symm
            | halt e x =>
              cases runFuel (P c') (cpi P K' d c') (enough v) w with
              | cont => exact fun h => h.elim
              | halt e' y =>
                rintro ⟨rfl, g1, g2⟩
                have gc : y.cu = x.cu := by rw [g1]; rfl
                have g0 : y.getReg 0 = x.getReg 0 := by rw [g1]; rfl
                rw [hx] at ho
                by_cases he : e = .ok
                · subst he
                  simp only [Ended.of, Runtime.settle, Left.of, gc, g0] at ho ⊢
                  by_cases h0 : x.getReg 0 = 0
                  · simp only [h0, ↓reduceIte] at ho ⊢
                    have hb := hK.back c h s t c' v w x y W ha e1 e2 g1 g2 fun p hp => hr' p (.inr (.inl hp))
                    simp only [Left.of, gc, g0, h0] at hb
                    revert hb ho
                    cases K.back c h s c' _ with
                    | none =>
                      cases K'.back c h t c' _ with
                      | none => intro ho _; exact fail _ ho.symm
                      | some b => exact fun _ h => h.elim
                    | some a =>
                      cases K'.back c h t c' _ with
                      | none => exact fun _ h => h.elim
                      | some b =>
                        rintro ho ⟨k1, k2⟩
                        dsimp only at ho ⊢
                        subst ho
                        refine ⟨k1, k2.congr fun p => ⟨fun hp => (hwr p).mpr ⟨⟨a, hcpi⟩, .inr ⟨c', v, e1, by rw [hW]; exact hp⟩⟩, fun hp => ?_⟩⟩
                        rcases ((hwr p).mp hp).2 with ⟨⟨x, h⟩, -⟩ | ⟨c₃, v₃, h, h'⟩
                        · rw [e1] at h; cases h
                        · rw [e1] at h; cases h; rwa [hW] at h'
                  · simp only [h0, ↓reduceIte] at ho ⊢
                    exact fail _ ho.symm
                · have f : ∀ z, Ended.of (.halt e z) = .failed z.cu := fun z => by cases e <;> first | exact absurd rfl he | rfl
                  rw [f] at ho ⊢
                  simp only [Runtime.settle, gc] at ho ⊢
                  exact fail _ ho.symm
          | _ => exact fun h => h.elim
    exact key _ rfl

/-- **A run with all of its calls depends on what it read**, in its own memory and through the programs that it called. -/
theorem run_reads_inner {P : γ → VerifiedProgram} {R : CallView γ} {K K' : Runtime γ} (hK : RuntimeLike R K K') (d : Nat) (c : γ) (n : Nat) {s t : VmState} (ha : RunReads.Alike s t)
    (hr : ∀ p, runReads (P c) (viewOf P K R d c) (cpi P K d c) n s p → byteAt s.mem p = byteAt t.mem p) :
    Goes (runWrites (P c) (viewOf P K R d c) (cpi P K d c) n s) s.mem t.mem (runFuel (P c) (cpi P K d c) n s) (runFuel (P c) (cpi P K' d c) n t) :=
  run_reads (inner_like hK d c) n ha hr

/-! ## A runtime that keeps the promise

Every runtime does, against itself, if its part of a call counts as reading the whole caller. What a called program does not read of its own accounts is lost then; a finer `CallView` keeps it. -/

def CallView.all : CallView γ where
  base _ _ := .all
  ask _ _ _ _ := True
  put _ _ _ _ := True
  src _ _ _ _ _ := True
  back _ _ _ _ := True
  wr _ _ _ _ _ := True

theorem coarse_runtime (K : Runtime γ) : RuntimeLike .all K K where
  calls _ := rfl
  base _ _ := coarse_like _
  ask c h s t ha hr := by
    have e : t = s := by rw [ha.rest, ← mem_ext ha.layout fun p => hr p trivial]; rfl
    subst e
    cases K.ask c h t with
    | refuse a => rfl
    | answer x => exact ⟨rfl, SameLayout.refl _, fun _ _ => rfl, fun _ h => (h trivial).elim⟩
    | run c' v => exact ⟨rfl, ⟨rfl, SameLayout.refl _⟩, fun _ _ => rfl⟩
  back c h s t c' v w x y W ha h1 h2 hy hf hr := by
    have e : t = s := by rw [ha.rest, ← mem_ext ha.layout fun p => hr p trivial]; rfl
    subst e
    rw [h1] at h2; cases h2
    have e : y = x := by
      rw [hy, ← mem_ext hf.layout fun p => ?_]; · rfl
      by_cases hp : W p
      · exact hf.stored p hp
      · obtain ⟨a, b⟩ := hf.kept p hp; rw [a, b]
    subst e
    cases K.back c h t c' (.of y) with
    | none => trivial
    | some a => exact ⟨rfl, SameLayout.refl _, fun _ _ => rfl, fun _ h => (h trivial).elim⟩

#trjitt_verify_axioms coarse_runtime
#trjitt_verify_axioms run_reads_inner

end Trjitt.RunReads
