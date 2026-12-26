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
  /-- `wr c h vm c' l W`: what is stored in the caller at the end, when the called invocation `c'` stored at `W` and left `l`. It may depend on what was left: a runtime clears what lies
  behind the new end of an account. -/
  wr : γ → UInt32 → VmState → γ → Left → (Spot → Prop) → Spot → Prop

/-- **What is promised of the runtime**, for that of the early run, `K`, and that of the turn, `K'`. An invocation is what the runtime knows of a running program, the contents of its accounts among it. So
those of the two runs are not the same: `E c e` says that `e` is at the turn what `c` was early. -/
structure RuntimeLike (R : CallView γ) (P : γ → VerifiedProgram) (E : γ → γ → Prop) (K K' : Runtime γ) : Prop where
  program : ∀ {c e}, E c e → P e = P c
  calls : ∀ h, K'.calls h = K.calls h
  base : ∀ d {c e}, E c e → SysLike (R.base d c) (K.base d c) (K'.base d e)
  /-- **Start.** With the same bytes at `R.ask` it refuses both, does both, or starts the same program in both, in states that differ only where the callers do. -/
  ask : ∀ {c e} h s t, E c e → RunReads.Alike s t → (∀ p, R.ask c h s p → byteAt s.mem p = byteAt t.mem p) →
    match K.ask c h s, K'.ask e h t with
    | .refuse a, .refuse b => a = b
    | .answer x, .answer y => y = withMem x y.mem ∧ Follow (R.put c h s) s.mem t.mem x.mem y.mem
    | .run c₁ v, .run c₂ w => E c₁ c₂ ∧ RunReads.Alike v w ∧ ∀ p', (∀ p, R.src c h s p' p → byteAt s.mem p = byteAt t.mem p) → byteAt v.mem p' = byteAt w.mem p'
    | _, _ => False
  /-- **End.** The programs were started from `v`, `w` and left `x`, `y`: the same where they stored (`W`), and all else as it was. Then the callers get the same there, and keep the rest. -/
  back : ∀ {c e} h s t c₁ c₂ v w x y W, E c e → RunReads.Alike s t → K.ask c h s = .run c₁ v → K'.ask e h t = .run c₂ w → E c₁ c₂ → y = withMem x y.mem → Follow W v.mem w.mem x.mem y.mem →
    (∀ p, R.back c h s p → byteAt s.mem p = byteAt t.mem p) →
    match K.back c h s c₁ (.of x), K'.back e h t c₂ (.of y) with
    | some a, some b => b = withMem a b.mem ∧ Follow (R.wr c h s c₁ (.of x) W) s.mem t.mem a.mem b.mem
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
          ∃ c' v x, K.ask c h s = .run c' v ∧ runFuel (P c') (cpi P K d c') (enough v) v = .halt .ok x ∧
            R.wr c h s c' (.of x) (runWrites (P c') (viewOf P K R d c') (cpi P K d c') (enough v) v) p)
      else (R.base (d + 1) c).wr h s p⟩

/-- The caller ends with everything but the units as it was. -/
theorem goes_stop {W : Spot → Prop} {s t : VmState} (ha : RunReads.Alike s t) (hW : ∀ p, ¬ W p) (e : ExitCode) (cu : Int64) :
    Goes W s.mem t.mem (.halt e { s with cu := cu }) (.halt e { t with cu := cu }) :=
  ⟨rfl, by rw [ha.rest]; rfl, ha.layout, fun p h => (hW p h).elim, fun _ _ => ⟨rfl, rfl⟩⟩

/-- **Calls into other programs keep the promise, at every depth**: the early run on `K` and the turn on `K'` do the same if they agree in what `viewOf` says was read. -/
theorem inner_like {P : γ → VerifiedProgram} {R : CallView γ} {E : γ → γ → Prop} {K K' : Runtime γ} (hK : RuntimeLike R P E K K') : ∀ (d : Nat) {c e : γ}, E c e →
    SysLike (viewOf P K R d c) (cpi P K d c) (cpi P K' d e)
  | 0, c, e, he => by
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
      have := hK.base 0 he h s t ha fun p hp => hr p ⟨hc, hp⟩
      have e : (viewOf P K R 0 c).wr h s = (R.base 0 c).wr h s := funext fun p => propext ⟨fun x => x.2, fun x => ⟨hc, x⟩⟩
      rw [e]; exact this
  | d + 1, c, e, he => by
    intro h s t ha hr
    have key : ∀ o, cpi P K (d + 1) c h s = o → Goes ((viewOf P K R (d + 1) c).wr h s) s.mem t.mem o (cpi P K' (d + 1) e h t) := by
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
        exact hK.base (d + 1) he h s t ha fun p hp => hr p (by simp only [viewOf, hc, Bool.false_eq_true, ↓reduceIte]; exact hp)
      | true =>
        rw [hc] at ho
        simp only [↓reduceIte] at ho ⊢
        have hr' : ∀ p, (R.ask c h s p ∨ R.back c h s p ∨ ∃ c' v, K.ask c h s = .run c' v ∧ ∃ p', runReads (P c') (viewOf P K R d c') (cpi P K d c') (enough v) v p' ∧ R.src c h s p' p) →
            byteAt s.mem p = byteAt t.mem p := fun p hp => hr p (by simp only [viewOf, hc, ↓reduceIte]; exact hp)
        have hwr : ∀ p, (viewOf P K R (d + 1) c).wr h s p ↔ (∃ s', cpi P K (d + 1) c h s = .cont s') ∧ ((∃ x, K.ask c h s = .answer x) ∧ R.put c h s p ∨
          ∃ c' v x, K.ask c h s = .run c' v ∧ runFuel (P c') (cpi P K d c') (enough v) v = .halt .ok x ∧
            R.wr c h s c' (.of x) (runWrites (P c') (viewOf P K R d c') (cpi P K d c') (enough v) v) p) := fun p => by simp only [viewOf, hc, ↓reduceIte]
        have hcpi : cpi P K (d + 1) c h s = o := by unfold cpi; rw [hc]; simp only [↓reduceIte]; exact ho
        have stop : ∀ e x, o = .halt e x → ∀ p, ¬ (viewOf P K R (d + 1) c).wr h s p := fun e x he p hp => by
          obtain ⟨⟨s', h1⟩, -⟩ := (hwr p).mp hp
          rw [hcpi, he] at h1; cases h1
        have h1 := hK.ask h s t he ha fun p hp => hr' p (.inl hp)
        revert h1
        cases e1 : K.ask c h s with
        | refuse a =>
          cases e2 : K'.ask e h t with
          | refuse b =>
            intro h1
            rw [e1] at ho; dsimp only at ho ⊢
            subst h1; subst ho
            exact goes_stop ha (stop _ _ rfl) _ _
          | _ => exact fun h => h.elim
        | answer x =>
          cases e2 : K'.ask e h t with
          | answer y =>
            rintro ⟨h1, h2⟩
            rw [e1] at ho; dsimp only at ho ⊢
            subst ho
            refine ⟨h1, h2.congr fun p => ⟨fun hp => (hwr p).mpr ⟨⟨x, hcpi⟩, .inl ⟨⟨x, e1⟩, hp⟩⟩, fun hp => ?_⟩⟩
            rcases ((hwr p).mp hp).2 with ⟨-, h⟩ | ⟨c', v, x, h, -⟩
            · exact h
            · rw [e1] at h; cases h
          | _ => exact fun h => h.elim
        | run c' v =>
          cases e2 : K'.ask e h t with
          | run c₂ w =>
            rintro ⟨he', hvw, hsrc⟩
            rw [e1] at ho; dsimp only at ho ⊢
            have hen : enough w = enough v := by unfold enough; rw [hvw.rest]; rfl
            rw [hK.program he']
            have ih := run_reads (prog := P c') (inner_like hK d he') (enough v) hvw fun p' hp' => hsrc p' fun p hp => hr' p (.inr (.inr ⟨c', v, e1, p', hp', hp⟩))
            rw [hen]
            revert ih
            generalize hW : runWrites (P c') (viewOf P K R d c') (cpi P K d c') (enough v) v = W
            have fail : ∀ cu, o = .halt .syscallAbort { s with cu := cu } → Goes ((viewOf P K R (d + 1) c).wr h s) s.mem t.mem o (.halt .syscallAbort { t with cu := cu }) := fun cu e => by
              have := goes_stop ha (stop _ _ e) .syscallAbort cu
              rwa [← e] at this
            cases hx : runFuel (P c') (cpi P K d c') (enough v) v with
            | cont x =>
              cases runFuel (P c') (cpi P K' d c₂) (enough v) w with
              | halt => exact fun h => h.elim
              | cont y =>
                rintro ⟨g1, -⟩
                have : y.cu = x.cu := by rw [g1]; rfl
                rw [hx] at ho
                simp only [Ended.of, Runtime.settle, this] at ho ⊢
                exact fail _ ho.symm
            | halt e x =>
              cases runFuel (P c') (cpi P K' d c₂) (enough v) w with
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
                    have hb := hK.back h s t c' c₂ v w x y W he ha e1 e2 he' g1 g2 fun p hp => hr' p (.inr (.inl hp))
                    have el : Left.of x = { Left.of x with r0 := 0 } := congrArg (fun r => ({ Left.of x with r0 := r } : Left)) h0
                    simp only [Left.of, gc, g0, h0] at hb
                    revert hb ho
                    cases K.back c h s c' _ with
                    | none =>
                      cases K'.back e h t c₂ _ with
                      | none => intro ho _; exact fail _ ho.symm
                      | some b => exact fun _ h => h.elim
                    | some a =>
                      cases K'.back e h t c₂ _ with
                      | none => exact fun _ h => h.elim
                      | some b =>
                        rintro ho ⟨k1, k2⟩
                        dsimp only at ho ⊢
                        subst ho
                        refine ⟨k1, k2.congr fun p => ⟨fun hp => (hwr p).mpr ⟨⟨a, hcpi⟩, .inr ⟨c', v, x, e1, hx, by rw [hW, el]; exact hp⟩⟩, fun hp => ?_⟩⟩
                        rcases ((hwr p).mp hp).2 with ⟨⟨x, h⟩, -⟩ | ⟨c₃, v₃, x₃, h, h3, h'⟩
                        · rw [e1] at h; cases h
                        · rw [e1] at h; cases h; rw [hx] at h3; cases h3; rw [hW, el] at h'; exact h'
                  · simp only [h0, ↓reduceIte] at ho ⊢
                    exact fail _ ho.symm
                · have f : ∀ z, Ended.of (.halt e z) = .failed z.cu := fun z => by cases e <;> first | exact absurd rfl he | rfl
                  rw [f] at ho ⊢
                  simp only [Runtime.settle, gc] at ho ⊢
                  exact fail _ ho.symm
          | _ => exact fun h => h.elim
    exact key _ rfl

/-- **A run with all of its calls depends on what it read**, in its own memory and through the programs that it called. -/
theorem run_reads_inner {P : γ → VerifiedProgram} {R : CallView γ} {E : γ → γ → Prop} {K K' : Runtime γ} (hK : RuntimeLike R P E K K') (d : Nat) {c e : γ} (he : E c e) (n : Nat) {s t : VmState} (ha : RunReads.Alike s t)
    (hr : ∀ p, runReads (P c) (viewOf P K R d c) (cpi P K d c) n s p → byteAt s.mem p = byteAt t.mem p) :
    Goes (runWrites (P c) (viewOf P K R d c) (cpi P K d c) n s) s.mem t.mem (runFuel (P c) (cpi P K d c) n s) (runFuel (P c) (cpi P K' d e) n t) :=
  run_reads (inner_like hK d he) n ha hr

/-! ## Runtimes that keep the promise -/

def CallView.all : CallView γ where
  base _ _ := .all
  ask _ _ _ _ := True
  put _ _ _ _ := True
  src _ _ _ _ _ := True
  back _ _ _ _ := True
  wr _ _ _ _ _ _ _ := True

/-- Every runtime does, against itself, if its part of a call counts as reading the whole caller. What a called program does not read of its own accounts is lost then. -/
theorem coarse_runtime (P : γ → VerifiedProgram) (K : Runtime γ) : RuntimeLike .all P Eq K K where
  program h := by rw [h]
  calls _ := rfl
  base _ _ _ h := by subst h; exact coarse_like _
  ask h s t he ha hr := by
    subst he
    have e : t = s := by rw [ha.rest, ← mem_ext ha.layout fun p => hr p trivial]; rfl
    subst e
    cases K.ask _ h t with
    | refuse a => rfl
    | answer x => exact ⟨rfl, SameLayout.refl _, fun _ _ => rfl, fun _ h => (h trivial).elim⟩
    | run c' v => exact ⟨rfl, ⟨rfl, SameLayout.refl _⟩, fun _ _ => rfl⟩
  back h s t c₁ c₂ v w x y W he ha h1 h2 _ hy hf hr := by
    subst he
    have e : t = s := by rw [ha.rest, ← mem_ext ha.layout fun p => hr p trivial]; rfl
    subst e
    rw [h1] at h2; cases h2
    have e : y = x := by
      rw [hy, ← mem_ext hf.layout fun p => ?_]; · rfl
      by_cases hp : W p
      · exact hf.stored p hp
      · obtain ⟨a, b⟩ := hf.kept p hp; rw [a, b]
    subst e
    cases K.back _ h t c₁ (.of y) with
    | none => trivial
    | some a => exact ⟨rfl, SameLayout.refl _, fun _ _ => rfl, fun _ h => (h trivial).elim⟩

/-! A small runtime with marks as fine as the called program's reads. The program that is called works on a copy of the caller's memory, and the input that it leaves goes back to the caller. What the
runtime knows of an invocation is that memory, contents and all, so the invocations of the two runs differ wherever the memories do. -/

namespace Passing

def start (vm : VmState) : VmState := { regs := #[0, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, 0], pc := 0, cu := vm.cu, frames := #[], mem := vm.mem }

def runtime : Runtime GuestMem where
  calls h := h == 1
  ask _ _ vm := .run vm.mem (start vm)
  back _ _ vm _ l := some { vm with cu := l.cu, mem := { vm.mem with input := { vm.mem.input with data := l.input } } }
  base _ _ := defaultSyscallHandler

/-- The runtime itself reads nothing. A byte of the called program's memory is the caller's at the same place, and what it stores in its input comes back there. -/
def view : CallView GuestMem where
  base _ _ := ⟨fun _ _ _ => False, fun _ _ _ => False⟩
  ask _ _ _ _ := False
  put _ _ _ _ := False
  src _ _ _ p' p := p = p'
  back _ _ _ _ := False
  wr _ _ _ _ _ W p := W p ∧ ∃ o, p = .flat .input o

theorem like (prog : VerifiedProgram) : RuntimeLike view (fun _ => prog) SameLayout runtime runtime where
  program _ := rfl
  calls _ := rfl
  base _ _ _ _ h s t ha _ := ⟨rfl, ha.rest, ha.layout, fun _ h => h.elim, fun _ _ => ⟨rfl, rfl⟩⟩
  ask h s t _ ha _ := ⟨ha.layout, ⟨by rw [ha.rest]; rfl, ha.layout⟩, fun p' hp => hp p' rfl⟩
  back h s t c₁ c₂ v w x y W _ ha h1 h2 _ hy hf _ := by
    cases h1; cases h2
    have hc : y.cu = x.cu := by rw [hy]; rfl
    have hi := hf.layout.flat .input
    have hs := ha.layout.flat .input
    refine ⟨?_, ⟨fun r => ?_, ha.layout.ext⟩, ?_, ?_⟩
    · show ({ t with cu := y.cu, mem := _ } : VmState) = _
      rw [hc, ha.rest]; rfl
    · cases r
      · exact ha.layout.flat .stack
      · exact ⟨hs.vaddr, hi.size, hs.writable⟩
      · exact ha.layout.flat .heap
      · exact ha.layout.flat .rodata
    · rintro p ⟨hp, o, rfl⟩
      exact hf.stored _ hp
    · intro p hp
      cases p with
      | ext i o => exact ⟨rfl, rfl⟩
      | flat r o =>
        cases r
        · exact ⟨rfl, rfl⟩
        · exact hf.kept (.flat .input o) fun h => hp ⟨h, o, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩

end Passing

#trjitt_verify_axioms Passing.like
#trjitt_verify_axioms coarse_runtime
#trjitt_verify_axioms run_reads_inner

end Trjitt.RunReads
