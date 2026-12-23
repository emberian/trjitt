import Trjitt.Backend.X64WindowCache
import Trjitt.Ir.LowerPair
import Trjitt.Ir.PassBase

/-!
# Compiling a program with its memory operations written out

`lowerSpec`: a host that simulates `q` simulates `p`, when `q` is `p` with frame, window and paired accesses written out (`Lowered`). Nothing here
depends on the host.
-/

namespace Trjitt.Backend.LowerSim

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.X64ColdMacro

variable {MState : Type} {M : HostMachine MState} {q p : PackedIrProg} {sys : SyscallHandler}

theorem NoWin.valid {st : PackedIrState} (h : NoWin st) : PackedIrStateValid st :=
  ⟨fun _ e => (by rw [h.1] at e; cases e), fun _ e => (by rw [h.2] at e; cases e)⟩

theorem path_eq {S : PackedSemantics} {st st' : PackedIrState} (h : PackedUnitPath S p sys (fun _ => true) st st') : st' = st := by
  induction h with
  | refl => rfl
  | snoc _ h => cases h

/-- What a run of `p` keeps: no window is cached, control stands at operations, the registers are there, and raw text runs only if there is an
    indirect call. -/
structure Good (p : PackedIrProg) (st : PackedIrState) : Prop where
  win  : NoWin st
  path : OnPath p st
  regs : RegsWf st.vm
  raw  : MayRunRaw p st

theorem step_regs (hsys : SyscallPcWf sys) {st : PackedIrState} (h : RegsWf st.vm) : Goes (fun t => RegsWf t.vm) (stepPackedIr p sys st) := by
  have op : ∀ (o : IrOpView) (st : PackedIrState) (c : Bool), RegsWf st.vm → Goes (fun t => RegsWf t.vm) (stepOpView p sys o st c) := fun o st c h => by
    cases e : stepOpView p sys o st c with
    | cont t => exact (stepOpView_preserves_regsWf p sys hsys o c h).1 e
    | contSpan d t sv => exact (stepOpView_preserves_regsWf p sys hsys o c h).2 d sv e
    | _ => trivial
  unfold stepPackedIr
  repeat' split
  all_goals first
    | exact trivial
    | exact op _ _ _ h

theorem good_entry (F : Reach.HeadsWf p) {vm : VmState} (he : EntryState p vm) : Good p { vm := vm } :=
  ⟨⟨rfl, rfl⟩, onPath_entry F he, he.regsWf, fun h => by cases h⟩

theorem good_step (h : TargetIrWf p) (F : Reach.HeadsWf p) (hp : Windowless p) (hsys : SyscallPcWf sys) {st : PackedIrState} (G : Good p st) :
    Goes (Good p) (stepPackedIr p sys st) := by
  have h1 := step_empty sys hp G.win
  have h2 := step_onPath h F hsys G.regs G.raw G.path
  obtain ⟨h3, h4⟩ := stepPackedIr_raw (sys := sys) G.raw
  have h5 := step_regs (p := p) hsys G.regs
  revert h1 h2 h3 h4 h5
  cases stepPackedIr p sys st with
  | cont st' => exact fun h1 h2 h3 _ h5 => ⟨h1, h2, h5, h3 _ rfl⟩
  | contSpan d st' sh => exact fun h1 h2 _ h4 h5 => ⟨h1, h2, h5, h4 _ _ _ rfl⟩
  | _ => exact fun _ _ _ _ _ => trivial

/-- What a host does over a step of `p`, with `S` a simulation of `q`. -/
theorem lower_step (h : Lowered q p) (wf : TargetIrWf p) (F : Reach.HeadsWf p) (hp : Windowless p) (hsys : SyscallPcWf sys)
    (S : PackedSegmentSimSpec M packedSemantics q sys) (hu : ∀ pc, S.endsUnit pc = true) {st : PackedIrState} {m : MState}
    (hS : S.entryRel st m) (G : Good p st) :
    match stepPackedIr p sys st with
    | .cont st' | .contSpan _ st' _ => ∃ k m', StepN M k m m' ∧ S.entryRel st' m' ∧ Good p st'
    | .halt c vm | .haltSpan _ c vm _ => ∃ k m', 1 ≤ k ∧ StepN M k m m' ∧ S.haltRel c vm m' := by
  have hw := G.win
  have one : ∀ {st : PackedIrState} {m : MState}, S.entryRel st m → NoWin st →
      match stepPackedIr q sys st with
      | .cont st' | .contSpan _ st' _ => ∃ k m', StepN M k m m' ∧ S.entryRel st' m'
      | .halt c vm | .haltSpan _ c vm _ => ∃ k m', 1 ≤ k ∧ StepN M k m m' ∧ S.haltRel c vm m' := fun {st m} hS hw => by
    cases e : stepPackedIr q sys st with
    | cont st' => exact S.unit_cont st m st st' hS (NoWin.valid hw) (.refl _) (hu _) e
    | contSpan d st' sh => exact S.unit_span st m st st' d sh hS (NoWin.valid hw) (.refl _) e
    | halt c vm => exact S.unit_halt st m st c vm hS (NoWin.valid hw) (.refl _) e
    | haltSpan d c vm sh => exact S.unit_haltSpan st m st d c vm sh hS (NoWin.valid hw) (.refl _) e
  have empty := good_step wf F hp hsys G
  rcases step_lowered h wf.noGaps F sys hw G.path with e | ⟨st1, e1, w1, h2⟩
  · have := one hS hw
    rw [e] at this
    revert this empty
    cases stepPackedIr p sys st with
    | cont st' | contSpan d st' sh => exact fun empty ⟨k, m', a, b⟩ => ⟨k, m', a, b, empty⟩
    | halt c vm | haltSpan d c vm sh => exact fun _ x => x
  · have A := one hS hw
    rw [e1] at A
    obtain ⟨k1, m1, r1, s1⟩ := A
    have B := one s1 w1
    rcases h2 with ⟨st2, sh, e2, e⟩ | ⟨c, vm, e2, e | ⟨d, sh, e⟩⟩
    · rw [e2] at B
      rw [e] at empty ⊢
      obtain ⟨k2, m2, r2, s2⟩ := B
      exact ⟨_, m2, r1.trans r2, s2, empty⟩
    all_goals
      rw [e2] at B
      rw [e]
      obtain ⟨k2, m2, l2, r2, s2⟩ := B
      exact ⟨_, m2, by omega, r1.trans r2, s2⟩

/-- **A simulation of the lowered program simulates the original.** -/
def lowerSpec (h : Lowered q p) (wf : TargetIrWf p) (F : Reach.HeadsWf p) (hp : Windowless p) (hsys : SyscallPcWf sys)
    (S : PackedSegmentSimSpec M packedSemantics q sys) (hu : ∀ pc, S.endsUnit pc = true) : PackedSegmentSimSpec M packedSemantics p sys where
  endsUnit := fun _ => true
  entryRel := fun st m => S.entryRel st m ∧ Good p st
  haltRel := S.haltRel
  step_valid := fun hv => stepPackedIr_preserves_valid p sys hv
  unit_cont := fun st0 m st st' hS _ hp' _ hs => by
    cases path_eq hp'
    have := lower_step h wf F hp hsys S hu hS.1 hS.2
    rw [show stepPackedIr p sys st0 = _ from hs] at this; exact this
  unit_span := fun st0 m st st' d sh hS _ hp' hs => by
    cases path_eq hp'
    have := lower_step h wf F hp hsys S hu hS.1 hS.2
    rw [show stepPackedIr p sys st0 = _ from hs] at this; exact this
  unit_halt := fun st0 m st c vm hS _ hp' hs => by
    cases path_eq hp'
    have := lower_step h wf F hp hsys S hu hS.1 hS.2
    rw [show stepPackedIr p sys st0 = _ from hs] at this; exact this
  unit_haltSpan := fun st0 m st d c vm sh hS _ hp' hs => by
    cases path_eq hp'
    have := lower_step h wf F hp hsys S hu hS.1 hS.2
    rw [show stepPackedIr p sys st0 = _ from hs] at this; exact this

#trjitt_verify_axioms lowerSpec

end Trjitt.Backend.LowerSim
