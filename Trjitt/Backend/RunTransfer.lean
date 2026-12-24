import Trjitt.Backend.TargetCfgSim
import Trjitt.Backend.PlainProg
import Trjitt.Ir.PassBase

/-!
# A simulation of one program, used for another that runs alike

`transfer`: if `p` ends every run as `b` does, for every fuel, then a host that simulates `b` simulates `p`. The host waits where the caller
entered it while `p` runs, and makes the whole run of `b` once `p` halts. `b` has to be `Flat`: one guest step at a time, each of which moves
the pc or the meter. That tells a halt of `b` from fuel that ran out. Programs the optimizer has not touched are (`flat_of_plain`).

Nothing here depends on the host.
-/

namespace Trjitt.Backend.RunTransfer

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.X64PlannerCover

set_option autoImplicit false

/-! ## 1. Flat programs -/

/-- The guest halts, or goes one step on and moves the pc or the meter. -/
def Moves (st : PackedIrState) : PackedStepOutcome → Prop
  | .cont st' => RegsWf st'.vm ∧ (st'.vm.cu ≠ st.vm.cu ∨ st'.vm.pc ≠ st.vm.pc)
  | .halt _ _ => True
  | _ => False

/-- One step at a time, and each step moves the pc or the meter. -/
def Flat (b : PackedIrProg) (sys : SyscallHandler) : Prop := ∀ st, RegsWf st.vm → Moves st (stepPackedIr b sys st)

theorem cu_moves (c : Int64) : c - 1 ≠ c := fun h => by
  have h := congrArg Int64.toBitVec h
  change c.toBitVec - 1#64 = c.toBitVec at h
  bv_omega

/-- A step of one instruction. -/
theorem insn_flat {b : PackedIrProg} {sys : SyscallHandler} (hsys : SyscallPcWf sys) (i : Insn) (st : PackedIrState) (c : Bool) (hr : RegsWf st.vm) :
    Moves st (stepOpView b sys (.ofInsn i) st c) := by
  have keep := fun st' => stepOpView_preserves_regsWf b sys hsys (.ofInsn i) (st := st) (st' := st') c hr
  cases h : stepOpView b sys (.ofInsn i) st c with
  | halt => trivial
  | cont st' =>
    refine ⟨(keep st').1 h, ?_⟩
    cases i <;> simp only [IrOpView.ofInsn, stepOpView] at h <;> (repeat' split at h) <;> first
      | (cases h; done)
      | (cases h; exact .inl (cu_moves _))
      | skip
    -- a syscall leaves the pc where the step has put it
    rename_i vm' hs
    cases h
    have := (hsys _ { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } vm' hr hs).2.1
    exact .inr (by show vm'.pc ≠ _; rw [this]; show st.vm.pc + 1 ≠ st.vm.pc; omega)
  | contSpan => cases i <;> simp only [IrOpView.ofInsn, stepOpView] at h <;> (repeat' split at h) <;> cases h
  | haltSpan => cases i <;> simp only [IrOpView.ofInsn, stepOpView] at h <;> (repeat' split at h) <;> cases h

/-- **A program the optimizer has not touched is flat.** -/
theorem flat_of_plain {b : PackedIrProg} (P : Plain b) (wf : PackedIrWf b) {sys : SyscallHandler} (hsys : SyscallPcWf sys) : Flat b sys := fun st hr => by
  unfold stepPackedIr
  split
  · trivial
  split
  · trivial
  split
  · split
    · trivial
    · split
      · exact insn_flat hsys _ st true hr
      · trivial
  · rcases P.slot wf st.vm.pc with e | ⟨i, e⟩ <;> rw [e]
    · trivial
    · exact insn_flat hsys i { st with coldMidBlock := false } false hr

/-! ## 2. The host follows a flat program -/

variable {MState : Type} {M : HostMachine MState} {p b : PackedIrProg} {sys : SyscallHandler}

theorem run_succ (q : PackedIrProg) (n : Nat) (st : PackedIrState) : packedSemantics.runState q sys (n + 1) st =
    match stepPackedIr q sys st with
    | .halt c vm' => .halt c vm'
    | .cont st' => packedSemantics.runState q sys n st'
    | .contSpan extra st' sv => if extra ≤ n then packedSemantics.runState q sys (n - extra) st' else .halt .outOfCompute (sv (n + 1))
    | .haltSpan extra c vm' sv => if extra ≤ n then .halt c vm' else .halt .outOfCompute (sv (n + 1)) := by
  rw [PackedSemantics.runState]; rfl

theorem run_zero (q : PackedIrProg) (st : PackedIrState) : packedSemantics.runState q sys 0 st = .halt .outOfCompute st.vm := by
  rw [PackedSemantics.runState]

/-- After `N` guest steps the host has followed to the halt, or stands where the guest still runs. -/
theorem follow (S : PackedSegmentSimSpec M packedSemantics b sys) (F : Flat b sys) : ∀ (N : Nat) (st0 st : PackedIrState) (m : MState), S.entryRel st0 m →
    PackedIrStateValid st0 → PackedUnitPath packedSemantics b sys S.endsUnit st0 st → RegsWf st.vm →
    (∃ code vm, (∃ k m', 1 ≤ k ∧ StepN M k m m' ∧ S.haltRel code vm m') ∧ ∀ K, N ≤ K → packedSemantics.runState b sys K st = .halt code vm) ∨
    ∃ k m1 s0 st', StepN M k m m1 ∧ S.entryRel s0 m1 ∧ PackedIrStateValid s0 ∧ PackedUnitPath packedSemantics b sys S.endsUnit s0 st' ∧ RegsWf st'.vm ∧
      ∀ K, packedSemantics.runState b sys (N + K) st = packedSemantics.runState b sys K st'
  | 0, st0, st, m, hS, hv, hp, hr => .inr ⟨0, m, st0, st, .zero _, hS, hv, hp, hr, fun K => by rw [Nat.zero_add]⟩
  | N + 1, st0, st, m, hS, hv, hp, hr => by
    have f := F st hr
    cases h : stepPackedIr b sys st with
    | halt c vm =>
      refine .inl ⟨c, vm, S.unit_halt st0 m st c vm hS hv hp h, fun K hK => ?_⟩
      obtain ⟨K, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
      rw [run_succ, h]
    | cont st' =>
      rw [h] at f
      have go : ∃ k m1 s0, StepN M k m m1 ∧ S.entryRel s0 m1 ∧ PackedIrStateValid s0 ∧ PackedUnitPath packedSemantics b sys S.endsUnit s0 st' := by
        cases he : S.endsUnit st.vm.pc with
        | true =>
          obtain ⟨k, m1, a, c⟩ := S.unit_cont st0 m st st' hS hv hp he h
          exact ⟨k, m1, st', a, c, (S.step_valid (hp.valid S hv)).1 h, .refl _⟩
        | false => exact ⟨0, m, st0, .zero _, hS, hv, hp.snoc he h⟩
      obtain ⟨k, m1, s0, r1, h1, h2, h3⟩ := go
      have next : ∀ K, packedSemantics.runState b sys (K + 1) st = packedSemantics.runState b sys K st' := fun K => by rw [run_succ, h]
      rcases follow S F N s0 st' m1 h1 h2 h3 f.1 with ⟨c, vm, ⟨j, m2, a1, a2, a3⟩, hK⟩ | ⟨j, m2, s1, st2, a1, a2, a3, a4, a5, a6⟩
      · refine .inl ⟨c, vm, ⟨k + j, m2, by omega, r1.trans a2, a3⟩, fun K hN => ?_⟩
        obtain ⟨K, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
        rw [next]; exact hK K (by omega)
      · refine .inr ⟨k + j, m2, s1, st2, r1.trans a1, a2, a3, a4, a5, fun K => ?_⟩
        rw [show N + 1 + K = (N + K) + 1 by omega, next]; exact a6 K
    | contSpan | haltSpan => rw [h] at f; exact f.elim

/-! ## 3. The transfer -/

/-- `p` ends every run as `b` does, whatever the fuel. -/
def RunsAs (p b : PackedIrProg) (sys : SyscallHandler) : Prop := ∀ (fuel : Nat) (vm : VmState), EntryState b vm →
  OutcomeObsEq (packedSemantics.runFuel p sys fuel vm) (packedSemantics.runFuel b sys fuel vm)

/-- The host stands at the entry, and `p` has come from there to `st`. -/
def Waits (S : PackedSegmentSimSpec M packedSemantics b sys) (p : PackedIrProg) (st : PackedIrState) (m : MState) : Prop :=
  ∃ vm n, EntryState b vm ∧ S.entryRel { vm := vm } m ∧ ∀ K, packedSemantics.runState p sys (n + K) { vm := vm } = packedSemantics.runState p sys K st

/-- The host shows the halt of `b` that corresponds to this one: `p` and `b` were entered alike and ran on the same fuel. -/
def Shows (S : PackedSegmentSimSpec M packedSemantics b sys) (p : PackedIrProg) (code : ExitCode) (vm : VmState) (m : MState) : Prop :=
  ∃ w, S.haltRel code w m ∧ OutcomeObsEq (.halt code vm) (.halt code w) ∧ ∃ fuel vm0, EntryState b vm0 ∧
    packedSemantics.runFuel p sys fuel vm0 = .halt code vm ∧ packedSemantics.runFuel b sys fuel vm0 = .halt code w

/-- **When `p` halts, the host runs `b` to the same end.** -/
theorem waits_halt (S : PackedSegmentSimSpec M packedSemantics b sys) (F : Flat b sys) (E : RunsAs p b sys) {st : PackedIrState} {m : MState}
    (h : Waits S p st m) {d : Nat} {code : ExitCode} {vm : VmState} (hh : ∀ K, packedSemantics.runState p sys (d + 1 + K) st = .halt code vm) :
    ∃ k m', 1 ≤ k ∧ StepN M k m m' ∧ Shows S p code vm m' := by
  obtain ⟨vm0, n, e, hS, hr⟩ := h
  have same : ∀ K, OutcomeObsEq (.halt code vm) (packedSemantics.runState b sys (n + (d + 1) + K) { vm := vm0 }) := fun K => by
    have := E (n + (d + 1 + K)) vm0 e
    unfold PackedSemantics.runFuel at this
    rw [hr, hh, ← Nat.add_assoc] at this
    exact this
  rcases follow S F (n + (d + 1)) _ _ m hS (packedIrStateValid_init vm0) (.refl _) e.regsWf with ⟨c, w, ⟨k, m', a1, a2, a3⟩, hK⟩ | ⟨k, m1, s0, st', a1, a2, a3, a4, a5, a6⟩
  · have o := same 0
    rw [hK _ (Nat.le_add_right _ _)] at o
    obtain rfl := o.1
    refine ⟨k, m', a1, a2, w, a3, o, n + (d + 1), vm0, e, ?_, hK _ (Nat.le_refl _)⟩
    exact (hr (d + 1)).trans (hh 0)
  · -- the guest of `b` still runs, but nothing changes any more
    have o0 := same 0
    have o1 := same 1
    rw [a6, run_zero] at o0
    rw [a6, run_succ] at o1
    have f := F st' a5
    cases hs : stepPackedIr b sys st' with
    | halt c w =>
      rw [hs] at o1
      obtain rfl := o1.1
      obtain ⟨j, m', b1, b2, b3⟩ := S.unit_halt s0 m1 st' code w a2 a3 a4 hs
      refine ⟨k + j, m', by omega, a1.trans b2, w, b3, o1, n + (d + 1) + 1, vm0, e, ?_, ?_⟩
      · rw [Nat.add_assoc]; exact (hr (d + 1 + 1)).trans (hh 1)
      · exact (a6 1).trans (by rw [run_succ, hs])
    | cont st2 =>
      rw [hs] at o1 f
      dsimp only at o1
      rw [run_zero] at o1
      rcases f.2 with h | h
      · exact absurd (o1.2.2.1.symm.trans o0.2.2.1) h
      · exact absurd (o1.2.1.symm.trans o0.2.1) h
    | contSpan | haltSpan => rw [hs] at f; exact f.elim

/-- **A simulation of `b` simulates `p`.** -/
def transfer (S : PackedSegmentSimSpec M packedSemantics b sys) (F : Flat b sys) (E : RunsAs p b sys) : PackedSegmentSimSpec M packedSemantics p sys where
  endsUnit := fun _ => true
  entryRel := Waits S p
  haltRel := Shows S p
  step_valid := fun hv => stepPackedIr_preserves_valid p sys hv
  unit_cont := fun st0 m st st' h _ hp _ hs => by
    cases path_end hp
    obtain ⟨vm, n, e, hS, hr⟩ := h
    refine ⟨0, m, .zero _, vm, n + 1, e, hS, fun K => ?_⟩
    rw [show n + 1 + K = n + (K + 1) by omega, hr, run_succ, show stepPackedIr p sys st0 = _ from hs]
  unit_span := fun st0 m st st' d sh h _ hp hs => by
    cases path_end hp
    obtain ⟨vm, n, e, hS, hr⟩ := h
    refine ⟨0, m, .zero _, vm, n + (d + 1), e, hS, fun K => ?_⟩
    rw [show n + (d + 1) + K = n + (d + K + 1) by omega, hr, run_succ, show stepPackedIr p sys st0 = _ from hs]
    dsimp only
    rw [ite_eq_left (Nat.le_add_right d K), Nat.add_sub_cancel_left]
  unit_halt := fun st0 m st code vm h _ hp hs => by
    cases path_end hp
    exact waits_halt S F E h (d := 0) fun K => by rw [Nat.add_comm (0 + 1), run_succ, show stepPackedIr p sys st0 = _ from hs]
  unit_haltSpan := fun st0 m st d code vm sh h _ hp hs => by
    cases path_end hp
    exact waits_halt S F E h (d := d) fun K => by
      rw [show d + 1 + K = d + K + 1 by omega, run_succ, show stepPackedIr p sys st0 = _ from hs]
      dsimp only
      rw [ite_eq_left (Nat.le_add_right d K)]
where
  path_end {st st' : PackedIrState} (h : PackedUnitPath packedSemantics p sys (fun _ => true) st st') : st = st' := by
    induction h with
    | refl => rfl
    | snoc _ h => cases h

#trjitt_verify_axioms flat_of_plain
#trjitt_verify_axioms waits_halt
#trjitt_verify_axioms transfer

end Trjitt.Backend.RunTransfer
