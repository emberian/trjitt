-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.NativeChargeHeads
import Trjitt.Tactics.OpenPrivate

/-!
# Prefixes of native executions

The simulation can run a whole block while the guest takes its first
step. Retain the native segment, including empty segments, that matched
each packed instruction. Count the extra ticks of a span on the guest
side. This distinguishes a cut in the simulation from an instruction
address at which the native register can be read directly.
-/
set_option autoImplicit false

namespace Trjitt.Backend.NativeCharge

open Trjitt.Sbpf Trjitt.Ir Trjitt.Ir.SkewMeter Trjitt.SkewSpan
open TargetCfgSim X64BlockRun
variable {ir : PackedIrProg} {sys : SyscallHandler} {p : MachPlan}
  {vm : VmState} {st t : PackedIrState} {k : Nat}

open_private Trjitt.Ir.SkewMeter.packedRunState_to_coldIter from Trjitt.Ir.SkewMeter

theorem span (d : Nat) (sv : Nat → VmState)
    (h : stepPackedIr ir sys st = .contSpan d t sv) :
    iter (packedColdStep ir sys) (d+1) (.running st) = some (.running t) := by
  have drain : ∀ (n j : Nat), iter (packedColdStep ir sys) (n+1)
      (.inContSpan n j t sv) = some (.running t) := by
    intro n
    induction n with
    | zero => intro j; rfl
    | succ n ih => intro j; exact ih (j+1)
  cases d with
  | zero => simp [iter, packedColdStep, h]
  | succ n =>
    rw [iter, packedColdStep, h]
    exact drain n 1

theorem ticks (path : GPath ir sys k st t) :
    iter (packedColdStep ir sys) k (.running st) = some (.running t) := by
  induction path with
  | refl => rfl
  | @step c n u v w took _ ih =>
    have one : iter (packedColdStep ir sys) c (.running u) = some (.running v) := by
      rcases took with ⟨h, rfl⟩ | ⟨sv, h, lt⟩
      · simp [iter, packedColdStep, h]
      · have a := span _ sv h
        rwa [show c - 1 + 1 = c by omega] at a
    rw [Nat.add_comm, iter_add, one]
    exact ih

variable {M : Type} {machine : HostMachine M}

inductive Paired (S : PackedSegmentSimSpec machine packedSemantics ir sys) (vm : VmState) (m : M) :
    Nat → PackedIrState → M → Prop
  | start (h : S.entryRel {vm := vm} m) : Paired S vm m 0 {vm := vm} m
  | next {n c j u v a b} (prev : Paired S vm m n u a) (step : Took ir sys c u v)
      (native : StepN machine j a b) (rel : S.entryRel v b) :
      Paired S vm m (n+c) v b

variable {S : PackedSegmentSimSpec machine packedSemantics ir sys} {m u : M}

theorem Paired.run (p : Paired S vm m k st u) :
    GPath ir sys k {vm := vm} st ∧ (∃ j, StepN machine j m u) ∧ S.entryRel st u := by
  induction p with
  | start h => exact ⟨.refl _, ⟨0, .zero _⟩, h⟩
  | @next n c j a b x y _ step native rel ih =>
    obtain ⟨g, ⟨_, r⟩, -⟩ := ih
    exact ⟨by rw [Nat.add_comm]; simpa only [Nat.zero_add] using g.trans (.step step (.refl _)),
      ⟨_, r.trans native⟩, rel⟩

private theorem follow (every : ∀ pc, S.endsUnit pc = true)
    {n : Nat} (path : GPath ir sys n st t) (prev : Paired S vm m k st u)
    (valid : PackedIrStateValid st) : ∃ v, Paired S vm m (k+n) t v := by
  induction path generalizing k u with
  | refl => exact ⟨u, prev⟩
  | @step c n x y z took path ih =>
    have h : ∃ j v, StepN machine j u v ∧ S.entryRel y v ∧ PackedIrStateValid y := by
      rcases took with ⟨h, -⟩ | ⟨sv, h, -⟩
      · obtain ⟨j, v, r, e⟩ := S.unit_cont _ _ _ _ prev.run.2.2 valid (.refl _) (every _) h
        exact ⟨j, v, r, e, (S.step_valid valid).1 h⟩
      · obtain ⟨j, v, r, e⟩ := S.unit_span _ _ _ _ _ _ prev.run.2.2 valid (.refl _) h
        exact ⟨j, v, r, e, ((S.step_valid valid).2.1 _ sv h).1⟩
    obtain ⟨j, v, r, e, hv⟩ := h
    rw [show k + (n + c) = k + c + n by omega]
    exact ih (.next prev took r e) hv

/-- A native state for the prefix ending at `st`, on the loaded image, and the
run from it: whatever the guest goes on to return, this same host state returns
too, and the meter it reports accounts for every unit since the ABI entry. The
register at a system call is `X86.reaches_syscall` and `A64.hand`. -/
def PrefixResult {A : Type} (vt : VerifiedTarget A M packedSemantics) (q : A)
    (wf : TargetIrWf ir) (canon : CanonicalPlanWf packedSemantics ir p)
    (fit : vt.codeFits q (vt.compile q ir p)) (hw : TargetSyscallWf sys)
    (host : vt.Host q (vt.compile q ir p) ir.version ir.cfg sys)
    (vm : VmState) (m : M) (k : Nat) (st : PackedIrState) (callee : Nat → Bool) : Prop :=
    ∃ u, Paired (vt.compile_sim q ir p sys host wf canon hw fit) vm m k st u ∧
      vt.codeLoaded q u (vt.compile q ir p) ∧
      ∀ fuel code v, packedSemantics.runState ir sys fuel st = .halt code v →
        (code ≠ .outOfCompute ∨ v.cu ≤ 0) →
        ∃ j t, 1 ≤ j ∧ StepN (vt.hostMachine host) j u t ∧
          vt.adequacy.atCleanReturn q t ∧ vt.adequacy.readRemCu q t = v.cu ∧
          ∃ d, 1 ≤ d ∧ d ≤ fuel + 1 ∧
            iter (packedColdStep ir sys) (k+d) (.running {vm := vm}) = some (.halted code v) ∧
            Accounts ir p.blocks (checkedMeter ir p.blocks callee) sys vm (k+d)
              (.halted code v) (vt.adequacy.readRemCu q t).toInt 0

/-- A cut at any packed instruction, including the very first. A continuation
from it uses the same host state and the same loaded image. -/
theorem prefix_run {A : Type} (vt : VerifiedTarget A M packedSemantics) (q : A)
    (wf : TargetIrWf ir) (canon : CanonicalPlanWf packedSemantics ir p)
    (fit : vt.codeFits q (vt.compile q ir p)) (hw : TargetSyscallWf sys)
    (host : vt.Host q (vt.compile q ir p) ir.version ir.cfg sys)
    (every : ∀ pc, (vt.compile_sim q ir p sys host wf canon hw fit).endsUnit pc = true)
    (he : EntryState ir vm) (entry : vt.adequacy.abiEntryRel host vm m)
    (path : GPath ir sys k {vm := vm} st) (callee : Nat → Bool) :
    PrefixResult vt q wf canon fit hw host vm m k st callee := by
  let sim := vt.compile_sim q ir p sys host wf canon hw fit
  have h := vt.adequacy.sim_accepts_abi_entry q ir p sys host wf canon hw fit vm m he entry
  obtain ⟨u, paired⟩ := follow every path (.start h) (packedIrStateValid_init vm)
  rw [Nat.zero_add] at paired
  have e := paired.run.2.2
  refine ⟨u, paired, vt.adequacy.entry_loads_code q ir p sys host wf canon hw fit _ _ e,
    ?_⟩
  intro fuel code v done real
  have valid : PackedIrStateValid st := by
    suffices ∀ {k : Nat} {x y : PackedIrState}, GPath ir sys k x y →
        PackedIrStateValid x → PackedIrStateValid y from this path (packedIrStateValid_init vm)
    intro k x y g
    induction g with
    | refl => exact id
    | step t _ ih =>
      intro hv
      rcases t with ⟨h, -⟩ | ⟨sv, h, -⟩
      · exact ih ((sim.step_valid hv).1 h)
      · exact ih ((sim.step_valid hv).2.1 _ sv h).1
  rcases packedSegmentSim_whole_run_state sim fuel st u e valid done with
    ⟨j, t, pos, r, halt⟩ | ⟨hc, bad⟩
  · have a := vt.adequacy.sim_observes_halt q ir p sys host wf canon hw fit code v t halt
    have read := a.2.2.2.1
    obtain ⟨d, hd, lim, tail⟩ := packedRunState_to_coldIter ir sys fuel st code v valid done
      (fun h => h.2 (real.resolve_left (fun ne => ne h.1)))
    have full : iter (packedColdStep ir sys) (k+d) (.running {vm := vm}) = some (.halted code v) := by
      rw [iter_add, ticks path]
      exact tail
    exact ⟨j, t, pos, r, a.1, read, d, hd, lim, full,
      accounts (canonicalPlan_checkedMeter_ok callee wf canon) full (by rw [read, Int.add_zero]; rfl)⟩
  · exact False.elim (bad (real.resolve_left (fun ne => ne hc)))

#trjitt_verify_axioms prefix_run


theorem X86.prefix_run (q : X64AdequacyBundle.Site)
    (wf : TargetIrWf ir) (canon : CanonicalPlanWf packedSemantics ir p)
    (fit : X64Safe.target.codeFits q (X64Safe.target.compile q ir p)) (hw : TargetSyscallWf sys)
    (host : X64Safe.target.Host q (X64Safe.target.compile q ir p) ir.version ir.cfg sys)
    (he : EntryState ir vm) {m : X64AdequacyBundle.HostedState}
    (entry : X64Safe.target.adequacy.abiEntryRel host vm m) (path : GPath ir sys k {vm := vm} st) :
    PrefixResult X64Safe.target q wf canon fit hw host vm m k st
      (X64DriverTotal.drvHasPro ir (X64DriverTotal.drvInp p)) :=
  NativeCharge.prefix_run X64Safe.target q wf canon fit hw host
    ((X64Safe.safeImage #[] wf canon fit).units q host hw) he entry path _

theorem A64.prefix_run (q : Arm64AdequacyBundle.Arm64Site)
    (wf : TargetIrWf ir) (canon : CanonicalPlanWf packedSemantics ir p)
    (fit : Arm64Safe.target.codeFits q (Arm64Safe.target.compile q ir p)) (hw : TargetSyscallWf sys)
    (host : Arm64Safe.target.Host q (Arm64Safe.target.compile q ir p) ir.version ir.cfg sys)
    (he : EntryState ir vm) {m : Arm64AdequacyBundle.ArmHostedState}
    (entry : Arm64Safe.target.adequacy.abiEntryRel host vm m) (path : GPath ir sys k {vm := vm} st) :
    PrefixResult Arm64Safe.target q wf canon fit hw host vm m k st (Arm64Meter.callee ir) :=
  NativeCharge.prefix_run Arm64Safe.target q wf canon fit hw host
    ((Arm64Safe.adequateIn q #[] wf canon fit).units q host hw) he entry path _

#trjitt_verify_axioms X86.prefix_run
#trjitt_verify_axioms A64.prefix_run

end Trjitt.Backend.NativeCharge
