import Trjitt.Backend.TargetCfgSim

/-!
# Block traces against any host machine

A `CfgTrace` is the execution of one planned block on the fast path: a tree of guest steps,
each matched by host steps, that ends by handing control to the entry relation or the halt
relation. A `ColdTrace` is the same on the cold path. The fast path may fall to the cold path
(`deopt_cold`) and the cold path may rejoin the fast path inside a block (`resume_fast`).

`CfgSim` asks for a trace from every entry state: a fast one when the block is funded, a cold
one otherwise. It lowers to `MachPlanTargetSimSpec`, hence to the `PackedSegmentSimSpec` a
`VerifiedTarget` instance needs. The host machine, the boundary relation `B` that every fast
node carries, and the code-loading predicate are parameters.
-/

namespace Trjitt.Backend.CfgTraceSim

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Backend
open Trjitt.Backend.TargetCfgSim

variable {MState : Type}

mutual

/-- Cold-path execution from `(st, s)` up to the next entry or halt. Every halt takes at least
    one host step. -/
inductive ColdTrace (M : HostMachine MState) (B : MState → PackedIrState → Nat → Prop)
    (ir : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler)
    (entry : PackedIrState → MState → Prop) (halt : ExitCode → VmState → MState → Prop) :
    PackedIrState → MState → Prop where
  | step_cont {st st' : PackedIrState} {s t : MState} {k : Nat} :
      machPlanEndsUnit ir plan st.vm.pc = false →
      stepPackedIr ir sys st = .cont st' →
      StepN M k s t →
      ColdTrace M B ir plan sys entry halt st' t →
      ColdTrace M B ir plan sys entry halt st s
  | resume_fast {n : Nat} {st st' : PackedIrState} {s t : MState} {k : Nat} :
      machPlanEndsUnit ir plan st.vm.pc = false →
      stepPackedIr ir sys st = .cont st' →
      StepN M k s t →
      CfgTrace M B ir plan sys entry halt n st' t →
      ColdTrace M B ir plan sys entry halt st s
  | exit_cont {st st' : PackedIrState} {s t : MState} {k : Nat} :
      machPlanEndsUnit ir plan st.vm.pc = true →
      stepPackedIr ir sys st = .cont st' →
      StepN M k s t →
      entry st' t →
      ColdTrace M B ir plan sys entry halt st s
  | exit_span {st st' : PackedIrState} {s t : MState} {k d : Nat} {shortVm : Nat → VmState} :
      stepPackedIr ir sys st = .contSpan d st' shortVm →
      StepN M k s t →
      entry st' t →
      ColdTrace M B ir plan sys entry halt st s
  | exit_halt {st : PackedIrState} {s t : MState} {k : Nat} {code : ExitCode} {vm' : VmState} :
      stepPackedIr ir sys st = .halt code vm' →
      StepN M (k + 1) s t →
      halt code vm' t →
      ColdTrace M B ir plan sys entry halt st s
  | exit_haltSpan {st : PackedIrState} {s t : MState} {k d : Nat}
      {code : ExitCode} {vm' : VmState} {shortVm : Nat → VmState} :
      stepPackedIr ir sys st = .haltSpan d code vm' shortVm →
      StepN M (k + 1) s t →
      halt code vm' t →
      ColdTrace M B ir plan sys entry halt st s

/-- Fast-path execution inside a block from `(st, s)`, with `n` units of the block's
    pre-deducted debit still to consume, up to the next entry or halt. -/
inductive CfgTrace (M : HostMachine MState) (B : MState → PackedIrState → Nat → Prop)
    (ir : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler)
    (entry : PackedIrState → MState → Prop) (halt : ExitCode → VmState → MState → Prop) :
    Nat → PackedIrState → MState → Prop where
  | step_cont {n n' : Nat} {st st' : PackedIrState} {s t : MState} {k : Nat} :
      B s st n →
      machPlanEndsUnit ir plan st.vm.pc = false →
      stepPackedIr ir sys st = .cont st' →
      StepN M k s t →
      CfgTrace M B ir plan sys entry halt n' st' t →
      CfgTrace M B ir plan sys entry halt n st s
  | deopt_cold {n : Nat} {st st' : PackedIrState} {s t : MState} {k : Nat} :
      B s st n →
      machPlanEndsUnit ir plan st.vm.pc = false →
      stepPackedIr ir sys st = .cont st' →
      StepN M k s t →
      ColdTrace M B ir plan sys entry halt st' t →
      CfgTrace M B ir plan sys entry halt n st s
  | exit_cont {n : Nat} {st st' : PackedIrState} {s t : MState} {k : Nat} :
      B s st n →
      machPlanEndsUnit ir plan st.vm.pc = true →
      stepPackedIr ir sys st = .cont st' →
      StepN M k s t →
      entry st' t →
      CfgTrace M B ir plan sys entry halt n st s
  | exit_span {n : Nat} {st st' : PackedIrState} {s t : MState} {k d : Nat}
      {shortVm : Nat → VmState} :
      B s st n →
      stepPackedIr ir sys st = .contSpan d st' shortVm →
      StepN M k s t →
      entry st' t →
      CfgTrace M B ir plan sys entry halt n st s
  | exit_halt {n : Nat} {st : PackedIrState} {s t : MState} {k : Nat}
      {code : ExitCode} {vm' : VmState} :
      B s st n →
      stepPackedIr ir sys st = .halt code vm' →
      StepN M (k + 1) s t →
      halt code vm' t →
      CfgTrace M B ir plan sys entry halt n st s
  | exit_haltSpan {n : Nat} {st : PackedIrState} {s t : MState} {k d : Nat}
      {code : ExitCode} {vm' : VmState} {shortVm : Nat → VmState} :
      B s st n →
      stepPackedIr ir sys st = .haltSpan d code vm' shortVm →
      StepN M (k + 1) s t →
      halt code vm' t →
      CfgTrace M B ir plan sys entry halt n st s

end

/-- Every fast node stands on the boundary relation. -/
theorem CfgTrace.boundary {M : HostMachine MState} {B : MState → PackedIrState → Nat → Prop}
    {ir : PackedIrProg} {plan : MachPlan} {sys : SyscallHandler}
    {entry : PackedIrState → MState → Prop} {halt : ExitCode → VmState → MState → Prop}
    {n : Nat} {st : PackedIrState} {s : MState}
    (h : CfgTrace M B ir plan sys entry halt n st s) : B s st n := by
  cases h with
  | step_cont hb _ _ _ _ => exact hb
  | deopt_cold hb _ _ _ _ => exact hb
  | exit_cont hb _ _ _ _ => exact hb
  | exit_span hb _ _ _ => exact hb
  | exit_halt hb _ _ _ => exact hb
  | exit_haltSpan hb _ _ _ => exact hb

/-- A whole-program simulation of `plan` on the host machine `M`: every state related by
    `start` has the code loaded, runs a fast trace of its block when the block is funded, and
    a cold trace otherwise. -/
structure CfgSim (M : HostMachine MState) (B : MState → PackedIrState → Nat → Prop)
    (loaded : MState → Prop) (ir : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler) where
  start      : PackedIrState → MState → Prop
  stop       : ExitCode → VmState → MState → Prop
  start_loaded : ∀ st s, start st s → loaded s
  enter_fast :
    ∀ st s blk,
      start st s → PackedIrStateValid st →
      st.coldMidBlock = false →
      findMachBlock plan st.vm.pc = some blk →
      (blk.blockMaxCu.toNat : Int) ≤ st.vm.cu.toInt →
      ∃ k t, StepN M k s t ∧
        CfgTrace M B ir plan sys start stop blk.blockMaxCu.toNat st t
  enter_cold :
    ∀ st s,
      start st s → PackedIrStateValid st →
      ¬ machPlanFastEntry plan st →
      ∃ k t, StepN M k s t ∧
        ColdTrace M B ir plan sys start stop st t

/-- The traces are the fast and cold state relations of a `MachPlanTargetSimSpec`. -/
def CfgSim.toMachPlan {M : HostMachine MState} {B : MState → PackedIrState → Nat → Prop}
    {loaded : MState → Prop} {ir : PackedIrProg} {plan : MachPlan} {sys : SyscallHandler}
    (sim : CfgSim M B loaded ir plan sys) :
    MachPlanTargetSimSpec M ir plan sys where
  entryRel     := sim.start
  haltRel      := sim.stop
  fastStateRel := fun _ rem st s => CfgTrace M B ir plan sys sim.start sim.stop rem st s
  coldStateRel := fun _ st s => ColdTrace M B ir plan sys sim.start sim.stop st s
  fast_header  := fun st0 ms0 blk hentry hv0 hcold hblk hcu =>
    sim.enter_fast st0 ms0 blk hentry hv0 hcold hblk hcu
  fast_step    := by
    intro st0 st st' s blk rem ht _ _ hend hstep
    cases ht with
    | step_cont _ _ hs hn tail =>
      rw [hstep] at hs; injection hs with heq; subst heq
      exact ⟨_, _, hn, Or.inl ⟨_, tail⟩⟩
    | deopt_cold _ _ hs hn ctail =>
      rw [hstep] at hs; injection hs with heq; subst heq
      exact ⟨_, _, hn, Or.inr ctail⟩
    | exit_cont _ he _ _ _ => rw [he] at hend; cases hend
    | exit_span _ hs _ _ | exit_halt _ hs _ _ | exit_haltSpan _ hs _ _ =>
      rw [hstep] at hs; cases hs
  fast_exit_cont := by
    intro st0 st st' s blk rem ht _ _ hend hstep
    cases ht with
    | step_cont _ he _ _ _ | deopt_cold _ he _ _ _ => rw [he] at hend; cases hend
    | exit_cont _ _ hs hn hent =>
      rw [hstep] at hs; injection hs with heq; subst heq
      exact ⟨_, _, hn, hent⟩
    | exit_span _ hs _ _ | exit_halt _ hs _ _ | exit_haltSpan _ hs _ _ =>
      rw [hstep] at hs; cases hs
  fast_exit_span := by
    intro st0 st st' s blk rem d shortVm ht _ _ hstep
    cases ht with
    | exit_span _ hs hn hent =>
      rw [hstep] at hs; injection hs with _ heq _; subst heq
      exact ⟨_, _, hn, hent⟩
    | step_cont _ _ hs _ _ | deopt_cold _ _ hs _ _ | exit_cont _ _ hs _ _
    | exit_halt _ hs _ _ | exit_haltSpan _ hs _ _ =>
      rw [hstep] at hs; cases hs
  fast_exit_halt := by
    intro st0 st s blk rem code vm' ht _ _ hstep
    cases ht with
    | exit_halt _ hs hn hstop =>
      rw [hstep] at hs; injection hs with hc hv; subst hc; subst hv
      exact ⟨_, _, Nat.succ_pos _, hn, hstop⟩
    | step_cont _ _ hs _ _ | deopt_cold _ _ hs _ _ | exit_cont _ _ hs _ _
    | exit_span _ hs _ _ | exit_haltSpan _ hs _ _ =>
      rw [hstep] at hs; cases hs
  fast_exit_haltSpan := by
    intro st0 st s blk rem d code vm' shortVm ht _ _ hstep
    cases ht with
    | exit_haltSpan _ hs hn hstop =>
      rw [hstep] at hs; injection hs with _ hc hv _; subst hc; subst hv
      exact ⟨_, _, Nat.succ_pos _, hn, hstop⟩
    | step_cont _ _ hs _ _ | deopt_cold _ _ hs _ _ | exit_cont _ _ hs _ _
    | exit_span _ hs _ _ | exit_halt _ hs _ _ =>
      rw [hstep] at hs; cases hs
  cold_enter := fun st0 ms0 hentry hv0 hnotFast =>
    sim.enter_cold st0 ms0 hentry hv0 hnotFast
  cold_step := by
    intro st0 st st' s hc _ _ hend hstep
    cases hc with
    | step_cont _ hs hn tail =>
      rw [hstep] at hs; injection hs with heq; subst heq
      exact ⟨_, _, hn, Or.inl tail⟩
    | resume_fast _ hs hn ftail =>
      rw [hstep] at hs; injection hs with heq; subst heq
      exact ⟨_, _, hn, Or.inr ⟨default, _, ftail⟩⟩
    | exit_cont he _ _ _ => rw [he] at hend; cases hend
    | exit_span hs _ _ | exit_halt hs _ _ | exit_haltSpan hs _ _ =>
      rw [hstep] at hs; cases hs
  cold_exit_cont := by
    intro st0 st st' s hc _ _ hend hstep
    cases hc with
    | step_cont he _ _ _ | resume_fast he _ _ _ => rw [he] at hend; cases hend
    | exit_cont _ hs hn hent =>
      rw [hstep] at hs; injection hs with heq; subst heq
      exact ⟨_, _, hn, hent⟩
    | exit_span hs _ _ | exit_halt hs _ _ | exit_haltSpan hs _ _ =>
      rw [hstep] at hs; cases hs
  cold_exit_span := by
    intro st0 st st' s d shortVm hc _ _ hstep
    cases hc with
    | exit_span hs hn hent =>
      rw [hstep] at hs; injection hs with _ heq _; subst heq
      exact ⟨_, _, hn, hent⟩
    | step_cont _ hs _ _ | resume_fast _ hs _ _ | exit_cont _ hs _ _ | exit_halt hs _ _
    | exit_haltSpan hs _ _ =>
      rw [hstep] at hs; cases hs
  cold_exit_halt := by
    intro st0 st s code vm' hc _ _ hstep
    cases hc with
    | exit_halt hs hn hstop =>
      rw [hstep] at hs; injection hs with hc' hv'; subst hc'; subst hv'
      exact ⟨_, _, Nat.succ_pos _, hn, hstop⟩
    | step_cont _ hs _ _ | resume_fast _ hs _ _ | exit_cont _ hs _ _ | exit_span hs _ _
    | exit_haltSpan hs _ _ =>
      rw [hstep] at hs; cases hs
  cold_exit_haltSpan := by
    intro st0 st s d code vm' shortVm hc _ _ hstep
    cases hc with
    | exit_haltSpan hs hn hstop =>
      rw [hstep] at hs; injection hs with _ hc' hv' _; subst hc'; subst hv'
      exact ⟨_, _, Nat.succ_pos _, hn, hstop⟩
    | step_cont _ hs _ _ | resume_fast _ hs _ _ | exit_cont _ hs _ _ | exit_span hs _ _
    | exit_halt hs _ _ =>
      rw [hstep] at hs; cases hs

/-- The `PackedSegmentSimSpec` of a `CfgSim`, with `entryRel = start` and `haltRel = stop`. -/
def CfgSim.toPacked {M : HostMachine MState} {B : MState → PackedIrState → Nat → Prop}
    {loaded : MState → Prop} {ir : PackedIrProg} {plan : MachPlan} {sys : SyscallHandler}
    (sim : CfgSim M B loaded ir plan sys) :
    PackedSegmentSimSpec M packedSemantics ir sys :=
  sim.toMachPlan.toPackedSegmentSimSpec

theorem CfgSim.toPacked_entryRel {M : HostMachine MState}
    {B : MState → PackedIrState → Nat → Prop} {loaded : MState → Prop} {ir : PackedIrProg}
    {plan : MachPlan} {sys : SyscallHandler} (sim : CfgSim M B loaded ir plan sys) :
    sim.toPacked.entryRel = sim.start := rfl

theorem CfgSim.toPacked_haltRel {M : HostMachine MState}
    {B : MState → PackedIrState → Nat → Prop} {loaded : MState → Prop} {ir : PackedIrProg}
    {plan : MachPlan} {sys : SyscallHandler} (sim : CfgSim M B loaded ir plan sys) :
    sim.toPacked.haltRel = sim.stop := rfl

/-- **Whole-program execution.** From any entry state, a guest run that halts for a reason
    other than fuel exhaustion is matched by at least one host step ending in `stop`, with
    the code loaded at the start. -/
theorem CfgSim.whole_run_exact {M : HostMachine MState}
    {B : MState → PackedIrState → Nat → Prop} {loaded : MState → Prop} {ir : PackedIrProg}
    {plan : MachPlan} {sys : SyscallHandler} (sim : CfgSim M B loaded ir plan sys)
    (fuel : Nat) (vm0 : VmState) (ms0 : MState) {code : ExitCode} {vmFinal : VmState}
    (hentry : sim.start { vm := vm0 } ms0)
    (hrun : packedSemantics.runFuel ir sys fuel vm0 = .halt code vmFinal)
    (hnontrunc : code ≠ .outOfCompute ∨ vmFinal.cu ≤ 0) :
    loaded ms0 ∧ ∃ k ms', 1 ≤ k ∧ StepN M k ms0 ms' ∧ sim.stop code vmFinal ms' :=
  ⟨sim.start_loaded { vm := vm0 } ms0 hentry,
   sim.toMachPlan.whole_run_exact fuel vm0 ms0 hentry hrun hnontrunc⟩

#trjitt_verify_axioms CfgTrace.boundary
#trjitt_verify_axioms CfgSim.toPacked_entryRel
#trjitt_verify_axioms CfgSim.toPacked_haltRel
#trjitt_verify_axioms CfgSim.whole_run_exact

end Trjitt.Backend.CfgTraceSim
