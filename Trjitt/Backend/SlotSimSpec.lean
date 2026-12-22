import Trjitt.Backend.TargetCfgSim

/-! # Slot-granular simulation

`MachPlanTargetSimSpec` returns to its block-entry relation after every
multi-slot step. A macro or a costed `nop` in the middle of a block leaves the
host in the middle of that block's code, so no block-entry relation holds there.

Here every slot is its own unit. The relation is whatever holds between two
slots: at a block header, inside hot code with part of the block's charge
pre-deducted, or inside the cold stepper. A continuing step may take zero host
steps (an op that emits nothing). A halting step takes at least one. -/

namespace Trjitt.Backend.SlotSimSpec

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend.TargetCfgSim

variable {MState : Type}

structure SlotSim (M : HostMachine MState) (ir : PackedIrProg) (sys : SyscallHandler) where
  rel  : PackedIrState → MState → Prop
  stop : ExitCode → VmState → MState → Prop
  cont : ∀ (st st' : PackedIrState) (ms : MState),
    rel st ms → PackedIrStateValid st → stepPackedIr ir sys st = .cont st' →
    ∃ (k : Nat) (ms' : MState), StepN M k ms ms' ∧ rel st' ms'
  span : ∀ (st st' : PackedIrState) (ms : MState) (d : Nat) (short : Nat → VmState),
    rel st ms → PackedIrStateValid st → stepPackedIr ir sys st = .contSpan d st' short →
    ∃ (k : Nat) (ms' : MState), StepN M k ms ms' ∧ rel st' ms'
  halt : ∀ (st : PackedIrState) (ms : MState) (code : ExitCode) (vm' : VmState),
    rel st ms → PackedIrStateValid st → stepPackedIr ir sys st = .halt code vm' →
    ∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ stop code vm' ms'
  haltSpan : ∀ (st : PackedIrState) (ms : MState) (d : Nat) (code : ExitCode) (vm' : VmState)
      (short : Nat → VmState),
    rel st ms → PackedIrStateValid st → stepPackedIr ir sys st = .haltSpan d code vm' short →
    ∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ stop code vm' ms'

/-- With every slot a unit, the only path inside a unit is the empty one. -/
theorem unitPath_eq {S : PackedSemantics} {ir : PackedIrProg} {sys : SyscallHandler}
    {a b : PackedIrState} (p : PackedUnitPath S ir sys (fun _ => true) a b) : b = a := by
  cases p with
  | refl => rfl
  | snoc _ h _ => cases h

def SlotSim.toPacked {M : HostMachine MState} {ir : PackedIrProg} {sys : SyscallHandler}
    (sim : SlotSim M ir sys) : PackedSegmentSimSpec M packedIrSemantics ir sys where
  endsUnit := fun _ => true
  entryRel := sim.rel
  haltRel := sim.stop
  step_valid := fun hv => packedSemantics_step_valid ir sys hv
  unit_cont := fun st0 ms st st' hrel hv p _ hstep => by
    cases unitPath_eq p
    exact sim.cont st0 st' ms hrel hv hstep
  unit_span := fun st0 ms st st' d short hrel hv p hstep => by
    cases unitPath_eq p
    exact sim.span st0 st' ms d short hrel hv hstep
  unit_halt := fun st0 ms st code vm' hrel hv p hstep => by
    cases unitPath_eq p
    exact sim.halt st0 ms code vm' hrel hv hstep
  unit_haltSpan := fun st0 ms st d code vm' short hrel hv p hstep => by
    cases unitPath_eq p
    exact sim.haltSpan st0 ms d code vm' short hrel hv hstep

theorem SlotSim.toPacked_entryRel {M : HostMachine MState} {ir : PackedIrProg}
    {sys : SyscallHandler} (sim : SlotSim M ir sys) : sim.toPacked.entryRel = sim.rel := rfl

theorem SlotSim.toPacked_haltRel {M : HostMachine MState} {ir : PackedIrProg}
    {sys : SyscallHandler} (sim : SlotSim M ir sys) : sim.toPacked.haltRel = sim.stop := rfl

/-- A guest run that halts for any reason other than running out of fuel is
    matched by at least one host step ending in the halt relation. -/
theorem SlotSim.whole_run_exact {M : HostMachine MState} {ir : PackedIrProg}
    {sys : SyscallHandler} (sim : SlotSim M ir sys) (fuel : Nat) (vm : VmState) (ms : MState)
    {code : ExitCode} {vmFinal : VmState}
    (entry : sim.rel { vm := vm } ms)
    (run : packedSemantics.runFuel ir sys fuel vm = .halt code vmFinal)
    (whole : code ≠ .outOfCompute ∨ vmFinal.cu ≤ 0) :
    ∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ sim.stop code vmFinal ms' :=
  packedSegmentSim_whole_run_exact sim.toPacked fuel vm ms entry run whole

/-- The same from any valid intermediate state. A fuel-truncated run is the
    only case with no host counterpart. -/
theorem SlotSim.run_state {M : HostMachine MState} {ir : PackedIrProg}
    {sys : SyscallHandler} (sim : SlotSim M ir sys) (fuel : Nat) (st : PackedIrState)
    (ms : MState) {code : ExitCode} {vmFinal : VmState}
    (entry : sim.rel st ms) (valid : PackedIrStateValid st)
    (run : packedSemantics.runState ir sys fuel st = .halt code vmFinal) :
    (∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ sim.stop code vmFinal ms') ∨
    (code = .outOfCompute ∧ ¬ vmFinal.cu ≤ 0) :=
  packedSegmentSim_whole_run_state sim.toPacked fuel st ms entry valid run

/-- Host steps in a larger machine. Used to run pure-ISA proofs under a
    machine extended with host-call transitions. -/
theorem _root_.Trjitt.Backend.StepN.mono {M M' : HostMachine MState} (le : ∀ s t, M.step s t → M'.step s t)
    {k : Nat} {s t : MState} (h : StepN M k s t) : StepN M' k s t := by
  induction h with
  | zero s => exact .zero s
  | succ step _ ih => exact .succ (le _ _ step) ih

def SlotSim.mono {M M' : HostMachine MState} {ir : PackedIrProg} {sys : SyscallHandler}
    (le : ∀ s t, M.step s t → M'.step s t) (sim : SlotSim M ir sys) : SlotSim M' ir sys where
  rel := sim.rel
  stop := sim.stop
  cont := fun st st' ms h hv hs =>
    let ⟨k, ms', hn, hr⟩ := sim.cont st st' ms h hv hs
    ⟨k, ms', StepN.mono le hn, hr⟩
  span := fun st st' ms d short h hv hs =>
    let ⟨k, ms', hn, hr⟩ := sim.span st st' ms d short h hv hs
    ⟨k, ms', StepN.mono le hn, hr⟩
  halt := fun st ms code vm' h hv hs =>
    let ⟨k, ms', hk, hn, hr⟩ := sim.halt st ms code vm' h hv hs
    ⟨k, ms', hk, StepN.mono le hn, hr⟩
  haltSpan := fun st ms d code vm' short h hv hs =>
    let ⟨k, ms', hk, hn, hr⟩ := sim.haltSpan st ms d code vm' short h hv hs
    ⟨k, ms', hk, StepN.mono le hn, hr⟩

#trjitt_verify_axioms unitPath_eq
#trjitt_verify_axioms SlotSim.whole_run_exact
#trjitt_verify_axioms SlotSim.run_state
#trjitt_verify_axioms Trjitt.Backend.StepN.mono

end Trjitt.Backend.SlotSimSpec
