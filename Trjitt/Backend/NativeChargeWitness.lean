-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.NativeChargeHeads

/-!
# A prepaid syscall

Two one-unit no-ops, syscall 7 and exit. The layout puts the syscall first
among equal-weight edges. The compiler charges three units at entry,
leaving two then one prepaid at the following labels. Neither of those
labels has a meter instruction. The fast planner tests at entry whereas
the production planner delays the test.
-/
set_option autoImplicit false
namespace Trjitt.Backend.NativeCharge.Example

open Trjitt.Sbpf Trjitt.Ir Trjitt.Ir.SkewMeter Trjitt.SkewSpan
open Trjitt.Tactics.FrameSpec Trjitt.Emit.X64Encoder Trjitt.Emit.MemAndCallSim
open X64Emit X64EmitOps X64IsaLemmas X64MeterSim X64CodeBuf X64Rel X64SliceSim
open CodeSep X64Proofs X64BranchSites X64LayoutProofs X64DriverTotal X64BlockRun TargetCfgSim

def prog : PackedIrProg :=
  let p : PackedIrProg := {
    version := .v2, entryPc := 0, numSlots := 4,
    slots := zeroByteArray 64, rawText := zeroByteArray 32,
    leaders := ((((BitSet.empty 4).set 0).set 1).set 2).set 3 }
  (((p.setSlot 0 (.nop 1)).setSlot 1 (.nop 1)).setSlot 2 (.callSyscall 7)).setSlot 3 .exit

def block (id pc : UInt32) : MachBlock := ⟨id, pc, pc + 1, 1, 0x7ff, 0x7ff, #[]⟩
def layout : MachPlan :=
  { (default : MachPlan) with
    version := .v2, cfg := prog.cfg, entryPc := 0, entryBlockId := 2,
    hasSyscalls := true, numSlots := 4, blocks := #[block 0 2, block 1 1, block 2 0, block 3 3] }

abbrev pro := drvHasPro prog (drvInp layout)
def selected := Meter.checked prog (drvInp layout).headers pro
def fast := checkedMeter prog layout.blocks pro
def guest : PackedIrState := { vm := { HostExample.guest.vm with cu := 4 } }
def beginState := ChordState.init prog layout.blocks fast guest.vm
def tick := chordFastStep prog layout.blocks fast witnessPassSys
def atTick : Nat → ChordState
  | 0 => beginState
  | n+1 => (tick (atTick n)).getD beginState

def start := HostExample.start
def buf := (Meter.emit (Meter.emit (Meter.emit start selected[2]!) selected[1]!) selected[0]!).cb
def code := (finalizeX64CodeBuf buf #[0] 0).1
def initial : X64Arch.MachineState :=
  let s := X64Machine.loadImage code ByteArray.empty ByteArray.empty
  ({ s with cpu := { s.cpu with gpr := { s.cpu.gpr with rdi := 0, r15 := 4 } } }, 0)

private theorem tick_eq (i : Nat) (h : (tick (atTick i)).isSome = true) :
    tick (atTick i) = some (atTick (i+1)) := by
  rw [atTick]
  cases he : tick (atTick i)
  · rw [he] at h; cases h
  · rfl

private theorem yield_arg {ir : PackedIrProg} {st : PackedIrState} {y : SyscallYield}
    (h : stepSyscallYield? ir st = some y) :
    y.2 = { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } := by
  unfold stepSyscallYield? at h
  repeat' split at h
  all_goals cases h
  all_goals rfl

private theorem chord_arg {ir : PackedIrProg} {bs : Array MachBlock} {ms : Array MeterAt} {idx : Array Nat}
    {sys : SyscallHandler} {cs : ChordState} {i used : Nat} {y : SyscallYield}
    (h : (stepChordInBlock ir bs ms idx sys cs i used).2.2 = some y) :
    y.2 = { cs.st.vm with cu := Int64.ofInt cs.meterCu, pc := cs.st.vm.pc + 1 } := by
  unfold stepChordInBlock at h
  dsimp only at h
  repeat' split at h
  all_goals cases h
  all_goals rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prepaid :
    selected[2]!.charge = 3 ∧ selected[2]!.test = false ∧
    selected[1]!.phi = -2 ∧ selected[0]!.phi = -1 ∧
    selected[1]!.charge = 0 ∧ selected[0]!.charge = 0 ∧
    (Arm64Meter.plan prog layout)[2]!.charge = 3 ∧
    layout.blocks[2]!.blockMaxCu.toNat = 1 ∧
    code.size = 4 ∧
    ∃ (p : ChordPath prog layout.blocks fast witnessPassSys beginState (atTick 6))
      (t : X64Arch.MachineState) (arg : VmState),
      p.Own ∧ p.abstractSteps = 3 ∧ p.debits = [3, 0, 0, 0, 0, 0] ∧
      (atTick 2).pot = selected[1]!.phi ∧ (atTick 4).pot = selected[0]!.phi ∧
      (atTick 6).pot = 0 ∧ (atTick 6).st.vm.pc = 3 ∧
      stepSyscallYield? prog (atTick 5).st = some (7, arg) ∧
      (stepChordInBlock prog layout.blocks fast (buildIdx prog layout.blocks)
        witnessPassSys (atTick 5) 0 0).2.2 = some (7, arg) ∧
      StepN X64Target.arch.machine 1 initial t ∧
      X64At X64Target.arch.profile.feat X64Machine.x64CodeBase code 4 t.1 ∧
      X86.balance t.1 = (atTick 5).meterCu ∧ X86.balance t.1 = arg.cu.toInt ∧
      X86.balance t.1 = 1 ∧ p.debits.sum + X86.balance t.1 = guest.vm.cu.toInt := by
  have facts : selected[2]!.charge = 3 ∧ selected[2]!.test = false ∧
      selected[1]!.phi = -2 ∧ selected[0]!.phi = -1 ∧
      selected[1]!.charge = 0 ∧ selected[0]!.charge = 0 ∧
      (Arm64Meter.plan prog layout)[2]!.charge = 3 ∧
      layout.blocks[2]!.blockMaxCu.toNat = 1 ∧ code.size = 4 := by decide +kernel
  obtain ⟨charge, test, phi1, phi2, free1, free2, arm, cost, size⟩ := facts
  have rel : X64Boundary initial.1 guest 0 := by
    refine ⟨⟨rfl, Nat.le_refl _, ?_⟩, rfl⟩
    decide +kernel
  have load : X64At X64Target.arch.profile.feat X64Machine.x64CodeBase code 0 initial.1 := by
    refine ⟨rfl, fun i hi => ?_⟩
    rw [size] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide +kernel
  have noFixups : buf.fixups.size = 0 := by decide +kernel
  have wf : X64RelaxFixupsWf buf :=
    ⟨by decide +kernel, fun i h => absurd (noFixups ▸ h) (Nat.not_lt_zero i),
      fun i h => absurd (noFixups ▸ h) (Nat.not_lt_zero (i + 1))⟩
  have ext : X64Ext (emitAlu64ri32 start.cb .sub x64Cu (Int32.ofInt 3)) buf := by
    have t1 : selected[1]!.test = false := by decide +kernel
    have t2 : selected[0]!.test = false := by decide +kernel
    unfold buf Meter.emit
    simp only [test, t1, t2, charge, free1, free2, beq_self_eq_true, Bool.not_false, ↓reduceIte]
    exact .refl _
  obtain ⟨t, run, post, here, -⟩ := sim_meter_sub X64Target.arch X64Machine.x64CodeBase
    (b := start.cb) (cb := buf) (offs := #[0]) (tid := 0) (st := guest) (ms := initial)
    (charge := 3) (by decide) (by decide) CodeBufFixupsWf.empty wf ext rel
    (by rw [show x64RemapOff buf #[0] start.cb.bytes.size = 0 by decide +kernel]; exact load)
  rw [show x64RemapOff buf #[0] (emitAlu64ri32 start.cb .sub x64Cu (Int32.ofInt 3)).bytes.size = 4 by decide +kernel] at here
  have read : X86.balance t.1 = 1 := boundary_toInt_exact post (by decide) (by decide) (by decide)
  let p : ChordPath prog layout.blocks fast witnessPassSys beginState (atTick 6) :=
    .cons (.step (tick_eq 0 (by decide +kernel))) (.cons (.step (tick_eq 1 (by decide +kernel)))
      (.cons (.step (tick_eq 2 (by decide +kernel))) (.cons (.step (tick_eq 3 (by decide +kernel)))
      (.cons (.step (tick_eq 4 (by decide +kernel))) (.cons (.step (tick_eq 5 (by decide +kernel))) (.stay _))))))
  have debits : p.debits = [3, 0, 0, 0, 0, 0] := by
    simp only [p, ChordPath.debits]
    decide +kernel
  have y1 : (stepSyscallYield? prog (atTick 5).st).map (·.1) = some 7 := by decide +kernel
  have y2 : (stepChordInBlock prog layout.blocks fast (buildIdx prog layout.blocks)
      witnessPassSys (atTick 5) 0 0).2.2.map (·.1) = some 7 := by decide +kernel
  have units : (atTick 5).st.vm.cu - 1 = Int64.ofInt (atTick 5).meterCu := by decide +kernel
  obtain ⟨⟨h1, arg⟩, e1, q1⟩ := Option.map_eq_some_iff.mp y1
  obtain ⟨⟨h2, arg2⟩, e2, q2⟩ := Option.map_eq_some_iff.mp y2
  change h1 = 7 at q1
  change h2 = 7 at q2
  subst q1 q2
  have k1 : arg = _ := yield_arg e1
  have k2 : arg2 = _ := chord_arg e2
  have same : arg2 = arg := by rw [k1, k2, units]
  rw [same] at e2
  refine ⟨charge, test, phi1, phi2, free1, free2, arm, cost, size,
    p, t, arg, ?_, ?_, debits, ?_, ?_, ?_, ?_, ?_, ?_,
    run, here, ?_, ?_, read, ?_⟩
  · simp only [p, ChordPath.Own, ChordEdge.IsStep, and_self]
  · simp only [p, ChordPath.abstractSteps, ChordEdge.abstractSteps]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact e1
  · exact e2
  · rw [read]; decide +kernel
  · rw [read, k1]
    show (1 : Int) = ((atTick 5).st.vm.cu - 1).toInt
    decide +kernel
  · rw [debits, read]; decide

#trjitt_verify_axioms prepaid

end Trjitt.Backend.NativeCharge.Example
