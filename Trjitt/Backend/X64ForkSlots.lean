import Trjitt.Backend.X64OpSimMacro
import Trjitt.Backend.X64OpSim

/-!
# Macros whose price depends on their outcome

`csel64`, `boolCset64`, `uMin64` and `uMax64` stand for a branch over one instruction, so the guest pays by the verdict of a comparison.
The host takes the dearer price up front and gives the difference back. `fork_emitX64Op` is one theorem for the four.
-/

namespace Trjitt.Backend.X64OpSimMacro

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64Rel
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64OpSim

/-- A macro whose price depends on a comparison, with the operands its bytes compute correctly. -/
inductive ForkSlot : IrOpView → Prop
  | csel (sp ct ca : UInt8) (d l t f : Fin 10) (a0 a1 : UInt32) (hr : ((a0 >>> 8) &&& 1) = 1 ∨ (a0 >>> 16).toUInt8.toNat < 10) :
      ForkSlot (.macroOp .csel64 sp ct ca d.val.toUInt8 l.val.toUInt8 t.val.toUInt8 f.val.toUInt8 a0 a1)
  | cset (sp ct ca : UInt8) (d l r : Fin 10) (r3 : UInt8) (a0 a1 : UInt32) :
      ForkSlot (.macroOp .boolCset64 sp ct ca d.val.toUInt8 l.val.toUInt8 r.val.toUInt8 r3 a0 a1)
  | min (sp ct ca : UInt8) (d l r : Fin 10) (r3 : UInt8) (a0 a1 : UInt32) :
      ForkSlot (.macroOp .uMin64 sp ct ca d.val.toUInt8 l.val.toUInt8 r.val.toUInt8 r3 a0 a1)
  | max (sp ct ca : UInt8) (d l r : Fin 10) (r3 : UInt8) (a0 a1 : UInt32) :
      ForkSlot (.macroOp .uMax64 sp ct ca d.val.toUInt8 l.val.toUInt8 r.val.toUInt8 r3 a0 a1)

theorem ForkSlot.meta {op : IrOpView} (h : ForkSlot op) : op.slotStride = op.slotSpan ∧ 1 ≤ opCuMax op := by
  cases h <;> exact ⟨rfl, Nat.le_trans (decodeMacroCu_pos _) (Nat.le_max_left _ _)⟩

/-- **The guest's side**: one register, at the price of the verdict. -/
theorem fork_view {op : IrOpView} (h : ForkSlot op) (p : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState) :
    ∃ (c : Nat) (f : Nat → Nat) (d : Fin 10) (v : UInt64), op.defRegMask = IrOpView.regBit d.val.toUInt8 ∧ stepOpView p sys op st false =
      stepMacroCond st c f (PackedIrState.setReg { st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt (c : Int) } }
        d.val.toUInt8 v (st.vm.pc + op.slotSpan)) := by
  cases h with
  | csel _ _ _ d | cset _ _ _ d | min _ _ _ d | max _ _ _ d => exact ⟨_, _, d, _, rfl, rfl⟩

/-- What a step of such a macro is, when it goes on. -/
theorem fork_took {op : IrOpView} (h : ForkSlot op) {p : PackedIrProg} {sys : SyscallHandler} {st st' : PackedIrState}
    (ht : stepOpView p sys op st false = .cont st' ∨ ∃ c sh, stepOpView p sys op st false = .contSpan c st' sh) :
    ∃ (cu : Int64) (d : Fin 10) (v : UInt64), op.defRegMask = IrOpView.regBit d.val.toUInt8 ∧
      st' = PackedIrState.setReg { st with vm := { st.vm with cu := cu } } d.val.toUInt8 v (st.vm.pc + op.slotSpan) := by
  obtain ⟨c, f, d, v, h1, h2⟩ := fork_view h p sys st
  refine ⟨st.vm.cu - Int64.ofInt (c : Int), d, v, h1, ?_⟩
  rw [h2] at ht
  unfold stepMacroCond at ht
  dsimp only at ht
  rcases ht with ht | ⟨_, _, ht⟩ <;> (repeat' split at ht) <;> first
    | (cases ht; done)
    | (injection ht with e; exact e.symm)
    | (injection ht with _ e; exact e.symm)

/-- **A conditional macro at the bytes `emitX64Op` appends for it.** The guest pays `c`, and the host has the rest of the dearer price back. -/
theorem fork_emitX64Op (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Int} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState}
    (hop : ForkSlot (ir.getSlot st.vm.pc)) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hfund : ((opCuMax (ir.getSlot st.vm.pc) : Nat) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + opCuMax (ir.getSlot st.vm.pc))) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) ms.1) :
    ∃ c, c ≤ opCuMax (ir.getSlot st.vm.pc) ∧
      SpanStep a (QuietW a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms c n (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan)
        (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow redirect).cb.bytes.size) := by
  have le : ∀ (t : Bool) (x y : UInt8), (if t then decodeMacroCu x else decodeMacroCu y) ≤ max (decodeMacroCu x) (decodeMacroCu y) := fun t x y => by
    cases t
    · exact Nat.le_max_right _ _
    · exact Nat.le_max_left _ _
  generalize hs : ir.getSlot st.vm.pc = op at hop hfund hrel
  cases hop with
  | csel sp ct ca d l t f a0 a1 hr =>
    have := sim_emitX64Op_csel64 a base (n := n) (sys := sys) (plan := plan) (tk := tk) hcu hpc hcold hs hr (Int.le_trans (Int.ofNat_le.mpr (le _ ct ca)) hfund) hrel hw wf ext hat
    rw [hs] at this; exact ⟨_, le _ ct ca, this⟩
  | cset sp ct ca d l r r3 a0 a1 =>
    have := sim_emitX64Op_boolCset64 a base (n := n) (sys := sys) (plan := plan) (tk := tk) hcu hpc hcold hs (Int.le_trans (Int.ofNat_le.mpr (le _ ct ca)) hfund) hrel hw wf ext hat
    rw [hs] at this; exact ⟨_, le _ ct ca, this⟩
  | min sp ct ca d l r r3 a0 a1 =>
    have := sim_emitX64Op_uMin64 a base (n := n) (sys := sys) (plan := plan) (tk := tk) hcu hpc hcold hs (Int.le_trans (Int.ofNat_le.mpr (le _ ct ca)) hfund) hrel hw wf ext hat
    rw [hs] at this; exact ⟨_, le _ ct ca, this⟩
  | max sp ct ca d l r r3 a0 a1 =>
    have := sim_emitX64Op_uMax64 a base (n := n) (sys := sys) (plan := plan) (tk := tk) hcu hpc hcold hs (Int.le_trans (Int.ofNat_le.mpr (le _ ct ca)) hfund) hrel hw wf ext hat
    rw [hs] at this; exact ⟨_, le _ ct ca, this⟩

#trjitt_verify_axioms fork_took
#trjitt_verify_axioms fork_emitX64Op

end Trjitt.Backend.X64OpSimMacro
