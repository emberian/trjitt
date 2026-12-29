-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatFwdRecord

/-!
# One operation: what it leaves of the facts, and when another does the same

`Leads p op K K'`: from a machine with `K`, `op` goes on to one with `K'`. `Same p a b K`: on a machine with `K` the two do the same step.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Fwd

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Ir.FusedPipeline

/-- The step ends in state `st'`; a `nop` that costs several units takes as many steps in one. -/
def Reaches (o : PackedStepOutcome) (st' : PackedIrState) : Prop := o = .cont st' ∨ ∃ e sv, o = .contSpan e st' sv

def Leads (p : PackedIrProg) (op : IrOpView) (K K' : VmState → Prop) : Prop :=
  ∀ sys (st st' : PackedIrState), RegsWf st.vm → ¬ st.vm.cu ≤ 0 → K st.vm → Reaches (stepOpView p sys op st false) st' → K' st'.vm
def Same (p : PackedIrProg) (a b : IrOpView) (K : VmState → Prop) : Prop :=
  ∀ sys (st : PackedIrState), RegsWf st.vm → ¬ st.vm.cu ≤ 0 → K st.vm → stepOpView p sys a st false = stepOpView p sys b st false

theorem Same.refl (p : PackedIrProg) (a : IrOpView) (K : VmState → Prop) : Same p a a K := fun _ _ _ _ _ => rfl
theorem Leads.true (p : PackedIrProg) (op : IrOpView) (K K' : VmState → Prop) (h : ∀ vm, K' vm) : Leads p op K K' := fun _ _ _ _ _ _ _ => h _

/-! ## What a step leaves of registers and memory -/

/-- The value that `op` gives register `d`, as far as `forward` looks at it. -/
def Gives (p : PackedIrProg) (vm : VmState) (v : UInt64) : IrOpView → Prop
  | .alu64Reg .mov _ s => v = vm.getReg s
  | .alu64Imm .add d i => v = vm.getReg d + sext32To64 i
  | .alu64Imm .sub d i => p.version.swapSubImm = false → v = vm.getReg d - sext32To64 i
  | .ldx w _ s off => vm.mem.loadWithCfg p.cfg w (vm.getReg s + sextInt64 off.toInt) = some v
  | _ => True

/-- The register an operation of the first seven kinds writes. -/
def writes : IrOpView → Option Reg
  | .alu64Imm _ d _ | .alu64Reg _ d _ | .alu32Imm _ d _ | .alu32Reg _ d _ | .endian _ d | .lddw d _ | .ldx _ d _ _ => some d
  | _ => none

theorem writes_cont {p : PackedIrProg} {op : IrOpView} {d : Reg} (h : writes op = some d) {sys : SyscallHandler} {st st' : PackedIrState} (hs : Reaches (stepOpView p sys op st false) st') :
    stepOpView p sys op st false = .cont st' := by
  rcases hs with hs | ⟨_, _, hs⟩
  · exact hs
  · exfalso
    cases op <;> first | (cases h; done) | (simp only [stepOpView] at hs; first | (cases hs; done) | (split at hs <;> cases hs))

theorem step_writes {p : PackedIrProg} {op : IrOpView} {d : Reg} (h : writes op = some d) {sys : SyscallHandler} {st st' : PackedIrState} (hs : Reaches (stepOpView p sys op st false) st') :
    ∃ v, st'.vm.regs = (st.vm.setReg d v).regs ∧ st'.vm.mem = st.vm.mem ∧ Gives p st.vm v op := by
  replace hs := writes_cont h hs
  cases op with
  | alu64Imm a d' i =>
    cases h
    simp only [stepOpView] at hs
    split at hs
    · cases hs
    · rename_i v hv
      injection hs with hs; subst hs
      refine ⟨v, rfl, rfl, ?_⟩
      cases a <;> first | trivial | skip
      · simp only [evalAlu64, Option.some.injEq] at hv; exact hv.symm
      · intro hsw; simp only [evalAlu64, hsw, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hv; exact hv.symm
  | alu64Reg a d' i =>
    cases h
    simp only [stepOpView] at hs
    split at hs
    · cases hs
    · rename_i v hv
      injection hs with hs; subst hs
      refine ⟨v, rfl, rfl, ?_⟩
      cases a <;> first | trivial | skip
      simp only [evalAlu64, Option.some.injEq] at hv; exact hv.symm
  | alu32Imm a d' i | alu32Reg a d' i =>
    cases h
    simp only [stepOpView] at hs
    split at hs
    · cases hs
    · injection hs with hs; subst hs; exact ⟨_, rfl, rfl, trivial⟩
  | endian a d' | lddw d' a =>
    cases h
    simp only [stepOpView] at hs
    injection hs with hs; subst hs; exact ⟨_, rfl, rfl, trivial⟩
  | ldx w d' s off =>
    cases h
    simp only [stepOpView] at hs
    split at hs
    · cases hs
    · rename_i v hv
      injection hs with hs; subst hs; exact ⟨v, rfl, rfl, hv⟩
  | _ => cases h

/-- A store: where, and which value. -/
def stores (vm : VmState) : IrOpView → Option (MemWidth × UInt64 × UInt64)
  | .stx w d s off => some (w, vm.getReg d + sextInt64 off.toInt, vm.getReg s)
  | .stImm w d off i => some (w, vm.getReg d + sextInt64 off.toInt, sext32To64 i)
  | _ => none
theorem step_stores {p : PackedIrProg} {op : IrOpView} {sys : SyscallHandler} {st st' : PackedIrState} {w : MemWidth} {a v : UInt64} (h : stores st.vm op = some (w, a, v))
    (hs : Reaches (stepOpView p sys op st false) st') : st'.vm.regs = st.vm.regs ∧ st.vm.mem.storeWithCfg p.cfg w a v = some st'.vm.mem := by
  cases op with
  | stx _ _ _ _ | stImm _ _ _ _ =>
    cases h
    rcases hs with hs | ⟨_, _, hs⟩ <;> simp only [stepOpView] at hs
    case inr => exfalso; split at hs <;> cases hs
    split at hs
    · cases hs
    · rename_i m hm
      injection hs with hs; subst hs; exact ⟨rfl, hm⟩
  | _ => cases h

/-- Branches and `nop`: registers and memory stay. -/
theorem step_plain {p : PackedIrProg} {op : IrOpView} (h : match op with | .ja _ | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. | .nop _ => True | _ => False)
    {sys : SyscallHandler} {st st' : PackedIrState} (hs : Reaches (stepOpView p sys op st false) st') : st'.vm.regs = st.vm.regs ∧ st'.vm.mem = st.vm.mem := by
  cases op with
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    rcases hs with hs | ⟨_, _, hs⟩ <;> simp only [stepOpView] at hs
    · injection hs with hs; subst hs; exact ⟨rfl, rfl⟩
    · cases hs
  | nop _ =>
    rcases hs with hs | ⟨_, _, hs⟩ <;> simp only [stepOpView, stepMacroFixed] at hs <;> dsimp only [stepMacroCond] at hs
    · split at hs; · split at hs <;> cases hs
      split at hs
      · injection hs with hs; subst hs; exact ⟨rfl, rfl⟩
      · cases hs
    · split at hs; · split at hs <;> cases hs
      split at hs
      · cases hs
      · injection hs with _ hs _; subst hs; exact ⟨rfl, rfl⟩
  | _ => exact h.elim

end Trjitt.Ir.FlatOptimizer.Fwd
