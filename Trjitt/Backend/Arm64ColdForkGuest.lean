-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64OpSimWide
import Trjitt.Backend.X64RegMacro

/-!
# The guest at a macro whose price depends on its outcome

`cond_guest` and `wide_guest`: the step in the form `stepMacroCond`, funded or not, with the slot where a guest stops that runs out of units inside the macro.
-/

namespace Trjitt.Backend.Arm64Cold

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.Arm64OpSimMacro
open Trjitt.Backend.X64OpSim (wroteSpan)
open Trjitt.Backend.X64OpSimMacro (MacroCond ite_decide cselTaken csetTaken SpanSucc spanSucc_wroteSpan)
open Trjitt.Backend.RegMacro (stopAt nextJcc)

set_option autoImplicit false

variable {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {k : MacroKind} {sp ct ca r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32}

/-- The slots a macro spans. -/
abbrev spanOf (sp : UInt8) : Nat := if sp == 0 then 1 else sp.toNat

theorem cond_guest {v : UInt64} {t : Bool} (hc : MacroCond st.vm k r1 r2 r3 a0 a1 v t) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp k sp ct ca r0 r1 r2 r3 a0 a1) :
    stepPackedIr ir sys st = stepMacroCond { st with coldMidBlock := false } (if t then decodeMacroCu ct else decodeMacroCu ca)
      (stopAt k (spanOf sp) (decodeMacroCu ct) (nextJcc ir st.vm.pc) t st.vm.pc) (wroteSpan st r0 v (st.vm.pc + spanOf sp) (if t then decodeMacroCu ct else decodeMacroCu ca)) := by
  have hstep := stepPackedIr_hot (sys := sys) hcu hpc hcold hop
  cases hc with
  | csel64 => exact hstep.trans rfl
  | boolCset64 => exact hstep.trans rfl
  | satSub64 => rw [hstep]; unfold stopAt; dsimp only; rw [ite_decide]; rfl
  | uMin64 => rw [hstep]; unfold stopAt; dsimp only; rw [ite_decide]; rfl
  | uMax64 => rw [hstep]; unfold stopAt; dsimp only; rw [ite_decide]; rfl

theorem wide_guest {x y : UInt64} {t : Bool} (hc : WideVal st.vm k r0 r1 r2 r3 x y t) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp k sp ct ca r0 r1 r2 r3 a0 a1) :
    stepPackedIr ir sys st = stepMacroCond { st with coldMidBlock := false } (if t then decodeMacroCu ct else decodeMacroCu ca)
      (stopAt k (spanOf sp) (decodeMacroCu ct) (nextJcc ir st.vm.pc) t st.vm.pc) (wrote2 st r0 r1 x y (st.vm.pc + spanOf sp) (if t then decodeMacroCu ct else decodeMacroCu ca)) := by
  have hstep := stepPackedIr_hot (sys := sys) hcu hpc hcold hop
  cases hc with
  | add =>
    rw [hstep]; unfold stopAt nextJcc
    by_cases h : st.vm.getReg r0 + st.vm.getReg r2 ≥ st.vm.getReg r2
    · simp only [decide_eq_true h, ↓reduceIte]
      show stepMacroCond _ (if st.vm.getReg r0 + st.vm.getReg r2 ≥ st.vm.getReg r2 then _ else _) _ (PackedIrState.setReg2 _ _ _ _ (_ + if st.vm.getReg r0 + st.vm.getReg r2 ≥ st.vm.getReg r2 then 0 else 1) _) = _
      simp only [h, decide_true, ↓reduceIte]
      rfl
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      show stepMacroCond _ (if st.vm.getReg r0 + st.vm.getReg r2 ≥ st.vm.getReg r2 then _ else _) _ (PackedIrState.setReg2 _ _ _ _ (_ + if st.vm.getReg r0 + st.vm.getReg r2 ≥ st.vm.getReg r2 then 0 else 1) _) = _
      simp only [h, decide_false, ↓reduceIte]
      rfl
  | sub => rw [hstep]; rfl

/-! ## The registers behind it -/

theorem reg_eq {j : Fin 11} {q : UInt8} (h : j.val = q.toNat) : j.val.toUInt8 = q := by
  apply UInt8.toNat_inj.mp
  show (UInt8.ofNat j.val).toNat = q.toNat
  rw [UInt8.toNat_ofNat', h]; exact Nat.mod_eq_of_lt (by have := j.isLt; omega)

theorem reg_ne {j : Fin 11} {q : UInt8} (h : j.val ≠ q.toNat) : j.val.toUInt8 ≠ q := fun e => h (by
  rw [← e]; show j.val = (UInt8.ofNat j.val).toNat
  rw [UInt8.toNat_ofNat']; exact (Nat.mod_eq_of_lt (by have := j.isLt; omega)).symm)

theorem get_set {vm : VmState} {d : UInt8} {v : UInt64} (hd : d.toNat < vm.regs.size) (j : Fin 11) :
    (vm.setReg d v).getReg j.val.toUInt8 = if j.val = d.toNat then v else vm.getReg j.val.toUInt8 := by
  by_cases h : j.val = d.toNat
  · rw [if_pos h, reg_eq h]; exact vmState_getReg_setReg_self _ _ _ hd
  · rw [if_neg h]; exact vmState_getReg_setReg_ne _ _ _ _ (reg_ne h)

#trjitt_verify_axioms cond_guest
#trjitt_verify_axioms wide_guest

end Trjitt.Backend.Arm64Cold
