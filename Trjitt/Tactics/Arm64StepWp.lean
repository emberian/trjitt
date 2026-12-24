import Trjitt.Tactics.StepWp
import Trjitt.Backend.Arm64EmitCore

/-!
# The registers the ARM64 emitter uses are apart
-/

namespace Trjitt.Tactics.StepWp

open BitVec
open Trjitt.Sbpf
open Trjitt.Tactics
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64Emit

/-! ### 2.2 ARMv8-A `gprOf` / `winRegOf` / Scratch / Flag Disjointness (`@[simp]`) -/

@[simp] theorem gprOf_ne_xCtx {r : UInt8} (hr : r.toNat < 11) : gprOf r ≠ xCtx := by
  exact forall_reg11 (P := fun x => gprOf x ≠ xCtx) (by decide) hr

@[simp] theorem gprOf_ne_xCu {r : UInt8} (hr : r.toNat < 11) : gprOf r ≠ xCu := by
  exact forall_reg11 (P := fun x => gprOf x ≠ xCu) (by decide) hr

@[simp] theorem gprOf_ne_xTmp1 {r : UInt8} (hr : r.toNat < 11) : gprOf r ≠ xTmp1 := by
  exact forall_reg11 (P := fun x => gprOf x ≠ xTmp1) (by decide) hr

@[simp] theorem gprOf_ne_xTmp2 {r : UInt8} (hr : r.toNat < 11) : gprOf r ≠ xTmp2 := by
  exact forall_reg11 (P := fun x => gprOf x ≠ xTmp2) (by decide) hr

@[simp] theorem gprOf_ne_xTmp3 {r : UInt8} (hr : r.toNat < 11) : gprOf r ≠ xTmp3 := by
  exact forall_reg11 (P := fun x => gprOf x ≠ xTmp3) (by decide) hr

@[simp] theorem gprOf_ne_xWin0 {r : UInt8} (hr : r.toNat < 11) : gprOf r ≠ xWin0 := by
  exact forall_reg11 (P := fun x => gprOf x ≠ xWin0) (by decide) hr

@[simp] theorem gprOf_ne_xWin1 {r : UInt8} (hr : r.toNat < 11) : gprOf r ≠ xWin1 := by
  exact forall_reg11 (P := fun x => gprOf x ≠ xWin1) (by decide) hr

@[simp] theorem gprOf_ne_xCallDepth {r : UInt8} (hr : r.toNat < 11) : gprOf r ≠ xCallDepth := by
  exact forall_reg11 (P := fun x => gprOf x ≠ xCallDepth) (by decide) hr

@[simp] theorem gprOf_ne_xFrameTop {r : UInt8} (hr : r.toNat < 11) : gprOf r ≠ xFrameTop := by
  exact forall_reg11 (P := fun x => gprOf x ≠ xFrameTop) (by decide) hr

@[simp] theorem gprOf_ne_31 {r : UInt8} (hr : r.toNat < 11) : gprOf r ≠ 31#5 := by
  exact forall_reg11 (P := fun x => gprOf x ≠ 31#5) (by decide) hr

@[simp] theorem gprOf_ne_winRegOf {r : UInt8} (hr : r.toNat < 11) (slot : UInt8) :
    gprOf r ≠ winRegOf slot := by
  unfold winRegOf; split
  · exact gprOf_ne_xWin0 hr
  · exact gprOf_ne_xWin1 hr

theorem gprOf_inj {a b : UInt8} (ha : a.toNat < 11) (hb : b.toNat < 11)
    (h : gprOf a = gprOf b) : a = b :=
  forall_reg11_2 (P := fun x y => gprOf x = gprOf y → x = y) (by decide) ha hb h

theorem gprOf_ne_of_ne {a b : UInt8} (ha : a.toNat < 11) (hb : b.toNat < 11)
    (hne : a ≠ b) : gprOf a ≠ gprOf b :=
  fun h => hne (gprOf_inj ha hb h)

@[simp] theorem winRegOf_ne_31 (slot : UInt8) : winRegOf slot ≠ 31#5 := by
  unfold winRegOf; split <;> decide

@[simp] theorem winRegOf_ne_xCtx (slot : UInt8) : winRegOf slot ≠ xCtx := by
  unfold winRegOf; split <;> decide

@[simp] theorem winRegOf_ne_xCu (slot : UInt8) : winRegOf slot ≠ xCu := by
  unfold winRegOf; split <;> decide

@[simp] theorem winRegOf_ne_xTmp1 (slot : UInt8) : winRegOf slot ≠ xTmp1 := by
  unfold winRegOf; split <;> decide

@[simp] theorem winRegOf_ne_xTmp2 (slot : UInt8) : winRegOf slot ≠ xTmp2 := by
  unfold winRegOf; split <;> decide

@[simp] theorem winRegOf_ne_xTmp3 (slot : UInt8) : winRegOf slot ≠ xTmp3 := by
  unfold winRegOf; split <;> decide

@[simp] theorem winRegOf_ne_xFrameTop (slot : UInt8) : winRegOf slot ≠ xFrameTop := by
  unfold winRegOf; split <;> decide

@[simp] theorem flagsBit_disj_gprOf {r : UInt8} (hr : r.toNat < 11) :
    ((flagsBit &&& regBit (gprOf r).toNat) == 0) = true :=
  forall_reg11_bool (P := fun x => (flagsBit &&& regBit (gprOf x).toNat) == 0) (by decide) hr

@[simp] theorem gprOf_disj_flagsBit {r : UInt8} (hr : r.toNat < 11) :
    ((regBit (gprOf r).toNat &&& flagsBit) == 0) = true :=
  forall_reg11_bool (P := fun x => (regBit (gprOf x).toNat &&& flagsBit) == 0) (by decide) hr

@[simp] theorem xTmp1_disj_gprOf {r : UInt8} (hr : r.toNat < 11) :
    ((regBit xTmp1.toNat &&& regBit (gprOf r).toNat) == 0) = true :=
  forall_reg11_bool (P := fun x => (regBit xTmp1.toNat &&& regBit (gprOf x).toNat) == 0) (by decide) hr

@[simp] theorem gprOf_disj_xTmp1 {r : UInt8} (hr : r.toNat < 11) :
    ((regBit (gprOf r).toNat &&& regBit xTmp1.toNat) == 0) = true :=
  forall_reg11_bool (P := fun x => (regBit (gprOf x).toNat &&& regBit xTmp1.toNat) == 0) (by decide) hr

@[simp] theorem xTmp2_disj_gprOf {r : UInt8} (hr : r.toNat < 11) :
    ((regBit xTmp2.toNat &&& regBit (gprOf r).toNat) == 0) = true :=
  forall_reg11_bool (P := fun x => (regBit xTmp2.toNat &&& regBit (gprOf x).toNat) == 0) (by decide) hr

@[simp] theorem gprOf_disj_xTmp2 {r : UInt8} (hr : r.toNat < 11) :
    ((regBit (gprOf r).toNat &&& regBit xTmp2.toNat) == 0) = true :=
  forall_reg11_bool (P := fun x => (regBit (gprOf x).toNat &&& regBit xTmp2.toNat) == 0) (by decide) hr

@[simp] theorem xTmp3_disj_gprOf {r : UInt8} (hr : r.toNat < 11) :
    ((regBit xTmp3.toNat &&& regBit (gprOf r).toNat) == 0) = true :=
  forall_reg11_bool (P := fun x => (regBit xTmp3.toNat &&& regBit (gprOf x).toNat) == 0) (by decide) hr

@[simp] theorem gprOf_disj_xTmp3 {r : UInt8} (hr : r.toNat < 11) :
    ((regBit (gprOf r).toNat &&& regBit xTmp3.toNat) == 0) = true :=
  forall_reg11_bool (P := fun x => (regBit (gprOf x).toNat &&& regBit xTmp3.toNat) == 0) (by decide) hr

@[simp] theorem xCu_disj_gprOf {r : UInt8} (hr : r.toNat < 11) :
    ((regBit xCu.toNat &&& regBit (gprOf r).toNat) == 0) = true :=
  forall_reg11_bool (P := fun x => (regBit xCu.toNat &&& regBit (gprOf x).toNat) == 0) (by decide) hr

@[simp] theorem gprOf_disj_xCu {r : UInt8} (hr : r.toNat < 11) :
    ((regBit (gprOf r).toNat &&& regBit xCu.toNat) == 0) = true :=
  forall_reg11_bool (P := fun x => (regBit (gprOf x).toNat &&& regBit xCu.toNat) == 0) (by decide) hr

@[simp] theorem xCtx_disj_gprOf {r : UInt8} (hr : r.toNat < 11) :
    ((regBit xCtx.toNat &&& regBit (gprOf r).toNat) == 0) = true :=
  forall_reg11_bool (P := fun x => (regBit xCtx.toNat &&& regBit (gprOf x).toNat) == 0) (by decide) hr

@[simp] theorem gprOf_disj_xCtx {r : UInt8} (hr : r.toNat < 11) :
    ((regBit (gprOf r).toNat &&& regBit xCtx.toNat) == 0) = true :=
  forall_reg11_bool (P := fun x => (regBit (gprOf x).toNat &&& regBit xCtx.toNat) == 0) (by decide) hr

@[simp] theorem arm64Tmp12Mask_disj_gprOf {r : UInt8} (hr : r.toNat < 11) :
    ((arm64Tmp12Mask &&& regBit (gprOf r).toNat) == 0) = true :=
  forall_reg11_bool (P := fun x => (arm64Tmp12Mask &&& regBit (gprOf x).toNat) == 0) (by decide) hr

@[simp] theorem gprOf_disj_arm64Tmp12Mask {r : UInt8} (hr : r.toNat < 11) :
    ((regBit (gprOf r).toNat &&& arm64Tmp12Mask) == 0) = true :=
  forall_reg11_bool (P := fun x => (regBit (gprOf x).toNat &&& arm64Tmp12Mask) == 0) (by decide) hr

@[simp] theorem arm64Tmp123Mask_disj_gprOf {r : UInt8} (hr : r.toNat < 11) :
    ((arm64Tmp123Mask &&& regBit (gprOf r).toNat) == 0) = true :=
  forall_reg11_bool (P := fun x => (arm64Tmp123Mask &&& regBit (gprOf x).toNat) == 0) (by decide) hr

@[simp] theorem gprOf_disj_arm64Tmp123Mask {r : UInt8} (hr : r.toNat < 11) :
    ((regBit (gprOf r).toNat &&& arm64Tmp123Mask) == 0) = true :=
  forall_reg11_bool (P := fun x => (regBit (gprOf x).toNat &&& arm64Tmp123Mask) == 0) (by decide) hr

theorem gprOf_disj_gprOf_of_ne {a b : UInt8} (ha : a.toNat < 11) (hb : b.toNat < 11)
    (hne : a ≠ b) : ((regBit (gprOf a).toNat &&& regBit (gprOf b).toNat) == 0) = true :=
  (regBit_bv5_disj_iff (gprOf a) (gprOf b)).mpr (gprOf_ne_of_ne ha hb hne)

/-- Flag preservation helper for any single `PFlag` across `Arm64Frame`. -/
theorem Arm64Frame.read_flag {zones : ZoneMap} {regMod : UInt32} {zoneMod : UInt8}
    {s₁ s₂ : ArmState} (hf : Arm64Frame zones regMod zoneMod s₁ s₂)
    (fl : PFlag) (h0 : ((regMod &&& flagsBit) == 0) = true) :
    read_flag fl s₂ = read_flag fl s₁ := by
  have ⟨hn, hz, hc, hv⟩ := hf.flags h0
  cases fl with
  | N => exact hn
  | Z => exact hz
  | C => exact hc
  | V => exact hv

/-- `ConditionHolds` preservation across any flags-disjoint `Arm64Frame`. -/
theorem Arm64Frame.condHolds {zones : ZoneMap} {regMod : UInt32} {zoneMod : UInt8}
    {s₁ s₂ : ArmState} (hf : Arm64Frame zones regMod zoneMod s₁ s₂)
    (c : BitVec 4) (h0 : ((regMod &&& flagsBit) == 0) = true) :
    ConditionHolds c s₂ = ConditionHolds c s₁ := by
  have ⟨hn, hz, hc, hv⟩ := hf.flags h0
  unfold ConditionHolds
  simp [hn, hz, hc, hv]

#trjitt_verify_axioms gprOf_ne_xCtx
#trjitt_verify_axioms gprOf_ne_xCu
#trjitt_verify_axioms gprOf_ne_xTmp1
#trjitt_verify_axioms gprOf_ne_xTmp2
#trjitt_verify_axioms gprOf_ne_xTmp3
#trjitt_verify_axioms gprOf_ne_xWin0
#trjitt_verify_axioms gprOf_ne_xWin1
#trjitt_verify_axioms gprOf_ne_xCallDepth
#trjitt_verify_axioms gprOf_ne_xFrameTop
#trjitt_verify_axioms gprOf_ne_31
#trjitt_verify_axioms gprOf_ne_winRegOf
#trjitt_verify_axioms gprOf_inj
#trjitt_verify_axioms gprOf_ne_of_ne
#trjitt_verify_axioms winRegOf_ne_31
#trjitt_verify_axioms winRegOf_ne_xCtx
#trjitt_verify_axioms winRegOf_ne_xCu
#trjitt_verify_axioms winRegOf_ne_xTmp1
#trjitt_verify_axioms winRegOf_ne_xTmp2
#trjitt_verify_axioms winRegOf_ne_xTmp3
#trjitt_verify_axioms winRegOf_ne_xFrameTop
#trjitt_verify_axioms flagsBit_disj_gprOf
#trjitt_verify_axioms gprOf_disj_flagsBit
#trjitt_verify_axioms xTmp1_disj_gprOf
#trjitt_verify_axioms gprOf_disj_xTmp1
#trjitt_verify_axioms xTmp2_disj_gprOf
#trjitt_verify_axioms gprOf_disj_xTmp2
#trjitt_verify_axioms xTmp3_disj_gprOf
#trjitt_verify_axioms gprOf_disj_xTmp3
#trjitt_verify_axioms xCu_disj_gprOf
#trjitt_verify_axioms gprOf_disj_xCu
#trjitt_verify_axioms xCtx_disj_gprOf
#trjitt_verify_axioms gprOf_disj_xCtx
#trjitt_verify_axioms arm64Tmp12Mask_disj_gprOf
#trjitt_verify_axioms gprOf_disj_arm64Tmp12Mask
#trjitt_verify_axioms arm64Tmp123Mask_disj_gprOf
#trjitt_verify_axioms gprOf_disj_arm64Tmp123Mask
#trjitt_verify_axioms gprOf_disj_gprOf_of_ne
#trjitt_verify_axioms Arm64Frame.read_flag
#trjitt_verify_axioms Arm64Frame.condHolds

end Trjitt.Tactics.StepWp
