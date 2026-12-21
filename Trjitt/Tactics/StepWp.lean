import Lean
import Trjitt.AxiomGate
import Trjitt.Tactics.FrameSpec
import Trjitt.Backend.Arm64EmitCore
import Trjitt.Backend.X64EmitOps

/-!
# `Fin 11` reflection, bitmask-disjointness algebra and WP combinators (`Trjitt.Tactics.StepWp`)

1. Finite-domain reflection over guest registers: `forall_reg11_bool`, `forall_reg11_2_bool`,
   `forall_reg11`, `forall_reg11_2`, `forall_reg10_bool`, `forall_reg10_2_bool`, `forall_u8_lt`,
   `forall_nat_lt`.
2. `@[simp]` bitmask-disjointness and register-footprint algebra for both hosts.
3. Continuation-passing weakest-precondition combinators `Arm64Wp` and `X64Wp`
   (`step`, `bind`, `of_spec`, `to_stepSpec`, `weaken`), which sequence step specs
   without naming the intermediate states.
-/

namespace Trjitt.Tactics.StepWp

open BitVec
open Trjitt.Sbpf
open Trjitt.Tactics
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.X64Encoder
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64EmitOps

/-! ## Part 1: Universal Finite-Domain `Fin 11` / `Fin 10` / `Reg` Reflection -/

section FinReflection

@[simp] theorem uint8_toNat_toUInt8 (r : UInt8) : r.toNat.toUInt8 = r := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change r.toNat.toUInt8.toNat = r.toNat
  simp only [Nat.toUInt8]
  exact Nat.mod_eq_of_lt r.toBitVec.isLt

@[simp] theorem fin_val_toUInt8_toNat {k : Nat} (hk : k ≤ 256) (i : Fin k) :
    i.val.toUInt8.toNat = i.val := by
  simp only [Nat.toUInt8]
  exact Nat.mod_eq_of_lt (by omega)

/-- Generic bounded-`UInt8` reflection into `Fin k` (`k ≤ 256`). -/
theorem forall_u8_lt {k : Nat} {P : UInt8 → Prop}
    (h : ∀ i : Fin k, P i.val.toUInt8) {r : UInt8} (hr : r.toNat < k) : P r := by
  have hi := h ⟨r.toNat, hr⟩
  simpa only [uint8_toNat_toUInt8] using hi

/-- Generic bounded-`Nat` reflection into `Fin k`. -/
theorem forall_nat_lt {k : Nat} {P : Nat → Prop}
    (h : ∀ i : Fin k, P i.val) {n : Nat} (hn : n < k) : P n :=
  h ⟨n, hn⟩

/-- Universal 1-register `Fin 11` reflection for boolean predicates over sBPF `Reg = UInt8`. -/
theorem forall_reg11_bool {P : UInt8 → Bool}
    (h : ∀ i : Fin 11, P i.val.toUInt8 = true) :
    ∀ {r : UInt8}, r.toNat < 11 → P r = true := fun {r} hr => by
  have hi := h ⟨r.toNat, hr⟩
  simpa only [uint8_toNat_toUInt8] using hi

/-- Universal 2-register `Fin 11 × Fin 11` reflection for boolean predicates over sBPF `Reg = UInt8`. -/
theorem forall_reg11_2_bool {P : UInt8 → UInt8 → Bool}
    (h : ∀ i j : Fin 11, P i.val.toUInt8 j.val.toUInt8 = true) :
    ∀ {a b : UInt8}, a.toNat < 11 → b.toNat < 11 → P a b = true := fun {a b} ha hb => by
  have hij := h ⟨a.toNat, ha⟩ ⟨b.toNat, hb⟩
  simpa only [uint8_toNat_toUInt8] using hij

/-- Universal 1-register `Fin 11` reflection for `Prop`-valued predicates over sBPF `Reg = UInt8`. -/
theorem forall_reg11 {P : UInt8 → Prop}
    (h : ∀ i : Fin 11, P i.val.toUInt8) :
    ∀ {r : UInt8}, r.toNat < 11 → P r := fun {r} hr => by
  have hi := h ⟨r.toNat, hr⟩
  simpa only [uint8_toNat_toUInt8] using hi

/-- Universal 2-register `Fin 11 × Fin 11` reflection for `Prop`-valued predicates. -/
theorem forall_reg11_2 {P : UInt8 → UInt8 → Prop}
    (h : ∀ i j : Fin 11, P i.val.toUInt8 j.val.toUInt8) :
    ∀ {a b : UInt8}, a.toNat < 11 → b.toNat < 11 → P a b := fun {a b} ha hb => by
  have hij := h ⟨a.toNat, ha⟩ ⟨b.toNat, hb⟩
  simpa only [uint8_toNat_toUInt8] using hij

/-- Universal 1-register `Fin 10` reflection for boolean predicates (`r0..r9` on Zen 5 x86-64). -/
theorem forall_reg10_bool {P : UInt8 → Bool}
    (h : ∀ i : Fin 10, P i.val.toUInt8 = true) :
    ∀ {r : UInt8}, r.toNat < 10 → P r = true := fun {r} hr => by
  have hi := h ⟨r.toNat, hr⟩
  simpa only [uint8_toNat_toUInt8] using hi

/-- Universal 2-register `Fin 10 × Fin 10` reflection for boolean predicates (`r0..r9`). -/
theorem forall_reg10_2_bool {P : UInt8 → UInt8 → Bool}
    (h : ∀ i j : Fin 10, P i.val.toUInt8 j.val.toUInt8 = true) :
    ∀ {a b : UInt8}, a.toNat < 10 → b.toNat < 10 → P a b = true := fun {a b} ha hb => by
  have hij := h ⟨a.toNat, ha⟩ ⟨b.toNat, hb⟩
  simpa only [uint8_toNat_toUInt8] using hij

/-- Universal 1-register `Fin 10` reflection for `Prop`-valued predicates (`r0..r9`). -/
theorem forall_reg10 {P : UInt8 → Prop}
    (h : ∀ i : Fin 10, P i.val.toUInt8) :
    ∀ {r : UInt8}, r.toNat < 10 → P r := fun {r} hr => by
  have hi := h ⟨r.toNat, hr⟩
  simpa only [uint8_toNat_toUInt8] using hi

/-- Universal 2-register `Fin 10 × Fin 10` reflection for `Prop`-valued predicates (`r0..r9`). -/
theorem forall_reg10_2 {P : UInt8 → UInt8 → Prop}
    (h : ∀ i j : Fin 10, P i.val.toUInt8 j.val.toUInt8) :
    ∀ {a b : UInt8}, a.toNat < 10 → b.toNat < 10 → P a b := fun {a b} ha hb => by
  have hij := h ⟨a.toNat, ha⟩ ⟨b.toNat, hb⟩
  simpa only [uint8_toNat_toUInt8] using hij

/-- Universal `BitVec 5` reflection into `Fin 32`. -/
theorem forall_bv5 {P : BitVec 5 → Prop}
    (h : ∀ i : Fin 32, P (BitVec.ofNat 5 i.val)) (g : BitVec 5) : P g := by
  have hi := h ⟨g.toNat, g.isLt⟩
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using hi

end FinReflection

/-! ## Part 2: `@[simp]` Bitmask-Disjointness & ARM64 / x86-64 Register-Footprint Algebra -/

section BitmaskAndRegAlgebra

/-! ### 2.1 Core `UInt32` & `UInt8` Bitmask Algebra -/

theorem u32_disj_comm (a b : UInt32) : ((a &&& b) == 0) = ((b &&& a) == 0) := by
  have h : a &&& b = b &&& a := by
    apply UInt32.eq_of_toBitVec_eq
    simp only [UInt32.toBitVec_and, BitVec.and_comm]
  rw [h]

@[simp] theorem u32_disj_zero_left (a : UInt32) : ((0 &&& a) == 0) = true := by
  rw [u32_and_eq_zero_iff]; simp

@[simp] theorem u32_disj_zero_right (a : UInt32) : ((a &&& 0) == 0) = true := by
  rw [u32_and_eq_zero_iff]; simp

theorem u32_disj_or_intro {a b c : UInt32}
    (ha : ((a &&& c) == 0) = true) (hb : ((b &&& c) == 0) = true) :
    (((a ||| b) &&& c) == 0) = true := by
  rw [u32_and_eq_zero_iff] at ha hb ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have ha' := congrArg (fun x => x.getLsbD i) ha
  have hb' := congrArg (fun x => x.getLsbD i) hb
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at ha' hb' ⊢
  cases h1 : a.toBitVec.getLsbD i <;> cases h2 : b.toBitVec.getLsbD i <;> cases h3 : c.toBitVec.getLsbD i <;>
    simp [h1, h2, h3] at ha' hb' ⊢

@[simp] theorem u32_disj_or_iff (a b c : UInt32) :
    (((a ||| b) &&& c) == 0) = true ↔ ((a &&& c) == 0) = true ∧ ((b &&& c) == 0) = true :=
  ⟨fun h => ⟨u32_and_or_eq_zero_left h, u32_and_or_eq_zero_right h⟩,
   fun ⟨ha, hb⟩ => u32_disj_or_intro ha hb⟩

theorem u32_disj_or_right_intro {a b c : UInt32}
    (ha : ((c &&& a) == 0) = true) (hb : ((c &&& b) == 0) = true) :
    ((c &&& (a ||| b)) == 0) = true := by
  rw [u32_disj_comm] at ha hb ⊢
  exact u32_disj_or_intro ha hb

@[simp] theorem u32_disj_or_right_iff (a b c : UInt32) :
    ((c &&& (a ||| b)) == 0) = true ↔ ((c &&& a) == 0) = true ∧ ((c &&& b) == 0) = true := by
  rw [u32_disj_comm c (a ||| b), u32_disj_comm c a, u32_disj_comm c b]
  exact u32_disj_or_iff a b c

@[simp] theorem u32_sub_refl (a : UInt32) : ((a &&& a) == a) = true := by
  rw [beq_iff_eq]; apply UInt32.eq_of_toBitVec_eq; simp

@[simp] theorem u32_sub_zero_left (a : UInt32) : ((0 &&& a) == 0) = true :=
  u32_disj_zero_left a

@[simp] theorem u32_sub_or_left_iff (a b c : UInt32) :
    (((a ||| b) &&& c) == (a ||| b)) = true ↔ ((a &&& c) == a) = true ∧ ((b &&& c) == b) = true := by
  simp only [beq_iff_eq]
  constructor
  · intro h
    have hbv := congrArg UInt32.toBitVec h
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or] at hbv
    constructor <;> (
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (fun x => x.getLsbD i) hbv
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_or] at hi ⊢
      cases h1 : a.toBitVec.getLsbD i <;> cases h2 : b.toBitVec.getLsbD i <;> cases h3 : c.toBitVec.getLsbD i <;>
        simp [h1, h2, h3] at hi ⊢)
  · intro ⟨ha, hb⟩
    have ha' := congrArg UInt32.toBitVec ha
    have hb' := congrArg UInt32.toBitVec hb
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
    have hai := congrArg (fun x => x.getLsbD i) ha'
    have hbi := congrArg (fun x => x.getLsbD i) hb'
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at hai hbi ⊢
    cases h1 : a.toBitVec.getLsbD i <;> cases h2 : b.toBitVec.getLsbD i <;> cases h3 : c.toBitVec.getLsbD i <;>
      simp [h1, h2, h3] at hai hbi ⊢

theorem u8_disj_comm (a b : UInt8) : ((a &&& b) == 0) = ((b &&& a) == 0) := by
  have h : a &&& b = b &&& a := by
    apply UInt8.eq_of_toBitVec_eq
    simp only [UInt8.toBitVec_and, BitVec.and_comm]
  rw [h]

@[simp] theorem u8_disj_zero_left (a : UInt8) : ((0 &&& a) == 0) = true := by
  rw [u8_and_eq_zero_iff]; simp

@[simp] theorem u8_disj_zero_right (a : UInt8) : ((a &&& 0) == 0) = true := by
  rw [u8_and_eq_zero_iff]; simp

@[simp] theorem u8_disj_or_iff (a b c : UInt8) :
    (((a ||| b) &&& c) == 0) = true ↔ ((a &&& c) == 0) = true ∧ ((b &&& c) == 0) = true := by
  constructor
  · intro h; exact ⟨u8_and_or_eq_zero_left h, u8_and_or_eq_zero_right h⟩
  · intro ⟨ha, hb⟩
    rw [u8_and_eq_zero_iff] at ha hb ⊢
    apply BitVec.eq_of_getLsbD_eq; intro i _
    have ha' := congrArg (fun x => x.getLsbD i) ha
    have hb' := congrArg (fun x => x.getLsbD i) hb
    simp only [UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at ha' hb' ⊢
    cases h1 : a.toBitVec.getLsbD i <;> cases h2 : b.toBitVec.getLsbD i <;> cases h3 : c.toBitVec.getLsbD i <;>
      simp [h1, h2, h3] at ha' hb' ⊢

@[simp] theorem u8_disj_or_right_iff (a b c : UInt8) :
    ((c &&& (a ||| b)) == 0) = true ↔ ((c &&& a) == 0) = true ∧ ((c &&& b) == 0) = true := by
  rw [u8_disj_comm c (a ||| b), u8_disj_comm c a, u8_disj_comm c b]
  exact u8_disj_or_iff a b c

private theorem regBit_getLsbD_aux {b i : Nat} (hb : b < 32) :
    (regBit b).toBitVec.getLsbD i = decide (i = b) := by
  unfold regBit
  have htoNat : b.toUInt32.toNat = b := by
    simp only [Nat.toUInt32, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  rw [Trjitt.Tactics.u32_toBitVec_shiftLeft_lt (1 : UInt32) b.toUInt32 (by omega), htoNat]
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hi32 : i < 32
  · by_cases hlt : i < b
    · have hne : i ≠ b := by omega
      simp [hi32, hlt, hne]
    · by_cases heq : i = b
      · subst heq; simp [hi32]
      · simp [hi32, hlt, heq]; omega
  · have hne : i ≠ b := by omega
    simp [hi32, hne]

theorem regBit_disj_iff {a b : Nat} (ha : a < 32) (hb : b < 32) :
    ((regBit a &&& regBit b) == 0) = true ↔ a ≠ b := by
  rw [u32_and_eq_zero_iff]
  constructor
  · intro h0 heq
    subst heq
    have hi := congrArg (fun x => x.getLsbD a) h0
    simp [regBit_getLsbD_aux ha] at hi
  · intro hne
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, regBit_getLsbD_aux ha, regBit_getLsbD_aux hb]
    by_cases hia : i = a
    · subst hia; simp [hne]
    · simp [hia]

theorem regBit_disj_of_ne_nat {a b : Nat} (ha : a < 32) (hb : b < 32) (hne : a ≠ b) :
    ((regBit a &&& regBit b) == 0) = true :=
  (regBit_disj_iff ha hb).mpr hne

@[simp] theorem regBit_bv5_disj_iff (a b : BitVec 5) :
    ((regBit a.toNat &&& regBit b.toNat) == 0) = true ↔ a ≠ b := by
  rw [regBit_disj_iff a.isLt b.isLt]
  constructor
  · intro hne heq; exact hne (congrArg BitVec.toNat heq)
  · intro hne heq; exact hne (BitVec.eq_of_toNat_eq heq)

@[simp] theorem regBit_x64_disj_iff (a b : ZellicX86.Reg) :
    ((regBit a.val &&& regBit b.val) == 0) = true ↔ a ≠ b := by
  rw [regBit_disj_iff (by omega) (by omega)]
  constructor
  · intro hne heq; exact hne (congrArg Fin.val heq)
  · intro hne heq; exact hne (Fin.ext heq)

@[simp] theorem flagsBit_eq_regBit31 : flagsBit = regBit 31 := rfl

@[simp] theorem flagsBit_disj_regBit {b : Nat} (hb : b < 31) :
    ((flagsBit &&& regBit b) == 0) = true :=
  regBit_disj_of_ne_nat (a := 31) (b := b) (by omega) (by omega) (by omega)

@[simp] theorem regBit_disj_flagsBit {b : Nat} (hb : b < 31) :
    ((regBit b &&& flagsBit) == 0) = true :=
  regBit_disj_of_ne_nat (a := b) (b := 31) (by omega) (by omega) (by omega)

@[simp] theorem flagsBit_disj_bv5 {g : BitVec 5} (hg : g ≠ 31#5) :
    ((flagsBit &&& regBit g.toNat) == 0) = true :=
  flagsBit_disj_regBit (by
    have hlt := g.isLt
    have hne : g.toNat ≠ 31 := fun h => hg (BitVec.eq_of_toNat_eq h)
    omega)

@[simp] theorem bv5_disj_flagsBit {g : BitVec 5} (hg : g ≠ 31#5) :
    ((regBit g.toNat &&& flagsBit) == 0) = true :=
  regBit_disj_flagsBit (by
    have hlt := g.isLt
    have hne : g.toNat ≠ 31 := fun h => hg (BitVec.eq_of_toNat_eq h)
    omega)

@[simp] theorem flagsBit_disj_x64Reg (g : ZellicX86.Reg) :
    ((flagsBit &&& regBit g.val) == 0) = true :=
  flagsBit_disj_regBit (by omega)

@[simp] theorem x64Reg_disj_flagsBit (g : ZellicX86.Reg) :
    ((regBit g.val &&& flagsBit) == 0) = true :=
  regBit_disj_flagsBit (by omega)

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

/-! ### 2.3 Zen 5 x86-64 `hostRegOf` / `hostReg` / Scratch / Flag Disjointness (`@[simp]`) -/

theorem x64_hostRegOf_eq_hostReg {r : UInt8} (hr : r.toNat < 10) :
    hostRegOf r = hostReg ⟨r.toNat, hr⟩ := by
  unfold hostRegOf; simp [hr]

@[simp] theorem x64_hostRegOf_ne_rax {r : UInt8} (hr : r.toNat < 10) : hostRegOf r ≠ rax :=
  forall_reg10 (P := fun x => hostRegOf x ≠ rax) (by decide) hr

@[simp] theorem x64_hostRegOf_ne_rcx {r : UInt8} (hr : r.toNat < 10) : hostRegOf r ≠ rcx :=
  forall_reg10 (P := fun x => hostRegOf x ≠ rcx) (by decide) hr

@[simp] theorem x64_hostRegOf_ne_rdx {r : UInt8} (hr : r.toNat < 10) : hostRegOf r ≠ rdx :=
  forall_reg10 (P := fun x => hostRegOf x ≠ rdx) (by decide) hr

@[simp] theorem x64_hostRegOf_ne_rsp {r : UInt8} (hr : r.toNat < 10) : hostRegOf r ≠ rsp :=
  forall_reg10 (P := fun x => hostRegOf x ≠ rsp) (by decide) hr

@[simp] theorem x64_hostRegOf_ne_rbp {r : UInt8} (hr : r.toNat < 10) : hostRegOf r ≠ rbp :=
  forall_reg10 (P := fun x => hostRegOf x ≠ rbp) (by decide) hr

@[simp] theorem x64_hostRegOf_ne_r15 {r : UInt8} (hr : r.toNat < 10) : hostRegOf r ≠ r15 :=
  forall_reg10 (P := fun x => hostRegOf x ≠ r15) (by decide) hr

theorem x64_hostRegOf_inj {a b : UInt8} (ha : a.toNat < 10) (hb : b.toNat < 10)
    (h : hostRegOf a = hostRegOf b) : a = b :=
  forall_reg10_2 (P := fun x y => hostRegOf x = hostRegOf y → x = y) (by decide) ha hb h

theorem x64_hostRegOf_ne_of_ne {a b : UInt8} (ha : a.toNat < 10) (hb : b.toNat < 10)
    (hne : a ≠ b) : hostRegOf a ≠ hostRegOf b :=
  fun h => hne (x64_hostRegOf_inj ha hb h)

@[simp] theorem x64_hostRegOf_disj_flagsBit {r : UInt8} (hr : r.toNat < 10) :
    ((regBit (hostRegOf r).val &&& flagsBit) == 0) = true :=
  forall_reg10_bool (P := fun x => (regBit (hostRegOf x).val &&& flagsBit) == 0) (by decide) hr

@[simp] theorem flagsBit_disj_x64_hostRegOf {r : UInt8} (hr : r.toNat < 10) :
    ((flagsBit &&& regBit (hostRegOf r).val) == 0) = true :=
  forall_reg10_bool (P := fun x => (flagsBit &&& regBit (hostRegOf x).val) == 0) (by decide) hr

@[simp] theorem x64_hostRegOf_disj_rax {r : UInt8} (hr : r.toNat < 10) :
    ((regBit (hostRegOf r).val &&& regBit rax.val) == 0) = true :=
  forall_reg10_bool (P := fun x => (regBit (hostRegOf x).val &&& regBit rax.val) == 0) (by decide) hr

@[simp] theorem rax_disj_x64_hostRegOf {r : UInt8} (hr : r.toNat < 10) :
    ((regBit rax.val &&& regBit (hostRegOf r).val) == 0) = true :=
  forall_reg10_bool (P := fun x => (regBit rax.val &&& regBit (hostRegOf x).val) == 0) (by decide) hr

@[simp] theorem x64_hostRegOf_disj_rcx {r : UInt8} (hr : r.toNat < 10) :
    ((regBit (hostRegOf r).val &&& regBit rcx.val) == 0) = true :=
  forall_reg10_bool (P := fun x => (regBit (hostRegOf x).val &&& regBit rcx.val) == 0) (by decide) hr

@[simp] theorem rcx_disj_x64_hostRegOf {r : UInt8} (hr : r.toNat < 10) :
    ((regBit rcx.val &&& regBit (hostRegOf r).val) == 0) = true :=
  forall_reg10_bool (P := fun x => (regBit rcx.val &&& regBit (hostRegOf x).val) == 0) (by decide) hr

@[simp] theorem x64_hostRegOf_disj_rdx {r : UInt8} (hr : r.toNat < 10) :
    ((regBit (hostRegOf r).val &&& regBit rdx.val) == 0) = true :=
  forall_reg10_bool (P := fun x => (regBit (hostRegOf x).val &&& regBit rdx.val) == 0) (by decide) hr

@[simp] theorem rdx_disj_x64_hostRegOf {r : UInt8} (hr : r.toNat < 10) :
    ((regBit rdx.val &&& regBit (hostRegOf r).val) == 0) = true :=
  forall_reg10_bool (P := fun x => (regBit rdx.val &&& regBit (hostRegOf x).val) == 0) (by decide) hr

@[simp] theorem x64_hostRegOf_disj_rsp {r : UInt8} (hr : r.toNat < 10) :
    ((regBit (hostRegOf r).val &&& regBit rsp.val) == 0) = true :=
  forall_reg10_bool (P := fun x => (regBit (hostRegOf x).val &&& regBit rsp.val) == 0) (by decide) hr

@[simp] theorem rsp_disj_x64_hostRegOf {r : UInt8} (hr : r.toNat < 10) :
    ((regBit rsp.val &&& regBit (hostRegOf r).val) == 0) = true :=
  forall_reg10_bool (P := fun x => (regBit rsp.val &&& regBit (hostRegOf x).val) == 0) (by decide) hr

@[simp] theorem x64_hostRegOf_disj_rbp {r : UInt8} (hr : r.toNat < 10) :
    ((regBit (hostRegOf r).val &&& regBit rbp.val) == 0) = true :=
  forall_reg10_bool (P := fun x => (regBit (hostRegOf x).val &&& regBit rbp.val) == 0) (by decide) hr

@[simp] theorem rbp_disj_x64_hostRegOf {r : UInt8} (hr : r.toNat < 10) :
    ((regBit rbp.val &&& regBit (hostRegOf r).val) == 0) = true :=
  forall_reg10_bool (P := fun x => (regBit rbp.val &&& regBit (hostRegOf x).val) == 0) (by decide) hr

@[simp] theorem x64_hostRegOf_disj_r15 {r : UInt8} (hr : r.toNat < 10) :
    ((regBit (hostRegOf r).val &&& regBit r15.val) == 0) = true :=
  forall_reg10_bool (P := fun x => (regBit (hostRegOf x).val &&& regBit r15.val) == 0) (by decide) hr

@[simp] theorem r15_disj_x64_hostRegOf {r : UInt8} (hr : r.toNat < 10) :
    ((regBit r15.val &&& regBit (hostRegOf r).val) == 0) = true :=
  forall_reg10_bool (P := fun x => (regBit r15.val &&& regBit (hostRegOf x).val) == 0) (by decide) hr

@[simp] theorem x64_hostRegOf_disj_scratch {r : UInt8} (hr : r.toNat < 10) :
    ((regBit (hostRegOf r).val &&& x64ScratchMask) == 0) = true :=
  forall_reg10_bool (P := fun x => (regBit (hostRegOf x).val &&& x64ScratchMask) == 0) (by decide) hr

@[simp] theorem x64ScratchMask_disj_x64_hostRegOf {r : UInt8} (hr : r.toNat < 10) :
    ((x64ScratchMask &&& regBit (hostRegOf r).val) == 0) = true :=
  forall_reg10_bool (P := fun x => (x64ScratchMask &&& regBit (hostRegOf x).val) == 0) (by decide) hr

theorem x64_hostRegOf_disj_of_ne {a b : UInt8} (ha : a.toNat < 10) (hb : b.toNat < 10)
    (hne : a ≠ b) : ((regBit (hostRegOf a).val &&& regBit (hostRegOf b).val) == 0) = true :=
  (regBit_x64_disj_iff (hostRegOf a) (hostRegOf b)).mpr (x64_hostRegOf_ne_of_ne ha hb hne)

@[simp] theorem x64_hostReg_disj_rax (i : Fin 10) :
    ((regBit (hostReg i).val &&& regBit rax.val) == 0) = true := by revert i; decide
@[simp] theorem rax_disj_x64_hostReg (i : Fin 10) :
    ((regBit rax.val &&& regBit (hostReg i).val) == 0) = true := by revert i; decide
@[simp] theorem x64_hostReg_disj_rcx (i : Fin 10) :
    ((regBit (hostReg i).val &&& regBit rcx.val) == 0) = true := by revert i; decide
@[simp] theorem rcx_disj_x64_hostReg (i : Fin 10) :
    ((regBit rcx.val &&& regBit (hostReg i).val) == 0) = true := by revert i; decide
@[simp] theorem x64_hostReg_disj_rdx (i : Fin 10) :
    ((regBit (hostReg i).val &&& regBit rdx.val) == 0) = true := by revert i; decide
@[simp] theorem rdx_disj_x64_hostReg (i : Fin 10) :
    ((regBit rdx.val &&& regBit (hostReg i).val) == 0) = true := by revert i; decide
@[simp] theorem x64_hostReg_disj_rsp (i : Fin 10) :
    ((regBit (hostReg i).val &&& regBit rsp.val) == 0) = true := by revert i; decide
@[simp] theorem rsp_disj_x64_hostReg (i : Fin 10) :
    ((regBit rsp.val &&& regBit (hostReg i).val) == 0) = true := by revert i; decide
@[simp] theorem x64_hostReg_disj_rbp (i : Fin 10) :
    ((regBit (hostReg i).val &&& regBit rbp.val) == 0) = true := by revert i; decide
@[simp] theorem rbp_disj_x64_hostReg (i : Fin 10) :
    ((regBit rbp.val &&& regBit (hostReg i).val) == 0) = true := by revert i; decide
@[simp] theorem x64_hostReg_disj_r15 (i : Fin 10) :
    ((regBit (hostReg i).val &&& regBit r15.val) == 0) = true := by revert i; decide
@[simp] theorem r15_disj_x64_hostReg (i : Fin 10) :
    ((regBit r15.val &&& regBit (hostReg i).val) == 0) = true := by revert i; decide
@[simp] theorem x64_hostReg_disj_scratch (i : Fin 10) :
    ((regBit (hostReg i).val &&& x64ScratchMask) == 0) = true := by revert i; decide
@[simp] theorem x64ScratchMask_disj_x64_hostReg (i : Fin 10) :
    ((x64ScratchMask &&& regBit (hostReg i).val) == 0) = true := by revert i; decide

theorem x64_hostReg_disj_of_ne {i j : Fin 10} (hne : i ≠ j) :
    ((regBit (hostReg i).val &&& regBit (hostReg j).val) == 0) = true :=
  (regBit_x64_disj_iff (hostReg i) (hostReg j)).mpr (hostReg_ne_of_ne hne)

/-- `Rflags.cond` preservation across any flags-disjoint `X64Frame`. -/
theorem X64Frame.rflags_cond {feat : ZellicX86.Features} {zones : ZoneMap}
    {regMod : UInt32} {zoneMod : UInt8} {s₁ s₂ : ZellicX86.State}
    (hf : X64Frame feat zones regMod zoneMod s₁ s₂)
    (cc : ZellicX86.Decode.Cond) (h0 : ((regMod &&& flagsBit) == 0) = true) :
    s₂.cpu.rflags.cond cc = s₁.cpu.rflags.cond cc := by
  rw [hf.flags h0]

end BitmaskAndRegAlgebra

/-! ## Part 3: Predicate-Transformer Weakest-Precondition (`Arm64Wp`, `X64Wp`) Combinators -/

section WpCombinators

/-- Weakest-precondition predicate transformer for `Arm64StepSpec` sequences:
    `Arm64Wp stepFn zones k regMod zoneMod Q s` asserts that stepping `k` times from `s`
    satisfies `Arm64Frame zones regMod zoneMod s s'` and postcondition `Q s'`. -/
def Arm64Wp (stepFn : ArmState → ArmState) (zones : ZoneMap)
    (steps : Nat) (regMod : UInt32) (zoneMod : UInt8)
    (Q : ArmState → Prop) (s : ArmState) : Prop :=
  Arm64Frame zones regMod zoneMod s (runSteps stepFn steps s) ∧
  Q (runSteps stepFn steps s)

namespace Arm64Wp

/-- Pack a WP proof back into a standard `Arm64StepSpec`. -/
theorem to_stepSpec {stepFn : ArmState → ArmState} {zones : ZoneMap}
    {k : Nat} {m : UInt32} {z : UInt8} {Pre : ArmState → Prop} {Post : ArmState → ArmState → Prop}
    (h : ∀ s, r .ERR s = .None → Pre s → Arm64Wp stepFn zones k m z (Post s) s) :
    Arm64StepSpec stepFn zones k m z Pre Post :=
  ⟨h⟩

/-- Zero-step WP return (`0` steps, `0` reg/zone footprint). -/
theorem done {stepFn : ArmState → ArmState} {zones : ZoneMap} {Q : ArmState → Prop} {s : ArmState}
    (herr : r .ERR s = .None) (hq : Q s) :
    Arm64Wp stepFn zones 0 0 0 Q s :=
  ⟨Arm64Frame.refl zones s herr, hq⟩

/-- Apply an `Arm64StepSpec` directly to discharge a terminal `Arm64Wp` goal. -/
theorem of_spec {stepFn : ArmState → ArmState} {zones : ZoneMap}
    {k : Nat} {m : UInt32} {z : UInt8}
    {Pre : ArmState → Prop} {Post : ArmState → ArmState → Prop} {Q : ArmState → Prop}
    {s : ArmState}
    (spec : Arm64StepSpec stepFn zones k m z Pre Post)
    (herr : r .ERR s = .None) (hpre : Pre s)
    (hk : ∀ s', Arm64Frame zones m z s s' → Post s s' → Q s') :
    Arm64Wp stepFn zones k m z Q s := by
  obtain ⟨hf, hp⟩ := spec.sound s herr hpre
  exact ⟨hf, hk _ hf hp⟩

/-- Monadic continuation-passing bind for `Arm64Wp` (zero manual intermediate `Post₁₂`!). -/
theorem bind {stepFn : ArmState → ArmState} {zones : ZoneMap}
    {k₁ k₂ : Nat} {m₁ m₂ : UInt32} {z₁ z₂ : UInt8}
    {Q₁ Q₂ : ArmState → Prop} {s : ArmState}
    (h₁ : Arm64Wp stepFn zones k₁ m₁ z₁ Q₁ s)
    (h₂ : ∀ s₁, Arm64Frame zones m₁ z₁ s s₁ → Q₁ s₁ → Arm64Wp stepFn zones k₂ m₂ z₂ Q₂ s₁) :
    Arm64Wp stepFn zones (k₁ + k₂) (m₁ ||| m₂) (z₁ ||| z₂) Q₂ s := by
  obtain ⟨hf₁, hq₁⟩ := h₁
  obtain ⟨hf₂, hq₂⟩ := h₂ (runSteps stepFn k₁ s) hf₁ hq₁
  unfold Arm64Wp
  rw [runSteps_add]
  exact ⟨hf₁.trans hf₂, hq₂⟩

/-- Step an `Arm64StepSpec` in front of a continuation `Arm64Wp` goal in 1 call! -/
theorem step {stepFn : ArmState → ArmState} {zones : ZoneMap}
    {k₁ k₂ : Nat} {m₁ m₂ : UInt32} {z₁ z₂ : UInt8}
    {Pre₁ : ArmState → Prop} {Post₁ : ArmState → ArmState → Prop} {Q : ArmState → Prop}
    {s : ArmState}
    (spec₁ : Arm64StepSpec stepFn zones k₁ m₁ z₁ Pre₁ Post₁)
    (herr : r .ERR s = .None) (hpre : Pre₁ s)
    (hcont : ∀ s₁, Arm64Frame zones m₁ z₁ s s₁ → Post₁ s s₁ →
      Arm64Wp stepFn zones k₂ m₂ z₂ Q s₁) :
    Arm64Wp stepFn zones (k₁ + k₂) (m₁ ||| m₂) (z₁ ||| z₂) Q s :=
  bind (spec₁.sound s herr hpre) hcont

/-- Step an `Arm64StepSpec` when the combined step count `k` or footprint `(m, z)` is stated in
    normalized/widened form (`k = k₁ + k₂`, `m₁ ||| m₂ ⊆ m`, `z₁ ||| z₂ ⊆ z`). -/
theorem step_weaken {stepFn : ArmState → ArmState} {zones : ZoneMap}
    {k k₁ k₂ : Nat} {m m₁ m₂ : UInt32} {z z₁ z₂ : UInt8}
    {Pre₁ : ArmState → Prop} {Post₁ : ArmState → ArmState → Prop} {Q : ArmState → Prop}
    {s : ArmState}
    (spec₁ : Arm64StepSpec stepFn zones k₁ m₁ z₁ Pre₁ Post₁)
    (herr : r .ERR s = .None) (hpre : Pre₁ s)
    (hk : k₁ + k₂ = k)
    (hm : (((m₁ ||| m₂) &&& m) == (m₁ ||| m₂)) = true)
    (hz : (((z₁ ||| z₂) &&& z) == (z₁ ||| z₂)) = true)
    (hcont : ∀ s₁, Arm64Frame zones m₁ z₁ s s₁ → Post₁ s s₁ →
      Arm64Wp stepFn zones k₂ m₂ z₂ Q s₁) :
    Arm64Wp stepFn zones k m z Q s := by
  subst hk
  obtain ⟨hf, hq⟩ := step spec₁ herr hpre hcont
  exact ⟨hf.weaken hm hz, hq⟩

/-- Widen the register/zone footprint and postcondition of an `Arm64Wp`. -/
theorem weaken {stepFn : ArmState → ArmState} {zones : ZoneMap}
    {k : Nat} {m₁ m₂ : UInt32} {z₁ z₂ : UInt8}
    {Q₁ Q₂ : ArmState → Prop} {s : ArmState}
    (h : Arm64Wp stepFn zones k m₁ z₁ Q₁ s)
    (hm : ((m₁ &&& m₂) == m₁) = true) (hz : ((z₁ &&& z₂) == z₁) = true)
    (hq : ∀ s', Arm64Frame zones m₁ z₁ s s' → Q₁ s' → Q₂ s') :
    Arm64Wp stepFn zones k m₂ z₂ Q₂ s :=
  ⟨h.1.weaken hm hz, hq _ h.1 h.2⟩

/-- Rewrite step count on an `Arm64Wp`. -/
theorem eq_steps {stepFn : ArmState → ArmState} {zones : ZoneMap}
    {k₁ k₂ : Nat} {m : UInt32} {z : UInt8} {Q : ArmState → Prop} {s : ArmState}
    (hk : k₁ = k₂) (h : Arm64Wp stepFn zones k₁ m z Q s) :
    Arm64Wp stepFn zones k₂ m z Q s :=
  hk ▸ h

end Arm64Wp

/-- Weakest-precondition predicate transformer for `X64StepSpec` sequences over `ZellicX86.Profile`. -/
def X64Wp (prof : ZellicX86.Profile) (zones : ZoneMap)
    (steps : Nat) (regMod : UInt32) (zoneMod : UInt8)
    (Q : ZellicX86.State → Prop) (s : ZellicX86.State) : Prop :=
  ExecSteps prof steps s (fun s' =>
    X64Frame prof.feat zones regMod zoneMod s s' ∧ Q s')

namespace X64Wp

/-- Pack an `X64Wp` proof back into a standard `X64StepSpec`. -/
theorem to_stepSpec {prof : ZellicX86.Profile} {zones : ZoneMap}
    {k : Nat} {m : UInt32} {z : UInt8}
    {Pre : ZellicX86.State → Prop} {Post : ZellicX86.State → ZellicX86.State → Prop}
    (h : ∀ s, s.cpu.rflags.tf = false → Pre s → X64Wp prof zones k m z (Post s) s) :
    X64StepSpec prof zones k m z Pre Post :=
  ⟨h⟩

/-- Zero-step x86-64 WP return (`0` steps, `0` reg/zone footprint). -/
theorem done {prof : ZellicX86.Profile} {zones : ZoneMap}
    {Q : ZellicX86.State → Prop} {s : ZellicX86.State}
    (htf : s.cpu.rflags.tf = false) (hq : Q s) :
    X64Wp prof zones 0 0 0 Q s :=
  ExecSteps.zero ⟨X64Frame.refl prof.feat zones s htf, hq⟩

/-- Apply an `X64StepSpec` directly to discharge a terminal `X64Wp` goal. -/
theorem of_spec {prof : ZellicX86.Profile} {zones : ZoneMap}
    {k : Nat} {m : UInt32} {z : UInt8}
    {Pre : ZellicX86.State → Prop} {Post : ZellicX86.State → ZellicX86.State → Prop}
    {Q : ZellicX86.State → Prop} {s : ZellicX86.State}
    (spec : X64StepSpec prof zones k m z Pre Post)
    (htf : s.cpu.rflags.tf = false) (hpre : Pre s)
    (hk : ∀ s', X64Frame prof.feat zones m z s s' → Post s s' → Q s') :
    X64Wp prof zones k m z Q s :=
  (spec.sound s htf hpre).mono fun _ ⟨hf, hp⟩ => ⟨hf, hk _ hf hp⟩

/-- Monadic continuation-passing bind for `X64Wp` universally across all `QuietOracle`s! -/
theorem bind {prof : ZellicX86.Profile} {zones : ZoneMap}
    {k₁ k₂ : Nat} {m₁ m₂ : UInt32} {z₁ z₂ : UInt8}
    {Q₁ Q₂ : ZellicX86.State → Prop} {s : ZellicX86.State}
    (h₁ : X64Wp prof zones k₁ m₁ z₁ Q₁ s)
    (h₂ : ∀ s₁, X64Frame prof.feat zones m₁ z₁ s s₁ → Q₁ s₁ → X64Wp prof zones k₂ m₂ z₂ Q₂ s₁) :
    X64Wp prof zones (k₁ + k₂) (m₁ ||| m₂) (z₁ ||| z₂) Q₂ s :=
  h₁.trans fun _ ⟨hf₁, hq₁⟩ =>
    (h₂ _ hf₁ hq₁).mono fun _ ⟨hf₂, hq₂⟩ => ⟨hf₁.trans hf₂, hq₂⟩

/-- Step an `X64StepSpec` in front of a continuation `X64Wp` goal in 1 call! -/
theorem step {prof : ZellicX86.Profile} {zones : ZoneMap}
    {k₁ k₂ : Nat} {m₁ m₂ : UInt32} {z₁ z₂ : UInt8}
    {Pre₁ : ZellicX86.State → Prop} {Post₁ : ZellicX86.State → ZellicX86.State → Prop}
    {Q : ZellicX86.State → Prop} {s : ZellicX86.State}
    (spec₁ : X64StepSpec prof zones k₁ m₁ z₁ Pre₁ Post₁)
    (htf : s.cpu.rflags.tf = false) (hpre : Pre₁ s)
    (hcont : ∀ s₁, X64Frame prof.feat zones m₁ z₁ s s₁ → Post₁ s s₁ →
      X64Wp prof zones k₂ m₂ z₂ Q s₁) :
    X64Wp prof zones (k₁ + k₂) (m₁ ||| m₂) (z₁ ||| z₂) Q s :=
  bind (spec₁.sound s htf hpre) hcont

/-- Step an `X64StepSpec` with normalized step count and widened register/zone footprint. -/
theorem step_weaken {prof : ZellicX86.Profile} {zones : ZoneMap}
    {k k₁ k₂ : Nat} {m m₁ m₂ : UInt32} {z z₁ z₂ : UInt8}
    {Pre₁ : ZellicX86.State → Prop} {Post₁ : ZellicX86.State → ZellicX86.State → Prop}
    {Q : ZellicX86.State → Prop} {s : ZellicX86.State}
    (spec₁ : X64StepSpec prof zones k₁ m₁ z₁ Pre₁ Post₁)
    (htf : s.cpu.rflags.tf = false) (hpre : Pre₁ s)
    (hk : k₁ + k₂ = k)
    (hm : (((m₁ ||| m₂) &&& m) == (m₁ ||| m₂)) = true)
    (hz : (((z₁ ||| z₂) &&& z) == (z₁ ||| z₂)) = true)
    (hcont : ∀ s₁, X64Frame prof.feat zones m₁ z₁ s s₁ → Post₁ s s₁ →
      X64Wp prof zones k₂ m₂ z₂ Q s₁) :
    X64Wp prof zones k m z Q s := by
  subst hk
  exact (step spec₁ htf hpre hcont).mono fun _ ⟨hf, hq⟩ => ⟨hf.weaken hm hz, hq⟩

/-- Widen the register/zone footprint and postcondition of an `X64Wp`. -/
theorem weaken {prof : ZellicX86.Profile} {zones : ZoneMap}
    {k : Nat} {m₁ m₂ : UInt32} {z₁ z₂ : UInt8}
    {Q₁ Q₂ : ZellicX86.State → Prop} {s : ZellicX86.State}
    (h : X64Wp prof zones k m₁ z₁ Q₁ s)
    (hm : ((m₁ &&& m₂) == m₁) = true) (hz : ((z₁ &&& z₂) == z₁) = true)
    (hq : ∀ s', X64Frame prof.feat zones m₁ z₁ s s' → Q₁ s' → Q₂ s') :
    X64Wp prof zones k m₂ z₂ Q₂ s :=
  h.mono fun _ ⟨hf, hq₁⟩ => ⟨hf.weaken hm hz, hq _ hf hq₁⟩

/-- Rewrite step count on an `X64Wp`. -/
theorem eq_steps {prof : ZellicX86.Profile} {zones : ZoneMap}
    {k₁ k₂ : Nat} {m : UInt32} {z : UInt8} {Q : ZellicX86.State → Prop} {s : ZellicX86.State}
    (hk : k₁ = k₂) (h : X64Wp prof zones k₁ m z Q s) :
    X64Wp prof zones k₂ m z Q s :=
  hk ▸ h

end X64Wp

end WpCombinators

/-! ## Part 4: `#trjitt_verify_axioms` Gates -/

#trjitt_verify_axioms uint8_toNat_toUInt8
#trjitt_verify_axioms fin_val_toUInt8_toNat
#trjitt_verify_axioms forall_u8_lt
#trjitt_verify_axioms forall_nat_lt
#trjitt_verify_axioms forall_reg11_bool
#trjitt_verify_axioms forall_reg11_2_bool
#trjitt_verify_axioms forall_reg11
#trjitt_verify_axioms forall_reg11_2
#trjitt_verify_axioms forall_reg10_bool
#trjitt_verify_axioms forall_reg10_2_bool
#trjitt_verify_axioms forall_reg10
#trjitt_verify_axioms forall_reg10_2
#trjitt_verify_axioms forall_bv5
#trjitt_verify_axioms u32_disj_comm
#trjitt_verify_axioms u32_disj_zero_left
#trjitt_verify_axioms u32_disj_zero_right
#trjitt_verify_axioms u32_disj_or_iff
#trjitt_verify_axioms u32_disj_or_right_iff
#trjitt_verify_axioms u32_disj_or_intro
#trjitt_verify_axioms u32_disj_or_right_intro
#trjitt_verify_axioms u32_sub_refl
#trjitt_verify_axioms u32_sub_zero_left
#trjitt_verify_axioms u32_sub_or_left_iff
#trjitt_verify_axioms u8_disj_comm
#trjitt_verify_axioms u8_disj_zero_left
#trjitt_verify_axioms u8_disj_zero_right
#trjitt_verify_axioms u8_disj_or_iff
#trjitt_verify_axioms u8_disj_or_right_iff
#trjitt_verify_axioms regBit_disj_iff
#trjitt_verify_axioms regBit_disj_of_ne_nat
#trjitt_verify_axioms regBit_bv5_disj_iff
#trjitt_verify_axioms regBit_x64_disj_iff
#trjitt_verify_axioms flagsBit_eq_regBit31
#trjitt_verify_axioms flagsBit_disj_regBit
#trjitt_verify_axioms regBit_disj_flagsBit
#trjitt_verify_axioms flagsBit_disj_bv5
#trjitt_verify_axioms bv5_disj_flagsBit
#trjitt_verify_axioms flagsBit_disj_x64Reg
#trjitt_verify_axioms x64Reg_disj_flagsBit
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
#trjitt_verify_axioms x64_hostRegOf_eq_hostReg
#trjitt_verify_axioms x64_hostRegOf_ne_rax
#trjitt_verify_axioms x64_hostRegOf_ne_rcx
#trjitt_verify_axioms x64_hostRegOf_ne_rdx
#trjitt_verify_axioms x64_hostRegOf_ne_rsp
#trjitt_verify_axioms x64_hostRegOf_ne_rbp
#trjitt_verify_axioms x64_hostRegOf_ne_r15
#trjitt_verify_axioms x64_hostRegOf_inj
#trjitt_verify_axioms x64_hostRegOf_ne_of_ne
#trjitt_verify_axioms x64_hostRegOf_disj_flagsBit
#trjitt_verify_axioms flagsBit_disj_x64_hostRegOf
#trjitt_verify_axioms x64_hostRegOf_disj_rax
#trjitt_verify_axioms rax_disj_x64_hostRegOf
#trjitt_verify_axioms x64_hostRegOf_disj_rcx
#trjitt_verify_axioms rcx_disj_x64_hostRegOf
#trjitt_verify_axioms x64_hostRegOf_disj_rdx
#trjitt_verify_axioms rdx_disj_x64_hostRegOf
#trjitt_verify_axioms x64_hostRegOf_disj_rsp
#trjitt_verify_axioms rsp_disj_x64_hostRegOf
#trjitt_verify_axioms x64_hostRegOf_disj_rbp
#trjitt_verify_axioms rbp_disj_x64_hostRegOf
#trjitt_verify_axioms x64_hostRegOf_disj_r15
#trjitt_verify_axioms r15_disj_x64_hostRegOf
#trjitt_verify_axioms x64_hostRegOf_disj_scratch
#trjitt_verify_axioms x64ScratchMask_disj_x64_hostRegOf
#trjitt_verify_axioms x64_hostRegOf_disj_of_ne
#trjitt_verify_axioms x64_hostReg_disj_rax
#trjitt_verify_axioms rax_disj_x64_hostReg
#trjitt_verify_axioms x64_hostReg_disj_rcx
#trjitt_verify_axioms rcx_disj_x64_hostReg
#trjitt_verify_axioms x64_hostReg_disj_rdx
#trjitt_verify_axioms rdx_disj_x64_hostReg
#trjitt_verify_axioms x64_hostReg_disj_rsp
#trjitt_verify_axioms rsp_disj_x64_hostReg
#trjitt_verify_axioms x64_hostReg_disj_rbp
#trjitt_verify_axioms rbp_disj_x64_hostReg
#trjitt_verify_axioms x64_hostReg_disj_r15
#trjitt_verify_axioms r15_disj_x64_hostReg
#trjitt_verify_axioms x64_hostReg_disj_scratch
#trjitt_verify_axioms x64ScratchMask_disj_x64_hostReg
#trjitt_verify_axioms x64_hostReg_disj_of_ne
#trjitt_verify_axioms X64Frame.rflags_cond
#trjitt_verify_axioms Arm64Wp.to_stepSpec
#trjitt_verify_axioms Arm64Wp.done
#trjitt_verify_axioms Arm64Wp.of_spec
#trjitt_verify_axioms Arm64Wp.bind
#trjitt_verify_axioms Arm64Wp.step
#trjitt_verify_axioms Arm64Wp.step_weaken
#trjitt_verify_axioms Arm64Wp.weaken
#trjitt_verify_axioms Arm64Wp.eq_steps
#trjitt_verify_axioms X64Wp.to_stepSpec
#trjitt_verify_axioms X64Wp.done
#trjitt_verify_axioms X64Wp.of_spec
#trjitt_verify_axioms X64Wp.bind
#trjitt_verify_axioms X64Wp.step
#trjitt_verify_axioms X64Wp.step_weaken
#trjitt_verify_axioms X64Wp.weaken
#trjitt_verify_axioms X64Wp.eq_steps

end Trjitt.Tactics.StepWp
