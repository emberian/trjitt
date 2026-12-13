import Lean
import Trjitt.AxiomGate
import Trjitt.Tactics.FrameSpec
import Trjitt.Backend.Arm64EmitCore
import Trjitt.Backend.X64EmitOps

/-!
# Universal `Fin 11` Reflection, Bitmask-Disjointness Algebra, WP Combinators & `trjitt_pull_frame` (`Trjitt.Tactics.StepWp`)

Eliminates manual multi-state `FrameSpec.seq` plumbing and 11-way `r.toNat = 0 ∨ ... ∨ 10` case splits
across ARMv8-A (`LNSym`) and Zen 5 x86-64 (`ZellicX86`) backend proofs (`0 sorry`, `0 bv_decide`,
`0 native_decide`, `0 Lean.ofReduceBool`, strictly `[propext, Classical.choice, Quot.sound]`):

1. **Universal `Fin 11` / `Fin 10` / `Reg` Finite-Domain Reflection & `trjitt_fin_reg` Tactic:**
   - `forall_reg11_bool`, `forall_reg11_2_bool`, `forall_reg11`, `forall_reg11_2`, `forall_reg10_bool`,
     `forall_reg10_2_bool`, `forall_u8_lt`, `forall_nat_lt`.
   - `trjitt_fin_reg`: reflects bounded `UInt8` / `Nat` register variables and `Fin k` indices in the goal
     to pure kernel `decide` in 1 line.
2. **`@[simp]` Bitmask-Disjointness & Register-Footprint Algebra:**
   - `u32_disj_or_iff`, `u32_disj_or_right_iff`, `u32_disj_comm`, `u8_disj_or_iff`,
     `regBit_bv5_disj_iff`, `regBit_x64_disj_iff`, `flagsBit_disj_gprOf`,
     `gprOf_ne_xTmp1`/`2`/`3`/`xCu`/`xCtx`/`xWin0`/`xWin1`/`xFrameTop`/`31`,
     `x64_hostRegOf_disj_*`, `x64_hostReg_disj_*`.
3. **Weakest-Precondition (`Arm64Wp`, `X64Wp`) Sequencing Combinators:**
   - Continuation-passing `Arm64Wp.step` / `Arm64Wp.bind` / `Arm64Wp.of_spec` / `Arm64Wp.to_stepSpec`
     and `X64Wp.step` / `X64Wp.bind` / `X64Wp.of_spec` / `X64Wp.to_stepSpec`: zero manual intermediate
     two-state `Post₁₂` tuples!
4. **Automated Frame-Pulling Tactic `trjitt_pull_frame`:**
   - Scans the local context for `Arm64Frame` (plus `BranchFrame`/`GprPcFrame`) and `X64Frame` edges
     and automatically pulls untouched `r (.GPR g) s2 → r (.GPR g) s1`,
     `ConditionHolds c s2 → ConditionHolds c s1`, `read_flag fl s2 → read_flag fl s1`,
     `s2.cpu.gpr.get g → s1.cpu.gpr.get g`, and `s2.cpu.rflags.cond cc → s1.cpu.rflags.cond cc`
     across multi-step frame chains whenever bitmask disjointness discharges.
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

/-! ## Part 4: `Lean.Elab.Tactic` Automation (`trjitt_fin_reg` & `trjitt_pull_frame`) -/

section StepWpTactics

open Lean Elab Tactic Meta

/-- Synthesize a pure-kernel `of_decide_eq_true` proof for a closed `Prop` (0 `native_decide`). -/
private def tryDecideProp? (prop : Expr) : MetaM (Option Expr) := do
  if prop.hasFVar || prop.hasMVar then return none
  let some decInst ← synthInstance? (← mkAppM ``Decidable #[prop]) | return none
  let decApp ← mkAppOptM ``Decidable.decide #[prop, decInst]
  let ok ← withTransparency .all (isDefEq decApp (mkConst ``Bool.true))
  if ok then
    let rflPf ← mkEqRefl (mkConst ``Bool.true)
    return some (← mkAppOptM ``of_decide_eq_true #[prop, decInst, rflPf])
  return none

/-- Synthesize a pure-kernel `rfl` proof of `b = true` for a closed `Bool` term, typed as `b = true`. -/
private def tryBoolRfl? (b : Expr) : MetaM (Option Expr) := do
  if b.hasFVar || b.hasMVar then return none
  let ok ← withTransparency .all (isDefEq b (mkConst ``Bool.true))
  if ok then
    return some (← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (← mkEq b (mkConst ``Bool.true)))
  return none

/-- Match `r.toNat < k` where `r` is an FVar of type `UInt8` and `k ≤ 32` is a concrete numeral. -/
private def matchUInt8Bound? (ty : Expr) : MetaM (Option (FVarId × Nat)) := do
  let ty ← instantiateMVars ty
  if ty.isAppOfArity ``LT.lt 4 then
    let lhs := ty.getAppArgs[2]!
    let rhs := ty.getAppArgs[3]!
    if lhs.isAppOfArity ``UInt8.toNat 1 then
      if let .fvar rId := lhs.getAppArgs[0]! then
        if let some k ← getNatValue? rhs then
          if k ≤ 32 then
            return some (rId, k)
  return none

/-- Match `n < k` where `n` is an FVar of type `Nat` and `k ≤ 32` is a concrete numeral. -/
private def matchNatBound? (ty : Expr) : MetaM (Option (FVarId × Nat)) := do
  let ty ← instantiateMVars ty
  if ty.isAppOfArity ``LT.lt 4 then
    let lhs := ty.getAppArgs[2]!
    let rhs := ty.getAppArgs[3]!
    if let .fvar nId := lhs then
      let nTy ← nId.getType
      if nTy.isConstOf ``Nat then
        if let some k ← getNatValue? rhs then
          if k ≤ 32 then
            return some (nId, k)
  return none

/-- Check if `ty` is a simple decidable relation (`≠`, `=`, `<`, `≤`, `Bool = true`) whose
    free variables are a subset of `allowed`. -/
private def isSimpleSideHyp (ty : Expr) (allowed : Array FVarId) : MetaM Bool := do
  if !(← isProp ty) then return false
  let hasDec := (← synthInstance? (← mkAppM ``Decidable #[ty])).isSome
  if !hasDec then return false
  let fvs := (collectFVars {} ty).fvarIds
  if fvs.isEmpty then return false
  return fvs.all (fun id => allowed.contains id)

/-- Core `MetaM` solver behind `trjitt_fin_reg`: reflects bounded `UInt8`/`Nat` register variables
    and small `Fin k` / `BitVec 5` variables appearing in the goal into `Fin k` quantifiers and
    discharges the resulting finite decidable proposition via pure-kernel `decide`! -/
private def solveFinRegMVar (mvarId : MVarId) : MetaM Bool := do
  let state ← saveState
  try
    let mvarId ← mvarId.withContext do
      let target ← instantiateMVars (← mvarId.getType)
      let goalFVars := (collectFVars {} target).fvarIds
      let lctx ← getLCtx
      -- 1. Find bounded UInt8 and Nat FVars appearing in the goal.
      let mut u8Bounds : Array (FVarId × Nat × FVarId) := #[]
      let mut natBounds : Array (FVarId × Nat × FVarId) := #[]
      let mut finVars : Array FVarId := #[]
      let mut bv5Vars : Array FVarId := #[]
      for fv in goalFVars do
        let ldecl := lctx.get! fv
        let fvTy ← instantiateMVars ldecl.type
        if fvTy.isAppOfArity ``Fin 1 then
          if let some k ← getNatValue? fvTy.getAppArgs[0]! then
            if k ≤ 32 then finVars := finVars.push fv
        else if fvTy.isAppOfArity ``BitVec 1 then
          if let some w ← getNatValue? fvTy.getAppArgs[0]! then
            if w == 5 then bv5Vars := bv5Vars.push fv
      for ldecl in lctx do
        if ldecl.isImplementationDetail then continue
        if let some (rId, k) ← matchUInt8Bound? ldecl.type then
          if goalFVars.contains rId && !u8Bounds.any (fun x => x.1 == rId) then
            u8Bounds := u8Bounds.push (rId, k, ldecl.fvarId)
        else if let some (nId, k) ← matchNatBound? ldecl.type then
          if goalFVars.contains nId && !natBounds.any (fun x => x.1 == nId) then
            natBounds := natBounds.push (nId, k, ldecl.fvarId)
      let trackedVars : Array FVarId :=
        u8Bounds.map (·.1) ++ natBounds.map (·.1) ++ finVars ++ bv5Vars
      -- 2. Find simple decidable side hypotheses (like `r0 ≠ r1`, `i ≠ j`) over `trackedVars`.
      let mut sideHyps : Array FVarId := #[]
      for ldecl in lctx do
        if ldecl.isImplementationDetail then continue
        let id := ldecl.fvarId
        if u8Bounds.any (fun x => x.2.2 == id) || natBounds.any (fun x => x.2.2 == id) then
          continue
        if trackedVars.contains id then continue
        let ty ← instantiateMVars ldecl.type
        if ← isSimpleSideHyp ty trackedVars then
          sideHyps := sideHyps.push id
      -- 3. Revert side hypotheses onto the goal so reflection abstracts them together with the goal.
      let (_, mvarId) ← mvarId.revert sideHyps
      let mut curMVar := mvarId
      -- 4. Reflect each bounded `UInt8` via `forall_u8_lt`.
      for (rId, k, hBoundId) in u8Bounds do
        curMVar ← curMVar.withContext do
          let tgt ← instantiateMVars (← curMVar.getType)
          let rExpr := mkFVar rId
          let pLam ← mkLambdaFVars #[rExpr] tgt
          let kExpr := mkNatLit k
          let finTy ← mkAppM ``Fin #[kExpr]
          let subGoalTy ← withLocalDeclD `i finTy fun i => do
            let iVal ← mkAppM ``Fin.val #[i]
            let iU8 ← mkAppM ``Nat.toUInt8 #[iVal]
            let body := pLam.beta #[iU8]
            mkForallFVars #[i] body
          let subMVar ← mkFreshExprSyntheticOpaqueMVar subGoalTy
          let pf ← mkAppOptM ``forall_u8_lt #[kExpr, pLam, subMVar, rExpr, mkFVar hBoundId]
          curMVar.assign pf
          return subMVar.mvarId!
      -- 5. Reflect each bounded `Nat` via `forall_nat_lt`.
      for (nId, k, hBoundId) in natBounds do
        curMVar ← curMVar.withContext do
          let tgt ← instantiateMVars (← curMVar.getType)
          let nExpr := mkFVar nId
          let pLam ← mkLambdaFVars #[nExpr] tgt
          let kExpr := mkNatLit k
          let finTy ← mkAppM ``Fin #[kExpr]
          let subGoalTy ← withLocalDeclD `i finTy fun i => do
            let iVal ← mkAppM ``Fin.val #[i]
            let body := pLam.beta #[iVal]
            mkForallFVars #[i] body
          let subMVar ← mkFreshExprSyntheticOpaqueMVar subGoalTy
          let pf ← mkAppOptM ``forall_nat_lt #[kExpr, pLam, subMVar, nExpr, mkFVar hBoundId]
          curMVar.assign pf
          return subMVar.mvarId!
      -- 6. Reflect each `BitVec 5` via `forall_bv5`.
      for gId in bv5Vars do
        curMVar ← curMVar.withContext do
          let tgt ← instantiateMVars (← curMVar.getType)
          let gExpr := mkFVar gId
          let pLam ← mkLambdaFVars #[gExpr] tgt
          let finTy ← mkAppM ``Fin #[mkNatLit 32]
          let subGoalTy ← withLocalDeclD `i finTy fun i => do
            let iVal ← mkAppM ``Fin.val #[i]
            let iBv ← mkAppM ``BitVec.ofNat #[mkNatLit 5, iVal]
            let body := pLam.beta #[iBv]
            mkForallFVars #[i] body
          let subMVar ← mkFreshExprSyntheticOpaqueMVar subGoalTy
          let pf ← mkAppOptM ``forall_bv5 #[pLam, subMVar, gExpr]
          curMVar.assign pf
          return subMVar.mvarId!
      -- 7. Revert any `Fin k` variables remaining in the goal.
      let (_, finalMVar) ← curMVar.revert finVars
      return finalMVar
    -- 8. Discharge the closed finite decidable goal via pure-kernel `of_decide_eq_true`.
    let closed ← mvarId.withContext do
      let tgt ← instantiateMVars (← mvarId.getType)
      if let some pf ← tryDecideProp? tgt then
        mvarId.assign pf
        return true
      return false
    if closed then
      return true
    else
      restoreState state
      return false
  catch _ =>
    restoreState state
    return false

/-- `trjitt_fin_reg`: discharges finite-domain register / bitmask goals (e.g., `gprOf r ≠ xTmp1`,
    `((flagsBit &&& regBit (gprOf r).toNat) == 0) = true`, `((condMacroMask dst &&& regBit (hostReg i).val) == 0) = true`)
    by reflecting bounded `UInt8`/`Nat`/`BitVec 5`/`Fin k` variables into `Fin k` quantifiers and
    closing with pure-kernel `decide` (`0 native_decide`, `0 bv_decide`). -/
elab "trjitt_fin_reg" : tactic => do
  let mvarId ← getMainGoal
  let ok ← solveFinRegMVar mvarId
  if ok then
    replaceMainGoal []
  else
    throwError "trjitt_fin_reg: could not discharge goal via Fin reflection + kernel decide"

/-! ### 4.2 Automated Frame-Pulling Tactic (`trjitt_pull_frame`) -/

private structure PullArmEdge where
  zones   : Expr
  regMod  : Expr
  zoneMod : Expr
  src     : Expr
  dst     : Expr
  proof   : Expr

private structure PullX64Edge where
  feat    : Expr
  zones   : Expr
  regMod  : Expr
  zoneMod : Expr
  src     : Expr
  dst     : Expr
  proof   : Expr

private def collectPullArmEdges : MetaM (Array PullArmEdge) := do
  let mut edges : Array PullArmEdge := #[]
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.isAppOfArity ``Arm64Frame 5 then
      let args := ty.getAppArgs
      if !(← isDefEq args[3]! args[4]!) then
        edges := edges.push {
          zones := args[0]!, regMod := args[1]!, zoneMod := args[2]!,
          src := args[3]!, dst := args[4]!, proof := ldecl.toExpr
        }
    else if ty.isAppOfArity ``BranchFrame 3 then
      let args := ty.getAppArgs
      if !(← isDefEq args[0]! args[1]!) then
        let defZ := mkConst ``defaultZoneMap
        let pf ← mkAppOptM ``Arm64Frame.of_branchFrame #[defZ, args[0]!, args[1]!, args[2]!, ldecl.toExpr]
        let regM ← mkAppM ``HOr.hOr #[mkConst ``arm64Tmp12Mask, mkConst ``flagsBit]
        let zeroZ ← mkAppOptM ``OfNat.ofNat #[mkConst ``UInt8, mkNatLit 0, none]
        edges := edges.push {
          zones := defZ, regMod := regM, zoneMod := zeroZ,
          src := args[0]!, dst := args[1]!, proof := pf
        }
    else if ty.isAppOfArity ``GprPcFrame 3 then
      let args := ty.getAppArgs
      if !(← isDefEq args[0]! args[1]!) then
        let defZ := mkConst ``defaultZoneMap
        let pf ← mkAppOptM ``Arm64Frame.of_gprPcFrame #[defZ, args[0]!, args[1]!, args[2]!, ldecl.toExpr]
        let zeroZ ← mkAppOptM ``OfNat.ofNat #[mkConst ``UInt8, mkNatLit 0, none]
        edges := edges.push {
          zones := defZ, regMod := mkConst ``flagsBit, zoneMod := zeroZ,
          src := args[0]!, dst := args[1]!, proof := pf
        }
  return edges

private def collectPullX64Edges : MetaM (Array PullX64Edge) := do
  let mut edges : Array PullX64Edge := #[]
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.isAppOfArity ``X64Frame 6 then
      let args := ty.getAppArgs
      if !(← isDefEq args[4]! args[5]!) then
        edges := edges.push {
          feat := args[0]!, zones := args[1]!, regMod := args[2]!, zoneMod := args[3]!,
          src := args[4]!, dst := args[5]!, proof := ldecl.toExpr
        }
  return edges

/-- Search local context for a proof of `r.toNat < k` (accepting any stronger `r.toNat < m` with `m ≤ k`). -/
private def findUInt8Lt? (r : Expr) (k : Nat) : MetaM (Option Expr) := do
  let rNat ← mkAppM ``UInt8.toNat #[r]
  let goalProp ← mkAppM ``LT.lt #[rNat, mkNatLit k]
  if let some pf ← tryDecideProp? goalProp then return some pf
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ← isDefEq ty goalProp then
      return some ldecl.toExpr
    if ty.isAppOfArity ``LT.lt 4 then
      if ← isDefEq ty.getAppArgs[2]! rNat then
        if let some m ← getNatValue? ty.getAppArgs[3]! then
          if m ≤ k then
            let leProp ← mkAppM ``LE.le #[mkNatLit m, mkNatLit k]
            if let some hle ← tryDecideProp? leProp then
              return some (← mkAppM ``Nat.lt_of_lt_of_le #[ldecl.toExpr, hle])
  return none

/-- Search local context for `a ≠ b` or `b ≠ a` (returning proof of `a ≠ b`). -/
private def findNeInCtx? (a b : Expr) : MetaM (Option Expr) := do
  let neProp ← mkAppM ``Ne #[a, b]
  if let some pf ← tryDecideProp? neProp then return some pf
  let neSym ← mkAppM ``Ne #[b, a]
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ← isDefEq ty neProp then
      return some ldecl.toExpr
    if ← isDefEq ty neSym then
      return some (← mkAppM ``Ne.symm #[ldecl.toExpr])
  return none

/-- Recursively synthesize a pure-kernel proof of `((a &&& b) == 0) = true` for `UInt32` masks,
    splitting `|||` trees first and closing leaves via kernel `rfl`, symbolic `gprOf`/`hostRegOf`/`flagsBit`
    lemmas, or `solveFinRegMVar` (`Fin` reflection + kernel `decide`)! -/
private partial def proveU32DisjSmart? (a b : Expr) (depth : Nat := 12) : MetaM (Option Expr) := do
  if depth == 0 then return none
  let a ← instantiateMVars a
  let b ← instantiateMVars b
  -- 1. Split `|||` on the left: `(x ||| y) &&& b == 0`
  if a.isAppOfArity ``HOr.hOr 6 then
    let x := a.getAppArgs[4]!
    let y := a.getAppArgs[5]!
    if let (some hx, some hy) := (← proveU32DisjSmart? x b (depth - 1),
                                  ← proveU32DisjSmart? y b (depth - 1)) then
      return some (← mkAppOptM ``u32_disj_or_intro #[x, y, b, hx, hy])
    return none
  -- 2. Split `|||` on the right: `a &&& (x ||| y) == 0`
  if b.isAppOfArity ``HOr.hOr 6 then
    let x := b.getAppArgs[4]!
    let y := b.getAppArgs[5]!
    if let (some hx, some hy) := (← proveU32DisjSmart? a x (depth - 1),
                                  ← proveU32DisjSmart? a y (depth - 1)) then
      return some (← mkAppOptM ``u32_disj_or_right_intro #[x, y, a, hx, hy])
    return none
  -- 3. Zero fast-path
  let zero32 ← mkAppOptM ``OfNat.ofNat #[mkConst ``UInt32, mkNatLit 0, none]
  if ← isDefEq a zero32 then
    return some (← mkAppM ``u32_disj_zero_left #[b])
  if ← isDefEq b zero32 then
    return some (← mkAppM ``u32_disj_zero_right #[a])
  -- 4. Build target `((a &&& b) == 0) = true`
  let andE ← mkAppM ``HAnd.hAnd #[a, b]
  let beqE ← mkAppM ``BEq.beq #[andE, zero32]
  -- 5. Closed ground bitmask: direct kernel `rfl`
  if let some pf ← tryBoolRfl? beqE then
    return some pf
  -- 6. Check if `a` or `b` is a `flagsBit` vs `regBit g`
  let tgtEq ← mkEq beqE (mkConst ``Bool.true)
  -- 7. Check direct hypothesis in context
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    if ← isDefEq ldecl.type tgtEq then
      return some ldecl.toExpr
  -- 8. Direct `regBit g1.toNat` vs `regBit g2.toNat` using `g1 ≠ g2` in context (for symbolic `BitVec 5`)
  if a.isAppOfArity ``regBit 1 && b.isAppOfArity ``regBit 1 then
    let aa := a.getAppArgs[0]!
    let bb := b.getAppArgs[0]!
    if aa.isAppOfArity ``BitVec.toNat 2 && bb.isAppOfArity ``BitVec.toNat 2 then
      let g1 := aa.getAppArgs[1]!
      let g2 := bb.getAppArgs[1]!
      if let some hne ← findNeInCtx? g1 g2 then
        let iffPf ← mkAppM ``regBit_bv5_disj_iff #[g1, g2]
        return some (← mkAppM ``Iff.mpr #[iffPf, hne])
    if aa.isAppOfArity ``Fin.val 2 && bb.isAppOfArity ``Fin.val 2 then
      let g1 := aa.getAppArgs[1]!
      let g2 := bb.getAppArgs[1]!
      if let some hne ← findNeInCtx? g1 g2 then
        let iffPf ← mkAppM ``regBit_x64_disj_iff #[g1, g2]
        return some (← mkAppM ``Iff.mpr #[iffPf, hne])
  -- 9. Direct `flagsBit` vs `regBit g.toNat` using `g ≠ 31#5` in context or `X64Reg`
  let isFlags (e : Expr) : MetaM Bool := do
    return e.isConstOf ``flagsBit || (← withTransparency .reducible (isDefEq e (mkConst ``flagsBit)))
  if (← isFlags a) && b.isAppOfArity ``regBit 1 then
    let bb := b.getAppArgs[0]!
    if bb.isAppOfArity ``BitVec.toNat 2 then
      let g := bb.getAppArgs[1]!
      let sp31 ← mkAppOptM ``OfNat.ofNat #[← mkAppM ``BitVec #[mkNatLit 5], mkNatLit 31, none]
      if let some hne ← findNeInCtx? g sp31 then
        return some (← mkAppM ``flagsBit_disj_bv5 #[hne])
    if bb.isAppOfArity ``Fin.val 2 then
      let g := bb.getAppArgs[1]!
      let gTy ← inferType g
      if ← isDefEq gTy (mkConst ``ZellicX86.Reg) then
        return some (← mkAppM ``flagsBit_disj_x64Reg #[g])
  if (← isFlags b) && a.isAppOfArity ``regBit 1 then
    let aa := a.getAppArgs[0]!
    if aa.isAppOfArity ``BitVec.toNat 2 then
      let g := aa.getAppArgs[1]!
      let sp31 ← mkAppOptM ``OfNat.ofNat #[← mkAppM ``BitVec #[mkNatLit 5], mkNatLit 31, none]
      if let some hne ← findNeInCtx? g sp31 then
        return some (← mkAppM ``bv5_disj_flagsBit #[hne])
    if aa.isAppOfArity ``Fin.val 2 then
      let g := aa.getAppArgs[1]!
      let gTy ← inferType g
      if ← isDefEq gTy (mkConst ``ZellicX86.Reg) then
        return some (← mkAppM ``x64Reg_disj_flagsBit #[g])
  -- 10. Direct `gprOf r1` vs `gprOf r2` / `hostRegOf r1` vs `hostRegOf r2`
  if a.isAppOfArity ``regBit 1 && b.isAppOfArity ``regBit 1 then
    let aa := a.getAppArgs[0]!
    let bb := b.getAppArgs[0]!
    if aa.isAppOfArity ``BitVec.toNat 2 && bb.isAppOfArity ``BitVec.toNat 2 then
      let g1 := aa.getAppArgs[1]!
      let g2 := bb.getAppArgs[1]!
      if g1.isAppOfArity ``gprOf 1 && g2.isAppOfArity ``gprOf 1 then
        let r1 := g1.getAppArgs[0]!
        let r2 := g2.getAppArgs[0]!
        if let (some hr1, some hr2, some hne) := (← findUInt8Lt? r1 11, ← findUInt8Lt? r2 11, ← findNeInCtx? r1 r2) then
          return some (← mkAppM ``gprOf_disj_gprOf_of_ne #[hr1, hr2, hne])
  -- 11. General `Fin` reflection + kernel `decide` fallback (handles `gprOf`, `hostReg`, `hostRegOf`,
  --     `condMacroMask`, `u128MacroMask`, `arm64Tmp12Mask`, `x64ScratchMask`, etc.!)
  let mvar ← mkFreshExprSyntheticOpaqueMVar tgtEq
  if ← solveFinRegMVar mvar.mvarId! then
    return some (← instantiateMVars mvar)
  return none

/-- Try to synthesize a frame-pull equality `lhs = rhs` for a single candidate subterm `e`. -/
private def tryPullTerm? (armEdges : Array PullArmEdge) (x64Edges : Array PullX64Edge) (e : Expr) :
    MetaM (Option Expr) := do
  -- 1. ARM64 `r (.GPR g) s2`
  if e.isAppOfArity ``r 2 then
    let fld := e.getAppArgs[0]!
    let st := e.getAppArgs[1]!
    if fld.isAppOfArity ``StateField.GPR 1 then
      let g := fld.getAppArgs[0]!
      let sp31 ← mkAppOptM ``OfNat.ofNat #[← mkAppM ``BitVec #[mkNatLit 5], mkNatLit 31, none]
      for edge in armEdges do
        if ← isDefEq edge.dst st then
          if ← isDefEq g sp31 then
            return some (← mkAppM ``Arm64Frame.sp #[edge.proof])
          let gNat ← mkAppM ``BitVec.toNat #[g]
          let gBit ← mkAppM ``regBit #[gNat]
          if let some hDisj ← proveU32DisjSmart? edge.regMod gBit then
            return some (← mkAppM ``Arm64Frame.gpr #[edge.proof, g, hDisj])
  -- 2. ARM64 `ConditionHolds c s2`
  if e.isAppOfArity ``ConditionHolds 2 then
    let c := e.getAppArgs[0]!
    let st := e.getAppArgs[1]!
    for edge in armEdges do
      if ← isDefEq edge.dst st then
        if let some hDisj ← proveU32DisjSmart? edge.regMod (mkConst ``flagsBit) then
          return some (← mkAppM ``Arm64Frame.condHolds #[edge.proof, c, hDisj])
  -- 3. ARM64 `read_flag fl s2`
  if e.isAppOfArity ``read_flag 2 then
    let fl := e.getAppArgs[0]!
    let st := e.getAppArgs[1]!
    for edge in armEdges do
      if ← isDefEq edge.dst st then
        if let some hDisj ← proveU32DisjSmart? edge.regMod (mkConst ``flagsBit) then
          return some (← mkAppM ``Arm64Frame.read_flag #[edge.proof, fl, hDisj])
  -- 4. x86-64 `s2.cpu.gpr.get g`
  if e.isAppOfArity ``ZellicX86.Gprs.get 2 then
    let gprObj := e.getAppArgs[0]!
    let g := e.getAppArgs[1]!
    if gprObj.isAppOfArity ``ZellicX86.Cpu.gpr 1 then
      let cpuObj := gprObj.getAppArgs[0]!
      if cpuObj.isAppOfArity ``ZellicX86.State.cpu 1 then
        let st := cpuObj.getAppArgs[0]!
        for edge in x64Edges do
          if ← isDefEq edge.dst st then
            let gVal ← mkAppM ``Fin.val #[g]
            let gBit ← mkAppM ``regBit #[gVal]
            if let some hDisj ← proveU32DisjSmart? edge.regMod gBit then
              return some (← mkAppM ``X64Frame.gpr #[edge.proof, g, hDisj])
  -- 5. x86-64 `s2.cpu.rflags.cond cc`
  if e.isAppOfArity ``ZellicX86.Rflags.cond 2 then
    let rfObj := e.getAppArgs[0]!
    let cc := e.getAppArgs[1]!
    if rfObj.isAppOfArity ``ZellicX86.Cpu.rflags 1 then
      let cpuObj := rfObj.getAppArgs[0]!
      if cpuObj.isAppOfArity ``ZellicX86.State.cpu 1 then
        let st := cpuObj.getAppArgs[0]!
        for edge in x64Edges do
          if ← isDefEq edge.dst st then
            if let some hDisj ← proveU32DisjSmart? edge.regMod (mkConst ``flagsBit) then
              return some (← mkAppM ``X64Frame.rflags_cond #[edge.proof, cc, hDisj])
  return none

/-- Is `ty` a frame/spec metadata declaration that `trjitt_pull_frame` should leave untouched? -/
private def isFrameDeclType (ty : Expr) : Bool :=
  ty.isAppOfArity ``Arm64Frame 5 ||
  ty.isAppOfArity ``X64Frame 6 ||
  ty.isAppOfArity ``BranchFrame 3 ||
  ty.isAppOfArity ``GprPcFrame 3 ||
  ty.isAppOfArity ``Arm64StepSpec 7 ||
  ty.isAppOfArity ``X64StepSpec 7

/-- Collect all closed candidate pullable subexpressions inside `root`. -/
private def collectCandidateTerms (root : Expr) : Array Expr := Id.run do
  let mut out : Array Expr := #[]
  let mut seen : Std.HashSet Expr := {}
  let rec visit (e : Expr) (out : Array Expr) (seen : Std.HashSet Expr) :
      Array Expr × Std.HashSet Expr :=
    if e.hasLooseBVars || seen.contains e then (out, seen)
    else
      let seen := seen.insert e
      let isCand :=
        e.isAppOfArity ``r 2 ||
        e.isAppOfArity ``ConditionHolds 2 ||
        e.isAppOfArity ``read_flag 2 ||
        e.isAppOfArity ``ZellicX86.Gprs.get 2 ||
        e.isAppOfArity ``ZellicX86.Rflags.cond 2
      let out := if isCand then out.push e else out
      match e with
      | .app f a =>
        let (out, seen) := visit f out seen
        visit a out seen
      | .lam _ t b _ =>
        let (out, seen) := visit t out seen
        visit b out seen
      | .forallE _ t b _ =>
        let (out, seen) := visit t out seen
        visit b out seen
      | .letE _ t v b _ =>
        let (out, seen) := visit t out seen
        let (out, seen) := visit v out seen
        visit b out seen
      | .mdata _ b => visit b out seen
      | .proj _ _ b => visit b out seen
      | _ => (out, seen)
  return (visit root out seen).1

/-- Core `TacticM` engine for `trjitt_pull_frame`: iteratively pulls untouched registers/flags
    backwards across `Arm64Frame` and `X64Frame` chains in both the goal and non-frame hypotheses. -/
def runTrjittPullFrame (includeHyps : Bool := true) : TacticM Unit := do
  let mut failed : Std.HashSet Expr := {}
  for _ in [0 : 48] do
    let mvarId ← getMainGoal
    let (pullEq?, newFailed) ← mvarId.withContext do
      let mut locFailed := failed
      let armEdges ← collectPullArmEdges
      let x64Edges ← collectPullX64Edges
      if armEdges.isEmpty && x64Edges.isEmpty then return (none, locFailed)
      -- Gather candidate terms from goal first, then non-frame hypotheses
      let target ← instantiateMVars (← mvarId.getType)
      let mut cands := collectCandidateTerms target
      if includeHyps then
        let lctx ← getLCtx
        for ldecl in lctx do
          if ldecl.isImplementationDetail || ldecl.isLet then continue
          let ty ← instantiateMVars ldecl.type
          if isFrameDeclType ty then continue
          if !(← isProp ty) then continue
          cands := cands ++ collectCandidateTerms ty
      for c in cands do
        if locFailed.contains c then continue
        if let some eqPf ← tryPullTerm? armEdges x64Edges c then
          return (some (c, eqPf), locFailed)
        else
          locFailed := locFailed.insert c
      return (none, locFailed)
    failed := newFailed
    let some (cand, eqPf) := pullEq? | break
    -- Apply `eqPf` to the goal and (if `includeHyps`) to all non-frame propositional hypotheses
    let mut changed := false
    let mut curMVar ← getMainGoal
    -- Rewrite in goal
    let goalRes? ← curMVar.withContext do
      try
        let tgt ← instantiateMVars (← curMVar.getType)
        let res ← curMVar.rewrite tgt eqPf
        if !(← isDefEq res.eNew tgt) then
          return some res
        return none
      catch _ => return none
    if let some res := goalRes? then
      curMVar ← curMVar.replaceTargetEq res.eNew res.eqProof
      changed := true
    -- Rewrite in non-frame propositional hypotheses
    if includeHyps then
      let hypIds : Array FVarId ← curMVar.withContext do
        let mut ids : Array FVarId := #[]
        let lctx ← getLCtx
        for ldecl in lctx do
          if ldecl.isImplementationDetail || ldecl.isLet then continue
          let ty ← instantiateMVars ldecl.type
          if isFrameDeclType ty then continue
          if !(← isProp ty) then continue
          ids := ids.push ldecl.fvarId
        return ids
      for fid in hypIds do
        let hypRes? ← curMVar.withContext do
          let some ldecl := (← getLCtx).find? fid | return none
          let ty ← instantiateMVars ldecl.type
          try
            let res ← curMVar.rewrite ty eqPf
            if !(← isDefEq res.eNew ty) then
              return some res
            return none
          catch _ => return none
        if let some res := hypRes? then
          let replaceRes ← curMVar.replaceLocalDecl fid res.eNew res.eqProof
          curMVar := replaceRes.mvarId
          changed := true
    replaceMainGoal [curMVar]
    if !changed then
      failed := failed.insert cand

/-- `trjitt_pull_frame`: scans the local context for `Arm64Frame` and `X64Frame` hypotheses and
    automatically pulls untouched `r (.GPR g) s2 → r (.GPR g) s1`,
    `ConditionHolds c s2 → ConditionHolds c s1`, `read_flag fl s2 → read_flag fl s1`,
    `s2.cpu.gpr.get g → s1.cpu.gpr.get g`, and `s2.cpu.rflags.cond cc → s1.cpu.rflags.cond cc`
    across multi-step frame chains in the goal and non-frame hypotheses. -/
elab "trjitt_pull_frame" : tactic => runTrjittPullFrame true

/-- Goal-only variant of `trjitt_pull_frame` (leaves all local hypotheses untouched). -/
elab "trjitt_pull_frame_goal" : tactic => runTrjittPullFrame false

end StepWpTactics

/-! ## Part 5: Self-Contained Smoke Tests & `#trjitt_verify_axioms` Gates -/

section SelfTests

/-- Smoke test 1: `trjitt_fin_reg` discharges 1- and 2-register `Fin 11` / `Fin 10` disjointness
    obligations in 1 line with zero manual 11-way splits. -/
theorem test_trjitt_fin_reg_arm64_and_x64
    (r0 r1 : UInt8) (hr0 : r0.toNat < 11) (hr1 : r1.toNat < 11) (hne : r0 ≠ r1)
    (d0 d1 : UInt8) (hd0 : d0.toNat < 10) (hd1 : d1.toNat < 10) (hdne : d0 ≠ d1) :
    (((regBit xTmp1.toNat ||| flagsBit) &&& regBit (gprOf r0).toNat) == 0) = true ∧
    ((regBit (gprOf r0).toNat &&& regBit (gprOf r1).toNat) == 0) = true ∧
    ((x64ScratchMask &&& regBit (hostRegOf d0).val) == 0) = true ∧
    ((regBit (hostRegOf d0).val &&& regBit (hostRegOf d1).val) == 0) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> trjitt_fin_reg

/-- Smoke test 2: 3-step `csel64`-shaped ARM64 sequence proved via `Arm64Wp.step` + `trjitt_pull_frame`
    in 6 lines (replacing 40 lines of manual `hf1.gpr ... (u32_and_disj_or ...)` and 11-way splits!). -/
theorem test_arm64_wp_pull_frame_csel3
    (stepFn : ArmState → ArmState) (zones : ZoneMap)
    (r0 r1 r2 r3 : UInt8)
    (hr0 : r0.toNat < 11) (hr2 : r2.toNat < 11) (hr3 : r3.toNat < 11)
    (armCond : BitVec 4) (condPred : BitVec 64 → Bool) (refund : Bool → BitVec 64)
    (sp1 : Arm64StepSpec stepFn zones 2 (regBit xTmp1.toNat ||| flagsBit) 0
      (fun _ => True)
      (fun s s1 => ConditionHolds armCond s1 = condPred (r (.GPR (gprOf r1)) s)))
    (sp2 : Arm64StepSpec stepFn zones 1 (regBit (gprOf r0).toNat) 0
      (fun _ => True)
      (fun s1 s2 => r (.GPR (gprOf r0)) s2 =
        if ConditionHolds armCond s1 then r (.GPR (gprOf r2)) s1 else r (.GPR (gprOf r3)) s1))
    (sp3 : Arm64StepSpec stepFn zones 2 (regBit xCu.toNat ||| regBit xTmp2.toNat) 0
      (fun _ => True)
      (fun s2 s3 => r (.GPR xCu) s3 = r (.GPR xCu) s2 + refund (ConditionHolds armCond s2))) :
    Arm64StepSpec stepFn zones (2 + (1 + 2))
      ((regBit xTmp1.toNat ||| flagsBit) ||| (regBit (gprOf r0).toNat ||| (regBit xCu.toNat ||| regBit xTmp2.toNat)))
      (0 ||| (0 ||| 0))
      (fun _ => True)
      (fun s s' =>
        r (.GPR (gprOf r0)) s' =
          (if condPred (r (.GPR (gprOf r1)) s) then r (.GPR (gprOf r2)) s else r (.GPR (gprOf r3)) s) ∧
        r (.GPR xCu) s' = r (.GPR xCu) s + refund (condPred (r (.GPR (gprOf r1)) s))) := by
  apply Arm64Wp.to_stepSpec
  intro s herr _
  refine Arm64Wp.step sp1 herr trivial fun s1 hf1 hcd1 => ?_
  refine Arm64Wp.step sp2 hf1.err trivial fun s2 hf2 hrd2 => ?_
  refine Arm64Wp.of_spec sp3 hf2.err trivial fun s3 hf3 hcu3 => ?_
  trjitt_pull_frame
  exact ⟨by rw [hrd2, hcd1], by rw [hcu3, hcd1]⟩

/-- Smoke test 3: 3-step Zen 5 x86-64 conditional-CU sequence proved via `X64Wp.step` + `trjitt_pull_frame`
    (pulling untouched `s.cpu.gpr.get (hostRegOf ...)`, including across `dst ≠ src` write, and `s.cpu.rflags.cond cc`!). -/
theorem test_x64_wp_pull_frame_cond2
    (prof : ZellicX86.Profile) (zones : ZoneMap)
    (dst src : UInt8) (hdst : dst.toNat < 10) (hsrc : src.toNat < 10) (hne : dst ≠ src)
    (cc : ZellicX86.Decode.Cond) (pred : BitVec 64 → Bool) (refund : Bool → BitVec 64)
    (sp1 : X64StepSpec prof zones 1 (regBit rax.val ||| flagsBit) 0
      (fun _ => True)
      (fun s s1 => s1.cpu.rflags.cond cc = pred (s.cpu.gpr.get (hostRegOf src))))
    (sp2 : X64StepSpec prof zones 1 (regBit (hostRegOf dst).val) 0
      (fun _ => True)
      (fun s1 s2 => s2.cpu.gpr.get (hostRegOf dst) =
        if s1.cpu.rflags.cond cc then s1.cpu.gpr.get (hostRegOf src) else 0#64))
    (sp3 : X64StepSpec prof zones 1 (regBit x64Cu.val ||| regBit rax.val) 0
      (fun _ => True)
      (fun s2 s3 => s3.cpu.gpr.get x64Cu = s2.cpu.gpr.get x64Cu + refund (s2.cpu.rflags.cond cc))) :
    X64StepSpec prof zones (1 + (1 + 1))
      ((regBit rax.val ||| flagsBit) ||| (regBit (hostRegOf dst).val ||| (regBit x64Cu.val ||| regBit rax.val)))
      (0 ||| (0 ||| 0))
      (fun _ => True)
      (fun s s' =>
        s'.cpu.gpr.get (hostRegOf dst) =
          (if pred (s.cpu.gpr.get (hostRegOf src)) then s.cpu.gpr.get (hostRegOf src) else 0#64) ∧
        s'.cpu.gpr.get (hostRegOf src) = s.cpu.gpr.get (hostRegOf src) ∧
        s'.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu + refund (pred (s.cpu.gpr.get (hostRegOf src)))) := by
  apply X64Wp.to_stepSpec
  intro s htf _
  refine X64Wp.step sp1 htf trivial fun s1 hf1 hcd1 => ?_
  refine X64Wp.step sp2 hf1.tf trivial fun s2 hf2 hrd2 => ?_
  refine X64Wp.of_spec sp3 hf2.tf trivial fun s3 hf3 hcu3 => ?_
  trjitt_pull_frame
  exact ⟨by rw [hrd2, hcd1], rfl, by rw [hcu3, hcd1]⟩

/-- Smoke test 4: `read_flag` pulling across `Arm64Frame` (all 4 NZCV flags). -/
theorem test_arm64_pull_read_flag
    (zones : ZoneMap) (r0 : UInt8) (hr0 : r0.toNat < 11) (s0 s1 : ArmState)
    (hf : Arm64Frame zones (regBit (gprOf r0).toNat ||| regBit xTmp1.toNat) 0 s0 s1)
    (hn : read_flag .N s0 = 1#1) (hz : read_flag .Z s0 = 0#1) :
    read_flag .N s1 = 1#1 ∧ read_flag .Z s1 = 0#1 := by
  trjitt_pull_frame
  exact ⟨hn, hz⟩

end SelfTests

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
#trjitt_verify_axioms test_trjitt_fin_reg_arm64_and_x64
#trjitt_verify_axioms test_arm64_wp_pull_frame_csel3
#trjitt_verify_axioms test_x64_wp_pull_frame_cond2
#trjitt_verify_axioms test_arm64_pull_read_flag

end Trjitt.Tactics.StepWp
