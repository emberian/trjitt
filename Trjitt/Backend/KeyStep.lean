-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64PubkeyCold
import Trjitt.Backend.X64ProgramSim

/-!
# The guest's step over a comparison of two keys

`key_took`: with sixteen units and every word in memory the guest goes to one of two slots and writes no register. `key_lands`: a block starts at either, or the program ends there.
Nothing here speaks of a target.
-/

namespace Trjitt.Backend.KeyStep

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.PlanFlow Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64OpSimWinMacro (pkIdx pkAddr guest_pubkey pkTaken pkTarget)
open Trjitt.Backend.X64ColdMacro (keyAddr Cacheless)
open Trjitt.Backend.X64BlockRun (Took)

set_option autoImplicit false

variable {ir : PackedIrProg} {sys : SyscallHandler}

/-- Where the comparison at `pc` goes. -/
def keyDest (pc : Nat) (a1 : UInt32) (taken : Bool) : Nat := if taken then pkTarget pc 16 a1 else pc + 16

theorem key_took {st : PackedIrState} {wa wb r2 r3 w3 t3 w1 t1 : UInt8} {a0 a1 : UInt32} {a b : Reg} {oa ob : Int16} {da db : UInt16} (hg : ir.cfg.enableStackFrameGaps = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .pubkeyEqBranch 16 0 0 wa wb r2 r3 a0 a1) (h3 : ir.getSlot (st.vm.pc + 3) = .fastWinLoad w3 .b8 t3 a oa da)
    (h1 : ir.getSlot (st.vm.pc + 1) = .fastWinLoad w1 .b8 t1 b ob db) (hpc : st.vm.pc < ir.numSlots) (hc : st.coldMidBlock = false) (hw : st.win0 = none ∧ st.win1 = none) (h16 : 16 ≤ st.vm.cu.toInt)
    (ok : ∀ j, j < 8 → st.vm.mem.loadWithCfg ir.cfg .b8 (keyAddr st.vm a b (oa.toInt - 8) ob.toInt j) ≠ none) {eq : Bool}
    (heq : eq = true ↔ ∀ k, k < 4 → st.vm.mem.loadWithCfg ir.cfg .b8 (keyAddr st.vm a b (oa.toInt - 8) ob.toInt (2 * k)) = st.vm.mem.loadWithCfg ir.cfg .b8 (keyAddr st.vm a b (oa.toInt - 8) ob.toInt (2 * k + 1))) :
    Took ir sys 16 st { st with vm := { st.vm with cu := st.vm.cu - 16, pc := keyDest st.vm.pc a1 (if r2 != 0 then !eq else eq) } } := by
  have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega
  have hwin : ∀ ws, st.getWin ws = none := fun ws => by unfold PackedIrState.getWin; split <;> first | exact hw.1 | exact hw.2
  obtain ⟨v, hv⟩ : ∃ v : Nat → UInt64, ∀ j, j < 8 → st.vm.mem.loadWithCfg ir.cfg .b8 (keyAddr st.vm a b (oa.toInt - 8) ob.toInt j) = some (v j) :=
    ⟨fun j => (st.vm.mem.loadWithCfg ir.cfg .b8 (keyAddr st.vm a b (oa.toInt - 8) ob.toInt j)).getD 0, fun j hj => by
      cases e : st.vm.mem.loadWithCfg ir.cfg .b8 (keyAddr st.vm a b (oa.toInt - 8) ob.toInt j) with
      | none => exact absurd e (ok j hj)
      | some v => simp only [e, Option.getD_some]⟩
  have e := guest_pubkey (sys := sys) (a := fun k => v (2 * k)) (b := fun k => v (2 * k + 1)) hcu hpc hc hop h3 h1 hg
    (fun k hk => by
      have := hv (2 * k) (by omega)
      unfold keyAddr pkAddr at this
      rw [ite_eq_left (by omega), show 2 * k / 2 = k by omega] at this; exact this)
    (fun k hk => by
      have := hv (2 * k + 1) (by omega)
      unfold keyAddr pkAddr at this
      rw [ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega] at this; exact this)
    (fun lw h => by rw [hwin] at h; cases h) (fun lw h => by rw [hwin] at h; cases h)
  have taken : pkTaken (r2 != 0) (fun k => v (2 * k)) (fun k => v (2 * k + 1)) = if r2 != 0 then !eq else eq := by
    have : ((v (2 * 0) == v (2 * 0 + 1)) && (v (2 * 1) == v (2 * 1 + 1)) && (v (2 * 2) == v (2 * 2 + 1)) && (v (2 * 3) == v (2 * 3 + 1))) = eq := by
      rw [Bool.eq_iff_iff, heq]
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ k hk
        rw [hv _ (by omega), hv _ (by omega)]
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> simp only [*]
      · intro h
        have g := fun k (hk : k < 4) => Option.some.inj ((hv (2 * k) (by omega)).symm.trans ((h k hk).trans (hv (2 * k + 1) (by omega))))
        exact ⟨⟨⟨g 0 (by decide), g 1 (by decide)⟩, g 2 (by decide)⟩, g 3 (by decide)⟩
    unfold pkTaken
    dsimp only
    rw [this]
  rw [taken, ite_self, show Ir.decodeMacroCu 0 = 16 from rfl] at e
  unfold stepMacroCond at e
  dsimp only at e
  rw [ite_eq_right (by show ¬ st.vm.cu.toInt < ((16 : Nat) : Int); omega), ite_eq_right (by decide)] at e
  obtain ⟨vm, w0, w1', cold⟩ := st
  obtain ⟨e0, e1⟩ := hw
  dsimp only at e0 e1 hc
  subst e0 e1 hc
  exact .inr ⟨_, e, by decide⟩

/-- **Where it lands.** -/
theorem key_lands (wf : TargetIrWf ir) {s e pc : Nat} (B : Bounds ir s e) (F : HeadsWf ir) (hs : Reach.Strides ir s pc) (hlt : pc < e) {wa wb r2 r3 : UInt8} {a0 a1 : UInt32}
    (hop : ir.getSlot pc = .macroOp .pubkeyEqBranch 16 0 0 wa wb r2 r3 a0 a1) (taken : Bool) :
    (keyDest pc a1 taken = ir.numSlots ∨ keyDest pc a1 taken < ir.numSlots ∧ hotLeader ir (keyDest pc a1 taken)) ∧ keyDest pc a1 taken ∈ Reach.starts ir pc (ir.getSlot pc) := by
  have hmem : keyDest pc a1 taken ∈ Reach.starts ir pc (ir.getSlot pc) := by
    rw [hop]
    show _ ∈ [pkTarget pc 16 a1, pc + 16]
    unfold keyDest
    cases taken <;> simp
  refine ⟨?_, hmem⟩
  have hok := wf.operands pc (Nat.lt_of_lt_of_le hlt B.le)
  rw [hop] at hok
  simp only [IrOpView.operandOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hle : keyDest pc a1 taken ≤ ir.numSlots := by
    unfold keyDest
    cases taken
    · exact hok.1.2
    · exact Nat.le_of_lt hok.2
  rcases Nat.lt_or_eq_of_le hle with h | h
  · exact .inr ⟨h, B.lands F hs hlt (by rw [hop]; rfl) hmem h⟩
  · exact .inl h

#trjitt_verify_axioms key_took
#trjitt_verify_axioms key_lands

end Trjitt.Backend.KeyStep
