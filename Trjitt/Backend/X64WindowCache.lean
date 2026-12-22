import Trjitt.Backend.X64BlockRun
import Trjitt.Backend.ColdPath
import Trjitt.Ir.FrameBounds

/-!
# The guest's window cache

Only `checkedWindow` fills it. A run of a program without one never has a window cached (`Cacheless.reach`), so its paired loads and
stores are two ordinary accesses (`pair_plain`, `storePair_plain`).
-/

namespace Trjitt.Backend.X64ColdMacro

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.X64BlockRun

/-! ## The window cache -/

/-- The program never checks a window. -/
def Windowless (p : PackedIrProg) : Prop := ∀ q ws wr b o n, p.getSlot q ≠ .checkedWindow ws wr b o n

/-- A program that never checks a window never has one cached. -/
def Cacheless (p : PackedIrProg) (st : PackedIrState) : Prop := Windowless p → st.win0 = none ∧ st.win1 = none

theorem Cacheless.getWin {p : PackedIrProg} {st : PackedIrState} (h : Cacheless p st) (hp : Windowless p) (ws : UInt8) : st.getWin ws = none := by
  obtain ⟨h0, h1⟩ := h hp
  unfold PackedIrState.getWin
  split
  · exact h0
  · first | exact h1 | (split <;> first | exact h1 | rfl)

/-- Behind the last slot there is nothing. -/
theorem slot_beyond {p : PackedIrProg} (hw : PackedIrWf p) {k : Nat} (h : p.numSlots ≤ k) : p.getSlot k = .empty := by
  have hr : p.getSlotRaw k = (0, 0) := by
    unfold PackedIrProg.getSlotRaw
    dsimp only
    rw [ite_eq_right (by have := hw.slotsSize; omega)]
  unfold PackedIrProg.getSlot; rw [hr]; decide +kernel

/-- `Windowless`. -/
def windowlessB (p : PackedIrProg) : Bool :=
  (List.range p.numSlots).all fun q => match p.getSlot q with
    | .checkedWindow .. => false
    | _ => true

theorem windowlessB_sound {p : PackedIrProg} (hw : PackedIrWf p) (h : windowlessB p = true) : Windowless p := fun q ws wr b o n e => by
  by_cases hq : q < p.numSlots
  · have := List.all_eq_true.mp h q (List.mem_range.mpr hq)
    rw [e] at this; cases this
  · rw [slot_beyond hw (Nat.le_of_not_lt hq)] at e; cases e

def outEmpty : PackedStepOutcome → Prop
  | .cont st | .contSpan _ st _ => st.win0 = none ∧ st.win1 = none
  | _ => True

theorem macroCond_empty {st next : PackedIrState} {c : Nat} {f : Nat → Nat} (h : next.win0 = none ∧ next.win1 = none) :
    outEmpty (stepMacroCond st c f next) := by
  unfold stepMacroCond; dsimp only
  repeat' split
  all_goals first | exact trivial | exact h

theorem macroFault_empty {st : PackedIrState} {k : Nat} {c : ExitCode} {v : VmState} {m : Nat → GuestMem} : outEmpty (stepMacroFaultAt st k c v m) := by
  unfold stepMacroFaultAt; dsimp only
  repeat' split
  all_goals exact trivial

theorem pairCold_empty {p : PackedIrProg} {st : PackedIrState} {r1 r2 : UInt8} {n : Nat} (h : st.win0 = none ∧ st.win1 = none) :
    outEmpty (stepWinStorePairCold p st r1 r2 n) := by
  unfold stepWinStorePairCold
  split
  · dsimp only
    split
    · exact trivial
    · split
      · exact trivial
      · split
        · exact macroFault_empty
        · exact h
  · exact trivial

theorem op_empty (p : PackedIrProg) (sys : SyscallHandler) {op : IrOpView} (ho : ∀ ws wr b o n, op ≠ .checkedWindow ws wr b o n) {st : PackedIrState}
    {k : Bool} (h : st.win0 = none ∧ st.win1 = none) : outEmpty (stepOpView p sys op st k) := by
  obtain ⟨vm, w0, w1, cold⟩ := st
  obtain ⟨rfl, rfl⟩ : w0 = none ∧ w1 = none := h
  cases op with
  | checkedWindow ws wr b o n => exact absurd rfl (ho ws wr b o n)
  | macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 =>
    show outEmpty (stepMacroOp p _ kind sp ct ca r0 r1 r2 r3 a0 a1)
    cases kind <;> unfold stepMacroOp <;> dsimp only <;> (try unfold stepMacroFixed) <;> (repeat' split) <;>
      first
        | exact macroCond_empty ⟨rfl, rfl⟩
        | exact macroFault_empty
        | exact trivial
        | exact ⟨rfl, rfl⟩
        | exact pairCold_empty ⟨rfl, rfl⟩
  | nop c => exact macroCond_empty ⟨rfl, rfl⟩
  | _ =>
    simp only [stepOpView]
    (repeat' split) <;> first
      | exact trivial
      | exact ⟨rfl, rfl⟩

theorem step_empty {p : PackedIrProg} (sys : SyscallHandler) (hp : Windowless p) {st : PackedIrState}
    (h : st.win0 = none ∧ st.win1 = none) : outEmpty (stepPackedIr p sys st) := by
  unfold stepPackedIr
  repeat' split
  all_goals first
    | exact trivial
    | exact op_empty p sys (by rename_i i _; cases i <;> simp [IrOpView.ofInsn]) h
    | exact op_empty p sys (hp _) h

theorem Cacheless.took {p : PackedIrProg} {sys : SyscallHandler} {st st' : PackedIrState} {c : Nat} (h : Cacheless p st) (t : Took p sys c st st') :
    Cacheless p st' := fun hp => by
  have := step_empty sys hp (h hp)
  rcases t with ⟨e, -⟩ | ⟨_, e, -⟩ <;> rw [e] at this <;> exact this

theorem Cacheless.reach {p : PackedIrProg} {sys : SyscallHandler} {vm : VmState} {st : PackedIrState} (h : PackedReach p sys { vm := vm } st) :
    Cacheless p st := fun hp => by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | cont _ e ih => have := step_empty sys hp ih; rw [e] at this; exact this
  | contSpan _ e ih => have := step_empty sys hp ih; rw [e] at this; exact this

/-! ## The paired load -/

/-- What a paired load does with the two words it found and their addresses. -/
def pairOut (cfg : AgaveConfig) (st : PackedIrState) (r1 r2 : UInt8) : Option UInt64 × Option UInt64 × UInt64 × UInt64 → PackedStepOutcome
  | (v1, v2, a1, a2) => match v1 with
    | none => .halt .accessViolation (loadFaultVm cfg { st.vm with cu := st.vm.cu - 1 } .b8 a1)
    | some v1 =>
      if st.vm.cu.toInt < 2 then .halt .outOfCompute { st.vm.setReg r1 v1 with cu := 0, pc := st.vm.pc + 1 } else
      match v2 with
      | none => stepMacroFaultAt st 1 .accessViolation (loadFaultVm cfg { st.vm.setReg r1 v1 with cu := st.vm.cu - 2, pc := st.vm.pc + 1 } .b8 a2)
      | some v2 => .contSpan 1 ({ st with vm := { st.vm with cu := st.vm.cu - 2 } }.setReg2 r1 v1 r2 v2 (st.vm.pc + 2))
          fun _ => { st.vm.setReg r1 v1 with cu := st.vm.cu - 1, pc := st.vm.pc + 1 }

theorem pair_form (p : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState) (ws r1 r2 r3 : UInt8) (a0 a1 : UInt32) :
    ∃ x, stepOpView p sys (.macroOp .winLoadPair64 2 2 2 ws r1 r2 r3 a0 a1) st false = pairOut p.cfg st r1 r2 x := by
  exact ⟨_, rfl⟩

/-- Without a cached window the two words are read at their guest addresses. -/
theorem pair_plain {p : PackedIrProg} {st : PackedIrState} {ws r1 r2 r3 ws' t base : UInt8} {a0 a1 : UInt32} {off : Int16} {dt : UInt16}
    (hw : st.getWin ws = none) (ht : p.getSlot (st.vm.pc + 1) = .fastWinLoad ws' .b8 t base off dt) (sys : SyscallHandler) :
    stepOpView p sys (.macroOp .winLoadPair64 2 2 2 ws r1 r2 r3 a0 a1) st false = pairOut p.cfg st r1 r2
      (st.vm.mem.loadWithCfg p.cfg .b8 (st.vm.getReg base + sextInt64 (off.toInt - 8)),
        st.vm.mem.loadWithCfg p.cfg .b8 (st.vm.getReg base + sextInt64 off.toInt),
        st.vm.getReg base + sextInt64 (off.toInt - 8), st.vm.getReg base + sextInt64 off.toInt) := by
  show stepMacroOp p st .winLoadPair64 2 2 2 ws r1 r2 r3 a0 a1 = _
  unfold stepMacroOp
  simp only [hw, ht, ite_self]
  unfold pairOut
  cases st.vm.mem.loadWithCfg p.cfg .b8 (st.vm.getReg base + sextInt64 (off.toInt - 8)) <;> rfl

/-- A pair that goes on wrote its two registers and charged two units. -/
theorem pair_took {p : PackedIrProg} {sys : SyscallHandler} {st st' : PackedIrState} {ws r1 r2 r3 : UInt8} {a0 a1 : UInt32}
    (h : stepOpView p sys (.macroOp .winLoadPair64 2 2 2 ws r1 r2 r3 a0 a1) st false = .cont st' ∨
      ∃ d sh, stepOpView p sys (.macroOp .winLoadPair64 2 2 2 ws r1 r2 r3 a0 a1) st false = .contSpan d st' sh) :
    ∃ v1 v2, st' = PackedIrState.setReg2 { st with vm := { st.vm with cu := st.vm.cu - 2 } } r1 v1 r2 v2 (st.vm.pc + 2) ∧
      ∃ sh, stepOpView p sys (.macroOp .winLoadPair64 2 2 2 ws r1 r2 r3 a0 a1) st false = .contSpan 1 st' sh := by
  obtain ⟨⟨x1, x2, b1, b2⟩, e⟩ := pair_form p sys st ws r1 r2 r3 a0 a1
  rw [e] at h ⊢
  cases x1 with
  | none => rcases h with h | ⟨_, _, h⟩ <;> cases h
  | some v1 =>
    unfold pairOut at h ⊢
    dsimp only at h ⊢
    by_cases h2 : st.vm.cu.toInt < 2
    · rw [ite_eq_left h2] at h; rcases h with h | ⟨_, _, h⟩ <;> cases h
    rw [ite_eq_right h2] at h ⊢
    cases x2 with
    | none =>
      dsimp only at h
      unfold stepMacroFaultAt at h
      rw [ite_eq_right (by show ¬ st.vm.cu.toInt < _; omega), ite_eq_right (by decide)] at h
      rcases h with h | ⟨_, _, h⟩ <;> cases h
    | some v2 =>
      rcases h with h | ⟨_, _, h⟩
      · cases h
      · injection h with e1 e2 e3
        exact ⟨v1, v2, e2.symm, _, by rw [← e2]⟩

/-! ## The paired store -/

/-- What a paired store does at the guest addresses `a1` and `a2`. -/
def storePairOut (cfg : AgaveConfig) (st : PackedIrState) (r1 r2 : UInt8) (a1 a2 : UInt64) : PackedStepOutcome :=
  match st.vm.mem.storeWithCfg cfg .b8 a1 (st.vm.getReg r1) with
  | none => .halt .accessViolation (storeFaultVm cfg { st.vm with cu := st.vm.cu - 1 } .b8 a1)
  | some m1 =>
    if st.vm.cu.toInt < 2 then .halt .outOfCompute { st.vm with cu := 0, pc := st.vm.pc + 1, mem := m1 } else
    match m1.storeWithCfg cfg .b8 a2 (st.vm.getReg r2) with
    | none => stepMacroFaultAt st 1 .accessViolation (storeFaultVm cfg { st.vm with cu := st.vm.cu - 2, pc := st.vm.pc + 1, mem := m1 } .b8 a2) fun _ => m1
    | some m2 => .contSpan 1 { st with vm := { st.vm with cu := st.vm.cu - 2, pc := st.vm.pc + 2, mem := m2 } }
        fun _ => { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1, mem := m1 }

theorem storePairCold_eq {p : PackedIrProg} {st : PackedIrState} {r1 r2 ws' t base : UInt8} {off : Int16} {dt : UInt16}
    (ht : p.getSlot (st.vm.pc + 1) = .fastWinStoreReg ws' .b8 base t off dt) :
    stepWinStorePairCold p st r1 r2 (st.vm.pc + 2) = storePairOut p.cfg st r1 r2
      (st.vm.getReg base + sextInt64 (off.toInt - 8)) (st.vm.getReg base + sextInt64 off.toInt) := by
  unfold stepWinStorePairCold
  rw [ht]
  rfl

/-- Without a cached window the two words are written at their guest addresses. -/
theorem storePair_plain {p : PackedIrProg} {st : PackedIrState} {ws r1 r2 r3 ws' t base : UInt8} {a0 a1 : UInt32} {off : Int16} {dt : UInt16}
    (hw : st.getWin ws = none) (ht : p.getSlot (st.vm.pc + 1) = .fastWinStoreReg ws' .b8 base t off dt) (sys : SyscallHandler) :
    stepOpView p sys (.macroOp .winStorePair64 2 2 2 ws r1 r2 r3 a0 a1) st false = storePairOut p.cfg st r1 r2
      (st.vm.getReg base + sextInt64 (off.toInt - 8)) (st.vm.getReg base + sextInt64 off.toInt) := by
  rw [← storePairCold_eq ht]
  show stepMacroOp p st .winStorePair64 2 2 2 ws r1 r2 r3 a0 a1 = _
  unfold stepMacroOp
  simp only [hw, ite_self]
  rfl

/-- A pair that goes on wrote memory without moving a region, and charged two units. -/
theorem storePair_took {p : PackedIrProg} {sys : SyscallHandler} {st st' : PackedIrState} {ws r1 r2 r3 : UInt8} {a0 a1 : UInt32}
    (h : stepOpView p sys (.macroOp .winStorePair64 2 2 2 ws r1 r2 r3 a0 a1) st false = .cont st' ∨
      ∃ d sh, stepOpView p sys (.macroOp .winStorePair64 2 2 2 ws r1 r2 r3 a0 a1) st false = .contSpan d st' sh) :
    ∃ m', ExtMemLayoutEq st.vm.mem m' ∧ st' = { st with vm := { st.vm with cu := st.vm.cu - 2, pc := st.vm.pc + 2, mem := m' } } ∧
      ∃ sh, stepOpView p sys (.macroOp .winStorePair64 2 2 2 ws r1 r2 r3 a0 a1) st false = .contSpan 1 st' sh := by
  have two : ¬ st.vm.cu.toInt < 2 → ¬ st.vm.cu.toInt < ((1 + 1 : Nat) : Int) := fun h => by omega
  have cold : ∀ o, o = stepWinStorePairCold p st r1 r2 (st.vm.pc + 2) → (o = .cont st' ∨ ∃ d sh, o = .contSpan d st' sh) →
      ∃ m', ExtMemLayoutEq st.vm.mem m' ∧ st' = { st with vm := { st.vm with cu := st.vm.cu - 2, pc := st.vm.pc + 2, mem := m' } } ∧
        ∃ sh, o = .contSpan 1 st' sh := by
    rintro o rfl h
    unfold stepWinStorePairCold at h ⊢
    split at h
    · dsimp only at h ⊢
      split at h
      · rcases h with h | ⟨_, _, h⟩ <;> cases h
      · rename_i m1 h1
        split at h
        · rcases h with h | ⟨_, _, h⟩ <;> cases h
        · rename_i hf
          split at h
          · unfold stepMacroFaultAt at h
            rw [ite_eq_right (two hf), ite_eq_right (by decide)] at h
            rcases h with h | ⟨_, _, h⟩ <;> cases h
          · rename_i m2 h2
            rcases h with h | ⟨_, _, h⟩
            · cases h
            · injection h with e1 e2 e3
              refine ⟨m2, extMemLayoutEq_trans (extMemLayoutEq_guestMem_storeWithCfg h1) (extMemLayoutEq_guestMem_storeWithCfg h2), e2.symm, ?_⟩
              rw [ite_eq_right hf, ← e2]
              exact ⟨_, rfl⟩
    · rcases h with h | ⟨_, _, h⟩ <;> cases h
  change stepMacroOp p st .winStorePair64 2 2 2 ws r1 r2 r3 a0 a1 = .cont st' ∨
    ∃ d sh, stepMacroOp p st .winStorePair64 2 2 2 ws r1 r2 r3 a0 a1 = .contSpan d st' sh at h
  show ∃ m', _ ∧ _ ∧ ∃ sh, stepMacroOp p st .winStorePair64 2 2 2 ws r1 r2 r3 a0 a1 = .contSpan 1 st' sh
  unfold stepMacroOp at h ⊢
  dsimp only at h ⊢
  cases hw : (if p.cfg.enableStackFrameGaps = true then none else st.getWin ws) with
  | none => rw [hw] at h; exact cold _ rfl h
  | some lw =>
    rw [hw] at h
    dsimp only at h ⊢
    by_cases hs : (lw.writable && decide (a0.toNat + 16 ≤ lw.span)) = true
    · rw [ite_eq_left hs] at h ⊢
      by_cases hf : st.vm.cu.toInt < 2
      · rw [ite_eq_left hf] at h; rcases h with h | ⟨_, _, h⟩ <;> cases h
      · rw [ite_eq_right hf] at h ⊢
        rcases h with h | ⟨_, _, h⟩
        · cases h
        · injection h with e1 e2 e3
          refine ⟨_, ?_, e2.symm, _, by rw [← e2]⟩
          exact extMemLayoutEq_trans (extMemLayoutEq_writeRegionBytes _ _ _ .b8 _) (extMemLayoutEq_writeRegionBytes _ _ _ .b8 _)
    · rw [ite_eq_right hs] at h ⊢
      exact cold _ rfl h

#trjitt_verify_axioms storePair_plain
#trjitt_verify_axioms storePair_took
#trjitt_verify_axioms Cacheless.reach
#trjitt_verify_axioms pair_plain
#trjitt_verify_axioms pair_took
#trjitt_verify_axioms windowlessB_sound

end Trjitt.Backend.X64ColdMacro
