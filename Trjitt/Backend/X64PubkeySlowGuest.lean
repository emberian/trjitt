import Trjitt.Backend.X64OpSimWinMacroSlow

/-!
# The guest side of `pubkeyEqBranch` at a faulting load

Word `j` of the two keys, counted in the order the replaced instructions load them, is the load at
slot `pkIdx j`. `guest_pubkey_fault`: when it is the first to fail, the macro step is the fault of
that slot.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64OpSimWinMacro
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64RunKit Trjitt.Backend.X64CondBranch
open Trjitt.Backend.X64OpSim Trjitt.Backend.X64OpSimMacro
open Trjitt.Backend.X64OpSimTrap (FaultStubEntry)
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimMem
open Trjitt.Backend.X64SlowSite Trjitt.Backend.X64SlowExec Trjitt.Backend.X64OpSimSlow
open Trjitt.Backend.X64OpSimRaw
open Trjitt.Backend.X64StoreFault (Is St Keep)
open Trjitt.Backend.Arm64SliceSim (wrote stepPackedIr_hot)

/-! ## The guest at a fault -/

/-- The replaced load of word `j`, counted in program order: left and right words alternate. -/
def pkIdx : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 7 | 5 => 8 | 6 => 11 | _ => 12

/-- The address of word `j`. -/
def pkAddr (x y : UInt64) (j : Nat) : UInt64 :=
  (if j % 2 = 0 then x else y) + UInt64.ofNat (8 * (j / 2))

theorem pkAddr_zero (x y : UInt64) : pkAddr x y 0 = x := UInt64.add_zero x

theorem pkAddr_one (x y : UInt64) : pkAddr x y 1 = y := UInt64.add_zero y

theorem pkIdx_lt {j : Nat} (h : j < 8) : pkIdx j ≤ 12 := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> subst h <;> decide

section Guest

variable {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}

theorem guest_pubkey_fault {span cuT cuA wsA wsB r2 r3 wa wb ta tb : UInt8} {a0 a1 : UInt32}
    {offA offB : Int16} {dA dB : UInt16} {bA bB : Sbpf.Reg} {j : Nat} (hj : j < 8)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .pubkeyEqBranch span cuT cuA wsA wsB r2 r3 a0 a1)
    (hinA : ir.getSlot (st.vm.pc + 3) = .fastWinLoad wa .b8 ta bA offA dA)
    (hinB : ir.getSlot (st.vm.pc + 1) = .fastWinLoad wb .b8 tb bB offB dB)
    (hg : ir.cfg.enableStackFrameGaps = false)
    (hw : st.getWin wsA = none ∨ st.getWin wsB = none) (v : Nat → UInt64)
    (hok : ∀ i, i < j → st.vm.mem.loadWithCfg ir.cfg .b8 (pkAddr
      (st.vm.getReg bA + sextInt64 (offA.toInt - 8)) (st.vm.getReg bB + sextInt64 offB.toInt) i) =
        some (v i))
    (hbad : st.vm.mem.loadWithCfg ir.cfg .b8 (pkAddr
      (st.vm.getReg bA + sextInt64 (offA.toInt - 8)) (st.vm.getReg bB + sextInt64 offB.toInt) j) =
        none) :
    stepPackedIr ir sys st = stepMacroFaultAt { st with coldMidBlock := false } (pkIdx j)
      .accessViolation (loadFaultVm ir.cfg
        { st.vm with
          cu := st.vm.cu - Int64.ofInt (pkIdx j + 1 : Nat)
          pc := st.vm.pc + pkIdx j } .b8 (pkAddr
          (st.vm.getReg bA + sextInt64 (offA.toInt - 8)) (st.vm.getReg bB + sextInt64 offB.toInt) j))
      := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  show stepMacroOp ir { st with coldMidBlock := false } .pubkeyEqBranch span cuT cuA wsA wsB r2 r3
    a0 a1 = _
  have hgwA : PackedIrState.getWin { st with coldMidBlock := false } wsA = st.getWin wsA := rfl
  have hgwB : PackedIrState.getWin { st with coldMidBlock := false } wsB = st.getWin wsB := rfl
  unfold stepMacroOp
  simp only [hg, Bool.false_eq_true, ↓reduceIte, hgwA, hgwB]
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  have L : ∀ i, i < j → st.vm.mem.loadWithCfg ir.cfg .b8 ((if i % 2 = 0 then
      st.vm.getReg bA + sextInt64 (offA.toInt - 8) else st.vm.getReg bB + sextInt64 offB.toInt) +
        UInt64.ofNat (8 * (i / 2))) = some (v i) := hok
  have B : st.vm.mem.loadWithCfg ir.cfg .b8 ((if j % 2 = 0 then
      st.vm.getReg bA + sextInt64 (offA.toInt - 8) else st.vm.getReg bB + sextInt64 offB.toInt) +
        UInt64.ofNat (8 * (j / 2))) = none := hbad
  cases hwA : st.getWin wsA <;> cases hwB : st.getWin wsB <;>
    first
    | (exfalso; rcases hw with h | h
       · rw [hwA] at h; cases h
       · rw [hwB] at h; cases h)
    | skip
  all_goals
    rcases hc with h | h | h | h | h | h | h | h <;> subst h <;>
    (try have l0 := L 0 (by decide)) <;> (try have l1 := L 1 (by decide)) <;>
    (try have l2 := L 2 (by decide)) <;> (try have l3 := L 3 (by decide)) <;>
    (try have l4 := L 4 (by decide)) <;> (try have l5 := L 5 (by decide)) <;>
    (try have l6 := L 6 (by decide)) <;>
    simp only [Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, ↓reduceIte, Nat.zero_mod, Nat.zero_div,
      Nat.mul_zero, Nat.one_ne_zero, Nat.mul_one] at * <;>
    simp only [hinA, hinB, *] <;>
    first | rfl | (rw [pkAddr_zero]; rfl) | (rw [pkAddr_one]; rfl)

end Guest

#trjitt_verify_axioms guest_pubkey_fault

end Trjitt.Backend.X64OpSimWinMacro
