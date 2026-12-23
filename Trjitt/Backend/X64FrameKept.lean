import Trjitt.Backend.X64PlanDefs
import Trjitt.Backend.X64XmmProofs
import Trjitt.Backend.LoopSuperblockProofs
import Trjitt.Backend.MachPlanSliceProofs

/-!
# What keeps a frame slot

`keptOp_step`: an operation a copy of the eight bytes at `r10 + off` survives in the vector plan (`X64Xmm.keptOp`) leaves these bytes and `r10` as they are.
-/

namespace Trjitt.Backend.X64FrameKept

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64Xmm (keptOp disjoint)

/-- A continuing outcome keeps `r10` and the 8-byte slot `r10 + off`, and stays on the hot path. -/
def OutKeeps (cfg : AgaveConfig) (off : Int16) (vm : VmState) : PackedStepOutcome → Prop
  | .cont t => FrameSlotKept cfg off vm t.vm ∧ t.coldMidBlock = false
  | .contSpan _ t _ => FrameSlotKept cfg off vm t.vm ∧ t.coldMidBlock = false
  | _ => True

theorem outKeeps_macroCond {cfg : AgaveConfig} {off : Int16} {st nextSt : PackedIrState}
    {cost : Nat} {oocPc : Nat → Nat}
    (h : FrameSlotKept cfg off st.vm nextSt.vm ∧ nextSt.coldMidBlock = false) :
    OutKeeps cfg off st.vm (stepMacroCond st cost oocPc nextSt) := by
  unfold stepMacroCond
  dsimp only
  split
  · split <;> exact True.intro
  · split <;> exact h

theorem outKeeps_faultAt {cfg : AgaveConfig} {off : Int16} {vm : VmState} {st : PackedIrState}
    {idx : Nat} {code : ExitCode} {fvm : VmState} {memAt : Nat → GuestMem} :
    OutKeeps cfg off vm (stepMacroFaultAt st idx code fvm memAt) := by
  unfold stepMacroFaultAt
  dsimp only
  repeat' split
  all_goals exact True.intro

theorem outKeeps_faultAt_eq {cfg : AgaveConfig} {off : Int16} {vm : VmState} {st : PackedIrState}
    {idx : Nat} {code : ExitCode} {fvm : VmState} {memAt : Nat → GuestMem} :
    OutKeeps cfg off vm (stepMacroFaultAt st idx code fvm memAt) = True :=
  eq_true outKeeps_faultAt

theorem keeps_setReg {cfg : AgaveConfig} {off : Int16} {vm : VmState} (st1 : PackedIrState)
    (dst : Reg) (v : UInt64) (pc : Nat) (hdst : dst ≠ 10)
    (hr : st1.vm.getReg 10 = vm.getReg 10) (hm : st1.vm.mem = vm.mem)
    (hc : st1.coldMidBlock = false) :
    FrameSlotKept cfg off vm (st1.setReg dst v pc).vm ∧ (st1.setReg dst v pc).coldMidBlock = false := by
  refine ⟨⟨?_, fun val h => ?_⟩, hc⟩
  · exact (vmState_getReg_setReg_ne st1.vm dst 10 v (Ne.symm hdst)).trans hr
  · show st1.vm.mem.loadWithCfg _ _ _ = _
    rw [hm]; exact h

theorem keeps_setReg2 {cfg : AgaveConfig} {off : Int16} {vm : VmState} (st1 : PackedIrState)
    (d1 : Reg) (v1 : UInt64) (d2 : Reg) (v2 : UInt64) (pc : Nat) (h1 : d1 ≠ 10) (h2 : d2 ≠ 10)
    (hr : st1.vm.getReg 10 = vm.getReg 10) (hm : st1.vm.mem = vm.mem)
    (hc : st1.coldMidBlock = false) :
    FrameSlotKept cfg off vm (st1.setReg2 d1 v1 d2 v2 pc).vm ∧
      (st1.setReg2 d1 v1 d2 v2 pc).coldMidBlock = false := by
  refine ⟨⟨?_, fun val h => ?_⟩, hc⟩
  · exact (vmState_getReg_setReg_ne _ d2 10 v2 (Ne.symm h2)).trans
      ((vmState_getReg_setReg_ne st1.vm d1 10 v1 (Ne.symm h1)).trans hr)
  · show st1.vm.mem.loadWithCfg _ _ _ = _
    rw [hm]; exact h

theorem ne10_of_mask {dst : Reg}
    (h : (IrOpView.regBit dst &&& IrOpView.regBit 10 == 0) = true) : dst ≠ 10 := by
  rintro rfl
  exact absurd h (by decide)

theorem regBit_of_ge {b : Reg} (hb : ¬b.toNat < 11) : IrOpView.regBit b = 0 := by
  unfold IrOpView.regBit
  simp [hb]

theorem ne10_of_mask2 {a b : Reg}
    (h : ((IrOpView.regBit a ||| IrOpView.regBit b) &&& IrOpView.regBit 10 == 0) = true) :
    a ≠ 10 ∧ b ≠ 10 := by
  have all : ∀ n : Fin 11,
      ((IrOpView.regBit 10 ||| IrOpView.regBit (UInt8.ofNat n.val)) &&& IrOpView.regBit 10 == 0) = false ∧
      ((IrOpView.regBit (UInt8.ofNat n.val) ||| IrOpView.regBit 10) &&& IrOpView.regBit 10 == 0) = false := by
    decide
  refine ⟨?_, ?_⟩
  · rintro rfl
    by_cases hb : b.toNat < 11
    · have := (all ⟨b.toNat, hb⟩).1
      rw [UInt8.ofNat_toNat] at this
      rw [this] at h; cases h
    · rw [regBit_of_ge hb] at h; exact absurd h (by decide)
  · rintro rfl
    by_cases ha : a.toNat < 11
    · have := (all ⟨a.toNat, ha⟩).2
      rw [UInt8.ofNat_toNat] at this
      rw [this] at h; cases h
    · rw [regBit_of_ge ha] at h; exact absurd h (by decide)

set_option maxHeartbeats 1000000 in
theorem keptOp_macro (ir : PackedIrProg) (off : Int16) (st : PackedIrState)
    (hst : st.coldMidBlock = false) (kind : MacroKind) (sp ct ca r0 r1 r2 r3 : UInt8)
    (a0 a1 : UInt32)
    (hw : (LoopSuperblock.written (.macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) &&&
      IrOpView.regBit 10 == 0) = true)
    (hne : kind ≠ .winStorePair64) :
    OutKeeps ir.cfg off st.vm (stepMacroOp ir st kind sp ct ca r0 r1 r2 r3 a0 a1) := by
  cases kind
  case winStorePair64 => exact absurd rfl hne
  case u128Add =>
    unfold stepMacroOp; dsimp only
    exact outKeeps_macroCond (keeps_setReg2 _ _ _ _ _ _ (ne10_of_mask2 hw).1 (ne10_of_mask2 hw).2
      rfl rfl hst)
  case u128Sub =>
    unfold stepMacroOp; dsimp only
    exact outKeeps_macroCond (keeps_setReg2 _ _ _ _ _ _ (ne10_of_mask2 hw).1 (ne10_of_mask2 hw).2
      rfl rfl hst)
  case constUdiv64 =>
    unfold stepMacroOp; dsimp only
    repeat' split
    all_goals first
      | (simp only [OutKeeps]; done)
      | exact outKeeps_macroCond (keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl hst)
  case constUdiv32 =>
    unfold stepMacroOp; dsimp only
    repeat' split
    all_goals first
      | (simp only [OutKeeps]; done)
      | exact outKeeps_macroCond (keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl hst)
  case pubkeyEqBranch =>
    unfold stepMacroOp; dsimp only
    repeat' split
    all_goals first
      | (simp only [OutKeeps]; done)
      | (rw [outKeeps_faultAt_eq]; exact True.intro)
      | (refine outKeeps_macroCond ?_; exact ⟨⟨rfl, fun _ h => h⟩, rfl⟩)
  case winLoadPair64 =>
    unfold stepMacroOp; dsimp only
    repeat' split
    all_goals first
      | (simp only [OutKeeps]; done)
      | (rw [outKeeps_faultAt_eq]; exact True.intro)
      | exact keeps_setReg2 _ _ _ _ _ _ (ne10_of_mask2 hw).1 (ne10_of_mask2 hw).2 rfl rfl hst
  all_goals (unfold stepMacroOp; dsimp only; exact outKeeps_macroCond (keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl hst))

/-- **Every kept operation keeps the slot.** One hot guest step of an operation the planner
    lets a mirror of `r10 + off` survive either halts or continues with `r10` and the 8 bytes
    at `r10 + off` unchanged, still on the hot path. -/
theorem keptOp_step (ir : PackedIrProg) (sys : SyscallHandler) (off : Int16) (op : IrOpView)
    (st : PackedIrState) (hst : st.coldMidBlock = false) (hk : keptOp off op = true) :
    OutKeeps ir.cfg off st.vm (stepOpView ir sys op st false) := by
  unfold keptOp at hk
  obtain ⟨hw, hm⟩ := Bool.and_eq_true_iff.mp hk
  cases op
  case macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 =>
    exact keptOp_macro ir off st hst kind sp ct ca r0 r1 r2 r3 a0 a1 hw
      (by rintro rfl; exact absurd hm Bool.false_ne_true)
  case frameBump delta =>
    exact absurd (show ((1 : UInt16) <<< 10 &&& IrOpView.regBit 10 == 0) = true from hw) (by decide)
  case nop c => exact outKeeps_macroCond ⟨⟨rfl, fun _ h => h⟩, rfl⟩
  case empty => exact True.intro
  case alu64Imm a dst imm =>
    simp only [stepOpView]; split
    · exact True.intro
    · exact keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl rfl
  case alu64Reg a dst src =>
    simp only [stepOpView]; split
    · exact True.intro
    · exact keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl rfl
  case alu32Imm a dst imm =>
    simp only [stepOpView]; split
    · exact True.intro
    · exact keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl rfl
  case alu32Reg a dst src =>
    simp only [stepOpView]; split
    · exact True.intro
    · exact keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl rfl
  case ldx w dst src o =>
    simp only [stepOpView]; split
    · exact True.intro
    · exact keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl rfl
  case fastFrameLoad w dst o =>
    simp only [stepOpView]; split
    · exact True.intro
    · exact keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl rfl
  case fastWinLoad ws w dst base o d =>
    simp only [stepOpView]; split
    · exact True.intro
    · exact keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl rfl
  case endian k dst => exact keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl rfl
  case lddw dst imm => exact keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl rfl
  case jcc64Imm c dst o imm => exact ⟨⟨rfl, fun _ h => h⟩, rfl⟩
  case jcc64Reg c dst src o => exact ⟨⟨rfl, fun _ h => h⟩, rfl⟩
  case jcc32Imm c dst o imm => exact ⟨⟨rfl, fun _ h => h⟩, rfl⟩
  case jcc32Reg c dst src o => exact ⟨⟨rfl, fun _ h => h⟩, rfl⟩
  case checkedWindow ws wr base mo sp =>
    simp only [stepOpView, PackedIrState.setWin]
    split <;> exact ⟨⟨rfl, fun _ h => h⟩, rfl⟩
  case fusedCmpBranch is32 isImm a c dst src bo ai ci =>
    simp only [stepOpView]; split
    · exact True.intro
    · split
      · exact True.intro
      · refine ⟨⟨?_, fun _ h => h⟩, rfl⟩
        cases hf : fusedWritesDst a
        · rfl
        · have hne : dst ≠ 10 :=
            ne10_of_mask (by simpa [LoopSuperblock.written, IrOpView.defRegMask, hf] using hw)
          exact vmState_getReg_setReg_ne _ dst 10 _ (Ne.symm hne)
  case fastFrameStoreReg w src o =>
    simp only [stepOpView]; split
    · exact True.intro
    · rename_i mem' hmem
      exact ⟨⟨rfl, fun v hv => guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10 ir.cfg _ mem' _ off o
        w _ v hv hmem (disjoint_spec hm)⟩, rfl⟩
  case fastFrameStoreImm w o imm =>
    simp only [stepOpView]; split
    · exact True.intro
    · rename_i mem' hmem
      exact ⟨⟨rfl, fun v hv => guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10 ir.cfg _ mem' _ off o
        w _ v hv hmem (disjoint_spec hm)⟩, rfl⟩
  all_goals exact absurd hm Bool.false_ne_true

#trjitt_verify_axioms keptOp_step

end Trjitt.Backend.X64FrameKept
