import Trjitt.Backend.Arm64SliceSim

/-!
# Guest semantics of the frame family

What a fast-frame access and a manual stack bump do in the guest, for an access inside the current
frame of a contiguous stack. Both backends use these.
-/

namespace Trjitt.Backend.FrameGuest

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open BitVec
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64SliceSim (wrote stepPackedIr_hot)

/-- Base of the guest stack. -/
abbrev stackBase : UInt64 := 0x200000000

theorem offsetOf_some {rg : MemRegion} {a len : UInt64} {o : Nat} (h : rg.offsetOf a len = some o) :
    BitVec.ofNat 64 o = a.toBitVec - rg.vaddr.toBitVec ∧ o + len.toNat ≤ rg.data.size := by
  refine ⟨?_, memRegion_offsetOf_bounds h⟩
  unfold MemRegion.offsetOf at h
  split at h
  · dsimp only at h
    split at h
    · injection h with h
      rw [← h, ← UInt64.toBitVec_sub]
      apply BitVec.eq_of_toNat_eq
      rw [toNat_ofNat]
      exact Nat.mod_eq_of_lt (a - rg.vaddr).toBitVec.isLt
    · cases h
  · cases h

/-- The access at displacement `off` of width `mw` lies in the frame below `r10`. This is the
    condition under which the optimizer selects a fast-frame op on versions with fixed frames. -/
def frameFits (F : Nat) (mw : MemWidth) (off : Int16) : Bool :=
  decide (-(F : Int) ≤ off.toInt) && decide (off.toInt + mw.bytes.toNat ≤ 0)

/-- Inside the frame, the guest access hits the stack region. -/
theorem offsetOf_frame {F : Nat} {mw : MemWidth} {off : Int16} {rg : MemRegion} {r10 : UInt64}
    (hf : frameFits F mw off = true) (hv : rg.vaddr = stackBase)
    (lo : stackBase.toNat + F ≤ r10.toNat) (hi : r10.toNat ≤ stackBase.toNat + rg.data.size) :
    ∃ o, rg.offsetOf (r10 + sextInt64 off.toInt) mw.bytes = some o := by
  simp only [frameFits, Bool.and_eq_true, decide_eq_true_eq] at hf
  have hb : stackBase.toNat = 8589934592 := rfl
  have hlt : r10.toNat < 2 ^ 64 := r10.toBitVec.isLt
  have hoff : -32768 ≤ off.toInt := off.toBitVec.le_toInt
  have ha : (r10 + sextInt64 off.toInt).toNat = (r10.toNat + off.toInt).toNat := by
    change (r10.toBitVec + BitVec.ofInt 64 off.toInt).toNat = _
    rw [toNat_add, toNat_ofInt]
    change (r10.toNat + _) % _ = _
    omega
  have hw : 0 < mw.bytes.toNat := by cases mw <;> decide
  have hge : r10 + sextInt64 off.toInt ≥ rg.vaddr := by
    rw [hv]
    apply UInt64.le_iff_toNat_le.mpr
    rw [ha]
    omega
  have hsub : (r10 + sextInt64 off.toInt - rg.vaddr).toNat =
      (r10 + sextInt64 off.toInt).toNat - stackBase.toNat := by
    rw [hv] at hge ⊢
    exact UInt64.toNat_sub_of_le _ _ hge
  refine ⟨(r10 + sextInt64 off.toInt - rg.vaddr).toNat, ?_⟩
  unfold MemRegion.offsetOf
  rw [ite_eq_left hge]
  dsimp only
  rw [ite_eq_left (by rw [hsub, ha]; omega)]

section Guest
variable {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}

/-- One CU charged, `x` stored at stack offset `o`, control at the next slot. -/
def stored (st : PackedIrState) (o : Nat) (mw : MemWidth) (x : UInt64) : PackedIrState :=
  { st with
    vm := { st.vm with
      cu := st.vm.cu - 1, mem := (writeRegionBytes st.vm.mem .stack o mw x), pc := st.vm.pc + 1 }
    coldMidBlock := false }

theorem load_stack {cfg : AgaveConfig} {m : GuestMem} {mw : MemWidth} {a : UInt64} {o : Nat}
    (hg : cfg.enableStackFrameGaps = false) (h : m.stack.offsetOf a mw.bytes = some o) :
    m.loadWithCfg cfg mw a = some (readRegionBytes m.stack mw o) := by
  unfold GuestMem.loadWithCfg GuestMem.load
  simp only [hg, Bool.not_false, ↓reduceIte, h]
  cases mw <;> rfl

theorem store_stack {cfg : AgaveConfig} {m : GuestMem} {mw : MemWidth} {a x : UInt64} {o : Nat}
    (hg : cfg.enableStackFrameGaps = false) (hw : m.stack.writable = true)
    (h : m.stack.offsetOf a mw.bytes = some o) :
    m.storeWithCfg cfg mw a x = some (writeRegionBytes m .stack o mw x) := by
  unfold GuestMem.storeWithCfg GuestMem.store
  simp only [hg, Bool.not_false, ↓reduceIte, h]
  rw [ite_eq_left hw]
  rfl

theorem guest_frameLoad {mw : MemWidth} {dst : Reg} {off : Int16} {o : Nat}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .fastFrameLoad mw dst off)
    (hg : ir.cfg.enableStackFrameGaps = false)
    (ho : st.vm.mem.stack.offsetOf (st.vm.getReg 10 + sextInt64 off.toInt) mw.bytes = some o) :
    stepPackedIr ir sys st =
      .cont (wrote st dst (readRegionBytes st.vm.mem.stack mw o) (st.vm.pc + 1)) := by
  have hl : GuestMem.loadWithCfg ir.cfg st.vm.mem mw
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } 10 + sextInt64 off.toInt) =
      some (readRegionBytes st.vm.mem.stack mw o) := load_stack hg ho
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hl, IrOpView.slotSpan, Bool.false_and]
  rfl

theorem guest_frameStoreReg {mw : MemWidth} {src : Reg} {off : Int16} {o : Nat}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .fastFrameStoreReg mw src off)
    (hg : ir.cfg.enableStackFrameGaps = false) (hw : st.vm.mem.stack.writable = true)
    (ho : st.vm.mem.stack.offsetOf (st.vm.getReg 10 + sextInt64 off.toInt) mw.bytes = some o) :
    stepPackedIr ir sys st = .cont (stored st o mw (st.vm.getReg src)) := by
  have hl : GuestMem.storeWithCfg ir.cfg st.vm.mem mw
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } 10 + sextInt64 off.toInt)
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } src) =
      some (writeRegionBytes st.vm.mem .stack o mw (st.vm.getReg src)) := store_stack hg hw ho
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hl, IrOpView.slotSpan, Bool.false_and]
  rfl

theorem guest_frameStoreImm {mw : MemWidth} {off : Int16} {imm : Int32} {o : Nat}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .fastFrameStoreImm mw off imm)
    (hg : ir.cfg.enableStackFrameGaps = false) (hw : st.vm.mem.stack.writable = true)
    (ho : st.vm.mem.stack.offsetOf (st.vm.getReg 10 + sextInt64 off.toInt) mw.bytes = some o) :
    stepPackedIr ir sys st = .cont (stored st o mw (sext32To64 imm)) := by
  have hl : GuestMem.storeWithCfg ir.cfg st.vm.mem mw
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } 10 + sextInt64 off.toInt)
      (sext32To64 imm) =
      some (writeRegionBytes st.vm.mem .stack o mw (sext32To64 imm)) := store_stack hg hw ho
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hl, IrOpView.slotSpan, Bool.false_and]
  rfl

theorem guest_frameBump {delta : Int32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .frameBump delta) :
    stepPackedIr ir sys st =
      .cont (wrote st 10 (st.vm.getReg 10 + sext32To64 delta) (st.vm.pc + 1)) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
  rfl

/-- `add64 r10, imm` of a program that moves its frame pointer. -/
theorem guest_addFrame {delta : Int32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Imm .add 10 delta) :
    stepPackedIr ir sys st =
      .cont (wrote st 10 (st.vm.getReg 10 + sext32To64 delta) (st.vm.pc + 1)) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, evalAlu64]
  rfl

end Guest

#trjitt_verify_axioms guest_addFrame
#trjitt_verify_axioms offsetOf_frame
#trjitt_verify_axioms guest_frameLoad
#trjitt_verify_axioms guest_frameStoreReg
#trjitt_verify_axioms guest_frameStoreImm
#trjitt_verify_axioms guest_frameBump

#trjitt_verify_axioms offsetOf_some
#trjitt_verify_axioms load_stack
#trjitt_verify_axioms store_stack

end Trjitt.Backend.FrameGuest
