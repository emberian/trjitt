import Trjitt.Backend.X64ColdOoc
import Trjitt.Backend.X64RunSlots
import Trjitt.Ir.FrameBounds

/-!
# Frame loads succeed

A guest that is sent out of a block for want of units never runs the block's frame loads natively, so they must not fault
(`X64ColdOoc.FrameSafe`). The host contract gives that: `framePos_of_reach` puts `r10` a whole frame inside the stack at every reachable
state of a fixed-frame program, and `frameSafe_of_pos` turns it into the hypothesis.
-/

namespace Trjitt.Backend.X64ColdOoc
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86 (Addr)
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64Rel Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64CallKit Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64OpSimMem Trjitt.Backend.FrameGuest Trjitt.Backend.X64RunSlots Trjitt.Backend.X64HostOracle

/-- **At every reachable state of a fixed-frame program entered with a covered stack**, the frame below
    `r10` lies in the stack. -/
theorem framePos_of_reach {p : PackedIrProg} (hp : Ir.FrameSafe p) {sys : SyscallHandler}
    (hsys : SyscallPcWf sys) (hsys10 : SyscallKeepsR10 sys) {st0 st : PackedIrState} (hregs : RegsWf st0.vm)
    (hentry : st0.vm.frames = #[]) (hcold : st0.coldMidBlock = false)
    (hcov : StackCovers p.version p.cfg stackBase.toNat st.vm.mem.stack.data.size (st0.vm.getReg 10))
    (hr : PackedReach p sys st0 st) (hw : st.vm.mem.stack.writable = true) :
    FramePos p.cfg.stackFrameSize st := by
  have hinv := hr.frameInv hp hsys hsys10 (top := st0.vm.getReg 10)
    ⟨hregs, by rw [hentry]; simp, fun i hi => by rw [hentry] at hi; simp at hi, by rw [hentry]; exact Nat.zero_le _⟩ hcold
  obtain ⟨hl, hh, ha⟩ := hcov
  have hd : st.vm.frames.size * (callFrameBump p.version p.cfg).toNat ≤
      maxFrameIdx p.cfg * (callFrameBump p.version p.cfg).toNat := Nat.mul_le_mul_right _ hinv.depth
  have hmul : (UInt64.ofNat st.vm.frames.size * callFrameBump p.version p.cfg).toNat =
      st.vm.frames.size * (callFrameBump p.version p.cfg).toNat := by
    rw [UInt64.toNat_mul, UInt64.toNat_ofNat', Nat.mod_mul_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have h10 : (st.vm.getReg 10).toNat =
      (st0.vm.getReg 10).toNat + st.vm.frames.size * (callFrameBump p.version p.cfg).toNat := by
    rw [hinv.r10, UInt64.toNat_add, hmul]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨hw, by omega, by omega⟩

/-- No slot of a fixed-frame program writes `r10`, as `written` reads a slot. -/
theorem written_ne {p : PackedIrProg} (hp : Ir.FrameSafe p) {pc : Nat} (hpc : pc < p.numSlots) :
    written (p.getSlot pc) ≠ some 10 := by
  have h1 := hp.operands pc hpc
  have h2 := hp.frameOps pc hpc
  have hv := hp.fixed
  revert h1 h2
  generalize p.getSlot pc = op
  intro h1 h2 hw
  have h10 : wregOk 10 = false := rfl
  cases op <;> simp only [written, reduceCtorEq, Option.some.injEq] at hw <;> first
    | (subst hw; simp [IrOpView.operandOk, hv, h10] at h1; done)
    | (have h3 : p.version.manualStackFrameBump = true := h2
       rw [hv] at h3; cases h3)

/-- **Frame loads succeed from a frame that lies in the stack.** -/
theorem frameSafe_of_pos {p : PackedIrProg} (hp : Ir.FrameSafe p) (hg : p.cfg.enableStackFrameGaps = false)
    {st : PackedIrState} (hv : st.vm.mem.stack.vaddr = stackBase) (hF : FramePos p.cfg.stackFrameSize st)
    {s e : Nat} (he : e ≤ p.numSlots) : FrameSafe p st.vm s e := by
  refine .inr fun pc _ h2 => ⟨written_ne hp (by omega), fun w dst off ho => ?_⟩
  have hf := hp.frameOps pc (by omega)
  rw [ho] at hf
  obtain ⟨_, h3, h4⟩ := hf
  obtain ⟨o, h⟩ := offsetOf_frame (F := p.cfg.stackFrameSize) (mw := w) (off := off)
    (by simp only [frameFits, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h3, h4⟩) hv hF.lo hF.hi
  rw [load_stack hg h]; rfl

/-- The invariant of the straight-line slots has both facts `frameSafe_of_pos` asks of the state. -/
theorem frameSafe_of_runInv {ver : Version} {cfg : AgaveConfig} {feat : ZellicX86.Features} {env : HostEnv}
    {L : X64Site} {top : Nat} {p : PackedIrProg} (hp : Ir.FrameSafe p) (hg : p.cfg.enableStackFrameGaps = false)
    {st : PackedIrState} {t : ZellicX86.State} (h : RunInv ver cfg feat env L top true p.cfg.stackFrameSize st t)
    {s e : Nat} (he : e ≤ p.numSlots) :
    st.vm.mem.stack.vaddr = stackBase ∧ FrameSafe p st.vm s e := by
  obtain ⟨HL, hM⟩ := h.mem
  have hv : st.vm.mem.stack.vaddr = stackBase := hM.mapped.flat_vaddr .stack (by decide)
  exact ⟨hv, frameSafe_of_pos hp hg hv (h.frame rfl) he⟩

#trjitt_verify_axioms framePos_of_reach
#trjitt_verify_axioms frameSafe_of_pos
#trjitt_verify_axioms frameSafe_of_runInv

end Trjitt.Backend.X64ColdOoc
