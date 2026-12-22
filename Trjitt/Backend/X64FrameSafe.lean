import Trjitt.Backend.X64ColdOocSim
import Trjitt.Backend.X64RunSlots
import Trjitt.Ir.FrameBounds

/-!
# Frame loads of an underfunded block succeed

`pure_block_ooc` asks that the frame loads of a block succeed from the frame at its entry
(`X64ColdOoc.FrameSafe`), since a block that cannot pay never runs them natively. The host contract
gives that: `framePos_of_reach` puts `r10` a whole frame inside the stack at every reachable state of a
fixed-frame program, and `frameSafe_of_pos` turns it into the hypothesis. `pure_block_ooc_framed` is
`pure_block_ooc` with the hypothesis discharged.
-/

namespace Trjitt.Backend.X64ColdOoc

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
    (hentry : st0.vm.frames = #[])
    (hcov : StackCovers p.version p.cfg stackBase.toNat st.vm.mem.stack.data.size (st0.vm.getReg 10))
    (hr : PackedReach p sys st0 st) (hw : st.vm.mem.stack.writable = true) :
    FramePos p.cfg.stackFrameSize st := by
  have hinv := hr.frameInv hp hsys hsys10 (top := st0.vm.getReg 10)
    ⟨hregs, by rw [hentry]; simp, fun i hi => by rw [hentry] at hi; simp at hi, by rw [hentry]; exact Nat.zero_le _⟩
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

/-- The invariant of the straight-line slots has both facts `frameSafe_of_pos` asks of the state: a block
    entered from `compiled_block_run` needs nothing else for its out-of-compute path. -/
theorem frameSafe_of_runInv {ver : Version} {cfg : AgaveConfig} {feat : ZellicX86.Features} {env : HostEnv}
    {L : X64Site} {top : Nat} {p : PackedIrProg} (hp : Ir.FrameSafe p) (hg : p.cfg.enableStackFrameGaps = false)
    {st : PackedIrState} {t : ZellicX86.State} (h : RunInv ver cfg feat env L top true p.cfg.stackFrameSize st t)
    {s e : Nat} (he : e ≤ p.numSlots) :
    st.vm.mem.stack.vaddr = stackBase ∧ FrameSafe p st.vm s e := by
  obtain ⟨HL, hM⟩ := h.mem
  have hv : st.vm.mem.stack.vaddr = stackBase := hM.mapped.flat_vaddr .stack (by decide)
  exact ⟨hv, frameSafe_of_pos hp hg hv (h.frame rfl) he⟩

/-- **An underfunded entry into a pure block, with nothing assumed of its frame loads**: `pure_block_ooc` for
    a fixed-frame program whose current frame lies in the stack. -/
theorem pure_block_ooc_framed {a : X64Abi} {ir : PackedIrProg} {arch : X64Arch} (cfgS : CfgSummary)
    (hir : PackedIrWf ir) (h : DriverFits ir (buildMachPlan ir cfgS)) {i : Nat}
    (hi : i < (buildMachPlan ir cfgS).blocks.size)
    (hclear : clearAt ir (drvInp (buildMachPlan ir cfgS)) i = 0)
    (hord : LoopSuperblock.select? ir ((drvInp (buildMachPlan ir cfgS)).block i)
      (kindAt ir (drvInp (buildMachPlan ir cfgS)) i)
      (if childOocAt ir (drvInp (buildMachPlan ir cfgS)) i == 0xffffffff then none
        else childAt (drvInp (buildMachPlan ir cfgS)) i) = none)
    (hpure : isPureFixedSlotOocBlock ir (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat
      (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat = true)
    (hcost : (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat =
      (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat - (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat)
    (hinner : ∀ pc, (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat ≤ pc →
      pc + 1 < (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat → Inner (ir.getSlot pc))
    (hc31 : (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat < 2 ^ 31)
    {vmE : VmState} {cfg : AgaveConfig} {bias : Nat} {ret : Nat → Addr → Prop}
    {thunk : CallKind → Addr → Prop} (sys : SyscallHandler) {st : PackedIrState}
    {ms : X64Arch.MachineState} (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (himg : (compileX64 ir (buildMachPlan ir cfgS)).code.size ≤ a.codeLen)
    (hpc : st.vm.pc = (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat)
    (hcold : st.coldMidBlock = false)
    (hunder : st.vm.cu.toInt < (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat)
    (hp : Ir.FrameSafe ir) (hg : ir.cfg.enableStackFrameGaps = false)
    (hv : st.vm.mem.stack.vaddr = stackBase) (hF : FramePos ir.cfg.stackFrameSize st)
    (hb : Between arch.profile a (compileX64 ir (buildMachPlan ir cfgS)).code ir.version cfg vmE
      bias ret thunk (finalAt ir (buildMachPlan ir cfgS)
        (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat) st 0 ms.1) :
    ∃ vm, Doomed ir sys st vm ∧
      ∃ k t, 1 ≤ k ∧ StepN arch.machine k ms t ∧ X64WholeSim.Observed a .outOfCompute vm t.1 := by
  have hf := fixedIds_lt h
  have hcov := (buildMachPlan_wf ir cfgS hir (by unfold fixedIds at hf; omega)).blocks_cov _ (Array.getElem_mem_toList hi)
  rw [← getElem!_pos _ i hi] at hcov
  exact pure_block_ooc cfgS hir h hi hclear hord hpure hcost hinner hc31 sys hwf hroom himg hpc hcold hunder
    (frameSafe_of_pos hp hg hv hF (by omega)) hb

#trjitt_verify_axioms framePos_of_reach
#trjitt_verify_axioms frameSafe_of_pos
#trjitt_verify_axioms frameSafe_of_runInv
#trjitt_verify_axioms pure_block_ooc_framed

end Trjitt.Backend.X64ColdOoc
