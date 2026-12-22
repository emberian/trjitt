import Trjitt.Backend.X64ColdMidTable
import Trjitt.Backend.X64ColdSliceGuest

/-!
# `callReg` into the middle of a block, on compiled code

`callReg_mid`: from the call site of an indirect call whose target is not the first slot of a block, through the pc table, the shared
mid-block entry and the stepper, to the next block of compiled code or a halt the host reports to the C caller.
-/

namespace Trjitt.Backend.X64ColdCompiled

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64HostOracle (HostCallContract)
open Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64StoreFault (ServesFaults)
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64MemBetween Trjitt.Backend.X64Rel
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64ColdSim Trjitt.Backend.X64ColdSlice
open Trjitt.Backend.X64ColdOoc (land land_fixed)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

section
variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys} {vmE : VmState} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}

/-- The guest behind an indirect call to slot `tgt`, in the program's own text. -/
abbrev calledMid (ir : PackedIrProg) (st : PackedIrState) (tgt : Nat) : PackedIrState := { vm := calledVm ir st tgt, coldMidBlock := true }

/-- The guest takes the call. -/
theorem step_callReg {st : PackedIrState} {reg : Sbpf.Reg} {tgt : Nat} (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) (hop : ir.getSlot st.vm.pc = .callReg reg) (hdepth : ¬ st.vm.frames.size + 1 ≥ ir.cfg.maxCallDepth)
    (hlo : ¬ st.vm.getReg reg < ir.cfg.textVaddr) (htgt : tgt = (st.vm.getReg reg - ir.cfg.textVaddr).toNat / 8) (hhi : tgt < ir.numSlots)
    (hl : ir.isLeader tgt = false) : stepPackedIr ir sys st = .cont (calledMid ir st tgt) := by
  subst htgt
  rw [guest_callReg hcu hpc hcold hop hdepth hlo (by omega), hl]
  rfl

/-- **An indirect call into the middle of a block, up to the next block.** `hcode` is the call site; `hr` is the guest's run through
    the program's text from slot `tgt`, over straight-line instructions, branches and slots without an
    instruction. The host follows it: to the code of the block the run comes out at, to the overrun stub, or back to the C caller where
    the guest halts. -/
theorem callReg_mid (h : DriverFits ir plan) (hcr : plan.hasCallReg = true) (T : TargetsOk ir plan) (hs : StartsWf ir (drvInp plan))
    (hS : ServesFaults H) (hcfg : plan.cfg = ir.cfg) (hgap : ir.cfg.enableStackFrameGaps = false) (hwf : AbiWf a) (hroom : StackRoom a ir.cfg)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) (hn : ir.numSlots < 2 ^ 30)
    (hmax : ir.cfg.maxCallDepth < 2 ^ 31) (hfs : ir.cfg.stackFrameSize < 2 ^ 31) {kS refund tgt : Nat} {st : PackedIrState} {s : State}
    {reg : Sbpf.Reg} {depth inv : UInt32} (hrefund : refund < 2 ^ 31) (hreg : reg.toNat < 11)
    (hL : LiveC arch a ir plan vmE ret thunk kS st (refund + 1) s) (hdepth : ¬ st.vm.frames.size + 1 ≥ ir.cfg.maxCallDepth)
    (hlo : ¬ st.vm.getReg reg < ir.cfg.textVaddr) (htgt : tgt = (st.vm.getReg reg - ir.cfg.textVaddr).toNat / 8) (hhi : tgt < ir.numSlots)
    (hl : ir.isLeader tgt = false)
    (hcode : ItemsAt (compileX64 ir plan).code (land ir plan) kS (callRegHead (Int32.ofInt ((ir.cfg.maxCallDepth - 1 : Nat) : Int))
      (x64CallFrameStep ir.version ir.cfg) reg ir.cfg.textVaddr ir.numSlots.toUInt64 refund depth inv (ir.numSlots + 7).toUInt32
      (ir.numSlots + 19).toUInt32))
    (hdt : land ir plan depth < (compileX64 ir plan).code.size) (hit : land ir plan inv < (compileX64 ir plan).code.size)
    (hret : ret (st.vm.pc + 1) (a.codeBase.add (kS + itemsLen (callRegHead (Int32.ofInt ((ir.cfg.maxCallDepth - 1 : Nat) : Int))
      (x64CallFrameStep ir.version ir.cfg) reg ir.cfg.textVaddr ir.numSlots.toUInt64 refund depth inv (ir.numSlots + 7).toUInt32
      (ir.numSlots + 19).toUInt32) + (popTail .indirect).flatten.length)))
    (hth : thunk .indirect (a.codeBase.add (kS + itemsLen (callRegHead (Int32.ofInt ((ir.cfg.maxCallDepth - 1 : Nat) : Int))
      (x64CallFrameStep ir.version ir.cfg) reg ir.cfg.textVaddr ir.numSlots.toUInt64 refund depth inv (ir.numSlots + 7).toUInt32
      (ir.numSlots + 19).toUInt32))))
    {o : PackedStepOutcome} (hr : MidPath ir sys (calledMid ir st tgt) o) :
    X64Arch.OReach arch H s (MidEnd arch a ir (compileX64 ir plan).code (land ir plan) (midCfg ir plan) vmE (x64FrameBias ir plan.cfg) ret thunk
      (finalAt ir plan) o) := by
  have MT := compiled_midTable h hcr T hs hn a.codeBase
  have X := compiled_mid (H := H) h hcr hcfg hgap hS hwf himg (by omega) (by omega) MT
  have e7 : land ir plan (ir.numSlots + 7).toUInt32 = finalAt ir plan (ir.numSlots + 7) := land_fixed h (by decide)
  have e17 : land ir plan (ir.numSlots + 17).toUInt32 = finalAt ir plan (ir.numSlots + 17) := land_fixed h (by decide)
  have e19 : land ir plan (ir.numSlots + 19).toUInt32 = finalAt ir plan (ir.numSlots + 19) := land_fixed h (by decide)
  obtain ⟨L19, C19⟩ := compiled_coldMid h hcr
  obtain ⟨e, h1, h2, h3, h3'⟩ := MT.word tgt hhi hl
  have hi : Interior ir (calledMid ir st tgt) := ⟨hhi, hl⟩
  refine X64Arch.OReach.trans (lift_exec (callReg_live (K := 0) hwf hroom himg rfl rfl hmax (by rw [hgap]; exact hfs) hrefund (by omega) hreg hL hdepth hlo htgt hhi hcode
    (by rw [e7]; exact h1) (fun hm => by rw [h2] at hm; cases hm) hdt hit (by rw [e7]; exact (compiled_pcTable h hcr (by omega)).inside)
    (by rw [e19]; exact L19.inside) hret hth)) fun s1 g1 => ?_
  rcases g1 with ⟨g0, -⟩ | ⟨-, g1, g2, g3⟩
  · rw [h2] at g0; cases g0
  · refine X64Arch.OReach.trans (lift_exec (mid_enter X himg (coldMid := (ir.numSlots + 19).toUInt32) (by rw [e19]; exact C19) hi (e := e)
      (by show PcEntry _ (land ir plan (ir.numSlots + 7).toUInt32) _ _; rw [e7]; exact h1)
      (fun i g4 g5 => by rw [e17]; exact h3 i g4 g5) (fun g4 => by rw [e17]; exact h3' g4) (live_congr (st := { vm := calledVm ir st tgt }) rfl g1) g2 g3)) fun s2 g4 => ?_
    exact mid_run X hr (by show true = !ir.isLeader tgt; rw [hl]; rfl) (.inl g4)

end

#trjitt_verify_axioms step_callReg
#trjitt_verify_axioms callReg_mid

end Trjitt.Backend.X64ColdCompiled
