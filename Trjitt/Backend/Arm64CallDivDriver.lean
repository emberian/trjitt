import Trjitt.Backend.Arm64CallSlot
import Trjitt.Backend.Arm64Relocation

/-!
# ARM64 traps and calls in the relocated image

The division, call and exit theorems with their branches taken from `relocOk`: `div_halt` follows a
trapping division from its slot to the C caller, and `call_slot_linked` is `call_slot` with the
callee and the depth stub where their targets resolve to.
-/

namespace Trjitt.Backend.Arm64CallDivDriver
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64BranchHost
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64OpSimDiv
open Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64FaultPath Trjitt.Backend.Arm64Call
open Trjitt.Backend.Arm64IsaLemmas (xCtx xCallDepth)

variable {base ctx sp ra fb : BitVec 64} {b bCom cb : CodeBuf} {offs : Array UInt32} {i n iCom : Nat} {s : ArmState}
  {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {emv : EmitEnv}

/-- **A dividing slot, to the end.** It continues with the guest's value, or the guest halts and the
    host returns to its C caller with `divByZeroOrOverflow`, the registers, meter and `halt_pc` of
    the halted guest, and the guest's fault kind. -/
theorem div_halt (R : relocOk cb offs = true) (hwf : OperandWf ir) (hver : emv.ver = ir.version)
    (hdiv : divSlot (ir.getSlot st.vm.pc) = true) (hsize : 11 ≤ st.vm.regs.size)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc (ir.getSlot st.vm.pc)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s)
    (E : Epilogue bCom cb iCom) (hn : n < 65536) (hpc32 : st.vm.pc < 2 ^ 32)
    (hc : r (.GPR xCtx) s = ctx) (hf : r (.GPR 29#5) s = fb) (C : Caller ctx sp ra fb s.mem)
    (Sz : StubAt base cb offs ctx s.mem (wordOf offs (emv.divZeroStubOf st.vm.pc)) iCom st.vm.pc n .divByZeroOrOverflow 0x40#8)
    (So : StubAt base cb offs ctx s.mem (wordOf offs (emv.divOvfStubOf st.vm.pc)) iCom st.vm.pc n .divByZeroOrOverflow 0x50#8) :
    SlotStep Quiet base (applyArm64Fixups cb offs) ir sys st s n (st.vm.pc + 1)
        (i + measureOpWords emv st.vm.pc (ir.getSlot st.vm.pc)) ∨
      ∃ vm', stepPackedIr ir sys st = .halt .divByZeroOrOverflow vm' ∧ ∃ k t, StepN arm64HostMachine k s t ∧
        haltRel ctx sp ra .divByZeroOrOverflow vm' t ∧
        read_mem_bytes 4 (ctx + 0x104#64) t = BitVec.ofNat 32 vm'.faultKind.toNat := by
  rcases sim_div_linked (sys := sys) R hwf hver hdiv hsize hcu hpc hcold hrel hw hsz ext hat with h | T | T
  · exact .inl h
  · obtain ⟨hg, k, t, hk, hh, hkd⟩ := trap_halt E T Sz (by decide) hn hpc32 hc hf C
    exact .inr ⟨_, hg, k, t, hk, hh, (hkd (by decide) (by decide)).trans rfl⟩
  · obtain ⟨hg, k, t, hk, hh, hkd⟩ := trap_halt E T So (by decide) hn hpc32 hc hf C
    exact .inr ⟨_, hg, k, t, hk, hh, (hkd (by decide) (by decide)).trans rfl⟩

/-- The two relocated words of a call. -/
theorem call_links (R : relocOk cb offs = true) {tgt : UInt32} (hinv : emv.isInvalidCallImm tgt = false)
    (hmc : emv.memCallStubOf st.vm.pc = none)
    (hver : emv.ver = ir.version) (hcfg : emv.cfg = ir.cfg) (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc (.callImm tgt)) cb)
    (hlen : measureCallPushWords ir.version ir.cfg ≤ slack) :
    Link cb offs (emv.callDepthStubOf st.vm.pc) i (measureCallPushWords ir.version ir.cfg)
        (wordOf offs (emv.callDepthStubOf st.vm.pc)) 18 ∧
      Link cb offs (emv.pcToBlockId tgt.toNat) (i + measureCallPushWords ir.version ir.cfg) 1
        (wordOf offs (emv.pcToBlockId tgt.toNat)) 25 := by
  simp only [emitOpToBuf, hinv, hmc, Bool.false_eq_true, ↓reduceIte, hver, hcfg] at ext
  have e2 : CodeBufExtends (emitFixupWord (emitCallPushToBuf b ir.version ir.cfg (emv.callDepthStubOf st.vm.pc))
      (encodeBl 0#26) (emv.pcToBlockId tgt.toNat) fixupBl26) cb := (CodeBufExtends.emitArm64Word _ _).trans ext
  have sz1 : (emitCallPushToBuf b ir.version ir.cfg (emv.callDepthStubOf st.vm.pc)).bytes.size =
      4 * (i + measureCallPushWords ir.version ir.cfg) := by rw [emitCallPushToBuf_size, hsz]; omega
  have e1 := (fixup_ext (op := encodeBl 0#26) (tgt := emv.pcToBlockId tgt.toNat) (kind := fixupBl26) R e2
    (by rw [emitFixupWord_size]; omega)).trans e2
  obtain ⟨pe, pw⟩ := push_eq b ir.version ir.cfg (emv.callDepthStubOf st.vm.pc)
  have eg : CodeBufExtends (depthGuard b ir.cfg (emv.callDepthStubOf st.vm.pc)) cb := by
    rw [pe] at e1
    refine CodeBufExtends.trans ?_ e1
    refine CodeBufExtends.trans (b₂ := frameWords (depthGuard b ir.cfg (emv.callDepthStubOf st.vm.pc))) ?_ ?_
    · unfold frameWords
      exact ((((CodeBufExtends.emitArm64Word _ _).trans (CodeBufExtends.emitArm64Word _ _)).trans
        (CodeBufExtends.emitArm64Word _ _)).trans (CodeBufExtends.emitArm64Word _ _)).trans (CodeBufExtends.emitArm64Word _ _)
    · unfold bumpWords
      split
      · exact .refl _
      split
      · exact (CodeBufExtends.emitArm64Word _ _).trans (CodeBufExtends.emitArm64Word _ _)
      split
      · exact (CodeBufExtends.emitArm64Word _ _).trans (CodeBufExtends.emitArm64Word _ _)
      · exact (Arm64OpSimAlu.ext_mov _ _ _).trans
          ((CodeBufExtends.emitArm64Word _ _).trans (CodeBufExtends.emitArm64Word _ _))
  refine ⟨?_, relocOk_link R e2 rfl sz1 (Nat.le_refl _) (by omega) (by decide)⟩
  unfold depthGuard at eg
  have dw : depthWords ir.cfg ≤ measureCallPushWords ir.version ir.cfg := by rw [pw]; omega
  refine relocOk_link (q := i + depthWords ir.cfg - 1) (op := encodeBcond Cond.cs 0#19) (kind := fixupBcond19) R eg rfl ?_ ?_ ?_ hlen
  · unfold depthWords
    split <;> simp only [emitArm64Word_size, emitMovImm64ToBuf_size, hsz] <;> omega
  · unfold depthWords; omega
  · have : 0 < depthWords ir.cfg := by unfold depthWords; omega
    omega

/-- **The `callImm` slot in the relocated image**, at every call depth. -/
theorem call_slot_linked {arena : NativeArena} {env : HostEnv} {fixed : Bool} {ret : Arm64Rel.Stk} {tgt : UInt32}
    (R : relocOk cb offs = true) (hop : ir.getSlot st.vm.pc = .callImm tgt)
    (hvalid : (decide (tgt.toNat ≥ ir.numSlots) || ir.getSlot tgt.toNat == .empty) = false)
    (hinv : emv.isInvalidCallImm tgt = false) (hmc : emv.memCallStubOf st.vm.pc = none)
    (hver : emv.ver = ir.version) (hcfg : emv.cfg = ir.cfg)
    (hmax : ir.cfg.maxCallDepth < 2 ^ 64) (hbump : callStackBumpBytes ir.version ir.cfg < 2 ^ 64)
    (hlen : measureCallPushWords ir.version ir.cfg ≤ slack)
    (hsize : 11 ≤ st.vm.regs.size) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b)
    (hsz : b.bytes.size = 4 * i) (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc (.callImm tgt)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s)
    (I : MemInv ir.version arena env fixed true fb ret st s)
    (ho : ret.out st.vm.frames.size = false) (deep : env.stack.base.toNat + 192 + 80 * ir.cfg.maxCallDepth ≤ fb.toNat)
    (hret : ret.site (st.vm.pc + 1) = wordAddr base (i + measureCallPushWords ir.version ir.cfg + 1)) :
    (stepPackedIr ir sys st = .cont (called ir st tgt.toNat) ∧ ∃ k t, StepN arm64HostMachine k s t ∧
        Boundary t (called ir st tgt.toNat) n ∧
        AtWord base (applyArm64Fixups cb offs) (wordOf offs (emv.pcToBlockId tgt.toNat)) t ∧
        MemInv ir.version arena env fixed true fb ret (called ir st tgt.toNat) t ∧ ∀ x : BitVec 64, (r (.GPR 31#5) s).toNat ≤ x.toNat → t.mem x = s.mem x) ∨
      TrapStep base (applyArm64Fixups cb offs) ir sys st s .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } n
        (wordOf offs (emv.callDepthStubOf st.vm.pc)) := by
  obtain ⟨Ld, Lt⟩ := call_links (st := st) R hinv hmc hver hcfg hsz ext hlen
  exact call_slot hop hvalid hinv hmc hver hcfg hmax hbump hsize hcu hpc hcold hrel hw hsz ext hat Ld Lt I ho deep hret

/-- The length hypothesis holds for the runtime's configurations. -/
theorem push_short : ∀ v ∈ ([.v0, .v1, .v2, .v3] : List Version), ∀ gaps : Bool,
    measureCallPushWords v { AgaveConfig.forVersion v with enableStackFrameGaps := gaps } ≤ slack := by decide

#trjitt_verify_axioms div_halt
#trjitt_verify_axioms call_links
#trjitt_verify_axioms call_slot_linked
#trjitt_verify_axioms push_short

end Trjitt.Backend.Arm64CallDivDriver
