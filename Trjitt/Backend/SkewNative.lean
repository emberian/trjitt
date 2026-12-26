-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64SkewPair
import Trjitt.Backend.X64CompiledHelpers
import Trjitt.Backend.Arm64SkewLdx
import Trjitt.Backend.Arm64Relocation
import Trjitt.Backend.SkewWindows
import Trjitt.Backend.Arm64SkewWitness
import Trjitt.Backend.SkewGrowthWitness

/-! Native load proofs for checked skew tables. These statements concern
the load code in the final images and the host's response to a miss. -/
namespace Trjitt.Backend.X64CompiledHelpers
open Sbpf Ir X64HostOracle X64ServingHost.LazyReader X64DriverTotal X64OpSimSlow X64Emit

/-- The actual translated-load label of a compiled image, instantiated
with a host which writes the candidate length in machine memory. -/
theorem compiled_reader {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv}
    (C : Capacity) (a : X64Arch) (h : DriverFits ir plan)
    (gaps : plan.cfg.enableStackFrameGaps = false)
    (len : (compileX64 ir plan).code.size ≤ env.code.len)
    (size : (compileX64 ir plan).code.size < 2 ^ 31) :
    LoadsAt a (reader C ir.version a.profile env) plan.cfg (compileX64 ir plan).code
      (finalAt ir plan (ir.numSlots + 1)) :=
  compiled_loadsAt h gaps len size

#trjitt_verify_axioms compiled_reader
#trjitt_verify_axioms X64StoreFault.LoadTranslated
end Trjitt.Backend.X64CompiledHelpers

namespace Trjitt.Backend.Arm64Relocation

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64OpSimDiv Trjitt.Backend.Arm64SlowMem
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64OpSimDivMacro (divOp)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx)

variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {i n : Nat} {s : ArmState}
  {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {emv : EmitEnv} {env : HostEnv}
  {L : HostLayout} {w : MemWidth} {dst src : Reg} {off : Int16}

/-- Derive both branches of a possibly host-served load from the relocation check. -/
theorem ldx_slot_linked_oracle {P : HostLayout → GuestMem → Prop} [X64HostOracle.ReadableTable P]
    {T : Nat} (R : relocOk cb offs = true)
    (H : HostCallContract ir.version env sys P) (g : HostSide)
    (hop : ir.getSlot st.vm.pc = .ldx w dst src off) (hd : dst.toNat < 10) (hs : src.toNat < 11)
    (hg : ir.cfg.enableStackFrameGaps = false)
    (hsize : 11 ≤ st.vm.regs.size) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b)
    (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc (.ldx w dst src off)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s)
    (helper : HelperAt false base (wordOf offs emv.helperLoadSlow) s (lazyLoadHelperWords ir.version))
    (hm : HostMem ir.version env L st.vm.mem T s P) (hwf : EnvWf env)
    (hx : r (.GPR xCtx) s = env.ctx) (hT : (r (.GPR 29#5) s).toNat = T) (hsp : CheckSPAlignment s)
    (hlo : env.stack.base.toNat + 176 ≤ (r (.GPR 31#5) s).toNat)
    (hST : (r (.GPR 31#5) s).toNat ≤ T)
    (hhi : T + 160 ≤ env.stack.base.toNat + env.stack.len) :
    let addr := st.vm.getReg src + sextInt64 off.toInt
    (∃ x t k, stepPackedIr ir sys st = .cont (wrote st dst x (st.vm.pc + 1)) ∧
      StepN (oracleMachine H) k (s, g) (t, g) ∧
      Boundary t (wrote st dst x (st.vm.pc + 1)) n ∧
      AtWord base (applyArm64Fixups cb offs) (i + measureOpWords emv st.vm.pc (.ldx w dst src off)) t ∧
      AfterRead ir.version env P L st.vm.mem T (gprOf dst) s t) ∨
      ReadTrap H L T base ir st s g w addr (wordOf offs (emv.avLoadStubOf st.vm.pc)) := by
  have m1 : measureSlowLoadWords src off = measureAddImm64DeltaWords xTmp1 (gprOf src) (Int32.ofInt off.toInt) + 6 := rfl
  obtain ⟨c, t⟩ := access_sites (q := i + measureSlowLoadWords src off - 4) R
    ((CodeBufExtends.emitArm64Word _ (encodeLoadWidth w (gprOf dst) xTmp1 0#12)).trans ext)
    (by simp only [emitArm64Word_size, emitAddImm64DeltaToBuf_size, hsz]; omega)
  rw [show i + measureSlowLoadWords src off - 4 + 2 = i + measureSlowLoadWords src off - 2 by omega] at t
  exact ldx_slot_oracle H g hop hd hs hg hsize hcu hpc hcold hrel hw hsz ext hat c t helper hm hwf hx hT hsp hlo hST hhi

#trjitt_verify_axioms ldx_slot_linked_oracle
end Trjitt.Backend.Arm64Relocation
