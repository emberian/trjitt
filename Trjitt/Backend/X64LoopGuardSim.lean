import Trjitt.Backend.X64SliceSim
import Trjitt.Backend.LoopSuperblock

/-! Host side of the unrolled superblock's skeleton on ZellicX86.

    `emitLoop` guards the four copies with `cmp r15, 4*cost; jl scalar` and
    debits each copy with a bare `sub r15, cost`. The scalar remainder's
    `sub r15, cost; jl ooc` is the ordinary block debit, `X64SliceSim.sim_header`. -/

namespace Trjitt.Backend.X64LoopGuardSim

open ZellicX86
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step
open Trjitt.Emit.X64Stepper
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.LoopSuperblock (threshold threshold_exact copies)

/-- **The four-trip guard.** `cmp r15, 4*cost; jl scalar` from the loop-head
    boundary leaves the meter and every guest register alone. The host falls
    through to copy 0 iff the guest holds at least `threshold cost` units,
    and otherwise stands at the image offset `j` of the scalar remainder.
    The `jl` may have been relaxed to either width. -/
theorem sim_loopGuard (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {tid scalar : UInt32} {j : Nat} {st : PackedIrState} {ms : X64Arch.MachineState}
    (cost : UInt32) (small : cost ≤ 0x1fffffff)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitJccRelaxFixup
      (emitAlu64ri32 b .cmp x64Cu (Int32.ofUInt32 (threshold cost))) .l scalar) cb)
    (hsize : cb.bytes.size < 2 ^ 31)
    (site : X64RelaxedJccAt (finalizeX64CodeBuf cb offs tid).1 .l
      (x64RemapOff cb offs
        (emitAlu64ri32 b .cmp x64Cu (Int32.ofUInt32 (threshold cost))).bytes.size)
      (x64RemapOff cb offs
        (emitJccRelaxFixup (emitAlu64ri32 b .cmp x64Cu (Int32.ofUInt32 (threshold cost))) .l
          scalar).bytes.size)
      j)
    (hj : j < (finalizeX64CodeBuf cb offs tid).1.size)
    (himg : (finalizeX64CodeBuf cb offs tid).1.size < 2 ^ 31)
    (hrel : X64Boundary ms.1 st 0)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    ∃ mt, StepN a.machine 2 ms mt ∧ X64Boundary mt.1 st 0 ∧
      X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
        (if st.vm.cu.toInt < (threshold cost).toNat then j
         else x64RemapOff cb offs
           (emitJccRelaxFixup (emitAlu64ri32 b .cmp x64Cu (Int32.ofUInt32 (threshold cost))) .l
             scalar).bytes.size)
        mt.1 ∧
      X64Frame a.profile.feat defaultZoneMap hotMask 0 ms.1 mt.1 := by
  have hcost : (threshold cost).toNat < 2 ^ 31 := (threshold_exact cost small).2
  generalize hb1 : emitAlu64ri32 b .cmp x64Cu (Int32.ofUInt32 (threshold cost)) = b1 at ext site ⊢
  generalize hb2 : emitJccRelaxFixup b1 .l scalar = b2 at ext site ⊢
  have hpure : b1.fixups = b.fixups ∧ b.bytes.size ≤ b1.bytes.size := by
    rw [← hb1]; exact pure_alu64ri32 _ _ _ _
  have hle12 : b1.bytes.size + 2 ≤ b2.bytes.size := by
    rw [← hb2]
    have h1 : ((b1.emitU8 0x0F).emitU8 ((0x80 + X64Cond.l.code).toUInt8)).bytes.size =
        b1.bytes.size + 2 := by
      change ((b1.bytes.push 0x0F).push _).size = _
      rw [ByteArray.size_push, ByteArray.size_push]
    have h2 := (CodeBuf.isPrefix_emitRel32Fixup
      ((b1.emitU8 0x0F).emitU8 ((0x80 + X64Cond.l.code).toUInt8)) scalar fixupKindJccRelax).1
    change _ ≤ (((b1.emitU8 0x0F).emitU8 ((0x80 + X64Cond.l.code).toUInt8)).emitRel32Fixup scalar
      fixupKindJccRelax).bytes.size
    omega
  have hb2le : b2.bytes.size ≤ cb.bytes.size := ext.bytes.1
  have ext1 : X64Ext b1 cb := by
    have h := X64Ext.emitJccRelaxFixup b1 .l scalar (by omega)
    rw [hb2] at h
    exact h.trans ext
  obtain ⟨hem, hoff⟩ := emittedAt_final offs tid hw hpure.1 hpure.2 ext1 wf
  have hbytes1 : b1.bytes = CodeBuf.pushBytes b.bytes
      ((alu64ri32 .cmp x64Cu (Int32.ofUInt32 (threshold cost))).map byteToU8) := by
    rw [← hb1]; exact emitAlu64ri32_bytes b .cmp x64Cu (Int32.ofUInt32 (threshold cost))
  obtain ⟨hcode, hsz⟩ := hem.to_bytesAt hat.2 hbytes1
  have htf : ms.1.cpu.rflags.tf = false := hrel.1.1
  have hx : ms.1.cpu.gpr.get x64Cu = st.vm.cu.toBitVec := by
    rw [hrel.2]; simp
  have hy : (Int32.ofUInt32 (threshold cost)).toBitVec.signExtend 64 =
      BitVec.ofNat 64 (threshold cost).toNat := ofUInt32_sext64 (threshold cost) hcost
  have hfallLt : x64RemapOff cb offs b2.bytes.size < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (x64RemapOff_le_self _ _ _) (by omega)
  have exec : ExecSteps a.profile (1 + 1) ms.1 (fun s' =>
      ∃ s1, StateAtFlags ms.1 s1
          (ms.1.cpu.rip.add (alu64ri32 .cmp x64Cu (Int32.ofUInt32 (threshold cost))).length)
          ms.1.cpu.gpr
          (fun f' => f' = { ms.1.cpu.rflags with rf := false }.arith
            (ms.1.cpu.gpr.get x64Cu - (Int32.ofUInt32 (threshold cost)).toBitVec.signExtend 64)
            (borrowSub (ms.1.cpu.gpr.get x64Cu)
              ((Int32.ofUInt32 (threshold cost)).toBitVec.signExtend 64) false)
            (overflowSub (ms.1.cpu.gpr.get x64Cu)
              ((Int32.ofUInt32 (threshold cost)).toBitVec.signExtend 64)
              (ms.1.cpu.gpr.get x64Cu -
                (Int32.ofUInt32 (threshold cost)).toBitVec.signExtend 64))
            (auxSub (ms.1.cpu.gpr.get x64Cu)
              ((Int32.ofUInt32 (threshold cost)).toBitVec.signExtend 64) false)) ∧
        StateAt s1 s'
          (if { s1.cpu.rflags with rf := false }.cond X64Cond.l.code then base.add j
           else base.add (x64RemapOff cb offs b2.bytes.size)) s1.cpu.gpr) := by
    refine ExecSteps.trans
      (step_cmp64ri32 a.profile ms.1 x64Cu (Int32.ofUInt32 (threshold cost)) htf
        (by rw [hat.1]; exact hcode)) (fun s1 h1 => ?_)
    have hload1 : CodeBuf.LoadedX64 a.profile.feat s1 base (finalizeX64CodeBuf cb offs tid).1 :=
      loadedX64_of_same_mem_pkru hat.2 (by rw [h1.base.proc_eq]) h1.base.pkru_eq
    have hrip1 : s1.cpu.rip = base.add (x64RemapOff cb offs b1.bytes.size) := by
      rw [h1.base.rip_eq, hat.1, addr_add_add, hoff, hsz]
    exact (jcc_either_rel8_or_rel32_spec a.profile s1 base _ .l _ _ j hload1 hrip1
      h1.base.tf_false (fun _ => (hload1 j hj).1) hfallLt (by omega) site).mono
      (fun s' h2 => ⟨s1, h1, h2⟩)
  obtain ⟨mt, hstep, s1, h1, h2⟩ := a.of_execSteps exec ms.2
  have htaken : ({ s1.cpu.rflags with rf := false } : Rflags).cond X64Cond.l.code =
      decide (st.vm.cu.toInt < (threshold cost).toNat) := by
    rw [rflags_cond_rf_false, h1.flags]
    change (Rflags.arith _ _ _ _ _).cond 12 = _
    rw [rflags_cond_l_sub (by omega), hx, hy, ofNat_toInt_of_lt (threshold cost).toNat hcost]
    rfl
  have hgpr : mt.1.cpu.gpr = ms.1.cpu.gpr := by
    rw [h2.gprs_eq, h1.base.gprs_eq]
  have hproc : mt.1.proc = ms.1.proc := h2.proc_eq.trans h1.base.proc_eq
  have hpk : mt.1.cpu.pkru = ms.1.cpu.pkru := h2.pkru_eq.trans h1.base.pkru_eq
  refine ⟨mt, hstep, ⟨⟨h2.tf_false, hrel.1.2.1, fun i => ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hgpr]
    exact hrel.1.2.2 i
  · rw [hgpr]
    exact hrel.2
  · rw [h2.rip_eq, htaken]
    by_cases hlt : st.vm.cu.toInt < (threshold cost).toNat <;> simp [hlt]
  · exact loadedX64_of_same_mem_pkru hat.2 (by rw [hproc]) hpk
  · refine X64Frame.of_proc_eq h2.tf_false hpk hproc (h2.vec_eq.trans h1.base.vec_eq)
      (h2.thread_eq.trans h1.base.thread_eq) (h2.acdf_eq.trans h1.base.acdf_eq) (fun reg _ => ?_)
      (fun h0 => absurd h0 (by decide))
    rw [hgpr]

/-- **An unchecked copy debit.** A bare `sub r15, cost` moves the boundary
    from no outstanding debit to `cost` outstanding, whatever the meter
    holds. That the guest can pay is `trips_sim`'s business, not the host's. -/
theorem sim_copyDebit (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {tid : UInt32} {st : PackedIrState} {ms : X64Arch.MachineState}
    (cost : UInt32) (hcost : cost.toNat < 2 ^ 31)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 cost)) cb)
    (hrel : X64Boundary ms.1 st 0)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    ∃ mt, StepN a.machine 1 ms mt ∧ X64Boundary mt.1 st cost.toNat ∧
      X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
        (x64RemapOff cb offs (emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 cost)).bytes.size)
        mt.1 ∧
      X64Frame a.profile.feat defaultZoneMap hotMask 0 ms.1 mt.1 := by
  generalize hb1 : emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 cost) = b1 at ext ⊢
  have hpure : b1.fixups = b.fixups ∧ b.bytes.size ≤ b1.bytes.size := by
    rw [← hb1]; exact pure_alu64ri32 _ _ _ _
  obtain ⟨hem, hoff⟩ := emittedAt_final offs tid hw hpure.1 hpure.2 ext wf
  have hbytes1 : b1.bytes = CodeBuf.pushBytes b.bytes
      ((alu64ri32 .sub x64Cu (Int32.ofUInt32 cost)).map byteToU8) := by
    rw [← hb1]; exact emitAlu64ri32_bytes b .sub x64Cu (Int32.ofUInt32 cost)
  obtain ⟨hcode, hsz⟩ := hem.to_bytesAt hat.2 hbytes1
  have htf : ms.1.cpu.rflags.tf = false := hrel.1.1
  have hx : ms.1.cpu.gpr.get x64Cu = st.vm.cu.toBitVec := by
    rw [hrel.2]; simp
  have hy : (Int32.ofUInt32 cost).toBitVec.signExtend 64 = BitVec.ofNat 64 cost.toNat :=
    ofUInt32_sext64 cost hcost
  obtain ⟨mt, hstep, h1⟩ := a.of_execSteps
    (step_sub64ri32_flags a.profile ms.1 x64Cu (Int32.ofUInt32 cost) htf
      (by rw [hat.1]; exact hcode)) ms.2
  have hgpr : mt.1.cpu.gpr = ms.1.cpu.gpr.set x64Cu (ms.1.cpu.gpr.get x64Cu -
      (Int32.ofUInt32 cost).toBitVec.signExtend 64) := h1.base.gprs_eq
  have hproc : mt.1.proc = ms.1.proc := h1.base.proc_eq
  have hpk : mt.1.cpu.pkru = ms.1.cpu.pkru := h1.base.pkru_eq
  refine ⟨mt, hstep, ⟨⟨h1.base.tf_false, hrel.1.2.1, fun i => ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hgpr, gprs_get_set_ne _ (hostReg_ne_x64Cu i).symm]
    exact hrel.1.2.2 i
  · rw [hgpr, gprs_get_set_self, hx, hy]
  · rw [h1.base.rip_eq, hat.1, addr_add_add, hoff, hsz]
  · exact loadedX64_of_same_mem_pkru hat.2 (by rw [hproc]) hpk
  · refine X64Frame.of_proc_eq h1.base.tf_false hpk hproc h1.base.vec_eq h1.base.thread_eq
      h1.base.acdf_eq (fun reg hreg => ?_)
      (fun h0 => absurd h0 (by decide))
    rw [hgpr, gprs_get_set_ne _ (hotMask_ne_cu reg hreg)]

#trjitt_verify_axioms sim_loopGuard
#trjitt_verify_axioms sim_copyDebit

end Trjitt.Backend.X64LoopGuardSim
