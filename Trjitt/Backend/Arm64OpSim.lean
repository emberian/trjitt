import Trjitt.Backend.Arm64MemCallProofs

/-!
# Guest steps against emitted ARM64 words

Each theorem takes one `stepPackedIr` step of an arbitrary program at an arbitrary state and
exhibits the host steps of the words `emitOpToBuf` produced for that slot, re-establishing the
block boundary relation with one unit less of pre-deducted CU. The layout premise is the one
the relocation-aware emission specs use: the op's words were appended to a buffer that the
final buffer extends, and the relocated final image is loaded.
-/

namespace Trjitt.Backend.Arm64OpSim

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.TargetCfgSim

/-- The state after a fast-path slot that charges one CU, writes `dst` and falls through. -/
def afterWrite (st : PackedIrState) (dst : Reg) (v : UInt64) : PackedIrState :=
  PackedIrState.setReg
    { st with vm := { st.vm with cu := st.vm.cu - 1 }, coldMidBlock := false } dst v (st.vm.pc + 1)

/-- A register-register 64-bit ALU slot that does not trap continues with the result in `dst`. -/
theorem stepPackedIr_alu64Reg {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {aop : AluOp} {dst src : Reg} {v : UInt64}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Reg aop dst src)
    (hv : evalAlu64 ir.version aop false (st.vm.getReg dst) (st.vm.getReg src) = some v) :
    stepPackedIr ir sys st = .cont (afterWrite st dst v) := by
  have hv' : evalAlu64 ir.version aop false
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst)
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } src) = some v := hv
  unfold stepPackedIr
  rw [ite_eq_right hcu, ite_eq_right (Nat.not_le.mpr hpc), hcold, Bool.false_and,
    ite_eq_right (by decide), hop]
  simp only [stepOpView, hv', IrOpView.slotSpan, Bool.false_and]
  rfl

/-- One CU of the pre-deducted block debit has been consumed. -/
theorem cu_refund_step (cu : Int64) (n : Nat) :
    cu.toBitVec - BitVec.ofNat 64 (n + 1) = (cu - 1).toBitVec - BitVec.ofNat 64 n := by
  have h1 : (cu - 1).toBitVec = cu.toBitVec - 1#64 := rfl
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- Writing `dst` on both sides preserves the boundary. The host frame may clobber only the
    host register of `dst`. -/
theorem boundary_afterWrite {zones : ZoneMap} {s t : ArmState} {st : PackedIrState} {n : Nat}
    {dst : Reg} {v : UInt64} (hd : dst.toNat < 11) (hsize : st.vm.regs.size = 11)
    (hrel : Boundary s st (n + 1))
    (hf : Arm64Frame zones (regBit (gprOf dst).toNat) 0 s t)
    (hval : r (.GPR (gprOf dst)) t = v.toBitVec) :
    Boundary t (afterWrite st dst v) n := by
  obtain ⟨_, hcu, hregs⟩ := hrel
  refine ⟨hf.err, ?_, ?_⟩
  · have hne : xCu ≠ gprOf dst := fun h => sbpfGpr_ne_xCu hd h.symm
    rw [hf.gpr xCu (regBit_disj_of_ne hne.symm), hcu]
    exact cu_refund_step st.vm.cu n
  · intro i
    by_cases hi : i.val = dst.toNat
    · have hreg : i.val.toUInt8 = dst := by
        apply UInt8.eq_of_toBitVec_eq
        apply BitVec.eq_of_toNat_eq
        show (UInt8.ofNat i.val).toNat = dst.toNat
        rw [UInt8.toNat_ofNat', hi]
        exact Nat.mod_eq_of_lt (by omega)
      have hgpr : sbpfGpr i.val = gprOf dst := by rw [hi]; rfl
      rw [hgpr, hval, hreg]
      change v.toBitVec = (VmState.getReg (VmState.setReg _ dst v) dst).toBitVec
      rw [vmState_getReg_setReg_self _ dst v (by change dst.toNat < st.vm.regs.size; omega)]
    · have hne : sbpfGpr i.val ≠ gprOf dst := fun h => hi (sbpfGpr_inj i.isLt hd h)
      have hregNe : i.val.toUInt8 ≠ dst := by
        intro h
        apply hi
        have := congrArg UInt8.toNat h
        have hlt : i.val < 256 := by omega
        simpa [Nat.toUInt8, Nat.mod_eq_of_lt hlt] using this
      rw [hf.gpr (sbpfGpr i.val) (regBit_disj_of_ne hne.symm), hregs i]
      change _ = (VmState.getReg (VmState.setReg _ dst v) i.val.toUInt8).toBitVec
      rw [vmState_getReg_setReg_ne _ dst i.val.toUInt8 v hregNe]
      rfl

/-- A word without a relocation is fetched from the final image wherever it was emitted. -/
theorem fetch_emitted_word {b cb : CodeBuf} {offs : Array UInt32} {base : BitVec 64} {i : Nat}
    {op : BitVec 32} {s : ArmState} (hw : CodeBufFixupsWf b) (hs : b.bytes.size = 4 * i)
    (he : CodeBufExtends (b.emitArm64Word op) cb)
    (hl : CodeBuf.LoadedArm64 s base (applyArm64Fixups cb offs)) :
    fetch_inst (wordAddr base i) s = some op := by
  have hspan : CodeBuf.SliceAt (b.emitArm64Word op).bytes (4 * i) (CodeBuf.wordsToLEBytes [op]) := by
    rw [← hs]
    exact CodeBuf.sliceAt_emitArm64Words b [op]
  exact (applyArm64Fixups_programLoadedAt_of_pure_span (b₁ := b.emitArm64Word op) hl hw rfl he hs
    hspan).fetch_zero

/-- **Register-register `add`, `sub`, `or`, `xor`, `mov`.** For every program, every state at
    such a slot and every position of the slot's words in the relocated image, the emitted
    words simulate the guest step and end exactly where the next slot's words begin. -/
theorem sim_alu64Reg_basic (zones : ZoneMap) (base : BitVec 64)
    (b cb : CodeBuf) (offs : Array UInt32) (env : EmitEnv) (i n : Nat)
    (ir : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState) (s : ArmState)
    (aop : AluOp) (dst src : Reg)
    (hbasic : aop = .add ∨ aop = .sub ∨ aop = .or ∨ aop = .xor ∨ aop = .mov)
    (hd : dst.toNat < 11) (hs : src.toNat < 11) (hsize : st.vm.regs.size = 11)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Reg aop dst src)
    (hrel : Boundary s st (n + 1))
    (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitOpToBuf b env st.vm.pc (.alu64Reg aop dst src)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    ∃ st' t k, stepPackedIr ir sys st = .cont st' ∧ st'.vm.pc = st.vm.pc + 1 ∧
      StepN arm64HostMachine k s t ∧ Boundary t st' n ∧
      AtWord base (applyArm64Fixups cb offs) (i + k) t ∧
      (emitOpToBuf b env st.vm.pc (.alu64Reg aop dst src)).bytes.size = 4 * (i + k) := by
  obtain ⟨hload, hpcs⟩ := hat
  have herr : r .ERR s = .None := hrel.1
  have hrd : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 hd
  have hrs : gprOf src ≠ 31#5 := sbpfGpr_ne_31 hs
  have hdv : r (.GPR (gprOf dst)) s = (st.vm.getReg dst).toBitVec := by
    have h := hrel.2.2 ⟨dst.toNat, hd⟩
    simpa [gprOf] using h
  have hsv : r (.GPR (gprOf src)) s = (st.vm.getReg src).toBitVec := by
    have h := hrel.2.2 ⟨src.toNat, hs⟩
    simpa [gprOf] using h
  -- Common closing step once the host effect of a single emitted word on `s` is known.
  have close : ∀ (v : UInt64) (w : BitVec 32),
      evalAlu64 ir.version aop false (st.vm.getReg dst) (st.vm.getReg src) = some v →
      emitOpToBuf b env st.vm.pc (.alu64Reg aop dst src) = b.emitArm64Word w →
      (fetch_inst (wordAddr base i) s = some w →
        Arm64Frame zones (regBit (gprOf dst).toNat) 0 s (runSteps stepi_arm64_ext 1 s) ∧
        r .PC (runSteps stepi_arm64_ext 1 s) = wordAddr base i + 4#64 ∧
        r (.GPR (gprOf dst)) (runSteps stepi_arm64_ext 1 s) = v.toBitVec) →
      ∃ st' t k, stepPackedIr ir sys st = .cont st' ∧ st'.vm.pc = st.vm.pc + 1 ∧
        StepN arm64HostMachine k s t ∧ Boundary t st' n ∧
        AtWord base (applyArm64Fixups cb offs) (i + k) t ∧
        (emitOpToBuf b env st.vm.pc (.alu64Reg aop dst src)).bytes.size = 4 * (i + k) := by
    intro v w hv hemit host
    rw [hemit] at ext
    obtain ⟨hf, hpc', hval⟩ := host (fetch_emitted_word hw hsz ext hload)
    refine ⟨afterWrite st dst v, _, 1, stepPackedIr_alu64Reg hcu hpc hcold hop hv, rfl,
      stepN_arm64HostMachine_of_runSteps 1 s, boundary_afterWrite hd hsize hrel hf hval,
      ⟨loadedArm64_of_program_eq hload hf.prog, ?_⟩, ?_⟩
    · rw [hpc', wordAddr_succ]
    · rw [hemit, emitArm64Word_size, hsz]; omega
  rcases hbasic with rfl | rfl | rfl | rfl | rfl
  · refine close (st.vm.getReg dst + st.vm.getReg src) _ rfl rfl (fun hfetch => ?_)
    obtain ⟨hf, hpc', hval⟩ := (stepSpec_addReg64 zones (wordAddr base i) (gprOf dst) (gprOf dst)
      (gprOf src) hrd hrd hrs).sound s herr ⟨hpcs, hfetch⟩
    exact ⟨hf, hpc', by rw [hval, hdv, hsv]; rfl⟩
  · refine close (st.vm.getReg dst - st.vm.getReg src) _ rfl rfl (fun hfetch => ?_)
    obtain ⟨hf, hpc', hval⟩ := (stepSpec_subReg64 zones (wordAddr base i) (gprOf dst) (gprOf dst)
      (gprOf src) hrd hrd hrs).sound s herr ⟨hpcs, hfetch⟩
    exact ⟨hf, hpc', by rw [hval, hdv, hsv]; rfl⟩
  · refine close (st.vm.getReg dst ||| st.vm.getReg src) _ rfl rfl (fun hfetch => ?_)
    obtain ⟨hf, hpc', hval⟩ := (stepSpec_orrReg64 zones (wordAddr base i) (gprOf dst) (gprOf dst)
      (gprOf src) hrd hrd hrs).sound s herr ⟨hpcs, hfetch⟩
    exact ⟨hf, hpc', by rw [hval, hdv, hsv]; rfl⟩
  · refine close (st.vm.getReg dst ^^^ st.vm.getReg src) _ rfl rfl (fun hfetch => ?_)
    obtain ⟨hf, hpc', hval⟩ := (stepSpec_eorReg64 zones (wordAddr base i) (gprOf dst) (gprOf dst)
      (gprOf src) hrd hrd hrs).sound s herr ⟨hpcs, hfetch⟩
    exact ⟨hf, hpc', by rw [hval, hdv, hsv]; rfl⟩
  · by_cases hsame : dst = src
    · -- `mov r, r` emits nothing: the host stays put and the guest rewrites `dst` with itself.
      subst hsame
      have hemit : emitOpToBuf b env st.vm.pc (.alu64Reg .mov dst dst) = b := by
        simp [emitOpToBuf, emitAlu64RegToBuf]
      refine ⟨afterWrite st dst (st.vm.getReg dst), s, 0,
        stepPackedIr_alu64Reg hcu hpc hcold hop rfl, rfl, .zero s,
        boundary_afterWrite hd hsize hrel
          ((Arm64Frame.refl zones s herr).weaken (by simp) (by decide)) hdv,
        ⟨hload, hpcs⟩, by rw [hemit, hsz]; rfl⟩
    · have hemit : emitOpToBuf b env st.vm.pc (.alu64Reg .mov dst src) =
          b.emitArm64Word (encodeMovReg64 (gprOf dst) (gprOf src)) := by
        simp [emitOpToBuf, emitAlu64RegToBuf, hsame]
      refine close (st.vm.getReg src) _ rfl hemit (fun hfetch => ?_)
      obtain ⟨hf, hpc', hval⟩ := (stepSpec_movReg64 zones (wordAddr base i) (gprOf dst)
        (gprOf src) hrd hrs).sound s herr ⟨hpcs, hfetch⟩
      exact ⟨hf, hpc', by rw [hval, hsv]⟩

#trjitt_verify_axioms stepPackedIr_alu64Reg
#trjitt_verify_axioms cu_refund_step
#trjitt_verify_axioms boundary_afterWrite
#trjitt_verify_axioms fetch_emitted_word
#trjitt_verify_axioms sim_alu64Reg_basic

end Trjitt.Backend.Arm64OpSim
