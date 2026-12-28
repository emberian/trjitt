import Trjitt.Backend.Arm64ProgramSlots

/-!
# Falling off the end of a compiled ARM64 program

A guest that goes past the last slot arrives at the overrun entry. `overrun_run`: there the host reports what
the guest's next step does, `outOfCompute` when the meter is used up and `executionOverrun` otherwise.
-/

namespace Trjitt.Backend.Arm64ProgramSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64OpSimDiv
open Trjitt.Backend.Arm64Call Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64FaultPath
open Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Walk Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xCtx xCu sbpfGpr)

variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}

theorem sle_zero (cu : Int64) : evalJcc64 .sle (.ofBitVec cu.toBitVec) (.ofBitVec (BitVec.zeroExtend 64 0#12)) = decide (cu ≤ 0) := by
  show decide (Int64.ofUInt64 (UInt64.ofBitVec cu.toBitVec) ≤ Int64.ofUInt64 (.ofBitVec (BitVec.zeroExtend 64 0#12))) = _
  rw [show Int64.ofUInt64 (.ofBitVec (BitVec.zeroExtend 64 0#12)) = 0 from by decide, show Int64.ofUInt64 (UInt64.ofBitVec cu.toBitVec) = cu from rfl]

theorem ep_grew (e : UInt32) (b : CodeBuf) (c : ExitCode) : Grew b (emitEpEntry e b c) := inferInstance

theorem bcond_grew (b : CodeBuf) (c : BitVec 4) (t : UInt32) (n : Bool) : Grew b (emitBcondToTarget b c t n) := inferInstance

/-- **At the stop entry** the host reports the halt of a guest that has no slot to run at `pc`: out of compute, or `code` behind one unit. -/
theorem stop_at (F : Fits ir plan) (R : relocOk (fin ir plan).1 (fin ir plan).2 = true) {bC : CodeBuf} (E : Epilogue bC (fin ir plan).1 (fidWord ir plan 14)) {vm : VmState} {s : ArmState}
    (hpc : vm.pc = if ir.getSlot ir.entryPc == .empty then ir.entryPc else ir.numSlots) (rel : Boundary s { vm := vm } 0) (at' : AtWord base (image ir plan) (fidWord ir plan 6) s)
    (ctx : r (.GPR xCtx) s = env.ctx) (fp : r (.GPR 29#5) s = fb) (caller : Caller env.ctx sp ra fb s.mem) :
    ∃ k t, StepN arm64HostMachine k s t ∧ (if vm.cu ≤ 0 then haltRel env.ctx sp ra .outOfCompute vm t else
      haltRel env.ctx sp ra (if ir.getSlot ir.entryPc == .empty then .invalidCallTarget else .executionOverrun) { vm with cu := vm.cu - 1 } t) := by
  obtain ⟨b, w, z, x⟩ := F.overrun.word F
  have small : ∀ {b' : CodeBuf}, CodeBufExtends b' (fin ir plan).1 → b'.bytes.size < 2 ^ 32 := fun e => Nat.lt_of_le_of_lt e.bytesPrefix.1 F.code
  unfold overrunEntry emitStopEntry at x
  rw [← hpc] at x
  dsimp only at x
  generalize h4 : (emitBcondToTarget (((emitMovImm64ToBuf b xTmp1 (UInt64.ofNat vm.pc)).emitArm64Word (encodeStr64 xTmp1 xCtx 24#12)).emitArm64Word
    (Arm64Emit.encodeCmpImm64 xCu 0#12)) Cond.le (fid plan 1) true).emitArm64Word (encodeSubImm64 xCu xCu 1#12) = b4 at x
  have x4 : CodeBufExtends b4 (fin ir plan).1 := by
    split at x
    · have y := ((ep_grew _ _ _).ext (small x)).trans x
      exact (CodeBufExtends.emitArm64Word _ _).trans ((CodeBufExtends.emitArm64Word _ _).trans y)
    · exact ((ep_grew _ _ _).ext (small x)).trans x
  subst h4
  have x3 := (CodeBufExtends.emitArm64Word _ _).trans x4
  have x2 := (fixup_ext (op := encodeBcond Cond.le 0#19) (tgt := fid plan 1) (kind := fixupBcond19) R x3 (by
    simp only [emitBcondToTarget, ↓reduceIte, emitFixupWord_size]; omega)).trans x3
  have x1 := (CodeBufExtends.emitArm64Word _ _).trans x2
  have x0 := (CodeBufExtends.emitArm64Word _ _).trans x1
  have hC := caller.ctxHi
  -- the pc, and the test of the meter
  obtain ⟨t1, h1, v1⟩ := run_mov (rd := xTmp1) (by decide) (UInt64.ofNat vm.pc) (⟨rel.1, w, z, at'⟩ : Here base (image ir plan) b (fidWord ir plan 6) s) x0
  have w1 := (Walk.start ⟨rel.1, w, z, at'⟩).pure h1
  obtain ⟨t2, w2, o2⟩ := w1.str64 24#12 (by decide) (by decide) x1 (a := env.ctx + 192#64) (v := BitVec.ofNat 64 vm.pc)
    (by rw [w1.gpr xCtx (by unfold Spares; decide), ctx]; rfl) (by rw [v1]; rfl)
  obtain ⟨t3, h3, c3⟩ := run_flag (flag_cmpImm64 (rn := xCu) 0#12 (cond := .sle) (by decide)) w2.here x2
  have cu2 : r (.GPR xCu) t2 = vm.cu.toBitVec := by
    rw [w2.gpr xCu (by unfold Spares; decide), rel.2.1]; exact BitVec.sub_zero _
  rw [cu2, sle_zero] at c3
  have c3 : ConditionHolds Cond.le t3 = decide (vm.cu ≤ 0) := c3
  have w3 := w2.pure h3
  have z3 := w3.here.pos
  have j3 := run_bcond true (by decide) (by decide) w3.here x3
    (relocOk_link (op := encodeBcond Cond.le 0#19) (kind := fixupBcond19) R x3 rfl z3 (Nat.le_refl _) (by simp [measureBcondWords]) (by decide))
  rw [c3] at j3
  have s192 : (env.ctx + 192#64).toNat = env.ctx.toNat + 192 := add_toNat (i := 192) (by omega)
  by_cases hle : vm.cu ≤ 0
  · simp only [hle, ↓reduceIte]
    rw [ite_eq_left (by simpa using hle)] at j3
    obtain ⟨u, ⟨k, hk⟩, ha, he, hgpr, hm⟩ := w3.jumps j3
    have key : ∀ j : Fin 11, Spares (0 ||| regBit xTmp1.toNat ||| flagsBit ||| 0) (sbpfGpr j.val) := by unfold Spares; decide
    obtain ⟨bO, y1, y2, y3⟩ := F.epilogue.2.1.word F
    obtain ⟨k', t, hk', hh⟩ := entry_halt (vm := vm) E (⟨he, y1, y2, ha⟩ : Here base (image ir plan) bO _ u) y3 (entry_link R y2 y3)
      ⟨he, (hgpr xCu (by unfold Spares; decide)).trans rel.2.1, fun j => (hgpr _ (key j)).trans (rel.2.2 j)⟩
      ((hgpr _ (by unfold Spares; decide)).trans ctx) ((hgpr _ (by unfold Spares; decide)).trans fp)
      (by rw [hm]; exact caller.write (d := 192) (by omega) _) (by rw [hm]; exact read_same (by omega) (by omega))
    exact ⟨_, t, hk.trans hk', hh⟩
  · simp only [hle, ↓reduceIte]
    rw [ite_eq_right (by simpa using hle)] at j3
    obtain ⟨t4, h4⟩ := fall j3 (b' := emitBcondToTarget (((emitMovImm64ToBuf b xTmp1 (UInt64.ofNat vm.pc)).emitArm64Word (encodeStr64 xTmp1 xCtx 24#12)).emitArm64Word
        (Arm64Emit.encodeCmpImm64 xCu 0#12)) Cond.le (fid plan 1) true)
      ((bcond_grew _ _ _ _).wf (small x3) w3.here.wf) (by rw [emitBcondToTarget_size, z3]; omega)
    have w4 := w3.pure h4
    obtain ⟨t5, h5, v5⟩ := run_word (.of_step fun a => stepSpec_subImm64 _ a xCu xCu 1#12 (by decide)) w4.here x4
    have w5 := w4.pure h5
    have cu4 : r (.GPR xCu) t4 = vm.cu.toBitVec := by
      rw [w4.gpr xCu (by unfold Spares; decide), rel.2.1]; exact BitVec.sub_zero _
    have key : ∀ j : Fin 11, Spares (0 ||| regBit xTmp1.toNat ||| flagsBit ||| 0 ||| regBit xCu.toNat) (sbpfGpr j.val) := by unfold Spares; decide
    -- the guest's state, home from here
    have home : Homeward env sp ra fb { vm with cu := vm.cu - 1 } (Memory.write_bytes 8 (env.ctx + 192#64) (BitVec.ofNat 64 vm.pc) s.mem) t5 :=
      ⟨by rw [v5, cu4]; rfl, fun j => (w5.gpr _ (key j)).trans (rel.2.2 j), (w5.gpr _ (by unfold Spares; decide)).trans ctx, (w5.gpr _ (by unfold Spares; decide)).trans fp,
        caller.write (d := 192) (by omega) _, read_same (by omega) (by omega)⟩
    by_cases he : (ir.getSlot ir.entryPc == .empty) = true
    · simp only [he, ↓reduceIte]
      rw [ite_eq_left he] at x
      have y3 := x
      have y2 := ((ep_grew _ _ _).ext (small x)).trans x
      have y1 := (CodeBufExtends.emitArm64Word _ _).trans y2
      obtain ⟨t6, w6, -, o6⟩ := w5.word (word_movz64 (by decide) (BitVec.ofNat 16 faultKindUnsupported.toNat) 0#2) y1
      have hv6 := home.keep o6
      obtain ⟨t7, w7, o7⟩ := w6.str32 65#12 (by decide) (by decide) y2 (a := env.ctx + BitVec.ofNat 64 0x104) (by rw [hv6.ctx]; rfl) rfl
      exact (hv6.write (d := 0x104) (n := 4) (by decide) (by decide) _ o7).enter R E w7 y3
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right he] at x
      exact home.enter R E w5 x

/-- **Past the last slot**, with the guest in its registers. -/
theorem overrun_at (X : Setting ir plan H base fb) {st : PackedIrState} {s : ArmState} (hpc : st.vm.pc = ir.numSlots)
    (rel : Boundary s st 0) (at' : AtWord base (image ir plan) (fidWord ir plan 6) s) (ctx : r (.GPR xCtx) s = env.ctx) (fp : r (.GPR 29#5) s = fb) (caller : Caller env.ctx sp ra fb s.mem) :
    ∃ code vm, stepPackedIr ir sys st = .halt code vm ∧ ∃ k t, StepN arm64HostMachine k s t ∧ haltRel env.ctx sp ra code vm t := by
  obtain ⟨bC, E⟩ := X.epilogue
  have hs : ¬ (ir.getSlot ir.entryPc == .empty) = true := by rw [X.cov.start]; decide
  obtain ⟨k, t, run, hh⟩ := stop_at X.cov.fits X.cov.reloc E (vm := st.vm) (by rw [ite_eq_right hs]; exact hpc) rel at' ctx fp caller
  by_cases hle : st.vm.cu ≤ 0
  · rw [ite_eq_left hle] at hh
    exact ⟨_, _, stepPackedIr_cu_le_zero ir sys st hle, k, t, run, hh⟩
  · rw [ite_eq_right hle, ite_eq_right hs] at hh
    exact ⟨_, _, by unfold stepPackedIr; rw [ite_eq_right hle, ite_eq_left (Nat.le_of_eq hpc.symm)], k, t, run, hh⟩

theorem overrun_run (X : Setting ir plan H base fb) {st : PackedIrState} {s : ArmState} (hpc : st.vm.pc = ir.numSlots)
    (L : Live ir plan env base sp ra fb st 0 (fidWord ir plan 6) s) :
    ∃ code vm, stepPackedIr ir sys st = .halt code vm ∧ ∃ k t, StepN arm64HostMachine k s t ∧ haltRel env.ctx sp ra code vm t :=
  overrun_at X hpc L.rel L.at' L.ctx L.fp L.caller

#trjitt_verify_axioms stop_at
#trjitt_verify_axioms overrun_run

end Trjitt.Backend.Arm64ProgramSim
