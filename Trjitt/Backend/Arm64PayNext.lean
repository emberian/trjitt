-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64Walk
import Trjitt.Backend.Arm64Relocation
import Trjitt.Tactics.OpenPrivate

/-!
# Paying for the next block in front of its label

A block that shares its windows enters the next one behind that block's checks, so it pays for it first (`emitPayToBuf`). `pay_host`: the host stands at `body`
with the units debited, or, if they do not suffice, at `child` with all of them.
-/

namespace Trjitt.Backend.Arm64Walk
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64MemCallProofs Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64IsaLemmas (xCu xTmp1)
open_private Trjitt.Backend.Arm64MemCallProofs.sub_lt from Trjitt.Backend.Arm64MemCallProofs

set_option autoImplicit false

variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {i : Nat} {s : ArmState}

local notation "img" => applyArm64Fixups cb offs

/-- The meter, the first scratch register and the flags. -/
abbrev payMask : UInt32 := regBit xTmp1.toNat ||| (regBit xCu.toNat ||| flagsBit)

theorem widen {m : UInt32} {t : ArmState} (h : Arm64Frame defaultZoneMap m 0 s t) (hm : ((m &&& payMask) == m) = true) : Arm64Frame defaultZoneMap payMask 0 s t :=
  h.weaken hm (by decide)

/-- The debit `c` is taken, and `lt` says that there was less. -/
structure Debited (base : BitVec 64) (im : ByteArray) (s : ArmState) (b' : CodeBuf) (q : Nat) (c : BitVec 64) (t : ArmState) : Prop where
  run   : ∃ k, StepN arm64HostMachine k s t
  frame : Arm64Frame defaultZoneMap payMask 0 s t
  here  : Here base im b' q t
  cu    : r (.GPR xCu) t = r (.GPR xCu) s - c
  less  : ConditionHolds Cond.lt t = decide ((r (.GPR xCu) s).toInt < c.toInt)

/-- One word that takes the debit `c`. -/
theorem debit_word {op : BitVec 32} {c : BitVec 64} (h : Here base img b i s) (ext : CodeBufExtends (b.emitArm64Word op) cb)
    (step : ∀ addr, r .PC s = addr → fetch_inst addr s = some op →
      stepi_arm64_ext s = w (.GPR xCu) (r (.GPR xCu) s - c) (write_pstate (AddWithCarry (r (.GPR xCu) s) (~~~c) 1#1).2 (w .PC (addr + 4#64) s))) :
    ∃ t, Debited base img s (b.emitArm64Word op) (i + 1) c t ∧ r (.GPR xTmp1) t = r (.GPR xTmp1) s := by
  have e := step _ h.at'.2 (fetch_emitted_word h.wf h.pos ext h.at'.1)
  have hf := arm64Frame_w_gpr_pstate_pc defaultZoneMap xCu (by decide) (r (.GPR xCu) s - c) (AddWithCarry (r (.GPR xCu) s) (~~~c) 1#1).2 (wordAddr base i + 4#64) h.err
  have run := stepN_arm64HostMachine_of_runSteps 1 s
  rw [show runSteps stepi_arm64_ext 1 s = stepi_arm64_ext s from rfl, e] at run
  refine ⟨_, ⟨⟨1, run⟩, widen hf (by decide), ⟨hf.err, h.wf.emitArm64Word op, by rw [emitArm64Word_size, h.pos]; omega,
    loadedArm64_of_program_eq h.at'.1 hf.prog, ?_⟩, r_of_w_same, sub_lt _ _ _⟩, hf.gpr xTmp1 (by decide)⟩
  rw [r_of_w_different (by decide), r_pc_write_pstate, r_of_w_same]; exact wordAddr_succ _ _

/-- **Pay, or give the units back.** -/
theorem pay_host (R : relocOk cb offs = true) {cost child body : UInt32} (h : Here base img b i s) (ext : CodeBufExtends (emitPayToBuf b cost child body) cb) :
    ∃ k t, StepN arm64HostMachine k s t ∧ Arm64Frame defaultZoneMap payMask 0 s t ∧
      if (r (.GPR xCu) s).toInt < cost.toNat then AtWord base img (wordOf offs child) t ∧ r (.GPR xCu) t = r (.GPR xCu) s
      else AtWord base img (wordOf offs body) t ∧ r (.GPR xCu) t = r (.GPR xCu) s - BitVec.ofNat 64 cost.toNat := by
  have hsm := relocOk_small R
  have hlt := cost.toNat_lt
  have hcI : (BitVec.ofNat 64 cost.toNat).toInt = (cost.toNat : Int) := by
    rw [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, BitVec.toNat_ofNat]
    split <;> simp only [decide_eq_true_eq] at * <;> omega
  -- behind the debit, whichever way it was made
  have rest : ∀ {b1 : CodeBuf} {q : Nat} {t : ArmState} {undo : BitVec 32}, Debited base img s b1 q (BitVec.ofNat 64 cost.toNat) t →
      WordSpec undo xCu (fun u => r (.GPR xCu) u + BitVec.ofNat 64 cost.toNat) ∨ (r (.GPR xTmp1) t = BitVec.ofNat 64 cost.toNat ∧ WordSpec undo xCu (fun u => r (.GPR xCu) u + r (.GPR xTmp1) u)) →
      CodeBufExtends (emitBToTarget ((emitBToTarget (b1.emitArm64Word (encodeBcond Cond.lt 2#19)) body).emitArm64Word undo) child) cb →
      ∃ k t, StepN arm64HostMachine k s t ∧ Arm64Frame defaultZoneMap payMask 0 s t ∧
        if (r (.GPR xCu) s).toInt < cost.toNat then AtWord base img (wordOf offs child) t ∧ r (.GPR xCu) t = r (.GPR xCu) s
        else AtWord base img (wordOf offs body) t ∧ r (.GPR xCu) t = r (.GPR xCu) s - BitVec.ofNat 64 cost.toNat := by
    intro b1 q t undo D hu ext
    obtain ⟨k0, run0⟩ := D.run
    have hle := ext.bytesPrefix.1
    simp only [emitBToTarget_size, emitArm64Word_size] at hle
    have small : ∀ {b' : CodeBuf}, b'.bytes.size ≤ b1.bytes.size + 12 → b'.bytes.size < 2 ^ 32 := fun h => by omega
    have e3 := (CodeBufExtends.emitFixupWord _ (encodeB 0#26) child fixupB26 (small (by simp only [emitBToTarget_size, emitArm64Word_size]; omega))).trans ext
    have e2 := (CodeBufExtends.emitArm64Word _ undo).trans e3
    have e1 := (CodeBufExtends.emitFixupWord _ (encodeB 0#26) body fixupB26 (small (by rw [emitArm64Word_size]; omega))).trans e2
    have hs := skip_bcond Cond.lt _ t D.here.err D.here.at'.2 (fetch_emitted_word D.here.wf D.here.pos e1 D.here.at'.1)
    have hf := arm64Frame_w_pc defaultZoneMap (if ConditionHolds Cond.lt t then wordAddr base q + 8#64 else wordAddr base q + 4#64) D.here.err
    have run1 := stepN_arm64HostMachine_of_runSteps 1 t
    rw [show runSteps stepi_arm64_ext 1 t = stepi_arm64_ext t from rfl, hs] at run1
    have w1 := D.here.wf.emitArm64Word (encodeBcond Cond.lt 2#19)
    have p1 : (b1.emitArm64Word (encodeBcond Cond.lt 2#19)).bytes.size = 4 * (q + 1) := by rw [emitArm64Word_size, D.here.pos]; omega
    dsimp only at run1
    simp only [D.less, hcI] at hf run1
    by_cases hc : (r (.GPR xCu) s).toInt < cost.toNat
    · simp only [hc, ite_true]
      simp only [hc, decide_true, ite_true] at hf run1
      have h2 : Here base img (emitBToTarget (b1.emitArm64Word (encodeBcond Cond.lt 2#19)) body) (q + 2) (w .PC (wordAddr base q + 8#64) t) :=
        ⟨hf.err, w1.emitFixupWord _ _ _ (by rw [emitArm64Word_size]; omega), by rw [emitBToTarget_size, p1]; omega, loadedArm64_of_program_eq D.here.at'.1 hf.prog, by
          rw [r_of_w_same, ← wordAddr_succ base (q + 1), ← wordAddr_succ base q, BitVec.add_assoc (wordAddr base q)]; rfl⟩
      have back : ∃ u, HostRun base img (regBit xCu.toNat) (w .PC (wordAddr base q + 8#64) t) ((emitBToTarget (b1.emitArm64Word (encodeBcond Cond.lt 2#19)) body).emitArm64Word undo) (q + 2 + 1) u ∧
          r (.GPR xCu) u = r (.GPR xCu) t + BitVec.ofNat 64 cost.toNat := by
        rcases hu with hu | ⟨hx, hu⟩
        · obtain ⟨u, h1, h2⟩ := run_word hu h2 e3
          exact ⟨u, h1, h2.trans (by rw [r_of_w_different (by decide)])⟩
        · obtain ⟨u, h1, h2⟩ := run_word hu h2 e3
          exact ⟨u, h1, h2.trans (by rw [r_of_w_different (by decide), r_of_w_different (by decide), hx])⟩
      obtain ⟨u, hr, hv⟩ := back
      have L := relocOk_link (i := q + 2 + 1) (len := 1) (op := encodeB 0#26) (kind := fixupB26) R ext rfl hr.here.pos (Nat.le_refl _) (by omega) (by decide)
      obtain ⟨k3, v, run3, f3, a3⟩ := run_b hr.here ext L
      obtain ⟨k2, run2⟩ := hr.run
      refine ⟨_, v, ((run0.trans run1).trans run2).trans run3, (((D.frame.trans hf).trans hr.frame).trans f3).weaken (by decide) (by decide), a3, ?_⟩
      rw [f3.gpr xCu (by decide), hv, D.cu, BitVec.sub_add_cancel]
    · simp only [hc, ite_false]
      simp only [hc, decide_false, Bool.false_eq_true, ite_false] at hf run1
      have h2 : Here base img (b1.emitArm64Word (encodeBcond Cond.lt 2#19)) (q + 1) (w .PC (wordAddr base q + 4#64) t) :=
        ⟨hf.err, w1, p1, loadedArm64_of_program_eq D.here.at'.1 hf.prog, by rw [r_of_w_same]; exact wordAddr_succ _ _⟩
      have L := relocOk_link (i := q + 1) (len := 1) (op := encodeB 0#26) (kind := fixupB26) R e2 rfl p1 (Nat.le_refl _) (by omega) (by decide)
      obtain ⟨k3, v, run3, f3, a3⟩ := run_b h2 e2 L
      refine ⟨_, v, (run0.trans run1).trans run3, ((D.frame.trans hf).trans f3).weaken (by decide) (by decide), a3, ?_⟩
      rw [f3.gpr xCu (by decide), r_of_w_different (by decide), D.cu]
  unfold emitPayToBuf at ext
  by_cases small : cost.toNat < 4096
  · simp only [small, ite_true] at ext
    have himm : zeroExtend 64 (BitVec.ofNat 12 cost.toNat) = BitVec.ofNat 64 cost.toNat := by
      apply BitVec.eq_of_toNat_eq
      simp only [zeroExtend_eq_setWidth, toNat_setWidth, toNat_ofNat]
      omega
    have hle := ext.bytesPrefix.1
    simp only [emitBToTarget_size, emitArm64Word_size] at hle
    have e1 : CodeBufExtends (b.emitArm64Word (encodeSubsImm64 xCu xCu (BitVec.ofNat 12 cost.toNat))) cb :=
      ((((CodeBufExtends.emitArm64Word _ _).trans (CodeBufExtends.emitFixupWord _ (encodeB 0#26) body fixupB26 (by simp only [emitArm64Word_size]; omega))).trans (CodeBufExtends.emitArm64Word _ _)).trans
        (CodeBufExtends.emitFixupWord _ (encodeB 0#26) child fixupB26 (by simp only [emitBToTarget_size, emitArm64Word_size, emitFixupWord_size]; omega))).trans ext
    obtain ⟨t, D, -⟩ := debit_word h e1 (c := BitVec.ofNat 64 cost.toNat) (fun addr hp hf => by
      rw [stepi_ext_eq_stepi_of_decode h.err hp hf (decode_encodeSubsImm64 xCu xCu _ 0#1) ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h),
        stepi_encodeSubsImm64 s addr xCu xCu _ (by decide) h.err hp hf, himm])
    refine rest D (.inl (.of_step fun addr => ?_)) ext
    exact (stepSpec_addImm64 defaultZoneMap addr xCu xCu (BitVec.ofNat 12 cost.toNat) (by decide)).conseq (fun _ h => h) (fun _ _ _ _ _ h => ⟨h.1, h.2.trans (by rw [himm])⟩)
  · simp only [small, ite_false] at ext
    have hv : cost.toUInt64.toBitVec = BitVec.ofNat 64 cost.toNat := by
      apply BitVec.eq_of_toNat_eq
      simp only [UInt32.toBitVec_toUInt64, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rfl
    have hle := ext.bytesPrefix.1
    simp only [emitBToTarget_size, emitArm64Word_size] at hle
    have e1 : CodeBufExtends ((emitMovImm64ToBuf b xTmp1 cost.toUInt64).emitArm64Word (encodeSubsReg64 xCu xCu xTmp1)) cb :=
      ((((CodeBufExtends.emitArm64Word _ _).trans (CodeBufExtends.emitFixupWord _ (encodeB 0#26) body fixupB26 (by simp only [emitArm64Word_size]; omega))).trans (CodeBufExtends.emitArm64Word _ _)).trans
        (CodeBufExtends.emitFixupWord _ (encodeB 0#26) child fixupB26 (by simp only [emitBToTarget_size, emitArm64Word_size, emitFixupWord_size]; omega))).trans ext
    obtain ⟨t0, h0, x0⟩ := run_mov (rd := xTmp1) (by decide) cost.toUInt64 h ((CodeBufExtends.emitArm64Word _ _).trans e1)
    obtain ⟨t, D, kx⟩ := debit_word h0.here e1 (c := BitVec.ofNat 64 cost.toNat) (fun addr hp hf => by
      rw [stepi_ext_eq_stepi_of_decode h0.here.err hp hf (decode_encodeSubsReg64 xCu xCu xTmp1 0#2 0#6) ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h),
        stepi_encodeSubsReg64 t0 addr xCu xCu xTmp1 (by decide) (by decide) (by decide) h0.here.err hp hf, x0, hv])
    obtain ⟨k0, r0⟩ := h0.run
    obtain ⟨k1, r1⟩ := D.run
    have ec : r (.GPR xCu) t0 = r (.GPR xCu) s := h0.frame.gpr xCu (by decide)
    refine rest (t := t) ⟨⟨_, r0.trans r1⟩, (h0.frame.trans D.frame).weaken (by decide) (by decide), D.here, by rw [D.cu, ec], by rw [D.less, ec]⟩ (.inr ⟨?_, .of_step fun addr => ?_⟩) ext
    · rw [kx, x0, hv]
    · exact stepSpec_addReg64 defaultZoneMap addr xCu xCu xTmp1 (by decide) (by decide) (by decide)

#trjitt_verify_axioms pay_host

end Trjitt.Backend.Arm64Walk
