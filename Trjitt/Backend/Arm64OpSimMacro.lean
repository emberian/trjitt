import Trjitt.Backend.Arm64OpSimAlu
import Trjitt.Backend.X64OpSimMacro

/-!
# ARM64 simulation of the arithmetic macros

`macroSlot` lists the optimizer's fused operations that write one register for a fixed price: rotations, the
shift pairs that extend or extract a field, scaled addition, `leaImm64`, and `nop`. `sim_macro` runs each of
them from its place in the relocated image: the guest charges the whole price in one step (`MacroFixed`), and
the host runs one or a few words.

The macros whose price depends on the data (`csel64`, `boolCset64`, `satSub64`, `uMin64`, `uMax64`, the 128-bit
pairs), constant division and the window pairs are not in the list.
-/

namespace Trjitt.Backend.Arm64OpSimMacro

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit
open Trjitt.Backend.BitVecBridges hiding uint64_toUInt32_toBitVec
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.X64OpSim (wroteSpan MacroFixed guest_macroFixed decodeMacroCu_pos cu_span_step stepMacroCond_funded natMax1_idem)
open Trjitt.Backend.X64OpSimMacro (guest_fixed)
open Trjitt.Backend.Arm64IsaLemmas (xCu xTmp1 sbpfGpr_ne_31 sbpfGpr_ne_xTmp1)

/-! ## 1. The operations -/

/-- The macros of this file, with the operands their words compute correctly. -/
def macroSlot : IrOpView → Bool
  | .nop _ => true
  | .macroOp .rot64Imm _ _ _ _ _ _ _ a0 _ => decide (1 ≤ a0.toNat) && decide (a0.toNat < 64)
  | .macroOp .rot32Imm _ _ _ _ _ _ _ a0 _ => decide (1 ≤ a0.toNat) && decide (a0.toNat < 32)
  | .macroOp .zextShift64 _ _ _ _ _ _ _ a0 _ | .macroOp .sextShift64 _ _ _ _ _ _ _ a0 _ => a0 == 8 || a0 == 16 || a0 == 32
  | .macroOp .ubfx64 _ _ _ _ _ _ _ a0 a1 => decide (1 ≤ a1.toNat) && decide (a1.toNat < 64) && decide (a0.toNat + a1.toNat ≤ 64)
  | .macroOp .shiftAdd64 _ _ _ _ _ _ _ a0 _ => decide (a0.toNat < 64)
  | .macroOp .leaImm64 _ _ _ _ _ _ _ _ _ => true
  | _ => false

/-- The driver and the planner agree on the width of such an operation, and it is not free. -/
theorem macroSlot_meta {op : IrOpView} (h : macroSlot op = true) : opSlotStride op = op.slotSpan ∧ op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu := by
  cases op <;> simp only [macroSlot, Bool.false_eq_true] at h
  · rename_i c
    refine ⟨rfl, rfl, ?_⟩
    show 1 ≤ if c == 0 then 1 else c.toNat
    split
    · exact Nat.le_refl 1
    · rename_i h
      exact Nat.pos_of_ne_zero fun e => h (by rw [show c = 0 from UInt8.toNat_inj.mp e]; rfl)
  · rename_i span cT cA _ _ _ _ _ _
    have e : (span.toNat == 0) = (span == 0) := by
      by_cases hs : span = 0
      · subst hs; rfl
      · have : span.toNat ≠ 0 := fun e => hs (UInt8.toNat_inj.mp e)
        rw [beq_eq_false_iff_ne.mpr this, beq_eq_false_iff_ne.mpr hs]
    refine ⟨?_, ?_, Nat.le_trans (decodeMacroCu_pos cT) (Nat.le_max_left _ _)⟩
    · show (if span.toNat == 0 then 1 else span.toNat) = if span == 0 then 1 else span.toNat
      rw [e]
    · show (if span.toNat == 0 then 1 else span.toNat) = if span == 0 then 1 else span.toNat
      rw [e]

/-! ## 2. The host -/

section Host
variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {i : Nat} {s : ArmState} {dst src : Reg}

local notation "img" => applyArm64Fixups cb offs

/-- `dst := src + imm`. -/
theorem lea_host {imm : Int32} {a : UInt64} (hd : dst.toNat < 10) (hs : src.toNat < 11) (ha : r (.GPR (gprOf src)) s = a.toBitVec)
    (h : Here base img b i s) (ext : CodeBufExtends (emitAddImm64DeltaToBuf b (gprOf dst) (gprOf src) imm) cb) :
    AluHost base img dst s (emitAddImm64DeltaToBuf b (gprOf dst) (gprOf src) imm) (i + measureAddImm64DeltaWords (gprOf dst) (gprOf src) imm) (a + sext32To64 imm) := by
  have h1 : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 (by omega)
  have h2 : gprOf src ≠ 31#5 := sbpfGpr_ne_31 hs
  have ht1 : xTmp1 ≠ 31#5 := by decide
  unfold emitAddImm64DeltaToBuf at ext ⊢
  unfold measureAddImm64DeltaWords
  dsimp only at ext ⊢
  split at ext <;> rename_i c0 <;> simp only [c0, ↓reduceIte, Bool.false_eq_true]
  · have z : sext32To64 imm = 0 := sext_of_toInt_zero (by simpa using c0)
    split at ext <;> rename_i c <;> simp only [c, ↓reduceIte, Bool.false_eq_true]
    · have e : gprOf dst = gprOf src := by simpa using c
      exact alu_nop h (by rw [e, ha, z]; simp)
    · exact alu_word hd (.of_step fun _ => stepSpec_movReg64 _ _ _ _ h1 h2) h ext (by rw [ha, z]; simp)
  split at ext <;> rename_i c1 <;> simp only [c1, ↓reduceIte, Bool.false_eq_true]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at c1
    exact alu_word hd (.of_step fun _ => stepSpec_addImm64 _ _ _ _ _ h1) h ext (by rw [ha, immPos imm c1.1 c1.2]; rfl)
  split at ext <;> rename_i c2 <;> simp only [c2, ↓reduceIte, Bool.false_eq_true]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at c2
    exact alu_word hd (.of_step fun _ => stepSpec_subImm64 _ _ _ _ _ h1) h ext
      (by rw [ha, immNeg imm c2.1 c2.2, UInt64.toBitVec_add]; trjitt_bv_arith)
  · obtain ⟨t, hr, ht⟩ := run_mov (rd := xTmp1) (by decide) (sext32To64 imm) h ((CodeBufExtends.emitArm64Word _ _).trans ext)
    obtain ⟨t', hr', ht'⟩ := run_word (.of_step fun _ => stepSpec_addReg64 _ _ (gprOf dst) (gprOf src) xTmp1 h1 h2 ht1) hr.here ext
    refine ⟨_, t', hr.trans hr', (keeps_tmp1 _).or (keeps_dst (by omega) (by omega)), ht'.trans ?_⟩
    have e : r (.GPR (gprOf src)) t = r (.GPR (gprOf src)) s := hr.frame.gpr _ (spares_regBit (Ne.symm (sbpfGpr_ne_xTmp1 hs)))
    rw [e, ht, ha]
    rfl

end Host

/-- The boundary after `c` units were charged at once. -/
theorem boundary_wroteSpan {m : UInt32} {s t : ArmState} {st : PackedIrState} {n next c : Nat} {dst : Reg} {v : UInt64}
    (hd : dst.toNat < 11) (hsize : st.vm.regs.size = 11) (hrel : Boundary s st (n + c)) (hf : Arm64Frame defaultZoneMap m 0 s t)
    (hm : Keeps m (· ≠ dst.toNat)) (hval : r (.GPR (gprOf dst)) t = v.toBitVec) : Boundary t (wroteSpan st dst v next c) n := by
  refine ⟨hf.err, ?_, fun k => ?_⟩
  · rw [hf.gpr xCu hm.1, hrel.2.1]
    exact cu_span_step st.vm.cu n c
  · by_cases hk : k.val = dst.toNat
    · have hreg : k.val.toUInt8 = dst := by
        apply UInt8.eq_of_toBitVec_eq
        apply BitVec.eq_of_toNat_eq
        show (UInt8.ofNat k.val).toNat = dst.toNat
        rw [UInt8.toNat_ofNat', hk]
        exact Nat.mod_eq_of_lt (by omega)
      have e : (wroteSpan st dst v next c).vm.getReg k.val.toUInt8 = v := by
        rw [hreg]
        exact vmState_getReg_setReg_self _ dst v (by show dst.toNat < st.vm.regs.size; omega)
      rw [e, hk]; exact hval
    · have hne : k.val.toUInt8 ≠ dst := fun h => hk (by
        rw [← h]
        show k.val = (UInt8.ofNat k.val).toNat
        rw [UInt8.toNat_ofNat']
        exact (Nat.mod_eq_of_lt (by omega)).symm)
      have e : (wroteSpan st dst v next c).vm.getReg k.val.toUInt8 = st.vm.getReg k.val.toUInt8 := vmState_getReg_setReg_ne _ dst _ v hne
      rw [e, hf.gpr _ (hm.2.1 k.val k.isLt hk)]
      exact hrel.2.2 k

/-- The host half and a guest step of `c` units that writes the same value are one slot. -/
theorem span_of_alu {base : BitVec 64} {img : ByteArray} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {s : ArmState} {dst : Reg}
    {v : UInt64} {b' : CodeBuf} {n next j c : Nat} (hd : dst.toNat < 10) (hsize : st.vm.regs.size = 11) (hrel : Boundary s st (n + c))
    (guest : (stepPackedIr ir sys st = .cont (wroteSpan st dst v next c) ∧ c = 1) ∨
      ∃ short, stepPackedIr ir sys st = .contSpan (c - 1) (wroteSpan st dst v next c) short ∧ 1 < c)
    (host : AluHost base img dst s b' j v) : SpanStep Quiet base img ir sys st s c n next j := by
  obtain ⟨m, t, ⟨⟨k, hrun⟩, hf, hhere⟩, hk, hv⟩ := host
  exact ⟨_, t, k, guest, rfl, rfl, by simp [wroteSpan, PackedIrState.setReg, VmState.setReg], rfl, hrun,
    boundary_wroteSpan (by omega) hsize hrel hf hk hv, hhere.at', quietFrame hf hk.2.2 rfl, rfl, rfl,
    vmState_getReg_setReg_ne _ dst 10 v (fun h => by rw [← h] at hd; exact absurd hd (by decide))⟩

/-! ## 3. A slot -/

theorem zext8_eq (x : UInt64) : BitVec.setWidth 64 (BitVec.setWidth 8 x.toBitVec) = (x &&& 0xFF).toBitVec := by trjitt_bv_arith
theorem zext16_eq (x : UInt64) : BitVec.setWidth 64 (BitVec.setWidth 16 x.toBitVec) = (x &&& 0xFFFF).toBitVec := by trjitt_bv_arith

/-- A shift up and back is the signed extension of the low bits. -/
theorem sext_eq (x : UInt64) {w : Nat} (h1 : 0 < w) (h2 : w < 64) :
    BitVec.signExtend 64 (BitVec.setWidth w x.toBitVec) = (arsh64 (x <<< UInt64.ofNat (64 - w)) (UInt64.ofNat (64 - w))).toBitVec := by
  have hsh := bv64_shl_ashr_eq_sext x.toBitVec w h1 h2
  have har := arsh64_toBitVec_eq_sshiftRight (x <<< UInt64.ofNat (64 - w)) (64 - w) (by omega) (by omega)
  have hmod : ((UInt64.ofNat (64 - w)).toBitVec % 64).toNat = 64 - w :=
    (show ∀ n : Fin 64, ((UInt64.ofNat n.val).toBitVec % 64).toNat = n.val by decide) ⟨64 - w, by omega⟩
  have hshl : (x <<< UInt64.ofNat (64 - w)).toBitVec = x.toBitVec <<< (64 - w) := by
    apply BitVec.eq_of_toNat_eq
    rw [UInt64.toBitVec_shiftLeft]
    show (x.toBitVec <<< ((UInt64.ofNat (64 - w)).toBitVec % 64).toNat).toNat = _
    rw [hmod]
  rw [← bv_extractLsb'_zero_eq_setWidth, ← hsh, ← hshl]
  exact har.symm

/-- **Every macro of the list**, wherever its words sit in the relocated image. -/
theorem sim_macro (base : BitVec 64) {b cb : CodeBuf} {offs : Array UInt32} {env : EmitEnv} {i n : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {s : ArmState} (hwf : OperandWf ir) (hm : macroSlot (ir.getSlot st.vm.pc) = true) (hsize : st.vm.regs.size = 11)
    (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hfund : (((ir.getSlot st.vm.pc).maxCu : Nat) : Int) ≤ st.vm.cu.toInt) (hrel : Boundary s st (n + (ir.getSlot st.vm.pc).maxCu))
    (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i) (ext : CodeBufExtends (emitOpToBuf b env st.vm.pc (ir.getSlot st.vm.pc)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    SpanStep Quiet base (applyArm64Fixups cb offs) ir sys st s (ir.getSlot st.vm.pc).maxCu n (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan)
      (i + measureOpWords env st.vm.pc (ir.getSlot st.vm.pc)) := by
  have hok := hwf _ hpc
  have here : Here base (applyArm64Fixups cb offs) b i s := ⟨hrel.1, hw, hsz, hat⟩
  generalize hop : ir.getSlot st.vm.pc = op at hm hok hfund hrel ext ⊢
  have hcu : ¬ st.vm.cu ≤ 0 := by
    have := (macroSlot_meta hm).2.2
    rw [Int64.le_iff_toInt_le]
    show ¬ st.vm.cu.toInt ≤ 0
    omega
  cases op with
  | nop c =>
    have hc : (IrOpView.nop c).maxCu = Nat.max 1 c.toNat := by
      show (if c == 0 then 1 else c.toNat) = _
      split
      · rename_i h; rw [show c = 0 from by simpa using h]; rfl
      · rename_i h
        have : 1 ≤ c.toNat := Nat.pos_of_ne_zero fun e => h (by rw [show c = 0 from UInt8.toNat_inj.mp e]; rfl)
        exact (Nat.max_eq_right this).symm
    rw [hc] at hfund hrel ⊢
    have hstep := stepMacroCond_funded { st with coldMidBlock := false } (Nat.max 1 c.toNat) (fun k => st.vm.pc + k)
      { st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt (Nat.max 1 c.toNat : Nat), pc := st.vm.pc + 1 }, coldMidBlock := false }
      (by rw [natMax1_idem]; exact hfund)
    rw [natMax1_idem] at hstep
    have hguest : stepPackedIr ir sys st = stepMacroCond { st with coldMidBlock := false } (Nat.max 1 c.toNat) (fun k => st.vm.pc + k)
        { st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt (Nat.max 1 c.toNat : Nat), pc := st.vm.pc + 1 }, coldMidBlock := false } := by
      rw [stepPackedIr_hot hcu hpc hcold hop]
      simp only [stepOpView, stepMacroFixed, IrOpView.slotSpan, Bool.false_and]
    rw [← hguest] at hstep
    refine ⟨_, s, 0, hstep, rfl, rfl, rfl, rfl, .zero s, ⟨hrel.1, ?_, hrel.2.2⟩, hat, quietFrame (Arm64Frame.refl defaultZoneMap s hrel.1) scratch_zero rfl, rfl, rfl, rfl⟩
    rw [hrel.2.1]
    exact cu_span_step st.vm.cu n (Nat.max 1 c.toNat)
  | macroOp kind span cT cA r0 r1 r2 r3 a0 a1 =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok
    obtain ⟨⟨hok, -⟩, -⟩ := hok
    -- the price is the larger one
    have price : decodeMacroCu cA ≤ decodeMacroCu cT → (IrOpView.macroOp kind span cT cA r0 r1 r2 r3 a0 a1).maxCu = decodeMacroCu cT := Nat.max_eq_left
    have fixed : ∀ {v : UInt64} {b' : CodeBuf} {j : Nat}, r0.toNat < 10 → decodeMacroCu cA ≤ decodeMacroCu cT →
        MacroFixed st.vm kind r1 r2 a0 a1 v → AluHost base (applyArm64Fixups cb offs) r0 s b' j v →
        SpanStep Quiet base (applyArm64Fixups cb offs) ir sys st s (IrOpView.macroOp kind span cT cA r0 r1 r2 r3 a0 a1).maxCu n
          (st.vm.pc + (IrOpView.macroOp kind span cT cA r0 r1 r2 r3 a0 a1).slotSpan) j := by
      intro v b' j h0 hc hmf host
      rw [price hc] at hfund hrel ⊢
      exact span_of_alu h0 hsize hrel (guest_macroFixed hmf hcu hpc hcold hop hfund) host
    cases kind <;> simp only [macroSlot, Bool.false_eq_true] at hm <;>
      simp only [macroOperandOk, wregOk, rregOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    case rot64Imm =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      have e : a0.toNat % 64 = a0.toNat := Nat.mod_eq_of_lt hm.2
      have e' : (64 - a0.toNat) % 64 = 64 - a0.toNat := Nat.mod_eq_of_lt (by omega)
      have ext : CodeBufExtends (b.emitArm64Word (encodeRorImm64 (gprOf r0) (gprOf r1) (BitVec.ofNat 6 ((64 - a0.toNat % 64) % 64)))) cb := ext
      rw [e, e'] at ext
      exact fixed hok.1.1 hok.2 (.rot64Imm _ _ _ _) (alu_word hok.1.1 (.of_step fun _ =>
        stepSpec_ror64 _ _ (gprOf r0) (gprOf r1) a0.toNat hm.1 hm.2 (sbpfGpr_ne_31 (by omega)) (sbpfGpr_ne_31 hok.1.2)) here ext (by rw [boundaryReg hrel hok.1.2]))
    case rot32Imm =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      have e : a0.toNat % 32 = a0.toNat := Nat.mod_eq_of_lt hm.2
      have e' : (32 - a0.toNat) % 32 = 32 - a0.toNat := Nat.mod_eq_of_lt (by omega)
      have ext : CodeBufExtends (b.emitArm64Word (encodeRorImm32 (gprOf r0) (gprOf r1) (BitVec.ofNat 5 ((32 - a0.toNat % 32) % 32)))) cb := ext
      rw [e, e'] at ext
      exact fixed hok.1.1 hok.2 (.rot32Imm _ _ _ _) (alu_word hok.1.1 (.of_step fun _ =>
        stepSpec_ror32 _ _ (gprOf r0) (gprOf r1) a0.toNat hm.1 hm.2 (sbpfGpr_ne_31 (by omega)) (sbpfGpr_ne_31 hok.1.2)) here ext (by rw [boundaryReg hrel hok.1.2]))
    case ubfx64 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      have hc : (decide (1 ≤ a1.toNat) && decide (a1.toNat < 64) && decide (a0.toNat + a1.toNat ≤ 64)) = true := by simp [hm.1.1, hm.1.2, hm.2]
      have ext : CodeBufExtends (emitMacroToBuf b .ubfx64 cT cA r0 r1 r2 r3 a0 a1 0 true) cb := ext
      unfold emitMacroToBuf at ext
      simp only [hc, ↓reduceIte] at ext
      exact fixed hok.1.1 hok.2 (.ubfx64 _ _ _ _) (AluHost.cast (by show i + 1 = i + measureMacroWords .ubfx64 cT cA r0 r1 r2 r3 a0 a1 true; unfold measureMacroWords; simp) (alu_word hok.1.1 (.of_step fun _ =>
        stepSpec_ubfx64 _ _ (gprOf r0) (gprOf r1) a0.toNat a1.toNat hm.1.1 hm.1.2 hm.2 (sbpfGpr_ne_31 (by omega)) (sbpfGpr_ne_31 hok.1.2)) here ext
        (by rw [boundaryReg hrel hok.1.2])))
    case shiftAdd64 =>
      simp only [decide_eq_true_eq] at hm
      have e : a0.toNat % 64 = a0.toNat := Nat.mod_eq_of_lt hm
      have ext : CodeBufExtends (b.emitArm64Word (encodeAddReg64 (gprOf r0) (gprOf r1) (gprOf r2) 0#2 (BitVec.ofNat 6 (a0.toNat % 64)))) cb := ext
      rw [e] at ext
      exact fixed hok.1.1.1 hok.2 (.shiftAdd64 _ _ _ _) (alu_word hok.1.1.1 (.of_step fun _ =>
        stepSpec_shiftAdd64 _ _ (gprOf r0) (gprOf r1) (gprOf r2) a0.toNat hm (sbpfGpr_ne_31 (by omega)) (sbpfGpr_ne_31 hok.1.1.2) (sbpfGpr_ne_31 hok.1.2)) here ext
        (by rw [boundaryReg hrel hok.1.1.2, boundaryReg hrel hok.1.2]))
    case leaImm64 =>
      exact fixed hok.1.1 hok.2 (.leaImm64 _ _ _ _) (lea_host hok.1.1 hok.1.2 (boundaryReg hrel hok.1.2) here ext)
    case sextShift64 =>
      have hm : a0 = 8 ∨ a0 = 16 ∨ a0 = 32 := by rw [← _root_.or_assoc]; simpa using hm
      have hr := boundaryReg hrel hok.1.2
      have n0 := sbpfGpr_ne_31 (show r0.toNat < 11 by omega)
      have n1 := sbpfGpr_ne_31 hok.1.2
      refine fixed (b' := emitOpToBuf b env st.vm.pc (.macroOp .sextShift64 span cT cA r0 r1 r2 r3 a0 a1)) hok.1.1 hok.2 (.sextShift64 _ _ _ _) ?_
      rcases hm with rfl | rfl | rfl
      · exact alu_word hok.1.1 (.of_step fun _ => stepSpec_sxtb64 _ _ (gprOf r0) (gprOf r1) n0 n1) here ext (by rw [hr]; exact sext_eq (w := 8) _ (by decide) (by decide))
      · exact alu_word hok.1.1 (.of_step fun _ => stepSpec_sxth64 _ _ (gprOf r0) (gprOf r1) n0 n1) here ext (by rw [hr]; exact sext_eq (w := 16) _ (by decide) (by decide))
      · exact alu_word hok.1.1 (.of_step fun _ => stepSpec_sxtw _ _ (gprOf r0) (gprOf r1) n0 n1) here ext (by rw [hr]; exact sext_eq (w := 32) _ (by decide) (by decide))
    case zextShift64 =>
      have hm : a0 = 8 ∨ a0 = 16 ∨ a0 = 32 := by rw [← _root_.or_assoc]; simpa using hm
      have n0 := sbpfGpr_ne_31 (show r0.toNat < 11 by omega)
      have n1 := sbpfGpr_ne_31 hok.1.1.2
      have hstep := stepPackedIr_hot (sys := sys) hcu hpc hcold hop
      have hr := boundaryReg hrel hok.1.1.2
      have go : ∀ {v : UInt64} {b' : CodeBuf} {j : Nat}, stepPackedIr ir sys st = stepMacroFixed { st with coldMidBlock := false } (decodeMacroCu cT)
            (wroteSpan st r0 v (st.vm.pc + (if span == 0 then 1 else span.toNat)) (decodeMacroCu cT)) →
          AluHost base (applyArm64Fixups cb offs) r0 s b' j v →
          SpanStep Quiet base (applyArm64Fixups cb offs) ir sys st s (IrOpView.macroOp .zextShift64 span cT cA r0 r1 r2 r3 a0 a1).maxCu n
            (st.vm.pc + (IrOpView.macroOp .zextShift64 span cT cA r0 r1 r2 r3 a0 a1).slotSpan) j := by
        intro v b' j hg host
        rw [price hok.1.2] at hfund hrel ⊢
        exact span_of_alu hok.1.1.1 hsize hrel (guest_fixed hg (decodeMacroCu_pos cT) hfund) host
      rcases hm with rfl | rfl | rfl
      · exact go (v := st.vm.getReg r1 &&& 0xFF) (by rw [hstep]; rfl)
          (alu_word hok.1.1.1 (.of_step fun _ => stepSpec_uxtb64 _ _ (gprOf r0) (gprOf r1) n0 n1) here ext (by rw [hr]; exact zext8_eq _))
      · exact go (v := st.vm.getReg r1 &&& 0xFFFF) (by rw [hstep]; rfl)
          (alu_word hok.1.1.1 (.of_step fun _ => stepSpec_uxth64 _ _ (gprOf r0) (gprOf r1) n0 n1) here ext (by rw [hr]; exact zext16_eq _))
      · exact go (v := zext32 (st.vm.getReg r1)) (by rw [hstep]; rfl)
          (alu_word hok.1.1.1 (.of_step fun _ => stepSpec_movReg32 _ _ (gprOf r0) (gprOf r1) n0 n1) here ext (by rw [hr]; exact (zext32_toBitVec _).symm))
  | _ => simp only [macroSlot, Bool.false_eq_true] at hm

#trjitt_verify_axioms lea_host
#trjitt_verify_axioms sim_macro

end Trjitt.Backend.Arm64OpSimMacro
