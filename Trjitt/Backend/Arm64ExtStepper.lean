import Arm.Exec
import Trjitt.AxiomGate
import Trjitt.Tactics.Core
import Trjitt.Tactics.LnsymSim
import Trjitt.Tactics.FrameSpec
import Trjitt.Backend.Arm64IsaLemmas
import Trjitt.Backend.BitVecBridges
import Trjitt.Backend.Arm64EmitCore
import Trjitt.Emit.Arm64Encoder
import Trjitt.Emit.Arm64Stepper
import Trjitt.Emit.MemAndCallSim.Base

/-!
# ARMv8-A Extended `LNSym` Decode & Stepper Lemmas (`Trjitt.Backend.Arm64ExtStepper`)

Certifies `LNSym.decode_raw_inst` (via `trjitt_lnsym_decode`) and exact single-step execution
semantics for every instruction emitted by `Arm64EmitCore` / `Arm64Emit`:

1. **Unmodified `LNSym.stepi` Lemmas (`100%` upstream `Arm.Exec.stepi`):**
   - `MOVN` (`stepi_encodeMovn64`) — negative 16/32-bit fast path in `emitMovImm64ToBuf`.
   - `ADD`/`SUB` 32-bit `#imm12` (`stepi_encodeAddImm32`, `stepi_encodeSubImm32`).
   - `ADDS` reg, `ADC`, `SBC` (`stepi_encodeAddsReg64`, `stepi_encodeAdc64`, `stepi_encodeSbc64`) — `u128Add`/`u128Sub`.
   - `UXTB`, `UXTH`, `SXTB`, `SXTH`, `SXTW` (`DPI.Bitfield`) — `zextShift64`/`sextShift64`.
   - `ADR` (`stepi_encodeAdr`) — PC-relative `.pc_table` addressing.
2. **Transparent `stepi_arm64_ext` Extension over `stepi_arm64_full`:**
   - Handles decoded `CSINC`/`CSET`, `SMULH`, and GPR `LDUR`/`STUR` using upstream `LDST.reg_imm_operation`.
     Other decoded instructions go to `exec_inst_arm64_full`. On a decoder miss, only `CMP UXTW`
     and `TBZ`/`TBNZ` on bit zero get a step. See `Arm64IsaAuditSound.native_iff`.
   - Proves `stepi_arm64_ext_eq_lnsym`, `stepi_arm64_ext_eq_arm64`, and `arm64ExtNativeStepper : Arm64NativeStepper stepi_arm64_ext`.
-/

namespace Trjitt.Backend.Arm64ExtStepper

open BitVec
open Trjitt.Sbpf
open Trjitt.Tactics
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.FrameSpec
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64Emit
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit.MemAndCallSim

/-! ## 1. `LNSym.decode_raw_inst` Certifications for Additional Encoders -/

theorem decode_encodeAdc64 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeAdc64 rd rn rm) =
      some (.DPR (.Add_sub_carry { sf := 1#1, op := 0#1, S := 0#1, Rm := rm, Rn := rn, Rd := rd })) := by
  unfold encodeAdc64; trjitt_lnsym_decode

theorem decode_encodeSbc64 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeSbc64 rd rn rm) =
      some (.DPR (.Add_sub_carry { sf := 1#1, op := 1#1, S := 0#1, Rm := rm, Rn := rn, Rd := rd })) := by
  unfold encodeSbc64; trjitt_lnsym_decode

theorem decode_encodeCsinc64 (rd rn rm : BitVec 5) (cond : BitVec 4) :
    decode_raw_inst (encodeCsinc64 rd rn rm cond) =
      some (.DPR (.Conditional_select { sf := 1#1, op := 0#1, S := 0#1, Rm := rm, cond := cond, op2 := 0b01#2, Rn := rn, Rd := rd })) := by
  unfold encodeCsinc64; trjitt_lnsym_decode

theorem decode_encodeCset64 (rd : BitVec 5) (cond : BitVec 4) :
    decode_raw_inst (encodeCset64 rd cond) =
      some (.DPR (.Conditional_select { sf := 1#1, op := 0#1, S := 0#1, Rm := 31#5, cond := cond ^^^ 1#4, op2 := 0b01#2, Rn := 31#5, Rd := rd })) :=
  decode_encodeCsinc64 rd 31#5 31#5 (cond ^^^ 1#4)

theorem decode_encodeUxtb64 (rd rn : BitVec 5) :
    decode_raw_inst (encodeUxtb64 rd rn) =
      some (.DPI (.Bitfield { sf := 1#1, opc := 0b10#2, N := 1#1, immr := 0#6, imms := 7#6, Rn := rn, Rd := rd })) :=
  decode_encodeUbfm64 rd rn 0#6 7#6

theorem decode_encodeSxtb64 (rd rn : BitVec 5) :
    decode_raw_inst (encodeSxtb64 rd rn) =
      some (.DPI (.Bitfield { sf := 1#1, opc := 0b00#2, N := 1#1, immr := 0#6, imms := 7#6, Rn := rn, Rd := rd })) :=
  decode_encodeSbfm64 rd rn 0#6 7#6

theorem decode_encodeSxth64 (rd rn : BitVec 5) :
    decode_raw_inst (encodeSxth64 rd rn) =
      some (.DPI (.Bitfield { sf := 1#1, opc := 0b00#2, N := 1#1, immr := 0#6, imms := 15#6, Rn := rn, Rd := rd })) :=
  decode_encodeSbfm64 rd rn 0#6 15#6

theorem decode_encodeLdur32 (rt rn : BitVec 5) (imm9 : BitVec 9) :
    decode_raw_inst (encodeLdur32 rt rn imm9) =
      some (.LDST (.Reg_unscaled_imm { size := 0b10#2, VR := 0#1, opc := 0b01#2, imm9 := imm9, Rn := rn, Rt := rt })) := by
  unfold encodeLdur32; trjitt_lnsym_decode

theorem decode_encodeStur32 (rt rn : BitVec 5) (imm9 : BitVec 9) :
    decode_raw_inst (encodeStur32 rt rn imm9) =
      some (.LDST (.Reg_unscaled_imm { size := 0b10#2, VR := 0#1, opc := 0b00#2, imm9 := imm9, Rn := rn, Rt := rt })) := by
  unfold encodeStur32; trjitt_lnsym_decode

theorem decode_encodeLdurh (rt rn : BitVec 5) (imm9 : BitVec 9) :
    decode_raw_inst (encodeLdurh rt rn imm9) =
      some (.LDST (.Reg_unscaled_imm { size := 0b01#2, VR := 0#1, opc := 0b01#2, imm9 := imm9, Rn := rn, Rt := rt })) := by
  unfold encodeLdurh; trjitt_lnsym_decode

theorem decode_encodeSturh (rt rn : BitVec 5) (imm9 : BitVec 9) :
    decode_raw_inst (encodeSturh rt rn imm9) =
      some (.LDST (.Reg_unscaled_imm { size := 0b01#2, VR := 0#1, opc := 0b00#2, imm9 := imm9, Rn := rn, Rt := rt })) := by
  unfold encodeSturh; trjitt_lnsym_decode

theorem decode_encodeLdurb (rt rn : BitVec 5) (imm9 : BitVec 9) :
    decode_raw_inst (encodeLdurb rt rn imm9) =
      some (.LDST (.Reg_unscaled_imm { size := 0b00#2, VR := 0#1, opc := 0b01#2, imm9 := imm9, Rn := rn, Rt := rt })) := by
  unfold encodeLdurb; trjitt_lnsym_decode

theorem decode_encodeSturb (rt rn : BitVec 5) (imm9 : BitVec 9) :
    decode_raw_inst (encodeSturb rt rn imm9) =
      some (.LDST (.Reg_unscaled_imm { size := 0b00#2, VR := 0#1, opc := 0b00#2, imm9 := imm9, Rn := rn, Rt := rt })) := by
  unfold encodeSturb; trjitt_lnsym_decode

theorem decode_encodeAdr (rd : BitVec 5) (imm21 : BitVec 21) :
    decode_raw_inst (Arm64Emit.encodeAdr rd imm21) =
      some (.DPI (.PC_rel_addressing {
        op := 0#1
        immlo := BitVec.extractLsb' 0 2 imm21
        immhi := BitVec.extractLsb' 2 19 imm21
        Rd := rd })) := by
  unfold Arm64Emit.encodeAdr; trjitt_lnsym_decode

/-! ## 2. Unmodified `LNSym.stepi` Lemmas (`MOVN`, `ADD/SUB32 #imm12`, `ADDS/ADC/SBC`, `UXTB/SXTB/SXTH/SXTW`, `ADR`) -/

private theorem bv1_cases (c : BitVec 1) : c = 0#1 ∨ c = 1#1 := by
  revert c; decide

private theorem bv2_cases (hw : BitVec 2) : hw = 0#2 ∨ hw = 1#2 ∨ hw = 2#2 ∨ hw = 3#2 := by
  revert hw; decide

private theorem bv_0_ne_1 : ¬((0#1 : BitVec 1) = 1#1) := by decide
private theorem bv_1_ne_0 : ¬((1#1 : BitVec 1) = 0#1) := by decide
private theorem bv_0_ne_1_nat : ¬((0#1 : BitVec 1) = 1) := by decide
private theorem bv_1_ne_0_nat : ¬((1#1 : BitVec 1) = 0) := by decide

/-- Exact `LNSym.stepi` execution of `MOVN Xd, #imm16, LSL #(hw*16)`. -/
theorem stepi_encodeMovn64 (s : ArmState) (addr : BitVec 64)
    (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2)
    (h_rd : rd ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeMovn64 rd imm16 hw)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rd) (~~~(BitVec.zeroExtend 64 imm16 <<< (hw.toNat * 16))) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeMovn64 rd imm16 hw)]
  have h01 : ¬((0#2 : BitVec 2) = 1#2) := by decide
  have h03 : ¬((0#2 : BitVec 2) = 3#2) := by decide
  simp only [exec_inst, DPI.exec_move_wide_imm, h01, bv_1_ne_0, h03, h_rd, ne_eq,
             not_false_eq_true, false_and, ↓reduceIte, trjitt_arm64_simp, h_pc]
  congr 1; congr 1
  rcases bv2_cases hw with rfl | rfl | rfl | rfl <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi;
     simp only [BitVec.toNat_ofNat, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
                BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.partInstall,
                BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.toNat_append];
     by_cases h1 : i < 16 <;> by_cases h2 : i < 32 <;> by_cases h3 : i < 48 <;>
       simp [hi, h1, h2, h3] <;> omega)

/-- Exact `LNSym.stepi` execution of 32-bit `ADD Wd, Wn, #imm12` (`sh = 0`). -/
theorem stepi_encodeAddImm32 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (imm12 : BitVec 12)
    (h_rd : rd ≠ 31#5) (_h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeAddImm32 rd rn imm12 0#1)) :
    stepi s =
      w (.GPR rd) (BitVec.zeroExtend 64 (BitVec.setWidth 32 (r (.GPR rn) s) + BitVec.zeroExtend 32 imm12))
        (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeAddImm32 rd rn imm12 0#1)]
  dsimp only [exec_inst, DPI.exec_add_sub_imm]
  rw [ite_eq_right (fun hc => absurd hc.1 h_rd)]
  have hread : read_gpr (if (0#1 : BitVec 1) = 1#1 then 64 else 32) rn s = BitVec.setWidth 32 (r (.GPR rn) s) := by
    show read_gpr 32 rn s = BitVec.setWidth 32 (r (.GPR rn) s); simp [read_gpr]
  have hwr : ∀ (v : BitVec (if (0#1 : BitVec 1) = 1#1 then 64 else 32)) (st : ArmState),
      write_gpr_zr (if (0#1 : BitVec 1) = 1#1 then 64 else 32) rd v st = w (.GPR rd) (BitVec.zeroExtend 64 v) st := by
    intro v st; show write_gpr_zr 32 rd v st = w (.GPR rd) (BitVec.zeroExtend 64 v) st
    simp [write_gpr_zr, write_gpr, h_rd]
  have himm : BitVec.zeroExtend (if (0#1 : BitVec 1) = 1#1 then 64 else 32) (0#52 ++ imm12) =
      BitVec.zeroExtend 32 imm12 := by
    show BitVec.zeroExtend 32 (0#52 ++ imm12) = BitVec.zeroExtend 32 imm12
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_append,
               BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
  have hadd : ∀ (x y : BitVec (if (0#1 : BitVec 1) = 1#1 then 64 else 32)),
      (AddWithCarry x y 0#1).fst = x + y := by
    intro x y; show (AddWithCarry x y 0#1).fst = x + y; exact fst_AddWithCarry_eq_add x y
  simp only [bv_0_ne_1, ↓reduceIte, hread, hwr, himm, hadd, write_pc, read_pc, h_pc]

/-- Exact `LNSym.stepi` execution of 32-bit `SUB Wd, Wn, #imm12` (`sh = 0`). -/
theorem stepi_encodeSubImm32 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (imm12 : BitVec 12)
    (h_rd : rd ≠ 31#5) (_h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeSubImm32 rd rn imm12 0#1)) :
    stepi s =
      w (.GPR rd) (BitVec.zeroExtend 64 (BitVec.setWidth 32 (r (.GPR rn) s) - BitVec.zeroExtend 32 imm12))
        (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeSubImm32 rd rn imm12 0#1)]
  dsimp only [exec_inst, DPI.exec_add_sub_imm]
  rw [ite_eq_right (fun hc => absurd hc.1 h_rd)]
  have hread : read_gpr (if (0#1 : BitVec 1) = 1#1 then 64 else 32) rn s = BitVec.setWidth 32 (r (.GPR rn) s) := by
    show read_gpr 32 rn s = BitVec.setWidth 32 (r (.GPR rn) s); simp [read_gpr]
  have hwr : ∀ (v : BitVec (if (0#1 : BitVec 1) = 1#1 then 64 else 32)) (st : ArmState),
      write_gpr_zr (if (0#1 : BitVec 1) = 1#1 then 64 else 32) rd v st = w (.GPR rd) (BitVec.zeroExtend 64 v) st := by
    intro v st; show write_gpr_zr 32 rd v st = w (.GPR rd) (BitVec.zeroExtend 64 v) st
    simp [write_gpr_zr, write_gpr, h_rd]
  have himm : BitVec.zeroExtend (if (0#1 : BitVec 1) = 1#1 then 64 else 32) (~~~(0#52 ++ imm12)) =
      ~~~(BitVec.zeroExtend 32 imm12) := by
    show BitVec.zeroExtend 32 (~~~(0#52 ++ imm12)) = ~~~(BitVec.zeroExtend 32 imm12)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_not,
               BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    by_cases h12 : i < 12
    · simp [h12, show i < 64 by omega]
    · simp [h12, show i < 64 by omega, BitVec.getLsbD_of_ge imm12 i (by omega)]
  have hsub : ∀ (x y : BitVec 32), (AddWithCarry x (~~~y) 1#1).fst = x - y := by
    intro x y
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt; have hy := y.isLt
    simp only [AddWithCarry, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
               BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  have hsub' : ∀ (x y : BitVec (if (0#1 : BitVec 1) = 1#1 then 64 else 32)),
      (AddWithCarry x (~~~y) 1#1).fst = x - y := hsub
  simp only [bv_0_ne_1, ↓reduceIte, hread, hwr, himm, hsub', write_pc, read_pc, h_pc]

/-- Exact `LNSym.stepi` execution of `ADDS Xd, Xn, Xm` (`shift = 0, imm6 = 0`). -/
theorem stepi_encodeAddsReg64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeAddsReg64 rd rn rm 0#2 0#6)) :
    let awc := AddWithCarry (r (.GPR rn) s) (r (.GPR rm) s) 0#1
    stepi s =
      w (.GPR rd) awc.fst (write_pstate awc.snd (w .PC (addr + 4#64) s)) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch
      (decode_encodeAddsReg64 rd rn rm 0#2 0#6)]
  dsimp only [exec_inst, DPR.exec_add_sub_shifted_reg, decode_shift, shift_reg]
  have h03 : ¬((0#2 : BitVec 2) = 3#2) := by decide
  rw [ite_eq_right (fun hc => absurd hc h03), ite_eq_right (fun hc => by simp at hc)]
  change write_gpr_zr 64 rd (AddWithCarry (read_gpr_zr 64 rn s) (read_gpr_zr 64 rm s <<< 0) 0#1).fst
      (write_pstate (AddWithCarry (read_gpr_zr 64 rn s) (read_gpr_zr 64 rm s <<< 0) 0#1).snd
        (write_pc (read_pc s + 4#64) s)) = _
  simp only [h_rd, h_rn, h_rm, ne_eq, not_false_eq_true, ↓reduceIte,
             read_gpr_zr, read_gpr, write_gpr_zr, write_gpr, write_pc, read_pc, h_pc,
             BitVec.shiftLeft_zero, BitVec.setWidth_eq]

/-- Exact `LNSym.stepi` execution of `ADC Xd, Xn, Xm` (`DPR.Add_sub_carry`). -/
theorem stepi_encodeAdc64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeAdc64 rd rn rm)) :
    stepi s =
      w (.GPR rd) (AddWithCarry (r (.GPR rn) s) (r (.GPR rm) s) (read_flag .C s)).fst
        (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeAdc64 rd rn rm)]
  dsimp only [exec_inst, DPR.exec_add_sub_carry]
  simp only [bv_0_ne_1, h_rd, h_rn, h_rm, ne_eq, not_false_eq_true, ↓reduceIte,
             trjitt_arm64_simp, h_pc]
  rfl

/-- Exact `LNSym.stepi` execution of `SBC Xd, Xn, Xm` (`DPR.Add_sub_carry`). -/
theorem stepi_encodeSbc64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeSbc64 rd rn rm)) :
    stepi s =
      w (.GPR rd) (AddWithCarry (r (.GPR rn) s) (~~~(r (.GPR rm) s)) (read_flag .C s)).fst
        (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeSbc64 rd rn rm)]
  dsimp only [exec_inst, DPR.exec_add_sub_carry]
  simp only [bv_0_ne_1, h_rd, h_rn, h_rm, ne_eq, not_false_eq_true, ↓reduceIte,
             trjitt_arm64_simp, h_pc]
  rfl

/-- Pure-kernel carry-out identity for 64-bit `AddWithCarry a b 0#1`: `C = 1` iff `a.toNat + b.toNat ≥ 2^64`. -/
theorem addWithCarry_add_carry_flag (a b : BitVec 64) :
    (AddWithCarry a b 0#1).snd.c = if 2 ^ 64 ≤ a.toNat + b.toNat then 1#1 else 0#1 := by
  unfold AddWithCarry make_pstate
  dsimp only
  have ha := a.isLt
  have hb := b.isLt
  have hiff :
      (BitVec.zeroExtend (64 + 1) (BitVec.zeroExtend 64 (BitVec.zeroExtend (64 + 1) a + BitVec.zeroExtend (64 + 1) b + BitVec.zeroExtend (64 + 1) 0#1)) =
        BitVec.zeroExtend (64 + 1) a + BitVec.zeroExtend (64 + 1) b + BitVec.zeroExtend (64 + 1) 0#1) ↔
      ¬(2 ^ 64 ≤ a.toNat + b.toNat) := by
    constructor
    · intro h
      have hn := congrArg BitVec.toNat h
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat] at hn
      omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  by_cases hge : 2 ^ 64 ≤ a.toNat + b.toNat
  · have hne : ¬(BitVec.zeroExtend (64 + 1) (BitVec.zeroExtend 64 (BitVec.zeroExtend (64 + 1) a + BitVec.zeroExtend (64 + 1) b + BitVec.zeroExtend (64 + 1) 0#1)) =
        BitVec.zeroExtend (64 + 1) a + BitVec.zeroExtend (64 + 1) b + BitVec.zeroExtend (64 + 1) 0#1) :=
      fun heq => hiff.mp heq hge
    simp only [hge, hne, ↓reduceIte]
  · have heq := hiff.mpr hge
    simp only [hge, heq, ↓reduceIte]

/-- Pure-kernel carry-out identity for 64-bit `AddWithCarry a (~~~b) 1#1`: `C = 1` iff `b.toNat ≤ a.toNat`. -/
theorem addWithCarry_sub_carry_flag (a b : BitVec 64) :
    (AddWithCarry a (~~~b) 1#1).snd.c = if b.toNat ≤ a.toNat then 1#1 else 0#1 := by
  unfold AddWithCarry make_pstate
  dsimp only
  have ha := a.isLt
  have hb := b.isLt
  have hiff :
      (BitVec.zeroExtend (64 + 1) (BitVec.zeroExtend 64 (BitVec.zeroExtend (64 + 1) a + BitVec.zeroExtend (64 + 1) (~~~b) + BitVec.zeroExtend (64 + 1) 1#1)) =
        BitVec.zeroExtend (64 + 1) a + BitVec.zeroExtend (64 + 1) (~~~b) + BitVec.zeroExtend (64 + 1) 1#1) ↔
      ¬(b.toNat ≤ a.toNat) := by
    constructor
    · intro h
      have hn := congrArg BitVec.toNat h
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat] at hn
      omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat]
      omega
  by_cases hle : b.toNat ≤ a.toNat
  · have hne : ¬(BitVec.zeroExtend (64 + 1) (BitVec.zeroExtend 64 (BitVec.zeroExtend (64 + 1) a + BitVec.zeroExtend (64 + 1) (~~~b) + BitVec.zeroExtend (64 + 1) 1#1)) =
        BitVec.zeroExtend (64 + 1) a + BitVec.zeroExtend (64 + 1) (~~~b) + BitVec.zeroExtend (64 + 1) 1#1) :=
      fun heq => hiff.mp heq hle
    simp only [hle, hne, ↓reduceIte]
  · have heq := hiff.mpr hle
    simp only [hle, heq, ↓reduceIte]

/-- Pure-kernel `AddWithCarry a b c` value equals `a + b + zeroExtend 64 c`. -/
theorem addWithCarry_fst_add (a b : BitVec 64) (c : BitVec 1) :
    (AddWithCarry a b c).fst = a + b + BitVec.zeroExtend 64 c := by
  unfold AddWithCarry
  dsimp only
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add]
  have hc := c.isLt
  have hcm : c.toNat % 2 ^ 64 = c.toNat := Nat.mod_eq_of_lt (by omega)
  omega

/-- Pure-kernel `AddWithCarry a (~~~b) c` value equals `a - b - (if c = 1#1 then 0 else 1)`. -/
theorem addWithCarry_fst_sub (a b : BitVec 64) (c : BitVec 1) :
    (AddWithCarry a (~~~b) c).fst = a - b - (if c = 1#1 then 0#64 else 1#64) := by
  unfold AddWithCarry
  dsimp only
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  rcases bv1_cases c with rfl | rfl <;>
    (simp only [bv_0_ne_1, ↓reduceIte, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
                BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_add]; omega)

/-- Exact `LNSym.stepi` execution of `UXTB Xd, Wn` (`UBFM Xd, Xn, #0, #7`). -/
theorem stepi_encodeUxtb64 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeUxtb64 rd rn)) :
    stepi s =
      w .PC (addr + 4#64) (w (.GPR rd) (r (.GPR rn) s &&& 0xFF#64) s) := by
  have h := stepi_encodeUbfx64 s addr rd rn 0 8 (by decide) (by decide) h_rd h_rn h_err h_pc
    (by simpa [encodeUxtb64, encodeUbfx64] using h_fetch)
  simpa using h

/-- Exact `LNSym.stepi` execution of `UXTH Xd, Wn` (`UBFM Xd, Xn, #0, #15`). -/
theorem stepi_encodeUxth64 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeUxth64 rd rn)) :
    stepi s =
      w .PC (addr + 4#64) (w (.GPR rd) (r (.GPR rn) s &&& 0xFFFF#64) s) := by
  have h := stepi_encodeUbfx64 s addr rd rn 0 16 (by decide) (by decide) h_rd h_rn h_err h_pc
    (by simpa [encodeUxth64, encodeUbfx64] using h_fetch)
  simpa using h

private theorem exec_sbfm_64_some (imms : BitVec 6) (rn rd : BitVec 5) (s : ArmState)
    (wmask tmask : BitVec 64)
    (hbm : decode_bit_masks 1#1 imms 0#6 false (if (1#1 : BitVec 1) = 1#1 then 64 else 32) = some (wmask, tmask)) :
    DPI.exec_bitfield
      { sf := 1#1, opc := 0b00#2, N := 1#1, immr := 0#6, imms := imms, Rn := rn, Rd := rd } s =
      let src := read_gpr_zr 64 rn s
      let bot := (BitVec.zero 64 &&& ~~~wmask) ||| ((BitVec.ror src 0) &&& wmask)
      let top : BitVec 64 := BitVec.cast (by simp) (BitVec.replicate 64 (BitVec.lsb src imms.toNat))
      let res := (top &&& ~~~tmask) ||| (bot &&& tmask)
      let s1 := write_gpr_zr 64 rd res s
      write_pc (read_pc s1 + 4#64) s1 := by
  dsimp only [DPI.exec_bitfield]
  have hnotill : ¬ ((1#1 = 1#1 ∧ 1#1 ≠ 1#1) ∨
      (1#1 = 0#1 ∧ (1#1 ≠ 0#1 ∨ lsb (0#6) 5 ≠ 0#1 ∨ lsb imms 5 ≠ 0#1))) := by
    intro h; rcases h with ⟨_, h1⟩ | ⟨h0, _⟩
    · exact h1 rfl
    · exact bv_1_ne_0 h0
  rw [ite_eq_right (fun hc => absurd hc (by decide)),
      ite_eq_right (fun hc => absurd hc hnotill)]
  simp only [↓reduceIte, hbm]
  rfl

/-- Exact `LNSym.stepi` execution of `SXTB Xd, Wn` (`SBFM Xd, Xn, #0, #7`). -/
theorem stepi_encodeSxtb64 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeSxtb64 rd rn)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rd) (BitVec.signExtend 64 (BitVec.setWidth 8 (r (.GPR rn) s))) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeSxtb64 rd rn)]
  dsimp only [exec_inst]
  rw [exec_sbfm_64_some 7#6 rn rd s 0xFF#64 0xFF#64 (by decide)]
  dsimp only
  simp only [h_rd, h_rn, ne_eq, not_false_eq_true, ↓reduceIte, trjitt_arm64_simp, h_pc]
  congr 1; congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_signExtend,
             BitVec.getLsbD_setWidth, BitVec.ror, BitVec.getLsbD_rotateRight, BitVec.getLsbD_cast,
             BitVec.getLsbD_replicate, BitVec.getLsbD_ofNat, BitVec.toNat_ofNat]
  have h8 : i < 8 ∨ 8 ≤ i := by omega
  rcases h8 with hlt | hge
  · have hm : (0xFF : Nat).testBit i = true := by revert i hlt; decide
    simp [hi, hlt, hm]
  · have hm : (0xFF : Nat).testBit i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hd : 0xFF / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hge))
      simp [hd]
    simp [hi, hm, show ¬(i < 8) by omega, Nat.mod_one, BitVec.msb_eq_getLsbD_last]

/-- Exact `LNSym.stepi` execution of `SXTH Xd, Wn` (`SBFM Xd, Xn, #0, #15`). -/
theorem stepi_encodeSxth64 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeSxth64 rd rn)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rd) (BitVec.signExtend 64 (BitVec.setWidth 16 (r (.GPR rn) s))) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeSxth64 rd rn)]
  dsimp only [exec_inst]
  rw [exec_sbfm_64_some 15#6 rn rd s 0xFFFF#64 0xFFFF#64 (by decide)]
  dsimp only
  simp only [h_rd, h_rn, ne_eq, not_false_eq_true, ↓reduceIte, trjitt_arm64_simp, h_pc]
  congr 1; congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_signExtend,
             BitVec.getLsbD_setWidth, BitVec.ror, BitVec.getLsbD_rotateRight, BitVec.getLsbD_cast,
             BitVec.getLsbD_replicate, BitVec.getLsbD_ofNat, BitVec.toNat_ofNat]
  have h16 : i < 16 ∨ 16 ≤ i := by omega
  rcases h16 with hlt | hge
  · have hm : (0xFFFF : Nat).testBit i = true := by revert i hlt; decide
    simp [hi, hlt, hm]
  · have hm : (0xFFFF : Nat).testBit i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hd : 0xFFFF / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hge))
      simp [hd]
    simp [hi, hm, show ¬(i < 16) by omega, Nat.mod_one, BitVec.msb_eq_getLsbD_last]

/-- Exact `LNSym.stepi` execution of `SXTW Xd, Wn` (`SBFM Xd, Xn, #0, #31`). -/
theorem stepi_encodeSxtw (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeSxtw rd rn)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rd) (BitVec.signExtend 64 (BitVec.setWidth 32 (r (.GPR rn) s))) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch
      (decode_encodeSbfm64 rd rn 0#6 31#6)]
  dsimp only [exec_inst]
  rw [exec_sbfm_64_some 31#6 rn rd s 0xFFFFFFFF#64 0xFFFFFFFF#64 (by decide)]
  dsimp only
  simp only [h_rd, h_rn, ne_eq, not_false_eq_true, ↓reduceIte, trjitt_arm64_simp, h_pc]
  congr 1; congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_signExtend,
             BitVec.getLsbD_setWidth, BitVec.ror, BitVec.getLsbD_rotateRight, BitVec.getLsbD_cast,
             BitVec.getLsbD_replicate, BitVec.getLsbD_ofNat, BitVec.toNat_ofNat]
  have h32 : i < 32 ∨ 32 ≤ i := by omega
  rcases h32 with hlt | hge
  · have hm : (0xFFFFFFFF : Nat).testBit i = true := by revert i hlt; decide
    simp [hi, hlt, hm]
  · have hm : (0xFFFFFFFF : Nat).testBit i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hd : 0xFFFFFFFF / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hge))
      simp [hd]
    simp [hi, hm, show ¬(i < 32) by omega, Nat.mod_one, BitVec.msb_eq_getLsbD_last]

/-- Exact `LNSym.stepi` execution of `ADR Xd, #imm21`. -/
theorem stepi_encodeAdr (s : ArmState) (addr : BitVec 64)
    (rd : BitVec 5) (imm21 : BitVec 21) (h_rd : rd ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (Arm64Emit.encodeAdr rd imm21)) :
    stepi s =
      w .PC (addr + 4#64) (w (.GPR rd) (addr + BitVec.signExtend 64 imm21) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeAdr rd imm21)]
  simp only [exec_inst, DPI.exec_pc_rel_addressing, h_rd, ne_eq, not_false_eq_true, ↓reduceIte,
             trjitt_arm64_simp, h_pc]
  have hcat : BitVec.extractLsb' 2 19 imm21 ++ BitVec.extractLsb' 0 2 imm21 = imm21 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h2 : i < 2
    · simp [h2, hi]
    · simp [h2, show i - 2 < 19 by omega, show 2 + (i - 2) = i by omega]
  rw [hcat]

/-! ## 3. Transparent `stepi_arm64_ext` Extension (`CSINC`/`CSET`, `SMULH`, GPR `LDUR`/`STUR`) -/

/-- Transparent ARMv8-A extension over `exec_inst_arm64_full` adding ONLY the 3 decoded-but-unimplemented
    upstream `LNSym` cases (`CSINC`, `SMULH`, GPR `LDUR`/`STUR` via upstream `LDST.reg_imm_operation`). -/
def exec_inst_arm64_ext (ai : ArmInst) (s : ArmState) : ArmState :=
  match ai with
  | .DPR (.Conditional_select inst) =>
    if inst.op = 0#1 ∧ inst.S = 0#1 ∧ inst.op2 = 0b01#2 then
      -- `CSINC` / `CSET`
      let datasize := if inst.sf = 1#1 then 64 else 32
      let result :=
        if ConditionHolds inst.cond s then
          read_gpr_zr datasize inst.Rn s
        else
          read_gpr_zr datasize inst.Rm s + BitVec.ofNat datasize 1
      let s1 := write_pc (read_pc s + 4#64) s
      write_gpr_zr datasize inst.Rd result s1
    else
      exec_inst_arm64_full ai s
  | .LDST (.Reg_unscaled_imm inst) =>
    if inst.VR = 0#1 ∧ (inst.opc = 0b00#2 ∨ inst.opc = 0b01#2) then
      let offset := BitVec.signExtend 64 inst.imm9
      let isLoad := lsb inst.opc 0
      let (datasize, regsize) : Nat × Nat :=
        match inst.size with
        | 0b00#2 => (8, 32)
        | 0b01#2 => (16, 32)
        | 0b10#2 => (32, 32)
        | _      => (64, 64)
      let s' :=
        if inst.size = 0b00#2 then
          LDST.reg_imm_operation s!"{inst}" isLoad false false false 8 (some 32) inst.Rn inst.Rt offset s (by decide)
        else if inst.size = 0b01#2 then
          LDST.reg_imm_operation s!"{inst}" isLoad false false false 16 (some 32) inst.Rn inst.Rt offset s (by decide)
        else if inst.size = 0b10#2 then
          LDST.reg_imm_operation s!"{inst}" isLoad false false false 32 (some 32) inst.Rn inst.Rt offset s (by decide)
        else
          LDST.reg_imm_operation s!"{inst}" isLoad false false false 64 (some 64) inst.Rn inst.Rt offset s (by decide)
      let _ := (datasize, regsize)
      write_pc (read_pc s + 4#64) s'
    else
      exec_inst_arm64_full ai s
  | .DPR (.Data_processing_three_source inst) =>
    if inst.sf = 1#1 ∧ inst.op54 = 0b00#2 ∧ inst.op31 = 0b010#3 ∧ inst.o0 = 0#1 ∧ inst.Ra = 31#5 then
      -- `SMULH Xd, Xn, Xm` has all five Ra bits set, as does UMULH.
      let a := (read_gpr_zr 64 inst.Rn s).toInt
      let b := (read_gpr_zr 64 inst.Rm s).toInt
      let prod := a * b
      let hi := BitVec.ofInt 64 (prod / (2 ^ 64 : Int))
      write_pc (read_pc s + 4#64) (write_gpr_zr 64 inst.Rd hi s)
    else
      exec_inst_arm64_full ai s
  | _ => exec_inst_arm64_full ai s

/-- Single-step execution with an extended-register compare fallback on decoder misses. -/
def stepi_arm64_ext (s : ArmState) : ArmState :=
  match read_err s with
  | .None =>
    let pc := read_pc s
    match fetch_inst pc s with
    | none => write_err (.NotFound s!"No instruction found at PC {pc}!") s
    | some i =>
      match decode_raw_inst i with
      | none =>
        -- CMP Xn|SP, Wm, UXTW uses SP for Rn = 31 and WZR for Rm = 31.
        match_bv i with
        | [11101011001, rm:5, 010000, rn:5, 11111] =>
          let lhs := r (.GPR rn) s
          let rhs := (read_gpr_zr 32 rm s).setWidth 64
          write_pstate (AddWithCarry lhs (~~~rhs) 1#1).snd (w .PC (pc + 4#64) s)
        -- TBZ/TBNZ Wt, #0, label. Both widths read the same low bit.
        | [0011011, op:1, 00000, imm:14, rt:5] =>
          let bit := (read_gpr_zr 32 rt s).getLsbD 0
          let delta := BitVec.signExtend 64 (imm ++ 0#2)
          w .PC (if bit == (op == 1#1) then pc + delta else pc + 4#64) s
        | _ => write_err (.Unimplemented s!"Could not decode instruction {i} at PC {pc}!") s
      | some ai => exec_inst_arm64_ext ai s
  | _ => s

theorem stepi_arm64_ext_eq_of_fetch_decode
    (s : ArmState) (addr : BitVec 64) (rawInst : BitVec 32) (inst : ArmInst)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some rawInst)
    (h_decode : decode_raw_inst rawInst = some inst) :
    stepi_arm64_ext s = exec_inst_arm64_ext inst s := by
  simp only [stepi_arm64_ext, h_err, h_pc, h_fetch, h_decode, read_err, read_pc]

/-- On every instruction implemented by upstream `LNSym.stepi` (`IsLnsymNativeFull`),
    `stepi_arm64_ext` agrees identically with unmodified `LNSym.stepi`! -/
theorem stepi_arm64_ext_eq_lnsym (s : ArmState) (addr : BitVec 64) (rawInst : BitVec 32) (ai : ArmInst)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some rawInst)
    (h_decode : decode_raw_inst rawInst = some ai)
    (h_impl : IsLnsymNativeFull ai)
    (h_not_csinc : ∀ inst, ai = .DPR (.Conditional_select inst) → ¬ (inst.op = 0#1 ∧ inst.S = 0#1 ∧ inst.op2 = 0b01#2))
    (h_not_ldur : ∀ inst, ai = .LDST (.Reg_unscaled_imm inst) → ¬ (inst.VR = 0#1 ∧ (inst.opc = 0b00#2 ∨ inst.opc = 0b01#2)))
    (h_not_smulh : ∀ inst, ai = .DPR (.Data_processing_three_source inst) → ¬ (inst.sf = 1#1 ∧ inst.op54 = 0b00#2 ∧ inst.op31 = 0b010#3 ∧ inst.o0 = 0#1 ∧ inst.Ra = 31#5)) :
    stepi_arm64_ext s = stepi s := by
  rw [stepi_arm64_ext_eq_of_fetch_decode s addr rawInst ai h_err h_pc h_fetch h_decode]
  have hfull := stepi_arm64_full_eq_lnsym s addr rawInst ai h_err h_pc h_fetch h_decode h_impl
  rw [stepi_arm64_full_eq_of_fetch_decode s addr rawInst ai h_err h_pc h_fetch h_decode] at hfull
  rw [← hfull]
  cases ai with
  | DPR dpr =>
    cases dpr with
    | Conditional_select inst =>
      simp only [exec_inst_arm64_ext, h_not_csinc inst rfl, ↓reduceIte]
    | Data_processing_three_source inst =>
      simp only [exec_inst_arm64_ext, h_not_smulh inst rfl, ↓reduceIte]
    | _ => rfl
  | LDST ldst =>
    cases ldst with
    | Reg_unscaled_imm inst =>
      simp only [exec_inst_arm64_ext, h_not_ldur inst rfl, ↓reduceIte]
    | _ => rfl
  | _ => rfl

/-- On every instruction in `Arm64Encoder.stepi_arm64` (`UMULH`, `UDIV`, `SDIV`, `MSUB`, plus all
    non-`CSINC`/non-`SMULH`/non-`LDUR` instructions), `stepi_arm64_ext` agrees identically with `stepi_arm64`! -/
theorem stepi_arm64_ext_eq_arm64 (s : ArmState) (addr : BitVec 64) (rawInst : BitVec 32) (ai : ArmInst)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some rawInst)
    (h_decode : decode_raw_inst rawInst = some ai)
    (h_not_ldrh : ∀ inst, ai = .LDST (.Reg_unsigned_imm inst) → ¬ (inst.size = 0b01#2 ∧ inst.V = 0#1 ∧ (inst.opc = 0b00#2 ∨ inst.opc = 0b01#2)))
    (h_not_csinc : ∀ inst, ai = .DPR (.Conditional_select inst) → ¬ (inst.op = 0#1 ∧ inst.S = 0#1 ∧ inst.op2 = 0b01#2))
    (h_not_ldur : ∀ inst, ai = .LDST (.Reg_unscaled_imm inst) → ¬ (inst.VR = 0#1 ∧ (inst.opc = 0b00#2 ∨ inst.opc = 0b01#2)))
    (h_not_smulh : ∀ inst, ai = .DPR (.Data_processing_three_source inst) → ¬ (inst.sf = 1#1 ∧ inst.op54 = 0b00#2 ∧ inst.op31 = 0b010#3 ∧ inst.o0 = 0#1 ∧ inst.Ra = 31#5)) :
    stepi_arm64_ext s = stepi_arm64 s := by
  rw [stepi_arm64_ext_eq_of_fetch_decode s addr rawInst ai h_err h_pc h_fetch h_decode,
      stepi_arm64_eq_of_fetch_decode s addr rawInst ai h_err h_pc h_fetch h_decode]
  cases ai with
  | DPR dpr =>
    cases dpr with
    | Conditional_select inst =>
      simp only [exec_inst_arm64_ext, exec_inst_arm64_full, h_not_csinc inst rfl, ↓reduceIte]
    | Data_processing_three_source inst =>
      simp only [exec_inst_arm64_ext, exec_inst_arm64_full, h_not_smulh inst rfl, ↓reduceIte]
    | _ => rfl
  | LDST ldst =>
    cases ldst with
    | Reg_unscaled_imm inst =>
      simp only [exec_inst_arm64_ext, exec_inst_arm64_full, h_not_ldur inst rfl, ↓reduceIte]
    | Reg_unsigned_imm inst =>
      simp only [exec_inst_arm64_ext, exec_inst_arm64_full, h_not_ldrh inst rfl, ↓reduceIte]
    | _ => rfl
  | _ => rfl

/-- Predicate characterizing every ARMv8-A instruction where `stepi_arm64_ext` agrees identically
    with unmodified upstream `LNSym.stepi`. -/
def IsLnsymNativeExt (ai : ArmInst) : Prop :=
  IsLnsymNativeFull ai ∧
  (∀ inst, ai = .DPR (.Conditional_select inst) → ¬ (inst.op = 0#1 ∧ inst.S = 0#1 ∧ inst.op2 = 0b01#2)) ∧
  (∀ inst, ai = .LDST (.Reg_unscaled_imm inst) → ¬ (inst.VR = 0#1 ∧ (inst.opc = 0b00#2 ∨ inst.opc = 0b01#2))) ∧
  (∀ inst, ai = .DPR (.Data_processing_three_source inst) → ¬ (inst.sf = 1#1 ∧ inst.op54 = 0b00#2 ∧ inst.op31 = 0b010#3 ∧ inst.o0 = 0#1 ∧ inst.Ra = 31#5))

/-- 1-line bridge: lift any unmodified `LNSym.stepi` execution theorem to `stepi_arm64_ext`. -/
theorem stepi_arm64_ext_eq_stepi {s : ArmState} {addr : BitVec 64} {rawInst : BitVec 32} {ai : ArmInst}
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some rawInst)
    (h_decode : decode_raw_inst rawInst = some ai)
    (h_nat : IsLnsymNativeExt ai) :
    stepi_arm64_ext s = stepi s :=
  stepi_arm64_ext_eq_lnsym s addr rawInst ai h_err h_pc h_fetch h_decode
    h_nat.1 h_nat.2.1 h_nat.2.2.1 h_nat.2.2.2

/-! ## 4. Exact Single-Step Lemmas for `CSINC`/`CSET` & GPR `LDUR`/`STUR` Under `stepi_arm64_ext` -/

/-- Exact `stepi_arm64_ext` execution of `CSINC Xd, Xn, Xm, cond` (`rd, rn, rm ≠ 31#5`). -/
theorem stepi_ext_encodeCsinc64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (cond : BitVec 4)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeCsinc64 rd rn rm cond)) :
    stepi_arm64_ext s =
      w (.GPR rd)
        (if ConditionHolds cond s then r (.GPR rn) s else r (.GPR rm) s + 1#64)
        (w .PC (addr + 4#64) s) := by
  rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ h_err h_pc h_fetch (decode_encodeCsinc64 rd rn rm cond)]
  dsimp only [exec_inst_arm64_ext]
  simp only [h_rd, h_rn, h_rm, ne_eq, not_false_eq_true, _root_.and_self,
             ↓reduceIte, trjitt_arm64_simp, h_pc]
  cases ConditionHolds cond s <;> rfl

/-- Exact `stepi_arm64_ext` execution of `CSET Xd, cond` (`CSINC Xd, XZR, XZR, cond ^^^ 1#4`). -/
theorem stepi_ext_encodeCset64 (s : ArmState) (addr : BitVec 64)
    (rd : BitVec 5) (cond : BitVec 4)
    (h_rd : rd ≠ 31#5) (h14 : cond ≠ 14#4) (h15 : cond ≠ 15#4)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeCset64 rd cond)) :
    stepi_arm64_ext s =
      w (.GPR rd) (if ConditionHolds cond s then 1#64 else 0#64) (w .PC (addr + 4#64) s) := by
  rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ h_err h_pc h_fetch (decode_encodeCset64 rd cond)]
  dsimp only [exec_inst_arm64_ext]
  simp only [h_rd, ne_eq, not_false_eq_true, _root_.and_self, ↓reduceIte,
             trjitt_arm64_simp, h_pc]
  rw [conditionHolds_invert cond h14 h15 s]
  cases ConditionHolds cond s <;> simp

/-- Exact `stepi_arm64_ext` execution of `LDUR Xt, [Xn, #imm9]` (`64`-bit, `rt, rn ≠ 31#5`). -/
theorem stepi_ext_encodeLdur64 (s : ArmState) (addr : BitVec 64)
    (rt rn : BitVec 5) (imm9 : BitVec 9)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLdur64 rt rn imm9)) :
    stepi_arm64_ext s =
      w .PC (addr + 4#64)
        (w (.GPR rt) (read_mem_bytes 8 (r (.GPR rn) s + BitVec.signExtend 64 imm9) s) s) := by
  rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ h_err h_pc h_fetch (decode_encodeLdur64 rt rn imm9)]
  change write_pc (read_pc s + 4#64)
    (LDST.reg_imm_operation _ 1#1 false false false 64 (some 64) rn rt (BitVec.signExtend 64 imm9) s (by decide)) = _
  dsimp only [LDST.reg_imm_operation]
  simp only [h_rn, h_rt, ne_eq, not_false_eq_true, Bool.false_eq_true, false_and, ↓reduceIte,
             Option.get!_some, read_gpr, write_gpr_zr, write_gpr, read_pc, write_pc, h_pc,
             BitVec.setWidth_eq]
  rfl

/-- Exact `stepi_arm64_ext` execution of `STUR Xt, [Xn, #imm9]` (`64`-bit, `rt, rn ≠ 31#5`). -/
theorem stepi_ext_encodeStur64 (s : ArmState) (addr : BitVec 64)
    (rt rn : BitVec 5) (imm9 : BitVec 9)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeStur64 rt rn imm9)) :
    stepi_arm64_ext s =
      w .PC (addr + 4#64)
        (write_mem_bytes 8 (r (.GPR rn) s + BitVec.signExtend 64 imm9) (r (.GPR rt) s) s) := by
  rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ h_err h_pc h_fetch (decode_encodeStur64 rt rn imm9)]
  change write_pc (read_pc s + 4#64)
    (LDST.reg_imm_operation _ 0#1 false false false 64 (some 64) rn rt (BitVec.signExtend 64 imm9) s (by decide)) = _
  dsimp only [LDST.reg_imm_operation, ldst_read]
  simp only [h_rn, h_rt, ne_eq, not_false_eq_true, Bool.false_eq_true, false_and, ↓reduceIte,
             read_gpr, read_gpr_zr, read_pc, write_pc, h_pc, BitVec.setWidth_eq]
  rfl

/-- Exact `stepi_arm64_ext` execution of `STUR XZR, [Xn, #imm9]` (`64`-bit zero store, `rn ≠ 31#5`). -/
theorem stepi_ext_encodeStur64_zr (s : ArmState) (addr : BitVec 64)
    (rn : BitVec 5) (imm9 : BitVec 9) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeStur64 31#5 rn imm9)) :
    stepi_arm64_ext s =
      w .PC (addr + 4#64)
        (write_mem_bytes 8 (r (.GPR rn) s + BitVec.signExtend 64 imm9) 0#64 s) := by
  rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ h_err h_pc h_fetch (decode_encodeStur64 31#5 rn imm9)]
  change write_pc (read_pc s + 4#64)
    (LDST.reg_imm_operation _ 0#1 false false false 64 (some 64) rn 31#5 (BitVec.signExtend 64 imm9) s (by decide)) = _
  dsimp only [LDST.reg_imm_operation, ldst_read]
  simp only [h_rn, ne_eq, Bool.false_eq_true, false_and, ↓reduceIte,
             read_gpr, read_gpr_zr, read_pc, write_pc, h_pc, BitVec.setWidth_eq]
  rfl

/-- Exact `stepi_arm64_ext` execution of `LDUR Wt, [Xn, #imm9]` (`32`-bit, `rt, rn ≠ 31#5`). -/
theorem stepi_ext_encodeLdur32 (s : ArmState) (addr : BitVec 64)
    (rt rn : BitVec 5) (imm9 : BitVec 9)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLdur32 rt rn imm9)) :
    stepi_arm64_ext s =
      w .PC (addr + 4#64)
        (w (.GPR rt) (BitVec.setWidth 64 (read_mem_bytes 4 (r (.GPR rn) s + BitVec.signExtend 64 imm9) s)) s) := by
  rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ h_err h_pc h_fetch (decode_encodeLdur32 rt rn imm9)]
  change write_pc (read_pc s + 4#64)
    (LDST.reg_imm_operation _ 1#1 false false false 32 (some 32) rn rt (BitVec.signExtend 64 imm9) s (by decide)) = _
  dsimp only [LDST.reg_imm_operation]
  simp only [h_rn, h_rt, ne_eq, not_false_eq_true, Bool.false_eq_true, false_and, ↓reduceIte,
             Option.get!_some, read_gpr, write_gpr_zr, write_gpr, read_pc, write_pc, h_pc,
             BitVec.setWidth_eq]
  rfl

/-- Exact `stepi_arm64_ext` execution of `STUR Wt, [Xn, #imm9]` (`32`-bit, `rt, rn ≠ 31#5`). -/
theorem stepi_ext_encodeStur32 (s : ArmState) (addr : BitVec 64)
    (rt rn : BitVec 5) (imm9 : BitVec 9)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeStur32 rt rn imm9)) :
    stepi_arm64_ext s =
      w .PC (addr + 4#64)
        (write_mem_bytes 4 (r (.GPR rn) s + BitVec.signExtend 64 imm9)
          (BitVec.setWidth 32 (r (.GPR rt) s)) s) := by
  rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ h_err h_pc h_fetch (decode_encodeStur32 rt rn imm9)]
  change write_pc (read_pc s + 4#64)
    (LDST.reg_imm_operation _ 0#1 false false false 32 (some 32) rn rt (BitVec.signExtend 64 imm9) s (by decide)) = _
  dsimp only [LDST.reg_imm_operation, ldst_read]
  simp only [h_rn, h_rt, ne_eq, not_false_eq_true, Bool.false_eq_true, false_and, ↓reduceIte,
             read_gpr, read_gpr_zr, read_pc, write_pc, h_pc, BitVec.setWidth_eq]
  rfl

/-- Exact `stepi_arm64_ext` execution of `LDURB Wt, [Xn, #imm9]` (`8`-bit, `rt, rn ≠ 31#5`). -/
theorem stepi_ext_encodeLdurb (s : ArmState) (addr : BitVec 64)
    (rt rn : BitVec 5) (imm9 : BitVec 9)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLdurb rt rn imm9)) :
    stepi_arm64_ext s =
      w .PC (addr + 4#64)
        (w (.GPR rt) (BitVec.setWidth 64 (read_mem_bytes 1 (r (.GPR rn) s + BitVec.signExtend 64 imm9) s)) s) := by
  rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ h_err h_pc h_fetch (decode_encodeLdurb rt rn imm9)]
  change write_pc (read_pc s + 4#64)
    (LDST.reg_imm_operation _ 1#1 false false false 8 (some 32) rn rt (BitVec.signExtend 64 imm9) s (by decide)) = _
  dsimp only [LDST.reg_imm_operation]
  simp only [h_rn, h_rt, ne_eq, not_false_eq_true, Bool.false_eq_true, false_and, ↓reduceIte,
             Option.get!_some, read_gpr, write_gpr_zr, write_gpr, read_pc, write_pc, h_pc,
             BitVec.setWidth_eq, BitVec.zeroExtend_eq_setWidth]
  have hsw : ∀ (v : BitVec 8), BitVec.setWidth 64 (BitVec.setWidth 32 v) = BitVec.setWidth 64 v := by
    intro v; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · simp [h32]
    · simp [h32, BitVec.getLsbD_of_ge v i (by omega)]
  rw [hsw]; rfl

/-- Exact `stepi_arm64_ext` execution of `STURB Wt, [Xn, #imm9]` (`8`-bit, `rt, rn ≠ 31#5`). -/
theorem stepi_ext_encodeSturb (s : ArmState) (addr : BitVec 64)
    (rt rn : BitVec 5) (imm9 : BitVec 9)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeSturb rt rn imm9)) :
    stepi_arm64_ext s =
      w .PC (addr + 4#64)
        (write_mem_bytes 1 (r (.GPR rn) s + BitVec.signExtend 64 imm9)
          (BitVec.setWidth 8 (r (.GPR rt) s)) s) := by
  rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ h_err h_pc h_fetch (decode_encodeSturb rt rn imm9)]
  change write_pc (read_pc s + 4#64)
    (LDST.reg_imm_operation _ 0#1 false false false 8 (some 32) rn rt (BitVec.signExtend 64 imm9) s (by decide)) = _
  dsimp only [LDST.reg_imm_operation, ldst_read]
  simp only [h_rn, h_rt, ne_eq, not_false_eq_true, Bool.false_eq_true, false_and, ↓reduceIte,
             read_gpr, read_gpr_zr, read_pc, write_pc, h_pc, BitVec.setWidth_eq]
  rfl

/-- Exact `stepi_arm64_ext` execution of `LDURH Wt, [Xn, #imm9]` (`16`-bit, `rt, rn ≠ 31#5`). -/
theorem stepi_ext_encodeLdurh (s : ArmState) (addr : BitVec 64)
    (rt rn : BitVec 5) (imm9 : BitVec 9)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLdurh rt rn imm9)) :
    stepi_arm64_ext s =
      w .PC (addr + 4#64)
        (w (.GPR rt) (BitVec.setWidth 64 (read_mem_bytes 2 (r (.GPR rn) s + BitVec.signExtend 64 imm9) s)) s) := by
  rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ h_err h_pc h_fetch (decode_encodeLdurh rt rn imm9)]
  change write_pc (read_pc s + 4#64)
    (LDST.reg_imm_operation _ 1#1 false false false 16 (some 32) rn rt (BitVec.signExtend 64 imm9) s (by decide)) = _
  dsimp only [LDST.reg_imm_operation]
  simp only [h_rn, h_rt, ne_eq, not_false_eq_true, Bool.false_eq_true, false_and, ↓reduceIte,
             Option.get!_some, read_gpr, write_gpr_zr, write_gpr, read_pc, write_pc, h_pc,
             BitVec.setWidth_eq, BitVec.zeroExtend_eq_setWidth]
  have hsw : ∀ (v : BitVec 16), BitVec.setWidth 64 (BitVec.setWidth 32 v) = BitVec.setWidth 64 v := by
    intro v; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · simp [h32]
    · simp [h32, BitVec.getLsbD_of_ge v i (by omega)]
  rw [hsw]; rfl

/-- Exact `stepi_arm64_ext` execution of `STURH Wt, [Xn, #imm9]` (`16`-bit, `rt, rn ≠ 31#5`). -/
theorem stepi_ext_encodeSturh (s : ArmState) (addr : BitVec 64)
    (rt rn : BitVec 5) (imm9 : BitVec 9)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeSturh rt rn imm9)) :
    stepi_arm64_ext s =
      w .PC (addr + 4#64)
        (write_mem_bytes 2 (r (.GPR rn) s + BitVec.signExtend 64 imm9)
          (BitVec.setWidth 16 (r (.GPR rt) s)) s) := by
  rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ h_err h_pc h_fetch (decode_encodeSturh rt rn imm9)]
  change write_pc (read_pc s + 4#64)
    (LDST.reg_imm_operation _ 0#1 false false false 16 (some 32) rn rt (BitVec.signExtend 64 imm9) s (by decide)) = _
  dsimp only [LDST.reg_imm_operation, ldst_read]
  simp only [h_rn, h_rt, ne_eq, not_false_eq_true, Bool.false_eq_true, false_and, ↓reduceIte,
             read_gpr, read_gpr_zr, read_pc, write_pc, h_pc, BitVec.setWidth_eq]
  rfl

#trjitt_verify_axioms decode_encodeAdc64
#trjitt_verify_axioms decode_encodeSbc64
#trjitt_verify_axioms decode_encodeCsinc64
#trjitt_verify_axioms decode_encodeCset64
#trjitt_verify_axioms decode_encodeUxtb64
#trjitt_verify_axioms decode_encodeSxtb64
#trjitt_verify_axioms decode_encodeSxth64
#trjitt_verify_axioms decode_encodeLdur32
#trjitt_verify_axioms decode_encodeStur32
#trjitt_verify_axioms decode_encodeLdurh
#trjitt_verify_axioms decode_encodeSturh
#trjitt_verify_axioms decode_encodeLdurb
#trjitt_verify_axioms decode_encodeSturb
#trjitt_verify_axioms decode_encodeAdr
#trjitt_verify_axioms stepi_encodeMovn64
#trjitt_verify_axioms stepi_encodeAddImm32
#trjitt_verify_axioms stepi_encodeSubImm32
#trjitt_verify_axioms stepi_encodeAddsReg64
#trjitt_verify_axioms stepi_encodeAdc64
#trjitt_verify_axioms stepi_encodeSbc64
#trjitt_verify_axioms stepi_encodeUxtb64
#trjitt_verify_axioms stepi_encodeUxth64
#trjitt_verify_axioms stepi_encodeSxtb64
#trjitt_verify_axioms stepi_encodeSxth64
#trjitt_verify_axioms stepi_encodeSxtw
#trjitt_verify_axioms stepi_encodeAdr
#trjitt_verify_axioms stepi_ext_encodeCsinc64
#trjitt_verify_axioms stepi_ext_encodeCset64
#trjitt_verify_axioms stepi_ext_encodeLdur64
#trjitt_verify_axioms stepi_ext_encodeStur64
#trjitt_verify_axioms stepi_ext_encodeStur64_zr
#trjitt_verify_axioms stepi_ext_encodeLdur32
#trjitt_verify_axioms stepi_ext_encodeStur32
#trjitt_verify_axioms stepi_ext_encodeLdurb
#trjitt_verify_axioms stepi_ext_encodeSturb
#trjitt_verify_axioms stepi_ext_encodeLdurh
#trjitt_verify_axioms stepi_ext_encodeSturh

end Trjitt.Backend.Arm64ExtStepper
