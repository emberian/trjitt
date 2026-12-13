import Arm.Decode
import Arm.Exec
import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Tactics.Core
import Trjitt.Tactics.LnsymSim
import Trjitt.Emit.Arm64Encoder
import Trjitt.Emit.ConstDiv
import Trjitt.Backend.BitVecBridges

/-!
# ARMv8-A Register ABI & Pure `LNSym` Single-Instruction / Hardware-Idiom Lemmas (`Trjitt.Backend.Arm64IsaLemmas`)

Pure ISA bedrock (`0 sorry`, `0 bv_decide`, zero block-emitter or mirror-compiler definitions):
- Canonical ARMv8-A host register mapping (`sbpfGpr 0..10 -> x1..x11`, `xCtx`, `xCu`, `xWin0`,
  `xWin1`, `xFrameTop`, `xTmp1..3`, `Arm64RegRel`).
- Single-instruction `LNSym.stepi` theorems for 64/32-bit ALU, `MOVZ`/`MOVK`/`MOVN` immediate
  materialization, `REV16`/`32`/`64`, `SXTB`/`SXTH`/`SXTW`, `ROR`, `CMP`/`TST`+`CSEL`, `UBFX`,
  shifted `ADD`, `ADDS`+`ADC` / `SUBS`+`SBC` `u128` carry chains, and `LDP`/`STP` offset math.
-/

namespace Trjitt.Backend.Arm64IsaLemmas

open BitVec
open Trjitt.Sbpf
open Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.ConstDiv
open Trjitt.Backend.BitVecBridges

/-- Dedicated host ARMv8-A GPR holding sBPF register `r_i` (`r0..r10` pinned to `x1..x11`). -/
@[inline] def sbpfGpr (i : Nat) : BitVec 5 := BitVec.ofNat 5 (i + 1)

abbrev xCtx       : BitVec 5 := 0#5
abbrev xCu        : BitVec 5 := 12#5
abbrev xTmp1      : BitVec 5 := 13#5
abbrev xTmp2      : BitVec 5 := 14#5
abbrev xTmp3      : BitVec 5 := 15#5
abbrev xWin0      : BitVec 5 := 16#5
abbrev xWin1      : BitVec 5 := 17#5
abbrev xWin       : BitVec 5 := 16#5
abbrev xSWin      : BitVec 5 := 17#5
abbrev xCallDepth : BitVec 5 := 19#5
abbrev xFrameTop  : BitVec 5 := 20#5

theorem sbpfGpr_ne_31 {i : Nat} (hi : i < 11) : sbpfGpr i ≠ 31#5 := by
  unfold sbpfGpr
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem sbpfGpr_ne_xCtx {i : Nat} (hi : i < 11) : sbpfGpr i ≠ xCtx := by
  unfold sbpfGpr xCtx
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem sbpfGpr_ne_xCu {i : Nat} (hi : i < 11) : sbpfGpr i ≠ xCu := by
  unfold sbpfGpr xCu
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem sbpfGpr_ne_xTmp1 {i : Nat} (hi : i < 11) : sbpfGpr i ≠ xTmp1 := by
  unfold sbpfGpr xTmp1
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem sbpfGpr_ne_xTmp2 {i : Nat} (hi : i < 11) : sbpfGpr i ≠ xTmp2 := by
  unfold sbpfGpr xTmp2
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem sbpfGpr_ne_xTmp3 {i : Nat} (hi : i < 11) : sbpfGpr i ≠ xTmp3 := by
  unfold sbpfGpr xTmp3
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem sbpfGpr_inj {i j : Nat} (hi : i < 11) (hj : j < 11)
    (heq : sbpfGpr i = sbpfGpr j) : i = j := by
  unfold sbpfGpr at heq
  have := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem sbpfGpr_ne_of_ne {i j : Nat} (hi : i < 11) (hj : j < 11) (hne : i ≠ j) :
    sbpfGpr i ≠ sbpfGpr j :=
  fun h => hne (sbpfGpr_inj hi hj h)

/-- Canonical register-pinned forward-simulation relation between an sBPF VM state `vm`
and an authoritative `leanprover/LNSym` `ArmState` `s`. -/
def Arm64RegRel (vm : Sbpf.VmState) (s : ArmState) : Prop :=
  r .ERR s = .None ∧
  11 ≤ vm.regs.size ∧
  (∀ reg : Fin 11,
    r (.GPR (sbpfGpr reg.val)) s = BitVec.ofNat 64 (vm.getReg reg.val.toUInt8).toNat)

theorem arm64RegRel_read {vm : Sbpf.VmState} {s : ArmState}
    (h : Arm64RegRel vm s) {reg : Sbpf.Reg} (hreg : reg.toNat < 11) :
    r (.GPR (sbpfGpr reg.toNat)) s = BitVec.ofNat 64 (vm.getReg reg).toNat := by
  have h1 := h.2.2 ⟨reg.toNat, hreg⟩
  have hcast : reg.toNat.toUInt8 = reg := by
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change reg.toNat.toUInt8.toNat = reg.toNat
    simp only [Nat.toUInt8, UInt8.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  simpa [hcast] using h1

theorem arm64RegRel_setReg {vm : Sbpf.VmState} {s s' : ArmState}
    (h : Arm64RegRel vm s) {dst : Sbpf.Reg} (hdst : dst.toNat < 11) (v : UInt64)
    (h_err : r .ERR s' = .None)
    (h_dst : r (.GPR (sbpfGpr dst.toNat)) s' = BitVec.ofNat 64 v.toNat)
    (h_other : ∀ reg : Fin 11, reg.val ≠ dst.toNat →
      r (.GPR (sbpfGpr reg.val)) s' = r (.GPR (sbpfGpr reg.val)) s) :
    Arm64RegRel (vm.setReg dst v) s' := by
  have hsz : 11 ≤ vm.regs.size := h.2.1
  refine ⟨h_err, ?_, ?_⟩
  · simp [Sbpf.VmState.setReg, hsz]
  · intro reg
    have hreg_u8 : reg.val.toUInt8.toNat = reg.val := by
      simp only [Nat.toUInt8, UInt8.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    by_cases heq : reg.val = dst.toNat
    · have hget : (vm.setReg dst v).getReg reg.val.toUInt8 = v := by
        unfold Sbpf.VmState.getReg Sbpf.VmState.setReg
        rw [hreg_u8, heq]
        have hlt : dst.toNat < vm.regs.size := by omega
        simp [Array.getElem!_eq_getD, Array.set!_eq_setIfInBounds, hlt]
      rw [hget, heq, h_dst]
    · rw [h_other reg heq, h.2.2 reg]
      have hget : (vm.setReg dst v).getReg reg.val.toUInt8 = vm.getReg reg.val.toUInt8 := by
        unfold Sbpf.VmState.getReg Sbpf.VmState.setReg
        rw [hreg_u8]
        have hlt : reg.val < vm.regs.size := by omega
        have hlt2 : dst.toNat < vm.regs.size := by omega
        have hne' : dst.toNat ≠ reg.val := fun hc => heq hc.symm
        simp [Array.getElem!_eq_getD, Array.set!_eq_setIfInBounds, hlt, hlt2, hne']
      rw [hget]

theorem arm64RegRel_frame_scratch {vm : Sbpf.VmState} {s s' : ArmState}
    (h : Arm64RegRel vm s)
    (h_err : r .ERR s' = .None)
    (h_pres : ∀ reg : Fin 11,
      r (.GPR (sbpfGpr reg.val)) s' = r (.GPR (sbpfGpr reg.val)) s) :
    Arm64RegRel vm s' := by
  refine ⟨h_err, h.2.1, fun reg => ?_⟩
  rw [h_pres reg, h.2.2 reg]

/-! ## 2. Additional Pure-Kernel `LNSym` Single-Step Execution Lemmas -/

section ExtraStepLemmas

private theorem bv_zero_ne_one1 : ¬ ((0#1 : BitVec 1) = 1) := by decide
private theorem bv_zero_ne_one1' : ¬ (0#1 = 1#1) := by decide
private theorem bv_one_ne_zero1 : ¬ ((1#1 : BitVec 1) = 0) := by decide
private theorem bv_one_ne_zero1' : ¬ (1#1 = 0#1) := by decide
private theorem bv_zero_ds32 : BitVec.zero (32 <<< (0#1).toNat) = 0#32 := rfl

theorem w_mem_eq (fld : StateField) (v : state_value fld) (s : ArmState) :
    (w fld v s).mem = s.mem := by
  cases fld <;> simp [w, write_base_gpr, write_base_sfp, write_base_pc, write_base_flag, write_base_error]

theorem shiftAmount32_toNat (v : BitVec 32) :
    (BitVec.ofInt 6 (v.toInt % (32 : Nat))).toNat = v.toNat % 32 := by
  rw [BitVec.toNat_ofInt]
  have htoInt : v.toInt % (32 : Int) = ((v.toNat % 32 : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    split
    · omega
    · have h232 : ((2 ^ 32 : Nat) : Int) = 32 * (2 ^ 27 : Int) := by decide
      omega
  have hlt : v.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  change ((v.toInt % (32 : Int)) % (2 ^ 6 : Int)).toNat = v.toNat % 32
  rw [htoInt]
  omega

private theorem shiftAmount32_toNat_ds (v : BitVec 32) :
    (BitVec.ofInt 6 (v.toInt % ((32 <<< (0#1).toNat : Nat) : Int))).toNat = v.toNat % 32 :=
  shiftAmount32_toNat v

private theorem read_gpr_ite64 (rn : BitVec 5) (s : ArmState) :
    read_gpr (if (1#1 : BitVec 1) = 1#1 then 64 else 32) rn s = r (.GPR rn) s := by
  show read_gpr 64 rn s = r (.GPR rn) s
  simp [read_gpr]

private theorem read_gpr_zr_ite64 (rn : BitVec 5) (s : ArmState) (h : rn ≠ 31#5) :
    read_gpr_zr (if (1#1 : BitVec 1) = 1#1 then 64 else 32) rn s = r (.GPR rn) s := by
  show read_gpr_zr 64 rn s = r (.GPR rn) s
  simp [read_gpr_zr, read_gpr, h]

private theorem write_gpr_zr_ite64 (rd : BitVec 5)
    (v : BitVec (if (1#1 : BitVec 1) = 1#1 then 64 else 32)) (s : ArmState) (h : rd ≠ 31#5) :
    write_gpr_zr (if (1#1 : BitVec 1) = 1#1 then 64 else 32) rd v s = w (.GPR rd) v s := by
  show write_gpr_zr 64 rd v s = w (.GPR rd) v s
  simp [write_gpr_zr, write_gpr, h]

private theorem read_gpr_ite32 (rn : BitVec 5) (s : ArmState) :
    read_gpr (if (0#1 : BitVec 1) = 1#1 then 64 else 32) rn s = BitVec.setWidth 32 (r (.GPR rn) s) := by
  show read_gpr 32 rn s = BitVec.setWidth 32 (r (.GPR rn) s)
  simp [read_gpr]

private theorem write_gpr_zr_ite32 (rd : BitVec 5)
    (v : BitVec (if (0#1 : BitVec 1) = 1#1 then 64 else 32)) (s : ArmState) (h : rd ≠ 31#5) :
    write_gpr_zr (if (0#1 : BitVec 1) = 1#1 then 64 else 32) rd v s =
      w (.GPR rd) (BitVec.setWidth 64 v) s := by
  show write_gpr_zr 32 rd v s = w (.GPR rd) (BitVec.setWidth 64 v) s
  simp [write_gpr_zr, write_gpr, h]

private theorem zeroExtend_ite64_imm12 (imm12 : BitVec 12) :
    BitVec.zeroExtend (if (1#1 : BitVec 1) = 1#1 then 64 else 32) (0#52 ++ imm12) =
      BitVec.zeroExtend 64 imm12 := by
  show BitVec.zeroExtend 64 (0#52 ++ imm12) = BitVec.zeroExtend 64 imm12
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_append,
             BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]

private theorem zeroExtend_ite64_not_imm12 (imm12 : BitVec 12) :
    BitVec.zeroExtend (if (1#1 : BitVec 1) = 1#1 then 64 else 32) (~~~(0#52 ++ imm12)) =
      ~~~(BitVec.zeroExtend 64 imm12) := by
  show BitVec.zeroExtend 64 (~~~(0#52 ++ imm12)) = ~~~(BitVec.zeroExtend 64 imm12)
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_append,
             BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
  have hlt : imm12.toNat < 2 ^ 12 := imm12.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem zeroExtend_ite32_imm12 (imm12 : BitVec 12) :
    BitVec.zeroExtend (if (0#1 : BitVec 1) = 1#1 then 64 else 32) (0#52 ++ imm12) =
      BitVec.zeroExtend 32 imm12 := by
  show BitVec.zeroExtend 32 (0#52 ++ imm12) = BitVec.zeroExtend 32 imm12
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_append,
             BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]

theorem stepi_encodeAddImm64 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (imm12 : BitVec 12)
    (h_rd : rd ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeAddImm64 rd rn imm12 0#1)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s + BitVec.zeroExtend 64 imm12) (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeAddImm64 rd rn imm12 0#1)]
  dsimp only [exec_inst, DPI.exec_add_sub_imm]
  simp only [bv_zero_ne_one1', h_rd, false_and, ↓reduceIte,
             read_gpr_ite64 rn s, zeroExtend_ite64_imm12 imm12,
             read_pc, write_pc, h_pc, write_gpr_zr_ite64 rd _ _ h_rd]
  change w (.GPR rd) (AddWithCarry (r (.GPR rn) s) (BitVec.zeroExtend 64 imm12) 0#1).fst
    (w .PC (addr + 4#64) s) = _
  rw [fst_AddWithCarry_eq_add]

/-- `ADR Xd, #imm21` (`op=0`, `PC_rel_addressing`: `Xd := PC + signExtend 64 imm21`). -/
def encodeAdr (rd : BitVec 5) (imm21 : BitVec 21) : BitVec 32 :=
  let immlo : BitVec 2 := BitVec.extractLsb' 0 2 imm21
  let immhi : BitVec 19 := BitVec.extractLsb' 2 19 imm21
  0x10000000#32 ||| (immlo.setWidth 32 <<< 29) ||| (immhi.setWidth 32 <<< 5) ||| rd.setWidth 32

theorem decode_encodeAdr (rd : BitVec 5) (imm21 : BitVec 21) :
    decode_raw_inst (encodeAdr rd imm21) =
      some (.DPI (.PC_rel_addressing {
        op := 0#1,
        immlo := BitVec.extractLsb' 0 2 imm21,
        immhi := BitVec.extractLsb' 2 19 imm21,
        Rd := rd
      })) := by
  unfold encodeAdr
  trjitt_lnsym_decode

private theorem adr_immhi_append_immlo (imm21 : BitVec 21) :
    BitVec.extractLsb' 2 19 imm21 ++ BitVec.extractLsb' 0 2 imm21 = imm21 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h2 : i < 2
  · simp [h2, hi]
  · have hsub : i - 2 < 19 := by omega
    have hadd : 2 + (i - 2) = i := by omega
    simp [h2, hsub, hadd, hi]

theorem stepi_encodeAdr (s : ArmState) (addr : BitVec 64)
    (rd : BitVec 5) (imm21 : BitVec 21)
    (h_rd : rd ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeAdr rd imm21)) :
    stepi s =
      w .PC (addr + 4#64) (w (.GPR rd) (addr + BitVec.signExtend 64 imm21) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeAdr rd imm21)]
  dsimp only [exec_inst, DPI.exec_pc_rel_addressing]
  simp only [↓reduceIte, adr_immhi_append_immlo, read_pc, write_pc, h_pc,
             write_gpr_zr, write_gpr, BitVec.setWidth_eq]
  simp [h_rd]

theorem stepi_encodeSubImm64 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (imm12 : BitVec 12)
    (h_rd : rd ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeSubImm64 rd rn imm12 0#1)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s - BitVec.zeroExtend 64 imm12) (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeSubImm64 rd rn imm12 0#1)]
  dsimp only [exec_inst, DPI.exec_add_sub_imm]
  simp only [bv_zero_ne_one1', h_rd, false_and, ↓reduceIte,
             read_gpr_ite64 rn s, zeroExtend_ite64_not_imm12 imm12,
             read_pc, write_pc, h_pc, write_gpr_zr_ite64 rd _ _ h_rd]
  change w (.GPR rd) (AddWithCarry (r (.GPR rn) s) (~~~(BitVec.zeroExtend 64 imm12)) 1#1).fst
    (w .PC (addr + 4#64) s) = _
  rw [fst_AddWithCarry_eq_sub_neg, BitVec.not_not]

private theorem zeroExtend_ite64_imm12_sh1 (imm12 : BitVec 12) :
    BitVec.zeroExtend (if (1#1 : BitVec 1) = 1#1 then 64 else 32) ((0#52 ++ imm12) <<< 12) =
      BitVec.zeroExtend 64 imm12 <<< 12 := by
  show BitVec.zeroExtend 64 ((0#52 ++ imm12) <<< 12) = BitVec.zeroExtend 64 imm12 <<< 12
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_append,
             BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
  have hlt : imm12.toNat < 2 ^ 12 := imm12.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem zeroExtend_ite64_not_imm12_sh1 (imm12 : BitVec 12) :
    BitVec.zeroExtend (if (1#1 : BitVec 1) = 1#1 then 64 else 32) (~~~((0#52 ++ imm12) <<< 12)) =
      ~~~(BitVec.zeroExtend 64 imm12 <<< 12) := by
  show BitVec.zeroExtend 64 (~~~((0#52 ++ imm12) <<< 12)) = ~~~(BitVec.zeroExtend 64 imm12 <<< 12)
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
  congr 1; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_append,
             BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
  have hlt : imm12.toNat < 2 ^ 12 := imm12.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

theorem stepi_encodeAddImm64_sh1 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (imm12 : BitVec 12)
    (h_rd : rd ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeAddImm64 rd rn imm12 1#1)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s + (BitVec.zeroExtend 64 imm12 <<< 12)) (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeAddImm64 rd rn imm12 1#1)]
  dsimp only [exec_inst, DPI.exec_add_sub_imm]
  simp only [bv_one_ne_zero1', bv_zero_ne_one1', h_rd, false_and, ↓reduceIte,
             read_gpr_ite64 rn s, zeroExtend_ite64_imm12_sh1 imm12,
             read_pc, write_pc, h_pc, write_gpr_zr_ite64 rd _ _ h_rd]
  change w (.GPR rd) (AddWithCarry (r (.GPR rn) s) (BitVec.zeroExtend 64 imm12 <<< 12) 0#1).fst
    (w .PC (addr + 4#64) s) = _
  rw [fst_AddWithCarry_eq_add]

theorem stepi_encodeSubImm64_sh1 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (imm12 : BitVec 12)
    (h_rd : rd ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeSubImm64 rd rn imm12 1#1)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s - (BitVec.zeroExtend 64 imm12 <<< 12)) (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeSubImm64 rd rn imm12 1#1)]
  dsimp only [exec_inst, DPI.exec_add_sub_imm]
  simp only [bv_one_ne_zero1', bv_zero_ne_one1', h_rd, false_and, ↓reduceIte,
             read_gpr_ite64 rn s, zeroExtend_ite64_not_imm12_sh1 imm12,
             read_pc, write_pc, h_pc, write_gpr_zr_ite64 rd _ _ h_rd]
  change w (.GPR rd) (AddWithCarry (r (.GPR rn) s) (~~~(BitVec.zeroExtend 64 imm12 <<< 12)) 1#1).fst
    (w .PC (addr + 4#64) s) = _
  rw [fst_AddWithCarry_eq_sub_neg, BitVec.not_not]

theorem stepi_encodeAddImm32 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (imm12 : BitVec 12)
    (h_rd : rd ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeAddImm32 rd rn imm12 0#1)) :
    stepi s =
      w (.GPR rd) (BitVec.setWidth 64 (BitVec.setWidth 32 (r (.GPR rn) s) + BitVec.zeroExtend 32 imm12))
        (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeAddImm32 rd rn imm12 0#1)]
  dsimp only [exec_inst, DPI.exec_add_sub_imm]
  simp only [bv_zero_ne_one1', h_rd, false_and, ↓reduceIte,
             read_gpr_ite32 rn s, zeroExtend_ite32_imm12 imm12,
             read_pc, write_pc, h_pc, write_gpr_zr_ite32 rd _ _ h_rd]
  change w (.GPR rd)
    (BitVec.setWidth 64 (AddWithCarry (BitVec.setWidth 32 (r (.GPR rn) s)) (BitVec.zeroExtend 32 imm12) 0#1).fst)
    (w .PC (addr + 4#64) s) = _
  rw [fst_AddWithCarry_eq_add]

theorem stepi_encodeMovz32 (s : ArmState) (addr : BitVec 64)
    (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2)
    (h_hw : hw.getLsbD 1 = false)
    (h_rd : rd ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeMovz32 rd imm16 hw)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rd) (BitVec.setWidth 64 (BitVec.partInstall (hw ++ 0b0000#4).toNat 16 imm16 0#32)) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeMovz32 rd imm16 hw)]
  dsimp only [exec_inst, DPI.exec_move_wide_imm]
  have h1 : ¬ (0b10#2 = 0b01#2) := by decide
  have h3 : ¬ (0b10#2 = 0b11#2) := by decide
  have h4 : ¬ (0b10#2 = 0b00#2) := by decide
  simp only [h1, h3, h4, h_hw, Bool.false_eq_true, and_false, ↓reduceIte, bv_zero_ds32,
             write_gpr_zr_ds32 rd _ s h_rd, write_pc, read_pc, r_pc_w_gpr, h_pc]
  rfl

theorem stepi_encodeAddReg32 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeAddReg32 rd rn rm)) :
    stepi s =
      w (.GPR rd)
        (BitVec.setWidth 64 (BitVec.setWidth 32 (r (.GPR rn) s) + BitVec.setWidth 32 (r (.GPR rm) s)))
        (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeAddReg32 rd rn rm 0#2 0#6)]
  dsimp only [exec_inst, DPR.exec_add_sub_shifted_reg, decode_shift, shift_reg]
  have h1 : ¬ (0#2 = 0b11#2) := by decide
  have hlsb : ¬ (lsb 0#6 5 = 1) := by decide
  simp only [h1, hlsb, bv_zero_ne_one1, bv_zero_ne_one1', and_false, false_and, ↓reduceIte,
             read_gpr_zr_ds32 rn s h_rn, read_gpr_zr_ds32 rm s h_rm,
             BitVec.toNat_ofNat, Nat.zero_mod, BitVec.shiftLeft_zero,
             write_pc, read_pc, h_pc, write_gpr_zr_ds32 rd _ _ h_rd]
  rw [show (0 : BitVec 1) = 0#1 from rfl, fst_AddWithCarry_eq_add]

theorem stepi_encodeSubReg32 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeSubReg32 rd rn rm)) :
    stepi s =
      w (.GPR rd)
        (BitVec.setWidth 64 (BitVec.setWidth 32 (r (.GPR rn) s) - BitVec.setWidth 32 (r (.GPR rm) s)))
        (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeSubReg32 rd rn rm 0#2 0#6)]
  dsimp only [exec_inst, DPR.exec_add_sub_shifted_reg, decode_shift, shift_reg]
  have h1 : ¬ (0#2 = 0b11#2) := by decide
  have hlsb : ¬ (lsb 0#6 5 = 1) := by decide
  simp only [h1, hlsb, bv_zero_ne_one1, bv_zero_ne_one1', and_false, false_and, ↓reduceIte,
             read_gpr_zr_ds32 rn s h_rn, read_gpr_zr_ds32 rm s h_rm,
             BitVec.toNat_ofNat, Nat.zero_mod, BitVec.shiftLeft_zero,
             write_pc, read_pc, h_pc, write_gpr_zr_ds32 rd _ _ h_rd]
  rw [show (1 : BitVec 1) = 1#1 from rfl, fst_AddWithCarry_eq_sub_neg, BitVec.not_not]

theorem stepi_encodeNegReg32 (s : ArmState) (addr : BitVec 64)
    (rd rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeNegReg32 rd rm)) :
    stepi s =
      w (.GPR rd) (BitVec.setWidth 64 (0#32 - BitVec.setWidth 32 (r (.GPR rm) s)))
        (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeSubReg32 rd 31#5 rm 0#2 0#6)]
  dsimp only [exec_inst, DPR.exec_add_sub_shifted_reg, decode_shift, shift_reg]
  have h1 : ¬ (0#2 = 0b11#2) := by decide
  have hlsb : ¬ (lsb 0#6 5 = 1) := by decide
  simp only [h1, hlsb, bv_zero_ne_one1, bv_zero_ne_one1', and_false, false_and, ↓reduceIte,
             read_gpr_zr_ds32_zr s, read_gpr_zr_ds32 rm s h_rm,
             BitVec.toNat_ofNat, Nat.zero_mod, BitVec.shiftLeft_zero,
             write_pc, read_pc, h_pc, write_gpr_zr_ds32 rd _ _ h_rd]
  rw [show (1 : BitVec 1) = 1#1 from rfl, fst_AddWithCarry_eq_sub_neg, BitVec.not_not]

theorem stepi_encodeMul32 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeMul32 rd rn rm)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rd)
          (BitVec.setWidth 64 (BitVec.setWidth 32 (r (.GPR rn) s) * BitVec.setWidth 32 (r (.GPR rm) s))) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeMadd32 rd rn rm 31#5)]
  dsimp only [exec_inst, DPR.exec_data_processing_three_source, DPR.exec_data_processing_madd]
  simp only [Bool.false_eq_true, ↓reduceIte,
             read_gpr_zr_ds32 rn s h_rn, read_gpr_zr_ds32 rm s h_rm, read_gpr_zr_ds32_zr s,
             BitVec.zero_add, write_gpr_zr_ds32 rd _ s h_rd,
             write_pc, read_pc, r_pc_w_gpr, h_pc]

theorem stepi_encodeAndReg32 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeAndReg32 rd rn rm)) :
    stepi s =
      w (.GPR rd)
        (BitVec.setWidth 64 (BitVec.setWidth 32 (r (.GPR rn) s) &&& BitVec.setWidth 32 (r (.GPR rm) s)))
        (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeAndReg32 rd rn rm 0#2 0#6)]
  dsimp only [exec_inst, DPR.exec_logical_shifted_reg, DPR.decode_op, DPR.exec_logical_shifted_reg_op,
              decode_shift, shift_reg]
  have h1 : ¬ ((0#6 : BitVec 6) &&& 32 ≠ 0) := by decide
  simp only [h1, and_false, ↓reduceIte,
             read_gpr_zr_ds32 rn s h_rn, read_gpr_zr_ds32 rm s h_rm,
             BitVec.toNat_ofNat, Nat.zero_mod, BitVec.shiftLeft_zero,
             write_pc, read_pc, h_pc, write_gpr_zr_ds32 rd _ _ h_rd]

theorem stepi_encodeOrrReg32 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeOrrReg32 rd rn rm)) :
    stepi s =
      w (.GPR rd)
        (BitVec.setWidth 64 (BitVec.setWidth 32 (r (.GPR rn) s) ||| BitVec.setWidth 32 (r (.GPR rm) s)))
        (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeOrrReg32 rd rn rm 0#2 0#6)]
  dsimp only [exec_inst, DPR.exec_logical_shifted_reg, DPR.decode_op, DPR.exec_logical_shifted_reg_op,
              decode_shift, shift_reg]
  have h1 : ¬ ((0#6 : BitVec 6) &&& 32 ≠ 0) := by decide
  simp only [h1, and_false, ↓reduceIte,
             read_gpr_zr_ds32 rn s h_rn, read_gpr_zr_ds32 rm s h_rm,
             BitVec.toNat_ofNat, Nat.zero_mod, BitVec.shiftLeft_zero,
             write_pc, read_pc, h_pc, write_gpr_zr_ds32 rd _ _ h_rd]

theorem stepi_encodeEorReg32 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeEorReg32 rd rn rm)) :
    stepi s =
      w (.GPR rd)
        (BitVec.setWidth 64 (BitVec.setWidth 32 (r (.GPR rn) s) ^^^ BitVec.setWidth 32 (r (.GPR rm) s)))
        (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeEorReg32 rd rn rm 0#2 0#6)]
  dsimp only [exec_inst, DPR.exec_logical_shifted_reg, DPR.decode_op, DPR.exec_logical_shifted_reg_op,
              decode_shift, shift_reg]
  have h1 : ¬ ((0#6 : BitVec 6) &&& 32 ≠ 0) := by decide
  simp only [h1, and_false, ↓reduceIte,
             read_gpr_zr_ds32 rn s h_rn, read_gpr_zr_ds32 rm s h_rm,
             BitVec.toNat_ofNat, Nat.zero_mod, BitVec.shiftLeft_zero,
             write_pc, read_pc, h_pc, write_gpr_zr_ds32 rd _ _ h_rd]

theorem stepi_encodeLslv32 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLslv32 rd rn rm)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rd)
          (BitVec.setWidth 64
            (BitVec.setWidth 32 (r (.GPR rn) s) <<< ((BitVec.setWidth 32 (r (.GPR rm) s)).toNat % 32))) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeLslv32 rd rn rm)]
  dsimp only [exec_inst, DPR.exec_data_processing_two_source, DPR.exec_data_processing_shift,
              decode_shift, shift_reg]
  have hsh : extractLsb' 0 2 0b001000#6 = 0b00#2 := by decide
  simp only [hsh, ↓reduceIte,
             read_gpr_zr_ds32 rn s h_rn, read_gpr_zr_ds32 rm s h_rm,
             shiftAmount32_toNat_ds, write_gpr_zr_ds32 rd _ s h_rd,
             write_pc, read_pc, r_pc_w_gpr, h_pc]

theorem stepi_encodeLsrv32 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLsrv32 rd rn rm)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rd)
          (BitVec.setWidth 64
            (BitVec.setWidth 32 (r (.GPR rn) s) >>> ((BitVec.setWidth 32 (r (.GPR rm) s)).toNat % 32))) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeLsrv32 rd rn rm)]
  dsimp only [exec_inst, DPR.exec_data_processing_two_source, DPR.exec_data_processing_shift,
              decode_shift, shift_reg]
  have hsh : extractLsb' 0 2 0b001001#6 = 0b01#2 := by decide
  simp only [hsh, ↓reduceIte,
             read_gpr_zr_ds32 rn s h_rn, read_gpr_zr_ds32 rm s h_rm,
             shiftAmount32_toNat_ds, write_gpr_zr_ds32 rd _ s h_rd,
             write_pc, read_pc, r_pc_w_gpr, h_pc]
  rfl

theorem stepi_encodeAsrv32 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeAsrv32 rd rn rm)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rd)
          (BitVec.setWidth 64
            (BitVec.sshiftRight (BitVec.setWidth 32 (r (.GPR rn) s))
              ((BitVec.setWidth 32 (r (.GPR rm) s)).toNat % 32))) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeAsrv32 rd rn rm)]
  dsimp only [exec_inst, DPR.exec_data_processing_two_source, DPR.exec_data_processing_shift,
              decode_shift, shift_reg]
  have hsh : extractLsb' 0 2 0b001010#6 = 0b10#2 := by decide
  simp only [hsh, ↓reduceIte,
             read_gpr_zr_ds32 rn s h_rn, read_gpr_zr_ds32 rm s h_rm,
             shiftAmount32_toNat_ds, write_gpr_zr_ds32 rd _ s h_rd,
             write_pc, read_pc, r_pc_w_gpr, h_pc]

theorem stepi_encodeCbnz64 (s : ArmState) (addr : BitVec 64)
    (rt : BitVec 5) (imm19 : BitVec 19)
    (h_rt : rt ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeCbnz64 rt imm19)) :
    stepi s =
      w .PC (if r (.GPR rt) s ≠ 0#64 then addr + BitVec.signExtend 64 (imm19 ++ 0b00#2)
             else addr + 4#64) s := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeCbnz64 rt imm19)]
  simp only [exec_inst, BR.exec_compare_branch, BR.Compare_branch_inst.condition_holds,
             BR.Compare_branch_inst.branch_taken_pc, trjitt_arm64_simp, h_rt, h_pc,
             BitVec.zero_eq, decide_eq_true_eq]
  by_cases hz : r (.GPR rt) s = 0#64
  · simp [hz, h_rt]
  · simp [hz, h_rt]

theorem stepi_encodeCbz32 (s : ArmState) (addr : BitVec 64)
    (rt : BitVec 5) (imm19 : BitVec 19)
    (h_rt : rt ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeCbz32 rt imm19)) :
    stepi s =
      w .PC (if BitVec.setWidth 32 (r (.GPR rt) s) = 0#32
             then addr + BitVec.signExtend 64 (imm19 ++ 0b00#2)
             else addr + 4#64) s := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeCbz32 rt imm19)]
  simp only [exec_inst, BR.exec_compare_branch, BR.Compare_branch_inst.condition_holds,
             BR.Compare_branch_inst.branch_taken_pc, trjitt_arm64_simp, h_rt, h_pc,
             BitVec.zero_eq, decide_eq_true_eq]
  split <;> rfl

theorem stepi_encodeCbnz32 (s : ArmState) (addr : BitVec 64)
    (rt : BitVec 5) (imm19 : BitVec 19)
    (h_rt : rt ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeCbnz32 rt imm19)) :
    stepi s =
      w .PC (if BitVec.setWidth 32 (r (.GPR rt) s) ≠ 0#32
             then addr + BitVec.signExtend 64 (imm19 ++ 0b00#2)
             else addr + 4#64) s := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeCbnz32 rt imm19)]
  simp only [exec_inst, BR.exec_compare_branch, BR.Compare_branch_inst.condition_holds,
             BR.Compare_branch_inst.branch_taken_pc, trjitt_arm64_simp, h_rt, h_pc,
             BitVec.zero_eq, decide_eq_true_eq]
  by_cases hz : BitVec.setWidth 32 (r (.GPR rt) s) = 0#32
  · simp [hz, h_rt]
  · simp [hz, h_rt]

private theorem decode_bit_masks_sxtw :
    decode_bit_masks 1#1 31#6 0#6 false (if (1#1 : BitVec 1) = 1#1 then 64 else 32) =
      some (0xFFFFFFFF#64, 0xFFFFFFFF#64) := by
  show decode_bit_masks 1#1 31#6 0#6 false 64 = some (0xFFFFFFFF#64, 0xFFFFFFFF#64)
  decide

private theorem decode_bit_masks_uxth :
    decode_bit_masks 1#1 15#6 0#6 false (if (1#1 : BitVec 1) = 1#1 then 64 else 32) =
      some (0xFFFF#64, 0xFFFF#64) := by
  show decode_bit_masks 1#1 15#6 0#6 false 64 = some (0xFFFF#64, 0xFFFF#64)
  decide

private theorem bv_zero_ite64 : BitVec.zero (if (1#1 : BitVec 1) = 1#1 then 64 else 32) = 0#64 := rfl

private theorem bv_ror_zero {n : Nat} (x : BitVec n) : BitVec.ror x 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.ror, BitVec.getLsbD_rotateRight, hi]

theorem stepi_encodeSxtw (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeSxtw rd rn)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rd) (BitVec.signExtend 64 (BitVec.setWidth 32 (r (.GPR rn) s))) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeSbfm64 rd rn 0#6 31#6)]
  dsimp only [exec_inst, DPI.exec_bitfield]
  have hnotill : ¬ ((1#1 = 1#1 ∧ 1#1 ≠ 1#1) ∨
      (1#1 = 0#1 ∧ (1#1 ≠ 0#1 ∨ lsb 0#6 5 ≠ 0#1 ∨ lsb 31#6 5 ≠ 0#1))) := by decide
  rw [ite_eq_right (fun hc => absurd hc (by decide)),
      ite_eq_right (fun hc => absurd hc hnotill)]
  simp only [↓reduceIte, decode_bit_masks_sxtw,
             read_gpr_zr_ite64 rn s h_rn, bv_zero_ite64,
             write_gpr_zr_ite64 rd _ s h_rd, write_pc, read_pc]
  change w .PC (r .PC (w (.GPR rd)
      (((BitVec.cast (show 1 * 64 = 64 by decide) (BitVec.replicate 64 (lsb (r (.GPR rn) s) 31)) : BitVec 64) &&& ~~~0xFFFFFFFF#64) |||
       (((0#64 &&& ~~~0xFFFFFFFF#64) ||| (BitVec.ror (r (.GPR rn) s) 0 &&& 0xFFFFFFFF#64)) &&& 0xFFFFFFFF#64)) s) + 4#64)
    (w (.GPR rd)
      (((BitVec.cast (show 1 * 64 = 64 by decide) (BitVec.replicate 64 (lsb (r (.GPR rn) s) 31)) : BitVec 64) &&& ~~~0xFFFFFFFF#64) |||
       (((0#64 &&& ~~~0xFFFFFFFF#64) ||| (BitVec.ror (r (.GPR rn) s) 0 &&& 0xFFFFFFFF#64)) &&& 0xFFFFFFFF#64)) s) = _
  rw [r_pc_w_gpr, h_pc, bv_ror_zero]
  congr 1; congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
             BitVec.getLsbD_cast, BitVec.getLsbD_replicate, BitVec.getLsbD_signExtend,
             BitVec.getLsbD_setWidth, BitVec.zero_eq, BitVec.getLsbD_zero,
             Bool.false_and, Bool.false_or, hi, decide_true, Bool.true_and]
  have hmask : (0xFFFFFFFF#64).getLsbD i = decide (i < 32) := by
    simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    rw [show (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  rw [hmask]
  by_cases hlt : i < 32
  · simp [hlt]
  · simp only [hlt, decide_false, Bool.not_false, Bool.and_true, Bool.and_false, Bool.or_false]
    have hlsb : (lsb (r (.GPR rn) s) 31).getLsbD (i % 1) = (r (.GPR rn) s).getLsbD 31 := by
      simp [lsb, BitVec.getLsbD_extractLsb', Nat.mod_one]
    have hmsb : (BitVec.setWidth 32 (r (.GPR rn) s)).msb = (r (.GPR rn) s).getLsbD 31 := by
      rw [BitVec.msb_eq_getLsbD_last]
      simp [BitVec.getLsbD_setWidth]
    simp [hlsb, hmsb]

theorem stepi_encodeUxth64 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeUxth64 rd rn)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rd) (r (.GPR rn) s &&& 0xFFFF#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeUbfm64 rd rn 0#6 15#6)]
  dsimp only [exec_inst, DPI.exec_bitfield]
  have hnotill : ¬ ((1#1 = 1#1 ∧ 1#1 ≠ 1#1) ∨
      (1#1 = 0#1 ∧ (1#1 ≠ 0#1 ∨ lsb 0#6 5 ≠ 0#1 ∨ lsb 15#6 5 ≠ 0#1))) := by decide
  rw [ite_eq_right (fun hc => absurd hc (by decide)),
      ite_eq_right (fun hc => absurd hc hnotill)]
  simp only [Bool.false_eq_true, ↓reduceIte, decode_bit_masks_uxth,
             read_gpr_zr_ite64 rn s h_rn, bv_zero_ite64,
             write_gpr_zr_ite64 rd _ s h_rd, write_pc, read_pc]
  change w .PC (r .PC (w (.GPR rd)
      ((0#64 &&& ~~~0xFFFF#64) |||
       (((0#64 &&& ~~~0xFFFF#64) ||| (BitVec.ror (r (.GPR rn) s) 0 &&& 0xFFFF#64)) &&& 0xFFFF#64)) s) + 4#64)
    (w (.GPR rd)
      ((0#64 &&& ~~~0xFFFF#64) |||
       (((0#64 &&& ~~~0xFFFF#64) ||| (BitVec.ror (r (.GPR rn) s) 0 &&& 0xFFFF#64)) &&& 0xFFFF#64)) s) = _
  rw [r_pc_w_gpr, h_pc, bv_ror_zero]
  congr 1; congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_or, BitVec.getLsbD_and]

theorem stepi_encodeRev16_32 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeRev16_32 rd rn)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rd)
          (BitVec.setWidth 64
            (rev_vector 32 16 8 (BitVec.setWidth 32 (r (.GPR rn) s))
              (by decide) (by decide) (by decide) (by decide) (by decide))) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeRev16_32 rd rn)]
  dsimp only [exec_inst, DPR.exec_data_processing_one_source, DPR.exec_data_processing_rev]
  have hnotill : ¬ (extractLsb' 0 2 0b000001#6 = 0b11#2 ∧ 0#1 = 0b0#1) := by decide
  rw [dite_eq_right (fun hc => absurd hc hnotill)]
  simp only [read_gpr_zr_ds32 rn s h_rn, write_gpr_zr_ds32 rd _ s h_rd,
             write_pc, read_pc, r_pc_w_gpr, h_pc]
  rfl

theorem stepi_encodeRev32 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeRev32 rd rn)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rd)
          (BitVec.setWidth 64
            (rev_vector 32 32 8 (BitVec.setWidth 32 (r (.GPR rn) s))
              (by decide) (by decide) (by decide) (by decide) (by decide))) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeRev32 rd rn)]
  dsimp only [exec_inst, DPR.exec_data_processing_one_source, DPR.exec_data_processing_rev]
  have hnotill : ¬ (extractLsb' 0 2 0b000010#6 = 0b11#2 ∧ 0#1 = 0b0#1) := by decide
  rw [dite_eq_right (fun hc => absurd hc hnotill)]
  simp only [read_gpr_zr_ds32 rn s h_rn, write_gpr_zr_ds32 rd _ s h_rd,
             write_pc, read_pc, r_pc_w_gpr, h_pc]
  rfl

theorem stepi_encodeRev64 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeRev64 rd rn)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rd)
          (rev_vector 64 64 8 (r (.GPR rn) s)
            (by decide) (by decide) (by decide) (by decide) (by decide)) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeRev64 rd rn)]
  dsimp only [exec_inst, DPR.exec_data_processing_one_source, DPR.exec_data_processing_rev]
  have hnotill : ¬ (extractLsb' 0 2 0b000011#6 = 0b11#2 ∧ 1#1 = 0b0#1) := by decide
  rw [dite_eq_right (fun hc => absurd hc hnotill)]
  simp only [read_gpr_zr_ds64 rn s h_rn, write_gpr_zr_ds64 rd _ s h_rd,
             write_pc, read_pc, r_pc_w_gpr, h_pc]
  rfl

theorem stepi_arm64_encodeUdiv32 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeUdiv32 rd rn rm)) :
    stepi_arm64 s =
      w .PC (addr + 4#64)
        (w (.GPR rd)
          (BitVec.setWidth 64
            (if BitVec.setWidth 32 (r (.GPR rm) s) = 0#32 then 0#32
             else BitVec.setWidth 32 (r (.GPR rn) s) / BitVec.setWidth 32 (r (.GPR rm) s))) s) := by
  rw [stepi_arm64_eq_of_fetch_decode s addr _ _ h_err h_pc h_fetch (decode_encodeUdiv32 rd rn rm)]
  dsimp only [exec_inst_arm64]
  simp only [_root_.and_self, ↓reduceIte,
             read_gpr_zr_ds32 rn s h_rn, read_gpr_zr_ds32 rm s h_rm, bv_zero_ds32,
             write_gpr_zr_ds32 rd _ s h_rd, write_pc, read_pc, r_pc_w_gpr, h_pc]

theorem stepi_arm64_encodeSdiv32 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeSdiv32 rd rn rm)) :
    stepi_arm64 s =
      w .PC (addr + 4#64)
        (w (.GPR rd)
          (BitVec.setWidth 64
            (if BitVec.setWidth 32 (r (.GPR rm) s) = 0#32 then 0#32
             else BitVec.sdiv (BitVec.setWidth 32 (r (.GPR rn) s)) (BitVec.setWidth 32 (r (.GPR rm) s)))) s) := by
  rw [stepi_arm64_eq_of_fetch_decode s addr _ _ h_err h_pc h_fetch (decode_encodeSdiv32 rd rn rm)]
  dsimp only [exec_inst_arm64]
  have hne : ¬ (0b000011#6 = 0b000010#6) := by decide
  simp only [hne, and_false, _root_.and_self, ↓reduceIte,
             read_gpr_zr_ds32 rn s h_rn, read_gpr_zr_ds32 rm s h_rm, bv_zero_ds32,
             write_gpr_zr_ds32 rd _ s h_rd, write_pc, read_pc, r_pc_w_gpr, h_pc]

theorem stepi_arm64_encodeMsub32 (s : ArmState) (addr : BitVec 64)
    (rd rn rm ra : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) (h_ra : ra ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeMsub32 rd rn rm ra)) :
    stepi_arm64 s =
      w .PC (addr + 4#64)
        (w (.GPR rd)
          (BitVec.setWidth 64
            (BitVec.setWidth 32 (r (.GPR ra) s) -
              BitVec.setWidth 32 (r (.GPR rn) s) * BitVec.setWidth 32 (r (.GPR rm) s))) s) := by
  rw [stepi_arm64_eq_of_fetch_decode s addr _ _ h_err h_pc h_fetch (decode_encodeMsub32 rd rn rm ra)]
  dsimp only [exec_inst_arm64]
  simp only [_root_.and_self, ↓reduceIte,
             read_gpr_zr_ds32 rn s h_rn, read_gpr_zr_ds32 rm s h_rm, read_gpr_zr_ds32 ra s h_ra,
             write_gpr_zr_ds32 rd _ s h_rd, write_pc, read_pc, r_pc_w_gpr, h_pc]

end ExtraStepLemmas

/-! ## 3. Single-Source Immediate Materializer (`emitMovImm64`) & Pure-`LNSym` Proof -/

/-- Adaptive 1..4-word 64-bit constant materializer (`MOVZ` + non-zero `MOVK` chunks).
Emits 1 instruction for any `imm < 65536`. -/
def emitMovImm64 (rd : BitVec 5) (imm : UInt64) : List (BitVec 32) :=
  let h0 : BitVec 16 := BitVec.ofNat 16 (imm.toNat % 65536)
  let h1 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 65536) % 65536)
  let h2 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 4294967296) % 65536)
  let h3 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 281474976710656) % 65536)
  let w0 := [encodeMovz64 rd h0 0#2]
  let w1 := if h1 = 0#16 then [] else [encodeMovk64 rd h1 1#2]
  let w2 := if h2 = 0#16 then [] else [encodeMovk64 rd h2 2#2]
  let w3 := if h3 = 0#16 then [] else [encodeMovk64 rd h3 3#2]
  w0 ++ w1 ++ w2 ++ w3

private theorem allOnes_16_getLsbD (k : Nat) :
    (BitVec.allOnes 16).getLsbD k = decide (k < 16) := by
  change (BitVec.ofNat 16 (2 ^ 16 - 1)).getLsbD k = decide (k < 16)
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  simp

private theorem partInstall_zero_eq_self {n : Nat} (pos : Nat) (x : BitVec n)
    (hclear : ∀ i, i < 16 → x.getLsbD (pos + i) = false) :
    BitVec.partInstall pos 16 0#16 x = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.partInstall, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
             BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero,
             Bool.and_false, Bool.or_false, hj, decide_true, Bool.true_and]
  by_cases h1 : j < pos
  · simp [h1]
  · by_cases h2 : j - pos < 16
    · have hjpos : pos + (j - pos) = j := by omega
      have hclr := hclear (j - pos) h2
      rw [hjpos] at hclr
      simp [h1, h2, hclr]
    · have hmask : (BitVec.allOnes 16).getLsbD (j - pos) = false := by
        rw [allOnes_16_getLsbD]; simp [h2]
      rw [hmask]
      simp [h1]

private theorem partInstall_4chunks_eq (imm : UInt64) :
    let h0 : BitVec 16 := BitVec.ofNat 16 (imm.toNat % 65536)
    let h1 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 65536) % 65536)
    let h2 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 4294967296) % 65536)
    let h3 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 281474976710656) % 65536)
    BitVec.partInstall 48 16 h3
      (BitVec.partInstall 32 16 h2
        (BitVec.partInstall 16 16 h1
          (BitVec.partInstall 0 16 h0 0#64))) =
    BitVec.ofNat 64 imm.toNat := by
  dsimp only
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hchunk : ∀ (k : Nat) (hk : k < 4) (off : Nat), off < 16 →
      (BitVec.ofNat 16 ((imm.toNat / 2 ^ (16 * k)) % 65536)).getLsbD off =
      (BitVec.ofNat 64 imm.toNat).getLsbD (16 * k + off) := by
    intro k hk off hoff
    simp only [BitVec.getLsbD_ofNat, hoff, decide_true, Bool.true_and,
               show 16 * k + off < 64 by omega]
    rw [show (65536 : Nat) = 2 ^ 16 from rfl, Nat.testBit_mod_two_pow]
    simp only [hoff, decide_true, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]
  have hpi : ∀ (pos : Nat) (val : BitVec 16) (acc : BitVec 64),
      (BitVec.partInstall pos 16 val acc).getLsbD j =
        if pos ≤ j ∧ j < pos + 16 then val.getLsbD (j - pos) else acc.getLsbD j := by
    intro pos val acc
    simp only [BitVec.partInstall, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
               BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
    by_cases hlo : j < pos
    · have hnot : ¬ (pos ≤ j ∧ j < pos + 16) := by omega
      simp [hlo, hnot]
    · by_cases hhi : j - pos < 16
      · have hin : pos ≤ j ∧ j < pos + 16 := by omega
        have hlt64 : j - pos < 64 := by omega
        have hall : (BitVec.allOnes 16).getLsbD (j - pos) = true := by
          rw [allOnes_16_getLsbD]; simp [hhi]
        simp only [hlo, hlt64, decide_true, decide_false, Bool.not_false, Bool.true_and, hall,
                   Bool.not_true, Bool.and_false, Bool.false_or, hin, _root_.and_self, ↓reduceIte]
      · have hnot : ¬ (pos ≤ j ∧ j < pos + 16) := by omega
        have hall : (BitVec.allOnes 16).getLsbD (j - pos) = false := by
          rw [allOnes_16_getLsbD]; simp [hhi]
        have hval : val.getLsbD (j - pos) = false := Trjitt.Tactics.bv_getLsbD_of_ge val (by omega)
        simp only [hlo, hall, hval, Bool.not_false, Bool.and_false, Bool.or_false,
                   Bool.and_true, hnot, ↓reduceIte]
  rw [hpi 48, hpi 32, hpi 16, hpi 0]
  by_cases c3 : 48 ≤ j ∧ j < 64
  · simp only [c3, _root_.and_self, ↓reduceIte]
    have h3 := hchunk 3 (by decide) (j - 48) (by omega)
    have heq : 16 * 3 + (j - 48) = j := by omega
    rw [heq] at h3
    simpa using h3
  · by_cases c2 : 32 ≤ j ∧ j < 48
    · simp only [c3, c2, _root_.and_self, ↓reduceIte]
      have h2 := hchunk 2 (by decide) (j - 32) (by omega)
      have heq : 16 * 2 + (j - 32) = j := by omega
      rw [heq] at h2
      simpa using h2
    · by_cases c1 : 16 ≤ j ∧ j < 32
      · simp only [c3, c2, c1, _root_.and_self, ↓reduceIte]
        have h1 := hchunk 1 (by decide) (j - 16) (by omega)
        have heq : 16 * 1 + (j - 16) = j := by omega
        rw [heq] at h1
        simpa using h1
      · have c0 : 0 ≤ j ∧ j < 16 := by omega
        simp only [c3, c2, c1, c0, _root_.and_self, ↓reduceIte]
        have h0 := hchunk 0 (by decide) j (by omega)
        simpa using h0

private theorem bv_addr_add_mul4 (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 (4 * a) + BitVec.ofNat 64 (4 * b) =
    base + BitVec.ofNat 64 (4 * (a + b)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mul_add, ← Nat.add_mod]

private theorem movk_opt_step (rd : BitVec 5) (h : BitVec 16) (hw : BitVec 2)
    (s : ArmState) (base : BitVec 64)
    (h_rd : rd ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = base)
    (hclear : ∀ i, i < 16 → (r (.GPR rd) s).getLsbD ((hw ++ 0b0000#4).toNat + i) = false)
    (h_prog : ProgramLoadedAt s base (if h = 0#16 then [] else [encodeMovk64 rd h hw])) :
    let w := if h = 0#16 then [] else [encodeMovk64 rd h hw]
    let s' := _root_.run w.length s
    r .ERR s' = .None ∧
    r .PC s' = base + BitVec.ofNat 64 (4 * w.length) ∧
    r (.GPR rd) s' = BitVec.partInstall (hw ++ 0b0000#4).toNat 16 h (r (.GPR rd) s) ∧
    (∀ r' : BitVec 5, r' ≠ rd → r (.GPR r') s' = r (.GPR r') s) ∧
    s'.program = s.program ∧
    s'.mem = s.mem := by
  by_cases hz : h = 0#16
  · subst hz
    dsimp only
    simp only [↓reduceIte, List.length_nil, Nat.mul_zero, run_opener_zero, BitVec.add_zero]
    exact ⟨h_err, h_pc, (partInstall_zero_eq_self _ _ hclear).symm, fun _ _ => trivial, trivial, trivial⟩
  · dsimp only
    simp only [hz, ↓reduceIte] at h_prog ⊢
    have hfetch : fetch_inst base s = some (encodeMovk64 rd h hw) := h_prog.fetch_zero
    have hstep := stepi_encodeMovk64 s base rd h hw h_rd h_err h_pc hfetch
    dsimp only [List.length_singleton]
    rw [run_opener_general, run_opener_zero, hstep]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [r_of_w_different (by decide), r_of_w_different (fun hc => StateField.noConfusion hc), h_err]
    · rw [r_of_w_same]
    · rw [r_of_w_different (fun hc => StateField.noConfusion hc), r_of_w_same]
    · intro r' hne
      rw [r_of_w_different (fun hc => StateField.noConfusion hc),
          r_of_w_different (fun hc => hne (StateField.GPR.inj hc))]
    · simp [w_program]
    · rw [w_mem_eq, w_mem_eq]

private theorem partInstall_upper_clear (pos hi : Nat) (val : BitVec 16) (acc : BitVec 64)
    (hdisj : pos + 16 ≤ hi)
    (hacc : ∀ i, i < 16 → acc.getLsbD (hi + i) = false) :
    ∀ i, i < 16 → (BitVec.partInstall pos 16 val acc).getLsbD (hi + i) = false := by
  intro i hi_lt
  simp only [BitVec.partInstall, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
             BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  have hge1 : ¬ (hi + i < pos) := by omega
  have hge2 : 16 ≤ hi + i - pos := by omega
  have hval : val.getLsbD (hi + i - pos) = false := Trjitt.Tactics.bv_getLsbD_of_ge val hge2
  simp [hge1, hval, hacc i hi_lt]

/-- **Universal (`∀ rd imm`) Immediate Materialization Theorem Over Unmodified `LNSym` `run`:**
Executing `emitMovImm64 rd imm` (1..4 instructions) under unmodified `Arm.run` sets `rd = imm`,
advances `PC` by `4 * words.length`, and leaves all other GPRs, `program`, and `mem` untouched. -/
theorem emitMovImm64_pure_lnsym_sound
    (rd : BitVec 5) (imm : UInt64) (s : ArmState) (base : BitVec 64)
    (h_rd : rd ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = base)
    (h_prog : ProgramLoadedAt s base (emitMovImm64 rd imm)) :
    let words := emitMovImm64 rd imm
    let s' := _root_.run words.length s
    r .ERR s' = .None ∧
    r .PC s' = base + BitVec.ofNat 64 (4 * words.length) ∧
    r (.GPR rd) s' = BitVec.ofNat 64 imm.toNat ∧
    (∀ r' : BitVec 5, r' ≠ rd → r (.GPR r') s' = r (.GPR r') s) ∧
    s'.program = s.program ∧
    s'.mem = s.mem := by
  unfold emitMovImm64 at h_prog ⊢
  dsimp only at h_prog ⊢
  let h0 : BitVec 16 := BitVec.ofNat 16 (imm.toNat % 65536)
  let h1 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 65536) % 65536)
  let h2 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 4294967296) % 65536)
  let h3 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 281474976710656) % 65536)
  let w0 : List (BitVec 32) := [encodeMovz64 rd h0 0#2]
  let w1 : List (BitVec 32) := if h1 = 0#16 then [] else [encodeMovk64 rd h1 1#2]
  let w2 : List (BitVec 32) := if h2 = 0#16 then [] else [encodeMovk64 rd h2 2#2]
  let w3 : List (BitVec 32) := if h3 = 0#16 then [] else [encodeMovk64 rd h3 3#2]
  have hp0 : ProgramLoadedAt s base w0 := h_prog.append_left.append_left.append_left
  have hp1 : ProgramLoadedAt s (base + BitVec.ofNat 64 (4 * w0.length)) w1 :=
    h_prog.append_left.append_left.append_right
  have hp2 : ProgramLoadedAt s (base + BitVec.ofNat 64 (4 * (w0 ++ w1).length)) w2 :=
    h_prog.append_left.append_right
  have hp3 : ProgramLoadedAt s (base + BitVec.ofNat 64 (4 * (w0 ++ w1 ++ w2).length)) w3 :=
    h_prog.append_right
  -- Step 0: MOVZ rd, h0, #0
  have hstep0 : stepi s =
      w .PC (base + 4#64) (w (.GPR rd) (BitVec.partInstall 0 16 h0 0#64) s) := by
    have h := stepi_encodeMovz64 s base rd h0 0#2 h_rd h_err h_pc hp0.fetch_zero
    simpa [BitVec.zero_eq] using h
  let s1 := _root_.run w0.length s
  have hs1_eq : s1 = w .PC (base + 4#64) (w (.GPR rd) (BitVec.partInstall 0 16 h0 0#64) s) := by
    change _root_.run 1 s = _
    rw [run_opener_general, run_opener_zero, hstep0]
  have hs1_err : r .ERR s1 = .None := by
    rw [hs1_eq, r_of_w_different (by decide), r_of_w_different (fun hc => StateField.noConfusion hc), h_err]
  have hs1_pc : r .PC s1 = base + BitVec.ofNat 64 (4 * w0.length) := by
    rw [hs1_eq, r_of_w_same]; rfl
  have hs1_rd : r (.GPR rd) s1 = BitVec.partInstall 0 16 h0 0#64 := by
    rw [hs1_eq, r_of_w_different (fun hc => StateField.noConfusion hc), r_of_w_same]
  have hs1_oth : ∀ r', r' ≠ rd → r (.GPR r') s1 = r (.GPR r') s := fun r' hne => by
    rw [hs1_eq, r_of_w_different (fun hc => StateField.noConfusion hc),
        r_of_w_different (fun hc => hne (StateField.GPR.inj hc))]
  have hs1_prog : s1.program = s.program := by rw [hs1_eq]; simp [w_program]
  have hs1_mem : s1.mem = s.mem := by rw [hs1_eq, w_mem_eq, w_mem_eq]
  -- Step 1: optional MOVK rd, h1, #1
  have hclr1 : ∀ i, i < 16 → (r (.GPR rd) s1).getLsbD ((1#2 ++ 0b0000#4).toNat + i) = false := by
    rw [hs1_rd]
    exact partInstall_upper_clear 0 16 h0 0#64 (by decide) (fun _ _ => by simp)
  have hm1 := movk_opt_step rd h1 1#2 s1 (base + BitVec.ofNat 64 (4 * w0.length))
    h_rd hs1_err hs1_pc hclr1 (hp1.of_program_eq hs1_prog)
  let s2 := _root_.run w1.length s1
  have hs2_pc : r .PC s2 = base + BitVec.ofNat 64 (4 * (w0 ++ w1).length) := by
    rw [hm1.2.1, bv_addr_add_mul4, List.length_append]
  have hs2_rd : r (.GPR rd) s2 = BitVec.partInstall 16 16 h1 (BitVec.partInstall 0 16 h0 0#64) := by
    have := hm1.2.2.1; rw [hs1_rd] at this; exact this
  have hs2_prog : s2.program = s.program := hm1.2.2.2.2.1.trans hs1_prog
  -- Step 2: optional MOVK rd, h2, #2
  have hclr2 : ∀ i, i < 16 → (r (.GPR rd) s2).getLsbD ((2#2 ++ 0b0000#4).toNat + i) = false := by
    rw [hs2_rd]
    exact partInstall_upper_clear 16 32 h1 _ (by decide)
      (partInstall_upper_clear 0 32 h0 0#64 (by decide) (fun _ _ => by simp))
  have hm2 := movk_opt_step rd h2 2#2 s2 (base + BitVec.ofNat 64 (4 * (w0 ++ w1).length))
    h_rd hm1.1 hs2_pc hclr2 (hp2.of_program_eq hs2_prog)
  let s3 := _root_.run w2.length s2
  have hs3_pc : r .PC s3 = base + BitVec.ofNat 64 (4 * (w0 ++ w1 ++ w2).length) := by
    rw [hm2.2.1, bv_addr_add_mul4]; simp only [List.length_append]; rfl
  have hs3_rd : r (.GPR rd) s3 =
      BitVec.partInstall 32 16 h2 (BitVec.partInstall 16 16 h1 (BitVec.partInstall 0 16 h0 0#64)) := by
    have := hm2.2.2.1; rw [hs2_rd] at this; exact this
  have hs3_prog : s3.program = s.program := hm2.2.2.2.2.1.trans hs2_prog
  -- Step 3: optional MOVK rd, h3, #3
  have hclr3 : ∀ i, i < 16 → (r (.GPR rd) s3).getLsbD ((3#2 ++ 0b0000#4).toNat + i) = false := by
    rw [hs3_rd]
    exact partInstall_upper_clear 32 48 h2 _ (by decide)
      (partInstall_upper_clear 16 48 h1 _ (by decide)
        (partInstall_upper_clear 0 48 h0 0#64 (by decide) (fun _ _ => by simp)))
  have hm3 := movk_opt_step rd h3 3#2 s3 (base + BitVec.ofNat 64 (4 * (w0 ++ w1 ++ w2).length))
    h_rd hm2.1 hs3_pc hclr3 (hp3.of_program_eq hs3_prog)
  have hrun_eq : _root_.run (w0 ++ w1 ++ w2 ++ w3).length s = _root_.run w3.length s3 := by
    simp only [List.length_append, run_plus]; rfl
  change r .ERR (_root_.run (w0 ++ w1 ++ w2 ++ w3).length s) = .None ∧
         r .PC (_root_.run (w0 ++ w1 ++ w2 ++ w3).length s) =
           base + BitVec.ofNat 64 (4 * (w0 ++ w1 ++ w2 ++ w3).length) ∧
         r (.GPR rd) (_root_.run (w0 ++ w1 ++ w2 ++ w3).length s) = BitVec.ofNat 64 imm.toNat ∧
         (∀ r', r' ≠ rd → r (.GPR r') (_root_.run (w0 ++ w1 ++ w2 ++ w3).length s) = r (.GPR r') s) ∧
         (_root_.run (w0 ++ w1 ++ w2 ++ w3).length s).program = s.program ∧
         (_root_.run (w0 ++ w1 ++ w2 ++ w3).length s).mem = s.mem
  rw [hrun_eq]
  refine ⟨hm3.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm3.2.1, bv_addr_add_mul4]; simp only [List.length_append]; rfl
  · have hfinal := hm3.2.2.1
    rw [hs3_rd] at hfinal
    exact hfinal.trans (partInstall_4chunks_eq imm)
  · intro r' hne
    rw [hm3.2.2.2.1 r' hne, hm2.2.2.2.1 r' hne, hm1.2.2.2.1 r' hne, hs1_oth r' hne]
  · exact hm3.2.2.2.2.1.trans hs3_prog
  · exact hm3.2.2.2.2.2.trans (hm2.2.2.2.2.2.trans (hm1.2.2.2.2.2.trans hs1_mem))


/-! ## 1. Pure-Kernel State-Preservation & Bit-Arithmetic Helpers (Zero `bv_decide`) -/

private theorem r_flag_n_write_pstate (ps : PState) (s : ArmState) :
    r (.FLAG .N) (write_pstate ps s) = ps.n := by
  simp [write_pstate, r_of_w_same, r_of_w_different]

private theorem r_flag_z_write_pstate (ps : PState) (s : ArmState) :
    r (.FLAG .Z) (write_pstate ps s) = ps.z := by
  simp [write_pstate, r_of_w_same, r_of_w_different]

private theorem r_flag_c_write_pstate (ps : PState) (s : ArmState) :
    r (.FLAG .C) (write_pstate ps s) = ps.c := by
  simp [write_pstate, r_of_w_same, r_of_w_different]

private theorem r_flag_v_write_pstate (ps : PState) (s : ArmState) :
    r (.FLAG .V) (write_pstate ps s) = ps.v := by
  simp [write_pstate, r_of_w_same]

private theorem r_gpr_write_pstate (reg : BitVec 5) (ps : PState) (s : ArmState) :
    r (.GPR reg) (write_pstate ps s) = r (.GPR reg) s := by
  simp [write_pstate, r_of_w_different]

private theorem r_pc_write_pstate (ps : PState) (s : ArmState) :
    r .PC (write_pstate ps s) = r .PC s := by
  simp [write_pstate, r_of_w_different]

private theorem r_err_write_pstate (ps : PState) (s : ArmState) :
    r .ERR (write_pstate ps s) = r .ERR s := by
  simp [write_pstate, r_of_w_different]

private theorem fetch_inst_write_pstate (addr : BitVec 64) (ps : PState) (s : ArmState) :
    fetch_inst addr (write_pstate ps s) = fetch_inst addr s := by
  simp [write_pstate, fetch_inst_of_w]

private theorem mem_w_state (fld : StateField) (val : state_value fld) (s : ArmState) :
    (w fld val s).mem = s.mem := by
  cases fld <;> simp [w, write_base_gpr, write_base_sfp, write_base_pc, write_base_flag, write_base_error]

private theorem mem_write_pstate (ps : PState) (s : ArmState) :
    (write_pstate ps s).mem = s.mem := by
  simp [write_pstate, mem_w_state]

private theorem r_gpr_w_pc (reg : BitVec 5) (pcVal : BitVec 64) (s : ArmState) :
    r (.GPR reg) (w .PC pcVal s) = r (.GPR reg) s :=
  r_of_w_different (fun h => StateField.noConfusion h)

private theorem r_err_w_pc (pcVal : BitVec 64) (s : ArmState) :
    r .ERR (w .PC pcVal s) = r .ERR s :=
  r_of_w_different (by decide)

private theorem r_pc_w_pc (pcVal : BitVec 64) (s : ArmState) :
    r .PC (w .PC pcVal s) = pcVal :=
  r_of_w_same

private theorem r_gpr_w_gpr_same (reg : BitVec 5) (val : BitVec 64) (s : ArmState) :
    r (.GPR reg) (w (.GPR reg) val s) = val :=
  r_of_w_same

private theorem r_gpr_w_gpr_ne {reg1 reg2 : BitVec 5} (hne : reg1 ≠ reg2)
    (val : BitVec 64) (s : ArmState) :
    r (.GPR reg1) (w (.GPR reg2) val s) = r (.GPR reg1) s :=
  r_of_w_different (fun h => hne (StateField.GPR.inj h))

private theorem r_pc_w_gpr_any (reg : BitVec 5) (val : BitVec 64) (s : ArmState) :
    r .PC (w (.GPR reg) val s) = r .PC s :=
  r_of_w_different (fun h => StateField.noConfusion h)

private theorem r_err_w_gpr_any (reg : BitVec 5) (val : BitVec 64) (s : ArmState) :
    r .ERR (w (.GPR reg) val s) = r .ERR s :=
  r_of_w_different (fun h => StateField.noConfusion h)

private theorem int64_ofUInt64_ofBitVec_toInt (x : BitVec 64) :
    (Int64.ofUInt64 (UInt64.ofBitVec x)).toInt = x.toInt := rfl

private theorem uint64_ofNat_mod64_toNat (n : Nat) (hn : n < 64) :
    ((UInt64.ofNat n).toBitVec % (64 : BitVec 64)).toNat = n := by
  rw [BitVec.toNat_umod]
  change (n % 2 ^ 64) % 64 = n
  omega

private theorem pow2_mask_uint64_toBitVec (width : Nat) (_hw1 : 1 ≤ width) (hw2 : width < 64) :
    (((1 : UInt64) <<< UInt64.ofNat width) - 1).toBitVec = BitVec.ofNat 64 (2 ^ width - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hpow_lt : 2 ^ width < 2 ^ 64 := Nat.pow_lt_pow_right (by omega : 1 < 2) hw2
  have hpow_pos : 1 ≤ 2 ^ width := Nat.one_le_two_pow
  have hsh : ((UInt64.ofNat width).toBitVec % (64 : BitVec 64)).toNat = width :=
    uint64_ofNat_mod64_toNat width hw2
  have h1 : (((1 : UInt64) <<< UInt64.ofNat width).toBitVec).toNat = 2 ^ width := by
    rw [UInt64.toBitVec_shiftLeft]
    change (UInt64.toBitVec 1 <<< ((UInt64.ofNat width).toBitVec % (64 : BitVec 64)).toNat).toNat = 2 ^ width
    rw [BitVec.toNat_shiftLeft, hsh]
    change (1 <<< width) % 2 ^ 64 = 2 ^ width
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt hpow_lt
  rw [UInt64.toBitVec_sub, BitVec.toNat_sub, h1]
  change (2 ^ 64 - 1 + 2 ^ width) % 2 ^ 64 = (2 ^ width - 1) % 2 ^ 64
  have hrew : 2 ^ 64 - 1 + 2 ^ width = 2 ^ 64 + (2 ^ width - 1) := by omega
  rw [hrew, Nat.add_mod_left]

/-! ## 2. Universal ARMv8-A `LNSym` Bridge Theorems for All 5 Kops Hardware Idioms -/

/-! ### 2.1 Idiom 1: 64-Bit & 32-Bit Rotate (`rot64` / `rot32` -> 1-Instruction `ORR ... ROR`) -/

/-- **Idiom 1a (`stepi_superRot64_sound`):**
    Single-instruction `ORR Xd, XZR, Xm, ROR #(64 - k)` over unmodified `leanprover/LNSym`
    `stepi` computes exact `SuperInsn.evalRotl64` for ALL states, ALL registers (`≠ 31`),
    and ALL rotate amounts `1 ≤ k < 64` (collapsing 4–5 sBPF slots into 1 native instruction). -/
theorem stepi_superRot64_sound (s : ArmState) (addr : BitVec 64)
    (rd rm : BitVec 5) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 64)
    (h_rd : rd ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeRorImm64 rd rm (BitVec.ofNat 6 (64 - k)))) :
    stepi s =
      w (.GPR rd) (evalRotl64 (UInt64.ofBitVec (r (.GPR rm) s)) k).toBitVec
        (w .PC (addr + 4#64) s) := by
  rw [stepi_encodeRorImm64 s addr rd rm (BitVec.ofNat 6 (64 - k)) h_rd h_rm h_err h_pc h_fetch]
  have hsh : (BitVec.ofNat 6 (64 - k)).toNat = 64 - k := by simp; omega
  rw [hsh, rotl64_eq_rotateRight (UInt64.ofBitVec (r (.GPR rm) s)) k hk1 hk2,
      UInt64.toBitVec_ofBitVec]

/-- **Idiom 1b (`stepi_superRot32_sound`):**
    Single-instruction `ORR Wd, WZR, Wm, ROR #(32 - k)` over unmodified `leanprover/LNSym`
    `stepi` computes exact zero-extended `SuperInsn.evalRotl32` for ALL states, ALL registers
    (`≠ 31`), and ALL rotate amounts `1 ≤ k < 32` (collapsing 4–5 sBPF slots into 1 native instruction). -/
theorem stepi_superRot32_sound (s : ArmState) (addr : BitVec 64)
    (rd rm : BitVec 5) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 32)
    (h_rd : rd ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeRorImm32 rd rm (BitVec.ofNat 5 (32 - k)))) :
    stepi s =
      w (.GPR rd) (evalRotl32 (UInt64.ofBitVec (r (.GPR rm) s)) k).toBitVec
        (w .PC (addr + 4#64) s) := by
  rw [stepi_encodeRorImm32 s addr rd rm (BitVec.ofNat 5 (32 - k)) h_rd h_rm h_err h_pc h_fetch]
  have hsh : (BitVec.ofNat 5 (32 - k)).toNat = 32 - k := by simp; omega
  rw [hsh, rotl32_eq_rotateRight (UInt64.ofBitVec (r (.GPR rm) s)) k hk1 hk2,
      UInt64.toBitVec_ofBitVec]

/-! ### 2.2 Idiom 2: Branchless Conditional Select (`csel64` -> `CMP/TST + CSEL` Over `LNSym` `run 2`) -/

/-- Map every sBPF `JmpCond` to its exact ARMv8-A `CSEL` 4-bit condition code
    (`CMP Xn, Xm` for all 10 comparison conditions; `TST Xn, Xm` with `Cond.ne` for `.set`). -/
@[inline] def jmpCondToArmCond : JmpCond → BitVec 4
  | .eq  => Cond.eq
  | .ne  => Cond.ne
  | .gt  => Cond.hi
  | .ge  => Cond.cs
  | .lt  => Cond.cc
  | .le  => Cond.ls
  | .sgt => Cond.gt
  | .sge => Cond.ge
  | .slt => Cond.lt
  | .sle => Cond.le
  | .set => Cond.ne

/-- Unmodified `LNSym.stepi` execution of `TST Xn, Xm` (`ANDS XZR, Xn, Xm`, `rn, rm ≠ 31#5`). -/
theorem stepi_encodeTstReg64 (s : ArmState) (addr : BitVec 64)
    (rn rm : BitVec 5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeTstReg64 rn rm)) :
    stepi s =
      write_pstate (DPR.logical_shifted_reg_update_pstate (r (.GPR rn) s &&& r (.GPR rm) s))
        (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch
      (decode_encodeAndsReg64 31#5 rn rm 0#2 0#6)]
  dsimp only [exec_inst, DPR.exec_logical_shifted_reg, DPR.decode_op,
              DPR.exec_logical_shifted_reg_op, decode_shift, shift_reg]
  have hsf : ¬ ((1#1 : BitVec 1) = 0#1) := by decide
  have hrn : read_gpr_zr (32 <<< (1#1 : BitVec 1).toNat) rn s = r (.GPR rn) s := by
    show read_gpr_zr 64 rn s = r (.GPR rn) s
    simp [read_gpr_zr, read_gpr, h_rn]
  have hrm : read_gpr_zr (32 <<< (1#1 : BitVec 1).toNat) rm s = r (.GPR rm) s := by
    show read_gpr_zr 64 rm s = r (.GPR rm) s
    simp [read_gpr_zr, read_gpr, h_rm]
  have hzr : ∀ (v : BitVec (32 <<< (1#1 : BitVec 1).toNat)) (st : ArmState),
      write_gpr_zr (32 <<< (1#1 : BitVec 1).toNat) 31#5 v st = st := by
    intro v st; simp [write_gpr_zr]
  simp only [hsf, false_and, ↓reduceIte, hrn, hrm, BitVec.toNat_ofNat, Nat.zero_mod,
             BitVec.shiftLeft_zero, write_pc, read_pc, h_pc, hzr]

/-- Pure-kernel NZCV condition bridge for ALL 10 non-`.set` sBPF `JmpCond`s after `CMP Xn, Xm`. -/
theorem conditionHolds_cmp_eq_evalJcc64 (cond : JmpCond) (hnotset : cond ≠ .set)
    (x y : BitVec 64) (s : ArmState) :
    ConditionHolds (jmpCondToArmCond cond)
      (write_pstate (AddWithCarry x (~~~y) 1#1).snd s) =
      evalJcc64 cond (UInt64.ofBitVec x) (UInt64.ofBitVec y) := by
  let ps := (AddWithCarry x (~~~y) 1#1).snd
  cases cond with
  | set => exact absurd rfl hnotset
  | eq =>
    have h1 : extractLsb' 1 3 Cond.eq = 0b000#3 := by decide
    have h2 : ¬ (lsb Cond.eq 0 = 1#1) := by decide
    simp only [jmpCondToArmCond, ConditionHolds, read_flag, r_flag_z_write_pstate,
               h1, h2, false_and, ↓reduceIte, evalJcc64]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, beq_iff_eq, addWithCarry_sub_z_iff]
    constructor
    · intro hxy; rw [hxy]
    · intro hxy; exact congrArg UInt64.toBitVec hxy
  | ne =>
    have h1 : extractLsb' 1 3 Cond.ne = 0b000#3 := by decide
    have h23 : lsb Cond.ne 0 = 1#1 ∧ Cond.ne ≠ 0b1111#4 := by decide
    simp only [jmpCondToArmCond, ConditionHolds, read_flag, r_flag_z_write_pstate,
               h1, h23, true_and, ne_eq, not_false_eq_true, ↓reduceIte, evalJcc64]
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne, addWithCarry_sub_z_iff]
    constructor
    · intro hne heq; exact hne (congrArg UInt64.toBitVec heq)
    · intro hne heq; exact hne (by rw [heq])
  | gt =>
    have h1 : extractLsb' 1 3 Cond.hi = 0b100#3 := by decide
    have h2 : ¬ (lsb Cond.hi 0 = 1#1) := by decide
    simp only [jmpCondToArmCond, ConditionHolds, read_flag,
               r_flag_z_write_pstate, r_flag_c_write_pstate,
               h1, h2, false_and, ↓reduceIte, evalJcc64]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, addWithCarry_sub_hi_iff, BitVec.ult]
    change y.toNat < x.toNat ↔ y.toNat < x.toNat
    rfl
  | ge =>
    have h1 : extractLsb' 1 3 Cond.cs = 0b001#3 := by decide
    have h2 : ¬ (lsb Cond.cs 0 = 1#1) := by decide
    simp only [jmpCondToArmCond, ConditionHolds, read_flag, r_flag_c_write_pstate,
               h1, h2, false_and, ↓reduceIte, evalJcc64]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, addWithCarry_sub_c_iff, BitVec.le_def]
    change y.toNat ≤ x.toNat ↔ y.toNat ≤ x.toNat
    rfl
  | lt =>
    have h1 : extractLsb' 1 3 Cond.cc = 0b001#3 := by decide
    have h23 : lsb Cond.cc 0 = 1#1 ∧ Cond.cc ≠ 0b1111#4 := by decide
    simp only [jmpCondToArmCond, ConditionHolds, read_flag, r_flag_c_write_pstate,
               h1, h23, true_and, ne_eq, not_false_eq_true, ↓reduceIte, evalJcc64]
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
               addWithCarry_sub_c_iff, BitVec.le_def]
    change ¬ (y.toNat ≤ x.toNat) ↔ x.toNat < y.toNat
    omega
  | le =>
    have h1 : extractLsb' 1 3 Cond.ls = 0b100#3 := by decide
    have h23 : lsb Cond.ls 0 = 1#1 ∧ Cond.ls ≠ 0b1111#4 := by decide
    simp only [jmpCondToArmCond, ConditionHolds, read_flag,
               r_flag_z_write_pstate, r_flag_c_write_pstate,
               h1, h23, true_and, ne_eq, not_false_eq_true, ↓reduceIte, evalJcc64]
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, addWithCarry_sub_hi_iff, BitVec.ult,
               decide_eq_true_eq]
    change ¬ (y.toNat < x.toNat) ↔ x.toNat ≤ y.toNat
    omega
  | sgt =>
    have h1 : extractLsb' 1 3 Cond.gt = 0b110#3 := by decide
    have h2 : ¬ (lsb Cond.gt 0 = 1#1) := by decide
    simp only [jmpCondToArmCond, ConditionHolds, read_flag, r_flag_n_write_pstate,
               r_flag_z_write_pstate, r_flag_v_write_pstate,
               h1, h2, false_and, ↓reduceIte, evalJcc64_sgt_toInt, int64_ofUInt64_ofBitVec_toInt]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, addWithCarry_sub_gt_iff (by omega : 1 ≤ 64), BitVec.slt]
  | sge =>
    have h1 : extractLsb' 1 3 Cond.ge = 0b101#3 := by decide
    have h2 : ¬ (lsb Cond.ge 0 = 1#1) := by decide
    simp only [jmpCondToArmCond, ConditionHolds, read_flag, r_flag_n_write_pstate,
               r_flag_v_write_pstate,
               h1, h2, false_and, ↓reduceIte, evalJcc64_sge_toInt, int64_ofUInt64_ofBitVec_toInt]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, addWithCarry_sub_n_eq_v_iff (by omega : 1 ≤ 64), BitVec.sle]
  | slt =>
    have h1 : extractLsb' 1 3 Cond.lt = 0b101#3 := by decide
    have h23 : lsb Cond.lt 0 = 1#1 ∧ Cond.lt ≠ 0b1111#4 := by decide
    simp only [jmpCondToArmCond, ConditionHolds, read_flag, r_flag_n_write_pstate,
               r_flag_v_write_pstate,
               h1, h23, true_and, ne_eq, not_false_eq_true, ↓reduceIte, evalJcc64_slt_toInt, int64_ofUInt64_ofBitVec_toInt]
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not,
               addWithCarry_sub_n_eq_v_iff (by omega : 1 ≤ 64), BitVec.sle, decide_eq_true_eq]
    omega
  | sle =>
    have h1 : extractLsb' 1 3 Cond.le = 0b110#3 := by decide
    have h23 : lsb Cond.le 0 = 1#1 ∧ Cond.le ≠ 0b1111#4 := by decide
    simp only [jmpCondToArmCond, ConditionHolds, read_flag, r_flag_n_write_pstate,
               r_flag_z_write_pstate, r_flag_v_write_pstate,
               h1, h23, true_and, ne_eq, not_false_eq_true, ↓reduceIte, evalJcc64_sle_toInt, int64_ofUInt64_ofBitVec_toInt]
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not,
               addWithCarry_sub_gt_iff (by omega : 1 ≤ 64), BitVec.slt, decide_eq_true_eq]
    omega

/-- Pure-kernel Z-flag bridge for sBPF `.set` (`(a &&& b) != 0`) after `TST Xn, Xm`. -/
theorem conditionHolds_tst_eq_evalJcc64_set (x y : BitVec 64) (s : ArmState) :
    ConditionHolds Cond.ne
      (write_pstate (DPR.logical_shifted_reg_update_pstate (x &&& y)) s) =
      evalJcc64 .set (UInt64.ofBitVec x) (UInt64.ofBitVec y) := by
  have h1 : extractLsb' 1 3 Cond.ne = 0b000#3 := by decide
  have h23 : lsb Cond.ne 0 = 1#1 ∧ Cond.ne ≠ 0b1111#4 := by decide
  simp only [ConditionHolds, read_flag, r_flag_z_write_pstate, DPR.logical_shifted_reg_update_pstate,
             make_pstate, h1, h23, true_and, ne_eq, not_false_eq_true, ↓reduceIte, evalJcc64]
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne, zero_flag_spec_eq_one_iff]
  constructor
  · intro hne heq
    have hbv := congrArg UInt64.toBitVec heq
    rw [UInt64.toBitVec_and, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec] at hbv
    exact hne hbv
  · intro hne heq
    apply hne
    apply UInt64.eq_of_toBitVec_eq
    rw [UInt64.toBitVec_and, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec]
    exact heq

/-- **Idiom 2a (`run2_superCsel64_cmp_sound`):**
    Two-instruction branchless `CMP Xlhs, Xrhs; CSEL Xd, Xt, Xf, cond` over unmodified
    `leanprover/LNSym` `_root_.run 2` computes exact `SuperOp.csel64` for ALL 10 non-`.set`
    sBPF conditions (`eq, ne, gt, ge, lt, le, sgt, sge, slt, sle`), ALL states, and ALL registers! -/
theorem run2_superCsel64_cmp_sound (s : ArmState) (addr : BitVec 64)
    (cond : JmpCond) (hnotset : cond ≠ .set)
    (rd rlhs rrhs rt rf : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_lhs : rlhs ≠ 31#5) (h_rhs : rrhs ≠ 31#5)
    (h_rt : rt ≠ 31#5) (h_rf : rf ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch0 : fetch_inst addr s = some (encodeCmpReg64 rlhs rrhs))
    (h_fetch1 : fetch_inst (addr + 4#64) s = some (encodeCsel64 rd rt rf (jmpCondToArmCond cond))) :
    let taken := evalJcc64 cond (UInt64.ofBitVec (r (.GPR rlhs) s)) (UInt64.ofBitVec (r (.GPR rrhs) s))
    let s2 := _root_.run 2 s
    r (.GPR rd) s2 = (if taken then r (.GPR rt) s else r (.GPR rf) s) ∧
    (∀ reg : BitVec 5, reg ≠ rd → r (.GPR reg) s2 = r (.GPR reg) s) ∧
    r .PC s2 = addr + 8#64 ∧
    r .ERR s2 = .None ∧
    s2.mem = s.mem := by
  dsimp only
  have hstep1 : stepi s =
      write_pstate (AddWithCarry (r (.GPR rlhs) s) (~~~(r (.GPR rrhs) s)) 1#1).snd
        (w .PC (addr + 4#64) s) :=
    stepi_encodeCmpReg64 s addr rlhs rrhs h_lhs h_rhs h_err h_pc h_fetch0
  let ps := (AddWithCarry (r (.GPR rlhs) s) (~~~(r (.GPR rrhs) s)) 1#1).snd
  let s1 := write_pstate ps (w .PC (addr + 4#64) s)
  have h1_err : r .ERR s1 = .None := by
    simp [s1, r_err_write_pstate, r_err_w_pc, h_err]
  have h1_pc : r .PC s1 = addr + 4#64 := by
    simp [s1, r_pc_write_pstate, r_pc_w_pc]
  have h1_fetch : fetch_inst (addr + 4#64) s1 =
      some (encodeCsel64 rd rt rf (jmpCondToArmCond cond)) := by
    simp [s1, fetch_inst_write_pstate, fetch_inst_of_w, h_fetch1]
  have hstep2 : stepi s1 =
      w (.GPR rd) (if ConditionHolds (jmpCondToArmCond cond) s1 then r (.GPR rt) s1 else r (.GPR rf) s1)
        (w .PC (addr + 4#64 + 4#64) s1) :=
    stepi_encodeCsel64 s1 (addr + 4#64) rd rt rf (jmpCondToArmCond cond)
      h_rd h_rt h_rf h1_err h1_pc h1_fetch
  have hrun2 : _root_.run 2 s = stepi s1 := by
    change stepi (stepi s) = stepi s1
    rw [hstep1]
  have hcond : ConditionHolds (jmpCondToArmCond cond) s1 =
      evalJcc64 cond (UInt64.ofBitVec (r (.GPR rlhs) s)) (UInt64.ofBitVec (r (.GPR rrhs) s)) :=
    conditionHolds_cmp_eq_evalJcc64 cond hnotset (r (.GPR rlhs) s) (r (.GPR rrhs) s)
      (w .PC (addr + 4#64) s)
  have hrt : r (.GPR rt) s1 = r (.GPR rt) s := by simp [s1, r_gpr_write_pstate, r_gpr_w_pc]
  have hrf : r (.GPR rf) s1 = r (.GPR rf) s := by simp [s1, r_gpr_write_pstate, r_gpr_w_pc]
  have haddr8 : addr + 4#64 + 4#64 = addr + 8#64 := by
    rw [BitVec.add_assoc]; congr 1
  rw [hrun2, hstep2, hcond, hrt, hrf, haddr8]
  refine ⟨r_gpr_w_gpr_same _ _ _, ?_, ?_, ?_, ?_⟩
  · intro reg hne
    rw [r_gpr_w_gpr_ne hne, r_gpr_w_pc]
    simp [s1, r_gpr_write_pstate, r_gpr_w_pc]
  · rw [r_pc_w_gpr_any, r_pc_w_pc]
  · rw [r_err_w_gpr_any, r_err_w_pc]; exact h1_err
  · rw [mem_w_state, mem_w_state]
    simp [s1, mem_write_pstate, mem_w_state]

/-- **Idiom 2b (`run2_superCsel64_set_sound`):**
    Two-instruction branchless `TST Xlhs, Xrhs; CSEL Xd, Xt, Xf, NE` over unmodified
    `leanprover/LNSym` `_root_.run 2` computes exact `SuperOp.csel64 .set` (`(lhs &&& rhs) != 0`)! -/
theorem run2_superCsel64_set_sound (s : ArmState) (addr : BitVec 64)
    (rd rlhs rrhs rt rf : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_lhs : rlhs ≠ 31#5) (h_rhs : rrhs ≠ 31#5)
    (h_rt : rt ≠ 31#5) (h_rf : rf ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch0 : fetch_inst addr s = some (encodeTstReg64 rlhs rrhs))
    (h_fetch1 : fetch_inst (addr + 4#64) s = some (encodeCsel64 rd rt rf Cond.ne)) :
    let taken := evalJcc64 .set (UInt64.ofBitVec (r (.GPR rlhs) s)) (UInt64.ofBitVec (r (.GPR rrhs) s))
    let s2 := _root_.run 2 s
    r (.GPR rd) s2 = (if taken then r (.GPR rt) s else r (.GPR rf) s) ∧
    (∀ reg : BitVec 5, reg ≠ rd → r (.GPR reg) s2 = r (.GPR reg) s) ∧
    r .PC s2 = addr + 8#64 ∧
    r .ERR s2 = .None ∧
    s2.mem = s.mem := by
  dsimp only
  have hstep1 : stepi s =
      write_pstate (DPR.logical_shifted_reg_update_pstate (r (.GPR rlhs) s &&& r (.GPR rrhs) s))
        (w .PC (addr + 4#64) s) :=
    stepi_encodeTstReg64 s addr rlhs rrhs h_lhs h_rhs h_err h_pc h_fetch0
  let ps := DPR.logical_shifted_reg_update_pstate (r (.GPR rlhs) s &&& r (.GPR rrhs) s)
  let s1 := write_pstate ps (w .PC (addr + 4#64) s)
  have h1_err : r .ERR s1 = .None := by
    simp [s1, r_err_write_pstate, r_err_w_pc, h_err]
  have h1_pc : r .PC s1 = addr + 4#64 := by
    simp [s1, r_pc_write_pstate, r_pc_w_pc]
  have h1_fetch : fetch_inst (addr + 4#64) s1 = some (encodeCsel64 rd rt rf Cond.ne) := by
    simp [s1, fetch_inst_write_pstate, fetch_inst_of_w, h_fetch1]
  have hstep2 : stepi s1 =
      w (.GPR rd) (if ConditionHolds Cond.ne s1 then r (.GPR rt) s1 else r (.GPR rf) s1)
        (w .PC (addr + 4#64 + 4#64) s1) :=
    stepi_encodeCsel64 s1 (addr + 4#64) rd rt rf Cond.ne
      h_rd h_rt h_rf h1_err h1_pc h1_fetch
  have hrun2 : _root_.run 2 s = stepi s1 := by
    change stepi (stepi s) = stepi s1
    rw [hstep1]
  have hcond : ConditionHolds Cond.ne s1 =
      evalJcc64 .set (UInt64.ofBitVec (r (.GPR rlhs) s)) (UInt64.ofBitVec (r (.GPR rrhs) s)) :=
    conditionHolds_tst_eq_evalJcc64_set (r (.GPR rlhs) s) (r (.GPR rrhs) s)
      (w .PC (addr + 4#64) s)
  have hrt : r (.GPR rt) s1 = r (.GPR rt) s := by simp [s1, r_gpr_write_pstate, r_gpr_w_pc]
  have hrf : r (.GPR rf) s1 = r (.GPR rf) s := by simp [s1, r_gpr_write_pstate, r_gpr_w_pc]
  have haddr8 : addr + 4#64 + 4#64 = addr + 8#64 := by
    rw [BitVec.add_assoc]; congr 1
  rw [hrun2, hstep2, hcond, hrt, hrf, haddr8]
  refine ⟨r_gpr_w_gpr_same _ _ _, ?_, ?_, ?_, ?_⟩
  · intro reg hne
    rw [r_gpr_w_gpr_ne hne, r_gpr_w_pc]
    simp [s1, r_gpr_write_pstate, r_gpr_w_pc]
  · rw [r_pc_w_gpr_any, r_pc_w_pc]
  · rw [r_err_w_gpr_any, r_err_w_pc]; exact h1_err
  · rw [mem_w_state, mem_w_state]
    simp [s1, mem_write_pstate, mem_w_state]

/-! ### 2.3 Idiom 3: Unsigned Bitfield Extract (`ubfx64` -> 1-Instruction `UBFX` / `UBFM`) -/

/-- **Idiom 3 (`stepi_superUbfx64_sound`):**
    Single-instruction `UBFX Xd, Xn, #lsb, #width` (`UBFM`) over unmodified `leanprover/LNSym`
    `stepi` computes exact `SuperInsn.evalUbfx64` for ALL states, ALL registers (`≠ 31`),
    and ALL bitfield parameters `1 ≤ width`, `width < 64`, `lsb + width ≤ 64`. -/
theorem stepi_superUbfx64_sound (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (lsb width : Nat)
    (hw1 : 1 ≤ width) (hw2 : width < 64) (hbound : lsb + width ≤ 64)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeUbfx64 rd rn lsb width)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rd) (evalUbfx64 (UInt64.ofBitVec (r (.GPR rn) s)) lsb width).toBitVec s) := by
  rw [stepi_encodeUbfx64 s addr rd rn lsb width hw1 hbound h_rd h_rn h_err h_pc h_fetch]
  congr 1; congr 1
  unfold evalUbfx64
  rw [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, UInt64.toBitVec_ofBitVec,
      pow2_mask_uint64_toBitVec width hw1 hw2]
  change (r (.GPR rn) s >>> lsb) &&& BitVec.ofNat 64 (2 ^ width - 1) =
    (r (.GPR rn) s >>> ((UInt64.ofNat lsb).toBitVec % (64 : BitVec 64)).toNat) &&& BitVec.ofNat 64 (2 ^ width - 1)
  rw [uint64_ofNat_mod64_toNat lsb (by omega)]

/-! ### 2.4 Idiom 4: Scaled Index Addition (`shiftAdd64` -> 1-Instruction Shifted `ADD ... LSL #sh`) -/

/-- **Idiom 4 (`stepi_superShiftAdd64_sound`):**
    Single-instruction shifted `ADD Xd, Xn, Xm, LSL #sh` over unmodified `leanprover/LNSym`
    `stepi` computes exact `SuperInsn.evalShiftAdd64` for ALL states, ALL registers (`≠ 31`),
    and ALL shift amounts `sh < 64` (including `sh ∈ {1, 2, 3, 4}`). -/
theorem stepi_superShiftAdd64_sound (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (sh : Nat) (hsh : sh < 64)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeAddReg64 rd rn rm 0#2 (BitVec.ofNat 6 sh))) :
    stepi s =
      w (.GPR rd)
        (evalShiftAdd64 (UInt64.ofBitVec (r (.GPR rn) s)) (UInt64.ofBitVec (r (.GPR rm) s)) sh).toBitVec
        (w .PC (addr + 4#64) s) := by
  rw [stepi_encodeAddReg64Lsl s addr rd rn rm (BitVec.ofNat 6 sh) h_rd h_rn h_rm h_err h_pc h_fetch]
  have hsh6 : (BitVec.ofNat 6 sh).toNat = sh := by simp; omega
  rw [hsh6]
  congr 1
  unfold evalShiftAdd64
  rw [UInt64.toBitVec_add, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_ofBitVec,
      UInt64.toBitVec_ofBitVec]
  change r (.GPR rn) s + (r (.GPR rm) s <<< sh) =
    r (.GPR rn) s + (r (.GPR rm) s <<< ((UInt64.ofNat sh).toBitVec % (64 : BitVec 64)).toNat)
  rw [uint64_ofNat_mod64_toNat sh hsh]

/-! ### 2.5 Idiom 5: 128-Bit Adjacent Pair Load/Store (`fastLoadPair64`/`fastStorePair64` -> `LDP`/`STP`) -/

/-- Pure-kernel signed-offset identity: for EVERY 8-byte-aligned signed byte offset `off ∈ [-512, 504]`,
    `signExtend 64 (ofInt 7 (off / 8)) <<< 3 = BitVec.ofInt 64 off` (zero `bv_decide`). -/
theorem signExtend_imm7_lsl3_eq_ofInt (off : Int)
    (hlo : -512 ≤ off) (hhi : off ≤ 504) (halign : off % 8 = 0) :
    (BitVec.signExtend 64 (BitVec.ofInt 7 (off / 8)) <<< 3) = BitVec.ofInt 64 off := by
  let q : Int := off / 8
  have hq_eq : off = q * 8 := by omega
  have hq_lo : -64 ≤ q := by omega
  have hq_hi : q < 64 := by omega
  have hsext : BitVec.signExtend 64 (BitVec.ofInt 7 q) = BitVec.ofInt 64 q := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend, Nat.min_eq_right (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
    have h7 : q.bmod (2 ^ 7) = q := by
      rw [Int.bmod_def]
      by_cases hnonneg : 0 ≤ q
      · rw [Int.emod_eq_of_lt hnonneg (by omega)]; split <;> omega
      · have hm : q % (2 ^ 7 : Nat) = q + 128 := by
          have h1 : (q + 128) % (128 : Int) = q + 128 := Int.emod_eq_of_lt (by omega) (by omega)
          rwa [Int.add_emod_right] at h1
        rw [hm]; split <;> omega
    have h64 : q.bmod (2 ^ 64) = q := by
      rw [Int.bmod_def]
      by_cases hnonneg : 0 ≤ q
      · rw [Int.emod_eq_of_lt hnonneg (by omega)]; split <;> omega
      · have hm : q % (2 ^ 64 : Nat) = q + (2 ^ 64 : Int) := by
          have h1 : (q + (2 ^ 64 : Int)) % (2 ^ 64 : Int) = q + (2 ^ 64 : Int) :=
            Int.emod_eq_of_lt (by omega) (by omega)
          rwa [Int.add_emod_right] at h1
        rw [hm]; split <;> omega
    simp only [h7, h64]
  change (BitVec.signExtend 64 (BitVec.ofInt 7 q) <<< 3) = BitVec.ofInt 64 off
  rw [hsext]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.shiftLeft_eq]
  by_cases hnonneg : 0 ≤ q
  · have hm1 : q % (2 ^ 64 : Nat) = q := Int.emod_eq_of_lt hnonneg (by omega)
    have hm2 : off % (2 ^ 64 : Nat) = off := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hm1, hm2]
    have hmul : q.toNat * 2 ^ 3 = off.toNat := by omega
    rw [hmul, Nat.mod_eq_of_lt (by omega)]
  · have hm1 : q % (2 ^ 64 : Nat) = q + (2 ^ 64 : Int) := by
      have h1 : (q + (2 ^ 64 : Int)) % (2 ^ 64 : Int) = q + (2 ^ 64 : Int) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rwa [Int.add_emod_right] at h1
    have hm2 : off % (2 ^ 64 : Nat) = off + (2 ^ 64 : Int) := by
      have h1 : (off + (2 ^ 64 : Int)) % (2 ^ 64 : Int) = off + (2 ^ 64 : Int) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rwa [Int.add_emod_right] at h1
    rw [hm1, hm2]
    have hrew : (q + (2 ^ 64 : Int)).toNat * 2 ^ 3 = 2 ^ 64 * 7 + (off + (2 ^ 64 : Int)).toNat := by
      omega
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]


end Trjitt.Backend.Arm64IsaLemmas
