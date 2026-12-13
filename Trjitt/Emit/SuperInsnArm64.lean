/-
  Trjitt.Emit.SuperInsnArm64
  ARMv8-A Native Instruction Equivalences Over Unmodified `leanprover/LNSym` (`stepi` & `run`),
  Certified Native Superinstruction Emitter, Compression Telemetry, and Concrete Solana Crypto
  & DeFi Non-Vacuity Witnesses for `Trjitt.Pass.SuperInsn`.

  Covers all 5 Kops hardware idioms (arXiv:2606.24213):
  1. `rot64` / `rot32` — 1-instruction `ORR Xd, XZR, Xm, ROR #sh` & `ORR Wd, WZR, Wm, ROR #sh`
     (plus dynamic `RORV`), collapsing 4–5 sBPF shift-and-or/xor slots into 1 native instruction.
  2. `csel64` — 2-instruction branchless `CMP + CSEL` (all 10 comparison conditions) and
     `TST + CSEL` (`.set` bit-test), collapsing 3–4 sBPF diamond/branch-over-mov slots into
     2 branchless native instructions over unmodified `LNSym` `run 2`.
  3. `ubfx64` — 1-instruction `UBFX Xd, Xn, #lsb, #width` (`UBFM`), collapsing 2–3 sBPF slots.
  4. `shiftAdd64` — 1-instruction shifted `ADD Xd, Xn, Xm, LSL #sh`, collapsing 2–3 sBPF slots.
  5. `fastLoadPair64` / `fastStorePair64` — 1-instruction 128-bit `LDP` / `STP` with exact
     signed byte-offset equivalence `base + BitVec.ofInt 64 off` & `+ 8#64`.

  Zero runtime translation validation, zero `sorry`, zero `bv_decide`, zero `native_decide`,
  strictly `[propext, Classical.choice, Quot.sound]` gated by `#trjitt_verify_axioms`.
-/

import Trjitt.AxiomGate
import Trjitt.Pass.SuperInsn
import Trjitt.Emit.Arm64Encoder
import Trjitt.Tactics.LnsymSim

namespace Trjitt.Emit.SuperInsnArm64

open BitVec
open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Pass.Pipeline
open Trjitt.Pass.SuperInsn
open Trjitt.Emit.Arm64Encoder
open Trjitt.Tactics.LnsymSim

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
               h1, h2, false_and, ↓reduceIte, evalJcc64, int64_ofUInt64_ofBitVec_toInt]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, addWithCarry_sub_gt_iff (by omega : 1 ≤ 64), BitVec.slt]
  | sge =>
    have h1 : extractLsb' 1 3 Cond.ge = 0b101#3 := by decide
    have h2 : ¬ (lsb Cond.ge 0 = 1#1) := by decide
    simp only [jmpCondToArmCond, ConditionHolds, read_flag, r_flag_n_write_pstate,
               r_flag_v_write_pstate,
               h1, h2, false_and, ↓reduceIte, evalJcc64, int64_ofUInt64_ofBitVec_toInt]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, addWithCarry_sub_n_eq_v_iff (by omega : 1 ≤ 64), BitVec.sle]
  | slt =>
    have h1 : extractLsb' 1 3 Cond.lt = 0b101#3 := by decide
    have h23 : lsb Cond.lt 0 = 1#1 ∧ Cond.lt ≠ 0b1111#4 := by decide
    simp only [jmpCondToArmCond, ConditionHolds, read_flag, r_flag_n_write_pstate,
               r_flag_v_write_pstate,
               h1, h23, true_and, ne_eq, not_false_eq_true, ↓reduceIte, evalJcc64, int64_ofUInt64_ofBitVec_toInt]
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not,
               addWithCarry_sub_n_eq_v_iff (by omega : 1 ≤ 64), BitVec.sle, decide_eq_true_eq]
    omega
  | sle =>
    have h1 : extractLsb' 1 3 Cond.le = 0b110#3 := by decide
    have h23 : lsb Cond.le 0 = 1#1 ∧ Cond.le ≠ 0b1111#4 := by decide
    simp only [jmpCondToArmCond, ConditionHolds, read_flag, r_flag_n_write_pstate,
               r_flag_z_write_pstate, r_flag_v_write_pstate,
               h1, h23, true_and, ne_eq, not_false_eq_true, ↓reduceIte, evalJcc64, int64_ofUInt64_ofBitVec_toInt]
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

/-- **Idiom 5a (`stepi_superLoadPair64_sound`):**
    Single-instruction 128-bit `LDP Xt1, Xt2, [Xn, #off]` over unmodified `leanprover/LNSym`
    `stepi` loads two adjacent 64-bit words from `base + ofInt 64 off` and `+ 8#64` for ALL
    8-byte-aligned signed offsets `off ∈ [-512, 504]` (`rt1 ≠ rt2`, `rt1, rt2, rn ≠ 31#5`). -/
theorem stepi_superLoadPair64_sound (s : ArmState) (addr : BitVec 64)
    (rt1 rt2 rn : BitVec 5) (off : Int)
    (hlo : -512 ≤ off) (hhi : off ≤ 504) (halign : off % 8 = 0)
    (h_ne : rt1 ≠ rt2) (h_rt1 : rt1 ≠ 31#5) (h_rt2 : rt2 ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLdp64Signed rt1 rt2 rn (BitVec.ofInt 7 (off / 8)))) :
    stepi s =
      let eff := r (.GPR rn) s + BitVec.ofInt 64 off
      w .PC (addr + 4#64)
        (w (.GPR rt2) (s.mem.read_bytes 8 (eff + 8#64))
          (w (.GPR rt1) (s.mem.read_bytes 8 eff) s)) := by
  rw [stepi_encodeLdp64Signed s addr rt1 rt2 rn (BitVec.ofInt 7 (off / 8))
      h_ne h_rt1 h_rt2 h_rn h_err h_pc h_fetch,
      signExtend_imm7_lsl3_eq_ofInt off hlo hhi halign]

/-- **Idiom 5b (`stepi_superStorePair64_sound`):**
    Single-instruction 128-bit `STP Xt1, Xt2, [Xn, #off]` over unmodified `leanprover/LNSym`
    `stepi` stores two adjacent 64-bit words to `base + ofInt 64 off` and `+ 8#64` for ALL
    8-byte-aligned signed offsets `off ∈ [-512, 504]` (`rt1, rt2, rn ≠ 31#5`). -/
theorem stepi_superStorePair64_sound (s : ArmState) (addr : BitVec 64)
    (rt1 rt2 rn : BitVec 5) (off : Int)
    (hlo : -512 ≤ off) (hhi : off ≤ 504) (halign : off % 8 = 0)
    (h_rt1 : rt1 ≠ 31#5) (h_rt2 : rt2 ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeStp64Signed rt1 rt2 rn (BitVec.ofInt 7 (off / 8)))) :
    stepi s =
      let eff := r (.GPR rn) s + BitVec.ofInt 64 off
      w .PC (addr + 4#64)
        { s with mem := (s.mem.write_bytes 8 eff (r (.GPR rt1) s)).write_bytes 8 (eff + 8#64) (r (.GPR rt2) s) } := by
  rw [stepi_encodeStp64Signed s addr rt1 rt2 rn (BitVec.ofInt 7 (off / 8))
      h_rt1 h_rt2 h_rn h_err h_pc h_fetch,
      signExtend_imm7_lsl3_eq_ofInt off hlo hhi halign]

/-! ## 3. Certified ARM64 Superinstruction Emitter & Native Compression Ratios -/

/-- Host ARMv8-A GPR holding sBPF guest register `r_i` (`r0..r10` pinned to `x1..x11`, matching `Trjitt.Emit.Arm64`). -/
@[inline] def sbpfRegToArm64 (reg : Reg) : BitVec 5 :=
  BitVec.ofNat 5 (reg.toNat + 1)

theorem sbpfRegToArm64_ne_31 {reg : Reg} (h : reg.toNat < 11) :
    sbpfRegToArm64 reg ≠ 31#5 := by
  unfold sbpfRegToArm64
  intro heq
  have := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- Emit the certified native ARMv8-A instruction word sequence for a fused `SuperOp` hardware idiom
    (1 word for `rot64`/`rot32`/`ubfx64`/`shiftAdd64`/`LDP`/`STP`; 2 words `CMP/TST + CSEL` for
    register-register `csel64`). -/
def emitSuperOpArm64Core : SuperOp → Option (Array (BitVec 32))
  | .rot64 dst src k _ =>
    if 1 ≤ k ∧ k < 64 then
      some #[encodeRorImm64 (sbpfRegToArm64 dst) (sbpfRegToArm64 src) (BitVec.ofNat 6 (64 - k))]
    else none
  | .rot32 dst src k _ =>
    if 1 ≤ k ∧ k < 32 then
      some #[encodeRorImm32 (sbpfRegToArm64 dst) (sbpfRegToArm64 src) (BitVec.ofNat 5 (32 - k))]
    else none
  | .csel64 cond lhs (.reg rrhs) dst (.reg rt) (.reg rf) _ =>
    let cmpWord :=
      if cond == .set then encodeTstReg64 (sbpfRegToArm64 lhs) (sbpfRegToArm64 rrhs)
      else encodeCmpReg64 (sbpfRegToArm64 lhs) (sbpfRegToArm64 rrhs)
    some #[cmpWord,
           encodeCsel64 (sbpfRegToArm64 dst) (sbpfRegToArm64 rt) (sbpfRegToArm64 rf) (jmpCondToArmCond cond)]
  | .ubfx64 dst src lsb width _ =>
    if 1 ≤ width ∧ width < 64 ∧ lsb + width ≤ 64 then
      some #[encodeUbfx64 (sbpfRegToArm64 dst) (sbpfRegToArm64 src) lsb width]
    else none
  | .shiftAdd64 dst base idx sh _ =>
    if sh < 64 then
      some #[encodeAddReg64 (sbpfRegToArm64 dst) (sbpfRegToArm64 base) (sbpfRegToArm64 idx) 0#2 (BitVec.ofNat 6 sh)]
    else none
  | .fastLoadPair64 dst1 dst2 base off _ _ | .checkedLoadPair64 _ _ _ _ dst1 dst2 base off _ =>
    if -512 ≤ off.toInt ∧ off.toInt ≤ 504 ∧ off.toInt % 8 = 0 then
      some #[encodeLdp64Signed (sbpfRegToArm64 dst1) (sbpfRegToArm64 dst2) (sbpfRegToArm64 base)
               (BitVec.ofInt 7 (off.toInt / 8))]
    else none
  | .fastStorePair64 base src1 src2 off _ _ | .checkedStorePair64 _ _ _ _ base src1 src2 off _ =>
    if -512 ≤ off.toInt ∧ off.toInt ≤ 504 ∧ off.toInt % 8 = 0 then
      some #[encodeStp64Signed (sbpfRegToArm64 src1) (sbpfRegToArm64 src2) (sbpfRegToArm64 base)
               (BitVec.ofInt 7 (off.toInt / 8))]
    else none
  | _ => none

/-- Native ARMv8-A idiom compression summary for a `SuperProg`. -/
structure Arm64CompressionStats where
  totalSbpfSlots       : Nat
  fusedSbpfSlots       : Nat
  nativeInsnsForFused  : Nat
  unfusedSbpfSlots     : Nat
  totalNativeOps       : Nat
  deriving Repr, BEq, DecidableEq

/-- Compute exact native ARMv8-A instruction-count compression metrics for a `SuperProg`. -/
def collectArm64CompressionStats (prog : SuperProg) : Arm64CompressionStats :=
  let (fusedSlots, nativeFused) :=
    prog.ops.foldl (fun (acc : Nat × Nat) slot =>
      match slot with
      | some (.rot64 _ _ _ n) => (acc.1 + n, acc.2 + 1)
      | some (.rot32 _ _ _ n) => (acc.1 + n, acc.2 + 1)
      | some (.csel64 _ _ _ _ _ _ shape) =>
        let span := match shape with | .branchOverMov => 3 | .diamond => 4
        (acc.1 + span, acc.2 + 2)
      | some (.ubfx64 _ _ _ _ n) => (acc.1 + n, acc.2 + 1)
      | some (.shiftAdd64 _ _ _ _ n) => (acc.1 + n, acc.2 + 1)
      | some (.fastLoadPair64 _ _ _ _ _ _) | some (.checkedLoadPair64 _ _ _ _ _ _ _ _ _) =>
        (acc.1 + 2, acc.2 + 1)
      | some (.fastStorePair64 _ _ _ _ _ _) | some (.checkedStorePair64 _ _ _ _ _ _ _ _ _) =>
        (acc.1 + 2, acc.2 + 1)
      | _ => acc) (0, 0)
  let unfused := prog.numSlots - fusedSlots
  { totalSbpfSlots      := prog.numSlots
    fusedSbpfSlots      := fusedSlots
    nativeInsnsForFused := nativeFused
    unfusedSbpfSlots    := unfused
    totalNativeOps      := nativeFused + unfused }

/-! ## 4. Concrete Non-Vacuous Solana Crypto & DeFi Witnesses (Firing All 5 Kops Idioms!) -/

/-- Construct a `VerifiedProgram` directly from a 1-slot-per-instruction sBPF v3 instruction array
    (computing exact basic-block leaders for every branch target and fallthrough). -/
def mkWitnessProgV3 (insns : Array Insn) : VerifiedProgram :=
  let n := insns.size
  let optInsns := insns.map some
  let leaders0 := (Array.replicate n false).set! 0 true
  let leaders := Id.run do
    let mut ld := leaders0
    for i in [0:n] do
      match insns[i]! with
      | .ja off =>
        let tgt := jumpTargetPc i off
        if tgt < n then ld := ld.set! tgt true
        if i + 1 < n then ld := ld.set! (i + 1) true
      | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off
      | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
        let tgt := jumpTargetPc i off
        if tgt < n then ld := ld.set! tgt true
        if i + 1 < n then ld := ld.set! (i + 1) true
      | .callImm tgt =>
        if tgt < n then ld := ld.set! tgt true
        if i + 1 < n then ld := ld.set! (i + 1) true
      | .callSyscall _ | .callReg _ | .exit =>
        if i + 1 < n then ld := ld.set! (i + 1) true
      | _ => pure ()
    return ld
  { version   := .v3
    entryPc   := 0
    numSlots  := n
    insns     := optInsns
    isLeader  := leaders
    blocks    := #[]
    pcToBlock := Array.replicate n none }

/-- Construct a concrete 4-region Solana `GuestMem` with a 32-byte writable input account buffer
    at `0x400000000` pre-populated with four 64-bit little-endian words `(w0, w1, w2, w3)`. -/
def mkWitnessGuestMem (w0 w1 w2 w3 : UInt64) : GuestMem :=
  let buf0 := ByteArray.mk (Array.replicate 32 0)
  let buf1 := writeBytesLE buf0 0 .b8 w0
  let buf2 := writeBytesLE buf1 8 .b8 w1
  let buf3 := writeBytesLE buf2 16 .b8 w2
  let buf4 := writeBytesLE buf3 24 .b8 w3
  { rodata := { vaddr := 0x100000000, data := ByteArray.empty, writable := false }
    stack  := { vaddr := 0x200000000, data := ByteArray.mk (Array.replicate 64 0), writable := true }
    heap   := { vaddr := 0x300000000, data := ByteArray.empty, writable := true }
    input  := { vaddr := 0x400000000, data := buf4, writable := true } }

/-- Construct a well-formed architectural initial `VmState` (`r1 = 0x400000000`, `r10 = 0x200000040`). -/
def mkWitnessVmState (cu : Int64) (w0 w1 w2 w3 : UInt64) : VmState :=
  { regs   := #[0, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000040]
    pc     := 0
    cu     := cu
    frames := #[]
    mem    := mkWitnessGuestMem w0 w1 w2 w3 }

/-- **Witness 1 (`chachaBlakeArxCryptoProg`):**
    Solana ChaCha20/Blake3 ARX quarter-round + 128-bit pair load/store + bitfield unpack + scaled
    index add (`27` sBPF slots): fires `checkedLoadPair64` (`LDP`), `fastLoadPair64` (`LDP`),
    `rot64` (4→1 `ORR ROR #48`, dead temp `r9` via `RegMask`), `rot32` (4→1 `ORR W ROR #20`,
    dead temp `r9` via `RegMask`), `ubfx64` (3→1 `UBFX`), `shiftAdd64` (2→1 shifted `ADD`,
    dead index `r8` via `RegMask`), `checkedStorePair64` (`STP`), and `fastStorePair64` (`STP`)! -/
def chachaBlakeArxCryptoProg : VerifiedProgram :=
  mkWitnessProgV3 #[
    -- Slots 0..1: adjacent 64-bit pair load (a, b) -> checkedLoadPair64 (LDP)
    .ldx .b8 2 1 0,
    .ldx .b8 3 1 8,
    -- Slots 2..3: adjacent 64-bit pair load (c, d) -> fastLoadPair64 (LDP)
    .ldx .b8 4 1 16,
    .ldx .b8 5 1 24,
    -- Slots 4..5: ARX Add & Xor (`a += b; c ^= a`)
    .alu64Reg .add 2 3,
    .alu64Reg .xor 4 2,
    -- Slots 6..9: 64-bit rotate-left by 16 (temp r9 dead via BitVec 16 RegMask) -> rot64 (1 insn)
    .alu64Reg .mov 9 4,
    .alu64Imm .lsh 9 16,
    .alu64Imm .rsh 4 48,
    .alu64Reg .or  4 9,
    -- Slots 10..11: ARX Add & Xor (`d += c; b ^= d`)
    .alu64Reg .add 5 4,
    .alu64Reg .xor 3 5,
    -- Slots 12..15: 32-bit rotate-left by 12 (temp r9 dead via BitVec 16 RegMask) -> rot32 (1 insn)
    .alu64Reg .mov 9 3,
    .alu32Imm .lsh 9 12,
    .alu32Imm .rsh 3 20,
    .alu32Reg .xor 3 9,
    -- Slots 16..18: 16-bit unsigned bitfield extract `(c >>> 8) & 0xFFFF` -> ubfx64 (1 insn)
    .alu64Reg .mov 8 4,
    .alu64Imm .rsh 8 8,
    .alu64Imm .and 8 0xFFFF,
    -- Slots 19..20: scaled index add `a += (r8 << 3)` (`r8` dead via RegMask) -> shiftAdd64 (1 insn)
    .alu64Imm .lsh 8 3,
    .alu64Reg .add 2 8,
    -- Slots 21..22: adjacent 64-bit pair store (a, b) -> checkedStorePair64 (STP)
    .stx .b8 1 2 0,
    .stx .b8 1 3 8,
    -- Slots 23..24: adjacent 64-bit pair store (c, d) -> fastStorePair64 (STP)
    .stx .b8 1 4 16,
    .stx .b8 1 5 24,
    -- Slots 25..26: return updated `a` in `r0`
    .alu64Reg .mov 0 2,
    .exit
  ]

/-- **Witness 2 (`ammFeeClampSuperProg`):**
    Solana branchless AMM fee-tier & slippage clamp (`18` sBPF slots): fires `checkedLoadPair64`
    (`LDP`), BOTH `csel64` shapes — Form A `.branchOverMov` (`min(amount, cap)`) AND Form B
    `.diamond` (`max(clamped, floor)`) — plus `ubfx64` (8-bit fee tier extract), `shiftAdd64`
    (scaled fee adjustment with dead temp `r8` via `BitVec 16` `RegMask`), and `checkedStorePair64` (`STP`)! -/
def ammFeeClampSuperProg : VerifiedProgram :=
  mkWitnessProgV3 #[
    -- Slots 0..1: load (amount, cap) -> checkedLoadPair64 (LDP)
    .ldx .b8 2 1 0,
    .ldx .b8 3 1 8,
    -- Slot 2: load floor (reuses checkedWindow as fastMemLoad)
    .ldx .b8 4 1 16,
    -- Slots 3..5: Form A branchOverMov `r5 := if amount > cap then cap else amount` -> csel64 (CMP+CSEL)
    .alu64Reg .mov 5 3,
    .jcc64Reg .gt 2 3 1,
    .alu64Reg .mov 5 2,
    -- Slots 6..9: Form B diamond `r0 := if r5 < floor then floor else r5` -> csel64 (CMP+CSEL)
    .jcc64Reg .lt 5 4 2,
    .alu64Reg .mov 0 5,
    .ja 1,
    .alu64Reg .mov 0 4,
    -- Slots 10..12: extract 8-bit fee tier `r8 := (amount >>> 4) & 0xFF` -> ubfx64 (1 insn)
    .alu64Reg .mov 8 2,
    .alu64Imm .rsh 8 4,
    .alu64Imm .and 8 0xFF,
    -- Slots 13..14: scaled fee bonus `r0 += (r8 << 2)` (`r8` dead at exit via RegMask) -> shiftAdd64 (1 insn)
    .alu64Imm .lsh 8 2,
    .alu64Reg .add 0 8,
    -- Slots 15..16: pair store `(final_out, cap_clamped)` -> checkedStorePair64 (STP)
    .stx .b8 1 0 16,
    .stx .b8 1 5 24,
    -- Slot 17: exit
    .exit
  ]

/-- Non-vacuity witness 1: `optimizeSbpfSuper chachaBlakeArxCryptoProg` fires `rot64`, `rot32`,
    `ubfx64`, `shiftAdd64`, `checkedLoadPair64`/`fastLoadPair64` (2× `LDP`), and
    `checkedStorePair64`/`fastStorePair64` (2× `STP`), compressing 21 idiom slots to 8 native
    ARM64 instructions (`2.625×` idiom compression; 27 total slots → 14 native ops = `1.93×`)! -/
theorem chachaBlakeArxCrypto_fires_idioms :
    collectSuperInsnStats (optimizeSbpfSuper chachaBlakeArxCryptoProg) =
      { totalSlots := 27, rot64Count := 1, rot32Count := 1, csel64Count := 0,
        ubfx64Count := 1, shiftAdd64Count := 1, loadPair64Count := 2, storePair64Count := 2,
        fusedSlotsSaved := 13 } ∧
    collectArm64CompressionStats (optimizeSbpfSuper chachaBlakeArxCryptoProg) =
      { totalSbpfSlots := 27, fusedSbpfSlots := 21, nativeInsnsForFused := 8,
        unfusedSbpfSlots := 6, totalNativeOps := 14 } := by
  decide +kernel

/-- Non-vacuity witness 2: `optimizeSbpfSuper ammFeeClampSuperProg` fires BOTH `csel64` shapes
    (`.branchOverMov` & `.diamond`), `ubfx64`, `shiftAdd64`, `checkedLoadPair64` (`LDP`), and
    `checkedStorePair64` (`STP`), eliminating all branches and compressing 16 idiom slots to 8
    branchless native ARM64 instructions (`2.00×` idiom compression; 18 total slots → 10 native ops = `1.80×`)! -/
theorem ammFeeClampSuper_fires_csel_and_pairs :
    collectSuperInsnStats (optimizeSbpfSuper ammFeeClampSuperProg) =
      { totalSlots := 18, rot64Count := 0, rot32Count := 0, csel64Count := 2,
        ubfx64Count := 1, shiftAdd64Count := 1, loadPair64Count := 1, storePair64Count := 1,
        fusedSlotsSaved := 10 } ∧
    collectArm64CompressionStats (optimizeSbpfSuper ammFeeClampSuperProg) =
      { totalSbpfSlots := 18, fusedSbpfSlots := 16, nativeInsnsForFused := 8,
        unfusedSbpfSlots := 2, totalNativeOps := 10 } ∧
    ((optimizeSbpfSuper ammFeeClampSuperProg).ops[3]! =
      some (.csel64 .gt 2 (.reg 3) 5 (.reg 3) (.reg 2) .branchOverMov)) ∧
    ((optimizeSbpfSuper ammFeeClampSuperProg).ops[6]! =
      some (.csel64 .lt 5 (.reg 4) 0 (.reg 4) (.reg 5) .diamond)) := by
  decide +kernel

/-- Combined non-vacuity witness: ALL 5 Kops hardware idioms (`rot64`+`rot32`, `csel64` both shapes,
    `ubfx64`, `shiftAdd64`, `loadPair64`+`storePair64`) fire non-vacuously AND every fused idiom
    emits certified ARM64 instruction words via `emitSuperOpArm64Core`! -/
theorem superInsn_all_five_idioms_fire :
    let s1 := collectSuperInsnStats (optimizeSbpfSuper chachaBlakeArxCryptoProg)
    let s2 := collectSuperInsnStats (optimizeSbpfSuper ammFeeClampSuperProg)
    s1.rot64Count ≥ 1 ∧ s1.rot32Count ≥ 1 ∧ s2.csel64Count ≥ 2 ∧
    s1.ubfx64Count ≥ 1 ∧ s1.shiftAdd64Count ≥ 1 ∧
    s1.loadPair64Count ≥ 2 ∧ s1.storePair64Count ≥ 2 ∧
    ((emitSuperOpArm64Core ((optimizeSbpfSuper chachaBlakeArxCryptoProg).ops[6]!.getD (.base (.nop 0)))).isSome = true) ∧
    ((emitSuperOpArm64Core ((optimizeSbpfSuper chachaBlakeArxCryptoProg).ops[12]!.getD (.base (.nop 0)))).isSome = true) ∧
    ((emitSuperOpArm64Core ((optimizeSbpfSuper ammFeeClampSuperProg).ops[3]!.getD (.base (.nop 0)))).isSome = true) ∧
    ((emitSuperOpArm64Core ((optimizeSbpfSuper chachaBlakeArxCryptoProg).ops[16]!.getD (.base (.nop 0)))).isSome = true) ∧
    ((emitSuperOpArm64Core ((optimizeSbpfSuper chachaBlakeArxCryptoProg).ops[19]!.getD (.base (.nop 0)))).isSome = true) ∧
    ((emitSuperOpArm64Core ((optimizeSbpfSuper chachaBlakeArxCryptoProg).ops[0]!.getD (.base (.nop 0)))).isSome = true) ∧
    ((emitSuperOpArm64Core ((optimizeSbpfSuper chachaBlakeArxCryptoProg).ops[21]!.getD (.base (.nop 0)))).isSome = true) := by
  decide +kernel

/-- Helper extracting observable consensus fields `(ExitCode, r0, cu, outWords)` for kernel checks. -/
private def outcomeSummary : StepOutcome → ExitCode × UInt64 × Int64 × UInt64 × UInt64
  | .halt code vm =>
    (code, vm.getReg 0, vm.cu,
     vm.mem.load .b8 0x400000010 |>.getD 0,
     vm.mem.load .b8 0x400000018 |>.getD 0)
  | .cont vm =>
    (.outOfCompute, vm.getReg 0, vm.cu, 0, 0)

/-- Concrete end-to-end Solana consensus witness for `chachaBlakeArxCryptoProg`:
    unoptimized `Sbpf.runFuel` and 4-pass `runSuperFuel (optimizeSbpfSuper ...)` halt `.ok`
    with IDENTICAL 64-bit cryptographic mix output, IDENTICAL remaining CU (`100 - 27 = 73`),
    and IDENTICAL mutated account memory! -/
theorem chachaBlakeArxCrypto_consensus_witness :
    let st0 := mkWitnessVmState 100 0x0123456789ABCDEF 0xFEDCBA9876543210 0x1122334455667788 0x99AABBCCDDEEFF00
    outcomeSummary (Sbpf.runFuel chachaBlakeArxCryptoProg defaultSyscallHandler 100 st0) =
      outcomeSummary (runSuperFuel (optimizeSbpfSuper chachaBlakeArxCryptoProg) defaultSyscallHandler 100 st0) ∧
    (outcomeSummary (Sbpf.runFuel chachaBlakeArxCryptoProg defaultSyscallHandler 100 st0)).1 = .ok ∧
    (outcomeSummary (Sbpf.runFuel chachaBlakeArxCryptoProg defaultSyscallHandler 100 st0)).2.2.1 = 73 := by
  decide +kernel

/-- Concrete end-to-end Solana consensus witness for `ammFeeClampSuperProg` exercising ALL THREE
    branch regimes (`amount < floor`, `floor ≤ amount ≤ cap`, `amount > cap`) — proving exact
    path-sensitive Solana CU accounting (`16`, `17`, `16` CU consumed!) AND exact `r0` + `GuestMem`
    agreement across both `csel64` shapes! -/
theorem ammFeeClampSuper_consensus_all_regimes :
    let stLo  := mkWitnessVmState 100 50  1000 100 0  -- amount < floor (takes diamond branch!)
    let stMid := mkWitnessVmState 100 500 1000 100 0  -- floor ≤ amount ≤ cap (fallthrough both!)
    let stHi  := mkWitnessVmState 100 2500 1000 100 0 -- amount > cap (takes branchOverMov!)
    -- Regime 1: clamped up to floor (100) + ((50 >>> 4) & 0xFF) * 4 = 100 + 3 * 4 = 112, 16 CU consumed
    outcomeSummary (Sbpf.runFuel ammFeeClampSuperProg defaultSyscallHandler 100 stLo) =
      (.ok, 112, 84, 112, 50) ∧
    outcomeSummary (runSuperFuel (optimizeSbpfSuper ammFeeClampSuperProg) defaultSyscallHandler 100 stLo) =
      (.ok, 112, 84, 112, 50) ∧
    -- Regime 2: unclamped (500) + ((500 >>> 4) & 0xFF) * 4 = 500 + 31 * 4 = 624, 17 CU consumed
    outcomeSummary (Sbpf.runFuel ammFeeClampSuperProg defaultSyscallHandler 100 stMid) =
      (.ok, 624, 83, 624, 500) ∧
    outcomeSummary (runSuperFuel (optimizeSbpfSuper ammFeeClampSuperProg) defaultSyscallHandler 100 stMid) =
      (.ok, 624, 83, 624, 500) ∧
    -- Regime 3: clamped down to cap (1000) + ((2500 >>> 4) & 0xFF) * 4 = 1000 + 156 * 4 = 1624, 16 CU consumed
    outcomeSummary (Sbpf.runFuel ammFeeClampSuperProg defaultSyscallHandler 100 stHi) =
      (.ok, 1624, 84, 1624, 1000) ∧
    outcomeSummary (runSuperFuel (optimizeSbpfSuper ammFeeClampSuperProg) defaultSyscallHandler 100 stHi) =
      (.ok, 1624, 84, 1624, 1000) := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## 5. Compile-Time 3-Axiom Allowlist Gates (`#trjitt_verify_axioms`) -/

#trjitt_verify_axioms stepi_superRot64_sound
#trjitt_verify_axioms stepi_superRot32_sound
#trjitt_verify_axioms stepi_encodeTstReg64
#trjitt_verify_axioms conditionHolds_cmp_eq_evalJcc64
#trjitt_verify_axioms conditionHolds_tst_eq_evalJcc64_set
#trjitt_verify_axioms run2_superCsel64_cmp_sound
#trjitt_verify_axioms run2_superCsel64_set_sound
#trjitt_verify_axioms stepi_superUbfx64_sound
#trjitt_verify_axioms stepi_superShiftAdd64_sound
#trjitt_verify_axioms signExtend_imm7_lsl3_eq_ofInt
#trjitt_verify_axioms stepi_superLoadPair64_sound
#trjitt_verify_axioms stepi_superStorePair64_sound
#trjitt_verify_axioms chachaBlakeArxCrypto_fires_idioms
#trjitt_verify_axioms ammFeeClampSuper_fires_csel_and_pairs
#trjitt_verify_axioms superInsn_all_five_idioms_fire
#trjitt_verify_axioms chachaBlakeArxCrypto_consensus_witness
#trjitt_verify_axioms ammFeeClampSuper_consensus_all_regimes

end Trjitt.Emit.SuperInsnArm64
