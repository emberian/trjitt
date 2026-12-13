import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Emit.Arm64Encoder
import Trjitt.Emit.Arm64
import Trjitt.Emit.SuperInsnArm64
import Trjitt.Emit.MemAndCallSim.Base

/-!
# ARMv8-A single-instruction stepping kit (`Trjitt.Emit.Arm64Stepper`)

Step lemmas shared by every frame lemma about the shipped ARMv8-A emitters, stated once over
any `Arm64NativeStepper` (unmodified `LNSym.stepi`, and `stepi_arm64` which extends it with
`UDIV`/`SDIV`/`MSUB`/`UMULH`): signed branch displacements (`imm19`, `imm26`), generic `B.cond`,
`B`, `SUB`/`CMP` immediate, `CMP`/`TST` register (32- and 64-bit) with exact `evalJcc32` flag
bridges, `MOVZ`/`MOVK`/`emitMovImm64` materialization, `RET`, the `GprPcFrame` frame record,
and pure-ALU straight-line runs of `emitAlu64Op`.
-/

namespace Trjitt.Emit.Arm64Stepper

open BitVec
open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64


/-- Signed word-displacement range for a `w`-bit ARMv8-A branch immediate (`[-2^(w-1), 2^(w-1))`). -/
def BranchDispInRange (w : Nat) (d : Int) : Prop :=
  -(2 ^ (w - 1) : Int) ≤ d ∧ d < 2 ^ (w - 1)

/-- General sign-extension identity: for any in-range `w`-bit signed word displacement `d`,
appending the 2-byte alignment bits `0b00` and sign-extending to 64 bits equals `BitVec.ofInt 64 (4 * d)`. -/
theorem signExtend_branchDisp_append_00 (w : Nat) (hw : 2 ≤ w) (hw62 : w ≤ 62) (d : Int)
    (hr : BranchDispInRange w d) :
    BitVec.signExtend 64 (BitVec.ofInt w d ++ (0b00#2 : BitVec 2)) = BitVec.ofInt 64 (4 * d) := by
  obtain ⟨hlo, hhi⟩ := hr
  have hwpos : 0 < w := by omega
  have hpow_succ : (2 : Int) ^ w = 2 * (2 : Int) ^ (w - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, w = m + 1 := ⟨w - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [Int.pow_succ']
  have hhalf_pos : (0 : Int) < 2 ^ (w - 1) := by exact_mod_cast Nat.two_pow_pos (w - 1)
  have hw_le_64 : (2 : Int) ^ w ≤ 2 ^ 64 := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : w ≤ 64)
  have hw1_mul4 : (4 : Int) * (2 : Int) ^ (w - 1) ≤ 2 ^ 63 := by
    have h : (2 : Int) ^ (w + 1) ≤ 2 ^ 63 := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : w + 1 ≤ 63)
    rw [Int.pow_succ' 2 w, hpow_succ] at h
    omega
  have hcastw : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend, Nat.min_eq_right (by omega)]
  rw [BitVec.toInt_ofInt]
  have hw_toInt : (BitVec.ofInt w d).toInt = d := by
    rw [BitVec.toInt_ofInt, Int.bmod_def]
    have hdiv : (((2 ^ w : Nat) : Int) + 1) / 2 = (2 ^ (w - 1) : Int) := by
      rw [hcastw, hpow_succ]
      omega
    rw [hdiv]
    by_cases hnn : 0 ≤ d
    · have hm : d % (2 ^ w : Nat) = d := Int.emod_eq_of_lt hnn (by rw [hcastw]; omega)
      rw [hm]
      simp [show d < (2 ^ (w - 1) : Int) by omega]
    · have hm : d % (2 ^ w : Nat) = d + (2 ^ w : Nat) := by
        have h1 : (d + (2 ^ w : Nat)) % (2 ^ w : Nat) = d + (2 ^ w : Nat) :=
          Int.emod_eq_of_lt (by rw [hcastw]; omega) (by rw [hcastw]; omega)
        rwa [Int.add_emod_right] at h1
      rw [hm]
      have hge : ¬ (d + ((2 ^ w : Nat) : Int) < (2 ^ (w - 1) : Int)) := by
        rw [hcastw]; omega
      simp [hge, hcastw, hpow_succ]
      omega
  have happ_toInt : (BitVec.ofInt w d ++ (0b00#2 : BitVec 2)).toInt = 4 * d := by
    rw [BitVec.toInt_eq_toNat_cond]
    have htoNat : (BitVec.ofInt w d ++ (0b00#2 : BitVec 2)).toNat =
        4 * (BitVec.ofInt w d).toNat := by
      simp [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm]
    rw [htoNat]
    have hw_cond := BitVec.toInt_eq_toNat_cond (x := BitVec.ofInt w d)
    rw [hw_toInt] at hw_cond
    have hpow2 : (2 : Int) ^ (w + 2) = 4 * (2 : Int) ^ w := by
      rw [Int.pow_add]
      have h4 : (2 : Int) ^ (2 : Nat) = 4 := by decide
      rw [h4]
      omega
    have hcast22 : ((2 ^ (w + 2) : Nat) : Int) = (2 : Int) ^ (w + 2) := by simp
    have hcastt : ((4 * (BitVec.ofInt w d).toNat : Nat) : Int) = 4 * ((BitVec.ofInt w d).toNat : Int) := by simp
    rw [hcastt, hcast22, hpow2]
    split <;> split at hw_cond <;> omega
  rw [happ_toInt]
  have h64 : (4 * d).bmod (2 ^ 64) = 4 * d := by
    apply Int.bmod_eq_of_le
    · have hcast : ((2 ^ 64 : Nat) : Int) = 2 * (2 ^ 63 : Int) := by decide
      rw [hcast]
      omega
    · have hcast : (((2 ^ 64 : Nat) : Int) + 1) / 2 = (2 ^ 63 : Int) := by decide
      rw [hcast]
      omega
  have hw21 : (4 * d).bmod (2 ^ (w + 2)) = 4 * d := by
    have hcast0 : ((2 ^ (w + 2) : Nat) : Int) = (2 : Int) ^ (w + 2) := by simp
    apply Int.bmod_eq_of_le
    · rw [hcast0, Int.pow_add]
      have h4 : (2 : Int) ^ (2 : Nat) = 4 := by decide
      rw [h4]
      have hp : (0 : Int) < 2 ^ w := by exact_mod_cast Nat.two_pow_pos w
      omega
    · have hcast : (((2 ^ (w + 2) : Nat) : Int) + 1) / 2 = (2 : Int) ^ (w + 1) := by
        rw [hcast0, Int.pow_add, Int.pow_succ' 2 w]
        have h4 : (2 : Int) ^ (2 : Nat) = 4 := by decide
        rw [h4]
        omega
      rw [hcast]
      have hp : (2 : Int) ^ (w - 1) ≤ 2 ^ (w + 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : w - 1 ≤ w + 1)
      omega
  rw [h64, hw21]

/-- Characterization of `Int.natAbs d < k` (i.e. `|d| < k`) over `Int`. -/
theorem int_natAbs_lt_iff (d : Int) (k : Nat) :
    d.natAbs < k ↔ -((k : Nat) : Int) < d ∧ d < ((k : Nat) : Int) := by
  cases d with
  | ofNat n => simp [Int.natAbs]; omega
  | negSucc n => simp [Int.natAbs]; omega


private theorem ite_w_pc (b : Bool) (x y : BitVec 64) (s : ArmState) :
    (if b then w .PC x s else w .PC y s) = w .PC (if b then x else y) s := by
  cases b <;> rfl

/-- Generic single-step `B.cond` execution over unmodified `LNSym.stepi` for ALL condition codes. -/
theorem stepi_encodeBcond_gen (s : ArmState) (addr : BitVec 64) (cond : BitVec 4) (imm19 : BitVec 19)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeBcond cond imm19)) :
    stepi s =
      w .PC (if ConditionHolds cond s then addr + BitVec.signExtend 64 (imm19 ++ 0b00#2)
             else addr + 4#64) s := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeBcond cond imm19)]
  simp only [exec_inst, BR.exec_cond_branch_imm, BR.Cond_branch_imm_inst.condition_holds,
             BR.Cond_branch_imm_inst.branch_taken_pc, ConditionHolds, read_flag, read_pc, write_pc, h_pc]
  exact ite_w_pc _ _ _ _

/-- Generic single-step `B.cond` execution over `stepi_arm64` for ALL condition codes. -/
theorem stepi_arm64_encodeBcond_gen (s : ArmState) (addr : BitVec 64) (cond : BitVec 4) (imm19 : BitVec 19)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeBcond cond imm19)) :
    stepi_arm64 s =
      w .PC (if ConditionHolds cond s then addr + BitVec.signExtend 64 (imm19 ++ 0b00#2)
             else addr + 4#64) s := by
  rw [stepi_arm64_eq_lnsym s addr _ _ h_err h_pc h_fetch (decode_encodeBcond cond imm19) trivial]
  exact stepi_encodeBcond_gen s addr cond imm19 h_err h_pc h_fetch

private theorem bv4_cases (c : BitVec 4) :
    c = 0#4 ∨ c = 1#4 ∨ c = 2#4 ∨ c = 3#4 ∨ c = 4#4 ∨ c = 5#4 ∨ c = 6#4 ∨ c = 7#4 ∨
    c = 8#4 ∨ c = 9#4 ∨ c = 10#4 ∨ c = 11#4 ∨ c = 12#4 ∨ c = 13#4 ∨ c = 14#4 ∨ c = 15#4 := by
  revert c; decide

/-- For every real condition code (`cond < 14`), XOR with `1` (`B.!cond`) is exact logical negation. -/
theorem conditionHolds_invert (cond : BitVec 4) (h14 : cond ≠ 14#4) (h15 : cond ≠ 15#4) (s : ArmState) :
    ConditionHolds (cond ^^^ 1#4) s = !ConditionHolds cond s := by
  rcases bv4_cases cond with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [ConditionHolds, lsb]

/-- `+2` word displacement in `imm19` is always in range. -/
theorem signExtend_plus2_imm19 :
    BitVec.signExtend 64 ((2#19 : BitVec 19) ++ (0b00#2 : BitVec 2)) = (8#64 : BitVec 64) := by
  decide



/-- Any decoded word satisfying `IsLnsymNativeInst` steps identically under `stepi_arm64` and `LNSym.stepi`. -/
def NativeWord (w : BitVec 32) : Prop :=
  ∀ ai, decode_raw_inst w = some ai → IsLnsymNativeInst ai

theorem stepi_arm64_eq_stepi_of_native {s : ArmState} {addr : BitVec 64} {w : BitVec 32}
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some w) (h_nat : NativeWord w) :
    stepi_arm64 s = stepi s := by
  cases hd : decode_raw_inst w with
  | none =>
    simp only [stepi_arm64, stepi, h_err, h_pc, h_fetch, hd, read_err, read_pc]
  | some ai =>
    exact stepi_arm64_eq_lnsym s addr w ai h_err h_pc h_fetch hd (h_nat ai hd)

/-! ### 3.1 Generic Native ARMv8-A Stepper (Shared by Unmodified `LNSym` and `stepi_arm64`) -/

/-- Bundles agreement with unmodified `LNSym.stepi` on every `NativeWord`.
Both `stepi` (unmodified `LNSym`) and `stepi_arm64` satisfy this; every branch, CU check,
compare/test, `MOVZ`/`MOVK`, and `RET` in our compiler is `NativeWord`! -/
structure Arm64NativeStepper (stepFn : ArmState → ArmState) : Prop where
  step_eq : ∀ {s addr w}, r .ERR s = .None → r .PC s = addr →
    fetch_inst addr s = some w → NativeWord w → stepFn s = stepi s

theorem lnsymNativeStepper : Arm64NativeStepper stepi :=
  ⟨fun _ _ _ _ => rfl⟩

theorem arm64NativeStepper : Arm64NativeStepper stepi_arm64 :=
  ⟨fun h1 h2 h3 hn => stepi_arm64_eq_stepi_of_native h1 h2 h3 hn⟩

/-- Zero-extended 12-bit immediate equals `BitVec.ofInt 64 (n : Int)` for `n < 4096`. -/
theorem zeroExtend_ofNat12_eq_ofInt (n : Nat) (hn : n < 4096) :
    BitVec.zeroExtend 64 (BitVec.ofNat 12 n) = BitVec.ofInt 64 (n : Int) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt]
  have h1 : n % 4096 = n := Nat.mod_eq_of_lt (by omega)
  rw [h1]
  have h2 : ((n : Int) % (2 ^ 64 : Nat)).toNat = n := by
    have : (n : Int) % (2 ^ 64 : Nat) = (n : Int) := Int.emod_eq_of_lt (by omega) (by
      exact_mod_cast (by omega : (n : Int) < (2 ^ 64 : Nat)))
    rw [this]; rfl
  rw [h2]
  exact Nat.mod_eq_of_lt (by omega)

theorem r_err_write_pstate (ps : PState) (s : ArmState) :
    r .ERR (write_pstate ps s) = r .ERR s := by
  simp [write_pstate, r_of_w_different]

theorem r_pc_write_pstate (ps : PState) (s : ArmState) :
    r .PC (write_pstate ps s) = r .PC s := by
  simp [write_pstate, r_of_w_different]

theorem r_gpr_write_pstate (reg : BitVec 5) (ps : PState) (s : ArmState) :
    r (.GPR reg) (write_pstate ps s) = r (.GPR reg) s := by
  simp [write_pstate, r_of_w_different]

theorem read_flag_Z_write_pstate (ps : PState) (s : ArmState) :
    read_flag .Z (write_pstate ps s) = ps.z := by
  simp [read_flag, write_pstate, r_of_w_same, r_of_w_different]

theorem read_flag_N_write_pstate (ps : PState) (s : ArmState) :
    read_flag .N (write_pstate ps s) = ps.n := by
  simp [read_flag, write_pstate, r_of_w_same, r_of_w_different]

theorem read_flag_V_write_pstate (ps : PState) (s : ArmState) :
    read_flag .V (write_pstate ps s) = ps.v := by
  simp [read_flag, write_pstate, r_of_w_same]

theorem read_flag_C_write_pstate (ps : PState) (s : ArmState) :
    read_flag .C (write_pstate ps s) = ps.c := by
  simp [read_flag, write_pstate, r_of_w_same, r_of_w_different]

/-- `Arm64.jmpCondToArmCond` and `SuperInsnArm64.jmpCondToArmCond` agree on every constructor. -/
theorem jmpCondToArmCond_eq_super (c : JmpCond) :
    Trjitt.Emit.Arm64.jmpCondToArmCond c = Trjitt.Emit.SuperInsnArm64.jmpCondToArmCond c := by
  cases c <;> rfl

/-- Exact 1-CU `Int64` subtraction in `BitVec 64`. -/
theorem int64_sub_one_toBitVec (cu : Int64) :
    (cu - 1).toBitVec = cu.toBitVec - (1#64 : BitVec 64) := by
  simp

/-- Exact `cost`-CU `Int64` subtraction in `BitVec 64` for `cost < 4096`. -/
theorem int64_sub_nat_toBitVec (cu : Int64) (cost : Nat) (hcost : cost < 4096) :
    (cu - Int64.ofInt (cost : Int)).toBitVec =
      cu.toBitVec - BitVec.zeroExtend 64 (BitVec.ofNat 12 cost) := by
  rw [zeroExtend_ofNat12_eq_ofInt cost hcost]
  simp

/-- `CMP Xn, #0; B.GT` holds iff `0 < x.toInt`. -/
theorem conditionHolds_gt_zero_iff (x : BitVec 64) (s : ArmState) :
    ConditionHolds Cond.gt
      (write_pstate (AddWithCarry x (~~~(BitVec.zeroExtend 64 (0#12 : BitVec 12))) 1#1).snd s) =
    decide (0 < x.toInt) := by
  have hz : BitVec.zeroExtend 64 (0#12 : BitVec 12) = (0#64 : BitVec 64) := by decide
  rw [hz]
  have h1 : extractLsb' 1 3 Cond.gt = 0b110#3 := by decide
  have h2 : ¬ (lsb Cond.gt 0 = 1#1) := by decide
  simp only [ConditionHolds, h1, h2, false_and, ↓reduceIte,
    read_flag_Z_write_pstate, read_flag_N_write_pstate, read_flag_V_write_pstate]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  simpa [BitVec.slt] using addWithCarry_sub_gt_iff (by omega : 1 ≤ 64) x 0

section NativeStepperLemmas

variable {stepFn : ArmState → ArmState} (S : Arm64NativeStepper stepFn)
include S

/-- Single-step `B imm26` over any `Arm64NativeStepper`. -/
theorem stepper_B (s : ArmState) (addr : BitVec 64) (d : Int) (hd : BranchDispInRange 26 d)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeB (BitVec.ofInt 26 d))) :
    stepFn s = w .PC (addr + BitVec.ofInt 64 (4 * d)) s := by
  rw [S.step_eq h_err h_pc h_fetch (fun _ h => by rw [decode_encodeB] at h; cases h; trivial)]
  rw [stepi_encodeB s addr (BitVec.ofInt 26 d) h_err h_pc h_fetch]
  rw [signExtend_branchDisp_append_00 26 (by omega) (by omega) _ hd]

/-- Single-step `SUB Xd, Xn, #imm12` (`sh = 0`) over any `Arm64NativeStepper`. -/
theorem stepper_SUB_imm (s : ArmState) (addr : BitVec 64) (rd rn : BitVec 5) (imm12 : BitVec 12)
    (h_rd : rd ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeSubImm64 rd rn imm12 0#1)) :
    stepFn s = w (.GPR rd) (r (.GPR rn) s - BitVec.zeroExtend 64 imm12) (w .PC (addr + 4#64) s) := by
  rw [S.step_eq h_err h_pc h_fetch (fun _ h => by rw [decode_encodeSubImm64] at h; cases h; trivial)]
  exact stepi_encodeSubImm64 s addr rd rn imm12 h_rd h_err h_pc h_fetch

/-- Single-step `CMP Xn, #imm12` over any `Arm64NativeStepper`. -/
theorem stepper_CMP_imm (s : ArmState) (addr : BitVec 64) (rn : BitVec 5) (imm12 : BitVec 12)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeCmpImm64 rn imm12)) :
    stepFn s = write_pstate (AddWithCarry (r (.GPR rn) s) (~~~(BitVec.zeroExtend 64 imm12)) 1#1).snd
      (w .PC (addr + 4#64) s) := by
  rw [S.step_eq h_err h_pc h_fetch (fun _ h => by rw [decode_encodeSubsImm64] at h; cases h; trivial)]
  exact Trjitt.Emit.MemAndCallSim.stepi_encodeCmpImm64 s addr rn imm12 h_err h_pc h_fetch

/-- Single-step `B.GT #2` over any `Arm64NativeStepper`. -/
theorem stepper_BGT_2 (s : ArmState) (addr : BitVec 64)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeBcond Cond.gt 2#19)) :
    stepFn s = w .PC (if ConditionHolds Cond.gt s then addr + 8#64 else addr + 4#64) s := by
  rw [S.step_eq h_err h_pc h_fetch (fun _ h => by rw [decode_encodeBcond] at h; cases h; trivial)]
  rw [stepi_encodeBcond_gen s addr Cond.gt 2#19 h_err h_pc h_fetch]
  have hse : BitVec.signExtend 64 ((2#19 : BitVec 19) ++ (0b00#2 : BitVec 2)) = (8#64 : BitVec 64) := by decide
  rw [hse]

/-- Single-step `MOVZ Xd, #imm16` (`hw = 0`) over any `Arm64NativeStepper`. -/
theorem stepper_MOVZ (s : ArmState) (addr : BitVec 64) (rd : BitVec 5) (imm16 : BitVec 16)
    (h_rd : rd ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeMovz64 rd imm16 0#2)) :
    stepFn s = w (.GPR rd) (BitVec.ofNat 64 imm16.toNat) (w .PC (addr + 4#64) s) := by
  rw [S.step_eq h_err h_pc h_fetch (fun _ h => by rw [decode_encodeMovz64] at h; cases h; trivial)]
  rw [stepi_encodeMovz64 s addr rd imm16 0#2 h_rd h_err h_pc h_fetch]
  have h0 : ((0#2 : BitVec 2) ++ (0b0000#4 : BitVec 4)).toNat = 0 := by decide
  rw [h0]
  have hp : BitVec.partInstall 0 16 imm16 (BitVec.zero 64) = BitVec.ofNat 64 imm16.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.partInstall, BitVec.toNat_ofNat, Nat.mod_eq_of_lt imm16.isLt]
  rw [hp]
  exact w_of_w_commute (fun h => StateField.noConfusion h)

/-- Single-step `RET X30` over any `Arm64NativeStepper`. -/
theorem stepper_RET (s : ArmState) (addr : BitVec 64)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeRet 30#5)) :
    stepFn s = w .PC (r (.GPR 30#5) s) s := by
  rw [S.step_eq h_err h_pc h_fetch (fun _ h => by rw [decode_encodeRet] at h; cases h; trivial)]
  exact stepi_encodeRet s addr 30#5 h_err h_pc h_fetch


omit S in
/-- Every `JmpCond` maps to a real ARMv8-A condition code (`< 14`). -/
theorem jmpCondToArmCond_ne_14_15 (cond : JmpCond) :
    jmpCondToArmCond cond ≠ 14#4 ∧ jmpCondToArmCond cond ≠ 15#4 := by
  cases cond <;> decide

end NativeStepperLemmas

/-! ### 3.2 Compare/Test Step Lemmas and `evalJcc32` / `evalJcc64` Flag Bridges -/

/-- Frame-preserving transition from `s` to `s'` with exact PC `pc'` and all GPRs, `ERR`, `program`, `mem` preserved. -/
structure GprPcFrame (s s' : ArmState) (pc' : BitVec 64) : Prop where
  err  : r .ERR s' = .None
  pc   : r .PC s' = pc'
  gpr  : ∀ reg : BitVec 5, r (.GPR reg) s' = r (.GPR reg) s
  prog : s'.program = s.program
  mem  : s'.mem = s.mem

theorem GprPcFrame.refl (s : ArmState) (h_err : r .ERR s = .None) :
    GprPcFrame s s (r .PC s) :=
  ⟨h_err, rfl, fun _ => rfl, rfl, rfl⟩

theorem GprPcFrame.trans {s s₁ s₂ : ArmState} {pc₁ pc₂ : BitVec 64}
    (h1 : GprPcFrame s s₁ pc₁) (h2 : GprPcFrame s₁ s₂ pc₂) :
    GprPcFrame s s₂ pc₂ :=
  ⟨h2.err, h2.pc, fun reg => (h2.gpr reg).trans (h1.gpr reg), h2.prog.trans h1.prog, h2.mem.trans h1.mem⟩

theorem GprPcFrame.fetch {s s' : ArmState} {pc pc' : BitVec 64} {w : BitVec 32}
    (h : GprPcFrame s s' pc') (hf : fetch_inst pc s = some w) (haddr : pc' = pc) :
    fetch_inst pc' s' = some w := by
  subst haddr
  rw [fetch_inst_from_program, h.prog, ← fetch_inst_from_program]
  exact hf

/-- `UInt64.toUInt32` corresponds to 32-bit truncation of the underlying `BitVec 64`. -/
theorem uint64_toUInt32_toBitVec (a : UInt64) :
    a.toUInt32.toBitVec = BitVec.setWidth 32 a.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  exact UInt64.toNat_toUInt32 a

/-- `Int32.ofUInt32` signed value equals the 32-bit signed interpretation of the truncated `BitVec`. -/
theorem int32_ofUInt32_toInt (a : UInt64) :
    (Int32.ofUInt32 a.toUInt32).toInt = (BitVec.setWidth 32 a.toBitVec).toInt := by
  rw [← uint64_toUInt32_toBitVec]
  rfl

/-- Pure-kernel 32-bit `CMP Wn, Wm` bridge for all 10 non-`.set` sBPF `JmpCond`s. -/
theorem conditionHolds_cmp32_eq_evalJcc32 (cond : JmpCond) (hnotset : cond ≠ .set)
    (x y : BitVec 64) (s : ArmState) :
    ConditionHolds (jmpCondToArmCond cond)
      (write_pstate (AddWithCarry (BitVec.setWidth 32 x) (~~~(BitVec.setWidth 32 y)) 1#1).snd s) =
      evalJcc32 cond (UInt64.ofBitVec x) (UInt64.ofBitVec y) := by
  let x32 := BitVec.setWidth 32 x
  let y32 := BitVec.setWidth 32 y
  have hcast : ∀ z : BitVec 64, (UInt64.ofBitVec z).toUInt32.toBitVec = BitVec.setWidth 32 z := by
    intro z; rw [uint64_toUInt32_toBitVec, UInt64.toBitVec_ofBitVec]
  cases cond with
  | set => exact absurd rfl hnotset
  | eq =>
    have h1 : extractLsb' 1 3 Cond.eq = 0b000#3 := by decide
    have h2 : ¬ (lsb Cond.eq 0 = 1#1) := by decide
    simp only [jmpCondToArmCond, ConditionHolds, read_flag_Z_write_pstate, h1, h2,
      false_and, ↓reduceIte, evalJcc32]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, addWithCarry_sub_z_iff, beq_iff_eq, ← UInt32.toBitVec_inj, hcast]
  | ne =>
    have h1 : extractLsb' 1 3 Cond.ne = 0b000#3 := by decide
    have h23 : lsb Cond.ne 0 = 1#1 ∧ Cond.ne ≠ 0b1111#4 := by decide
    simp only [jmpCondToArmCond, ConditionHolds, read_flag_Z_write_pstate, h1, h23,
      true_and, ne_eq, not_false_eq_true, ↓reduceIte, evalJcc32]
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne, ne_eq, addWithCarry_sub_z_iff,
      ← UInt32.toBitVec_inj, hcast]
  | gt =>
    have h1 : extractLsb' 1 3 Cond.hi = 0b100#3 := by decide
    have h2 : ¬ (lsb Cond.hi 0 = 1#1) := by decide
    simp only [jmpCondToArmCond, ConditionHolds, read_flag_C_write_pstate, read_flag_Z_write_pstate,
      h1, h2, false_and, ↓reduceIte, evalJcc32]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, addWithCarry_sub_hi_iff, BitVec.ult, hcast]
    change y32.toNat < x32.toNat ↔ y32.toNat < x32.toNat
    rfl
  | ge =>
    have h1 : extractLsb' 1 3 Cond.cs = 0b001#3 := by decide
    have h2 : ¬ (lsb Cond.cs 0 = 1#1) := by decide
    simp only [jmpCondToArmCond, ConditionHolds, read_flag_C_write_pstate, h1, h2,
      false_and, ↓reduceIte, evalJcc32]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, addWithCarry_sub_c_iff, BitVec.le_def, hcast]
    change y32.toNat ≤ x32.toNat ↔ y32.toNat ≤ x32.toNat
    rfl
  | lt =>
    have h1 : extractLsb' 1 3 Cond.cc = 0b001#3 := by decide
    have h23 : lsb Cond.cc 0 = 1#1 ∧ Cond.cc ≠ 0b1111#4 := by decide
    simp only [jmpCondToArmCond, ConditionHolds, read_flag_C_write_pstate, h1, h23,
      true_and, ne_eq, not_false_eq_true, ↓reduceIte, evalJcc32]
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      addWithCarry_sub_c_iff, BitVec.le_def, hcast]
    change ¬ (y32.toNat ≤ x32.toNat) ↔ x32.toNat < y32.toNat
    omega
  | le =>
    have h1 : extractLsb' 1 3 Cond.ls = 0b100#3 := by decide
    have h23 : lsb Cond.ls 0 = 1#1 ∧ Cond.ls ≠ 0b1111#4 := by decide
    simp only [jmpCondToArmCond, ConditionHolds, read_flag_C_write_pstate, read_flag_Z_write_pstate,
      h1, h23, true_and, ne_eq, not_false_eq_true, ↓reduceIte, evalJcc32]
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, addWithCarry_sub_hi_iff, BitVec.ult,
      decide_eq_true_eq, hcast]
    change ¬ (y32.toNat < x32.toNat) ↔ x32.toNat ≤ y32.toNat
    omega
  | sgt =>
    have h1 : extractLsb' 1 3 Cond.gt = 0b110#3 := by decide
    have h2 : ¬ (lsb Cond.gt 0 = 1#1) := by decide
    simp only [jmpCondToArmCond, ConditionHolds, read_flag_N_write_pstate, read_flag_V_write_pstate,
      read_flag_Z_write_pstate, h1, h2, false_and, ↓reduceIte, evalJcc32]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, addWithCarry_sub_gt_iff (by omega : 1 ≤ 32), BitVec.slt,
      int32_ofUInt32_toInt, hcast]
  | sge =>
    have h1 : extractLsb' 1 3 Cond.ge = 0b101#3 := by decide
    have h2 : ¬ (lsb Cond.ge 0 = 1#1) := by decide
    simp only [jmpCondToArmCond, ConditionHolds, read_flag_N_write_pstate, read_flag_V_write_pstate,
      h1, h2, false_and, ↓reduceIte, evalJcc32]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, addWithCarry_sub_n_eq_v_iff (by omega : 1 ≤ 32), BitVec.sle,
      int32_ofUInt32_toInt, hcast]
  | slt =>
    have h1 : extractLsb' 1 3 Cond.lt = 0b101#3 := by decide
    have h23 : lsb Cond.lt 0 = 1#1 ∧ Cond.lt ≠ 0b1111#4 := by decide
    simp only [jmpCondToArmCond, ConditionHolds, read_flag_N_write_pstate, read_flag_V_write_pstate,
      h1, h23, true_and, ne_eq, not_false_eq_true, ↓reduceIte, evalJcc32]
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not,
      addWithCarry_sub_n_eq_v_iff (by omega : 1 ≤ 32), BitVec.sle, decide_eq_true_eq,
      int32_ofUInt32_toInt, hcast]
    omega
  | sle =>
    have h1 : extractLsb' 1 3 Cond.le = 0b110#3 := by decide
    have h23 : lsb Cond.le 0 = 1#1 ∧ Cond.le ≠ 0b1111#4 := by decide
    simp only [jmpCondToArmCond, ConditionHolds, read_flag_N_write_pstate, read_flag_V_write_pstate,
      read_flag_Z_write_pstate, h1, h23, true_and, ne_eq, not_false_eq_true, ↓reduceIte, evalJcc32]
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not,
      addWithCarry_sub_gt_iff (by omega : 1 ≤ 32), BitVec.slt, decide_eq_true_eq,
      int32_ofUInt32_toInt, hcast]
    omega

/-- Pure-kernel 32-bit `TST Wn, Wm` (`ANDS WZR, Wn, Wm`) Z-flag bridge for `.set`. -/
theorem conditionHolds_tst32_eq_evalJcc32_set (x y : BitVec 64) (s : ArmState) :
    ConditionHolds Cond.ne
      (write_pstate (DPR.logical_shifted_reg_update_pstate (BitVec.setWidth 32 (x &&& y))) s) =
      evalJcc32 .set (UInt64.ofBitVec x) (UInt64.ofBitVec y) := by
  have h1 : extractLsb' 1 3 Cond.ne = 0b000#3 := by decide
  have h23 : lsb Cond.ne 0 = 1#1 ∧ Cond.ne ≠ 0b1111#4 := by decide
  simp only [ConditionHolds, read_flag_Z_write_pstate, DPR.logical_shifted_reg_update_pstate,
    make_pstate, h1, h23, true_and, ne_eq, not_false_eq_true, ↓reduceIte, evalJcc32]
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne, ne_eq, zero_flag_spec_eq_one_iff,
    ← UInt32.toBitVec_inj, UInt32.toBitVec_and, UInt32.toBitVec_zero, uint64_toUInt32_toBitVec,
    UInt64.toBitVec_ofBitVec, UInt64.toBitVec_and, BitVec.setWidth_and]

section CompareStepLemmas

variable {stepFn : ArmState → ArmState} (S : Arm64NativeStepper stepFn)
include S

omit S in
private theorem bv_trunc32_read_gpr (rn : BitVec 5) (s : ArmState) :
    read_gpr_zr 32 rn s = if rn = 31#5 then (0#32 : BitVec 32) else BitVec.setWidth 32 (r (.GPR rn) s) := by
  simp [read_gpr_zr, read_gpr]

/-- Single-step `CMP Xn, Xm` (`rn, rm ≠ 31#5`) over any `Arm64NativeStepper`. -/
theorem stepper_CMP_reg64 (s : ArmState) (addr : BitVec 64) (rn rm : BitVec 5)
    (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeCmpReg64 rn rm)) :
    stepFn s = write_pstate (AddWithCarry (r (.GPR rn) s) (~~~(r (.GPR rm) s)) 1#1).snd
      (w .PC (addr + 4#64) s) := by
  rw [S.step_eq h_err h_pc h_fetch (fun _ h => by rw [decode_encodeSubsReg64] at h; cases h; trivial)]
  exact stepi_encodeCmpReg64 s addr rn rm h_rn h_rm h_err h_pc h_fetch

/-- Single-step `TST Xn, Xm` (`rn, rm ≠ 31#5`) over any `Arm64NativeStepper`. -/
theorem stepper_TST_reg64 (s : ArmState) (addr : BitVec 64) (rn rm : BitVec 5)
    (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeTstReg64 rn rm)) :
    stepFn s = write_pstate (DPR.logical_shifted_reg_update_pstate (r (.GPR rn) s &&& r (.GPR rm) s))
      (w .PC (addr + 4#64) s) := by
  rw [S.step_eq h_err h_pc h_fetch (fun _ h => by rw [decode_encodeAndsReg64] at h; cases h; trivial)]
  exact SuperInsnArm64.stepi_encodeTstReg64 s addr rn rm h_rn h_rm h_err h_pc h_fetch

/-- Single-step 32-bit `CMP Wn, Wm` (`rn, rm ≠ 31#5`) over any `Arm64NativeStepper`. -/
theorem stepper_CMP_reg32 (s : ArmState) (addr : BitVec 64) (rn rm : BitVec 5)
    (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeCmpReg32 rn rm)) :
    stepFn s = write_pstate (AddWithCarry (BitVec.setWidth 32 (r (.GPR rn) s))
        (~~~(BitVec.setWidth 32 (r (.GPR rm) s))) 1#1).snd (w .PC (addr + 4#64) s) := by
  rw [S.step_eq h_err h_pc h_fetch (fun _ h => by rw [decode_encodeSubsReg32] at h; cases h; trivial)]
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch
    (decode_encodeSubsReg32 31#5 rn rm 0#2 0#6)]
  dsimp only [exec_inst, DPR.exec_add_sub_shifted_reg, decode_shift, shift_reg]
  have h1 : ¬ (0#2 = 0b11#2) := by decide
  have h2 : ¬ ((0#1 : BitVec 1) = 1#1) := by decide
  simp only [h1, h2, false_and, ↓reduceIte,
    BitVec.toNat_ofNat, Nat.zero_mod, BitVec.shiftLeft_zero, write_pc, read_pc, h_pc]
  simp [read_gpr_zr, read_gpr, h_rn, h_rm, write_gpr_zr]

/-- Single-step 32-bit `TST Wn, Wm` (`rn, rm ≠ 31#5`) over any `Arm64NativeStepper`. -/
theorem stepper_TST_reg32 (s : ArmState) (addr : BitVec 64) (rn rm : BitVec 5)
    (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeTstReg32 rn rm)) :
    stepFn s = write_pstate (DPR.logical_shifted_reg_update_pstate
        (BitVec.setWidth 32 (r (.GPR rn) s &&& r (.GPR rm) s))) (w .PC (addr + 4#64) s) := by
  rw [S.step_eq h_err h_pc h_fetch (fun _ h => by rw [decode_encodeAndsReg32] at h; cases h; trivial)]
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch
    (decode_encodeAndsReg32 31#5 rn rm 0#2 0#6)]
  dsimp only [exec_inst, DPR.exec_logical_shifted_reg, DPR.decode_op,
    DPR.exec_logical_shifted_reg_op, decode_shift, shift_reg]
  have hsf : ¬ ((0#1 : BitVec 1) = 1#1) := by decide
  simp only [hsf, false_and, ↓reduceIte,
    BitVec.toNat_ofNat, Nat.zero_mod, BitVec.shiftLeft_zero, write_pc, read_pc, h_pc]
  simp [read_gpr_zr, read_gpr, h_rn, h_rm, write_gpr_zr, BitVec.setWidth_and]

/-- Single-step `MOV Xd, Xn` (`rd, rn ≠ 31#5`) over any `Arm64NativeStepper`. -/
theorem stepper_MOV_reg64 (s : ArmState) (addr : BitVec 64) (rd rn : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeMovReg64 rd rn)) :
    stepFn s = w (.GPR rd) (r (.GPR rn) s) (w .PC (addr + 4#64) s) := by
  rw [S.step_eq h_err h_pc h_fetch (fun _ h => by rw [decode_encodeOrrReg64] at h; cases h; trivial)]
  exact stepi_encodeMovReg64 s addr rd rn h_rd h_rn h_err h_pc h_fetch


/-- Straight-line native word: `NativeWord` whose `LNSym.stepi` advances `PC` by 4
while preserving `ERR = .None` and `program`. -/
def IsStraightLineWord (w : BitVec 32) : Prop :=
  NativeWord w ∧
  ∀ (st : ArmState) (addr : BitVec 64), r .ERR st = .None → r .PC st = addr →
    fetch_inst addr st = some w →
    r .PC (stepi st) = addr + 4#64 ∧ r .ERR (stepi st) = .None ∧ (stepi st).program = st.program

/-- Structural `n`-step iteration of `stepFn` (mirrors `_root_.run`'s recursion). -/
def runSteps (stepFn : ArmState → ArmState) : Nat → ArmState → ArmState
  | 0, s => s
  | n + 1, s => runSteps stepFn n (stepFn s)

omit S in
/-- Iteration commutes with a leading step: `runSteps f n (f s) = f (runSteps f n s)`. -/
theorem runSteps_comm (stepFn : ArmState → ArmState) (n : Nat) (s : ArmState) :
    runSteps stepFn n (stepFn s) = stepFn (runSteps stepFn n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih => exact ih (stepFn s)

omit S in
/-- Iteration commutes with a single trailing step: `runSteps f (n + 1) s = f (runSteps f n s)`. -/
theorem runSteps_add_one (stepFn : ArmState → ArmState) (n : Nat) (s : ArmState) :
    runSteps stepFn (n + 1) s = stepFn (runSteps stepFn n s) :=
  runSteps_comm stepFn n s

/-- **Native Straight-Line Iteration Theorem (`stepFn_iter_eq_lnsym_run`):**
For ANY list of straight-line native words loaded at `base`, iterating `stepFn` `words.length`
times from `s` produces the **exact same `ArmState`** as unmodified `LNSym.run words.length s`! -/
theorem stepFn_iter_eq_lnsym_run (words : List (BitVec 32)) (h_sl : ∀ w ∈ words, IsStraightLineWord w) :
    ∀ (s : ArmState) (base : BitVec 64),
      r .ERR s = .None → r .PC s = base →
      ProgramLoadedAt s base words →
      runSteps stepFn words.length s = _root_.run words.length s := by
  induction words with
  | nil => intro s base _ _ _; rfl
  | cons w ws ih =>
    intro s base h_err h_pc h_prog
    have hf : fetch_inst base s = some w := h_prog.fetch_zero
    obtain ⟨h_nat, h_step⟩ := h_sl w (List.mem_cons_self ..)
    have hs1 : stepFn s = stepi s := S.step_eq h_err h_pc hf h_nat
    obtain ⟨h1_pc, h1_err, h1_prog⟩ := h_step s base h_err h_pc hf
    have hrun1 : _root_.run (ws.length + 1) s = _root_.run ws.length (stepi s) := rfl
    have hiter1 : runSteps stepFn (ws.length + 1) s = runSteps stepFn ws.length (stepFn s) := rfl
    simp only [List.length_cons]
    rw [hiter1, hs1, hrun1]
    refine ih (fun w' hw' => h_sl w' (List.mem_cons_of_mem w hw')) (stepi s) (base + 4#64) h1_err h1_pc ?_
    intro i hi
    have haddr : base + 4#64 + BitVec.ofNat 64 (4 * i) = base + BitVec.ofNat 64 (4 * (i + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [haddr, fetch_inst_from_program, h1_prog, ← fetch_inst_from_program]
    have hp := h_prog.fetch_at (i + 1) (by simp; omega)
    rwa [List.getElem_cons_succ] at hp

omit S in
private theorem isStraightLineWord_movz (rd : BitVec 5) (h : BitVec 16) (hw : BitVec 2)
    (h_rd : rd ≠ 31#5) : IsStraightLineWord (encodeMovz64 rd h hw) := by
  refine ⟨fun _ h' => by rw [decode_encodeMovz64] at h'; cases h'; trivial, ?_⟩
  intro st addr' herr hpc hfetch
  rw [stepi_encodeMovz64 st addr' rd h hw h_rd herr hpc hfetch]
  simp [r_of_w_different, r_of_w_same, herr, w_program]

omit S in
private theorem isStraightLineWord_movk (rd : BitVec 5) (h : BitVec 16) (hw : BitVec 2)
    (h_rd : rd ≠ 31#5) : IsStraightLineWord (encodeMovk64 rd h hw) := by
  refine ⟨fun _ h' => by rw [decode_encodeMovk64] at h'; cases h'; trivial, ?_⟩
  intro st addr' herr hpc hfetch
  rw [stepi_encodeMovk64 st addr' rd h hw h_rd herr hpc hfetch]
  simp [r_of_w_different, r_of_w_same, herr, w_program]

/-- Run `emitMovImm64 rd imm` (`rd ≠ 31#5`) over any `Arm64NativeStepper`, preserving all other GPRs. -/
theorem stepper_run_movImm64 (rd : BitVec 5) (imm : UInt64) (h_rd : rd ≠ 31#5)
    (s : ArmState) (addr : BitVec 64)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_prog : ProgramLoadedAt s addr (emitMovImm64 rd imm)) :
    let s' := runSteps stepFn (emitMovImm64 rd imm).length s
    r .ERR s' = .None ∧
    r .PC s' = addr + BitVec.ofNat 64 (4 * (emitMovImm64 rd imm).length) ∧
    r (.GPR rd) s' = BitVec.ofNat 64 imm.toNat ∧
    (∀ reg : BitVec 5, reg ≠ rd → r (.GPR reg) s' = r (.GPR reg) s) ∧
    s'.program = s.program ∧
    s'.mem = s.mem := by
  have hmz := isStraightLineWord_movz rd (BitVec.ofNat 16 (imm.toNat % 65536)) 0#2 h_rd
  have hmk1 := isStraightLineWord_movk rd (BitVec.ofNat 16 ((imm.toNat / 65536) % 65536)) 1#2 h_rd
  have hmk2 := isStraightLineWord_movk rd (BitVec.ofNat 16 ((imm.toNat / 4294967296) % 65536)) 2#2 h_rd
  have hmk3 := isStraightLineWord_movk rd (BitVec.ofNat 16 ((imm.toNat / 281474976710656) % 65536)) 3#2 h_rd
  have hsl : ∀ w ∈ emitMovImm64 rd imm, IsStraightLineWord w := by
    intro w hw
    unfold emitMovImm64 at hw
    dsimp only at hw
    split at hw <;> split at hw <;> split at hw <;>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    all_goals
      first
      | (rcases hw with ((rfl | rfl) | rfl) | rfl <;> assumption)
      | (rcases hw with (rfl | rfl) | rfl <;> assumption)
      | (rcases hw with rfl | rfl <;> assumption)
      | (rcases hw with rfl <;> assumption)
  rw [stepFn_iter_eq_lnsym_run (S := S) (words := emitMovImm64 rd imm) hsl s addr h_err h_pc h_prog]
  exact emitMovImm64_pure_lnsym_sound rd imm s addr h_rd h_err h_pc h_prog

end CompareStepLemmas

/-! ### 3.3 Pure-ALU Straight-Line Wrappers & Compare/Fused-Branch Sequence Simulators -/

section AluStraightLine

variable {stepFn : ArmState → ArmState} (S : Arm64NativeStepper stepFn)
include S

omit S in
private theorem sl_of_gpr_pc {word : BitVec 32} (h_nat : NativeWord word)
    (h_step : ∀ (st : ArmState) (addr : BitVec 64), r .ERR st = .None → r .PC st = addr →
      fetch_inst addr st = some word →
      (∃ rd val, stepi st = w (.GPR rd) val (w .PC (addr + 4#64) st)) ∨
      (∃ rd val, stepi st = w .PC (addr + 4#64) (w (.GPR rd) val st))) :
    IsStraightLineWord word := by
  refine ⟨h_nat, ?_⟩
  intro st addr herr hpc hf
  rcases h_step st addr herr hpc hf with ⟨rd, val, h⟩ | ⟨rd, val, h⟩ <;> rw [h] <;>
    simp [r_of_w_different, r_of_w_same, herr, w_program]

omit S in
private theorem sl_add64 (rd rn rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    IsStraightLineWord (encodeAddReg64 rd rn rm) :=
  sl_of_gpr_pc (fun _ h => by rw [decode_encodeAddReg64] at h; cases h; trivial)
    (fun st a h1 h2 h3 => Or.inl ⟨rd, _, stepi_encodeAddReg64 st a rd rn rm h_rd h_rn h_rm h1 h2 h3⟩)

omit S in
private theorem sl_sub64 (rd rn rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    IsStraightLineWord (encodeSubReg64 rd rn rm) :=
  sl_of_gpr_pc (fun _ h => by rw [decode_encodeSubReg64] at h; cases h; trivial)
    (fun st a h1 h2 h3 => Or.inl ⟨rd, _, stepi_encodeSubReg64 st a rd rn rm h_rd h_rn h_rm h1 h2 h3⟩)

omit S in
private theorem sl_mul64 (rd rn rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    IsStraightLineWord (encodeMul64 rd rn rm) :=
  sl_of_gpr_pc (fun _ h => by rw [decode_encodeMadd64] at h; cases h; exact ⟨by simp, by simp⟩)
    (fun st a h1 h2 h3 => Or.inr ⟨rd, _, stepi_encodeMul64 st a rd rn rm h_rd h_rn h_rm h1 h2 h3⟩)

omit S in
private theorem sl_orr64 (rd rn rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    IsStraightLineWord (encodeOrrReg64 rd rn rm) :=
  sl_of_gpr_pc (fun _ h => by rw [decode_encodeOrrReg64] at h; cases h; trivial)
    (fun st a h1 h2 h3 => Or.inl ⟨rd, _, stepi_encodeOrrReg64 st a rd rn rm h_rd h_rn h_rm h1 h2 h3⟩)

omit S in
private theorem sl_and64 (rd rn rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    IsStraightLineWord (encodeAndReg64 rd rn rm) :=
  sl_of_gpr_pc (fun _ h => by rw [decode_encodeAndReg64] at h; cases h; trivial)
    (fun st a h1 h2 h3 => Or.inl ⟨rd, _, stepi_encodeAndReg64 st a rd rn rm h_rd h_rn h_rm h1 h2 h3⟩)

omit S in
private theorem sl_eor64 (rd rn rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    IsStraightLineWord (encodeEorReg64 rd rn rm) :=
  sl_of_gpr_pc (fun _ h => by rw [decode_encodeEorReg64] at h; cases h; trivial)
    (fun st a h1 h2 h3 => Or.inl ⟨rd, _, stepi_encodeEorReg64 st a rd rn rm h_rd h_rn h_rm h1 h2 h3⟩)

omit S in
private theorem sl_lslv64 (rd rn rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    IsStraightLineWord (encodeLslv64 rd rn rm) :=
  sl_of_gpr_pc (fun _ h => by rw [decode_encodeLslv64] at h; cases h; exact ⟨by simp, by simp⟩)
    (fun st a h1 h2 h3 => Or.inr ⟨rd, _, stepi_encodeLslv64 st a rd rn rm h_rd h_rn h_rm h1 h2 h3⟩)

omit S in
private theorem sl_lsrv64 (rd rn rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    IsStraightLineWord (encodeLsrv64 rd rn rm) :=
  sl_of_gpr_pc (fun _ h => by rw [decode_encodeLsrv64] at h; cases h; exact ⟨by simp, by simp⟩)
    (fun st a h1 h2 h3 => Or.inr ⟨rd, _, stepi_encodeLsrv64 st a rd rn rm h_rd h_rn h_rm h1 h2 h3⟩)

omit S in
private theorem sl_asrv64 (rd rn rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    IsStraightLineWord (encodeAsrv64 rd rn rm) :=
  sl_of_gpr_pc (fun _ h => by rw [decode_encodeAsrv64] at h; cases h; exact ⟨by simp, by simp⟩)
    (fun st a h1 h2 h3 => Or.inr ⟨rd, _, stepi_encodeAsrv64 st a rd rn rm h_rd h_rn h_rm h1 h2 h3⟩)

omit S in
private theorem sl_neg64 (rd rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rm : rm ≠ 31#5) :
    IsStraightLineWord (encodeNegReg64 rd rm) :=
  sl_of_gpr_pc (fun _ h => by rw [decode_encodeSubReg64] at h; cases h; trivial)
    (fun st a h1 h2 h3 => Or.inl ⟨rd, _, stepi_encodeNegReg64 st a rd rm h_rd h_rm h1 h2 h3⟩)

omit S in
private theorem sl_mov64 (rd rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rm : rm ≠ 31#5) :
    IsStraightLineWord (encodeMovReg64 rd rm) :=
  sl_of_gpr_pc (fun _ h => by rw [decode_encodeOrrReg64] at h; cases h; trivial)
    (fun st a h1 h2 h3 => Or.inl ⟨rd, _, stepi_encodeMovReg64 st a rd rm h_rd h_rm h1 h2 h3⟩)

omit S in
private theorem sl_mov32 (rd rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rm : rm ≠ 31#5) :
    IsStraightLineWord (encodeMovReg32 rd rm) :=
  sl_of_gpr_pc (fun _ h => by rw [decode_encodeOrrReg32] at h; cases h; trivial)
    (fun st a h1 h2 h3 => Or.inl ⟨rd, _, stepi_encodeMovReg32 st a rd rm h_rd h_rm h1 h2 h3⟩)

omit S in
private theorem sl_orr64_lsl (rd rn rm : BitVec 5) (imm6 : BitVec 6)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    IsStraightLineWord (encodeOrrReg64 rd rn rm 0#2 imm6) :=
  sl_of_gpr_pc (fun _ h => by rw [decode_encodeOrrReg64] at h; cases h; trivial)
    (fun st a h1 h2 h3 => Or.inl ⟨rd, _, stepi_encodeOrrReg64Lsl st a rd rn rm imm6 h_rd h_rn h_rm h1 h2 h3⟩)

/-- Every word emitted by `emitAlu64Op` for a pure-LNSym ALU op is `IsStraightLineWord`. -/
theorem emitAlu64Op_pure_straightLine (ver : Sbpf.Version) (op : AluOp) (isImm : Bool)
    (rd rsrc : BitVec 5) (trapOff : Int)
    (h_pure : isPureLnsymAluOp64 op = true) (h_rd : rd ≠ 31#5) (h_rsrc : rsrc ≠ 31#5) :
    ∀ w ∈ emitAlu64Op ver op isImm rd rsrc trapOff, IsStraightLineWord w := by
  have htmp2 : xTmp2 ≠ 31#5 := by decide
  have h_add := sl_add64 rd rd rsrc h_rd h_rd h_rsrc
  have h_sub1 := sl_sub64 rd rd rsrc h_rd h_rd h_rsrc
  have h_sub2 := sl_sub64 rd rsrc rd h_rd h_rsrc h_rd
  have h_mul := sl_mul64 rd rd rsrc h_rd h_rd h_rsrc
  have h_orr := sl_orr64 rd rd rsrc h_rd h_rd h_rsrc
  have h_and := sl_and64 rd rd rsrc h_rd h_rd h_rsrc
  have h_eor := sl_eor64 rd rd rsrc h_rd h_rd h_rsrc
  have h_lslv := sl_lslv64 rd rd rsrc h_rd h_rd h_rsrc
  have h_lsrv := sl_lsrv64 rd rd rsrc h_rd h_rd h_rsrc
  have h_asrv := sl_asrv64 rd rd rsrc h_rd h_rd h_rsrc
  have h_neg := sl_neg64 rd rd h_rd h_rd
  have h_mov := sl_mov64 rd rsrc h_rd h_rsrc
  have h_mov32 := sl_mov32 xTmp2 rsrc htmp2 h_rsrc
  have h_orr_lsl := sl_orr64_lsl rd rd xTmp2 32#6 h_rd h_rd htmp2
  cases op with
  | add =>
    intro w hw
    simp only [emitAlu64Op, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst w; exact h_add
  | sub =>
    intro w hw
    simp only [emitAlu64Op] at hw
    split at hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    · subst w; exact h_sub2
    · subst w; exact h_sub1
  | mul =>
    intro w hw
    simp only [emitAlu64Op, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst w; exact h_mul
  | or =>
    intro w hw
    simp only [emitAlu64Op, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst w; exact h_orr
  | and =>
    intro w hw
    simp only [emitAlu64Op, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst w; exact h_and
  | xor =>
    intro w hw
    simp only [emitAlu64Op, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst w; exact h_eor
  | lsh =>
    intro w hw
    simp only [emitAlu64Op, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst w; exact h_lslv
  | rsh =>
    intro w hw
    simp only [emitAlu64Op, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst w; exact h_lsrv
  | arsh =>
    intro w hw
    simp only [emitAlu64Op, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst w; exact h_asrv
  | neg =>
    intro w hw
    simp only [emitAlu64Op, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst w; exact h_neg
  | mov =>
    intro w hw
    simp only [emitAlu64Op, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst w; exact h_mov
  | hor64 =>
    intro w hw
    simp only [emitAlu64Op, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact h_mov32
    · exact h_orr_lsl
  | div | mod | sdiv | smod | uhmul | shmul => simp [isPureLnsymAluOp64] at h_pure

/-- Run `emitAlu64Op` for a pure-LNSym op over any `Arm64NativeStepper` (via `emitAlu64Op_pure_lnsym_sound`). -/
theorem stepper_run_alu64Op_pure (ver : Sbpf.Version) (op : AluOp) (isImm : Bool)
    (h_pure : isPureLnsymAluOp64 op = true) (rd rsrc : BitVec 5) (a b : UInt64) (trapOff : Int)
    (h_rd : rd ≠ 31#5) (h_rsrc : rsrc ≠ 31#5) (h_rd_tmp2 : rd ≠ xTmp2)
    (s : ArmState) (base : BitVec 64)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = base)
    (h_a : r (.GPR rd) s = BitVec.ofNat 64 a.toNat)
    (h_b : r (.GPR rsrc) s = BitVec.ofNat 64 b.toNat)
    (h_prog : ProgramLoadedAt s base (emitAlu64Op ver op isImm rd rsrc trapOff)) :
    ∃ res : UInt64,
      Sbpf.evalAlu64 ver op isImm a b = some res ∧
      let words := emitAlu64Op ver op isImm rd rsrc trapOff
      let s' := runSteps stepFn words.length s
      r .ERR s' = .None ∧
      r .PC s' = base + BitVec.ofNat 64 (4 * words.length) ∧
      r (.GPR rd) s' = BitVec.ofNat 64 res.toNat ∧
      (∀ r' : BitVec 5, r' ≠ rd → r' ≠ xTmp2 → r (.GPR r') s' = r (.GPR r') s) ∧
      s'.program = s.program ∧
      s'.mem = s.mem := by
  dsimp only
  rw [stepFn_iter_eq_lnsym_run (S := S) (words := emitAlu64Op ver op isImm rd rsrc trapOff)
    (emitAlu64Op_pure_straightLine (S := S) ver op isImm rd rsrc trapOff h_pure h_rd h_rsrc) s base h_err h_pc h_prog]
  exact emitAlu64Op_pure_lnsym_sound ver op isImm h_pure rd rsrc a b trapOff s base
    h_rd h_rsrc h_rd_tmp2 h_err h_pc h_a h_b h_prog

end AluStraightLine

#trjitt_verify_axioms signExtend_branchDisp_append_00
#trjitt_verify_axioms int_natAbs_lt_iff
#trjitt_verify_axioms stepi_encodeBcond_gen
#trjitt_verify_axioms stepi_arm64_encodeBcond_gen
#trjitt_verify_axioms conditionHolds_invert
#trjitt_verify_axioms signExtend_plus2_imm19
#trjitt_verify_axioms stepi_arm64_eq_stepi_of_native
#trjitt_verify_axioms lnsymNativeStepper
#trjitt_verify_axioms arm64NativeStepper
#trjitt_verify_axioms zeroExtend_ofNat12_eq_ofInt
#trjitt_verify_axioms jmpCondToArmCond_eq_super
#trjitt_verify_axioms int64_sub_one_toBitVec
#trjitt_verify_axioms int64_sub_nat_toBitVec
#trjitt_verify_axioms conditionHolds_gt_zero_iff
#trjitt_verify_axioms stepper_B
#trjitt_verify_axioms stepper_SUB_imm
#trjitt_verify_axioms stepper_CMP_imm
#trjitt_verify_axioms stepper_BGT_2
#trjitt_verify_axioms stepper_MOVZ
#trjitt_verify_axioms stepper_RET
#trjitt_verify_axioms jmpCondToArmCond_ne_14_15
#trjitt_verify_axioms GprPcFrame.refl
#trjitt_verify_axioms GprPcFrame.trans
#trjitt_verify_axioms GprPcFrame.fetch
#trjitt_verify_axioms uint64_toUInt32_toBitVec
#trjitt_verify_axioms int32_ofUInt32_toInt
#trjitt_verify_axioms conditionHolds_cmp32_eq_evalJcc32
#trjitt_verify_axioms conditionHolds_tst32_eq_evalJcc32_set
#trjitt_verify_axioms stepper_CMP_reg64
#trjitt_verify_axioms stepper_TST_reg64
#trjitt_verify_axioms stepper_CMP_reg32
#trjitt_verify_axioms stepper_TST_reg32
#trjitt_verify_axioms stepper_MOV_reg64
#trjitt_verify_axioms runSteps_comm
#trjitt_verify_axioms runSteps_add_one
#trjitt_verify_axioms stepFn_iter_eq_lnsym_run
#trjitt_verify_axioms stepper_run_movImm64
#trjitt_verify_axioms emitAlu64Op_pure_straightLine
#trjitt_verify_axioms stepper_run_alu64Op_pure

end Trjitt.Emit.Arm64Stepper
