-- SPDX-License-Identifier: Apache-2.0
import Trjitt.SkewReadTouched
import Trjitt.ExportsProved
import Trjitt.Backend.Arm64SkewFull

/-!
# Whole-image ARM64 lazy-read soundness and read-touched row superset

Combines `ExportsProved.image_arm64_skew_lazy_ends` with a deterministic concrete lazy-read
host (`concreteLazyHost C`) whose load callback inspects only the physical region table in
`ArmState` and the capacity map `C : BitVec 64 → BitVec 64`.

Main results:
1. `image_arm64_skew_lazy_touched`: for every verified sBPF program compiled by
   `ExportsProved.compileFor 1` (any `OptPreset`, any layout hint), any return address `site.ra`
   outside `env.code` with stack top `env.stack.base + env.stack.len < site.fb + 192 + 16`, and
   any external account table starting with soft-closed (`ro_len = 0`,
   `TRJITT_EXT_REGION_LAZY_READ`) rows:
   - whole-image native execution reaches a unique clean return `(k, m_ok)` matching
     `Sbpf.runFuel` over the full underlying account bytes (`Reads`,
     `HostReads ... (SkewTableOk C)`, `HostSide`), and
   - every row set `Touched : BitVec 64 → Prop` recording the rows opened by the host callback
     along that run (`TraceTouched`) is a sound superset of all external accounts read by
     `RunReads.runReads`.
2. `image_arm64_skew_lazy_unused_independent`: for any external account `i` that is neither read
   nor written by `Sbpf.runFuel` (derived directly from `¬ runReads` and `¬ runWrites` via
   `runFuel_trunc_of_unused` / `runFuel_replaceExt_of_unused`),
   - running the compiled image under `cutCap C (· = ext[i].vaddr.toBitVec)` completes uniquely
     with the exact same `exitCode`, `remCu`, `haltPc`, `retR0`, and `HostSide` as `vmF`, leaving
     every row of account `i` physically at `len = 0#64` in memory; and
   - under the real lazy host `concreteLazyHost C`, replacing account `i`'s payload with any
     equal-size `ByteArray` produces the exact same `exitCode`, `remCu`, `haltPc`, `retR0`,
     `HostSide`, and non-`i` memory bytes.
3. `image_arm64_skew_lazy_closed_of_untouched`: whenever a `TraceTouched` recording of the real
   lazy host `C`'s run `m_ok` does not touch `ext[i].vaddr.toBitVec`, `m_ok` equals the cut-host
   return state `m_cut` and every row of account `i` stays physically `len = 0#64` in `m_ok`'s
   own memory.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Trjitt.Backend.Arm64SkewWholeTouched

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.RunReads Trjitt.SkewReadTouched Trjitt.ExportsProved
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64SlowMem.LazyReader
open Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64AdequacyBundle Trjitt.Backend.Arm64Driver
open Trjitt.Backend.X64HostOracle (ExtEntry HostLayout HostSide Capacity SkewTableOk Opens Candidate Regions
  Owner span regionOf guestDisjoint)

/-! ## 1. ARM64 oracle determinism on `Live` states -/

theorem br_unmodeled {s : ArmState} {rn : BitVec 5} (herr : r .ERR s = .None)
    (hf : fetch_inst (r .PC s) s = some (encodeBr rn)) : r .ERR (stepi_arm64_ext s) ≠ .None := by
  rw [stepi_arm64_ext_eq_of_fetch_decode s _ _ _ herr rfl hf (decode_encodeBr rn)]
  simp [exec_inst_arm64_ext, exec_inst_arm64_full, exec_inst_arm64, exec_inst,
    BR.exec_uncond_branch_reg, write_err, r_of_w_same]

theorem encodeBr_ne_encodeBlr (a b : BitVec 5) : encodeBr a ≠ encodeBlr b := by
  revert a b; decide

theorem encodeBr_inj {a b : BitVec 5} (h : encodeBr a = encodeBr b) : a = b := by
  have key : ∀ x : BitVec 5, extractLsb' 5 5 (encodeBr x) = x := by decide
  rw [← key a, ← key b, h]

theorem encodeBlr_inj {a b : BitVec 5} (h : encodeBlr a = encodeBlr b) : a = b := by
  have key : ∀ x : BitVec 5, extractLsb' 5 5 (encodeBlr x) = x := by decide
  rw [← key a, ← key b, h]

theorem regBranch_det {s t₁ t₂ : ArmState} (h₁ : RegBranch s t₁) (h₂ : RegBranch s t₂) : t₁ = t₂ := by
  obtain ⟨_, r₁, ⟨f₁, e₁⟩ | ⟨f₁, e₁⟩⟩ := h₁
  · obtain ⟨_, r₂, ⟨f₂, e₂⟩ | ⟨f₂, e₂⟩⟩ := h₂
    · have := encodeBlr_inj (Option.some.inj (f₁.symm.trans f₂)); subst this; exact e₁.trans e₂.symm
    · exact absurd (Option.some.inj (f₂.symm.trans f₁)) (encodeBr_ne_encodeBlr r₂ r₁)
  · obtain ⟨_, r₂, ⟨f₂, e₂⟩ | ⟨f₂, e₂⟩⟩ := h₂
    · exact absurd (Option.some.inj (f₁.symm.trans f₂)) (encodeBr_ne_encodeBlr r₁ r₂)
    · have := encodeBr_inj (Option.some.inj (f₁.symm.trans f₂)); subst this; exact e₁.trans e₂.symm

theorem regBranch_unmodeled {s t : ArmState} (h : RegBranch s t) : r .ERR (stepi_arm64_ext s) ≠ .None := by
  obtain ⟨herr, rn, ⟨hf, _⟩ | ⟨hf, _⟩⟩ := h
  · exact blr_unmodeled herr hf
  · exact br_unmodeled herr hf

theorem stepi_arm64_ext_err_stuck {s : ArmState} (h : r .ERR s ≠ .None) : stepi_arm64_ext s = s := by
  unfold stepi_arm64_ext read_err
  cases he : r .ERR s with
  | None => exact absurd he h
  | _ => rfl

theorem stepi_arm64_ext_fetch_none {s : ArmState} (herr : r .ERR s = .None)
    (hf : fetch_inst (r .PC s) s = none) : r .ERR (stepi_arm64_ext s) ≠ .None := by
  simp only [stepi_arm64_ext, read_err, read_pc, herr, hf, write_err, r_of_w_same]
  intro h; cases h

private theorem write_gpr_program (w : Nat) (idx : BitVec 5) (val : BitVec w) (s : ArmState) :
    (write_gpr w idx val s).program = s.program := w_program

private theorem write_gpr_zr_program (n : Nat) (idx : BitVec 5) (val : BitVec n) (s : ArmState) :
    (write_gpr_zr n idx val s).program = s.program := by
  unfold write_gpr_zr
  split
  · exact w_program
  · rfl

private theorem write_sfp_program (n : Nat) (idx : BitVec 5) (val : BitVec n) (s : ArmState) :
    (write_sfp n idx val s).program = s.program := w_program

private theorem write_pc_program (v : BitVec 64) (s : ArmState) :
    (write_pc v s).program = s.program := w_program

private theorem write_flag_program (f : PFlag) (v : BitVec 1) (s : ArmState) :
    (write_flag f v s).program = s.program := w_program

private theorem write_pstate_program (p : PState) (s : ArmState) :
    (write_pstate p s).program = s.program := by
  simp [write_pstate, w_program]

private theorem write_err_program (v : StateError) (s : ArmState) :
    (write_err v s).program = s.program := w_program

private theorem Vpart_write_program (n : BitVec 5) (part width : Nat) (val : BitVec width) (s : ArmState) :
    (Vpart_write n part width val s).program = s.program := by
  unfold Vpart_write; dsimp only
  simp only [apply_ite ArmState.program, write_err_program, write_sfp_program, ite_self]

private theorem ldst_write_program (b : Bool) (w : Nat) (idx : BitVec 5) (val : BitVec w) (s : ArmState) :
    (ldst_write b w idx val s).program = s.program := by
  unfold ldst_write
  cases b
  · exact write_gpr_zr_program ..
  · exact write_sfp_program ..

private theorem reg_imm_operation_program (inst_str : String) (op : BitVec 1)
    (wback postindex SIMD? : Bool) (datasize : Nat) (regsize : Option Nat) (Rn Rt : BitVec 5)
    (offset : BitVec 64) (s : ArmState) (H : 8 ∣ datasize) :
    (LDST.reg_imm_operation inst_str op wback postindex SIMD? datasize regsize Rn Rt offset s H).program = s.program := by
  unfold LDST.reg_imm_operation; dsimp only
  split
  · exact write_err_program ..
  · simp only [apply_ite ArmState.program, write_gpr_program, ite_self]
    split
    · exact write_mem_bytes_program ..
    · simp only [apply_ite ArmState.program, write_sfp_program, write_gpr_zr_program, ite_self]

private theorem reg_pair_operation_program (inst : LDST.Reg_pair_cls) (inst_str : String) (signed : Bool)
    (datasize : Nat) (offset : BitVec 64) (s : ArmState) (H1 : 8 ∣ datasize) :
    (LDST.reg_pair_operation inst inst_str signed datasize offset s H1).program = s.program := by
  unfold LDST.reg_pair_operation; dsimp only
  split
  · exact write_err_program ..
  · simp only [apply_ite ArmState.program, write_gpr_program, ite_self]
    cases inst.L? <;> dsimp only
    · exact write_mem_bytes_program ..
    · simp only [apply_ite ArmState.program, write_sfp_program, write_gpr_zr_program, ldst_write_program, ite_self]

private theorem ld1_st1_operation_program (wback : Bool) (inst : LDST.Multiple_struct_inst_fields)
    (inst_str : String) (s : ArmState)
    (H : inst.opcode ∈ [0b0000#4, 0b0010#4, 0b0100#4, 0b0110#4, 0b0111#4, 0b1000#4, 0b1010#4]) :
    (LDST.ld1_st1_operation wback inst inst_str s H).program = s.program := by
  unfold LDST.ld1_st1_operation; dsimp only
  simp only [apply_ite ArmState.program, write_err_program, write_pc_program, write_gpr_program, ite_self]
  cases LDST.multiple_struct_rpt_selem inst.opcode with
  | mk rpt selem =>
    repeat' (first
      | rfl
      | (split <;> (try dsimp only) <;> try simp only [apply_ite ArmState.program, apply_ite Prod.snd,
          write_err_program, write_pc_program, write_gpr_program, write_sfp_program,
          write_mem_bytes_program, ite_self]))

local macro "close_arm_prog" : tactic =>
  `(tactic| (
    try dsimp only
    try simp only [w_program, write_mem_bytes_program, write_gpr_program, write_gpr_zr_program,
      write_sfp_program, write_pc_program, write_flag_program, write_pstate_program,
      write_err_program, Vpart_write_program, ldst_write_program,
      reg_imm_operation_program, reg_pair_operation_program, ld1_st1_operation_program,
      apply_ite ArmState.program, ite_self]
    all_goals repeat' (first
      | rfl
      | (split <;> (try dsimp only) <;> try simp only [w_program, write_mem_bytes_program,
          write_gpr_program, write_gpr_zr_program, write_sfp_program, write_pc_program,
          write_flag_program, write_pstate_program, write_err_program, Vpart_write_program,
          ldst_write_program, reg_imm_operation_program, reg_pair_operation_program,
          ld1_st1_operation_program, apply_ite ArmState.program, ite_self]))))

private theorem decode_immediate_op_program (i : Advanced_simd_modified_immediate_cls) (s : ArmState) :
    (DPSFP.decode_immediate_op i s).snd.program = s.program := by
  unfold DPSFP.decode_immediate_op
  simp only [apply_ite Prod.snd, apply_ite ArmState.program, write_err_program, ite_self]

private theorem exec_inst_program (ai : ArmInst) (s : ArmState) :
    (exec_inst ai s).program = s.program := by
  cases ai with
  | DPI i =>
    cases i with
    | Add_sub_imm i => unfold exec_inst DPI.exec_add_sub_imm; close_arm_prog
    | PC_rel_addressing i => unfold exec_inst DPI.exec_pc_rel_addressing; close_arm_prog
    | Logical_imm i => unfold exec_inst DPI.exec_logical_imm; close_arm_prog
    | Bitfield i => unfold exec_inst DPI.exec_bitfield; close_arm_prog
    | Move_wide_imm i => unfold exec_inst DPI.exec_move_wide_imm; close_arm_prog
  | BR i =>
    cases i with
    | Compare_branch i => unfold exec_inst BR.exec_compare_branch; close_arm_prog
    | Uncond_branch_imm i => unfold exec_inst BR.exec_uncond_branch_imm; close_arm_prog
    | Uncond_branch_reg i => unfold exec_inst BR.exec_uncond_branch_reg; close_arm_prog
    | Cond_branch_imm i => unfold exec_inst BR.exec_cond_branch_imm; close_arm_prog
    | Hints i => unfold exec_inst BR.exec_hints; close_arm_prog
  | DPR i =>
    cases i with
    | Add_sub_carry i => unfold exec_inst DPR.exec_add_sub_carry; close_arm_prog
    | Add_sub_shifted_reg i => unfold exec_inst DPR.exec_add_sub_shifted_reg; close_arm_prog
    | Conditional_select i => unfold exec_inst DPR.exec_conditional_select; close_arm_prog
    | Data_processing_one_source i =>
      unfold exec_inst DPR.exec_data_processing_one_source DPR.exec_data_processing_rev; close_arm_prog
    | Data_processing_two_source i =>
      unfold exec_inst DPR.exec_data_processing_two_source DPR.exec_data_processing_shift; close_arm_prog
    | Logical_shifted_reg i => unfold exec_inst DPR.exec_logical_shifted_reg; close_arm_prog
    | Data_processing_three_source i =>
      unfold exec_inst DPR.exec_data_processing_three_source DPR.exec_data_processing_madd; close_arm_prog
  | DPSFP i =>
    cases i with
    | Advanced_simd_copy i =>
      unfold exec_inst DPSFP.exec_advanced_simd_copy DPSFP.exec_dup_element DPSFP.exec_dup_general
        DPSFP.exec_ins_element DPSFP.exec_ins_general DPSFP.exec_smov_umov; close_arm_prog
    | Crypto_aes i =>
      unfold exec_inst DPSFP.exec_crypto_aes DPSFP.exec_aese DPSFP.exec_aesmc; close_arm_prog
    | Crypto_two_reg_sha512 i => unfold exec_inst DPSFP.exec_crypto_two_reg_sha512; close_arm_prog
    | Crypto_three_reg_sha512 i => unfold exec_inst DPSFP.exec_crypto_three_reg_sha512; close_arm_prog
    | Crypto_four_reg i => unfold exec_inst DPSFP.exec_crypto_four_reg; close_arm_prog
    | Advanced_simd_two_reg_misc i => unfold exec_inst DPSFP.exec_advanced_simd_two_reg_misc; close_arm_prog
    | Advanced_simd_extract i => unfold exec_inst DPSFP.exec_advanced_simd_extract; close_arm_prog
    | Advanced_simd_permute i =>
      unfold exec_inst DPSFP.exec_advanced_simd_permute DPSFP.exec_trn; close_arm_prog
    | Advanced_simd_modified_immediate i =>
      unfold exec_inst DPSFP.exec_advanced_simd_modified_immediate
      dsimp only
      split
      · exact decode_immediate_op_program i s
      · simp only [w_program, write_pc_program, write_sfp_program, decode_immediate_op_program]
    | Advanced_simd_shift_by_immediate i =>
      unfold exec_inst DPSFP.exec_advanced_simd_shift_by_immediate
        DPSFP.exec_shift_right_vector DPSFP.exec_shl_vector; close_arm_prog
    | Advanced_simd_scalar_shift_by_immediate i =>
      unfold exec_inst DPSFP.exec_advanced_simd_scalar_shift_by_immediate
        DPSFP.exec_shift_right_scalar DPSFP.exec_shl_scalar; close_arm_prog
    | Advanced_simd_scalar_copy i => unfold exec_inst DPSFP.exec_advanced_simd_scalar_copy; close_arm_prog
    | Advanced_simd_table_lookup i =>
      unfold exec_inst DPSFP.exec_advanced_simd_table_lookup DPSFP.exec_tblx; close_arm_prog
    | Advanced_simd_three_same i =>
      unfold exec_inst DPSFP.exec_advanced_simd_three_same
        DPSFP.exec_binary_vector DPSFP.exec_logic_vector; close_arm_prog
    | Advanced_simd_three_different i =>
      unfold exec_inst DPSFP.exec_advanced_simd_three_different DPSFP.exec_pmull; close_arm_prog
    | Conversion_between_FP_and_Int i =>
      unfold exec_inst DPSFP.exec_conversion_between_FP_and_Int DPSFP.exec_fmov_general DPSFP.fmov_general_aux; close_arm_prog
  | LDST i =>
    cases i with
    | Reg_imm_post_indexed i =>
      unfold exec_inst LDST.exec_reg_imm_post_indexed LDST.exec_reg_imm_common; close_arm_prog
    | Reg_unsigned_imm i =>
      unfold exec_inst LDST.exec_reg_imm_unsigned_offset LDST.exec_reg_imm_common; close_arm_prog
    | Reg_unscaled_imm i =>
      unfold exec_inst LDST.exec_reg_unscaled_imm LDST.exec_ldstur; close_arm_prog
    | Reg_pair_pre_indexed i =>
      unfold exec_inst LDST.exec_reg_pair_pre_indexed LDST.exec_reg_pair_common; close_arm_prog
    | Reg_pair_post_indexed i =>
      unfold exec_inst LDST.exec_reg_pair_post_indexed LDST.exec_reg_pair_common; close_arm_prog
    | Reg_pair_signed_offset i =>
      unfold exec_inst LDST.exec_reg_pair_signed_offset LDST.exec_reg_pair_common; close_arm_prog
    | Advanced_simd_multiple_struct i =>
      unfold exec_inst LDST.exec_advanced_simd_multiple_struct; close_arm_prog
    | Advanced_simd_multiple_struct_post_indexed i =>
      unfold exec_inst LDST.exec_advanced_simd_multiple_struct_post_indexed; close_arm_prog

private theorem exec_inst_arm64_program (ai : ArmInst) (s : ArmState) :
    (exec_inst_arm64 ai s).program = s.program := by
  unfold exec_inst_arm64
  cases ai with
  | DPR dpr =>
    cases dpr with
    | Data_processing_two_source i =>
      dsimp only
      simp only [apply_ite ArmState.program, write_pc_program, write_gpr_zr_program, exec_inst_program, ite_self]
    | Data_processing_three_source i =>
      dsimp only
      simp only [apply_ite ArmState.program, write_pc_program, write_gpr_zr_program, exec_inst_program, ite_self]
    | _ => exact exec_inst_program _ s
  | _ => exact exec_inst_program _ s

private theorem exec_inst_arm64_full_program (ai : ArmInst) (s : ArmState) :
    (exec_inst_arm64_full ai s).program = s.program := by
  unfold exec_inst_arm64_full
  cases ai with
  | LDST ldst =>
    cases ldst with
    | Reg_unsigned_imm i =>
      dsimp only
      simp only [apply_ite ArmState.program, write_pc_program, reg_imm_operation_program,
        exec_inst_arm64_program, ite_self]
    | _ => exact exec_inst_arm64_program _ s
  | _ => exact exec_inst_arm64_program _ s

private theorem exec_inst_arm64_ext_program (ai : ArmInst) (s : ArmState) :
    (exec_inst_arm64_ext ai s).program = s.program := by
  unfold exec_inst_arm64_ext
  cases ai with
  | DPR dpr =>
    cases dpr with
    | Conditional_select i =>
      dsimp only
      simp only [apply_ite ArmState.program, write_gpr_zr_program, write_pc_program,
        exec_inst_arm64_full_program, ite_self]
    | Data_processing_three_source i =>
      dsimp only
      simp only [apply_ite ArmState.program, write_pc_program, write_gpr_zr_program,
        exec_inst_arm64_full_program, ite_self]
    | _ => exact exec_inst_arm64_full_program _ s
  | LDST ldst =>
    cases ldst with
    | Reg_unscaled_imm i =>
      dsimp only
      simp only [apply_ite ArmState.program, write_pc_program, reg_imm_operation_program,
        exec_inst_arm64_full_program, ite_self]
    | _ => exact exec_inst_arm64_full_program _ s
  | _ => exact exec_inst_arm64_full_program _ s

theorem stepi_arm64_ext_program (s : ArmState) : (stepi_arm64_ext s).program = s.program := by
  unfold stepi_arm64_ext
  cases read_err s with
  | None =>
    dsimp only
    cases fetch_inst (read_pc s) s with
    | none => exact write_err_program ..
    | some i =>
      dsimp only
      cases decode_raw_inst i with
      | none =>
        dsimp only
        simp only [apply_ite ArmState.program, write_pstate_program, w_program, write_err_program, ite_self]
      | some ai =>
        exact exec_inst_arm64_ext_program ai s
  | _ => rfl

theorem regBranch_program {s t : ArmState} (h : RegBranch s t) : t.program = s.program := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := h <;> simp [w_program]

theorem stepN_oracle_program {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    {P : HostLayout → GuestMem → Prop} {H : HostCallContract ver env sys P}
    {k : Nat} {a b : ArmHostedState} (r : StepN (oracleMachine H) k a b) :
    b.1.program = a.1.program := by
  induction r with
  | zero _ => rfl
  | succ hstep _ ih =>
    refine ih.trans ?_
    rcases hstep with ⟨hs | hrb, _⟩ | ⟨_, hc⟩
    · rw [hs]; exact stepi_arm64_ext_program _
    · exact regBranch_program hrb
    · exact (H.aapcs hc).program

/-- Program map has no instructions outside the image code span. -/
def ProgOutsideNone (env : HostEnv) (prog : Program) : Prop :=
  ∀ pc : BitVec 64,
    ¬ (env.code.base.toNat ≤ pc.toNat ∧ pc.toNat < env.code.base.toNat + env.code.len) →
    prog.find? pc = none

theorem fetch_inst_none_of_outside {env : HostEnv} {prog : Program} {s : ArmState}
    (hp : ProgOutsideNone env prog) (hsp : s.program = prog)
    (hout : ¬ (env.code.base.toNat ≤ (r .PC s).toNat ∧ (r .PC s).toNat < env.code.base.toNat + env.code.len)) :
    fetch_inst (r .PC s) s = none := by
  unfold fetch_inst
  rw [hsp]
  exact hp (r .PC s) hout

/-- A `HostCallContract` whose `call` relation is deterministic and requires `CallAbi`
    (`ERR = .None` and `sp + 16 ≤ stack.base + stack.len`). -/
structure DetContract {ver : Version} {env : HostEnv} {sys : SyscallHandler} {P : HostLayout → GuestMem → Prop}
    (H : HostCallContract ver env sys P) : Prop where
  det  : ∀ s g t₁ g₁ t₂ g₂, H.call s g t₁ g₁ → H.call s g t₂ g₂ → t₁ = t₂ ∧ g₁ = g₂
  err0 : ∀ s g t g', H.call s g t g' → r .ERR s = .None
  spIn : ∀ s g t g', H.call s g t g' → (r (.GPR 31#5) s).toNat + 16 ≤ env.stack.base.toNat + env.stack.len

/-- Uniqueness of clean returns for any ARM64 oracle machine with a `DetContract`, any return
    address `site.ra` outside `[env.code.base, env.code.base + env.code.len)`, and stack top
    `env.stack.base + env.stack.len < site.fb + 192 + 16` (matching x86-64's `CallAbi.ret_slot`). -/
theorem arm64_det_unique_return {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    {P : HostLayout → GuestMem → Prop} {H : HostCallContract ver env sys P} (hD : DetContract H)
    {site : Arm64Site} {prog : Program} (hw : EnvWf env)
    (hroom : site.fb.toNat + 192 ≤ env.stack.base.toNat + env.stack.len)
    (hSpTop : env.stack.base.toNat + env.stack.len < site.fb.toNat + 192 + 16)
    (hp : ProgOutsideNone env prog)
    (hRaOut : ¬ (env.code.base.toNat ≤ site.ra.toNat ∧ site.ra.toNat < env.code.base.toNat + env.code.len))
    {k₁ k₂ : Nat} {m₀ m₁ m₂ : ArmHostedState}
    (r₁ : StepN (oracleMachine H) k₁ m₀ m₁) (r₂ : StepN (oracleMachine H) k₂ m₀ m₂)
    (h₁ : atCleanReturn site m₁ ∧ m₁.1.program = prog)
    (h₂ : atCleanReturn site m₂ ∧ m₂.1.program = prog) :
    m₁ = m₂ ∧ k₁ = k₂ := by
  let Live : ArmHostedState → Prop := fun m => r .ERR m.1 = .None ∧ m.1.program = prog
  let Stop : ArmHostedState → Prop := fun m => atCleanReturn site m ∧ m.1.program = prog
  refine live_det_unique_return (oracleMachine H) Live Stop ?_ ?_ ?_ ?_ r₁ r₂ h₁ h₂
  · intro s t hd hstep
    intro ⟨he, hpr⟩
    rcases hstep with ⟨hs | hrb, _⟩ | ⟨_, hc⟩
    · rw [hs] at he hpr
      have hsp : s.1.program = prog := (stepi_arm64_ext_program s.1).symm.trans hpr
      by_cases hse : r .ERR s.1 = .None
      · exact hd ⟨hse, hsp⟩
      · rw [stepi_arm64_ext_err_stuck hse] at he; exact hse he
    · exact hd ⟨hrb.1, (regBranch_program hrb).symm.trans hpr⟩
    · exact hd ⟨hD.err0 _ _ _ _ hc, (H.aapcs hc).program.symm.trans hpr⟩
  · intro s t₁ t₂ ⟨hse, hsp⟩ ⟨he₁, _⟩ ⟨he₂, _⟩ hs₁ hs₂
    by_cases hcb : AtCallback env s.1
    · have hfn : fetch_inst (r .PC s.1) s.1 = none := fetch_inst_none_of_outside hp hsp hcb.2.2
      have only_cb : ∀ {t : ArmHostedState}, r .ERR t.1 = .None → (oracleMachine H).step s t → H.call s.1 s.2 t.1 t.2 := by
        intro t het hst
        rcases hst with ⟨hs | hrb, _⟩ | ⟨_, hc⟩
        · rw [hs] at het; exact absurd het (stepi_arm64_ext_fetch_none hse hfn)
        · obtain ⟨_, _, ⟨hf, _⟩ | ⟨hf, _⟩⟩ := hrb <;> rw [hfn] at hf <;> cases hf
        · exact hc
      obtain ⟨e1, e2⟩ := hD.det _ _ _ _ _ _ (only_cb he₁ hs₁) (only_cb he₂ hs₂)
      exact Prod.ext e1 e2
    · have no_cb : ∀ {t : ArmHostedState}, (oracleMachine H).step s t →
          (t.1 = stepi_arm64_ext s.1 ∨ RegBranch s.1 t.1) ∧ t.2 = s.2 := by
        intro t hst
        rcases hst with h | ⟨h, _⟩
        · exact h
        · exact absurd h hcb
      obtain ⟨a₁, g₁⟩ := no_cb hs₁
      obtain ⟨a₂, g₂⟩ := no_cb hs₂
      have ht : t₁.1 = t₂.1 := by
        rcases a₁ with e₁ | rb₁ <;> rcases a₂ with e₂ | rb₂
        · exact e₁.trans e₂.symm
        · rw [e₁] at he₁; exact absurd he₁ (regBranch_unmodeled rb₂)
        · rw [e₂] at he₂; exact absurd he₂ (regBranch_unmodeled rb₁)
        · exact regBranch_det rb₁ rb₂
      exact Prod.ext ht (g₁.trans g₂.symm)
  · intro s ⟨ha, hpr⟩; exact ⟨ha.1, hpr⟩
  · intro s t ⟨ha, hpr⟩ hstep ⟨het, _⟩
    have hfn : fetch_inst (r .PC s.1) s.1 = none :=
      fetch_inst_none_of_outside hp hpr (by rw [ha.2.1]; exact hRaOut)
    rcases hstep with ⟨hs | hrb, _⟩ | ⟨_, hc⟩
    · rw [hs] at het; exact stepi_arm64_ext_fetch_none ha.1 hfn het
    · obtain ⟨_, _, ⟨hf, _⟩ | ⟨hf, _⟩⟩ := hrb <;> rw [hfn] at hf <;> cases hf
    · have hsc := hw.stack_canon
      unfold HostSpan.canonicalLa48 la48UserLimit at hsc
      have hsp : (r (.GPR 31#5) s.1).toNat = site.fb.toNat + 192 := by
        rw [ha.2.2]
        exact add_toNat (by omega)
      have hlim := hD.spIn _ _ _ _ hc
      omega

/-! ## 2. Physical-table lazy-read callback and `concreteLazyHost` -/

/-- Read row `k` directly from host memory at `tab + 32 * k`. -/
def entryFromMem (tab : BitVec 64) (k : Nat) (s : ArmState) : ExtEntry :=
  let base := tab + BitVec.ofNat 64 (32 * k)
  { vmAddr  := read_mem_bytes 8 base s
    len     := read_mem_bytes 8 (base + 8#64) s
    hostPtr := read_mem_bytes 8 (base + 16#64) s
    flags   := read_mem_bytes 4 (base + 24#64) s }

/-- Find the last row `< k` whose `vmAddr ≤ v`. -/
def findCandFromMemGo (tab : BitVec 64) (v : UInt64) (s : ArmState) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    if (entryFromMem tab k s).vmAddr.toNat ≤ v.toNat then some k
    else findCandFromMemGo tab v s k

def findCandFromMem (tab : BitVec 64) (cnt : Nat) (v : UInt64) (s : ArmState) : Option Nat :=
  findCandFromMemGo tab v s cnt

theorem entryFromMem_eq {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : ArmState}
    {P : HostLayout → GuestMem → Prop} (hm : GuestMapped ver env L m s P) {k : Nat} (hk : k < L.count) :
    entryFromMem L.extPtr k s = L.ext k := by
  obtain ⟨h1, h2, h3, h4⟩ := hm.ext_at k hk
  unfold entryFromMem
  cases he : L.ext k
  rw [he] at h1 h2 h3 h4
  dsimp only at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]

theorem findCandFromMemGo_spec (tab : BitVec 64) (v : UInt64) (s : ArmState) :
    ∀ n c, findCandFromMemGo tab v s n = some c ↔
      c < n ∧ (entryFromMem tab c s).vmAddr.toNat ≤ v.toNat ∧
        ∀ j, c < j → j < n → v.toNat < (entryFromMem tab j s).vmAddr.toNat
  | 0, c => by simp [findCandFromMemGo]
  | n + 1, c => by
    unfold findCandFromMemGo
    by_cases hle : (entryFromMem tab n s).vmAddr.toNat ≤ v.toNat
    · simp only [hle, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨Nat.lt_succ_self n, hle, fun j h1 h2 => by omega⟩
      · rintro ⟨h1, _, h3⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h1) with hlt | rfl
        · have := h3 n hlt (Nat.lt_succ_self n); omega
        · rfl
    · simp only [hle, ↓reduceIte]
      rw [findCandFromMemGo_spec tab v s n c]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨Nat.lt_succ_of_lt h1, h2, fun j hj1 hj2 => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj2) with hj | rfl
        · exact h3 j hj1 hj
        · omega
      · rintro ⟨h1, h2, h3⟩
        have hne : c ≠ n := by rintro rfl; exact hle h2
        exact ⟨by omega, h2, fun j hj1 hj2 => h3 j hj1 (Nat.lt_succ_of_lt hj2)⟩

theorem findCandFromMem_iff {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : ArmState}
    {P : HostLayout → GuestMem → Prop} (hm : GuestMapped ver env L m s P) (v : UInt64) (c : Nat) :
    findCandFromMem L.extPtr L.count v s = some c ↔ Candidate L v c := by
  unfold findCandFromMem
  rw [findCandFromMemGo_spec]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [entryFromMem_eq hm h1] at h2
    exact ⟨h1, h2, fun j hj1 hj2 => by have := h3 j hj1 hj2; rwa [entryFromMem_eq hm hj2] at this⟩
  · intro hc
    refine ⟨hc.lt, by rw [entryFromMem_eq hm hc.lt]; exact hc.le, fun j hj1 hj2 => ?_⟩
    rw [entryFromMem_eq hm hj2]
    exact hc.last j hj1 hj2

/-- Row `k` (with virtual base `(entryFromMem tab k s).vmAddr`) is opened by a load callback on `s`. -/
def physReadOpens (C : Capacity) (env : HostEnv) (s : ArmState) (k : Nat) : Prop :=
  let tab := env.field64 s 0x108
  let cnt := (env.field64 s 0x110).toNat
  let v   := UInt64.ofBitVec (env.field64 s 0xF8)
  let n   := (env.field32 s 0x100).toNat
  findCandFromMem tab cnt v s = some k ∧
    v.toNat - (entryFromMem tab k s).vmAddr.toNat + n ≤ ((entryFromMem tab k s).reveal C).len.toNat

/-- Deterministic, computable load-callback transition depending solely on `(C, env, s)`. -/
def physReadStep (C : Capacity) (env : HostEnv) (s : ArmState) : ArmState :=
  let tab := env.field64 s 0x108
  let cnt := (env.field64 s 0x110).toNat
  let v   := UInt64.ofBitVec (env.field64 s 0xF8)
  let n   := (env.field32 s 0x100).toNat
  match findCandFromMem tab cnt v s with
  | some k =>
    let e := entryFromMem tab k s
    if v.toNat - e.vmAddr.toNat + n ≤ (e.reveal C).len.toNat then
      servedState env tab k (e.reveal C).len s
    else refuseState env s
  | none => refuseState env s

theorem physReadOpens_iff {C : Capacity} {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem}
    {v : UInt64} {n : Nat} {cu : BitVec 64} {s : ArmState}
    (e : LoadFaultEntry ver env L m v n cu s (SkewTableOk C)) (k : Nat) :
    physReadOpens C env s k ↔ Opens C L v n k := by
  have htab : env.field64 s 0x108 = L.extPtr := e.mapped.ext_ptr
  have hcnt : (env.field64 s 0x110).toNat = L.count := by
    have hc := e.mapped.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    dsimp only at hc
    rw [e.mapped.ext_count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hv : UInt64.ofBitVec (env.field64 s 0xF8) = v := by
    have : env.faultVaddr s = v.toBitVec := e.fvaddr
    change UInt64.ofBitVec (env.faultVaddr s) = v
    rw [this]
  have hn : (env.field32 s 0x100).toNat = n := by
    have : env.faultLen s = BitVec.ofNat 32 n := e.flen
    change (env.faultLen s).toNat = n
    rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt e.width_lt]
  unfold physReadOpens
  dsimp only
  rw [htab, hcnt, hv, hn, findCandFromMem_iff e.mapped v k]
  constructor
  · rintro ⟨hc, hfit⟩
    rw [entryFromMem_eq e.mapped hc.lt] at hfit
    exact ⟨hc, hfit⟩
  · intro ho
    exact ⟨ho.cand, by rw [entryFromMem_eq e.mapped ho.cand.lt]; exact ho.fits⟩

theorem physReadStep_of_opens {C : Capacity} {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem}
    {v : UInt64} {n : Nat} {cu : BitVec 64} {s : ArmState} {k : Nat}
    (e : LoadFaultEntry ver env L m v n cu s (SkewTableOk C)) (ho : Opens C L v n k) :
    physReadStep C env s = servedState env L.extPtr k ((L.ext k).reveal C).len s := by
  have hp := (physReadOpens_iff e k).mpr ho
  have htab : env.field64 s 0x108 = L.extPtr := e.mapped.ext_ptr
  unfold physReadStep
  unfold physReadOpens at hp
  dsimp only at hp ⊢
  rw [hp.1]
  dsimp only
  rw [ite_eq_left hp.2, htab, entryFromMem_eq e.mapped ho.cand.lt]

theorem physReadStep_of_not_canOpen {C : Capacity} {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem}
    {v : UInt64} {n : Nat} {cu : BitVec 64} {s : ArmState}
    (e : LoadFaultEntry ver env L m v n cu s (SkewTableOk C)) (hno : ¬ CanOpen C ver env s) :
    physReadStep C env s = refuseState env s := by
  unfold physReadStep
  dsimp only
  cases hfc : findCandFromMem (env.field64 s 0x108) (env.field64 s 0x110).toNat (UInt64.ofBitVec (env.field64 s 0xF8)) s with
  | none => rfl
  | some k =>
    dsimp only
    split
    · rename_i hfit
      have ho : Opens C L v n k := (physReadOpens_iff e k).mp ⟨hfc, hfit⟩
      exact absurd ⟨L, m, v, n, cu, k, e, ho⟩ hno
    · rfl

/-- If `physReadStep C` does not open any row with `P vmAddr`, then `physReadStep (cutCap C P)`
    returns the exact same `ArmState` on `s`. -/
theorem physReadStep_eq_cut {C : Capacity} {P : BitVec 64 → Prop} {env : HostEnv} {s : ArmState}
    (hno : ∀ k, physReadOpens C env s k → ¬ P (entryFromMem (env.field64 s 0x108) k s).vmAddr) :
    physReadStep (cutCap C P) env s = physReadStep C env s := by
  unfold physReadStep
  dsimp only
  cases hfc : findCandFromMem (env.field64 s 0x108) (env.field64 s 0x110).toNat (UInt64.ofBitVec (env.field64 s 0xF8)) s with
  | none => rfl
  | some k =>
    dsimp only
    by_cases hP : P (entryFromMem (env.field64 s 0x108) k s).vmAddr
    · have hnotC : ¬ (UInt64.ofBitVec (env.field64 s 0xF8)).toNat -
          (entryFromMem (env.field64 s 0x108) k s).vmAddr.toNat + (env.field32 s 0x100).toNat ≤
          ((entryFromMem (env.field64 s 0x108) k s).reveal C).len.toNat := fun hfit =>
        hno k ⟨hfc, hfit⟩ hP
      have hle := reveal_cutCap_le (entryFromMem (env.field64 s 0x108) k s) C P
      have hnotCut : ¬ (UInt64.ofBitVec (env.field64 s 0xF8)).toNat -
          (entryFromMem (env.field64 s 0x108) k s).vmAddr.toNat + (env.field32 s 0x100).toNat ≤
          ((entryFromMem (env.field64 s 0x108) k s).reveal (cutCap C P)).len.toNat := by omega
      rw [ite_eq_right hnotCut, ite_eq_right hnotC]
    · have hrev : (entryFromMem (env.field64 s 0x108) k s).reveal (cutCap C P) =
          (entryFromMem (env.field64 s 0x108) k s).reveal C := by
        unfold ExtEntry.reveal cutCap
        simp [hP]
      rw [hrev]

/-- Precondition under which `LazyReader.full C` answers non-read callbacks. -/
def CanCall (C : Capacity) (ver : Version) (env : HostEnv) (s : ArmState) (g : HostSide) : Prop :=
  (((∃ L m v n cu, FaultEntry ver env L m v n cu s (SkewTableOk C)) ∨
    (∃ L m v n cu, LoadFaultEntry ver env L m v n cu s (SkewTableOk C))) ∨
   (∃ L vm hash, SyscallEntry ver env L vm hash s (SkewTableOk C) ∧ g = .of vm))

theorem CanCall.abi {C : Capacity} {ver : Version} {env : HostEnv} {s : ArmState} {g : HostSide}
    (h : CanCall C ver env s g) : CallAbi env s := by
  rcases h with (⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩) | ⟨_, _, _, e, _⟩ <;> exact e.abi

theorem CanCall.err0 {C : Capacity} {ver : Version} {env : HostEnv} {s : ArmState} {g : HostSide}
    (h : CanCall C ver env s g) : r .ERR s = .None := (CanCall.abi h).err

theorem CanCall.exit0 {C : Capacity} {ver : Version} {env : HostEnv} {s : ArmState} {g : HostSide}
    (h : CanCall C ver env s g) : env.exitCode s = 0 := by
  rcases h with (⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩) | ⟨_, _, _, e, _⟩ <;> exact e.exit0

private noncomputable def otherPair (C : Capacity) (ver : Version) (env : HostEnv) (hw : EnvWf env)
    {sys : SyscallHandler} (hsys : MemorySyscalls sys)
    (hmem : env.answers = true → MemSyscalls.BuiltinMem sys)
    {s : ArmState} {g : HostSide} (h : CanCall C ver env s g) : ArmState × HostSide :=
  let r := (LazyReader.full C ver env hw hsys hmem).returns h
  (r.choose, r.choose_spec.choose)

private theorem otherPair_call (C : Capacity) (ver : Version) (env : HostEnv) (hw : EnvWf env)
    {sys : SyscallHandler} (hsys : MemorySyscalls sys)
    (hmem : env.answers = true → MemSyscalls.BuiltinMem sys)
    {s : ArmState} {g : HostSide} (h : CanCall C ver env s g) :
    (LazyReader.full C ver env hw hsys hmem).call s g
      (otherPair C ver env hw hsys hmem h).1 (otherPair C ver env hw hsys hmem h).2 :=
  ((LazyReader.full C ver env hw hsys hmem).returns h).choose_spec.choose_spec

private theorem physReadStep_load_sound {C : Capacity} {ver : Version} {env : HostEnv} (hw : EnvWf env)
    {L : HostLayout} {m : GuestMem} {v : UInt64} {n : Nat} {cu : BitVec 64} {s : ArmState}
    (e : LoadFaultEntry ver env L m v n cu s (SkewTableOk C)) :
    LoadFaultResult ver env L m v n cu s (physReadStep C env s) (SkewTableOk C) := by
  by_cases hcan : CanOpen C ver env s
  · obtain ⟨_, _, _, n', _, c, h', o⟩ := hcan
    obtain ⟨hp, hn, rows⟩ := table_unique h'.mapped e.mapped
    have ev := UInt64.toBitVec_inj.mp (e.fvaddr.symm.trans h'.fvaddr)
    have en : n = n' := by
      have := congrArg BitVec.toNat (e.flen.symm.trans h'.flen)
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt e.width_lt, Nat.mod_eq_of_lt h'.width_lt] at this
      exact this
    subst ev en
    have o' := o.transfer hn rows
    rw [physReadStep_of_opens e o']
    exact (LazyReader.served_result hw e o').1
  · rw [physReadStep_of_not_canOpen e hcan]
    refine ⟨(refuse_field64 hw _ (by decide)).trans e.cu, fun x _ h => refuse_mem hw _ (.inl (by omega)),
      _, rfl, Arm64HostOracle.refuse_mapped hw e.mapped, fun h0 => ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
    rw [refuse_exit hw] at h0
    exact absurd h0 (by decide)

private theorem physReadStep_aapcs {C : Capacity} {ver : Version} {env : HostEnv} (hw : EnvWf env)
    {L : HostLayout} {m : GuestMem} {v : UInt64} {n : Nat} {cu : BitVec 64} {s : ArmState}
    (e : LoadFaultEntry ver env L m v n cu s (SkewTableOk C)) :
    AapcsReturn env s (physReadStep C env s) := by
  by_cases hcan : CanOpen C ver env s
  · obtain ⟨_, _, _, n', _, c, h', o⟩ := hcan
    obtain ⟨hp, hn, rows⟩ := table_unique h'.mapped e.mapped
    have ev := UInt64.toBitVec_inj.mp (e.fvaddr.symm.trans h'.fvaddr)
    have en : n = n' := by
      have := congrArg BitVec.toNat (e.flen.symm.trans h'.flen)
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt e.width_lt, Nat.mod_eq_of_lt h'.width_lt] at this
      exact this
    subst ev en
    have o' := o.transfer hn rows
    rw [physReadStep_of_opens e o']
    exact LazyReader.served_aapcs hw e o'
  · rw [physReadStep_of_not_canOpen e hcan]
    exact refuse_aapcs hw e.abi

/-- Deterministic concrete lazy-read host:
    - on `faultKind = 1` (`FAULT_LOAD_AV`), computes `physReadStep C env s` directly from the
      physical table in `s` and capacity map `C`, without inspecting any logical table witness;
    - on `faultKind ≠ 1` (CoW store / syscall), picks a deterministic reply from
      `Arm64SlowMem.LazyReader.full C`. -/
noncomputable def concreteLazyHost (C : Capacity) (ver : Version) (env : HostEnv) (hw : EnvWf env)
    {sys : SyscallHandler} (hsys : MemorySyscalls sys)
    (hmem : env.answers = true → MemSyscalls.BuiltinMem sys) :
    HostCallContract ver env sys (SkewTableOk C) where
  mem := hmem
  canServe := fun _ => True
  call := fun s g t g' =>
    CallAbi env s ∧ env.exitCode s = 0 ∧
    if env.faultKind s = 1 then
      AapcsReturn env s t ∧ t = physReadStep C env s ∧ g' = g
    else
      ∃ h : CanCall C ver env s g,
        t = (otherPair C ver env hw hsys hmem h).1 ∧
        g' = (otherPair C ver env hw hsys hmem h).2
  aapcs := by
    intro s g t g' ⟨_, _, hc⟩
    by_cases hk : env.faultKind s = 1
    · rw [ite_eq_left hk] at hc
      exact hc.1
    · rw [ite_eq_right hk] at hc
      obtain ⟨h, rfl, rfl⟩ := hc
      exact (LazyReader.full C ver env hw hsys hmem).aapcs (otherPair_call C ver env hw hsys hmem h)
  fault_sound := by
    intro s g t g' L m v n cu ⟨_, _, hc⟩ e
    have hk : env.faultKind s ≠ 1 := by rw [e.kind]; decide
    rw [ite_eq_right hk] at hc
    obtain ⟨h, rfl, rfl⟩ := hc
    exact (LazyReader.full C ver env hw hsys hmem).fault_sound (otherPair_call C ver env hw hsys hmem h) e
  fault_live := by
    intro s g t g' L m v n cu ⟨_, _, hc⟩ e ok _
    have hk : env.faultKind s ≠ 1 := by rw [e.kind]; decide
    rw [ite_eq_right hk] at hc
    obtain ⟨h, rfl, rfl⟩ := hc
    exact (LazyReader.full C ver env hw hsys hmem).fault_live (otherPair_call C ver env hw hsys hmem h) e ok trivial
  sys_sound := by
    intro s t g' L vm hash ⟨_, _, hc⟩ e
    have hk : env.faultKind s ≠ 1 := by rw [e.kind]; decide
    rw [ite_eq_right hk] at hc
    obtain ⟨h, rfl, rfl⟩ := hc
    exact (LazyReader.full C ver env hw hsys hmem).sys_sound (otherPair_call C ver env hw hsys hmem h) e
  load_live := by
    intro s g t g' L m v n cu ⟨_, _, hc⟩ e ok
    rw [ite_eq_left e.kind] at hc
    obtain ⟨_, rfl, rfl⟩ := hc
    obtain ⟨k, o⟩ := e.mapped.ext_ok.opens e.missed ok
    rw [physReadStep_of_opens e o]
    exact (LazyReader.served_result hw e o).2
  load_sound := by
    intro s g t g' L m v n cu ⟨_, _, hc⟩ e
    rw [ite_eq_left e.kind] at hc
    obtain ⟨_, rfl, rfl⟩ := hc
    exact ⟨physReadStep_load_sound hw e, rfl⟩
  returns := by
    intro s g h
    have hc : CanCall C ver env s g := h
    by_cases hk : env.faultKind s = 1
    · have he : ∃ L m v n cu, LoadFaultEntry ver env L m v n cu s (SkewTableOk C) := by
        rcases hc with (⟨_, _, _, _, _, e⟩ | hl) | ⟨_, _, _, e, _⟩
        · exact absurd (e.kind.symm.trans hk) (by decide)
        · exact hl
        · exact absurd (e.kind.symm.trans hk) (by decide)
      obtain ⟨L, m, v, n, cu, e⟩ := he
      exact ⟨physReadStep C env s, g, CanCall.abi hc, CanCall.exit0 hc,
        by rw [ite_eq_left hk]; exact ⟨physReadStep_aapcs hw e, rfl, rfl⟩⟩
    · exact ⟨(otherPair C ver env hw hsys hmem hc).1,
        (otherPair C ver env hw hsys hmem hc).2,
        CanCall.abi hc, CanCall.exit0 hc,
        by rw [ite_eq_right hk]; exact ⟨hc, rfl, rfl⟩⟩

theorem concreteLazyHost_det (C : Capacity) (ver : Version) (env : HostEnv) (hw : EnvWf env)
    {sys : SyscallHandler} (hsys : MemorySyscalls sys)
    (hmem : env.answers = true → MemSyscalls.BuiltinMem sys) :
    DetContract (concreteLazyHost C ver env hw hsys hmem) where
  det := by
    intro s g t₁ g₁ t₂ g₂ ⟨_, _, hc₁⟩ ⟨_, _, hc₂⟩
    by_cases hk : env.faultKind s = 1
    · rw [ite_eq_left hk] at hc₁ hc₂
      exact ⟨hc₁.2.1.trans hc₂.2.1.symm, hc₁.2.2.trans hc₂.2.2.symm⟩
    · rw [ite_eq_right hk] at hc₁ hc₂
      obtain ⟨h₁, rfl, rfl⟩ := hc₁
      obtain ⟨h₂, rfl, rfl⟩ := hc₂
      exact ⟨rfl, rfl⟩
  err0 := fun _ _ _ _ ⟨h, _, _⟩ => h.err
  spIn := fun _ _ _ _ ⟨h, _, _⟩ => h.sp_in.2

theorem concreteLazyHost_serves (C : Capacity) (ver : Version) (env : HostEnv) (hw : EnvWf env)
    {sys : SyscallHandler} (hsys : MemorySyscalls sys)
    (hmem : env.answers = true → MemSyscalls.BuiltinMem sys) :
    ServesFaults (concreteLazyHost C ver env hw hsys hmem) :=
  fun _ _ _ _ _ _ _ => trivial

/-! ## 3. Truncating a soft-closed account preserves `GuestMapped` and `Entered` -/

theorem guestMapped_truncExt {C : Capacity} {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem}
    {s : ArmState} {i : Nat} (hm : GuestMapped ver env L m s (SkewTableOk C)) (hi : i < m.extRegions.size)
    (hpos : 0 < (m.extRegions[i]!).data.size) (hclosed : SoftClosedRow L m i) :
    GuestMapped ver env L (truncExt m i) s (SkewTableOk (cutCap C (· = (m.extRegions[i]!).vaddr.toBitVec))) := by
  have hR := truncExt_regions (GuestMapped.regions hm) i
  have owns_le : ∀ sp, L.Owns (truncExt m i) sp →
      L.Owns m sp ∨ (sp.base = L.acct i ∧ sp.len = 0) := by
    intro sp ho
    cases ho with
    | flat r => exact .inl (.flat r)
    | table => exact .inl .table
    | ext j hj =>
      rw [truncExt_size] at hj
      by_cases hji : j = i
      · subst hji; right; simp [truncExt_get_eq m hi]
      · left; rw [truncExt_get_ne m hji]; exact .ext j hj
  have span_sub : ∀ o, (span L (truncExt m i) o).base = (span L m o).base ∧
      (span L (truncExt m i) o).len ≤ (span L m o).len := by
    intro o
    cases o with
    | flat r => exact ⟨rfl, Nat.le_refl _⟩
    | table => exact ⟨rfl, Nat.le_refl _⟩
    | ext j =>
      by_cases hji : j = i
      · subst hji; by_cases hj : j < m.extRegions.size
        · simp [span, truncExt_get_eq m hj]
        · exact absurd hi hj
      · simp [span, truncExt_get_ne m hji]
  have disj_sub : ∀ {a b a' b' : HostSpan},
      a'.base = a.base → a'.len ≤ a.len → b'.base = b.base → b'.len ≤ b.len →
      a.disjoint b → a'.disjoint b' := by
    intro a b a' b' h1 h2 h3 h4 hd
    unfold HostSpan.disjoint at hd ⊢
    rw [h1, h3]; omega
  refine
    { flat_vaddr := hR.flat_vaddr
      flat_size := hR.flat_size
      rodata_vaddr := hm.rodata_vaddr
      rodata_ro := hm.rodata_ro
      rodata_nowrap := hm.rodata_nowrap
      rodata_low := hm.rodata_low
      rodata_size := hm.rodata_size
      leave := hm.leave
      flat_ptr := hm.flat_ptr
      flat_len := hm.flat_len
      flat_wptr := hm.flat_wptr
      flat_wlen := hm.flat_wlen
      flat_sync := hm.flat_sync
      ext_count := hm.ext_count
      ext_ptr := hm.ext_ptr
      ext_ptr_ne := hm.ext_ptr_ne
      ext_at := hm.ext_at
      ext_ok := tableOk_truncExt hm.ext_ok (GuestMapped.regions hm) hi hpos hclosed
      policy_ok := inferInstance
      ext_sync := by
        intro j k hj hk
        rw [truncExt_size] at hj
        by_cases hji : j = i
        · subst hji; rw [truncExt_get_eq m hi] at hk; exact absurd hk (Nat.not_lt_zero _)
        · rw [truncExt_get_ne m hji] at hk ⊢; exact hm.ext_sync j k hj hk
      ext_sorted := hR.ext_sorted
      ext_nowrap := hR.ext_nowrap
      ext_flat_disj := hR.ext_flat_disj
      owned_canon := by
        intro sp ho
        rcases owns_le sp ho with h | ⟨hb, hl⟩
        · exact hm.owned_canon sp h
        · have hc := hm.owned_canon _ (.ext i hi)
          unfold HostSpan.canonicalLa48 la48UserLimit at hc ⊢
          rw [hb, hl]; dsimp only at hc ⊢; omega
      owned_sep := by
        intro sp ho
        rcases owns_le sp ho with h | ⟨hb, hl⟩
        · exact hm.owned_sep sp h
        · obtain ⟨h1, h2⟩ := hm.owned_sep _ (.ext i hi)
          exact ⟨disj_sub hb (by rw [hl]; exact Nat.zero_le _) rfl (Nat.le_refl _) h1,
                 disj_sub hb (by rw [hl]; exact Nat.zero_le _) rfl (Nat.le_refl _) h2⟩
      owned_code := by
        intro sp ho
        rcases owns_le sp ho with h | ⟨hb, hl⟩
        · exact hm.owned_code sp h
        · exact disj_sub hb (by rw [hl]; exact Nat.zero_le _) rfl (Nat.le_refl _) (hm.owned_code _ (.ext i hi))
      owned_nonnull := by
        intro sp ho hpos'
        rcases owns_le sp ho with h | ⟨_, hl⟩
        · exact hm.owned_nonnull sp h hpos'
        · omega
      apart := by
        intro o o' hv hv' hne
        have hv1 : o.Valid m := by
          cases o with
          | flat r => trivial
          | table => trivial
          | ext j => simpa [Owner.Valid, truncExt_size] using hv
        have hv2 : o'.Valid m := by
          cases o' with
          | flat r => trivial
          | table => trivial
          | ext j => simpa [Owner.Valid, truncExt_size] using hv'
        exact disj_sub (span_sub o).1 (span_sub o).2 (span_sub o').1 (span_sub o').2 (hm.apart o o' hv1 hv2 hne) }

/-! ## 4. Callback touch trace and sound transfer under `cutCap` -/

/-- Rows a callback at `s` may open under `concreteLazyHost C`:
    - on `faultKind = 1` (`FAULT_LOAD_AV`), ONLY the single opened row's `vmAddr`;
    - on `faultKind ≠ 1` (CoW store or syscall), `LazyReader.full C` runs `fill C`, which opens
      every soft-closed row up to `C`, so `CallbackTouched` conservatively marks all `va` (`True`).
    Consequently, `TraceTouched` gives a tight per-row bound on load-callback-only runs and the
    universal superset on runs that trigger a `LazyReader.full C` store/syscall callback. -/
def CallbackTouched (C : Capacity) (env : HostEnv) (s : ArmState) (va : BitVec 64) : Prop :=
  if env.faultKind s = 1 then
    ∃ k, physReadOpens C env s k ∧ (entryFromMem (env.field64 s 0x108) k s).vmAddr = va
  else True

/-- A `StepN` run of `oracleMachine H` in which every callback-opened row virtual address
    is contained in `Touched`. -/
inductive TraceTouched (C : Capacity) {ver : Version} (env : HostEnv) {sys : SyscallHandler}
    {P : HostLayout → GuestMem → Prop} (H : HostCallContract ver env sys P)
    (Touched : BitVec 64 → Prop) : Nat → ArmHostedState → ArmHostedState → Prop
  | zero (m : ArmHostedState) : TraceTouched C env H Touched 0 m m
  | isa {k : Nat} {a b c : ArmHostedState}
      (h : (b.1 = stepi_arm64_ext a.1 ∨ RegBranch a.1 b.1) ∧ b.2 = a.2)
      (rest : TraceTouched C env H Touched k b c) : TraceTouched C env H Touched (k + 1) a c
  | cb {k : Nat} {a b c : ArmHostedState}
      (hat : AtCallback env a.1) (hc : H.call a.1 a.2 b.1 b.2)
      (hrec : ∀ va, CallbackTouched C env a.1 va → Touched va)
      (rest : TraceTouched C env H Touched k b c) : TraceTouched C env H Touched (k + 1) a c

theorem TraceTouched.mono {C : Capacity} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    {P : HostLayout → GuestMem → Prop} {H : HostCallContract ver env sys P}
    {T₁ T₂ : BitVec 64 → Prop} (hsub : ∀ va, T₁ va → T₂ va) {k : Nat} {a b : ArmHostedState}
    (tr : TraceTouched C env H T₁ k a b) : TraceTouched C env H T₂ k a b := by
  induction tr with
  | zero m => exact .zero m
  | isa h _ ih => exact .isa h ih
  | cb hat hc hrec _ ih => exact .cb hat hc (fun va hv => hsub va (hrec va hv)) ih

theorem TraceTouched.toStepN {C : Capacity} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    {P : HostLayout → GuestMem → Prop} {H : HostCallContract ver env sys P}
    {Touched : BitVec 64 → Prop} {k : Nat} {a b : ArmHostedState}
    (tr : TraceTouched C env H Touched k a b) : StepN (oracleMachine H) k a b := by
  induction tr with
  | zero m => exact .zero m
  | isa h _ ih => exact .succ (.inl h) ih
  | cb hat hc _ _ ih => exact .succ (.inr ⟨hat, hc⟩) ih

/-- Every `StepN (oracleMachine H)` run induces a `TraceTouched` whose `Touched` set contains
    only the rows actually touched by callbacks along that run. -/
theorem traceTouched_of_stepN {C : Capacity} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    {P : HostLayout → GuestMem → Prop} {H : HostCallContract ver env sys P}
    {k : Nat} {a b : ArmHostedState} (r : StepN (oracleMachine H) k a b) :
    ∃ Touched : BitVec 64 → Prop, TraceTouched C env H Touched k a b := by
  induction r with
  | zero m => exact ⟨fun _ => False, .zero m⟩
  | @succ n x y z hstep _ ih =>
    obtain ⟨T, hT⟩ := ih
    rcases hstep with hisa | ⟨hat, hc⟩
    · exact ⟨T, .isa hisa hT⟩
    · exact ⟨fun va => CallbackTouched C env x.1 va ∨ T va,
        .cb hat hc (fun _ hv => .inl hv) (hT.mono (fun _ ht => .inr ht))⟩

/-- If `va₀` is NOT in `Touched` along a `TraceTouched` run of `concreteLazyHost C`, then every step
    of that run is identically a step of `concreteLazyHost (cutCap C (· = va₀))`. -/
theorem traceTouched_stepN_cut {C : Capacity} {ver : Version} {env : HostEnv} (hw : EnvWf env)
    {sys : SyscallHandler} (hsys : MemorySyscalls sys)
    (hmem : env.answers = true → MemSyscalls.BuiltinMem sys)
    {va₀ : BitVec 64} {Touched : BitVec 64 → Prop} (hnot : ¬ Touched va₀)
    {k : Nat} {a b : ArmHostedState}
    (tr : TraceTouched C env (concreteLazyHost C ver env hw hsys hmem) Touched k a b) :
    StepN (oracleMachine (concreteLazyHost (cutCap C (· = va₀)) ver env hw hsys hmem)) k a b := by
  induction tr with
  | zero m => exact .zero m
  | isa h _ ih => exact .succ (.inl h) ih
  | @cb n x y z hat hc hrec _ ih =>
    obtain ⟨herr, hexit, hstep⟩ := hc
    have hk1 : env.faultKind x.1 = 1 := Classical.byContradiction fun hne => by
      have hcb : CallbackTouched C env x.1 va₀ := by unfold CallbackTouched; rw [ite_eq_right hne]; trivial
      exact hnot (hrec va₀ hcb)
    rw [ite_eq_left hk1] at hstep
    obtain ⟨haapcs, hy1, hy2⟩ := hstep
    have hno : ∀ r, physReadOpens C env x.1 r → ¬ (entryFromMem (env.field64 x.1 0x108) r x.1).vmAddr = va₀ := by
      intro r hr heq
      have hcb : CallbackTouched C env x.1 va₀ := by
        unfold CallbackTouched; rw [ite_eq_left hk1]; exact ⟨r, hr, heq⟩
      exact hnot (hrec va₀ hcb)
    have heq : physReadStep (cutCap C (· = va₀)) env x.1 = physReadStep C env x.1 :=
      physReadStep_eq_cut hno
    exact .succ (.inr ⟨hat, herr, hexit, by rw [ite_eq_left hk1]; exact ⟨haapcs, hy1.trans heq.symm, hy2⟩⟩) ih

/-! ## 5. Packaging `concreteArm64Host` and headline whole-image theorems -/

/-- Package `concreteLazyHost C` into an `Arm64Host` for `ExportsProved.image_arm64_skew_lazy_ends`. -/
noncomputable def concreteArm64Host (C : Capacity) {s : Arm64Site} {art : CompiledArtifact}
    {ver : Version} {cfg : AgaveConfig} {sys : SyscallHandler}
    (env : HostEnv) (hw : EnvWf env) (hsys : MemorySyscalls sys)
    (hmem : env.answers = true → MemSyscalls.BuiltinMem sys)
    (hctx : env.ctx = s.ctx) (himg : ImageAt env s.base art.code)
    (hroom : s.fb.toNat + 192 ≤ env.stack.base.toNat + env.stack.len)
    (hdeep : env.stack.base.toNat + 192 + 80 * cfg.maxCallDepth ≤ s.fb.toNat)
    (hplace : s.base ≠ 0#64 ∧ s.base.toNat + 2 ^ 32 ≤ 2 ^ 64) :
    Arm64Host s art ver cfg sys (SkewTableOk C) where
  env := env
  call := concreteLazyHost C ver env hw hsys hmem
  serves := concreteLazyHost_serves C ver env hw hsys hmem
  wf := hw
  ctx := hctx
  img := himg
  room := hroom
  deep := hdeep
  place := hplace

theorem entered_truncExt {C : Capacity} {s : Arm64Site} {art : CompiledArtifact}
    {ver : Version} {cfg : AgaveConfig} {sys : SyscallHandler}
    {env : HostEnv} (hw : EnvWf env) (hsys : MemorySyscalls sys)
    (hmem : env.answers = true → MemSyscalls.BuiltinMem sys)
    (hctx : env.ctx = s.ctx) (himg : ImageAt env s.base art.code)
    (hroom : s.fb.toNat + 192 ≤ env.stack.base.toNat + env.stack.len)
    (hdeep : env.stack.base.toNat + 192 + 80 * cfg.maxCallDepth ≤ s.fb.toNat)
    (hplace : s.base ≠ 0#64 ∧ s.base.toNat + 2 ^ 32 ≤ 2 ^ 64)
    {vm : VmState} {m₀ : ArmHostedState} {L₀ : HostLayout} {i : Nat}
    (hEnt : Entered (concreteArm64Host (ver := ver) C env hw hsys hmem hctx himg hroom hdeep hplace) vm m₀)
    (hmap : GuestMapped ver env L₀ vm.mem m₀.1 (SkewTableOk C))
    (hi : i < vm.mem.extRegions.size) (hpos : 0 < (vm.mem.extRegions[i]!).data.size)
    (hclosed : SoftClosedRow L₀ vm.mem i) :
    Entered (concreteArm64Host (ver := ver) (cutCap C (· = (vm.mem.extRegions[i]!).vaddr.toBitVec)) env hw hsys hmem hctx himg hroom hdeep hplace)
      (withMem vm (truncExt vm.mem i)) m₀ := by
  refine
    { call :=
        { err := hEnt.call.err
          ctx := hEnt.call.ctx
          link := hEnt.call.link
          sp := hEnt.call.sp
          align := hEnt.call.align
          wf := hEnt.call.wf
          room := hEnt.call.room
          regs := hEnt.call.regs
          memory := ⟨L₀, guestMapped_truncExt hmap hi hpos hclosed⟩
          ready := hEnt.call.ready }
      at' := hEnt.at'
      side := hEnt.side
      stack := fun h => ⟨(hEnt.stack h).writable, (hEnt.stack h).small, (hEnt.stack h).covers⟩ }

theorem reads_exit_ne_zero {e : UInt32} {c : Int64} {h r : UInt64} {code : ExitCode} {vm : VmState}
    (R : Reads e c h r code vm) (hne : code ≠ .ok) : e ≠ 0 := by
  by_cases ha : code = .syscallAbort
  · exact R.abort ha
  · rw [R.exit ha]
    intro h0
    exact exitCode_ne_zero hne (congrArg UInt32.toBitVec h0)

/-- **Whole-image ARM64 lazy-read soundness and exact sound read-touched superset.**

For every verified sBPF program compiled by `ExportsProved.compileFor 1` (any `OptPreset`, any
layout hint), any return address `site.ra` outside `env.code` with stack top
`env.stack.base + env.stack.len < site.fb + 192 + 16`, running under `concreteLazyHost C`:
1. Reaches a unique clean return `(k, m_ok)` matching `Sbpf.runFuel` over the full underlying
   account bytes (`Reads`, `HostReads ... (SkewTableOk C)`, `HostSide`), and admits a callback
   touch trace `TraceTouched`.
2. For EVERY `TraceTouched` recording of that run and EVERY non-empty external account `i` that
   starts soft-closed (`ro_len = 0`) and is read by `RunReads.runReads`, `Touched ext[i].vaddr.toBitVec`
   must hold. -/
theorem image_arm64_skew_lazy_touched (C : Capacity)
    (T : Text) (o : OptPreset) {order : Array UInt32} {site : Arm64Site}
    {env : HostEnv} (hw : EnvWf env)
    (hRaOut : ¬ (env.code.base.toNat ≤ site.ra.toNat ∧ site.ra.toNat < env.code.base.toNat + env.code.len))
    (hcode : (compileFor 1 order (T.ir o) (planFor (T.ir o))).code.size ≠ 0)
    {sys : SyscallHandler} (hsys : TargetSyscallWf sys) (hmemSys : MemorySyscalls sys)
    (hmet : SyscallsMetered sys) (hmem : env.answers = true → MemSyscalls.BuiltinMem sys)
    (hctx : env.ctx = site.ctx)
    (himg : ImageAt env site.base (compileFor 1 order (T.ir o) (planFor (T.ir o))).code)
    (hroom : site.fb.toNat + 192 ≤ env.stack.base.toNat + env.stack.len)
    (hSpTop : env.stack.base.toNat + env.stack.len < site.fb.toNat + 192 + 16)
    (hdeep : env.stack.base.toNat + 192 + 80 * T.cfg.maxCallDepth ≤ site.fb.toNat)
    (hplace : site.base ≠ 0#64 ∧ site.base.toNat + 2 ^ 32 ≤ 2 ^ 64)
    {fuel : Nat} {vm vmF : VmState} {m₀ : ArmHostedState}
    (hvm : T.Starts vm) (hprog : ProgOutsideNone env m₀.1.program)
    (hEnt : Entered (concreteArm64Host (ver := T.ver) C env hw hmemSys hmem hctx himg hroom hdeep hplace) vm m₀)
    (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt .ok vmF) :
    let host := concreteArm64Host (ver := T.ver) C env hw hmemSys hmem hctx himg hroom hdeep hplace
    ∃ k m_ok, 1 ≤ k ∧ StepN host.machine k m₀ m_ok ∧
      atCleanReturn site m_ok ∧
      (∀ k' m', StepN host.machine k' m₀ m' → atCleanReturn site m' → m' = m_ok ∧ k' = k) ∧
      Reads (readExitCode site m_ok) (readRemCu site m_ok) (readHaltPc site m_ok)
        (readRetR0 site m_ok) .ok vmF ∧
      HostReads env vmF.mem m_ok.1 (SkewTableOk C) ∧ m_ok.2 = .of vmF ∧
      (∃ Touched, TraceTouched C env host.call Touched k m₀ m_ok) ∧
      (∀ (Touched : BitVec 64 → Prop),
        TraceTouched C env host.call Touched k m₀ m_ok →
        ∀ (L₀ : HostLayout) (i : Nat) (V : SysView),
          GuestMapped T.ver env L₀ vm.mem m₀.1 (SkewTableOk C) →
          TruncSys i V sys →
          i < vm.mem.extRegions.size →
          0 < (vm.mem.extRegions[i]!).data.size →
          SoftClosedRow L₀ vm.mem i →
          (∃ off, runReads T.prog V sys fuel vm (.ext i off)) →
          Touched (vm.mem.extRegions[i]!).vaddr.toBitVec) := by
  intro host
  rcases image_arm64_skew_lazy_ends C T o hcode hsys host hvm hEnt hrun with
    ⟨k, m_ok, hk, hstep, hret, hreads, hfin⟩ | ⟨habs, _⟩
  · obtain ⟨hHR, hside⟩ := hfin rfl hmet
    have huniq : ∀ k' m', StepN host.machine k' m₀ m' → atCleanReturn site m' → m' = m_ok ∧ k' = k :=
      fun k' m' hstep' hret' =>
        arm64_det_unique_return (concreteLazyHost_det C T.ver env hw hmemSys hmem)
          hw hroom hSpTop hprog hRaOut hstep' hstep
          ⟨hret', stepN_oracle_program hstep'⟩ ⟨hret, stepN_oracle_program hstep⟩
    refine ⟨k, m_ok, hk, hstep, hret, huniq, hreads, hHR, hside, traceTouched_of_stepN hstep, ?_⟩
    intro Touched hTr L₀ i V hmap hts hi hpos hclosed hread
    refine Classical.byContradiction fun hnot => ?_
    have hR : Regions vm.mem := GuestMapped.regions hmap
    obtain ⟨code', vm', hrun', hne_ok, hne_ooc⟩ := runFuel_trunc_not_ok hts fuel hR hread hrun
    let va₀ := (vm.mem.extRegions[i]!).vaddr.toBitVec
    let hostCut := concreteArm64Host (ver := T.ver) (cutCap C (· = va₀)) env hw hmemSys hmem hctx himg hroom hdeep hplace
    have hEntCut : Entered hostCut (withMem vm (truncExt vm.mem i)) m₀ :=
      entered_truncExt hw hmemSys hmem hctx himg hroom hdeep hplace hEnt hmap hi hpos hclosed
    have hvmCut : T.Starts (withMem vm (truncExt vm.mem i)) := ⟨hvm.regs, hvm.pc, hvm.frames⟩
    rcases image_arm64_skew_lazy_ends (cutCap C (· = va₀)) T o hcode hsys hostCut hvmCut hEntCut hrun' with
      ⟨k₂, m_err, _, hstep₂, hret₂, hreads₂, _⟩ | ⟨hc', _⟩
    · have hstep₁ : StepN hostCut.machine k m₀ m_ok :=
        traceTouched_stepN_cut hw hmemSys hmem hnot hTr
      have hex_err_u32 : readExitCode site m_err ≠ 0 := reads_exit_ne_zero hreads₂ hne_ok
      obtain ⟨heq, _⟩ := arm64_det_unique_return (concreteLazyHost_det (cutCap C (· = va₀)) T.ver env hw hmemSys hmem)
        hw hroom hSpTop hprog hRaOut hstep₁ hstep₂
        ⟨hret, stepN_oracle_program hstep₁⟩ ⟨hret₂, stepN_oracle_program hstep₂⟩
      have hex_ok : readExitCode site m_ok = 0 := hreads.exit (by decide)
      rw [heq] at hex_ok
      exact hex_err_u32 hex_ok
    · exact hne_ooc hc'
  · cases habs

/-- **Unused soft-closed account: cut-host closure and real-host byte-independence (ARM64).**

Derived directly from `¬ runReads` and `¬ runWrites` (no ad-hoc `hrun_cut` or `hsz0` hypotheses):
1. Running the exact same compiled image from the exact same initial machine state `m₀` under
   `hostCut` (capacity zeroed on `ext[i].vaddr.toBitVec`, so account `i` cannot be opened) reaches
   a unique clean return `(k₂, m_cut)` matching `vmF` in `exitCode`, `remCu`, `haltPc`, `retR0`,
   and `HostSide`, and leaving every row of account `i` physically at `len = 0#64` in `m_cut`'s
   memory.
2. Under the REAL lazy host `concreteLazyHost C`, replacing account `i`'s payload with ANY
   equal-size `ByteArray` `bs` and entering from any matching `m₀_bs` reaches a clean return
   whose `exitCode`, `remCu`, `haltPc`, `retR0`, and `HostSide` are identical to `vmF` and whose
   final guest memory matches `vmF` on every byte outside account `i` (with account `i` preserving
   `bs`). -/
theorem image_arm64_skew_lazy_unused_independent (C : Capacity)
    (T : Text) (o : OptPreset) {order : Array UInt32} {site : Arm64Site}
    {env : HostEnv} (hw : EnvWf env)
    (hRaOut : ¬ (env.code.base.toNat ≤ site.ra.toNat ∧ site.ra.toNat < env.code.base.toNat + env.code.len))
    (hcode : (compileFor 1 order (T.ir o) (planFor (T.ir o))).code.size ≠ 0)
    {sys : SyscallHandler} (hsys : TargetSyscallWf sys) (hmemSys : MemorySyscalls sys)
    (hmet : SyscallsMetered sys) (hmem : env.answers = true → MemSyscalls.BuiltinMem sys)
    (hctx : env.ctx = site.ctx)
    (himg : ImageAt env site.base (compileFor 1 order (T.ir o) (planFor (T.ir o))).code)
    (hroom : site.fb.toNat + 192 ≤ env.stack.base.toNat + env.stack.len)
    (hSpTop : env.stack.base.toNat + env.stack.len < site.fb.toNat + 192 + 16)
    (hdeep : env.stack.base.toNat + 192 + 80 * T.cfg.maxCallDepth ≤ site.fb.toNat)
    (hplace : site.base ≠ 0#64 ∧ site.base.toNat + 2 ^ 32 ≤ 2 ^ 64)
    {fuel : Nat} {vm vmF : VmState} {m₀ : ArmHostedState} {L₀ : HostLayout} {i : Nat} {V : SysView}
    (hvm : T.Starts vm) (hprog : ProgOutsideNone env m₀.1.program)
    (hEnt : Entered (concreteArm64Host (ver := T.ver) C env hw hmemSys hmem hctx himg hroom hdeep hplace) vm m₀)
    (hmap : GuestMapped T.ver env L₀ vm.mem m₀.1 (SkewTableOk C))
    (hun : UnusedSys i V sys) (hlike : SysLike V sys sys)
    (hi : i < vm.mem.extRegions.size) (hpos : 0 < (vm.mem.extRegions[i]!).data.size)
    (hclosed : SoftClosedRow L₀ vm.mem i)
    (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt .ok vmF)
    (hnr : ¬ ∃ off, runReads T.prog V sys fuel vm (.ext i off))
    (hnw : ¬ ∃ off, runWrites T.prog V sys fuel vm (.ext i off)) :
    let host := concreteArm64Host (ver := T.ver) C env hw hmemSys hmem hctx himg hroom hdeep hplace
    let va₀ := (vm.mem.extRegions[i]!).vaddr.toBitVec
    let hostCut := concreteArm64Host (ver := T.ver) (cutCap C (· = va₀)) env hw hmemSys hmem hctx himg hroom hdeep hplace
    (∃ k m_cut, 1 ≤ k ∧ StepN hostCut.machine k m₀ m_cut ∧
      atCleanReturn site m_cut ∧
      (∀ k' m', StepN hostCut.machine k' m₀ m' → atCleanReturn site m' → m' = m_cut ∧ k' = k) ∧
      Reads (readExitCode site m_cut) (readRemCu site m_cut) (readHaltPc site m_cut)
        (readRetR0 site m_cut) .ok vmF ∧
      HostReads env (truncExt vmF.mem i) m_cut.1 (SkewTableOk (cutCap C (· = va₀))) ∧
      m_cut.2 = .of vmF ∧
      ∃ L_cut,
        X64HostOracle.AccountsAt (fun k e => EntryAt e m_cut.1 (env.field64 m_cut.1 0x108 + BitVec.ofNat 64 (32 * k)))
          m_cut.1.mem (env.field64 m_cut.1 0x110) (truncExt vmF.mem i) L_cut (SkewTableOk (cutCap C (· = va₀))) ∧
        ∀ r, r < L_cut.count → L_cut.home r = .ext i →
          (L_cut.ext r).len = 0#64 ∧
          read_mem_bytes 8 (env.field64 m_cut.1 0x108 + BitVec.ofNat 64 (32 * r) + 8#64) m_cut.1 = 0#64) ∧
    (∀ (bs : ByteArray) (m₀_bs : ArmHostedState),
      bs.size = (vm.mem.extRegions[i]!).data.size →
      Entered host (withMem vm (replaceExt vm.mem i bs)) m₀_bs →
      ∃ (k_bs : Nat) (m_bs : ArmHostedState) (vmF_bs : VmState), 1 ≤ k_bs ∧ StepN host.machine k_bs m₀_bs m_bs ∧
        atCleanReturn site m_bs ∧
        Reads (readExitCode site m_bs) (readRemCu site m_bs) (readHaltPc site m_bs)
          (readRetR0 site m_bs) .ok vmF ∧
        HostReads env vmF_bs.mem m_bs.1 (SkewTableOk C) ∧
        m_bs.2 = .of vmF ∧
        (∀ p, (∀ o, p ≠ .ext i o) → byteAt vmF_bs.mem p = byteAt vmF.mem p) ∧
        (∀ o, byteAt vmF_bs.mem (.ext i o) = byteAt (replaceExt vm.mem i bs) (.ext i o))) := by
  intro host va₀ hostCut
  have hR : Regions vm.mem := GuestMapped.regions hmap
  have hrun_cut : Sbpf.runFuel T.prog sys fuel (withMem vm (truncExt vm.mem i)) =
      .halt .ok (withMem vmF (truncExt vmF.mem i)) :=
    runFuel_trunc_of_unused hun fuel hR hnr hnw hrun
  constructor
  · have hEntCut : Entered hostCut (withMem vm (truncExt vm.mem i)) m₀ :=
      entered_truncExt hw hmemSys hmem hctx himg hroom hdeep hplace hEnt hmap hi hpos hclosed
    have hvmCut : T.Starts (withMem vm (truncExt vm.mem i)) := ⟨hvm.regs, hvm.pc, hvm.frames⟩
    rcases image_arm64_skew_lazy_ends (cutCap C (· = va₀)) T o hcode hsys hostCut hvmCut hEntCut hrun_cut with
      ⟨k, m_cut, hk, hstep, hret, hreads, hfin⟩ | ⟨habs, _⟩
    · obtain ⟨hHR, hside⟩ := hfin rfl hmet
      obtain ⟨L_cut, hAcc⟩ := hHR.accounts
      have huniq : ∀ k' m', StepN hostCut.machine k' m₀ m' → atCleanReturn site m' → m' = m_cut ∧ k' = k :=
        fun k' m' hstep' hret' =>
          arm64_det_unique_return (concreteLazyHost_det (cutCap C (· = va₀)) T.ver env hw hmemSys hmem)
            hw hroom hSpTop hprog hRaOut hstep' hstep
            ⟨hret', stepN_oracle_program hstep'⟩ ⟨hret, stepN_oracle_program hstep⟩
      have hreads_vmF : Reads (readExitCode site m_cut) (readRemCu site m_cut) (readHaltPc site m_cut)
          (readRetR0 site m_cut) .ok vmF :=
        ⟨hreads.exit, hreads.abort, hreads.cu, hreads.haltPc, hreads.r0⟩
      refine ⟨k, m_cut, hk, hstep, hret, huniq, hreads_vmF, hHR, hside, L_cut, hAcc, ?_⟩
      intro r hr hhome
      have hv := (hAcc.table.logical.home r hr).1
      change Owner.Valid (truncExt vmF.mem i) (L_cut.home r) at hv
      rw [hhome] at hv
      have hiF : i < vmF.mem.extRegions.size := by simpa [Owner.Valid, truncExt_size] using hv
      have hp := hAcc.table.piece r hr
      rw [hhome] at hp
      simp only [regionOf] at hp
      have hzero : ((truncExt vmF.mem i).extRegions[i]!).data.size = 0 := by
        simp [truncExt_get_eq vmF.mem hiF]
      have hlo := hp.lo
      have hhi := hp.hi
      dsimp only [withMem] at hlo hhi
      have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
      have hlen0 : (L_cut.ext r).len = 0#64 := BitVec.eq_of_toNat_eq (by omega)
      exact ⟨hlen0, (hAcc.entries r hr).2.1.trans hlen0⟩
    · cases habs
  · intro bs m₀_bs hbs hEnt_bs
    obtain ⟨vmF_bs, hrun_bs, halike, hfol⟩ := runFuel_replaceExt_of_unused hlike hi hbs hnr hrun
    have hvm_bs : T.Starts (withMem vm (replaceExt vm.mem i bs)) := ⟨hvm.regs, hvm.pc, hvm.frames⟩
    rcases image_arm64_skew_lazy_ends C T o hcode hsys host hvm_bs hEnt_bs hrun_bs with
      ⟨k_bs, m_bs, hk_bs, hstep_bs, hret_bs, hreads_bs, hfin_bs⟩ | ⟨habs, _⟩
    · obtain ⟨hHR_bs, hside_bs⟩ := hfin_bs rfl hmet
      have hreads_vmF : Reads (readExitCode site m_bs) (readRemCu site m_bs) (readHaltPc site m_bs)
          (readRetR0 site m_bs) .ok vmF := by
        rw [halike.rest] at hreads_bs
        exact ⟨hreads_bs.exit, hreads_bs.abort, hreads_bs.cu, hreads_bs.haltPc, hreads_bs.r0⟩
      have hside_vmF : m_bs.2 = .of vmF := by
        rw [halike.rest] at hside_bs; exact hside_bs
      refine ⟨k_bs, m_bs, vmF_bs, hk_bs, hstep_bs, hret_bs, hreads_vmF, hHR_bs, hside_vmF, ?_, ?_⟩
      · intro p hne
        by_cases hw_p : runWrites T.prog V sys fuel vm p
        · exact (hfol.stored p hw_p).symm
        · obtain ⟨h1, h2⟩ := hfol.kept p hw_p
          rw [h2, h1]
          exact byteAt_replaceExt_ne vm.mem bs hne
      · intro o
        have hnw_o : ¬ runWrites T.prog V sys fuel vm (.ext i o) := fun hw_o => hnw ⟨o, hw_o⟩
        exact (hfol.kept (.ext i o) hnw_o).2
    · cases habs

/-- **Bridge to the real lazy host `C`'s run `m_ok` (ARM64).**

Whenever a `TraceTouched` recording of the REAL lazy host `concreteLazyHost C`'s execution
`(k, m_ok)` does not touch unused soft-closed account `i` (`¬ Touched ext[i].vaddr.toBitVec`),
`m_ok` is identically equal to the cut-host return state `m_cut` (`m_ok = m_cut ∧ k = k₂`) and
every row of account `i` remains physically at `len = 0#64` in `m_ok`'s own memory. -/
theorem image_arm64_skew_lazy_closed_of_untouched (C : Capacity)
    (T : Text) (o : OptPreset) {order : Array UInt32} {site : Arm64Site}
    {env : HostEnv} (hw : EnvWf env)
    (hRaOut : ¬ (env.code.base.toNat ≤ site.ra.toNat ∧ site.ra.toNat < env.code.base.toNat + env.code.len))
    (hcode : (compileFor 1 order (T.ir o) (planFor (T.ir o))).code.size ≠ 0)
    {sys : SyscallHandler} (hsys : TargetSyscallWf sys) (hmemSys : MemorySyscalls sys)
    (hmet : SyscallsMetered sys) (hmem : env.answers = true → MemSyscalls.BuiltinMem sys)
    (hctx : env.ctx = site.ctx)
    (himg : ImageAt env site.base (compileFor 1 order (T.ir o) (planFor (T.ir o))).code)
    (hroom : site.fb.toNat + 192 ≤ env.stack.base.toNat + env.stack.len)
    (hSpTop : env.stack.base.toNat + env.stack.len < site.fb.toNat + 192 + 16)
    (hdeep : env.stack.base.toNat + 192 + 80 * T.cfg.maxCallDepth ≤ site.fb.toNat)
    (hplace : site.base ≠ 0#64 ∧ site.base.toNat + 2 ^ 32 ≤ 2 ^ 64)
    {fuel : Nat} {vm vmF : VmState} {m₀ m_ok : ArmHostedState} {k : Nat}
    {Touched : BitVec 64 → Prop} {L₀ : HostLayout} {i : Nat} {V : SysView}
    (hvm : T.Starts vm) (hprog : ProgOutsideNone env m₀.1.program)
    (hEnt : Entered (concreteArm64Host (ver := T.ver) C env hw hmemSys hmem hctx himg hroom hdeep hplace) vm m₀)
    (hmap : GuestMapped T.ver env L₀ vm.mem m₀.1 (SkewTableOk C))
    (hun : UnusedSys i V sys) (hlike : SysLike V sys sys)
    (hi : i < vm.mem.extRegions.size) (hpos : 0 < (vm.mem.extRegions[i]!).data.size)
    (hclosed : SoftClosedRow L₀ vm.mem i)
    (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt .ok vmF)
    (hnr : ¬ ∃ off, runReads T.prog V sys fuel vm (.ext i off))
    (hnw : ¬ ∃ off, runWrites T.prog V sys fuel vm (.ext i off))
    (hTr : TraceTouched C env (concreteArm64Host (ver := T.ver) C env hw hmemSys hmem hctx himg hroom hdeep hplace).call Touched k m₀ m_ok)
    (hret : atCleanReturn site m_ok)
    (hnot : ¬ Touched (vm.mem.extRegions[i]!).vaddr.toBitVec) :
    let va₀ := (vm.mem.extRegions[i]!).vaddr.toBitVec
    HostReads env (truncExt vmF.mem i) m_ok.1 (SkewTableOk (cutCap C (· = va₀))) ∧
    ∃ L_ok,
      X64HostOracle.AccountsAt (fun k e => EntryAt e m_ok.1 (env.field64 m_ok.1 0x108 + BitVec.ofNat 64 (32 * k)))
        m_ok.1.mem (env.field64 m_ok.1 0x110) (truncExt vmF.mem i) L_ok (SkewTableOk (cutCap C (· = va₀))) ∧
      ∀ r, r < L_ok.count → L_ok.home r = .ext i →
        (L_ok.ext r).len = 0#64 ∧
        read_mem_bytes 8 (env.field64 m_ok.1 0x108 + BitVec.ofNat 64 (32 * r) + 8#64) m_ok.1 = 0#64 := by
  intro va₀
  obtain ⟨⟨k₂, m_cut, _, _, _, huniqCut, _, hHR_cut, _, L_cut, hAcc_cut, hZero_cut⟩, _⟩ :=
    image_arm64_skew_lazy_unused_independent C T o hw hRaOut hcode hsys hmemSys hmet hmem hctx himg
      hroom hSpTop hdeep hplace hvm hprog hEnt hmap hun hlike hi hpos hclosed hrun hnr hnw
  have hstep_cut : StepN (concreteArm64Host (ver := T.ver) (cutCap C (· = va₀)) env hw hmemSys hmem hctx himg hroom hdeep hplace).machine k m₀ m_ok :=
    traceTouched_stepN_cut hw hmemSys hmem hnot hTr
  obtain ⟨heq, _⟩ := huniqCut k m_ok hstep_cut hret
  rw [heq]
  exact ⟨hHR_cut, L_cut, hAcc_cut, hZero_cut⟩

#trjitt_verify_axioms arm64_det_unique_return
#trjitt_verify_axioms concreteLazyHost
#trjitt_verify_axioms guestMapped_truncExt
#trjitt_verify_axioms traceTouched_stepN_cut
#trjitt_verify_axioms image_arm64_skew_lazy_touched
#trjitt_verify_axioms image_arm64_skew_lazy_unused_independent
#trjitt_verify_axioms image_arm64_skew_lazy_closed_of_untouched

end Trjitt.Backend.Arm64SkewWholeTouched
