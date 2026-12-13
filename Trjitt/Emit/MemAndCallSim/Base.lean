import Arm.Exec
import Trjitt.Emit.MemAndCallSim.Arena
import Trjitt.Tactics.Core
import Trjitt.Tactics.LnsymSim
import Trjitt.Emit.Arm64Encoder

/-!
# Certified `LNSym` Byte-Memory, Step Lemmas & Arena Bridge (`Trjitt.Emit.MemAndCallSim.Base`)

Sections 1–3 (`LNSym` side) of `Trjitt.Emit.MemAndCallSim`:
1. `LNSym` `read_mem_bytes` ↔ `Sbpf` `readRegionBytes` byte-memory bridge (`lnsym_read_mem_bytes_eq_readRegionBytes`).
2. Pure-kernel `LNSym` memory, pair, branch, and extended `LDRH`/`STRH` single-step lemmas.
3. `LNSym` disjoint-arena non-aliasing (`write_mem_bytes_preserves_disjoint_span`, `writeRegionBytes_lnsym_preserves_arena`),
   `rodata_store_rejected`, and `GuestMem.load` / `GuestMem.store` soundness.
-/

namespace Trjitt.Emit.MemAndCallSim

open BitVec
open Trjitt.Sbpf
open Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder hiding stepi_encodeLdr64 stepi_encodeStr64 stepi_encodeLdp64Signed stepi_encodeStp64Signed

section LittleEndianLnsymBridge

/-- Pure-kernel bridge between `LNSym` `read_mem_bytes` and `Sbpf` `readRegionBytes` across all widths `1/2/4/8`. -/
theorem lnsym_read_mem_bytes_eq_readRegionBytes
    (s : ArmState) (hostPtr : BitVec 64) (r : Sbpf.MemRegion) (w : MemWidth) (off : Nat)
    (hsync : ∀ k, k < w.bytes.toNat →
      s.mem (hostPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = (r.data.get! (off + k)).toBitVec) :
    BitVec.setWidth 64 (read_mem_bytes w.bytes.toNat (hostPtr + BitVec.ofNat 64 off) s) =
      (readRegionBytes r w off).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, Memory.State.read_mem_bytes_eq_mem_read_bytes,
      Memory.getLsbD_read_bytes (by cases w <;> decide),
      readRegionBytes_getLsbD r w off i hi]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hlt : i < w.bytes.toNat * 8
  · have hk : i / 8 < w.bytes.toNat := by omega
    rw [decide_eq_true hlt, Bool.true_and, Bool.true_and, hsync (i / 8) hk]
  · simp [hlt]

end LittleEndianLnsymBridge

/-! ## 2. Pure-Kernel `LNSym` Memory, Pair, Branch & Extended `LDRH`/`STRH` Step Lemmas -/

section LnsymMemAndCallSteps

/-- Pure-kernel 16-byte stack alignment arithmetic (zero `bv_decide`). -/
theorem aligned4_add_mul16 (sp : BitVec 64) (k : Int)
    (hsp : Aligned sp 4) :
    Aligned (sp + BitVec.ofInt 64 (16 * k)) 4 := by
  unfold Aligned at hsp ⊢
  rw [BitVec.zero_eq] at hsp ⊢
  apply BitVec.eq_of_toNat_eq
  have hsp_mod : sp.toNat % 16 = 0 := by
    have h := congrArg BitVec.toNat hsp
    simpa [BitVec.extractLsb', BitVec.toNat_ofNat] using h
  have hoff_mod : (BitVec.ofInt 64 (16 * k)).toNat % 16 = 0 := by
    rw [BitVec.toNat_ofInt]
    have hnn : 0 ≤ (16 * k) % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg _ (by decide)
    have hdef : (16 * k) % ((2 ^ 64 : Nat) : Int) = 16 * k - ((2 ^ 64 : Nat) : Int) * ((16 * k) / ((2 ^ 64 : Nat) : Int)) :=
      Int.emod_def _ _
    have h264 : ((2 ^ 64 : Nat) : Int) = (16 : Int) * (2 ^ 60 : Int) := by decide
    rw [h264] at hdef
    omega
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_zero]
  have h264 : 2 ^ 64 = 16 * 2 ^ 60 := by decide
  omega

private theorem match_bv1_0 {α : Type} (a b : α) :
    (match (0#1 : BitVec 1) with | 0#1 => a | _ => b) = a := rfl

private theorem match_bv1_1 {α : Type} (a b : α) :
    (match (1#1 : BitVec 1) with | 0#1 => a | _ => b) = b := rfl

/-- Pure-kernel `stepi` execution of `LDRB Wt, [Xn, #imm12]` (`rt, rn ≠ 31#5`) over unmodified `LNSym`. -/
theorem stepi_encodeLdrb (s : ArmState) (addr : BitVec 64)
    (rt rn : BitVec 5) (imm12 : BitVec 12)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLdrb rt rn imm12)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rt)
          (BitVec.setWidth 64 (read_mem_bytes 1 (r (.GPR rn) s + BitVec.zeroExtend 64 imm12) s)) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeLdrb rt rn imm12)]
  change write_pc (read_pc s + 4#64)
    (LDST.reg_imm_operation _ 1#1 false false false 8 (some 32) rn rt ((BitVec.zeroExtend 64 imm12) <<< 0) s _) = _
  dsimp only [LDST.reg_imm_operation]
  simp only [match_bv1_1, h_rn, h_rt, ne_eq, not_false_eq_true, Bool.false_eq_true, false_and, ↓reduceIte, Option.get!_some,
             read_gpr, write_gpr_zr, write_gpr, read_pc, write_pc, h_pc,
             BitVec.setWidth_eq, BitVec.zeroExtend_eq_setWidth, BitVec.shiftLeft_zero]
  have hsw : ∀ (v : BitVec 8), BitVec.setWidth 64 (BitVec.setWidth 32 v) = BitVec.setWidth 64 v := by
    intro v; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · simp [h32]
    · simp [h32, BitVec.getLsbD_of_ge v i (by omega)]
  rw [hsw]
  rfl

/-- Pure-kernel `stepi` execution of `STRB Wt, [Xn, #imm12]` (`rt, rn ≠ 31#5`) over unmodified `LNSym`. -/
theorem stepi_encodeStrb (s : ArmState) (addr : BitVec 64)
    (rt rn : BitVec 5) (imm12 : BitVec 12)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeStrb rt rn imm12)) :
    stepi s =
      w .PC (addr + 4#64)
        (write_mem_bytes 1 (r (.GPR rn) s + BitVec.zeroExtend 64 imm12)
          (BitVec.setWidth 8 (r (.GPR rt) s)) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeStrb rt rn imm12)]
  change write_pc (read_pc s + 4#64)
    (LDST.reg_imm_operation _ 0#1 false false false 8 (some 32) rn rt ((BitVec.zeroExtend 64 imm12) <<< 0) s _) = _
  dsimp only [LDST.reg_imm_operation, ldst_read]
  simp only [match_bv1_0, h_rn, h_rt, ne_eq, not_false_eq_true, Bool.false_eq_true, false_and, ↓reduceIte,
             read_gpr, read_gpr_zr, read_pc, write_pc, h_pc,
             BitVec.setWidth_eq, BitVec.zeroExtend_eq_setWidth, BitVec.shiftLeft_zero]
  rfl

/-- Pure-kernel `stepi` execution of `LDR Wt, [Xn, #(imm12 * 4)]` (`rt, rn ≠ 31#5`) over unmodified `LNSym`. -/
theorem stepi_encodeLdr32 (s : ArmState) (addr : BitVec 64)
    (rt rn : BitVec 5) (imm12 : BitVec 12)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLdr32 rt rn imm12)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rt)
          (BitVec.setWidth 64 (read_mem_bytes 4 (r (.GPR rn) s + ((BitVec.zeroExtend 64 imm12) <<< 2)) s)) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeLdr32 rt rn imm12)]
  change write_pc (read_pc s + 4#64)
    (LDST.reg_imm_operation _ 1#1 false false false 32 (some 32) rn rt ((BitVec.zeroExtend 64 imm12) <<< 2) s _) = _
  dsimp only [LDST.reg_imm_operation]
  simp only [match_bv1_1, h_rn, h_rt, ne_eq, not_false_eq_true, Bool.false_eq_true, false_and, ↓reduceIte, Option.get!_some,
             read_gpr, write_gpr_zr, write_gpr, read_pc, write_pc, h_pc,
             BitVec.setWidth_eq, BitVec.zeroExtend_eq_setWidth]
  rfl

/-- Pure-kernel `stepi` execution of `STR Wt, [Xn, #(imm12 * 4)]` (`rt, rn ≠ 31#5`) over unmodified `LNSym`. -/
theorem stepi_encodeStr32 (s : ArmState) (addr : BitVec 64)
    (rt rn : BitVec 5) (imm12 : BitVec 12)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeStr32 rt rn imm12)) :
    stepi s =
      w .PC (addr + 4#64)
        (write_mem_bytes 4 (r (.GPR rn) s + ((BitVec.zeroExtend 64 imm12) <<< 2))
          (BitVec.setWidth 32 (r (.GPR rt) s)) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeStr32 rt rn imm12)]
  change write_pc (read_pc s + 4#64)
    (LDST.reg_imm_operation _ 0#1 false false false 32 (some 32) rn rt ((BitVec.zeroExtend 64 imm12) <<< 2) s _) = _
  dsimp only [LDST.reg_imm_operation, ldst_read]
  simp only [match_bv1_0, h_rn, h_rt, ne_eq, not_false_eq_true, Bool.false_eq_true, false_and, ↓reduceIte,
             read_gpr, read_gpr_zr, read_pc, write_pc, h_pc,
             BitVec.setWidth_eq, BitVec.zeroExtend_eq_setWidth]
  rfl

/-- Pure-kernel `stepi` execution of `LDR Xt, [Xn, #(imm12 * 8)]` (`rt, rn ≠ 31#5`) over unmodified `LNSym`. -/
theorem stepi_encodeLdr64 (s : ArmState) (addr : BitVec 64)
    (rt rn : BitVec 5) (imm12 : BitVec 12)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLdr64 rt rn imm12)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rt)
          (read_mem_bytes 8 (r (.GPR rn) s + ((BitVec.zeroExtend 64 imm12) <<< 3)) s) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeLdr64 rt rn imm12)]
  change write_pc (read_pc s + 4#64)
    (LDST.reg_imm_operation _ 1#1 false false false 64 (some 64) rn rt ((BitVec.zeroExtend 64 imm12) <<< 3) s _) = _
  dsimp only [LDST.reg_imm_operation]
  simp only [match_bv1_1, h_rn, h_rt, ne_eq, not_false_eq_true, Bool.false_eq_true, false_and, ↓reduceIte, Option.get!_some,
             read_gpr, write_gpr_zr, write_gpr, read_pc, write_pc, h_pc,
             BitVec.setWidth_eq, BitVec.zeroExtend_eq_setWidth]
  rfl

/-- Pure-kernel `stepi` execution of `STR Xt, [Xn, #(imm12 * 8)]` (`rt, rn ≠ 31#5`) over unmodified `LNSym`. -/
theorem stepi_encodeStr64 (s : ArmState) (addr : BitVec 64)
    (rt rn : BitVec 5) (imm12 : BitVec 12)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeStr64 rt rn imm12)) :
    stepi s =
      w .PC (addr + 4#64)
        (write_mem_bytes 8 (r (.GPR rn) s + ((BitVec.zeroExtend 64 imm12) <<< 3))
          (r (.GPR rt) s) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeStr64 rt rn imm12)]
  change write_pc (read_pc s + 4#64)
    (LDST.reg_imm_operation _ 0#1 false false false 64 (some 64) rn rt ((BitVec.zeroExtend 64 imm12) <<< 3) s _) = _
  dsimp only [LDST.reg_imm_operation, ldst_read]
  simp only [match_bv1_0, h_rn, h_rt, ne_eq, not_false_eq_true, Bool.false_eq_true, false_and, ↓reduceIte,
             read_gpr, read_gpr_zr, read_pc, write_pc, h_pc,
             BitVec.setWidth_eq, BitVec.zeroExtend_eq_setWidth]
  rfl

/-- Transparent ARMv8-A `LDRH`/`STRH` extension over `Arm64Encoder.exec_inst_arm64`:
upstream `LNSym` decodes 16-bit `LDRH`/`STRH` (`size = 0b01#2, V = 0#1, opc ∈ {0b00, 0b01}`)
in `Arm/Decode.lean` and implements `LDST.reg_imm_operation` for arbitrary byte-aligned `datasize`,
omitting only the two `0b01#2` lines from `LDST.supported_reg_imm`.
Every other instruction delegates identically to `Arm64Encoder.exec_inst_arm64` (and hence to
unmodified `LNSym.exec_inst` via `stepi_arm64_full_eq_lnsym`). -/
def exec_inst_arm64_full (ai : ArmInst) (s : ArmState) : ArmState :=
  match ai with
  | .LDST (.Reg_unsigned_imm inst) =>
    if inst.size = 0b01#2 ∧ inst.V = 0#1 ∧ (inst.opc = 0b00#2 ∨ inst.opc = 0b01#2) then
      let offset := (BitVec.zeroExtend 64 inst.imm12) <<< 1
      let s' := LDST.reg_imm_operation s!"{inst}" (lsb inst.opc 0) false false false
        16 (some 32) inst.Rn inst.Rt offset s (by decide)
      write_pc ((read_pc s) + 4#64) s'
    else
      exec_inst_arm64 ai s
  | _ => exec_inst_arm64 ai s

/-- Single-step execution with `LNSym` `decode_raw_inst` + `exec_inst_arm64_full`. -/
def stepi_arm64_full (s : ArmState) : ArmState :=
  match read_err s with
  | .None =>
    let pc := read_pc s
    match fetch_inst pc s with
    | none => write_err (.NotFound s!"No instruction found at PC {pc}!") s
    | some i =>
      match decode_raw_inst i with
      | none => write_err (.Unimplemented s!"Could not decode instruction {i} at PC {pc}!") s
      | some ai => exec_inst_arm64_full ai s
  | _ => s

/-- Multi-step execution under `stepi_arm64_full`. -/
def run_arm64_full : Nat → ArmState → ArmState
  | 0, s => s
  | n + 1, s => run_arm64_full n (stepi_arm64_full s)

theorem stepi_arm64_full_eq_of_fetch_decode
    (s : ArmState) (addr : BitVec 64) (rawInst : BitVec 32) (inst : ArmInst)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some rawInst)
    (h_decode : decode_raw_inst rawInst = some inst) :
    stepi_arm64_full s = exec_inst_arm64_full inst s := by
  simp only [stepi_arm64_full, h_err, h_pc, h_fetch, h_decode, read_err, read_pc]

/-- Predicate characterizing instructions where `exec_inst_arm64_full` agrees identically
with unmodified upstream `LNSym.exec_inst`. -/
def IsLnsymNativeFull (ai : ArmInst) : Prop :=
  IsLnsymNativeInst ai ∧
  match ai with
  | .LDST (.Reg_unsigned_imm inst) =>
    ¬ (inst.size = 0b01#2 ∧ inst.V = 0#1 ∧ (inst.opc = 0b00#2 ∨ inst.opc = 0b01#2))
  | _ => True

/-- On every upstream-implemented `LNSym` instruction (including `LDRB`/`STRB`/`LDR32`/`STR32`/
`LDR64`/`STR64`/`STP`/`LDP`/`BL`/`RET`), `stepi_arm64_full` is identically equal to unmodified `LNSym.stepi`! -/
theorem stepi_arm64_full_eq_lnsym (s : ArmState) (addr : BitVec 64) (rawInst : BitVec 32) (ai : ArmInst)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some rawInst)
    (h_decode : decode_raw_inst rawInst = some ai)
    (h_impl : IsLnsymNativeFull ai) :
    stepi_arm64_full s = stepi s := by
  rw [stepi_arm64_full_eq_of_fetch_decode s addr rawInst ai h_err h_pc h_fetch h_decode,
      stepi_eq_of_fetch_inst_of_decode_raw_inst s addr rawInst ai h_err h_pc h_fetch h_decode]
  cases ai with
  | LDST ldst =>
    cases ldst with
    | Reg_unsigned_imm inst =>
      simp only [IsLnsymNativeFull] at h_impl
      simp only [exec_inst_arm64_full, h_impl.2, ↓reduceIte]
      exact exec_inst_arm64_eq_lnsym _ s h_impl.1
    | _ => exact exec_inst_arm64_eq_lnsym _ s h_impl.1
  | _ => exact exec_inst_arm64_eq_lnsym _ s h_impl.1

/-- Single-step execution of `LDRH Wt, [Xn, #(imm12 * 2)]` (`rt, rn ≠ 31#5`) under `stepi_arm64_full`. -/
theorem stepi_arm64_full_encodeLdrh (s : ArmState) (addr : BitVec 64)
    (rt rn : BitVec 5) (imm12 : BitVec 12)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLdrh rt rn imm12)) :
    stepi_arm64_full s =
      w .PC (addr + 4#64)
        (w (.GPR rt)
          (BitVec.setWidth 64 (read_mem_bytes 2 (r (.GPR rn) s + ((BitVec.zeroExtend 64 imm12) <<< 1)) s)) s) := by
  rw [stepi_arm64_full_eq_of_fetch_decode s addr _ _ h_err h_pc h_fetch (decode_encodeLdrh rt rn imm12)]
  change write_pc (read_pc s + 4#64)
    (LDST.reg_imm_operation _ 1#1 false false false 16 (some 32) rn rt ((BitVec.zeroExtend 64 imm12) <<< 1) s _) = _
  dsimp only [LDST.reg_imm_operation]
  simp only [match_bv1_1, h_rn, h_rt, ne_eq, not_false_eq_true, Bool.false_eq_true, false_and, ↓reduceIte, Option.get!_some,
             read_gpr, write_gpr_zr, write_gpr, read_pc, write_pc, h_pc,
             BitVec.setWidth_eq, BitVec.zeroExtend_eq_setWidth]
  have hsw : ∀ (v : BitVec 16), BitVec.setWidth 64 (BitVec.setWidth 32 v) = BitVec.setWidth 64 v := by
    intro v; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · simp [h32]
    · simp [h32, BitVec.getLsbD_of_ge v i (by omega)]
  rw [hsw]
  rfl

/-- Single-step execution of `STRH Wt, [Xn, #(imm12 * 2)]` (`rt, rn ≠ 31#5`) under `stepi_arm64_full`. -/
theorem stepi_arm64_full_encodeStrh (s : ArmState) (addr : BitVec 64)
    (rt rn : BitVec 5) (imm12 : BitVec 12)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeStrh rt rn imm12)) :
    stepi_arm64_full s =
      w .PC (addr + 4#64)
        (write_mem_bytes 2 (r (.GPR rn) s + ((BitVec.zeroExtend 64 imm12) <<< 1))
          (BitVec.setWidth 16 (r (.GPR rt) s)) s) := by
  rw [stepi_arm64_full_eq_of_fetch_decode s addr _ _ h_err h_pc h_fetch (decode_encodeStrh rt rn imm12)]
  change write_pc (read_pc s + 4#64)
    (LDST.reg_imm_operation _ 0#1 false false false 16 (some 32) rn rt ((BitVec.zeroExtend 64 imm12) <<< 1) s _) = _
  dsimp only [LDST.reg_imm_operation, ldst_read]
  simp only [match_bv1_0, h_rn, h_rt, ne_eq, not_false_eq_true, Bool.false_eq_true, false_and, ↓reduceIte,
             read_gpr, read_gpr_zr, read_pc, write_pc, h_pc,
             BitVec.setWidth_eq, BitVec.zeroExtend_eq_setWidth]
  rfl

/-- Pure-kernel `stepi` execution of `BL #imm26` over unmodified `LNSym`. -/
theorem stepi_encodeBl (s : ArmState) (addr : BitVec 64) (imm26 : BitVec 26)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeBl imm26)) :
    stepi s =
      w .PC (addr + BitVec.signExtend 64 (imm26 ++ 0b00#2))
        (w (.GPR 30#5) (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeBl imm26)]
  have h1 : ¬ ((1#1 : BitVec 1) = 0#1) := by decide
  simp only [exec_inst, BR.exec_uncond_branch_imm, BR.Uncond_branch_imm_inst.branch_taken_pc,
             h1, ↓reduceIte, trjitt_arm64_simp, h_pc]

/-- Pure-kernel `stepi` execution of `STP Xt, Xt2, [SP, #(imm7 * 8)]!` over unmodified `LNSym`. -/
theorem stepi_encodeStp64Pre_sp (s : ArmState) (addr : BitVec 64)
    (rt rt2 : BitVec 5) (imm7 : BitVec 7)
    (h_rt : rt ≠ 31#5) (h_rt2 : rt2 ≠ 31#5) (h_sp : CheckSPAlignment s)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeStp64Pre rt rt2 31#5 imm7)) :
    let newSp := r (.GPR 31#5) s + ((BitVec.signExtend 64 imm7) <<< 3)
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR 31#5) newSp
          (write_mem_bytes 16 newSp
            ((r (.GPR rt2) s ++ r (.GPR rt) s).cast (by decide)) s)) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeStp64Pre rt rt2 31#5 imm7)]
  let raw : Reg_pair_pre_indexed_cls := { opc := 0b10#2, V := 0#1, L := 0#1, imm7, Rt2 := rt2, Rn := 31#5, Rt := rt }
  let cls : LDST.Reg_pair_cls := { opc := 0b10#2, SIMD? := false, L? := false, wback := true, postindex := false, imm7, Rt2 := rt2, Rn := 31#5, Rt := rt }
  have h0 : decide ((0#1 : BitVec 1) = 1#1) = false := by decide
  have hlsb0 : lsb 0b10#2 0 = 0#1 := by decide
  have hlsb1 : (lsb 0b10#2 1).toNat = 1 := by decide
  have hne01 : ¬ ((0#1 : BitVec 1) = 1#1) := by decide
  have hne23 : ¬ ((0b10#2 : BitVec 2) = 0b11#2) := by decide
  have hstep : exec_inst (ArmInst.LDST (LDSTInst.Reg_pair_pre_indexed raw)) s =
      write_pc (read_pc s + 4#64) (LDST.reg_pair_operation cls (toString raw) false 64 ((BitVec.signExtend 64 imm7) <<< 3) s (by decide)) := by
    dsimp only [raw, exec_inst, LDST.exec_reg_pair_pre_indexed, LDST.exec_reg_pair_common,
                LDST.reg_pair_constrain_unpredictable]
    simp only [h0, hlsb0, hlsb1, hne01, hne23, decide_false, Bool.false_eq_true, Bool.not_false, Bool.not_true,
               ne_eq, not_true_eq_false, and_false, false_and, _root_.or_self, false_or, ↓reduceIte]
    rfl
  rw [hstep]
  dsimp only [cls, LDST.reg_pair_operation, ldst_read]
  have hsp' : ¬ (True ∧ ¬ CheckSPAlignment s) := fun h => h.2 h_sp
  simp only [hsp', h_rt, h_rt2, ne_eq, not_false_eq_true, Bool.false_eq_true, ↓reduceIte,
             read_gpr, read_gpr_zr, write_gpr, read_pc, write_pc, h_pc, BitVec.setWidth_eq]

/-- Pure-kernel `stepi` execution of `STP Xt, Xt2, [Rn, #(imm7 * 8)]` (signed offset, no writeback)
over unmodified `LNSym` (supports both `Rn = SP` with `CheckSPAlignment` and `Rn ≠ 31#5`). -/
theorem stepi_encodeStp64Signed (s : ArmState) (addr : BitVec 64)
    (rt rt2 rn : BitVec 5) (imm7 : BitVec 7)
    (h_rt : rt ≠ 31#5) (h_rt2 : rt2 ≠ 31#5)
    (h_sp : rn = 31#5 → CheckSPAlignment s)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeStp64Signed rt rt2 rn imm7)) :
    let target := r (.GPR rn) s + ((BitVec.signExtend 64 imm7) <<< 3)
    stepi s =
      w .PC (addr + 4#64)
        (write_mem_bytes 16 target
          ((r (.GPR rt2) s ++ r (.GPR rt) s).cast (by decide)) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeStp64Signed rt rt2 rn imm7)]
  let raw : Reg_pair_signed_offset_cls := { opc := 0b10#2, V := 0#1, L := 0#1, imm7, Rt2 := rt2, Rn := rn, Rt := rt }
  let cls : LDST.Reg_pair_cls := { opc := 0b10#2, SIMD? := false, L? := false, wback := false, postindex := false, imm7, Rt2 := rt2, Rn := rn, Rt := rt }
  have h0 : decide ((0#1 : BitVec 1) = 1#1) = false := by decide
  have hlsb0 : lsb 0b10#2 0 = 0#1 := by decide
  have hlsb1 : (lsb 0b10#2 1).toNat = 1 := by decide
  have hne01 : ¬ ((0#1 : BitVec 1) = 1#1) := by decide
  have hne23 : ¬ ((0b10#2 : BitVec 2) = 0b11#2) := by decide
  have hstep : exec_inst (ArmInst.LDST (LDSTInst.Reg_pair_signed_offset raw)) s =
      write_pc (read_pc s + 4#64) (LDST.reg_pair_operation cls (toString raw) false 64 ((BitVec.signExtend 64 imm7) <<< 3) s (by decide)) := by
    dsimp only [raw, exec_inst, LDST.exec_reg_pair_signed_offset, LDST.exec_reg_pair_common,
                LDST.reg_pair_constrain_unpredictable]
    simp only [h0, hlsb0, hlsb1, hne01, hne23, decide_false, Bool.false_eq_true, Bool.not_false, Bool.not_true,
               and_false, false_and, _root_.or_self, false_or, ↓reduceIte]
    rfl
  rw [hstep]
  dsimp only [cls, LDST.reg_pair_operation, ldst_read]
  have hsp' : ¬ (rn = 31#5 ∧ ¬ CheckSPAlignment s) := fun h => h.2 (h_sp h.1)
  simp only [hsp', h_rt, h_rt2, ne_eq, not_false_eq_true, Bool.false_eq_true, ↓reduceIte,
             read_gpr, read_gpr_zr, read_pc, write_pc, h_pc, BitVec.setWidth_eq]

/-- Pure-kernel `stepi` execution of `LDP Xt, Xt2, [Rn, #(imm7 * 8)]` (signed offset, no writeback)
over unmodified `LNSym` (`rt ≠ rt2`). -/
theorem stepi_encodeLdp64Signed (s : ArmState) (addr : BitVec 64)
    (rt rt2 rn : BitVec 5) (imm7 : BitVec 7)
    (h_rt : rt ≠ 31#5) (h_rt2 : rt2 ≠ 31#5) (h_ne : rt ≠ rt2)
    (h_sp : rn = 31#5 → CheckSPAlignment s)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLdp64Signed rt rt2 rn imm7)) :
    let target := r (.GPR rn) s + ((BitVec.signExtend 64 imm7) <<< 3)
    let full := read_mem_bytes 16 target s
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rt2) (BitVec.extractLsb' 64 64 full)
          (w (.GPR rt) (BitVec.extractLsb' 0 64 full) s)) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeLdp64Signed rt rt2 rn imm7)]
  let raw : Reg_pair_signed_offset_cls := { opc := 0b10#2, V := 0#1, L := 1#1, imm7, Rt2 := rt2, Rn := rn, Rt := rt }
  let cls : LDST.Reg_pair_cls := { opc := 0b10#2, SIMD? := false, L? := true, wback := false, postindex := false, imm7, Rt2 := rt2, Rn := rn, Rt := rt }
  have h0 : decide ((0#1 : BitVec 1) = 1#1) = false := by decide
  have h1 : decide ((1#1 : BitVec 1) = 1#1) = true := by decide
  have hlsb0 : lsb 0b10#2 0 = 0#1 := by decide
  have hlsb1 : (lsb 0b10#2 1).toNat = 1 := by decide
  have hne23 : ¬ ((0b10#2 : BitVec 2) = 0b11#2) := by decide
  have hne_dec : decide (rt = rt2) = false := decide_eq_false h_ne
  have hstep : exec_inst (ArmInst.LDST (LDSTInst.Reg_pair_signed_offset raw)) s =
      write_pc (read_pc s + 4#64) (LDST.reg_pair_operation cls (toString raw) false 64 ((BitVec.signExtend 64 imm7) <<< 3) s (by decide)) := by
    dsimp only [raw, exec_inst, LDST.exec_reg_pair_signed_offset, LDST.exec_reg_pair_common,
                LDST.reg_pair_constrain_unpredictable]
    simp only [h0, h1, hlsb0, hlsb1, hne23, hne_dec, decide_false, Bool.false_eq_true, Bool.not_false, Bool.not_true,
               and_false, false_and, _root_.or_self, false_or, or_false, ↓reduceIte]
    rfl
  rw [hstep]
  dsimp only [cls, LDST.reg_pair_operation, ldst_write]
  have hsp' : ¬ (rn = 31#5 ∧ ¬ CheckSPAlignment s) := fun h => h.2 (h_sp h.1)
  simp only [hsp', h_rt, h_rt2, ne_eq, not_false_eq_true, Bool.false_eq_true, Bool.not_false, and_false, ↓reduceIte,
             read_gpr, write_gpr_zr, write_gpr, read_pc, write_pc, h_pc, BitVec.setWidth_eq]

/-- Pure-kernel `stepi` execution of `LDP Xt, Xt2, [SP], #(imm7 * 8)` (post-indexed)
over unmodified `LNSym` (`rt ≠ rt2`). -/
theorem stepi_encodeLdp64Post_sp (s : ArmState) (addr : BitVec 64)
    (rt rt2 : BitVec 5) (imm7 : BitVec 7)
    (h_rt : rt ≠ 31#5) (h_rt2 : rt2 ≠ 31#5) (h_ne : rt ≠ rt2) (h_sp : CheckSPAlignment s)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLdp64Post rt rt2 31#5 imm7)) :
    let oldSp := r (.GPR 31#5) s
    let full := read_mem_bytes 16 oldSp s
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR 31#5) (oldSp + ((BitVec.signExtend 64 imm7) <<< 3))
          (w (.GPR rt2) (BitVec.extractLsb' 64 64 full)
            (w (.GPR rt) (BitVec.extractLsb' 0 64 full) s))) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeLdp64Post rt rt2 31#5 imm7)]
  let raw : Reg_pair_post_indexed_cls := { opc := 0b10#2, V := 0#1, L := 1#1, imm7, Rt2 := rt2, Rn := 31#5, Rt := rt }
  let cls : LDST.Reg_pair_cls := { opc := 0b10#2, SIMD? := false, L? := true, wback := true, postindex := true, imm7, Rt2 := rt2, Rn := 31#5, Rt := rt }
  have h0 : decide ((0#1 : BitVec 1) = 1#1) = false := by decide
  have h1 : decide ((1#1 : BitVec 1) = 1#1) = true := by decide
  have hlsb0 : lsb 0b10#2 0 = 0#1 := by decide
  have hlsb1 : (lsb 0b10#2 1).toNat = 1 := by decide
  have hne23 : ¬ ((0b10#2 : BitVec 2) = 0b11#2) := by decide
  have hne_dec : decide (rt = rt2) = false := decide_eq_false h_ne
  have hstep : exec_inst (ArmInst.LDST (LDSTInst.Reg_pair_post_indexed raw)) s =
      write_pc (read_pc s + 4#64) (LDST.reg_pair_operation cls (toString raw) false 64 ((BitVec.signExtend 64 imm7) <<< 3) s (by decide)) := by
    dsimp only [raw, exec_inst, LDST.exec_reg_pair_post_indexed, LDST.exec_reg_pair_common,
                LDST.reg_pair_constrain_unpredictable]
    simp only [h0, h1, hlsb0, hlsb1, hne23, hne_dec, h_rt, h_rt2, decide_false, Bool.false_eq_true, Bool.not_false, Bool.not_true,
               ne_eq, not_true_eq_false, and_false, false_and, _root_.or_self, false_or, or_false, ↓reduceIte]
    rfl
  rw [hstep]
  dsimp only [cls, LDST.reg_pair_operation, ldst_write]
  have hsp' : ¬ (True ∧ ¬ CheckSPAlignment s) := fun h => h.2 h_sp
  simp only [hsp', h_rt, h_rt2, ne_eq, not_false_eq_true, Bool.false_eq_true, Bool.not_false, and_false, ↓reduceIte,
             read_gpr, write_gpr_zr, write_gpr, read_pc, write_pc, h_pc, BitVec.setWidth_eq]

/-- Pure-kernel `stepi` execution of `CMP Xn, #imm12` (`SUBS XZR, Xn, #imm12`) over unmodified `LNSym`. -/
theorem stepi_encodeCmpImm64 (s : ArmState) (addr : BitVec 64)
    (rn : BitVec 5) (imm12 : BitVec 12)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeCmpImm64 rn imm12)) :
    stepi s =
      write_pstate (AddWithCarry (r (.GPR rn) s) (~~~(BitVec.zeroExtend 64 imm12)) 1#1).snd
        (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeSubsImm64 31#5 rn imm12 0#1)]
  dsimp only [exec_inst, DPI.exec_add_sub_imm]
  have h0 : ¬ ((0#1 : BitVec 1) = 1#1) := by decide
  have hnot : BitVec.zeroExtend (if (1#1 : BitVec 1) = 1#1 then 64 else 32) (~~~(0#52 ++ imm12)) =
      ~~~(BitVec.zeroExtend 64 imm12) := by
    show BitVec.zeroExtend 64 (~~~(0#52 ++ imm12)) = ~~~(BitVec.zeroExtend 64 imm12)
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_append,
               BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
    have hlt : imm12.toNat < 2 ^ 12 := imm12.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
  have hread : read_gpr (if (1#1 : BitVec 1) = 1#1 then 64 else 32) rn s = r (.GPR rn) s := by
    show read_gpr 64 rn s = r (.GPR rn) s; simp [read_gpr]
  have hwzr : ∀ (v : BitVec (if (1#1 : BitVec 1) = 1#1 then 64 else 32)) (st : ArmState),
      write_gpr_zr (if (1#1 : BitVec 1) = 1#1 then 64 else 32) 31#5 v st = st := by
    intro v st; show write_gpr_zr 64 31#5 v st = st; simp [write_gpr_zr]
  simp only [h0, ↓reduceIte, hread, hnot, read_pc, write_pc, h_pc, hwzr]
  rfl

/-- Pure-kernel `stepi` execution of `B.HS` / `B.CS #imm19` (`C = 1`) over unmodified `LNSym`. -/
theorem stepi_encodeBhs (s : ArmState) (addr : BitVec 64) (imm19 : BitVec 19)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeBcond Cond.hs imm19)) :
    stepi s =
      w .PC (if r (.FLAG .C) s = 1#1 then addr + BitVec.signExtend 64 (imm19 ++ 0b00#2)
             else addr + 4#64) s := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeBcond Cond.hs imm19)]
  simp only [exec_inst, BR.exec_cond_branch_imm, BR.Cond_branch_imm_inst.condition_holds,
             BR.Cond_branch_imm_inst.branch_taken_pc, trjitt_arm64_simp, h_pc]
  have h1 : extractLsb' 1 3 Cond.hs = 0b001#3 := by decide
  have h2 : ¬ (lsb Cond.hs 0 = 1#1) := by decide
  simp only [h1, h2, false_and, ↓reduceIte]
  by_cases hc : r (.FLAG .C) s = 1#1 <;> simp [hc]

/-- Pure-kernel `stepi` execution of `B.LO` / `B.CC #imm19` (`C = 0`) over unmodified `LNSym`. -/
theorem stepi_encodeBlo (s : ArmState) (addr : BitVec 64) (imm19 : BitVec 19)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeBcond Cond.lo imm19)) :
    stepi s =
      w .PC (if r (.FLAG .C) s ≠ 1#1 then addr + BitVec.signExtend 64 (imm19 ++ 0b00#2)
             else addr + 4#64) s := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeBcond Cond.lo imm19)]
  simp only [exec_inst, BR.exec_cond_branch_imm, BR.Cond_branch_imm_inst.condition_holds,
             BR.Cond_branch_imm_inst.branch_taken_pc, trjitt_arm64_simp, h_pc]
  have h1 : extractLsb' 1 3 Cond.lo = 0b001#3 := by decide
  have h2 : lsb Cond.lo 0 = 1#1 := by decide
  have h3 : Cond.lo ≠ 0b1111#4 := by decide
  simp only [h1, h2, h3, _root_.and_self, ↓reduceIte]
  by_cases hc : r (.FLAG .C) s = 1#1 <;> simp [hc, h3]

/-- Pure-kernel `stepi` execution of `B.HI #imm19` (`C = 1 ∧ Z = 0`) over unmodified `LNSym`. -/
theorem stepi_encodeBhi (s : ArmState) (addr : BitVec 64) (imm19 : BitVec 19)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeBcond Cond.hi imm19)) :
    stepi s =
      w .PC (if r (.FLAG .C) s = 1#1 ∧ r (.FLAG .Z) s = 0#1
             then addr + BitVec.signExtend 64 (imm19 ++ 0b00#2)
             else addr + 4#64) s := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeBcond Cond.hi imm19)]
  simp only [exec_inst, BR.exec_cond_branch_imm, BR.Cond_branch_imm_inst.condition_holds,
             BR.Cond_branch_imm_inst.branch_taken_pc, trjitt_arm64_simp, h_pc]
  have h1 : extractLsb' 1 3 Cond.hi = 0b100#3 := by decide
  have h2 : ¬ (lsb Cond.hi 0 = 1#1) := by decide
  simp only [h1, h2, false_and, ↓reduceIte]
  by_cases hcz : r (.FLAG .C) s = 1#1 ∧ r (.FLAG .Z) s = 0#1 <;> simp [hcz]

/-- Pure-kernel `stepi` execution of `SUBS Xd, Xn, Xm` (`rd, rn, rm ≠ 31#5`) over unmodified `LNSym`. -/
theorem stepi_encodeSubsReg64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeSubsReg64 rd rn rm)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s - r (.GPR rm) s)
        (write_pstate (AddWithCarry (r (.GPR rn) s) (~~~(r (.GPR rm) s)) 1#1).snd
          (w .PC (addr + 4#64) s)) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeSubsReg64 rd rn rm 0#2 0#6)]
  dsimp only [exec_inst, DPR.exec_add_sub_shifted_reg, decode_shift, shift_reg]
  have h1 : ¬ (0#2 = 0b11#2) := by decide
  have h2 : ¬ ((1#1 : BitVec 1) = 0) := by decide
  simp only [h1, h2, false_and, ↓reduceIte,
             read_gpr_zr_ds64 rn s h_rn, read_gpr_zr_ds64 rm s h_rm,
             BitVec.toNat_ofNat, Nat.zero_mod, BitVec.shiftLeft_zero,
             write_pc, read_pc, h_pc, write_gpr_zr_ds64 rd _ _ h_rd]
  change w (.GPR rd) (AddWithCarry (r (.GPR rn) s) (~~~(r (.GPR rm) s)) 1#1).fst
    (write_pstate (AddWithCarry (r (.GPR rn) s) (~~~(r (.GPR rm) s)) 1#1).snd (w .PC (addr + 4#64) s)) = _
  rw [fst_AddWithCarry_eq_sub_neg, BitVec.not_not]

/-- Pure-kernel `stepi` execution of `SUBS Xd, Xn, #imm12` (`rd ≠ 31#5`) over unmodified `LNSym`. -/
theorem stepi_encodeSubsImm64 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (imm12 : BitVec 12)
    (h_rd : rd ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeSubsImm64 rd rn imm12 0#1)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s - BitVec.zeroExtend 64 imm12)
        (write_pstate (AddWithCarry (r (.GPR rn) s) (~~~(BitVec.zeroExtend 64 imm12)) 1#1).snd
          (w .PC (addr + 4#64) s)) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeSubsImm64 rd rn imm12 0#1)]
  dsimp only [exec_inst, DPI.exec_add_sub_imm]
  have h0 : ¬ ((0#1 : BitVec 1) = 1#1) := by decide
  have hnot : BitVec.zeroExtend (if (1#1 : BitVec 1) = 1#1 then 64 else 32) (~~~(0#52 ++ imm12)) =
      ~~~(BitVec.zeroExtend 64 imm12) := by
    show BitVec.zeroExtend 64 (~~~(0#52 ++ imm12)) = ~~~(BitVec.zeroExtend 64 imm12)
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_append,
               BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
    have hlt : imm12.toNat < 2 ^ 12 := imm12.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
  have hread : read_gpr (if (1#1 : BitVec 1) = 1#1 then 64 else 32) rn s = r (.GPR rn) s := by
    show read_gpr 64 rn s = r (.GPR rn) s; simp [read_gpr]
  have hwr : ∀ (v : BitVec (if (1#1 : BitVec 1) = 1#1 then 64 else 32)) (st : ArmState),
      write_gpr_zr (if (1#1 : BitVec 1) = 1#1 then 64 else 32) rd v st = w (.GPR rd) v st := by
    intro v st; show write_gpr_zr 64 rd v st = w (.GPR rd) v st; simp [write_gpr_zr, write_gpr, h_rd]
  simp only [h0, h_rd, false_and, ↓reduceIte, hread, hnot, read_pc, write_pc, h_pc, hwr]
  change w (.GPR rd) (AddWithCarry (r (.GPR rn) s) (~~~BitVec.zeroExtend 64 imm12) 1#1).fst
    (write_pstate (AddWithCarry (r (.GPR rn) s) (~~~BitVec.zeroExtend 64 imm12) 1#1).snd (w .PC (addr + 4#64) s)) = _
  rw [fst_AddWithCarry_eq_sub_neg, BitVec.not_not]

/-- Pure-kernel `stepi` execution of `ADD Xd, Xn, #imm12 {, LSL #12}` (`rd ≠ 31#5`) over unmodified `LNSym`. -/
theorem stepi_encodeAddImm64Shift (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1)
    (h_rd : rd ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeAddImm64 rd rn imm12 sh)) :
    let imm64 : BitVec 64 := if sh = 0#1 then BitVec.zeroExtend 64 imm12
                             else (BitVec.zeroExtend 64 imm12) <<< 12
    stepi s =
      w (.GPR rd) (r (.GPR rn) s + imm64) (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeAddImm64 rd rn imm12 sh)]
  have hread : read_gpr (if (1#1 : BitVec 1) = 1#1 then 64 else 32) rn s = r (.GPR rn) s := by
    show read_gpr 64 rn s = r (.GPR rn) s; simp [read_gpr]
  have hwr : ∀ (v : BitVec (if (1#1 : BitVec 1) = 1#1 then 64 else 32)) (st : ArmState),
      write_gpr_zr (if (1#1 : BitVec 1) = 1#1 then 64 else 32) rd v st = w (.GPR rd) v st := by
    intro v st; show write_gpr_zr 64 rd v st = w (.GPR rd) v st; simp [write_gpr_zr, write_gpr, h_rd]
  have hsh0 : BitVec.zeroExtend (if (1#1 : BitVec 1) = 1#1 then 64 else 32) (0#52 ++ imm12) =
      BitVec.zeroExtend 64 imm12 := by
    show BitVec.zeroExtend 64 (0#52 ++ imm12) = BitVec.zeroExtend 64 imm12
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_append,
               BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
  have hsh1 : BitVec.zeroExtend (if (1#1 : BitVec 1) = 1#1 then 64 else 32) ((0#52 ++ imm12) <<< 12) =
      (BitVec.zeroExtend 64 imm12) <<< 12 := by
    show BitVec.zeroExtend 64 ((0#52 ++ imm12) <<< 12) = (BitVec.zeroExtend 64 imm12) <<< 12
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
               BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or,
               Nat.mod_mod]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans imm12.isLt (by decide))]
  by_cases hs : sh = 0#1
  · subst hs
    have hstep : exec_inst (.DPI (.Add_sub_imm { sf := 1#1, op := 0#1, S := 0#1, sh := 0#1, imm12, Rn := rn, Rd := rd })) s =
        w (.GPR rd) (AddWithCarry (r (.GPR rn) s) (BitVec.zeroExtend 64 imm12) 0#1).fst (w .PC (addr + 4#64) s) := by
      dsimp only [exec_inst, DPI.exec_add_sub_imm]
      have hne : ¬ ((0#1 : BitVec 1) = 1#1) := by decide
      simp only [hne, h_rd, false_and, ↓reduceIte, hread, hsh0, read_pc, write_pc, h_pc, hwr]
      rfl
    rw [hstep, fst_AddWithCarry_eq_add]
    rfl
  · have hs1 : sh = 1#1 := by
      have hlt := sh.isLt
      rcases (show sh.toNat = 0 ∨ sh.toNat = 1 by omega) with h0 | h1
      · exfalso; exact hs (BitVec.eq_of_toNat_eq (by simp [h0]))
      · exact BitVec.eq_of_toNat_eq (by simp [h1])
    subst hs1
    have hstep : exec_inst (.DPI (.Add_sub_imm { sf := 1#1, op := 0#1, S := 0#1, sh := 1#1, imm12, Rn := rn, Rd := rd })) s =
        w (.GPR rd) (AddWithCarry (r (.GPR rn) s) ((BitVec.zeroExtend 64 imm12) <<< 12) 0#1).fst (w .PC (addr + 4#64) s) := by
      dsimp only [exec_inst, DPI.exec_add_sub_imm]
      have hne : ¬ ((1#1 : BitVec 1) = 0#1) := by decide
      have hne01 : ¬ ((0#1 : BitVec 1) = 1#1) := by decide
      simp only [hne, hne01, h_rd, false_and, ↓reduceIte, hread, hsh1, read_pc, write_pc, h_pc, hwr]
      rfl
    rw [hstep, fst_AddWithCarry_eq_add]
    have hne : ¬ ((1#1 : BitVec 1) = 0#1) := by decide
    simp [hne]

/-- Pure-kernel `stepi` execution of `SUB Xd, Xn, #imm12` (`rd ≠ 31#5`) over unmodified `LNSym`. -/
theorem stepi_encodeSubImm64_0 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (imm12 : BitVec 12)
    (h_rd : rd ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeSubImm64 rd rn imm12 0#1)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s - BitVec.zeroExtend 64 imm12) (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeSubImm64 rd rn imm12 0#1)]
  dsimp only [exec_inst, DPI.exec_add_sub_imm]
  have h0 : ¬ ((0#1 : BitVec 1) = 1#1) := by decide
  have hnot : BitVec.zeroExtend (if (1#1 : BitVec 1) = 1#1 then 64 else 32) (~~~(0#52 ++ imm12)) =
      ~~~(BitVec.zeroExtend 64 imm12) := by
    show BitVec.zeroExtend 64 (~~~(0#52 ++ imm12)) = ~~~(BitVec.zeroExtend 64 imm12)
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_append,
               BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
    have hlt : imm12.toNat < 2 ^ 12 := imm12.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
  have hread : read_gpr (if (1#1 : BitVec 1) = 1#1 then 64 else 32) rn s = r (.GPR rn) s := by
    show read_gpr 64 rn s = r (.GPR rn) s; simp [read_gpr]
  have hwr : ∀ (v : BitVec (if (1#1 : BitVec 1) = 1#1 then 64 else 32)) (st : ArmState),
      write_gpr_zr (if (1#1 : BitVec 1) = 1#1 then 64 else 32) rd v st = w (.GPR rd) v st := by
    intro v st; show write_gpr_zr 64 rd v st = w (.GPR rd) v st; simp [write_gpr_zr, write_gpr, h_rd]
  simp only [h0, h_rd, false_and, ↓reduceIte, hread, hnot, read_pc, write_pc, h_pc, hwr]
  change w (.GPR rd) (AddWithCarry (r (.GPR rn) s) (~~~(BitVec.zeroExtend 64 imm12)) 1#1).fst (w .PC (addr + 4#64) s) = _
  rw [fst_AddWithCarry_eq_sub_neg, BitVec.not_not]

/-- Pure-kernel `stepi` execution of `CBNZ Xt, #imm19` (`rt ≠ 31#5`) over unmodified `LNSym`. -/
theorem stepi_encodeCbnz64_0 (s : ArmState) (addr : BitVec 64)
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
  by_cases hz : r (.GPR rt) s = 0#64 <;> simp [hz, h_rt]

end LnsymMemAndCallSteps

/-! ## 3. `LNSym` Disjoint Arena Non-Aliasing & 4-Region `GuestMem` Bridge -/

section DisjointArenaLnsym

/-- Non-interference of `LNSym` `write_mem_bytes` on any disjoint `HostSpan`:
writing `n` bytes inside `targetSpan` leaves EVERY byte of any disjoint `otherSpan` verbatim unchanged! -/
theorem write_mem_bytes_preserves_disjoint_span
    (s : ArmState) (targetSpan otherSpan : HostSpan) (off n : Nat) (val : BitVec (n * 8))
    (hcanT : targetSpan.canonicalLa48) (hcanO : otherSpan.canonicalLa48)
    (hdisj : targetSpan.disjoint otherSpan)
    (hin : off + n ≤ targetSpan.len) :
    ∀ (i : Nat), i < otherSpan.len →
      (write_mem_bytes n (targetSpan.base + BitVec.ofNat 64 off) val s).mem
        (otherSpan.base + BitVec.ofNat 64 i) =
      s.mem (otherSpan.base + BitVec.ofNat 64 i) := by
  intro i hi
  unfold HostSpan.canonicalLa48 la48UserLimit at hcanT hcanO
  have hbase : (targetSpan.base + BitVec.ofNat 64 off).toNat = targetSpan.base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hix : (otherSpan.base + BitVec.ofNat 64 i).toNat = otherSpan.base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hnowrap : (targetSpan.base + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64 := by omega
  rw [Memory.write_mem_bytes_eq_mem_write_bytes]
  dsimp only
  rcases hdisj with hleft | hright
  · exact Memory.write_bytes_eq_of_ge (by omega) hnowrap
  · exact Memory.write_bytes_eq_of_le (by omega) hnowrap

/-- Corollary: `write_mem_bytes` inside `targetSpan` preserves any multi-byte `read_mem_bytes`
inside any disjoint `otherSpan`. -/
theorem read_mem_bytes_of_write_mem_bytes_disjoint_span
    (s : ArmState) (targetSpan otherSpan : HostSpan) (off n rOff m : Nat) (val : BitVec (n * 8))
    (hcanT : targetSpan.canonicalLa48) (hcanO : otherSpan.canonicalLa48)
    (hdisj : targetSpan.disjoint otherSpan)
    (hinT : off + n ≤ targetSpan.len) (hinO : rOff + m ≤ otherSpan.len) :
    read_mem_bytes m (otherSpan.base + BitVec.ofNat 64 rOff)
      (write_mem_bytes n (targetSpan.base + BitVec.ofNat 64 off) val s) =
    read_mem_bytes m (otherSpan.base + BitVec.ofNat 64 rOff) s := by
  have hbytes := write_mem_bytes_preserves_disjoint_span s targetSpan otherSpan off n val hcanT hcanO hdisj hinT
  unfold HostSpan.canonicalLa48 la48UserLimit at hcanO
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.State.read_mem_bytes_eq_mem_read_bytes,
      Memory.getLsbD_read_bytes (by omega), Memory.getLsbD_read_bytes (by omega)]
  by_cases hlt : j < m * 8
  · have hdiv : j / 8 < m := by omega
    have haddr : otherSpan.base + BitVec.ofNat 64 rOff + BitVec.ofNat 64 (j / 8) =
        otherSpan.base + BitVec.ofNat 64 (rOff + j / 8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [decide_eq_true hlt, Bool.true_and, Bool.true_and, haddr]
    rw [hbytes (rOff + j / 8) (by omega)]
  · simp [hlt]

/-- Exact byte-for-byte correspondence between an sBPF `MemRegion` and host `ArmState` memory. -/
def RegionBytesSynced (ptr : BitVec 64) (r : Sbpf.MemRegion) (s : ArmState) : Prop :=
  ∀ (i : Nat), i < r.data.size → s.mem (ptr + BitVec.ofNat 64 i) = (r.data.get! i).toBitVec

/-- All 4 Solana VM guest regions are mapped in `ArmState` at the host pointers and lengths declared
by `arena`, with `rodata` read-only and `stack`/`heap`/`input` writable exactly as `arena` says. -/
def GuestMemMapped (arena : NativeArena) (m : Sbpf.GuestMem) (s : ArmState) : Prop :=
  m.rodata.data.size = arena.rodataLen ∧ m.rodata.writable = false ∧ RegionBytesSynced arena.rodataPtr m.rodata s ∧
  m.stack.data.size  = arena.stackLen  ∧ m.stack.writable  = arena.stackWritable ∧ RegionBytesSynced arena.stackPtr  m.stack  s ∧
  m.heap.data.size   = arena.heapLen   ∧ m.heap.writable   = arena.heapWritable  ∧ RegionBytesSynced arena.heapPtr   m.heap   s ∧
  m.input.data.size  = arena.inputLen  ∧ m.input.writable  = arena.inputWritable ∧ RegionBytesSynced arena.inputPtr  m.input  s

theorem GuestMemMapped.region_synced {arena : NativeArena} {m : Sbpf.GuestMem} {s : ArmState}
    (hm : GuestMemMapped arena m s) (rid : MemRegionId) :
    (getRegion m rid).data.size = arena.regionLen rid ∧
    RegionBytesSynced (arena.regionPtr rid) (getRegion m rid) s := by
  obtain ⟨hroS, _, hroB, hstS, _, hstB, hhpS, _, hhpB, hinS, _, hinB⟩ := hm
  cases rid with
  | stack  => exact ⟨hstS, hstB⟩
  | input  => exact ⟨hinS, hinB⟩
  | heap   => exact ⟨hhpS, hhpB⟩
  | rodata => exact ⟨hroS, hroB⟩

/-- Register-pinned `xCtx` (`x0`) and `TrjittNativeCtx` region metadata (`+104..+168`)
loaded in `ArmState` matching `arena` (exact ABI layout of `ffi/trjitt_ffi.c`). -/
def CtxMetadataLoaded (arena : NativeArena) (s : ArmState) : Prop :=
  r (.GPR 0#5) s = arena.ctxBase ∧
  read_mem_bytes 8 (arena.ctxBase + 104#64) s = arena.rodataPtr ∧
  read_mem_bytes 8 (arena.ctxBase + 112#64) s = BitVec.ofNat 64 arena.rodataLen ∧
  read_mem_bytes 8 (arena.ctxBase + 120#64) s = arena.stackPtr ∧
  read_mem_bytes 8 (arena.ctxBase + 128#64) s = BitVec.ofNat 64 arena.stackLen ∧
  read_mem_bytes 8 (arena.ctxBase + 136#64) s = arena.heapPtr ∧
  read_mem_bytes 8 (arena.ctxBase + 144#64) s = BitVec.ofNat 64 arena.heapLen ∧
  read_mem_bytes 8 (arena.ctxBase + 152#64) s = arena.inputPtr ∧
  read_mem_bytes 8 (arena.ctxBase + 160#64) s = BitVec.ofNat 64 arena.inputLen

theorem CtxMetadataLoaded.of_w {arena : NativeArena} {s : ArmState}
    (hc : CtxMetadataLoaded arena s) {fld : StateField} {v : state_value fld}
    (hne : fld ≠ .GPR 0#5) :
    CtxMetadataLoaded arena (w fld v s) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
  exact ⟨(r_of_w_different hne.symm).trans h0,
         (read_mem_bytes_of_w).trans h1, (read_mem_bytes_of_w).trans h2,
         (read_mem_bytes_of_w).trans h3, (read_mem_bytes_of_w).trans h4,
         (read_mem_bytes_of_w).trans h5, (read_mem_bytes_of_w).trans h6,
         (read_mem_bytes_of_w).trans h7, (read_mem_bytes_of_w).trans h8⟩

theorem CtxMetadataLoaded.of_write_disjoint_span {arena : NativeArena} {s : ArmState}
    (hc : CtxMetadataLoaded arena s) (targetSpan : HostSpan) (off n : Nat) (val : BitVec (n * 8))
    (hcanT : targetSpan.canonicalLa48) (hcanCtx : arena.ctxSpan.canonicalLa48)
    (hdisj : targetSpan.disjoint arena.ctxSpan) (hin : off + n ≤ targetSpan.len) :
    CtxMetadataLoaded arena (write_mem_bytes n (targetSpan.base + BitVec.ofNat 64 off) val s) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
  refine ⟨by rw [r_of_write_mem_bytes]; exact h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (read_mem_bytes_of_write_mem_bytes_disjoint_span s targetSpan arena.ctxSpan off n 104 8 val hcanT hcanCtx hdisj hin (by simp)).trans h1
  · exact (read_mem_bytes_of_write_mem_bytes_disjoint_span s targetSpan arena.ctxSpan off n 112 8 val hcanT hcanCtx hdisj hin (by simp)).trans h2
  · exact (read_mem_bytes_of_write_mem_bytes_disjoint_span s targetSpan arena.ctxSpan off n 120 8 val hcanT hcanCtx hdisj hin (by simp)).trans h3
  · exact (read_mem_bytes_of_write_mem_bytes_disjoint_span s targetSpan arena.ctxSpan off n 128 8 val hcanT hcanCtx hdisj hin (by simp)).trans h4
  · exact (read_mem_bytes_of_write_mem_bytes_disjoint_span s targetSpan arena.ctxSpan off n 136 8 val hcanT hcanCtx hdisj hin (by simp)).trans h5
  · exact (read_mem_bytes_of_write_mem_bytes_disjoint_span s targetSpan arena.ctxSpan off n 144 8 val hcanT hcanCtx hdisj hin (by simp)).trans h6
  · exact (read_mem_bytes_of_write_mem_bytes_disjoint_span s targetSpan arena.ctxSpan off n 152 8 val hcanT hcanCtx hdisj hin (by simp)).trans h7
  · exact (read_mem_bytes_of_write_mem_bytes_disjoint_span s targetSpan arena.ctxSpan off n 160 8 val hcanT hcanCtx hdisj hin (by simp)).trans h8

/-- `TrjittNativeCtx` store views `(stack|heap|input)_wptr, _wlen` (`+200 .. +240`) loaded in
`ArmState`: each pointer is the region pointer and each length the region length when the region is
writable and `0` when it is not (`NativeArena.regionWriteLen`), so the store path's bounds check
misses read-only regions. -/
def CtxWriteLensLoaded (arena : NativeArena) (s : ArmState) : Prop :=
  read_mem_bytes 8 (arena.ctxBase + 200#64) s = arena.stackPtr ∧
  read_mem_bytes 8 (arena.ctxBase + 208#64) s = BitVec.ofNat 64 (arena.regionWriteLen .stack) ∧
  read_mem_bytes 8 (arena.ctxBase + 216#64) s = arena.heapPtr ∧
  read_mem_bytes 8 (arena.ctxBase + 224#64) s = BitVec.ofNat 64 (arena.regionWriteLen .heap) ∧
  read_mem_bytes 8 (arena.ctxBase + 232#64) s = arena.inputPtr ∧
  read_mem_bytes 8 (arena.ctxBase + 240#64) s = BitVec.ofNat 64 (arena.regionWriteLen .input)

theorem CtxWriteLensLoaded.of_w {arena : NativeArena} {s : ArmState}
    (hc : CtxWriteLensLoaded arena s) {fld : StateField} {v : state_value fld} :
    CtxWriteLensLoaded arena (w fld v s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  exact ⟨(read_mem_bytes_of_w).trans h1, (read_mem_bytes_of_w).trans h2,
   (read_mem_bytes_of_w).trans h3, (read_mem_bytes_of_w).trans h4,
   (read_mem_bytes_of_w).trans h5, (read_mem_bytes_of_w).trans h6⟩

theorem CtxWriteLensLoaded.of_write_disjoint_span {arena : NativeArena} {s : ArmState}
    (hc : CtxWriteLensLoaded arena s) (targetSpan : HostSpan) (off n : Nat) (val : BitVec (n * 8))
    (hcanT : targetSpan.canonicalLa48) (hcanCtx : arena.ctxSpan.canonicalLa48)
    (hdisj : targetSpan.disjoint arena.ctxSpan) (hin : off + n ≤ targetSpan.len) :
    CtxWriteLensLoaded arena (write_mem_bytes n (targetSpan.base + BitVec.ofNat 64 off) val s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  exact ⟨(read_mem_bytes_of_write_mem_bytes_disjoint_span s targetSpan arena.ctxSpan off n 200 8 val hcanT hcanCtx hdisj hin (by simp)).trans h1,
   (read_mem_bytes_of_write_mem_bytes_disjoint_span s targetSpan arena.ctxSpan off n 208 8 val hcanT hcanCtx hdisj hin (by simp)).trans h2,
   (read_mem_bytes_of_write_mem_bytes_disjoint_span s targetSpan arena.ctxSpan off n 216 8 val hcanT hcanCtx hdisj hin (by simp)).trans h3,
   (read_mem_bytes_of_write_mem_bytes_disjoint_span s targetSpan arena.ctxSpan off n 224 8 val hcanT hcanCtx hdisj hin (by simp)).trans h4,
   (read_mem_bytes_of_write_mem_bytes_disjoint_span s targetSpan arena.ctxSpan off n 232 8 val hcanT hcanCtx hdisj hin (by simp)).trans h5,
   (read_mem_bytes_of_write_mem_bytes_disjoint_span s targetSpan arena.ctxSpan off n 240 8 val hcanT hcanCtx hdisj hin (by simp)).trans h6⟩

theorem GuestMemMapped.of_w {arena : NativeArena} {m : Sbpf.GuestMem} {s : ArmState}
    (hm : GuestMemMapped arena m s) (fld : StateField) (v : state_value fld) :
    GuestMemMapped arena m (w fld v s) := by
  obtain ⟨hroS, hroW, hroB, hstS, hstW, hstB, hhpS, hhpW, hhpB, hinS, hinW, hinB⟩ := hm
  refine ⟨hroS, hroW, ?_, hstS, hstW, ?_, hhpS, hhpW, ?_, hinS, hinW, ?_⟩
  all_goals (intro i hi; rw [ArmState.mem_w_eq_mem]; exact ‹RegionBytesSynced _ _ s› i hi)

/-- Core byte-update theorem: writing `w` little-endian bytes of `val` into host memory at
`ptr + off` via `LNSym` `write_mem_bytes` updates `RegionBytesSynced ptr r` to match
`{ r with data := writeBytesLE r.data off w val }` verbatim! -/
theorem regionBytesSynced_write_mem_bytes
    (s : ArmState) (ptr : BitVec 64) (r : Sbpf.MemRegion) (w : MemWidth) (off : Nat) (val : UInt64)
    (hcan : (⟨ptr, r.data.size⟩ : HostSpan).canonicalLa48)
    (hbounds : off + w.bytes.toNat ≤ r.data.size)
    (hsync : RegionBytesSynced ptr r s) :
    RegionBytesSynced ptr { r with data := writeBytesLE r.data off w val }
      (write_mem_bytes w.bytes.toNat (ptr + BitVec.ofNat 64 off)
        (BitVec.setWidth (w.bytes.toNat * 8) val.toBitVec) s) := by
  intro i hi
  rw [writeBytesLE_size] at hi
  dsimp only [HostSpan.canonicalLa48, la48UserLimit] at hcan
  have hbase : (ptr + BitVec.ofNat 64 off).toNat = ptr.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hix : (ptr + BitVec.ofNat 64 i).toNat = ptr.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hnowrap : (ptr + BitVec.ofNat 64 off).toNat + w.bytes.toNat ≤ 2 ^ 64 := by omega
  rw [Memory.write_mem_bytes_eq_mem_write_bytes]
  dsimp only
  rw [Memory.write_bytes_eq hnowrap, byteArray_get!_writeBytesLE r.data off w val hbounds i]
  by_cases hlt : ptr + BitVec.ofNat 64 i < ptr + BitVec.ofNat 64 off
  · have hltNat : i < off := by
      have := BitVec.lt_def.mp hlt; omega
    have hnot : ¬ (off ≤ i ∧ i < off + w.bytes.toNat) := by omega
    simp only [hlt, ↓reduceIte, hnot]
    exact hsync i hi
  · by_cases hge : (ptr + BitVec.ofNat 64 i).toNat ≥ (ptr + BitVec.ofNat 64 off).toNat + w.bytes.toNat
    · have hgeNat : off + w.bytes.toNat ≤ i := by omega
      have hnot : ¬ (off ≤ i ∧ i < off + w.bytes.toNat) := by omega
      simp only [hlt, hge, ↓reduceIte, hnot]
      exact hsync i hi
    · have hin : off ≤ i ∧ i < off + w.bytes.toNat := by
        have hnotlt : ¬ (ptr + BitVec.ofNat 64 i).toNat < (ptr + BitVec.ofNat 64 off).toNat :=
          fun h => hlt (BitVec.lt_def.mpr h)
        omega
      simp only [hlt, hge, ↓reduceIte, hin, _root_.and_self]
      have hsub : ((ptr + BitVec.ofNat 64 i) - (ptr + BitVec.ofNat 64 off)).toNat = i - off := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hix, hbase]; omega
      rw [hsub, u64ByteLE_toBitVec val (i - off) (by cases w <;> simp at hin ⊢ <;> omega)]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [BitVec.getLsbD_extractLsByte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
      have hj7 : j ≤ 7 := by omega
      have hbw : (i - off) * 8 + j < w.bytes.toNat * 8 := by omega
      simp [hj, hj7, hbw]

/-- Writing into writable guest region `rid ∈ {.stack, .input, .heap}` preserves:
1. `GuestMemMapped arena (writeRegionBytes m rid off w val) s'` (exact updated guest region + untouched siblings)
2. `CtxMetadataLoaded arena s'` (exact `TrjittNativeCtx` pointers/lengths)
3. `ProgramLoadedAt s' arena.codeBase words`
4. Every byte in `codeSpan` and `hostSpSpan`! -/
theorem writeRegionBytes_lnsym_preserves_arena
    (arena : NativeArena) (m : Sbpf.GuestMem) (s : ArmState) (words : List (BitVec 32))
    (rid : MemRegionId) (hnotRo : rid ≠ .rodata) (off : Nat) (w : MemWidth) (val : UInt64)
    (hdisj : NativeArenaDisjoint arena)
    (hmap : GuestMemMapped arena m s)
    (hctx : CtxMetadataLoaded arena s)
    (hprog : ProgramLoadedAt s arena.codeBase words)
    (hbounds : off + w.bytes.toNat ≤ (getRegion m rid).data.size) :
    let s' := write_mem_bytes w.bytes.toNat (arena.regionPtr rid + BitVec.ofNat 64 off)
      (BitVec.setWidth (w.bytes.toNat * 8) val.toBitVec) s
    GuestMemMapped arena (writeRegionBytes m rid off w val) s' ∧
    CtxMetadataLoaded arena s' ∧
    ProgramLoadedAt s' arena.codeBase words ∧
    (∀ i, i < arena.codeBytes → s'.mem (arena.codeBase + BitVec.ofNat 64 i) = s.mem (arena.codeBase + BitVec.ofNat 64 i)) ∧
    (∀ i, i < arena.spSize → s'.mem (arena.spBase + BitVec.ofNat 64 i) = s.mem (arena.spBase + BitVec.ofNat 64 i)) := by
  intro s'
  obtain ⟨hroS, hroW, hroB, hstS, hstW, hstB, hhpS, hhpW, hhpB, hinS, hinW, hinB⟩ := hmap
  have hcanR := hdisj.region_canonical rid
  have hboundsA : off + w.bytes.toNat ≤ (arena.regionSpan rid).len := by
    cases rid <;> simp [NativeArena.regionSpan, NativeArena.regionLen, getRegion] at hbounds ⊢ <;> omega
  let vbits : BitVec (w.bytes.toNat * 8) := BitVec.setWidth (w.bytes.toNat * 8) val.toBitVec
  have hctx' : CtxMetadataLoaded arena s' :=
    hctx.of_write_disjoint_span (arena.regionSpan rid) off w.bytes.toNat vbits hcanR hdisj.ctx_canonical
      (hdisj.region_disjoint_ctx rid) hboundsA
  have hprog' : ProgramLoadedAt s' arena.codeBase words :=
    programLoadedAt_write_mem_bytes hprog
  have hcode' := write_mem_bytes_preserves_disjoint_span s (arena.regionSpan rid) arena.codeSpan
    off w.bytes.toNat vbits hcanR hdisj.code_canonical (hdisj.region_disjoint_code rid) hboundsA
  have hsp' := write_mem_bytes_preserves_disjoint_span s (arena.regionSpan rid) arena.hostSpSpan
    off w.bytes.toNat vbits hcanR hdisj.hostSp_canonical (hdisj.region_disjoint_hostSp rid) hboundsA
  refine ⟨?_, hctx', hprog', hcode', hsp'⟩
  cases rid with
  | rodata => exact absurd rfl hnotRo
  | stack =>
    have hro' : RegionBytesSynced arena.rodataPtr m.rodata s' := fun i hi => by
      have := write_mem_bytes_preserves_disjoint_span s (arena.regionSpan .stack) (arena.regionSpan .rodata)
        off w.bytes.toNat vbits hcanR (hdisj.region_canonical .rodata)
        (hdisj.region_disjoint_region (r1 := .stack) (r2 := .rodata) (by decide)) hboundsA i
        (by simp [NativeArena.regionSpan, NativeArena.regionLen]; omega)
      exact this.trans (hroB i hi)
    have hhp' : RegionBytesSynced arena.heapPtr m.heap s' := fun i hi => by
      have := write_mem_bytes_preserves_disjoint_span s (arena.regionSpan .stack) (arena.regionSpan .heap)
        off w.bytes.toNat vbits hcanR (hdisj.region_canonical .heap)
        (hdisj.region_disjoint_region (r1 := .stack) (r2 := .heap) (by decide)) hboundsA i
        (by simp [NativeArena.regionSpan, NativeArena.regionLen]; omega)
      exact this.trans (hhpB i hi)
    have hin' : RegionBytesSynced arena.inputPtr m.input s' := fun i hi => by
      have := write_mem_bytes_preserves_disjoint_span s (arena.regionSpan .stack) (arena.regionSpan .input)
        off w.bytes.toNat vbits hcanR (hdisj.region_canonical .input)
        (hdisj.region_disjoint_region (r1 := .stack) (r2 := .input) (by decide)) hboundsA i
        (by simp [NativeArena.regionSpan, NativeArena.regionLen]; omega)
      exact this.trans (hinB i hi)
    have hcanSt : (⟨arena.stackPtr, m.stack.data.size⟩ : HostSpan).canonicalLa48 := by
      simpa [NativeArena.regionSpan, NativeArena.regionPtr, NativeArena.regionLen, hstS] using hcanR
    have hst' : RegionBytesSynced arena.stackPtr { m.stack with data := writeBytesLE m.stack.data off w val } s' :=
      regionBytesSynced_write_mem_bytes s arena.stackPtr m.stack w off val hcanSt hbounds hstB
    exact ⟨hroS, hroW, hro', by simp [writeRegionBytes, writeBytesLE_size, hstS], hstW, hst',
           hhpS, hhpW, hhp', hinS, hinW, hin'⟩
  | input =>
    have hro' : RegionBytesSynced arena.rodataPtr m.rodata s' := fun i hi => by
      have := write_mem_bytes_preserves_disjoint_span s (arena.regionSpan .input) (arena.regionSpan .rodata)
        off w.bytes.toNat vbits hcanR (hdisj.region_canonical .rodata)
        (hdisj.region_disjoint_region (r1 := .input) (r2 := .rodata) (by decide)) hboundsA i
        (by simp [NativeArena.regionSpan, NativeArena.regionLen]; omega)
      exact this.trans (hroB i hi)
    have hst' : RegionBytesSynced arena.stackPtr m.stack s' := fun i hi => by
      have := write_mem_bytes_preserves_disjoint_span s (arena.regionSpan .input) (arena.regionSpan .stack)
        off w.bytes.toNat vbits hcanR (hdisj.region_canonical .stack)
        (hdisj.region_disjoint_region (r1 := .input) (r2 := .stack) (by decide)) hboundsA i
        (by simp [NativeArena.regionSpan, NativeArena.regionLen]; omega)
      exact this.trans (hstB i hi)
    have hhp' : RegionBytesSynced arena.heapPtr m.heap s' := fun i hi => by
      have := write_mem_bytes_preserves_disjoint_span s (arena.regionSpan .input) (arena.regionSpan .heap)
        off w.bytes.toNat vbits hcanR (hdisj.region_canonical .heap)
        (hdisj.region_disjoint_region (r1 := .input) (r2 := .heap) (by decide)) hboundsA i
        (by simp [NativeArena.regionSpan, NativeArena.regionLen]; omega)
      exact this.trans (hhpB i hi)
    have hcanIn : (⟨arena.inputPtr, m.input.data.size⟩ : HostSpan).canonicalLa48 := by
      simpa [NativeArena.regionSpan, NativeArena.regionPtr, NativeArena.regionLen, hinS] using hcanR
    have hin' : RegionBytesSynced arena.inputPtr { m.input with data := writeBytesLE m.input.data off w val } s' :=
      regionBytesSynced_write_mem_bytes s arena.inputPtr m.input w off val hcanIn hbounds hinB
    exact ⟨hroS, hroW, hro', hstS, hstW, hst', hhpS, hhpW, hhp',
           by simp [writeRegionBytes, writeBytesLE_size, hinS], hinW, hin'⟩
  | heap =>
    have hro' : RegionBytesSynced arena.rodataPtr m.rodata s' := fun i hi => by
      have := write_mem_bytes_preserves_disjoint_span s (arena.regionSpan .heap) (arena.regionSpan .rodata)
        off w.bytes.toNat vbits hcanR (hdisj.region_canonical .rodata)
        (hdisj.region_disjoint_region (r1 := .heap) (r2 := .rodata) (by decide)) hboundsA i
        (by simp [NativeArena.regionSpan, NativeArena.regionLen]; omega)
      exact this.trans (hroB i hi)
    have hst' : RegionBytesSynced arena.stackPtr m.stack s' := fun i hi => by
      have := write_mem_bytes_preserves_disjoint_span s (arena.regionSpan .heap) (arena.regionSpan .stack)
        off w.bytes.toNat vbits hcanR (hdisj.region_canonical .stack)
        (hdisj.region_disjoint_region (r1 := .heap) (r2 := .stack) (by decide)) hboundsA i
        (by simp [NativeArena.regionSpan, NativeArena.regionLen]; omega)
      exact this.trans (hstB i hi)
    have hin' : RegionBytesSynced arena.inputPtr m.input s' := fun i hi => by
      have := write_mem_bytes_preserves_disjoint_span s (arena.regionSpan .heap) (arena.regionSpan .input)
        off w.bytes.toNat vbits hcanR (hdisj.region_canonical .input)
        (hdisj.region_disjoint_region (r1 := .heap) (r2 := .input) (by decide)) hboundsA i
        (by simp [NativeArena.regionSpan, NativeArena.regionLen]; omega)
      exact this.trans (hinB i hi)
    have hcanHp : (⟨arena.heapPtr, m.heap.data.size⟩ : HostSpan).canonicalLa48 := by
      simpa [NativeArena.regionSpan, NativeArena.regionPtr, NativeArena.regionLen, hhpS] using hcanR
    have hhp' : RegionBytesSynced arena.heapPtr { m.heap with data := writeBytesLE m.heap.data off w val } s' :=
      regionBytesSynced_write_mem_bytes s arena.heapPtr m.heap w off val hcanHp hbounds hhpB
    exact ⟨hroS, hroW, hro', hstS, hstW, hst',
           by simp [writeRegionBytes, writeBytesLE_size, hhpS], hhpW, hhp', hinS, hinW, hin'⟩

/-- **Strict `rodata` Write-Fault Rejection (`rodata_store_rejected`):**
Any store to a virtual address outside `stack`, `input`, and `heap` — even when inside `rodata` —
is strictly rejected (`GuestMem.store = none`) and never mutates guest or host memory. -/
theorem rodata_store_rejected (m : Sbpf.GuestMem) (w : MemWidth) (vaddr val : UInt64)
    (hNotStack : m.stack.offsetOf vaddr w.bytes = none)
    (hNotInput : m.input.offsetOf vaddr w.bytes = none)
    (hNotHeap  : m.heap.offsetOf  vaddr w.bytes = none)
    (hNoExt    : m.extRegions = #[] := by rfl) :
    m.store w vaddr val = none := by
  simp [GuestMem.store, hNotStack, hNotInput, hNotHeap, hNoExt]


/-- **Universal 4-Region `GuestMem.load` ↔ `LNSym` `read_mem_bytes` Theorem:**
For ALL `m : GuestMem`, `w : MemWidth`, and `vaddr : UInt64`, whenever `m.load w vaddr = some v`,
there exists a region `rid` and offset `off` matching `GuestMem.load`'s exact 4-region priority
such that `LNSym`'s `read_mem_bytes` at `arena.regionPtr rid + off` equals `v.toBitVec`! -/
theorem guestMem_load_read_mem_bytes_sound
    (arena : NativeArena) (m : Sbpf.GuestMem) (s : ArmState)
    (w : MemWidth) (vaddr v : UInt64)
    (hmap : GuestMemMapped arena m s)
    (hload : m.load w vaddr = some v)
    (hNoExt : m.extRegions = #[] := by rfl) :
    ∃ (rid : MemRegionId) (off : Nat),
      (getRegion m rid).offsetOf vaddr w.bytes = some off ∧
      off + w.bytes.toNat ≤ (getRegion m rid).data.size ∧
      BitVec.setWidth 64 (read_mem_bytes w.bytes.toNat (arena.regionPtr rid + BitVec.ofNat 64 off) s) =
        v.toBitVec := by
  unfold GuestMem.load at hload
  dsimp only at hload
  have hread_sync : ∀ (rid : MemRegionId) (off : Nat),
      off + w.bytes.toNat ≤ (getRegion m rid).data.size →
      BitVec.setWidth 64 (read_mem_bytes w.bytes.toNat (arena.regionPtr rid + BitVec.ofNat 64 off) s) =
        (readRegionBytes (getRegion m rid) w off).toBitVec := by
    intro rid off hb
    have hsync := (hmap.region_synced rid).2
    apply lnsym_read_mem_bytes_eq_readRegionBytes s (arena.regionPtr rid) (getRegion m rid) w off
    intro k hk
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hsync (off + k) (by omega)
  cases hst : m.stack.offsetOf vaddr w.bytes with
  | some off =>
    simp only [hst] at hload
    have hb := memRegion_offsetOf_bounds hst
    have hv : v = readRegionBytes m.stack w off := by cases w <;> (injection hload with h; exact h.symm)
    subst hv
    exact ⟨.stack, off, hst, hb, hread_sync .stack off hb⟩
  | none =>
    simp only [hst] at hload
    cases hin : m.input.offsetOf vaddr w.bytes with
    | some off =>
      simp only [hin] at hload
      have hb := memRegion_offsetOf_bounds hin
      have hv : v = readRegionBytes m.input w off := by cases w <;> (injection hload with h; exact h.symm)
      subst hv
      exact ⟨.input, off, hin, hb, hread_sync .input off hb⟩
    | none =>
      simp only [hin] at hload
      cases hhp : m.heap.offsetOf vaddr w.bytes with
      | some off =>
        simp only [hhp] at hload
        have hb := memRegion_offsetOf_bounds hhp
        have hv : v = readRegionBytes m.heap w off := by cases w <;> (injection hload with h; exact h.symm)
        subst hv
        exact ⟨.heap, off, hhp, hb, hread_sync .heap off hb⟩
      | none =>
        simp only [hhp] at hload
        cases hro : m.rodata.offsetOf vaddr w.bytes with
        | some off =>
          simp only [hro] at hload
          have hb := memRegion_offsetOf_bounds hro
          have hv : v = readRegionBytes m.rodata w off := by cases w <;> (injection hload with h; exact h.symm)
          subst hv
          exact ⟨.rodata, off, hro, hb, hread_sync .rodata off hb⟩
        | none => simp [hro, hNoExt] at hload

/-- **Universal 4-Region `GuestMem.store` ↔ `LNSym` `write_mem_bytes` Theorem:**
For ALL `m : GuestMem`, `w : MemWidth`, and `vaddr val : UInt64`, whenever `m.store w vaddr val = some m'`,
there exists a writable region `rid ≠ .rodata` and offset `off` such that executing `LNSym`'s
`write_mem_bytes` at `arena.regionPtr rid + off` produces `s'` preserving `GuestMemMapped arena m' s'`,
`CtxMetadataLoaded arena s'`, `ProgramLoadedAt s' arena.codeBase words`, and both `codeSpan` and `hostSpSpan`! -/
theorem guestMem_store_write_mem_bytes_sound
    (arena : NativeArena) (m m' : Sbpf.GuestMem) (s : ArmState) (words : List (BitVec 32))
    (w : MemWidth) (vaddr val : UInt64)
    (hdisj : NativeArenaDisjoint arena)
    (hmap : GuestMemMapped arena m s)
    (hctx : CtxMetadataLoaded arena s)
    (hprog : ProgramLoadedAt s arena.codeBase words)
    (hstore : m.store w vaddr val = some m')
    (hNoExt : m.extRegions = #[] := by rfl) :
    ∃ (rid : MemRegionId) (off : Nat),
      rid ≠ .rodata ∧
      (getRegion m rid).offsetOf vaddr w.bytes = some off ∧
      off + w.bytes.toNat ≤ (getRegion m rid).data.size ∧
      let s' := write_mem_bytes w.bytes.toNat (arena.regionPtr rid + BitVec.ofNat 64 off)
        (BitVec.setWidth (w.bytes.toNat * 8) val.toBitVec) s
      GuestMemMapped arena m' s' ∧
      CtxMetadataLoaded arena s' ∧
      ProgramLoadedAt s' arena.codeBase words ∧
      (∀ i, i < arena.codeBytes → s'.mem (arena.codeBase + BitVec.ofNat 64 i) = s.mem (arena.codeBase + BitVec.ofNat 64 i)) ∧
      (∀ i, i < arena.spSize → s'.mem (arena.spBase + BitVec.ofNat 64 i) = s.mem (arena.spBase + BitVec.ofNat 64 i)) := by
  unfold GuestMem.store at hstore
  dsimp only at hstore
  cases hst : m.stack.offsetOf vaddr w.bytes with
  | some off =>
    simp only [hst] at hstore
    split at hstore
    · injection hstore with hm'; subst hm'
      have hb := memRegion_offsetOf_bounds hst
      refine ⟨.stack, off, by decide, hst, hb, ?_⟩
      exact writeRegionBytes_lnsym_preserves_arena arena m s words .stack (by decide) off w val hdisj hmap hctx hprog hb
    · cases hstore
  | none =>
    simp only [hst] at hstore
    cases hin : m.input.offsetOf vaddr w.bytes with
    | some off =>
      simp only [hin] at hstore
      split at hstore
      · injection hstore with hm'; subst hm'
        have hb := memRegion_offsetOf_bounds hin
        refine ⟨.input, off, by decide, hin, hb, ?_⟩
        exact writeRegionBytes_lnsym_preserves_arena arena m s words .input (by decide) off w val hdisj hmap hctx hprog hb
      · cases hstore
    | none =>
      simp only [hin] at hstore
      cases hhp : m.heap.offsetOf vaddr w.bytes with
      | some off =>
        simp only [hhp] at hstore
        split at hstore
        · injection hstore with hm'; subst hm'
          have hb := memRegion_offsetOf_bounds hhp
          refine ⟨.heap, off, by decide, hhp, hb, ?_⟩
          exact writeRegionBytes_lnsym_preserves_arena arena m s words .heap (by decide) off w val hdisj hmap hctx hprog hb
        · cases hstore
      | none => simp [hhp, hNoExt] at hstore

end DisjointArenaLnsym

end Trjitt.Emit.MemAndCallSim
