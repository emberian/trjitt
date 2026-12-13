/-
  Trjitt.Pass.CorpusSuperopt
  Corpus-Mined Superoptimizer Rules & Universal Machine Realizations for Solana sBPF v0..v3
  over ARMv8-A (`LNSym`) and x86-64 (`ZellicX86`).

  Driven by empirical instruction n-gram mining across real compiled Solana `.so` programs,
  this module formalizes and certifies three high-frequency LLVM-BPF idiom families:

  1. **Idiom Family 1 — 16-Byte / 32-Byte (`4 × u64` Solana `Pubkey`) Multi-Word Equality:**
     - Exact ARMv8-A `CCMP` (register) encoder/decoder & semantics (`0xFA400000` family,
       ARM DDI 0487 `Conditional_compare_reg`) + universal 4-word `CMP + 3 × CCMP EQ`
       flag-chaining theorem (`arm64_pubkey_cmp_3ccmp_eq`) clobbering ZERO GPRs.
     - Unmodified `LNSym` (`decode_raw_inst` + `run`) 3-instruction 128-bit NEON
       SIMD (`EOR.16B + EOR.16B + ORR.16B`) and 8-instruction branchless GPR (`EOR`/`ORR`
       + `CMP`) 256-bit `Pubkey` equality theorems.
     - Unmodified `ZellicX86` (`ZellicX86.run`) branchless x86-64 256-bit `Pubkey` equality.

  2. **Idiom Family 2 — Branchless Saturating Subtraction & Clamping (`saturating_sub`, `min`, `max`):**
     - Unmodified `LNSym` (`decode_raw_inst` + `run 2 s`) 2-instruction branchless
       `SUBS Xd, Xa, Xb; CSEL Xd, Xd, XZR, CS` (`saturating_sub`), `CMP + CSEL LO` (`uMin64`),
       and `CMP + CSEL HI` (`uMax64`).
     - Unmodified `ZellicX86` (`ZellicX86.Decode.decode` + `ZellicX86.run`) certified `CMOVcc`
       encoder/stepper + branchless `SUB + CMOVB` (`saturating_sub`) and `CMP + CMOVA/CMOVB`
       (`uMin64` / `uMax64`).

  3. **Idiom Family 3 — Corpus-Top Shift-Pair Sign/Zero-Extension Collapse (`zext32`, `sext8/16/32`):**
     - Unmodified `LNSym` 1-instruction `MOV Wd, Wm` (`ORR Wd, WZR, Wm`), `UBFM` (`UBFX #0,#32`),
       and `SBFM` (`SXTB`, `SXTH`, `SXTW`) equivalences against sBPF `lsh + rsh` / `lsh + arsh`.
     - Unmodified `ZellicX86` 1-instruction `MOV r32, r32` and `MOVSXD r64, r32` equivalences.
     - Strictly `O(N)` single-pass verified superoptimizer passes (`corpusSuperoptPass` on `IrProg`
       and `corpusSuperInsnPass` on `CorpusSuperProg`) with universal (`∀ prog`) meter-exact
       Solana consensus soundness theorems.

  Zero runtime translation validation, zero `sorry`, zero `bv_decide`, zero `native_decide`,
  strictly `[propext, Classical.choice, Quot.sound]` gated by `#trjitt_verify_axioms`.
-/

import Arm.Decode
import Arm.Exec
import ZellicX86.Spec.Step
import Trjitt.AxiomGate
import Trjitt.Pass.Ir
import Trjitt.Pass.Pipeline
import Trjitt.Pass.Contract
import Trjitt.Tactics.PassSim
import Trjitt.Tactics.LnsymSim
import Trjitt.Tactics.ZellicX86Sim
import Trjitt.Emit.X64Encoder
import Trjitt.Emit.X64Step

namespace Trjitt.Pass.CorpusSuperopt

open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Pass.Peephole
open Trjitt.Pass.Pipeline
open Trjitt.Pass.Contract
open Trjitt.Tactics.PassSim
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step

/-! ## Pure-Kernel BitVec Helper Lemmas -/

private theorem bv_extractLsb'_zero_eq_setWidth {n m : Nat} (x : BitVec n) :
    BitVec.extractLsb' 0 m x = x.setWidth m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi]

private theorem bv_ror_zero {n : Nat} (x : BitVec n) : BitVec.ror x 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.ror, BitVec.getLsbD_rotateRight, hi, Nat.mod_eq_of_lt hi]

/-! ## Section 1: Idiom Family 1 — 16-Byte & 32-Byte (`Pubkey`) Multi-Word Equality -/

section PubkeyEquality

/-! ### 1.1 Pure-Kernel 256-Bit Bitwise Equality Algebra (`0 bv_decide`) -/

/-- Pure-kernel helper: `x ||| y = 0 ↔ x = 0 ∧ y = 0`. -/
theorem bv_or_eq_zero_iff {n : Nat} (x y : BitVec n) :
    (x ||| y) = 0#n ↔ x = 0#n ∧ y = 0#n := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hb := congrArg (fun b => b.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
      simp [hb.1]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hb := congrArg (fun b => b.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
      simp [hb.2]
  · rintro ⟨rfl, rfl⟩
    simp

/-- Pure-kernel helper: `x ^^^ y = 0 ↔ x = y`. -/
theorem bv_xor_eq_zero_iff {n : Nat} (x y : BitVec n) :
    (x ^^^ y) = 0#n ↔ x = y := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hb := congrArg (fun b => b.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hb
    cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all
  · intro h
    subst h
    simp

/-- **Universal 4-Word 256-Bit (`Pubkey`) XOR/OR Reduction Identity:**
    `((a0 ^^^ b0) ||| (a1 ^^^ b1) ||| (a2 ^^^ b2) ||| (a3 ^^^ b3)) = 0` iff all 4 words match. -/
theorem pubkey_eq_iff_xor_or_zero (a0 b0 a1 b1 a2 b2 a3 b3 : BitVec 64) :
    (((a0 ^^^ b0) ||| (a1 ^^^ b1) ||| (a2 ^^^ b2) ||| (a3 ^^^ b3)) = 0#64) ↔
      (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3) := by
  rw [bv_or_eq_zero_iff, bv_or_eq_zero_iff, bv_or_eq_zero_iff,
      bv_xor_eq_zero_iff, bv_xor_eq_zero_iff, bv_xor_eq_zero_iff, bv_xor_eq_zero_iff]
  exact ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ => ⟨h0, h1, h2, h3⟩,
         fun ⟨h0, h1, h2, h3⟩ => ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩⟩

/-- `UInt64` version of the 4-word 256-bit `Pubkey` equality identity. -/
theorem pubkey_eq_u64_iff_xor_or_zero (a0 b0 a1 b1 a2 b2 a3 b3 : UInt64) :
    (((a0 ^^^ b0) ||| (a1 ^^^ b1) ||| (a2 ^^^ b2) ||| (a3 ^^^ b3)) = 0) ↔
      (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3) := by
  have h := pubkey_eq_iff_xor_or_zero
    a0.toBitVec b0.toBitVec a1.toBitVec b1.toBitVec
    a2.toBitVec b2.toBitVec a3.toBitVec b3.toBitVec
  constructor
  · intro heq
    have hbv : ((a0.toBitVec ^^^ b0.toBitVec) ||| (a1.toBitVec ^^^ b1.toBitVec) |||
                (a2.toBitVec ^^^ b2.toBitVec) ||| (a3.toBitVec ^^^ b3.toBitVec)) = 0#64 :=
      congrArg UInt64.toBitVec heq
    obtain ⟨h0, h1, h2, h3⟩ := h.mp hbv
    exact ⟨UInt64.eq_of_toBitVec_eq h0, UInt64.eq_of_toBitVec_eq h1,
           UInt64.eq_of_toBitVec_eq h2, UInt64.eq_of_toBitVec_eq h3⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    apply UInt64.eq_of_toBitVec_eq
    exact h.mpr ⟨rfl, rfl, rfl, rfl⟩

/-- **Universal 2×128-Bit NEON SIMD 256-Bit (`Pubkey`) Equality Identity:**
    `((vA0 ^^^ vB0) ||| (vA1 ^^^ vB1)) = 0#128` iff both 128-bit halves match. -/
theorem pubkey_neon_eq_iff (vA0 vB0 vA1 vB1 : BitVec 128) :
    (((vA0 ^^^ vB0) ||| (vA1 ^^^ vB1)) = 0#128) ↔ (vA0 = vB0 ∧ vA1 = vB1) := by
  rw [bv_or_eq_zero_iff, bv_xor_eq_zero_iff, bv_xor_eq_zero_iff]

/-! ### 1.2 ARMv8-A `CMP` + `CCMP (register)` Encoding, Decoder & Universal Flag-Chaining -/

/-- Exact ARMv8-A 64-bit `CMP Xn, Xm` (`SUBS XZR, Xn, Xm`: `0xEB00001F`). -/
@[inline] def encodeCmp64 (rn rm : BitVec 5) : BitVec 32 :=
  0xEB00001F#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5)

/-- Exact ARMv8-A 64-bit `CCMP Xn, Xm, #nzcv, cond` (register form, ARM DDI 0487 C6.2.50):
    `[sf=1, op=1, S=1, 11010010, Rm:5, cond:4, 00, Rn:5, 0, nzcv:4]` (`0xFA400000` family;
    note bit 11 = `0` is register form whereas `0xFA400800` is the immediate form). -/
@[inline] def encodeCcmpReg64 (rn rm : BitVec 5) (nzcv : BitVec 4) (cond : BitVec 4) : BitVec 32 :=
  0xFA400000#32 |||
    (rm.setWidth 32 <<< 16) |||
    (cond.setWidth 32 <<< 12) |||
    (rn.setWidth 32 <<< 5) |||
    nzcv.setWidth 32

/-- Decoded ARMv8-A `Conditional_compare_reg` (`CCMP` / `CCMN` register form) fields. -/
structure CcmpRegInst where
  sf   : BitVec 1
  op   : BitVec 1
  Rm   : BitVec 5
  cond : BitVec 4
  Rn   : BitVec 5
  nzcv : BitVec 4
  deriving DecidableEq, Repr

/-- Exact bitfield decoder for ARMv8-A `Conditional_compare_reg` (`0x3A400000` / `0x7A400000` /
    `0xBA400000` / `0xFA400000`: `[sf:1, op:1, 1, 11010010, Rm:5, cond:4, 00, Rn:5, 0, nzcv:4]`). -/
def decodeCcmpReg (i : BitVec 32) : Option CcmpRegInst :=
  if BitVec.extractLsb' 21 9 i = 0b111010010#9 ∧
     BitVec.extractLsb' 10 2 i = 0b00#2 ∧
     BitVec.extractLsb' 4 1 i = 0b0#1 then
    some {
      sf   := BitVec.extractLsb' 31 1 i
      op   := BitVec.extractLsb' 30 1 i
      Rm   := BitVec.extractLsb' 16 5 i
      cond := BitVec.extractLsb' 12 4 i
      Rn   := BitVec.extractLsb' 5 5 i
      nzcv := BitVec.extractLsb' 0 4 i
    }
  else
    none

/-- Exact ARMv8-A `CCMP` / `CCMN` (register) operational semantics over `LNSym`'s `ArmState`,
    `ConditionHolds`, `AddWithCarry`, `read_gpr_zr`, `write_pstate`, and `write_pc`
    (ARM DDI 0487 C6.2.50: modifies ONLY `PSTATE` and `PC`, clobbering ZERO GPRs!). -/
def execCcmpReg (inst : CcmpRegInst) (s : ArmState) : ArmState :=
  let datasize := if inst.sf = 1#1 then 64 else 32
  let sub_op := inst.op = 1#1
  let flags : PState :=
    if ConditionHolds inst.cond s then
      let operand1 := read_gpr_zr datasize inst.Rn s
      let operand2 := read_gpr_zr datasize inst.Rm s
      let operand2 := if sub_op then ~~~operand2 else operand2
      let carry_in := if sub_op then 1#1 else 0#1
      (AddWithCarry operand1 operand2 carry_in).snd
    else
      make_pstate (BitVec.lsb inst.nzcv 3) (BitVec.lsb inst.nzcv 2)
                  (BitVec.lsb inst.nzcv 1) (BitVec.lsb inst.nzcv 0)
  let s' := write_pc ((read_pc s) + 4#64) s
  write_pstate flags s'

/-- Conservative `LNSym` stepper extending `stepi` ONLY on `decode_raw_inst i = none`
    for `Conditional_compare_reg` (`CCMP`/`CCMN`). On every instruction decoded by unmodified
    `LNSym`, `stepiWithCcmp s = stepi s` definitionally! -/
def stepiWithCcmp (s : ArmState) : ArmState :=
  match read_err s with
  | StateError.None =>
    let pc := read_pc s
    match fetch_inst pc s with
    | none => write_err (StateError.NotFound s!"No instruction found at PC {pc}!") s
    | some i =>
      match decode_raw_inst i with
      | some arm_inst => exec_inst arm_inst s
      | none =>
        match decodeCcmpReg i with
        | some ccmp_inst => execCcmpReg ccmp_inst s
        | none => write_err (StateError.Unimplemented s!"Could not decode instruction {i} at PC {pc}!") s
  | _ => s

/-- Multi-step execution of `stepiWithCcmp`. -/
def runWithCcmp : Nat → ArmState → ArmState
  | 0, s => s
  | n + 1, s => runWithCcmp n (stepiWithCcmp s)

/-- Conservativity theorem: on every instruction decoded by unmodified `LNSym`,
    `stepiWithCcmp` is identically equal to unmodified `LNSym.stepi`. -/
theorem stepiWithCcmp_eq_stepi_of_lnsym (s : ArmState) (addr : BitVec 64)
    (rawInst : BitVec 32) (inst : ArmInst)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some rawInst)
    (h_dec : decode_raw_inst rawInst = some inst) :
    stepiWithCcmp s = stepi s := by
  simp only [stepiWithCcmp, stepi, read_err, read_pc, h_err, h_pc, h_fetch, h_dec]

/-- **Universal Unmodified `LNSym` Decode Certification for `CMP Xn, Xm` (`SUBS XZR, Xn, Xm`).** -/
@[trjitt_lnsym_decode_simp]
theorem lnsym_decode_cmp64 (rn rm : BitVec 5) :
    decode_raw_inst (encodeCmp64 rn rm) =
      some (.DPR (.Add_sub_shifted_reg
        { sf := 1#1, op := 1#1, S := 1#1, shift := 0#2, Rm := rm, imm6 := 0#6, Rn := rn, Rd := 31#5 })) := by
  unfold encodeCmp64
  trjitt_lnsym_decode

/-- Exact bit-level decode round-trip certification for `encodeCcmpReg64`. -/
theorem decodeCcmpReg_encodeCcmpReg64 (rn rm : BitVec 5) (nzcv cond : BitVec 4) :
    decodeCcmpReg (encodeCcmpReg64 rn rm nzcv cond) =
      some { sf := 1#1, op := 1#1, Rm := rm, cond := cond, Rn := rn, nzcv := nzcv } := by
  unfold decodeCcmpReg encodeCcmpReg64
  simp only [
    trjitt_lnsym_decode_simp,
    Trjitt.Tactics.bv_zeroExtend_eq_setWidth,
    Trjitt.Tactics.bv_extractLsb'_or,
    trjittLnsymExtractSimproc,
    BitVec.reduceOr, BitVec.zero_or, BitVec.or_zero,
    BitVec.reduceEq, BitVec.reduceNe,
    trjittBvBeqConstSimproc,
    and_self, ↓reduceIte]

/-- Witness that upstream vendored `LNSym.decode_raw_inst` returns `none` on `encodeCcmpReg64`
    (since upstream `LNSym` does not decode `Conditional_compare_reg`), confirming `stepiWithCcmp`
    dispatches `encodeCcmpReg64` cleanly without overlapping any existing `LNSym` decoding. -/
theorem lnsym_decode_ccmp_reg64_none (rn rm : BitVec 5) (nzcv cond : BitVec 4) :
    decode_raw_inst (encodeCcmpReg64 rn rm nzcv cond) = none := by
  unfold encodeCcmpReg64
  trjitt_lnsym_decode

/-- Single-step lemma for `CCMP Xn, Xm, #0b0000, EQ` under `stepiWithCcmp`:
    preserves ALL GPRs, advances `PC` by 4, and updates `PSTATE.Z = 1` iff previously `Z = 1`
    AND `Xn = Xm`! -/
theorem stepiWithCcmp_ccmp_eq_zero (s : ArmState) (addr : BitVec 64) (rn rm : BitVec 5)
    (hrn : rn ≠ 31#5) (hrm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeCcmpReg64 rn rm 0#4 0#4)) :
    let s' := stepiWithCcmp s
    r .ERR s' = .None ∧
    r .PC s' = addr + 4#64 ∧
    (∀ reg : BitVec 5, r (StateField.GPR reg) s' = r (StateField.GPR reg) s) ∧
    (r (StateField.FLAG PFlag.Z) s' = 1#1 ↔
      (r (StateField.FLAG PFlag.Z) s = 1#1 ∧
       r (StateField.GPR rn) s = r (StateField.GPR rm) s)) ∧
    s'.program = s.program := by
  dsimp only
  have hstep : stepiWithCcmp s =
      execCcmpReg { sf := 1#1, op := 1#1, Rm := rm, cond := 0#4, Rn := rn, nzcv := 0#4 } s := by
    simp only [stepiWithCcmp, read_err, read_pc, h_err, h_pc, h_fetch,
               lnsym_decode_ccmp_reg64_none, decodeCcmpReg_encodeCcmpReg64]
  rw [hstep]
  unfold execCcmpReg ConditionHolds
  have hex : BitVec.extractLsb' 1 3 0#4 = 0b000#3 := by decide
  have hlsb : BitVec.lsb 0#4 0 = 0#1 := by decide
  have hnz0 : BitVec.lsb 0#4 3 = 0#1 ∧ BitVec.lsb 0#4 2 = 0#1 ∧
              BitVec.lsb 0#4 1 = 0#1 ∧ BitVec.lsb 0#4 0 = 0#1 := by decide
  simp only [↓reduceIte, hex, hlsb, reduceCtorEq, false_and,
             hnz0.1, hnz0.2.1, hnz0.2.2.1, hnz0.2.2.2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [write_pstate, write_flag, write_pc, r_of_w_different, h_err]
  · simp [write_pstate, write_flag, write_pc, read_pc, r_of_w_different, r_of_w_same, h_pc]
  · intro reg; simp [write_pstate, write_flag, write_pc, r_of_w_different]
  · by_cases hz : r (StateField.FLAG PFlag.Z) s = 1#1
    · simp [read_flag, hz, write_pstate, make_pstate, write_flag, read_gpr_zr, read_gpr,
            hrn, hrm, r_of_w_same, r_of_w_different, BitVec.setWidth_eq]
      exact addWithCarry_sub_z_iff (r (StateField.GPR rn) s) (r (StateField.GPR rm) s)
    · simp [read_flag, hz, write_pstate, make_pstate, write_flag, r_of_w_same, r_of_w_different]
  · simp [write_pstate, write_flag, write_pc, w_program]

/-- Single-step lemma for `CMP Xn, Xm` (`SUBS XZR, Xn, Xm`) under unmodified `LNSym.stepi`:
    preserves ALL GPRs (`Rd = 31#5` is `XZR`), advances `PC` by 4, and sets `PSTATE.Z = 1`
    iff `Xn = Xm`! -/
theorem lnsym_stepi_cmp64 (s : ArmState) (addr : BitVec 64) (rn rm : BitVec 5)
    (hrn : rn ≠ 31#5) (hrm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeCmp64 rn rm)) :
    let s' := stepi s
    r .ERR s' = .None ∧
    r .PC s' = addr + 4#64 ∧
    (∀ reg : BitVec 5, r (StateField.GPR reg) s' = r (StateField.GPR reg) s) ∧
    (r (StateField.FLAG PFlag.Z) s' = 1#1 ↔
      r (StateField.GPR rn) s = r (StateField.GPR rm) s) ∧
    s'.program = s.program := by
  dsimp only
  have hstep : stepi s =
      DPR.exec_add_sub_shifted_reg
        { sf := 1#1, op := 1#1, S := 1#1, shift := 0#2, Rm := rm, imm6 := 0#6, Rn := rn, Rd := 31#5 } s := by
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr (encodeCmp64 rn rm) _ h_err h_pc h_fetch
          (lnsym_decode_cmp64 rn rm)]
    rfl
  rw [hstep]
  unfold DPR.exec_add_sub_shifted_reg
  have hds : (32 <<< (1#1 : BitVec 1).toNat) = 64 := by decide
  have hsh : decode_shift 0#2 = ShiftType.LSL := rfl
  simp only [hds, show ¬(0#2 = 0b11#2) by decide, show ¬(1#1 = 0#1) by decide, false_and, ↓reduceIte,
             hsh, shift_reg, show (0#6 : BitVec 6).toNat = 0 by decide, BitVec.shiftLeft_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [write_gpr_zr, write_pstate, write_flag, write_pc, r_of_w_different, h_err]
  · simp [write_gpr_zr, write_pstate, write_flag, write_pc, read_pc, r_of_w_different, r_of_w_same, h_pc]
  · intro reg; simp [write_gpr_zr, write_pstate, write_flag, write_pc, r_of_w_different]
  · simp [write_gpr_zr, write_pstate, make_pstate, write_flag, read_gpr_zr, read_gpr,
          hrn, hrm, r_of_w_same, r_of_w_different, BitVec.setWidth_eq]
    exact addWithCarry_sub_z_iff (r (StateField.GPR rn) s) (r (StateField.GPR rm) s)
  · simp [write_gpr_zr, write_pstate, write_flag, write_pc, w_program]

/-- **Universal 16-Byte (128-Bit `2 × u64`) `CMP + CCMP EQ` Flag-Chaining Theorem:**
    2 single-cycle instructions, ZERO clobbered GPRs, `PSTATE.Z = 1 ↔ (a0 = b0 ∧ a1 = b1)`. -/
theorem arm64_u128_cmp_ccmp_eq (s : ArmState) (pc : BitVec 64)
    (a0 b0 a1 b1 : BitVec 5)
    (ha0 : a0 ≠ 31#5) (hb0 : b0 ≠ 31#5) (ha1 : a1 ≠ 31#5) (hb1 : b1 ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = pc)
    (h_prog : ProgramLoadedAt s pc [encodeCmp64 a0 b0, encodeCcmpReg64 a1 b1 0#4 0#4]) :
    let s' := runWithCcmp 2 s
    r .ERR s' = .None ∧
    r .PC s' = pc + 8#64 ∧
    (∀ reg : BitVec 5, r (StateField.GPR reg) s' = r (StateField.GPR reg) s) ∧
    (r (StateField.FLAG PFlag.Z) s' = 1#1 ↔
      (r (StateField.GPR a0) s = r (StateField.GPR b0) s ∧
       r (StateField.GPR a1) s = r (StateField.GPR b1) s)) := by
  have hf0 : fetch_inst pc s = some (encodeCmp64 a0 b0) := by
    simpa using h_prog 0 (by simp)
  have hs0_eq : stepiWithCcmp s = stepi s :=
    stepiWithCcmp_eq_stepi_of_lnsym s pc _ _ h_err h_pc hf0 (lnsym_decode_cmp64 a0 b0)
  obtain ⟨herr1, hpc1, hgpr1, hz1, hpr1⟩ := lnsym_stepi_cmp64 s pc a0 b0 ha0 hb0 h_err h_pc hf0
  have hf1 : fetch_inst (pc + 4#64) (stepi s) = some (encodeCcmpReg64 a1 b1 0#4 0#4) := by
    have hp1 : ProgramLoadedAt (stepi s) pc [encodeCmp64 a0 b0, encodeCcmpReg64 a1 b1 0#4 0#4] :=
      h_prog.of_program_eq hpr1
    simpa using hp1 1 (by simp)
  obtain ⟨herr2, hpc2, hgpr2, hz2, _⟩ :=
    stepiWithCcmp_ccmp_eq_zero (stepi s) (pc + 4#64) a1 b1 ha1 hb1 herr1 hpc1 hf1
  have hpc8 : (pc + 4#64) + 4#64 = pc + 8#64 := by rw [BitVec.add_assoc]; rfl
  simp only [runWithCcmp, hs0_eq, hpc8] at hpc2 ⊢
  refine ⟨herr2, hpc2, fun reg => (hgpr2 reg).trans (hgpr1 reg), ?_⟩
  rw [hz2, hz1, hgpr1 a1, hgpr1 b1]

/-- **Crown Idiom Family 1 Theorem (`arm64_pubkey_cmp_3ccmp_eq`):**
    Universal 32-Byte (256-Bit `4 × u64` Solana `Pubkey`) `CMP + 3 × CCMP EQ` Flag-Chaining!
    Executing:
      `CMP xA0, xB0; CCMP xA1, xB1, #0, EQ; CCMP xA2, xB2, #0, EQ; CCMP xA3, xB3, #0, EQ`
    sets `PSTATE.Z = 1` **if and only if** `(a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3)`
    (equivalently `((a0 ^^^ b0) ||| (a1 ^^^ b1) ||| (a2 ^^^ b2) ||| (a3 ^^^ b3)) = 0`),
    clobbering **ZERO** general-purpose registers and collapsing 4 BTB-polluting branches
    (or 7 XOR/OR ops) into 4 single-cycle flag-chained operations! -/
theorem arm64_pubkey_cmp_3ccmp_eq (s : ArmState) (pc : BitVec 64)
    (a0 b0 a1 b1 a2 b2 a3 b3 : BitVec 5)
    (ha0 : a0 ≠ 31#5) (hb0 : b0 ≠ 31#5) (ha1 : a1 ≠ 31#5) (hb1 : b1 ≠ 31#5)
    (ha2 : a2 ≠ 31#5) (hb2 : b2 ≠ 31#5) (ha3 : a3 ≠ 31#5) (hb3 : b3 ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = pc)
    (h_prog : ProgramLoadedAt s pc
      [encodeCmp64 a0 b0,
       encodeCcmpReg64 a1 b1 0#4 0#4,
       encodeCcmpReg64 a2 b2 0#4 0#4,
       encodeCcmpReg64 a3 b3 0#4 0#4]) :
    let s' := runWithCcmp 4 s
    let va0 := r (StateField.GPR a0) s; let vb0 := r (StateField.GPR b0) s
    let va1 := r (StateField.GPR a1) s; let vb1 := r (StateField.GPR b1) s
    let va2 := r (StateField.GPR a2) s; let vb2 := r (StateField.GPR b2) s
    let va3 := r (StateField.GPR a3) s; let vb3 := r (StateField.GPR b3) s
    r .ERR s' = .None ∧
    r .PC s' = pc + 16#64 ∧
    (∀ reg : BitVec 5, r (StateField.GPR reg) s' = r (StateField.GPR reg) s) ∧
    (r (StateField.FLAG PFlag.Z) s' = 1#1 ↔
      (va0 = vb0 ∧ va1 = vb1 ∧ va2 = vb2 ∧ va3 = vb3)) ∧
    (r (StateField.FLAG PFlag.Z) s' = 1#1 ↔
      (((va0 ^^^ vb0) ||| (va1 ^^^ vb1) ||| (va2 ^^^ vb2) ||| (va3 ^^^ vb3)) = 0#64)) := by
  dsimp only
  have hf0 : fetch_inst pc s = some (encodeCmp64 a0 b0) := by simpa using h_prog 0 (by simp)
  have hs0_eq : stepiWithCcmp s = stepi s :=
    stepiWithCcmp_eq_stepi_of_lnsym s pc _ _ h_err h_pc hf0 (lnsym_decode_cmp64 a0 b0)
  obtain ⟨herr1, hpc1, hgpr1, hz1, hpr1⟩ := lnsym_stepi_cmp64 s pc a0 b0 ha0 hb0 h_err h_pc hf0
  let s1 := stepi s
  have hf1 : fetch_inst (pc + 4#64) s1 = some (encodeCcmpReg64 a1 b1 0#4 0#4) := by
    simpa [s1] using (h_prog.of_program_eq hpr1) 1 (by simp)
  obtain ⟨herr2, hpc2, hgpr2, hz2, hpr2⟩ :=
    stepiWithCcmp_ccmp_eq_zero s1 (pc + 4#64) a1 b1 ha1 hb1 herr1 hpc1 hf1
  let s2 := stepiWithCcmp s1
  have hpc8 : (pc + 4#64) + 4#64 = pc + 8#64 := by rw [BitVec.add_assoc]; rfl
  rw [hpc8] at hpc2
  have hf2 : fetch_inst (pc + 8#64) s2 = some (encodeCcmpReg64 a2 b2 0#4 0#4) := by
    simpa [s2, s1] using ((h_prog.of_program_eq hpr1).of_program_eq hpr2) 2 (by simp)
  obtain ⟨herr3, hpc3, hgpr3, hz3, hpr3⟩ :=
    stepiWithCcmp_ccmp_eq_zero s2 (pc + 8#64) a2 b2 ha2 hb2 herr2 hpc2 hf2
  let s3 := stepiWithCcmp s2
  have hpc12 : (pc + 8#64) + 4#64 = pc + 12#64 := by rw [BitVec.add_assoc]; rfl
  rw [hpc12] at hpc3
  have hf3 : fetch_inst (pc + 12#64) s3 = some (encodeCcmpReg64 a3 b3 0#4 0#4) := by
    simpa [s3, s2, s1] using (((h_prog.of_program_eq hpr1).of_program_eq hpr2).of_program_eq hpr3) 3 (by simp)
  obtain ⟨herr4, hpc4, hgpr4, hz4, _⟩ :=
    stepiWithCcmp_ccmp_eq_zero s3 (pc + 12#64) a3 b3 ha3 hb3 herr3 hpc3 hf3
  have hpc16 : (pc + 12#64) + 4#64 = pc + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [hpc16] at hpc4
  have hs4_eq : runWithCcmp 4 s = stepiWithCcmp s3 := by
    simp only [runWithCcmp, hs0_eq, s3, s2, s1]
  rw [hs4_eq]
  have hall_gpr : ∀ reg : BitVec 5, r (StateField.GPR reg) (stepiWithCcmp s3) = r (StateField.GPR reg) s :=
    fun reg => (hgpr4 reg).trans ((hgpr3 reg).trans ((hgpr2 reg).trans (hgpr1 reg)))
  have hiff : r (StateField.FLAG PFlag.Z) (stepiWithCcmp s3) = 1#1 ↔
      (r (StateField.GPR a0) s = r (StateField.GPR b0) s ∧
       r (StateField.GPR a1) s = r (StateField.GPR b1) s ∧
       r (StateField.GPR a2) s = r (StateField.GPR b2) s ∧
       r (StateField.GPR a3) s = r (StateField.GPR b3) s) := by
    rw [hz4, hz3, hz2, hz1,
        hgpr3 a3, hgpr2 a3, hgpr1 a3, hgpr3 b3, hgpr2 b3, hgpr1 b3,
        hgpr2 a2, hgpr1 a2, hgpr2 b2, hgpr1 b2,
        hgpr1 a1, hgpr1 b1]
    exact ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ => ⟨h0, h1, h2, h3⟩,
           fun ⟨h0, h1, h2, h3⟩ => ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩⟩
  refine ⟨herr4, hpc4, hall_gpr, hiff, ?_⟩
  exact hiff.trans (pubkey_eq_iff_xor_or_zero ..).symm

/-! ### 1.3 Unmodified `LNSym` (`decode_raw_inst` + `run`) NEON 3-Insn & GPR 8-Insn Pubkey Equality -/

/-- Exact ARMv8-A 128-bit NEON `EOR Vd.16B, Vn.16B, Vm.16B` (`0x6E201C00`). -/
@[inline] def encodeNeonEor16B (rd rn rm : BitVec 5) : BitVec 32 :=
  0x6E201C00#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- Exact ARMv8-A 128-bit NEON `ORR Vd.16B, Vn.16B, Vm.16B` (`0x4EA01C00`). -/
@[inline] def encodeNeonOrr16B (rd rn rm : BitVec 5) : BitVec 32 :=
  0x4EA01C00#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- Exact ARMv8-A 64-bit `EOR Xd, Xn, Xm` (`0xCA000000`). -/
@[inline] def encodeEor64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0xCA000000#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- Exact ARMv8-A 64-bit `ORR Xd, Xn, Xm` (`0xAA000000`). -/
@[inline] def encodeOrr64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0xAA000000#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- Universal decode certification of `EOR Vd.16B, Vn.16B, Vm.16B` against unmodified `LNSym`. -/
@[trjitt_lnsym_decode_simp]
theorem lnsym_decode_neon_eor16b (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeNeonEor16B rd rn rm) =
      some (.DPSFP (.Advanced_simd_three_same
        { Q := 1#1, U := 1#1, size := 0b00#2, Rm := rm, opcode := 0b00011#5, Rn := rn, Rd := rd })) := by
  unfold encodeNeonEor16B
  simp only [
    decode_raw_inst, decode_data_proc_sfp,
    trjitt_lnsym_decode_simp,
    Trjitt.Tactics.bv_zeroExtend_eq_setWidth,
    Trjitt.Tactics.bv_extractLsb'_or,
    trjittLnsymExtractSimproc,
    BitVec.reduceOr, BitVec.zero_or, BitVec.or_zero,
    BitVec.reduceEq, BitVec.reduceNe,
    trjittBvBeqConstSimproc,
    Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
    Bool.false_eq_true, ite_true, ite_false]

/-- Universal decode certification of `ORR Vd.16B, Vn.16B, Vm.16B` against unmodified `LNSym`. -/
@[trjitt_lnsym_decode_simp]
theorem lnsym_decode_neon_orr16b (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeNeonOrr16B rd rn rm) =
      some (.DPSFP (.Advanced_simd_three_same
        { Q := 1#1, U := 0#1, size := 0b10#2, Rm := rm, opcode := 0b00011#5, Rn := rn, Rd := rd })) := by
  unfold encodeNeonOrr16B
  simp only [
    decode_raw_inst, decode_data_proc_sfp,
    trjitt_lnsym_decode_simp,
    Trjitt.Tactics.bv_zeroExtend_eq_setWidth,
    Trjitt.Tactics.bv_extractLsb'_or,
    trjittLnsymExtractSimproc,
    BitVec.reduceOr, BitVec.zero_or, BitVec.or_zero,
    BitVec.reduceEq, BitVec.reduceNe,
    trjittBvBeqConstSimproc,
    Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
    Bool.false_eq_true, ite_true, ite_false]

/-- Universal decode certification of `EOR Xd, Xn, Xm` against unmodified `LNSym`. -/
@[trjitt_lnsym_decode_simp]
theorem lnsym_decode_eor64 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeEor64 rd rn rm) =
      some (.DPR (.Logical_shifted_reg
        { sf := 1#1, opc := 0b10#2, shift := 0#2, N := 0#1, Rm := rm, imm6 := 0#6, Rn := rn, Rd := rd })) := by
  unfold encodeEor64
  trjitt_lnsym_decode

/-- Universal decode certification of `ORR Xd, Xn, Xm` against unmodified `LNSym`. -/
@[trjitt_lnsym_decode_simp]
theorem lnsym_decode_orr64 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeOrr64 rd rn rm) =
      some (.DPR (.Logical_shifted_reg
        { sf := 1#1, opc := 0b01#2, shift := 0#2, N := 0#1, Rm := rm, imm6 := 0#6, Rn := rn, Rd := rd })) := by
  unfold encodeOrr64
  trjitt_lnsym_decode

/-- **Unmodified `LNSym` 3-Instruction 256-Bit NEON SIMD `Pubkey` Equality (`lnsym_neon_pubkey_eq_3insns`):**
    Over 100% unmodified `LNSym` (`run 3 s`), executing
      `EOR vt0.16B, va0.16B, vb0.16B; EOR vt1.16B, va1.16B, vb1.16B; ORR vt0.16B, vt0.16B, vt1.16B`
    produces `vt0 = 0#128 ↔ (va0 = vb0 ∧ va1 = vb1)` in **3 single-cycle SIMD instructions**,
    clobbering ZERO GPRs! -/
theorem lnsym_neon_pubkey_eq_3insns (s : ArmState) (pc : BitVec 64)
    (va0 vb0 va1 vb1 vt0 vt1 : BitVec 5)
    (hvt0_va1 : vt0 ≠ va1) (hvt0_vb1 : vt0 ≠ vb1) (hvt0_vt1 : vt0 ≠ vt1)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = pc)
    (h_prog : ProgramLoadedAt s pc
      [encodeNeonEor16B vt0 va0 vb0,
       encodeNeonEor16B vt1 va1 vb1,
       encodeNeonOrr16B vt0 vt0 vt1]) :
    let s' := run 3 s
    r .ERR s' = .None ∧
    r .PC s' = pc + 12#64 ∧
    (∀ reg : BitVec 5, r (StateField.GPR reg) s' = r (StateField.GPR reg) s) ∧
    (r (StateField.SFP vt0) s' = 0#128 ↔
      (r (StateField.SFP va0) s = r (StateField.SFP vb0) s ∧
       r (StateField.SFP va1) s = r (StateField.SFP vb1) s)) := by
  have hstep_eor : ∀ (st : ArmState) (addr : BitVec 64) (d n m : BitVec 5),
      r .ERR st = .None → r .PC st = addr →
      fetch_inst addr st = some (encodeNeonEor16B d n m) →
      stepi st = w .PC (addr + 4#64) (w (.SFP d) (r (.SFP n) st ^^^ r (.SFP m) st) st) := by
    intro st addr d n m he hp hf
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst st addr _ _ he hp hf (lnsym_decode_neon_eor16b d n m)]
    simp [exec_inst, DPSFP.exec_advanced_simd_three_same, DPSFP.exec_logic_vector,
          DPSFP.decode_logical_op, DPSFP.logic_vector_op, read_sfp, write_sfp, read_pc, write_pc,
          r_of_w_different, BitVec.setWidth_eq, hp]
    rfl
  have hstep_orr : ∀ (st : ArmState) (addr : BitVec 64) (d n m : BitVec 5),
      r .ERR st = .None → r .PC st = addr →
      fetch_inst addr st = some (encodeNeonOrr16B d n m) →
      stepi st = w .PC (addr + 4#64) (w (.SFP d) (r (.SFP n) st ||| r (.SFP m) st) st) := by
    intro st addr d n m he hp hf
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst st addr _ _ he hp hf (lnsym_decode_neon_orr16b d n m)]
    simp [exec_inst, DPSFP.exec_advanced_simd_three_same, DPSFP.exec_logic_vector,
          DPSFP.decode_logical_op, DPSFP.logic_vector_op, read_sfp, write_sfp, read_pc, write_pc,
          r_of_w_different, BitVec.setWidth_eq, hp]
    rfl
  have hf0 : fetch_inst pc s = some (encodeNeonEor16B vt0 va0 vb0) := by simpa using h_prog 0 (by simp)
  have hs1 := hstep_eor s pc vt0 va0 vb0 h_err h_pc hf0
  have hf1 : fetch_inst (pc + 4#64) (stepi s) = some (encodeNeonEor16B vt1 va1 vb1) := by
    rw [hs1]; simpa using (h_prog.of_program_eq (by simp [w_program])) 1 (by simp)
  have hs2 := hstep_eor (stepi s) (pc + 4#64) vt1 va1 vb1
    (by rw [hs1]; simp [r_of_w_different, h_err]) (by rw [hs1]; simp [r_of_w_same]) hf1
  have hpc8 : (pc + 4#64) + 4#64 = pc + 8#64 := by rw [BitVec.add_assoc]; rfl
  have hf2 : fetch_inst (pc + 8#64) (stepi (stepi s)) = some (encodeNeonOrr16B vt0 vt0 vt1) := by
    rw [hs2, hs1]; simpa using (h_prog.of_program_eq (by simp [w_program])) 2 (by simp)
  have hs3 := hstep_orr (stepi (stepi s)) (pc + 8#64) vt0 vt0 vt1
    (by rw [hs2, hs1]; simp [r_of_w_different, h_err])
    (by rw [hs2]; simp [r_of_w_same, hpc8]) hf2
  have hpc12 : (pc + 8#64) + 4#64 = pc + 12#64 := by rw [BitVec.add_assoc]; rfl
  have hrun : run 3 s = stepi (stepi (stepi s)) := rfl
  rw [hrun, hs3, hs2, hs1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [r_of_w_different, h_err]
  · simp [r_of_w_same, hpc12]
  · intro reg; simp [r_of_w_different]
  · have hval : r (.SFP vt0)
        (w .PC (pc + 8#64 + 4#64)
          (w (.SFP vt0)
            (r (.SFP vt0)
              (w .PC (pc + 4#64 + 4#64)
                (w (.SFP vt1)
                  (r (.SFP va1) (w .PC (pc + 4#64) (w (.SFP vt0) (r (.SFP va0) s ^^^ r (.SFP vb0) s) s)) ^^^
                   r (.SFP vb1) (w .PC (pc + 4#64) (w (.SFP vt0) (r (.SFP va0) s ^^^ r (.SFP vb0) s) s)))
                  (w .PC (pc + 4#64) (w (.SFP vt0) (r (.SFP va0) s ^^^ r (.SFP vb0) s) s)))) |||
             r (.SFP vt1)
              (w .PC (pc + 4#64 + 4#64)
                (w (.SFP vt1)
                  (r (.SFP va1) (w .PC (pc + 4#64) (w (.SFP vt0) (r (.SFP va0) s ^^^ r (.SFP vb0) s) s)) ^^^
                   r (.SFP vb1) (w .PC (pc + 4#64) (w (.SFP vt0) (r (.SFP va0) s ^^^ r (.SFP vb0) s) s)))
                  (w .PC (pc + 4#64) (w (.SFP vt0) (r (.SFP va0) s ^^^ r (.SFP vb0) s) s)))))
            (w .PC (pc + 4#64 + 4#64)
              (w (.SFP vt1)
                (r (.SFP va1) (w .PC (pc + 4#64) (w (.SFP vt0) (r (.SFP va0) s ^^^ r (.SFP vb0) s) s)) ^^^
                 r (.SFP vb1) (w .PC (pc + 4#64) (w (.SFP vt0) (r (.SFP va0) s ^^^ r (.SFP vb0) s) s)))
                (w .PC (pc + 4#64) (w (.SFP vt0) (r (.SFP va0) s ^^^ r (.SFP vb0) s) s)))))) =
        (r (.SFP va0) s ^^^ r (.SFP vb0) s) ||| (r (.SFP va1) s ^^^ r (.SFP vb1) s) := by
      simp [r_of_w_same, r_of_w_different, StateField.SFP.injEq,
            hvt0_va1.symm, hvt0_vb1.symm, hvt0_vt1]
    rw [hval]
    exact pubkey_neon_eq_iff _ _ _ _

/-- **Unmodified `LNSym` 8-Instruction Branchless GPR 256-Bit `Pubkey` Equality (`lnsym_gpr_pubkey_eq_8insns`):**
    Over 100% unmodified `LNSym` (`run 8 s`), executing
      `EOR t0, a0, b0; EOR t1, a1, b1; ORR t0, t0, t1; EOR t1, a2, b2; ORR t0, t0, t1;
       EOR t1, a3, b3; ORR t0, t0, t1; CMP t0, XZR`
    sets `PSTATE.Z = 1 ↔ (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3)` completely branchlessly! -/
theorem lnsym_gpr_pubkey_eq_8insns (s : ArmState) (pc : BitVec 64)
    (a0 b0 a1 b1 a2 b2 a3 b3 t0 t1 : BitVec 5)
    (ha0 : a0 ≠ 31#5) (hb0 : b0 ≠ 31#5) (ha1 : a1 ≠ 31#5) (hb1 : b1 ≠ 31#5)
    (ha2 : a2 ≠ 31#5) (hb2 : b2 ≠ 31#5) (ha3 : a3 ≠ 31#5) (hb3 : b3 ≠ 31#5)
    (ht0 : t0 ≠ 31#5) (ht1 : t1 ≠ 31#5) (ht01 : t0 ≠ t1)
    (ht0_a1 : t0 ≠ a1) (ht0_b1 : t0 ≠ b1) (ht0_a2 : t0 ≠ a2) (ht0_b2 : t0 ≠ b2)
    (ht0_a3 : t0 ≠ a3) (ht0_b3 : t0 ≠ b3)
    (ht1_a2 : t1 ≠ a2) (ht1_b2 : t1 ≠ b2) (ht1_a3 : t1 ≠ a3) (ht1_b3 : t1 ≠ b3)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = pc)
    (h_prog : ProgramLoadedAt s pc
      [encodeEor64 t0 a0 b0, encodeEor64 t1 a1 b1, encodeOrr64 t0 t0 t1,
       encodeEor64 t1 a2 b2, encodeOrr64 t0 t0 t1, encodeEor64 t1 a3 b3,
       encodeOrr64 t0 t0 t1, encodeCmp64 t0 31#5]) :
    let s' := run 8 s
    r .ERR s' = .None ∧
    r .PC s' = pc + 32#64 ∧
    r (StateField.GPR t0) s' =
      ((r (.GPR a0) s ^^^ r (.GPR b0) s) ||| (r (.GPR a1) s ^^^ r (.GPR b1) s) |||
       (r (.GPR a2) s ^^^ r (.GPR b2) s) ||| (r (.GPR a3) s ^^^ r (.GPR b3) s)) ∧
    (r (StateField.FLAG PFlag.Z) s' = 1#1 ↔
      (r (.GPR a0) s = r (.GPR b0) s ∧ r (.GPR a1) s = r (.GPR b1) s ∧
       r (.GPR a2) s = r (.GPR b2) s ∧ r (.GPR a3) s = r (.GPR b3) s)) := by
  have hstep_eor : ∀ (st : ArmState) (addr : BitVec 64) (d n m : BitVec 5),
      d ≠ 31#5 → n ≠ 31#5 → m ≠ 31#5 →
      r .ERR st = .None → r .PC st = addr →
      fetch_inst addr st = some (encodeEor64 d n m) →
      stepi st = w (.GPR d) (r (.GPR n) st ^^^ r (.GPR m) st) (w .PC (addr + 4#64) st) := by
    intro st addr d n m hd hn hm he hp hf
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst st addr _ _ he hp hf (lnsym_decode_eor64 d n m)]
    simp [exec_inst, DPR.exec_logical_shifted_reg, DPR.exec_logical_shifted_reg_op,
          DPR.decode_op, decode_shift, shift_reg, read_gpr_zr, write_gpr_zr, read_gpr, write_gpr,
          read_pc, write_pc, hd, hn, hm, hp, BitVec.setWidth_eq]
  have hstep_orr : ∀ (st : ArmState) (addr : BitVec 64) (d n m : BitVec 5),
      d ≠ 31#5 → n ≠ 31#5 → m ≠ 31#5 →
      r .ERR st = .None → r .PC st = addr →
      fetch_inst addr st = some (encodeOrr64 d n m) →
      stepi st = w (.GPR d) (r (.GPR n) st ||| r (.GPR m) st) (w .PC (addr + 4#64) st) := by
    intro st addr d n m hd hn hm he hp hf
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst st addr _ _ he hp hf (lnsym_decode_orr64 d n m)]
    simp [exec_inst, DPR.exec_logical_shifted_reg, DPR.exec_logical_shifted_reg_op,
          DPR.decode_op, decode_shift, shift_reg, read_gpr_zr, write_gpr_zr, read_gpr, write_gpr,
          read_pc, write_pc, hd, hn, hm, hp, BitVec.setWidth_eq]
  have hstep_cmp0 : ∀ (st : ArmState) (addr : BitVec 64) (n : BitVec 5),
      n ≠ 31#5 → r .ERR st = .None → r .PC st = addr →
      fetch_inst addr st = some (encodeCmp64 n 31#5) →
      stepi st = write_pstate (AddWithCarry (r (.GPR n) st) (~~~0#64) 1#1).snd (w .PC (addr + 4#64) st) := by
    intro st addr n hn he hp hf
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst st addr _ _ he hp hf (lnsym_decode_cmp64 n 31#5)]
    simp [exec_inst, DPR.exec_add_sub_shifted_reg, decode_shift, shift_reg, read_gpr_zr,
          write_gpr_zr, read_gpr, read_pc, write_pc, hn, hp, BitVec.setWidth_eq]
  let d0 := r (.GPR a0) s ^^^ r (.GPR b0) s
  let d1 := r (.GPR a1) s ^^^ r (.GPR b1) s
  let d2 := r (.GPR a2) s ^^^ r (.GPR b2) s
  let d3 := r (.GPR a3) s ^^^ r (.GPR b3) s
  have h1 := hstep_eor s pc t0 a0 b0 ht0 ha0 hb0 h_err h_pc (by simpa using h_prog 0 (by simp))
  let s1 := stepi s
  have h2 := hstep_eor s1 (pc + 4#64) t1 a1 b1 ht1 ha1 hb1
    (by simp [s1, h1, r_of_w_different, h_err]) (by simp [s1, h1, r_of_w_different, r_of_w_same])
    (by simpa [s1, h1] using (h_prog.of_program_eq (by simp [w_program])) 1 (by simp))
  let s2 := stepi s1
  have hpc8 : (pc + 4#64) + 4#64 = pc + 8#64 := by rw [BitVec.add_assoc]; rfl
  have h3 := hstep_orr s2 (pc + 8#64) t0 t0 t1 ht0 ht0 ht1
    (by simp [s2, s1, h2, h1, r_of_w_different, h_err])
    (by simp [s2, h2, r_of_w_different, r_of_w_same, hpc8])
    (by simpa [s2, s1, h2, h1] using (h_prog.of_program_eq (by simp [w_program])) 2 (by simp))
  let s3 := stepi s2
  have hpc12 : (pc + 8#64) + 4#64 = pc + 12#64 := by rw [BitVec.add_assoc]; rfl
  have h4 := hstep_eor s3 (pc + 12#64) t1 a2 b2 ht1 ha2 hb2
    (by simp [s3, s2, s1, h3, h2, h1, r_of_w_different, h_err])
    (by simp [s3, h3, r_of_w_different, r_of_w_same, hpc12])
    (by simpa [s3, s2, s1, h3, h2, h1] using (h_prog.of_program_eq (by simp [w_program])) 3 (by simp))
  let s4 := stepi s3
  have hpc16 : (pc + 12#64) + 4#64 = pc + 16#64 := by rw [BitVec.add_assoc]; rfl
  have h5 := hstep_orr s4 (pc + 16#64) t0 t0 t1 ht0 ht0 ht1
    (by simp [s4, s3, s2, s1, h4, h3, h2, h1, r_of_w_different, h_err])
    (by simp [s4, h4, r_of_w_different, r_of_w_same, hpc16])
    (by simpa [s4, s3, s2, s1, h4, h3, h2, h1] using (h_prog.of_program_eq (by simp [w_program])) 4 (by simp))
  let s5 := stepi s4
  have hpc20 : (pc + 16#64) + 4#64 = pc + 20#64 := by rw [BitVec.add_assoc]; rfl
  have h6 := hstep_eor s5 (pc + 20#64) t1 a3 b3 ht1 ha3 hb3
    (by simp [s5, s4, s3, s2, s1, h5, h4, h3, h2, h1, r_of_w_different, h_err])
    (by simp [s5, h5, r_of_w_different, r_of_w_same, hpc20])
    (by simpa [s5, s4, s3, s2, s1, h5, h4, h3, h2, h1] using (h_prog.of_program_eq (by simp [w_program])) 5 (by simp))
  let s6 := stepi s5
  have hpc24 : (pc + 20#64) + 4#64 = pc + 24#64 := by rw [BitVec.add_assoc]; rfl
  have h7 := hstep_orr s6 (pc + 24#64) t0 t0 t1 ht0 ht0 ht1
    (by simp [s6, s5, s4, s3, s2, s1, h6, h5, h4, h3, h2, h1, r_of_w_different, h_err])
    (by simp [s6, h6, r_of_w_different, r_of_w_same, hpc24])
    (by simpa [s6, s5, s4, s3, s2, s1, h6, h5, h4, h3, h2, h1] using (h_prog.of_program_eq (by simp [w_program])) 6 (by simp))
  let s7 := stepi s6
  have hpc28 : (pc + 24#64) + 4#64 = pc + 28#64 := by rw [BitVec.add_assoc]; rfl
  have h8 := hstep_cmp0 s7 (pc + 28#64) t0 ht0
    (by simp [s7, s6, s5, s4, s3, s2, s1, h7, h6, h5, h4, h3, h2, h1, r_of_w_different, h_err])
    (by simp [s7, h7, r_of_w_different, r_of_w_same, hpc28])
    (by simpa [s7, s6, s5, s4, s3, s2, s1, h7, h6, h5, h4, h3, h2, h1] using (h_prog.of_program_eq (by simp [w_program])) 7 (by simp))
  have hpc32 : (pc + 28#64) + 4#64 = pc + 32#64 := by rw [BitVec.add_assoc]; rfl
  have hs7_t0 : r (.GPR t0) s7 = (d0 ||| d1 ||| d2 ||| d3) := by
    have h1_t0 : r (.GPR t0) s1 = d0 := by simp [s1, h1, r_of_w_same, d0]
    have h2_t0 : r (.GPR t0) s2 = d0 := by simp [s2, h2, r_of_w_different, StateField.GPR.injEq, ht01, h1_t0]
    have h2_t1 : r (.GPR t1) s2 = d1 := by
      simp [s2, s1, h2, h1, r_of_w_same, r_of_w_different, StateField.GPR.injEq, ht0_a1.symm, ht0_b1.symm, d1]
    have h3_t0 : r (.GPR t0) s3 = d0 ||| d1 := by simp [s3, h3, r_of_w_same, h2_t0, h2_t1]
    have h4_t0 : r (.GPR t0) s4 = d0 ||| d1 := by simp [s4, h4, r_of_w_different, StateField.GPR.injEq, ht01, h3_t0]
    have h4_t1 : r (.GPR t1) s4 = d2 := by
      simp [s4, s3, s2, s1, h4, h3, h2, h1, r_of_w_same, r_of_w_different, StateField.GPR.injEq,
            ht0_a2.symm, ht0_b2.symm, ht1_a2.symm, ht1_b2.symm, d2]
    have h5_t0 : r (.GPR t0) s5 = d0 ||| d1 ||| d2 := by simp [s5, h5, r_of_w_same, h4_t0, h4_t1]
    have h6_t0 : r (.GPR t0) s6 = d0 ||| d1 ||| d2 := by simp [s6, h6, r_of_w_different, StateField.GPR.injEq, ht01, h5_t0]
    have h6_t1 : r (.GPR t1) s6 = d3 := by
      simp [s6, s5, s4, s3, s2, s1, h6, h5, h4, h3, h2, h1, r_of_w_same, r_of_w_different, StateField.GPR.injEq,
            ht0_a3.symm, ht0_b3.symm, ht1_a3.symm, ht1_b3.symm, d3]
    simp [s7, h7, r_of_w_same, h6_t0, h6_t1]
  have hrun : run 8 s = stepi s7 := rfl
  rw [hrun, h8]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [write_pstate, write_flag, r_of_w_different, s7, s6, s5, s4, s3, s2, s1,
          h7, h6, h5, h4, h3, h2, h1, h_err]
  · simp [write_pstate, write_flag, r_of_w_different, r_of_w_same, hpc32]
  · simp [write_pstate, write_flag, r_of_w_different, hs7_t0, d0, d1, d2, d3]
  · have hz : r (StateField.FLAG PFlag.Z)
        (write_pstate (AddWithCarry (r (.GPR t0) s7) (~~~0#64) 1#1).snd (w .PC (pc + 28#64 + 4#64) s7)) =
        (AddWithCarry (r (.GPR t0) s7) (~~~0#64) 1#1).snd.z := by
      simp [write_pstate, make_pstate, write_flag, r_of_w_same, r_of_w_different]
    rw [hz, hs7_t0, addWithCarry_sub_z_iff]
    exact pubkey_eq_iff_xor_or_zero ..

/-! ### 1.4 Unmodified `ZellicX86` Branchless 256-Bit `Pubkey` Equality (`x64_pubkey_eq_branchless`) -/

private theorem addr_add_add (a : ZellicX86.Addr) (n m : Nat) :
    (a.add n).add m = a.add (n + m) := by
  simp only [ZellicX86.Addr.add, BitVec.add_assoc]
  congr 1
  exact (BitVec.ofNat_add n m).symm

/-- **Unmodified `ZellicX86` Branchless 256-Bit (`4 × u64` Solana `Pubkey`) Equality:**
    Executing 7 in-place x86-64 instructions
      `XOR a0, b0; XOR a1, b1; OR a0, a1; XOR a2, b2; OR a0, a2; XOR a3, b3; OR a0, a3`
    under `ZellicX86.run` produces `a0 = 0#64 ↔ (a0_0 = b0_0 ∧ a1_0 = b1_0 ∧ a2_0 = b2_0 ∧ a3_0 = b3_0)`. -/
theorem x64_pubkey_eq_branchless (prof : ZellicX86.Profile) (s : ZellicX86.State)
    (a0 b0 a1 b1 a2 b2 a3 b3 : X64Reg)
    (ha01 : a0 ≠ a1) (ha02 : a0 ≠ a2) (ha03 : a0 ≠ a3)
    (ha0b1 : a0 ≠ b1) (ha0b2 : a0 ≠ b2) (ha0b3 : a0 ≠ b3)
    (ha12 : a1 ≠ a2) (ha13 : a1 ≠ a3) (ha1b2 : a1 ≠ b2) (ha1b3 : a1 ≠ b3)
    (ha23 : a2 ≠ a3) (ha2b3 : a2 ≠ b3)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip
      (alu64rr .xor a0 b0 ++ alu64rr .xor a1 b1 ++ alu64rr .or a0 a1 ++
       alu64rr .xor a2 b2 ++ alu64rr .or a0 a2 ++ alu64rr .xor a3 b3 ++
       alu64rr .or a0 a3)) :
    ExecSteps prof 7 s (fun s' =>
      s'.cpu.rip = s.cpu.rip.add 21 ∧
      (s'.cpu.gpr.get a0 = 0#64 ↔
        (s.cpu.gpr.get a0 = s.cpu.gpr.get b0 ∧
         s.cpu.gpr.get a1 = s.cpu.gpr.get b1 ∧
         s.cpu.gpr.get a2 = s.cpu.gpr.get b2 ∧
         s.cpu.gpr.get a3 = s.cpu.gpr.get b3))) := by
  have h1 := BytesAt.append_left hcode
  have h234567 := BytesAt.append_right hcode
  have hc1 := BytesAt.append_left h1
  have h6 := BytesAt.append_right h1
  have hc2 := BytesAt.append_left hc1
  have h5 := BytesAt.append_right hc1
  have hc3 := BytesAt.append_left hc2
  have h4 := BytesAt.append_right hc2
  have hc4 := BytesAt.append_left hc3
  have h3 := BytesAt.append_right hc3
  have h_0 := BytesAt.append_left hc4
  have h_1 := BytesAt.append_right hc4
  have hlen3 : ∀ op r1 r2, (alu64rr op r1 r2).length = 3 := fun _ _ _ => rfl
  simp only [List.length_append, hlen3] at h_1 h3 h4 h5 h6 h234567
  have hs1 := step_alu64rr prof s .xor (by decide) a0 b0 htf h_0
  refine ExecSteps.trans (n1 := 1) (n2 := 6) hs1 ?_
  intro s1 hst1
  have hs2 := step_alu64rr prof s1 .xor (by decide) a1 b1 hst1.tf_false
    (by rw [hst1.rip_eq]; exact hst1.bytesAt h_1)
  refine ExecSteps.trans (n1 := 1) (n2 := 5) hs2 ?_
  intro s2 hst2
  have hs3 := step_alu64rr prof s2 .or (by decide) a0 a1 hst2.tf_false
    (by rw [hst2.rip_eq, hst1.rip_eq, addr_add_add]; exact (hst1.trans hst2).bytesAt h3)
  refine ExecSteps.trans (n1 := 1) (n2 := 4) hs3 ?_
  intro s3 hst3
  have hs4 := step_alu64rr prof s3 .xor (by decide) a2 b2 hst3.tf_false
    (by rw [hst3.rip_eq, hst2.rip_eq, hst1.rip_eq, addr_add_add, addr_add_add]; exact ((hst1.trans hst2).trans hst3).bytesAt h4)
  refine ExecSteps.trans (n1 := 1) (n2 := 3) hs4 ?_
  intro s4 hst4
  have hs5 := step_alu64rr prof s4 .or (by decide) a0 a2 hst4.tf_false
    (by rw [hst4.rip_eq, hst3.rip_eq, hst2.rip_eq, hst1.rip_eq, addr_add_add, addr_add_add, addr_add_add]; exact (((hst1.trans hst2).trans hst3).trans hst4).bytesAt h5)
  refine ExecSteps.trans (n1 := 1) (n2 := 2) hs5 ?_
  intro s5 hst5
  have hs6 := step_alu64rr prof s5 .xor (by decide) a3 b3 hst5.tf_false
    (by rw [hst5.rip_eq, hst4.rip_eq, hst3.rip_eq, hst2.rip_eq, hst1.rip_eq, addr_add_add, addr_add_add, addr_add_add, addr_add_add]; exact ((((hst1.trans hst2).trans hst3).trans hst4).trans hst5).bytesAt h6)
  refine ExecSteps.trans (n1 := 1) (n2 := 1) hs6 ?_
  intro s6 hst6
  have hs7 := step_alu64rr prof s6 .or (by decide) a0 a3 hst6.tf_false
    (by rw [hst6.rip_eq, hst5.rip_eq, hst4.rip_eq, hst3.rip_eq, hst2.rip_eq, hst1.rip_eq, addr_add_add, addr_add_add, addr_add_add, addr_add_add, addr_add_add]; exact (((((hst1.trans hst2).trans hst3).trans hst4).trans hst5).trans hst6).bytesAt h234567)
  refine ExecSteps.mono hs7 ?_
  intro s7 hst7
  constructor
  · rw [hst7.rip_eq, hst6.rip_eq, hst5.rip_eq, hst4.rip_eq, hst3.rip_eq, hst2.rip_eq, hst1.rip_eq]
    simp only [addr_add_add]
  · rw [hst7.gprs_eq, hst6.gprs_eq, hst5.gprs_eq, hst4.gprs_eq, hst3.gprs_eq, hst2.gprs_eq, hst1.gprs_eq]
    simp only [evalX64Alu, gprs_get_set_self,
               gprs_get_set_ne _ ha01, gprs_get_set_ne _ ha01.symm,
               gprs_get_set_ne _ ha02, gprs_get_set_ne _ ha02.symm,
               gprs_get_set_ne _ ha03, gprs_get_set_ne _ ha03.symm,
               gprs_get_set_ne _ ha0b1, gprs_get_set_ne _ ha0b1.symm,
               gprs_get_set_ne _ ha0b2, gprs_get_set_ne _ ha0b2.symm,
               gprs_get_set_ne _ ha0b3, gprs_get_set_ne _ ha0b3.symm,
               gprs_get_set_ne _ ha12, gprs_get_set_ne _ ha12.symm,
               gprs_get_set_ne _ ha13, gprs_get_set_ne _ ha13.symm,
               gprs_get_set_ne _ ha1b2, gprs_get_set_ne _ ha1b2.symm,
               gprs_get_set_ne _ ha1b3, gprs_get_set_ne _ ha1b3.symm,
               gprs_get_set_ne _ ha23, gprs_get_set_ne _ ha23.symm,
               gprs_get_set_ne _ ha2b3, gprs_get_set_ne _ ha2b3.symm]
    exact pubkey_eq_iff_xor_or_zero ..

end PubkeyEquality

/-! ## Section 2: Idiom Family 2 — Branchless `saturating_sub`, `min`, `max` (`LNSym` & `ZellicX86`) -/

section SaturatingAndClamp

/-! ### 2.1 Pure-Kernel 64-Bit Saturating Subtraction, Min, and Max Identities -/

/-- Exact 64-bit unsigned saturating subtraction `a.saturating_sub(b)`. -/
@[inline] def satSub64 (a b : BitVec 64) : BitVec 64 :=
  if b ≤ a then a - b else 0#64

/-- Exact 64-bit unsigned minimum `min(a, b)`. -/
@[inline] def uMin64 (a b : BitVec 64) : BitVec 64 :=
  if a < b then a else b

/-- Exact 64-bit unsigned maximum `max(a, b)`. -/
@[inline] def uMax64 (a b : BitVec 64) : BitVec 64 :=
  if b < a then a else b

/-- Exact natural-number specification of `satSub64`: `(satSub64 a b).toNat = a.toNat - b.toNat`. -/
theorem satSub64_toNat (a b : BitVec 64) :
    (satSub64 a b).toNat = a.toNat - b.toNat := by
  unfold satSub64
  by_cases h : b ≤ a
  · have hle : b.toNat ≤ a.toNat := BitVec.le_def.mp h
    simp only [h, ↓reduceIte, BitVec.toNat_sub]
    have ha := a.isLt
    have hrew : 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have hlt : a.toNat < b.toNat := by
      have := mt BitVec.le_def.mpr h; omega
    simp only [h, ↓reduceIte, BitVec.toNat_ofNat]
    omega

/-- Equivalence with LLVM's `max(a, b) - b` lowering of `a.saturating_sub(b)`. -/
theorem satSub64_eq_max_sub (a b : BitVec 64) :
    satSub64 a b = uMax64 a b - b := by
  unfold satSub64 uMax64
  by_cases h : b < a
  · have hle : b ≤ a := BitVec.le_def.mpr (Nat.le_of_lt (BitVec.lt_def.mp h))
    simp [h, hle]
  · by_cases heq : b = a
    · subst heq; simp [BitVec.sub_self]
    · have hnle : ¬ (b ≤ a) := by
        intro hle
        have hlt_le := BitVec.le_def.mp hle
        have hnotlt : ¬ (b.toNat < a.toNat) := fun hlt => h (BitVec.lt_def.mpr hlt)
        exact heq (BitVec.eq_of_toNat_eq (by omega))
      simp [h, hnle, BitVec.sub_self]

/-- `UInt64` saturating subtraction helper matching `satSub64`. -/
@[inline] def evalSatSub64 (a b : UInt64) : UInt64 :=
  if a ≥ b then a - b else 0

theorem evalSatSub64_toBitVec (a b : UInt64) :
    (evalSatSub64 a b).toBitVec = satSub64 a.toBitVec b.toBitVec := by
  unfold evalSatSub64 satSub64
  have hiff : (a ≥ b) ↔ (b.toBitVec ≤ a.toBitVec) := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, BitVec.le_def]; rfl
  by_cases h : a ≥ b
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

/-! ### 2.2 Unmodified `LNSym` (`decode_raw_inst` + `run 2 s`) Branchless `SUBS+CSEL` & `CMP+CSEL` -/

/-- Exact ARMv8-A 64-bit `SUBS Xd, Xn, Xm` (`0xEB000000`). -/
@[inline] def encodeSubs64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0xEB000000#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- Exact ARMv8-A 64-bit `CSEL Xd, Xn, Xm, cond` (`0x9A800000`). -/
@[inline] def encodeCsel64 (rd rn rm : BitVec 5) (cond : BitVec 4) : BitVec 32 :=
  0x9A800000#32 ||| (rm.setWidth 32 <<< 16) ||| (cond.setWidth 32 <<< 12) |||
    (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- Universal decode certification of `SUBS Xd, Xn, Xm` against unmodified `LNSym`. -/
@[trjitt_lnsym_decode_simp]
theorem lnsym_decode_subs64 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeSubs64 rd rn rm) =
      some (.DPR (.Add_sub_shifted_reg
        { sf := 1#1, op := 1#1, S := 1#1, shift := 0#2, Rm := rm, imm6 := 0#6, Rn := rn, Rd := rd })) := by
  unfold encodeSubs64
  trjitt_lnsym_decode

/-- Universal decode certification of `CSEL Xd, Xn, Xm, cond` against unmodified `LNSym`. -/
@[trjitt_lnsym_decode_simp]
theorem lnsym_decode_csel64 (rd rn rm : BitVec 5) (cond : BitVec 4) :
    decode_raw_inst (encodeCsel64 rd rn rm cond) =
      some (.DPR (.Conditional_select
        { sf := 1#1, op := 0#1, S := 0#1, Rm := rm, cond := cond, op2 := 0b00#2, Rn := rn, Rd := rd })) := by
  unfold encodeCsel64
  trjitt_lnsym_decode

/-- **Crown Idiom Family 2A Theorem (`lnsym_satSub64_2insns`):**
    Over 100% unmodified `LNSym` (`run 2 s`), executing the 2-instruction branchless sequence:
      `SUBS Xd, Xa, Xb`
      `CSEL Xd, Xd, XZR, CS` (`cond = 0b0010#4`)
    computes exact 64-bit unsigned `satSub64 va vb = if vb ≤ va then va - vb else 0#64`
    for ALL register assignments `rd, ra, rb ≠ 31#5` (including in-place `rd = ra` or `rd = rb`!)! -/
theorem lnsym_satSub64_2insns (s : ArmState) (pc : BitVec 64)
    (rd ra rb : BitVec 5) (hrd : rd ≠ 31#5) (hra : ra ≠ 31#5) (hrb : rb ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = pc)
    (h_prog : ProgramLoadedAt s pc
      [encodeSubs64 rd ra rb, encodeCsel64 rd rd 31#5 0b0010#4]) :
    let s' := run 2 s
    r .ERR s' = .None ∧
    r .PC s' = pc + 8#64 ∧
    r (StateField.GPR rd) s' = satSub64 (r (.GPR ra) s) (r (.GPR rb) s) := by
  have hf0 : fetch_inst pc s = some (encodeSubs64 rd ra rb) := by simpa using h_prog 0 (by simp)
  have h1 : stepi s =
      w (.GPR rd) (r (.GPR ra) s - r (.GPR rb) s)
        (write_pstate (AddWithCarry (r (.GPR ra) s) (~~~r (.GPR rb) s) 1#1).snd
          (w .PC (pc + 4#64) s)) := by
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s pc _ _ h_err h_pc hf0 (lnsym_decode_subs64 rd ra rb)]
    simp [exec_inst, DPR.exec_add_sub_shifted_reg, decode_shift, shift_reg, read_gpr_zr,
          write_gpr_zr, read_gpr, write_gpr, read_pc, write_pc, hrd, hra, hrb, h_pc,
          BitVec.setWidth_eq, fst_AddWithCarry_eq_sub_neg, BitVec.not_not]
  let s1 := stepi s
  have hf1 : fetch_inst (pc + 4#64) s1 = some (encodeCsel64 rd rd 31#5 0b0010#4) := by
    have hpr1 : s1.program = s.program := by
      simp [s1, h1, write_pstate, write_flag, w_program]
    simpa [s1] using (h_prog.of_program_eq hpr1) 1 (by simp)
  have herr1 : r .ERR s1 = .None := by
    simp [s1, h1, write_pstate, write_flag, r_of_w_different, h_err]
  have hpc1 : r .PC s1 = pc + 4#64 := by
    simp [s1, h1, write_pstate, write_flag, r_of_w_different, r_of_w_same]
  have h2 : stepi s1 =
      w (.GPR rd) (if ConditionHolds 0b0010#4 s1 then r (.GPR rd) s1 else 0#64)
        (w .PC (pc + 4#64 + 4#64) s1) := by
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s1 (pc + 4#64) _ _ herr1 hpc1 hf1
          (lnsym_decode_csel64 rd rd 31#5 0b0010#4)]
    simp [exec_inst, DPR.exec_conditional_select, read_gpr_zr, write_gpr_zr, read_gpr, write_gpr,
          read_pc, write_pc, hrd, hpc1, BitVec.setWidth_eq]
  have hcond : ConditionHolds 0b0010#4 s1 = decide (r (.GPR rb) s ≤ r (.GPR ra) s) := by
    unfold ConditionHolds
    have hex : BitVec.extractLsb' 1 3 0b0010#4 = 0b001#3 := by decide
    have hlsb : BitVec.lsb 0b0010#4 0 = 0#1 := by decide
    simp only [hex, hlsb, reduceCtorEq, false_and, ↓reduceIte]
    have hc : read_flag PFlag.C s1 = (AddWithCarry (r (.GPR ra) s) (~~~r (.GPR rb) s) 1#1).snd.c := by
      simp [s1, h1, read_flag, write_pstate, make_pstate, write_flag, r_of_w_same, r_of_w_different]
    rw [hc]
    by_cases hle : r (.GPR rb) s ≤ r (.GPR ra) s
    · simp [(addWithCarry_sub_c_iff _ _).mpr hle, hle]
    · have hne : (AddWithCarry (r (.GPR ra) s) (~~~r (.GPR rb) s) 1#1).snd.c ≠ 1#1 :=
        fun h => hle ((addWithCarry_sub_c_iff _ _).mp h)
      simp [hne, hle]
  have hrd1 : r (.GPR rd) s1 = r (.GPR ra) s - r (.GPR rb) s := by
    simp [s1, h1, r_of_w_same]
  have hpc8 : (pc + 4#64) + 4#64 = pc + 8#64 := by rw [BitVec.add_assoc]; rfl
  have hrun : run 2 s = stepi s1 := rfl
  rw [hrun, h2]
  refine ⟨?_, ?_, ?_⟩
  · simp [r_of_w_different, herr1]
  · simp [r_of_w_different, r_of_w_same, hpc8]
  · simp [r_of_w_same, hcond, hrd1, satSub64]

/-- **Idiom Family 2B Theorem (`lnsym_uMin64_2insns`):**
    Over 100% unmodified `LNSym` (`run 2 s`), executing:
      `CMP Xa, Xb; CSEL Xd, Xa, Xb, LO` (`cond = 0b0011#4`, i.e., `CC` = `C == 0`)
    computes exact `uMin64 va vb = if va < vb then va else vb` in 2 branchless instructions! -/
theorem lnsym_uMin64_2insns (s : ArmState) (pc : BitVec 64)
    (rd ra rb : BitVec 5) (hrd : rd ≠ 31#5) (hra : ra ≠ 31#5) (hrb : rb ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = pc)
    (h_prog : ProgramLoadedAt s pc
      [encodeCmp64 ra rb, encodeCsel64 rd ra rb 0b0011#4]) :
    let s' := run 2 s
    r .ERR s' = .None ∧
    r .PC s' = pc + 8#64 ∧
    r (StateField.GPR rd) s' = uMin64 (r (.GPR ra) s) (r (.GPR rb) s) := by
  have hf0 : fetch_inst pc s = some (encodeCmp64 ra rb) := by simpa using h_prog 0 (by simp)
  have h1 : stepi s =
      write_pstate (AddWithCarry (r (.GPR ra) s) (~~~r (.GPR rb) s) 1#1).snd
        (w .PC (pc + 4#64) s) := by
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s pc _ _ h_err h_pc hf0 (lnsym_decode_cmp64 ra rb)]
    simp [exec_inst, DPR.exec_add_sub_shifted_reg, decode_shift, shift_reg, read_gpr_zr,
          write_gpr_zr, read_gpr, read_pc, write_pc, hra, hrb, h_pc, BitVec.setWidth_eq]
  let s1 := stepi s
  have hf1 : fetch_inst (pc + 4#64) s1 = some (encodeCsel64 rd ra rb 0b0011#4) := by
    simpa [s1] using (h_prog.of_program_eq (by simp [s1, h1, write_pstate, write_flag, w_program])) 1 (by simp)
  have herr1 : r .ERR s1 = .None := by simp [s1, h1, write_pstate, write_flag, r_of_w_different, h_err]
  have hpc1 : r .PC s1 = pc + 4#64 := by simp [s1, h1, write_pstate, write_flag, r_of_w_different, r_of_w_same]
  have h2 : stepi s1 =
      w (.GPR rd) (if ConditionHolds 0b0011#4 s1 then r (.GPR ra) s1 else r (.GPR rb) s1)
        (w .PC (pc + 4#64 + 4#64) s1) := by
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s1 (pc + 4#64) _ _ herr1 hpc1 hf1
          (lnsym_decode_csel64 rd ra rb 0b0011#4)]
    simp [exec_inst, DPR.exec_conditional_select, read_gpr_zr, write_gpr_zr, read_gpr, write_gpr,
          read_pc, write_pc, hrd, hra, hrb, hpc1, BitVec.setWidth_eq]
  have hcond : ConditionHolds 0b0011#4 s1 = decide (r (.GPR ra) s < r (.GPR rb) s) := by
    unfold ConditionHolds
    have hex : BitVec.extractLsb' 1 3 0b0011#4 = 0b001#3 := by decide
    have hlsb : BitVec.lsb 0b0011#4 0 = 1#1 := by decide
    have hne : (0b0011#4 : BitVec 4) ≠ 0b1111#4 := by decide
    simp only [hex, hlsb, hne, and_self, ↓reduceIte]
    have hc : read_flag PFlag.C s1 = (AddWithCarry (r (.GPR ra) s) (~~~r (.GPR rb) s) 1#1).snd.c := by
      simp [s1, h1, read_flag, write_pstate, make_pstate, write_flag, r_of_w_same, r_of_w_different]
    rw [hc]
    by_cases hlt : r (.GPR ra) s < r (.GPR rb) s
    · have hnle : ¬ (r (.GPR rb) s ≤ r (.GPR ra) s) := by
        rw [BitVec.lt_def] at hlt; rw [BitVec.le_def]; omega
      have hne1 : (AddWithCarry (r (.GPR ra) s) (~~~r (.GPR rb) s) 1#1).snd.c ≠ 1#1 :=
        fun h => hnle ((addWithCarry_sub_c_iff _ _).mp h)
      simp [hne1, hlt]
    · have hle : r (.GPR rb) s ≤ r (.GPR ra) s := by
        have := mt BitVec.lt_def.mpr hlt; exact BitVec.le_def.mpr (by omega)
      simp [(addWithCarry_sub_c_iff _ _).mpr hle, hlt]
  have hra1 : r (.GPR ra) s1 = r (.GPR ra) s := by simp [s1, h1, write_pstate, write_flag, r_of_w_different]
  have hrb1 : r (.GPR rb) s1 = r (.GPR rb) s := by simp [s1, h1, write_pstate, write_flag, r_of_w_different]
  have hpc8 : (pc + 4#64) + 4#64 = pc + 8#64 := by rw [BitVec.add_assoc]; rfl
  have hrun : run 2 s = stepi s1 := rfl
  rw [hrun, h2]
  refine ⟨?_, ?_, ?_⟩
  · simp [r_of_w_different, herr1]
  · simp [r_of_w_different, r_of_w_same, hpc8]
  · simp [r_of_w_same, hcond, hra1, hrb1, uMin64]

/-- **Idiom Family 2C Theorem (`lnsym_uMax64_2insns`):**
    Over 100% unmodified `LNSym` (`run 2 s`), executing:
      `CMP Xa, Xb; CSEL Xd, Xa, Xb, HI` (`cond = 0b1000#4`, i.e., `C == 1 ∧ Z == 0`)
    computes exact `uMax64 va vb = if vb < va then va else vb` in 2 branchless instructions! -/
theorem lnsym_uMax64_2insns (s : ArmState) (pc : BitVec 64)
    (rd ra rb : BitVec 5) (hrd : rd ≠ 31#5) (hra : ra ≠ 31#5) (hrb : rb ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = pc)
    (h_prog : ProgramLoadedAt s pc
      [encodeCmp64 ra rb, encodeCsel64 rd ra rb 0b1000#4]) :
    let s' := run 2 s
    r .ERR s' = .None ∧
    r .PC s' = pc + 8#64 ∧
    r (StateField.GPR rd) s' = uMax64 (r (.GPR ra) s) (r (.GPR rb) s) := by
  have hf0 : fetch_inst pc s = some (encodeCmp64 ra rb) := by simpa using h_prog 0 (by simp)
  have h1 : stepi s =
      write_pstate (AddWithCarry (r (.GPR ra) s) (~~~r (.GPR rb) s) 1#1).snd
        (w .PC (pc + 4#64) s) := by
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s pc _ _ h_err h_pc hf0 (lnsym_decode_cmp64 ra rb)]
    simp [exec_inst, DPR.exec_add_sub_shifted_reg, decode_shift, shift_reg, read_gpr_zr,
          write_gpr_zr, read_gpr, read_pc, write_pc, hra, hrb, h_pc, BitVec.setWidth_eq]
  let s1 := stepi s
  have hf1 : fetch_inst (pc + 4#64) s1 = some (encodeCsel64 rd ra rb 0b1000#4) := by
    simpa [s1] using (h_prog.of_program_eq (by simp [s1, h1, write_pstate, write_flag, w_program])) 1 (by simp)
  have herr1 : r .ERR s1 = .None := by simp [s1, h1, write_pstate, write_flag, r_of_w_different, h_err]
  have hpc1 : r .PC s1 = pc + 4#64 := by simp [s1, h1, write_pstate, write_flag, r_of_w_different, r_of_w_same]
  have h2 : stepi s1 =
      w (.GPR rd) (if ConditionHolds 0b1000#4 s1 then r (.GPR ra) s1 else r (.GPR rb) s1)
        (w .PC (pc + 4#64 + 4#64) s1) := by
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s1 (pc + 4#64) _ _ herr1 hpc1 hf1
          (lnsym_decode_csel64 rd ra rb 0b1000#4)]
    simp [exec_inst, DPR.exec_conditional_select, read_gpr_zr, write_gpr_zr, read_gpr, write_gpr,
          read_pc, write_pc, hrd, hra, hrb, hpc1, BitVec.setWidth_eq]
  have hcond : ConditionHolds 0b1000#4 s1 = decide (r (.GPR rb) s < r (.GPR ra) s) := by
    unfold ConditionHolds
    have hex : BitVec.extractLsb' 1 3 0b1000#4 = 0b100#3 := by decide
    have hlsb : BitVec.lsb 0b1000#4 0 = 0#1 := by decide
    simp only [hex, hlsb, reduceCtorEq, false_and, ↓reduceIte]
    have hc : read_flag PFlag.C s1 = (AddWithCarry (r (.GPR ra) s) (~~~r (.GPR rb) s) 1#1).snd.c := by
      simp [s1, h1, read_flag, write_pstate, make_pstate, write_flag, r_of_w_same, r_of_w_different]
    have hz : read_flag PFlag.Z s1 = (AddWithCarry (r (.GPR ra) s) (~~~r (.GPR rb) s) 1#1).snd.z := by
      simp [s1, h1, read_flag, write_pstate, make_pstate, write_flag, r_of_w_same, r_of_w_different]
    rw [hc, hz]
    have hhi := addWithCarry_sub_hi_iff (r (.GPR ra) s) (r (.GPR rb) s)
    have hult_iff : BitVec.ult (r (.GPR rb) s) (r (.GPR ra) s) = true ↔ r (.GPR rb) s < r (.GPR ra) s := by
      rw [BitVec.ult, decide_eq_true_eq, BitVec.lt_def]
    by_cases hlt : r (.GPR rb) s < r (.GPR ra) s
    · obtain ⟨h1, h2⟩ := hhi.mpr (hult_iff.mpr hlt)
      simp [h1, h2, hlt]
    · have hnot : ¬ ((AddWithCarry (r (.GPR ra) s) (~~~r (.GPR rb) s) 1#1).snd.c = 1#1 ∧
                     (AddWithCarry (r (.GPR ra) s) (~~~r (.GPR rb) s) 1#1).snd.z = 0#1) :=
        fun h => hlt (hult_iff.mp (hhi.mp h))
      simp [hnot, hlt]
  have hra1 : r (.GPR ra) s1 = r (.GPR ra) s := by simp [s1, h1, write_pstate, write_flag, r_of_w_different]
  have hrb1 : r (.GPR rb) s1 = r (.GPR rb) s := by simp [s1, h1, write_pstate, write_flag, r_of_w_different]
  have hpc8 : (pc + 4#64) + 4#64 = pc + 8#64 := by rw [BitVec.add_assoc]; rfl
  have hrun : run 2 s = stepi s1 := rfl
  rw [hrun, h2]
  refine ⟨?_, ?_, ?_⟩
  · simp [r_of_w_different, herr1]
  · simp [r_of_w_different, r_of_w_same, hpc8]
  · simp [r_of_w_same, hcond, hra1, hrb1, uMax64]

/-! ### 2.3 Unmodified `ZellicX86` Certified `CMOVcc`, `saturating_sub`, `uMin64`, `uMax64` -/

/-- Exact x86-64 `CMOVcc r64, r64` byte encoder (`REX.W 0F (0x40 + cc) /r`, 4 bytes). -/
def cmovcc64rr (cc : X64Cond) (dst src : X64Reg) : List ZellicX86.Byte :=
  [rexByte true (dst.val ≥ 8) false (src.val ≥ 8),
   0x0F#8,
   BitVec.ofNat 8 (0x40 + cc.code),
   modrmByte 3 dst.val src.val]

/-- Universal decode certification of `CMOVcc r64, r64` against unmodified `ZellicX86.Decode.decode`. -/
theorem decode_cmovcc64rr (feat : ZellicX86.Features) (fetch : Nat → Option ZellicX86.Byte)
    (cc : X64Cond) (dst src : X64Reg)
    (hf : FetchMatches fetch (cmovcc64rr cc dst src)) :
    ZellicX86.Decode.decode feat fetch =
      .ok ⟨.cmovcc cc.code, 64, [.reg ⟨64, dst.val, false⟩, .reg ⟨64, src.val, false⟩],
           4, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [cmovcc64rr]); have hb1 := hf 1 (by simp [cmovcc64rr])
  have hb2 := hf 2 (by simp [cmovcc64rr]); have hb3 := hf 3 (by simp [cmovcc64rr])
  simp only [cmovcc64rr, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  cases cc <;> (
    simp only [X64Cond.code] at hb2 ⊢
    trjitt_x86_decode)

/-- Universal single-step execution of `CMOVcc r64, r64` over unmodified `ZellicX86.step`. -/
theorem step_cmovcc64rr (prof : ZellicX86.Profile) (s : ZellicX86.State)
    (cc : X64Cond) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (cmovcc64rr cc dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add 4)
        (if s.cpu.rflags.cond cc.code then s.cpu.gpr.set dst (s.cpu.gpr.get src) else s.cpu.gpr)) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_cmovcc64rr prof.feat f cc dst src) ?_
  simp only [ZellicX86.exec, ZellicX86.Sem.cmovcc]
  trjitt_x86_req
  by_cases hc : ({ s.cpu.rflags with rf := false } : ZellicX86.Rflags).cond cc.code = true
  · have hc' : s.cpu.rflags.cond cc.code = true := by
      cases cc <;> simpa [ZellicX86.Rflags.cond, X64Cond.code] using hc
    simp only [hc, hc', ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [htf], by simp [setWidth_64_self]⟩⟩
  · have hc' : s.cpu.rflags.cond cc.code = false := by
      cases cc <;> simpa [ZellicX86.Rflags.cond, X64Cond.code] using hc
    simp only [hc, hc', Bool.false_eq_true, ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [htf], rfl⟩⟩

/-- Flag-preserving single-step theorem for `SUB r64, r64` (`alu64rr .sub dst rhs`) over `ZellicX86.step`. -/
theorem step_sub64rr_flags (prof : ZellicX86.Profile) (s : ZellicX86.State) (dst rhs : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64rr .sub dst rhs)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add 3)
        (s.cpu.gpr.set dst (s.cpu.gpr.get dst - s.cpu.gpr.get rhs))
        (fun f' =>
          let x := s.cpu.gpr.get dst
          let y := s.cpu.gpr.get rhs
          f' = { s.cpu.rflags with rf := false }.arith (x - y)
                 (ZellicX86.borrowSub x y false) (ZellicX86.overflowSub x y (x - y))
                 (ZellicX86.auxSub x y false))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu64rr prof.feat f .sub dst rhs) ?_
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [ZellicX86.Rflags.arith, htf], ?_⟩, ?_⟩⟩
  · simp [setWidth_64_self, bitvec_sub_zero_bool]
  · simp [setWidth_64_self, bitvec_sub_zero_bool]

/-- **Unmodified `ZellicX86` Branchless `saturating_sub` (`XOR z, z; SUB dst, rhs; CMOVB dst, z`):**
    3 branchless x86-64 instructions computing exact `satSub64 a b` over unmodified `ZellicX86.run`! -/
theorem x64_satSub64_branchless (prof : ZellicX86.Profile) (s : ZellicX86.State)
    (dst rhs zeroReg : X64Reg) (hz_dst : zeroReg ≠ dst) (hz_rhs : zeroReg ≠ rhs)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip
      (alu64rr .xor zeroReg zeroReg ++ alu64rr .sub dst rhs ++ cmovcc64rr .b dst zeroReg)) :
    ExecSteps prof 3 s (fun s' =>
      s'.cpu.rip = s.cpu.rip.add 10 ∧
      s'.cpu.gpr.get dst = satSub64 (s.cpu.gpr.get dst) (s.cpu.gpr.get rhs)) := by
  have h12 := BytesAt.append_left hcode
  have h3 := BytesAt.append_right hcode
  have h1 := BytesAt.append_left h12
  have h2 := BytesAt.append_right h12
  have hlen3 : ∀ op r1 r2, (alu64rr op r1 r2).length = 3 := fun _ _ _ => rfl
  simp only [List.length_append, hlen3] at h2 h3
  have hs1 := step_alu64rr prof s .xor (by decide) zeroReg zeroReg htf h1
  refine ExecSteps.trans (n1 := 1) (n2 := 2) hs1 ?_
  intro s1 hst1
  have hs2 := step_sub64rr_flags prof s1 dst rhs hst1.tf_false
    (by rw [hst1.rip_eq]; exact hst1.bytesAt h2)
  refine ExecSteps.trans (n1 := 1) (n2 := 1) hs2 ?_
  intro s2 hst2
  have hs3 := step_cmovcc64rr prof s2 .b dst zeroReg hst2.base.tf_false
    (by rw [hst2.base.rip_eq, hst1.rip_eq, addr_add_add]; exact (hst1.trans hst2.base).bytesAt h3)
  refine ExecSteps.mono hs3 ?_
  intro s3 hst3
  constructor
  · rw [hst3.rip_eq, hst2.base.rip_eq, hst1.rip_eq]; simp only [addr_add_add]
  · have hcf : s2.cpu.rflags.cond X64Cond.b.code = decide (s.cpu.gpr.get dst < s.cpu.gpr.get rhs) := by
      rw [hst2.flags, hst1.gprs_eq]
      simp only [ZellicX86.Rflags.cond, X64Cond.code, ZellicX86.Rflags.arith, ZellicX86.borrowSub,
                 Bool.toNat_false, Nat.add_zero, gprs_get_set_ne _ hz_dst, gprs_get_set_ne _ hz_dst.symm,
                 gprs_get_set_ne _ hz_rhs, gprs_get_set_ne _ hz_rhs.symm, BitVec.lt_def]
    rw [hst3.gprs_eq, hcf, hst2.base.gprs_eq, hst1.gprs_eq]
    simp only [evalX64Alu, BitVec.xor_self, gprs_get_set_ne _ hz_dst, gprs_get_set_ne _ hz_dst.symm,
               gprs_get_set_ne _ hz_rhs, gprs_get_set_ne _ hz_rhs.symm, gprs_get_set_self]
    unfold satSub64
    by_cases hlt : s.cpu.gpr.get dst < s.cpu.gpr.get rhs
    · have hnle : ¬ (s.cpu.gpr.get rhs ≤ s.cpu.gpr.get dst) := by
        rw [BitVec.lt_def] at hlt; rw [BitVec.le_def]; omega
      simp [hlt, hnle, gprs_get_set_self]
    · have hle : s.cpu.gpr.get rhs ≤ s.cpu.gpr.get dst := by
        have := mt BitVec.lt_def.mpr hlt; exact BitVec.le_def.mpr (by omega)
      simp [hlt, hle, gprs_get_set_self]

/-- **Unmodified `ZellicX86` Branchless `uMin64` (`CMP dst, rhs; CMOVA dst, rhs`):**
    2 branchless x86-64 instructions computing exact `uMin64 dst rhs` over unmodified `ZellicX86.run`! -/
theorem x64_uMin64_branchless (prof : ZellicX86.Profile) (s : ZellicX86.State)
    (dst rhs : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64rr .cmp dst rhs ++ cmovcc64rr .a dst rhs)) :
    ExecSteps prof 2 s (fun s' =>
      s'.cpu.rip = s.cpu.rip.add 7 ∧
      s'.cpu.gpr.get dst = uMin64 (s.cpu.gpr.get dst) (s.cpu.gpr.get rhs)) := by
  have h1 := BytesAt.append_left hcode
  have h2 := BytesAt.append_right hcode
  have hs1 := step_cmp64rr prof s dst rhs htf h1
  refine ExecSteps.trans (n1 := 1) (n2 := 1) hs1 ?_
  intro s1 hst1
  have hs2 := step_cmovcc64rr prof s1 .a dst rhs hst1.base.tf_false
    (by rw [hst1.base.rip_eq]; exact hst1.base.bytesAt h2)
  refine ExecSteps.mono hs2 ?_
  intro s2 hst2
  constructor
  · rw [hst2.rip_eq, hst1.base.rip_eq]; simp only [addr_add_add]
  · have hcond : s1.cpu.rflags.cond X64Cond.a.code = decide (s.cpu.gpr.get rhs < s.cpu.gpr.get dst) := by
      rw [hst1.flags]
      simp only [ZellicX86.Rflags.cond, X64Cond.code, ZellicX86.Rflags.arith, ZellicX86.borrowSub,
                 Bool.toNat_false, Nat.add_zero, BitVec.lt_def]
      by_cases hgt : (s.cpu.gpr.get rhs).toNat < (s.cpu.gpr.get dst).toNat
      · have hnotlt : ¬ ((s.cpu.gpr.get dst).toNat < (s.cpu.gpr.get rhs).toNat) := by omega
        have hne0 : (s.cpu.gpr.get dst - s.cpu.gpr.get rhs == 0#64) = false := by
          rw [beq_eq_false_iff_ne]
          intro h0
          have heq : s.cpu.gpr.get dst = s.cpu.gpr.get rhs := by
            have := congrArg (· + s.cpu.gpr.get rhs) h0
            simpa [BitVec.sub_add_cancel] using this
          rw [heq] at hgt; omega
        simp [hgt, hnotlt, hne0]
      · by_cases heq : (s.cpu.gpr.get dst).toNat = (s.cpu.gpr.get rhs).toNat
        · have hbv : s.cpu.gpr.get dst = s.cpu.gpr.get rhs := BitVec.eq_of_toNat_eq heq
          simp [hgt, hbv, BitVec.sub_self]
        · have hlt : (s.cpu.gpr.get dst).toNat < (s.cpu.gpr.get rhs).toNat := by omega
          simp [hgt, hlt]
    rw [hst2.gprs_eq, hcond, hst1.base.gprs_eq]
    unfold uMin64
    by_cases hgt : s.cpu.gpr.get rhs < s.cpu.gpr.get dst
    · have hnotlt : ¬ (s.cpu.gpr.get dst < s.cpu.gpr.get rhs) := by
        rw [BitVec.lt_def] at hgt ⊢; omega
      simp [hgt, hnotlt, gprs_get_set_self]
    · by_cases hlt : s.cpu.gpr.get dst < s.cpu.gpr.get rhs
      · simp [hgt, hlt]
      · have heq : s.cpu.gpr.get dst = s.cpu.gpr.get rhs := by
          rw [BitVec.lt_def] at hgt hlt
          exact BitVec.eq_of_toNat_eq (by omega)
        simp [hgt, hlt, heq]

/-- **Unmodified `ZellicX86` Branchless `uMax64` (`CMP dst, rhs; CMOVB dst, rhs`):**
    2 branchless x86-64 instructions computing exact `uMax64 dst rhs` over unmodified `ZellicX86.run`! -/
theorem x64_uMax64_branchless (prof : ZellicX86.Profile) (s : ZellicX86.State)
    (dst rhs : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64rr .cmp dst rhs ++ cmovcc64rr .b dst rhs)) :
    ExecSteps prof 2 s (fun s' =>
      s'.cpu.rip = s.cpu.rip.add 7 ∧
      s'.cpu.gpr.get dst = uMax64 (s.cpu.gpr.get dst) (s.cpu.gpr.get rhs)) := by
  have h1 := BytesAt.append_left hcode
  have h2 := BytesAt.append_right hcode
  have hs1 := step_cmp64rr prof s dst rhs htf h1
  refine ExecSteps.trans (n1 := 1) (n2 := 1) hs1 ?_
  intro s1 hst1
  have hs2 := step_cmovcc64rr prof s1 .b dst rhs hst1.base.tf_false
    (by rw [hst1.base.rip_eq]; exact hst1.base.bytesAt h2)
  refine ExecSteps.mono hs2 ?_
  intro s2 hst2
  constructor
  · rw [hst2.rip_eq, hst1.base.rip_eq]; simp only [addr_add_add]
  · have hcond : s1.cpu.rflags.cond X64Cond.b.code = decide (s.cpu.gpr.get dst < s.cpu.gpr.get rhs) := by
      rw [hst1.flags]
      simp only [ZellicX86.Rflags.cond, X64Cond.code, ZellicX86.Rflags.arith, ZellicX86.borrowSub,
                 Bool.toNat_false, Nat.add_zero, BitVec.lt_def]
    rw [hst2.gprs_eq, hcond, hst1.base.gprs_eq]
    unfold uMax64
    by_cases hlt : s.cpu.gpr.get dst < s.cpu.gpr.get rhs
    · have hnotgt : ¬ (s.cpu.gpr.get rhs < s.cpu.gpr.get dst) := by
        rw [BitVec.lt_def] at hlt ⊢; omega
      simp [hlt, hnotgt, gprs_get_set_self]
    · by_cases hgt : s.cpu.gpr.get rhs < s.cpu.gpr.get dst
      · simp [hlt, hgt]
      · have heq : s.cpu.gpr.get dst = s.cpu.gpr.get rhs := by
          rw [BitVec.lt_def] at hlt hgt
          exact BitVec.eq_of_toNat_eq (by omega)
        simp [hgt, heq]

end SaturatingAndClamp

/-! ## Section 3: Idiom Family 3 — Sign/Zero-Extension Shift-Pair Collapse (`LNSym` & `ZellicX86`) -/

section SignZeroExt

/-! ### 3.1 Pure-Kernel Shift-Pair Algebraic Identities (`0 bv_decide`) -/

/-- General pure-kernel zero-extension shift-collapse identity:
    for `0 < w < 64`, `(x <<< (64 - w)) >>> (64 - w) = (x.extractLsb' 0 w).setWidth 64`. -/
theorem bv64_shl_shr_eq_zext (x : BitVec 64) (w : Nat) (hw1 : 0 < w) (hw2 : w < 64) :
    (x <<< (64 - w)) >>> (64 - w) = (x.extractLsb' 0 w).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases hlt : i < w
  · have h1 : 64 - w + i < 64 := by omega
    have h2 : ¬ (64 - w + i < 64 - w) := by omega
    have h3 : 64 - w + i - (64 - w) = i := by omega
    simp [hlt, h1, h2, h3]
  · have h1 : ¬ (64 - w + i < 64) := by omega
    simp [hlt, h1]

/-- Exact sBPF `lsh64 x, 32; rsh64 x, 32` equals `x.toUInt32.toUInt64` (`zext32 x`). -/
theorem sbpf_zext32_eq_shl32_shr32 (x : UInt64) :
    (x <<< (sext32To64 32 &&& 63)) >>> (sext32To64 32 &&& 63) = x.toUInt32.toUInt64 := by
  have h32 : (sext32To64 32 &&& 63) = (32 : UInt64) := by decide
  rw [h32]
  apply UInt64.eq_of_toBitVec_eq
  change (x.toBitVec <<< 32) >>> 32 = (x.toBitVec.setWidth 32).setWidth 64
  have h := bv64_shl_shr_eq_zext x.toBitVec 32 (by omega) (by omega)
  rwa [bv_extractLsb'_zero_eq_setWidth] at h

/-- Exact sBPF `lsh64 x, 48; rsh64 x, 48` equals `x &&& 0xFFFF`. -/
theorem sbpf_zext16_eq_shl48_shr48 (x : UInt64) :
    (x <<< (sext32To64 48 &&& 63)) >>> (sext32To64 48 &&& 63) = x &&& sext32To64 0xFFFF := by
  have h48 : (sext32To64 48 &&& 63) = (48 : UInt64) := by decide
  have hm : sext32To64 0xFFFF = (0xFFFF : UInt64) := by decide
  rw [h48, hm]
  apply UInt64.eq_of_toBitVec_eq
  change (x.toBitVec <<< 48) >>> 48 = x.toBitVec &&& 0xFFFF#64
  rw [bv64_shl_shr_eq_zext x.toBitVec 16 (by omega) (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and,
             hi, decide_true, Bool.true_and, Nat.zero_add]
  have hmask : (0xFFFF#64 : BitVec 64).getLsbD i = decide (i < 16) := by
    have : ∀ k : Fin 64, (0xFFFF#64 : BitVec 64).getLsbD k.val = decide (k.val < 16) := by decide
    exact this ⟨i, hi⟩
  rw [hmask]; cases decide (i < 16) <;> simp

/-- Exact sBPF `lsh64 x, 56; rsh64 x, 56` equals `x &&& 0xFF`. -/
theorem sbpf_zext8_eq_shl56_shr56 (x : UInt64) :
    (x <<< (sext32To64 56 &&& 63)) >>> (sext32To64 56 &&& 63) = x &&& sext32To64 0xFF := by
  have h56 : (sext32To64 56 &&& 63) = (56 : UInt64) := by decide
  have hm : sext32To64 0xFF = (0xFF : UInt64) := by decide
  rw [h56, hm]
  apply UInt64.eq_of_toBitVec_eq
  change (x.toBitVec <<< 56) >>> 56 = x.toBitVec &&& 0xFF#64
  rw [bv64_shl_shr_eq_zext x.toBitVec 8 (by omega) (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and,
             hi, decide_true, Bool.true_and, Nat.zero_add]
  have hmask : (0xFF#64 : BitVec 64).getLsbD i = decide (i < 8) := by
    have : ∀ k : Fin 64, (0xFF#64 : BitVec 64).getLsbD k.val = decide (k.val < 8) := by decide
    exact this ⟨i, hi⟩
  rw [hmask]; cases decide (i < 8) <;> simp

/-- General pure-kernel sign-extension shift-collapse identity:
    for `0 < w < 64`, `BitVec.sshiftRight (x <<< (64 - w)) (64 - w) = (x.extractLsb' 0 w).signExtend 64`. -/
theorem bv64_shl_ashr_eq_sext (x : BitVec 64) (w : Nat) (hw1 : 0 < w) (hw2 : w < 64) :
    BitVec.sshiftRight (x <<< (64 - w)) (64 - w) = (x.extractLsb' 0 w).signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmsb : (x <<< (64 - w)).msb = (x.extractLsb' 0 w).msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
               show 64 - 1 < 64 by omega, show ¬ (64 - 1 < 64 - w) by omega,
               show w - 1 < w by omega, decide_true, decide_false, Bool.not_false, Bool.true_and,
               Nat.zero_add, show 64 - 1 - (64 - w) = w - 1 by omega]
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  have hnot64 : ¬ (64 ≤ i) := by omega
  by_cases hlt : i < w
  · have h1 : ¬ (64 ≤ 64 - w + i) := by omega
    have h2 : 64 - w + i < 64 := by omega
    have h3 : ¬ (64 - w + i < 64 - w) := by omega
    have h4 : 64 - w + i - (64 - w) = i := by omega
    simp only [hlt, h1, hnot64, decide_true, decide_false, Bool.not_false, Bool.true_and,
               ↓reduceIte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
               h2, h3, h4, Nat.zero_add]
  · have h1 : 64 ≤ 64 - w + i := by omega
    have h2 : ¬ (64 - w + i < 64) := by omega
    simp only [hlt, h1, h2, hnot64, decide_false, decide_true, Bool.not_false, Bool.true_and,
               ↓reduceIte, hmsb]

/-- Exact bridge from `Sbpf.arsh64` to `BitVec.sshiftRight` for constant shifts `0 < s < 64`. -/
theorem arsh64_toBitVec_eq_sshiftRight (x : UInt64) (s : Nat) (hs1 : 0 < s) (hs2 : s < 64) :
    (arsh64 x (UInt64.ofNat s)).toBitVec = BitVec.sshiftRight x.toBitVec s := by
  unfold arsh64
  have hmask : ((UInt64.ofNat s) &&& 63).toNat = s := by
    have hbv : (BitVec.ofNat 64 s &&& 63#64).toNat = s := by
      have : ∀ k : Fin 64, (BitVec.ofNat 64 k.val &&& 63#64).toNat = k.val := by decide
      exact this ⟨s, hs2⟩
    exact hbv
  simp only [hmask, hs1, decide_true, Bool.and_true]
  have hsgn : ((x &&& 0x8000000000000000) != 0) = x.toBitVec.msb := by
    rw [BitVec.msb_eq_getLsbD_last]
    have hb63 : (0x8000000000000000#64 : BitVec 64).getLsbD 63 = true := by decide
    have hbne : ∀ j : Nat, j < 64 → j ≠ 63 → (0x8000000000000000#64 : BitVec 64).getLsbD j = false := by
      intro j hj hne
      have : ∀ k : Fin 64, k.val ≠ 63 → (0x8000000000000000#64 : BitVec 64).getLsbD k.val = false := by decide
      exact this ⟨j, hj⟩ hne
    cases hm : x.toBitVec.getLsbD 63 with
    | true =>
      have hne : (x &&& 0x8000000000000000) ≠ 0 := by
        intro heq
        have h63 := congrArg (fun u => u.toBitVec.getLsbD 63) heq
        simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, hm, hb63, Bool.and_true] at h63
        have h0 : (0 : UInt64).toBitVec.getLsbD 63 = false := by decide
        rw [h0] at h63; cases h63
      simp [bne_iff_ne, hne]
    | false =>
      have heq : (x &&& 0x8000000000000000) = 0 := by
        apply UInt64.eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        have hU : (0x8000000000000000 : UInt64).toBitVec = 0x8000000000000000#64 := rfl
        have h0 : (0 : UInt64).toBitVec.getLsbD j = false := by
          change (0#64 : BitVec 64).getLsbD j = false; simp
        simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, hU, h0]
        by_cases hj63 : j = 63
        · subst hj63; rw [hm]; rfl
        · rw [hbne j hj hj63]; simp
      simp [heq]
  rw [hsgn]
  have hu_s : s.toUInt64.toNat % 64 = s := by
    have : s.toUInt64.toNat = s := by
      simp [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : s < 2 ^ 64)]
    rw [this, Nat.mod_eq_of_lt hs2]
  have hu_64s : (64 - s).toUInt64.toNat % 64 = 64 - s := by
    have : (64 - s).toUInt64.toNat = 64 - s := by
      simp [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 64 - s < 2 ^ 64)]
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have hshr_eq : (x >>> s.toUInt64).toBitVec = x.toBitVec >>> s := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (x >>> s.toUInt64).toBitVec.toNat = x.toNat >>> (s.toUInt64.toNat % 64) := by
      change (x >>> s.toUInt64).toNat = _
      rw [UInt64.toNat_shiftRight]
    rw [h1, hu_s, BitVec.toNat_ushiftRight]; rfl
  have hshl_eq : ((0xFFFFFFFFFFFFFFFF : UInt64) <<< (64 - s).toUInt64).toBitVec =
      (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) <<< (64 - s) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : ((0xFFFFFFFFFFFFFFFF : UInt64) <<< (64 - s).toUInt64).toBitVec.toNat =
        ((0xFFFFFFFFFFFFFFFF : UInt64).toNat <<< ((64 - s).toUInt64.toNat % 64)) % 2 ^ 64 := by
      change ((0xFFFFFFFFFFFFFFFF : UInt64) <<< (64 - s).toUInt64).toNat = _
      rw [UInt64.toNat_shiftLeft]
    rw [h1, hu_64s, BitVec.toNat_shiftLeft]; rfl
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hnot64 : ¬ (64 ≤ i) := by omega
  cases hm : x.toBitVec.msb with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hshr_eq,
               BitVec.getLsbD_ushiftRight, BitVec.getLsbD_sshiftRight, hi, hnot64,
               decide_true, decide_false, Bool.not_false, Bool.true_and, hm]
    by_cases hlt : s + i < 64
    · simp [hlt, show ¬ (64 ≤ s + i) by omega]
    · have hge : 64 ≤ s + i := by omega
      simp [hlt, hge, Trjitt.Tactics.bv_getLsbD_of_ge x.toBitVec hge]
  | true =>
    simp only [↓reduceIte, UInt64.toBitVec_or, hshr_eq, hshl_eq,
               BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
               BitVec.getLsbD_sshiftRight, hi, hnot64, decide_true, decide_false,
               Bool.not_false, Bool.true_and, hm]
    by_cases hlt : s + i < 64
    · have h1 : i < 64 - s := by omega
      have h2 : ¬ (64 ≤ s + i) := by omega
      simp [hlt, h1, h2]
    · have h1 : ¬ (i < 64 - s) := by omega
      have h2 : 64 ≤ s + i := by omega
      have hall : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).getLsbD (i - (64 - s)) = true := by
        have : ∀ k : Fin 64, (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).getLsbD k.val = true := by decide
        exact this ⟨i - (64 - s), by omega⟩
      simp [hlt, h1, h2, hall]

/-- Exact sBPF `lsh64 x, 32; arsh64 x, 32` equals `sextLow32 x` (`sext32To64 (Int32.ofUInt32 x.toUInt32)`). -/
theorem sbpf_sext32_eq_shl32_arsh32 (x : UInt64) :
    arsh64 (x <<< (sext32To64 32 &&& 63)) (sext32To64 32) = sextLow32 x := by
  have h32m : (sext32To64 32 &&& 63) = (32 : UInt64) := by decide
  have h32 : sext32To64 32 = UInt64.ofNat 32 := by decide
  rw [h32m, h32]
  apply UInt64.eq_of_toBitVec_eq
  rw [arsh64_toBitVec_eq_sshiftRight _ 32 (by omega) (by omega)]
  have hshl : (x <<< (32 : UInt64)).toBitVec = x.toBitVec <<< 32 := rfl
  rw [hshl, bv64_shl_ashr_eq_sext x.toBitVec 32 (by omega) (by omega)]
  change (x.toBitVec.extractLsb' 0 32).signExtend 64 = BitVec.ofInt 64 (x.toBitVec.setWidth 32).toInt
  rw [bv_extractLsb'_zero_eq_setWidth, BitVec.signExtend]

/-- Exact sBPF `lsh64 x, 48; arsh64 x, 48` equals 16-bit sign-extension to 64 bits. -/
theorem sbpf_sext16_eq_shl48_arsh48 (x : UInt64) :
    (arsh64 (x <<< (sext32To64 48 &&& 63)) (sext32To64 48)).toBitVec =
      (x.toBitVec.extractLsb' 0 16).signExtend 64 := by
  have h48m : (sext32To64 48 &&& 63) = (48 : UInt64) := by decide
  have h48 : sext32To64 48 = UInt64.ofNat 48 := by decide
  rw [h48m, h48, arsh64_toBitVec_eq_sshiftRight _ 48 (by omega) (by omega)]
  exact bv64_shl_ashr_eq_sext x.toBitVec 16 (by omega) (by omega)

/-- Exact sBPF `lsh64 x, 56; arsh64 x, 56` equals 8-bit sign-extension to 64 bits. -/
theorem sbpf_sext8_eq_shl56_arsh56 (x : UInt64) :
    (arsh64 (x <<< (sext32To64 56 &&& 63)) (sext32To64 56)).toBitVec =
      (x.toBitVec.extractLsb' 0 8).signExtend 64 := by
  have h56m : (sext32To64 56 &&& 63) = (56 : UInt64) := by decide
  have h56 : sext32To64 56 = UInt64.ofNat 56 := by decide
  rw [h56m, h56, arsh64_toBitVec_eq_sshiftRight _ 56 (by omega) (by omega)]
  exact bv64_shl_ashr_eq_sext x.toBitVec 8 (by omega) (by omega)

/-! ### 3.2 Unmodified `LNSym` 1-Instruction `MOV Wd, Wm` / `UBFM` / `SBFM` (`SXTB`/`SXTH`/`SXTW`) Theorems -/

/-- Exact ARMv8-A 32-bit `MOV Wd, Wm` (`ORR Wd, WZR, Wm`: `0x2A0003E0`), zero-extending to 64 bits. -/
@[inline] def encodeMov32 (rd rm : BitVec 5) : BitVec 32 :=
  0x2A0003E0#32 ||| (rm.setWidth 32 <<< 16) ||| rd.setWidth 32

/-- Exact ARMv8-A 64-bit `UBFX Xd, Xn, #0, #32` (`UBFM Xd, Xn, #0, #31`: `0xD3407C00`). -/
@[inline] def encodeUbfx32 (rd rn : BitVec 5) : BitVec 32 :=
  0xD3407C00#32 ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- Exact ARMv8-A 64-bit `SBFM Xd, Xn, #0, #imms` (`SXTB` = 7, `SXTH` = 15, `SXTW` = 31). -/
@[inline] def encodeSbfmSignExt (rd rn : BitVec 5) (imms : BitVec 6) : BitVec 32 :=
  0x93400000#32 ||| (imms.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- Universal decode certification of `MOV Wd, Wm` (`ORR Wd, WZR, Wm`) against unmodified `LNSym`. -/
@[trjitt_lnsym_decode_simp]
theorem lnsym_decode_mov32 (rd rm : BitVec 5) :
    decode_raw_inst (encodeMov32 rd rm) =
      some (.DPR (.Logical_shifted_reg
        { sf := 0#1, opc := 0b01#2, shift := 0#2, N := 0#1, Rm := rm, imm6 := 0#6, Rn := 31#5, Rd := rd })) := by
  unfold encodeMov32
  trjitt_lnsym_decode

/-- Universal decode certification of `UBFX Xd, Xn, #0, #32` (`UBFM`) against unmodified `LNSym`. -/
@[trjitt_lnsym_decode_simp]
theorem lnsym_decode_ubfx32 (rd rn : BitVec 5) :
    decode_raw_inst (encodeUbfx32 rd rn) =
      some (.DPI (.Bitfield
        { sf := 1#1, opc := 0b10#2, N := 1#1, immr := 0#6, imms := 31#6, Rn := rn, Rd := rd })) := by
  unfold encodeUbfx32
  trjitt_lnsym_decode

/-- Universal decode certification of `SBFM Xd, Xn, #0, #imms` (`SXTB`/`SXTH`/`SXTW`) against unmodified `LNSym`. -/
@[trjitt_lnsym_decode_simp]
theorem lnsym_decode_sbfm_sxt (rd rn : BitVec 5) (imms : BitVec 6) :
    decode_raw_inst (encodeSbfmSignExt rd rn imms) =
      some (.DPI (.Bitfield
        { sf := 1#1, opc := 0b00#2, N := 1#1, immr := 0#6, imms := imms, Rn := rn, Rd := rd })) := by
  unfold encodeSbfmSignExt
  trjitt_lnsym_decode

/-- **Idiom Family 3A (`mov32_zero_extend_eq_shl32_shr32`):**
    Over 100% unmodified `LNSym` (`stepi`), a single 1-cycle `MOV Wd, Wm` (`ORR Wd, WZR, Wm`)
    produces the exact same 64-bit result as sBPF's 2-instruction `lsh64 r, 32; rsh64 r, 32`! -/
theorem mov32_zero_extend_eq_shl32_shr32 (s : ArmState) (pc : BitVec 64)
    (rd rm : BitVec 5) (hrd : rd ≠ 31#5) (hrm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = pc)
    (h_fetch : fetch_inst pc s = some (encodeMov32 rd rm)) :
    let s' := stepi s
    let x := r (StateField.GPR rm) s
    r .ERR s' = .None ∧
    r .PC s' = pc + 4#64 ∧
    r (StateField.GPR rd) s' = ((x <<< 32) >>> 32) := by
  dsimp only
  have hstep : stepi s =
      w (.GPR rd) (BitVec.setWidth 64 (BitVec.setWidth 32 (r (.GPR rm) s))) (w .PC (pc + 4#64) s) := by
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s pc _ _ h_err h_pc h_fetch (lnsym_decode_mov32 rd rm)]
    simp [exec_inst, DPR.exec_logical_shifted_reg, DPR.exec_logical_shifted_reg_op,
          DPR.decode_op, decode_shift, shift_reg, read_gpr_zr, write_gpr_zr, read_gpr,
          write_gpr, read_pc, write_pc, hrd, hrm, h_pc,
          BitVec.zeroExtend_eq_setWidth]
  rw [hstep]
  refine ⟨by simp [r_of_w_different, h_err], by simp [r_of_w_different, r_of_w_same], ?_⟩
  simp only [r_of_w_same]
  have h := bv64_shl_shr_eq_zext (r (.GPR rm) s) 32 (by omega) (by omega)
  rw [bv_extractLsb'_zero_eq_setWidth] at h
  exact h.symm

private theorem exec_ubfm_64_some (immr imms : BitVec 6) (rn rd : BitVec 5) (s : ArmState)
    (wmask tmask : BitVec 64)
    (hdm : decode_bit_masks 1#1 imms immr false (if (1#1 : BitVec 1) = 1#1 then 64 else 32) = some (wmask, tmask)) :
    DPI.exec_bitfield { sf := 1#1, opc := 0b10#2, N := 1#1, immr, imms, Rn := rn, Rd := rd } s =
      let dst : BitVec 64 := BitVec.zero 64
      let src := read_gpr_zr 64 rn s
      let bot := (dst &&& ~~~wmask) ||| ((BitVec.ror src immr.toNat) &&& wmask)
      let result := (dst &&& ~~~tmask) ||| (bot &&& tmask)
      let s1 := write_gpr_zr 64 rd result s
      write_pc (read_pc s1 + 4#64) s1 := by
  dsimp only [DPI.exec_bitfield]
  have hnotill : ¬ ((1#1 = 1#1 ∧ 1#1 ≠ 1#1) ∨
      (1#1 = 0#1 ∧ (1#1 ≠ 0#1 ∨ BitVec.lsb immr 5 ≠ 0#1 ∨ BitVec.lsb imms 5 ≠ 0#1))) := by
    intro h; rcases h with ⟨_, h1⟩ | ⟨h0, _⟩
    · exact h1 rfl
    · exact absurd h0 (by decide)
  rw [ite_eq_right (fun hc => absurd hc (by decide)),
      ite_eq_right (fun hc => absurd hc hnotill)]
  simp only [Bool.false_eq_true, ↓reduceIte, hdm]
  rfl

private theorem exec_sbfm_64_some (immr imms : BitVec 6) (rn rd : BitVec 5) (s : ArmState)
    (wmask tmask : BitVec 64)
    (hdm : decode_bit_masks 1#1 imms immr false (if (1#1 : BitVec 1) = 1#1 then 64 else 32) = some (wmask, tmask)) :
    DPI.exec_bitfield { sf := 1#1, opc := 0b00#2, N := 1#1, immr, imms, Rn := rn, Rd := rd } s =
      let dst : BitVec 64 := BitVec.zero 64
      let src := read_gpr_zr 64 rn s
      let bot := (dst &&& ~~~wmask) ||| ((BitVec.ror src immr.toNat) &&& wmask)
      let top : BitVec 64 := BitVec.cast (by simp only [Nat.one_mul]) (BitVec.replicate 64 (BitVec.lsb src imms.toNat))
      let result := (top &&& ~~~tmask) ||| (bot &&& tmask)
      let s1 := write_gpr_zr 64 rd result s
      write_pc (read_pc s1 + 4#64) s1 := by
  dsimp only [DPI.exec_bitfield]
  have hnotill : ¬ ((1#1 = 1#1 ∧ 1#1 ≠ 1#1) ∨
      (1#1 = 0#1 ∧ (1#1 ≠ 0#1 ∨ BitVec.lsb immr 5 ≠ 0#1 ∨ BitVec.lsb imms 5 ≠ 0#1))) := by
    intro h; rcases h with ⟨_, h1⟩ | ⟨h0, _⟩
    · exact h1 rfl
    · exact absurd h0 (by decide)
  rw [ite_eq_right (fun hc => absurd hc (by decide)),
      ite_eq_right (fun hc => absurd hc hnotill)]
  simp only [↓reduceIte, hdm]
  rfl

/-- **Idiom Family 3B (`ubfm_zero_extend32_eq_shl32_shr32`):**
    Over 100% unmodified `LNSym` (`stepi`), a single `UBFX Xd, Xn, #0, #32` (`UBFM Xd, Xn, #0, #31`)
    equals `((x <<< 32) >>> 32)`. -/
theorem ubfm_zero_extend32_eq_shl32_shr32 (s : ArmState) (pc : BitVec 64)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) (hrn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = pc)
    (h_fetch : fetch_inst pc s = some (encodeUbfx32 rd rn)) :
    let s' := stepi s
    let x := r (StateField.GPR rn) s
    r .ERR s' = .None ∧
    r .PC s' = pc + 4#64 ∧
    r (StateField.GPR rd) s' = ((x <<< 32) >>> 32) := by
  dsimp only
  have hdm : decode_bit_masks 1#1 31#6 0#6 false (if (1#1 : BitVec 1) = 1#1 then 64 else 32) =
      some (0xFFFFFFFF#64, 0xFFFFFFFF#64) := by decide
  have hstep : stepi s =
      w .PC (pc + 4#64) (w (.GPR rd) (r (.GPR rn) s &&& 0xFFFFFFFF#64) s) := by
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s pc _ _ h_err h_pc h_fetch (lnsym_decode_ubfx32 rd rn)]
    dsimp only [exec_inst]
    rw [exec_ubfm_64_some 0#6 31#6 rn rd s 0xFFFFFFFF#64 0xFFFFFFFF#64 hdm]
    simp [read_gpr_zr, write_gpr_zr, read_gpr, write_gpr, read_pc, write_pc,
          hrd, hrn, h_pc, BitVec.zero_eq, BitVec.setWidth_eq, bv_ror_zero,
          BitVec.and_assoc, BitVec.and_self, r_of_w_different]
  rw [hstep]
  refine ⟨by simp [r_of_w_different, h_err], by simp [r_of_w_same], ?_⟩
  simp [r_of_w_different, r_of_w_same]
  rw [bv64_shl_shr_eq_zext (r (.GPR rn) s) 32 (by omega) (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : (0xFFFFFFFF#64 : BitVec 64).getLsbD i = decide (i < 32) := by
    have : ∀ k : Fin 64, (0xFFFFFFFF#64 : BitVec 64).getLsbD k.val = decide (k.val < 32) := by decide
    exact this ⟨i, hi⟩
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
             hi, decide_true, Bool.true_and, Nat.zero_add, hm]
  cases decide (i < 32) <;> simp

private theorem bv_getLsbD_replicate_one (b : BitVec 1) :
    ∀ (n i : Nat), i < n → (BitVec.replicate n b).getLsbD i = b.getLsbD 0
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi => by
    simp only [BitVec.replicate, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases hlt : i < 1 * n
    · simp only [hlt, ↓reduceIte]
      exact bv_getLsbD_replicate_one b n i (by omega)
    · simp only [hlt, ↓reduceIte]
      have heq : i - 1 * n = 0 := by omega
      rw [heq]

private theorem bv_getLsbD_replicate64_one (h : 1 * 64 = 64) (b : BitVec 1) (i : Nat) (hi : i < 64) :
    (BitVec.cast h (BitVec.replicate 64 b)).getLsbD i = b.getLsbD 0 := by
  rw [BitVec.getLsbD_cast]
  exact bv_getLsbD_replicate_one b 64 i hi

/-- Shared pure-kernel proof helper for `SBFM` sign-extension (`SXTB`, `SXTH`, `SXTW`) over `LNSym`. -/
private theorem sbfm_sxt_core (s : ArmState) (pc : BitVec 64)
    (rd rn : BitVec 5) (imms : BitVec 6) (width : Nat) (mask : BitVec 64)
    (hrd : rd ≠ 31#5) (hrn : rn ≠ 31#5)
    (hw1 : 0 < width) (hw2 : width < 64) (himms : imms.toNat = width - 1)
    (hdm : decode_bit_masks 1#1 imms 0#6 false (if (1#1 : BitVec 1) = 1#1 then 64 else 32) = some (mask, mask))
    (hmask : ∀ i : Nat, i < 64 → mask.getLsbD i = decide (i < width))
    (h_err : r .ERR s = .None) (h_pc : r .PC s = pc)
    (h_fetch : fetch_inst pc s = some (encodeSbfmSignExt rd rn imms)) :
    let s' := stepi s
    let x := r (StateField.GPR rn) s
    r .ERR s' = .None ∧
    r .PC s' = pc + 4#64 ∧
    r (StateField.GPR rd) s' = BitVec.sshiftRight (x <<< (64 - width)) (64 - width) := by
  dsimp only
  have h1m : 1 * 64 = 64 := by omega
  have hstep : stepi s =
      w .PC (pc + 4#64)
        (w (.GPR rd)
          ((BitVec.cast h1m (BitVec.replicate 64 (BitVec.lsb (r (.GPR rn) s) imms.toNat)) &&& ~~~mask) |||
           (r (.GPR rn) s &&& mask)) s) := by
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s pc _ _ h_err h_pc h_fetch
          (lnsym_decode_sbfm_sxt rd rn imms)]
    dsimp only [exec_inst]
    rw [exec_sbfm_64_some 0#6 imms rn rd s mask mask hdm]
    simp [read_gpr_zr, write_gpr_zr, read_gpr, write_gpr, read_pc, write_pc,
          hrd, hrn, h_pc, BitVec.zero_eq, BitVec.setWidth_eq, bv_ror_zero,
          BitVec.and_assoc, BitVec.and_self, r_of_w_different]
  rw [hstep]
  refine ⟨by simp [r_of_w_different, h_err], by simp [r_of_w_same], ?_⟩
  rw [r_of_w_different (by simp), r_of_w_same]
  rw [bv64_shl_ashr_eq_sext (r (.GPR rn) s) width hw1 hw2]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
             bv_getLsbD_replicate64_one h1m _ i hi, BitVec.getLsbD_signExtend, hi, decide_true,
             Bool.true_and, hmask i hi]
  by_cases hlt : i < width
  · simp [hlt, BitVec.getLsbD_extractLsb']
  · simp only [hlt, decide_false, ↓reduceIte, Bool.not_false, Bool.and_true, Bool.and_false,
               Bool.or_false, BitVec.msb_eq_getLsbD_last, BitVec.lsb, himms,
               BitVec.getLsbD_extractLsb', show width - 1 < width by omega,
               show (0 : Nat) < 1 by omega, decide_true, Bool.true_and, Nat.zero_add, Nat.add_zero]

/-- **Idiom Family 3C (`sbfm_sign_extend_eq_shl_ashr` for `SXTB`, `SXTH`, `SXTW`):**
    Over 100% unmodified `LNSym` (`stepi`), a single 1-cycle `SXTB` (`w=8`), `SXTH` (`w=16`),
    or `SXTW` (`w=32`) instruction equals sBPF's 2-instruction `lsh64 r, (64-w); arsh64 r, (64-w)`! -/
theorem sbfm_sxtb_eq_shl56_ashr56 (s : ArmState) (pc : BitVec 64)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) (hrn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = pc)
    (h_fetch : fetch_inst pc s = some (encodeSbfmSignExt rd rn 7#6)) :
    let s' := stepi s
    r .ERR s' = .None ∧ r .PC s' = pc + 4#64 ∧
    r (StateField.GPR rd) s' = BitVec.sshiftRight (r (.GPR rn) s <<< 56) 56 :=
  sbfm_sxt_core s pc rd rn 7#6 8 0xFF#64 hrd hrn (by omega) (by omega) (by decide) (by decide)
    (fun i hi => by
      have : ∀ k : Fin 64, (0xFF#64 : BitVec 64).getLsbD k.val = decide (k.val < 8) := by decide
      exact this ⟨i, hi⟩)
    h_err h_pc h_fetch

theorem sbfm_sxth_eq_shl48_ashr48 (s : ArmState) (pc : BitVec 64)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) (hrn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = pc)
    (h_fetch : fetch_inst pc s = some (encodeSbfmSignExt rd rn 15#6)) :
    let s' := stepi s
    r .ERR s' = .None ∧ r .PC s' = pc + 4#64 ∧
    r (StateField.GPR rd) s' = BitVec.sshiftRight (r (.GPR rn) s <<< 48) 48 :=
  sbfm_sxt_core s pc rd rn 15#6 16 0xFFFF#64 hrd hrn (by omega) (by omega) (by decide) (by decide)
    (fun i hi => by
      have : ∀ k : Fin 64, (0xFFFF#64 : BitVec 64).getLsbD k.val = decide (k.val < 16) := by decide
      exact this ⟨i, hi⟩)
    h_err h_pc h_fetch

theorem sbfm_sxtw_eq_shl32_ashr32 (s : ArmState) (pc : BitVec 64)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) (hrn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = pc)
    (h_fetch : fetch_inst pc s = some (encodeSbfmSignExt rd rn 31#6)) :
    let s' := stepi s
    r .ERR s' = .None ∧ r .PC s' = pc + 4#64 ∧
    r (StateField.GPR rd) s' = BitVec.sshiftRight (r (.GPR rn) s <<< 32) 32 :=
  sbfm_sxt_core s pc rd rn 31#6 32 0xFFFFFFFF#64 hrd hrn (by omega) (by omega) (by decide) (by decide)
    (fun i hi => by
      have : ∀ k : Fin 64, (0xFFFFFFFF#64 : BitVec 64).getLsbD k.val = decide (k.val < 32) := by decide
      exact this ⟨i, hi⟩)
    h_err h_pc h_fetch

/-- Sign-extension source width (`w ∈ {8, 16, 32}`) for `SXTB`/`SXTH`/`SXTW`. -/
inductive SextWidth where
  | s8 | s16 | s32
  deriving Repr, BEq, DecidableEq, Inhabited

def SextWidth.bits : SextWidth → Nat
  | .s8  => 8
  | .s16 => 16
  | .s32 => 32

def SextWidth.shiftAmt : SextWidth → Nat
  | .s8  => 56
  | .s16 => 48
  | .s32 => 32

def SextWidth.imms : SextWidth → BitVec 6
  | .s8  => 7#6
  | .s16 => 15#6
  | .s32 => 31#6

/-- **Unified `LNSym` Sign-Extension Equivalence (`sbfm_sign_extend_eq_shl_ashr`):**
    For ALL widths `w ∈ {8, 16, 32}`, a single 1-cycle ARMv8 `SBFM` (`SXTB`/`SXTH`/`SXTW`)
    equals sBPF's 2-instruction `lsh64 r, (64 - w); arsh64 r, (64 - w)`! -/
theorem sbfm_sign_extend_eq_shl_ashr (w : SextWidth) (s : ArmState) (pc : BitVec 64)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) (hrn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = pc)
    (h_fetch : fetch_inst pc s = some (encodeSbfmSignExt rd rn w.imms)) :
    let s' := stepi s
    r .ERR s' = .None ∧ r .PC s' = pc + 4#64 ∧
    r (StateField.GPR rd) s' =
      BitVec.sshiftRight (r (.GPR rn) s <<< (64 - w.bits)) (64 - w.bits) := by
  cases w with
  | s8  => exact sbfm_sxtb_eq_shl56_ashr56 s pc rd rn hrd hrn h_err h_pc h_fetch
  | s16 => exact sbfm_sxth_eq_shl48_ashr48 s pc rd rn hrd hrn h_err h_pc h_fetch
  | s32 => exact sbfm_sxtw_eq_shl32_ashr32 s pc rd rn hrd hrn h_err h_pc h_fetch

/-! ### 3.3 Unmodified `ZellicX86` 1-Instruction `MOV r32, r32` & `MOVSXD r64, r32` Theorems -/

/-- Over unmodified `ZellicX86.run`, 1-instruction `MOV r32, r32` equals `(x <<< 32) >>> 32`. -/
theorem x64_mov32_zero_extend_eq_shl32_shr32 (prof : ZellicX86.Profile) (s : ZellicX86.State)
    (dst src : X64Reg) (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov32rr dst src)) :
    ExecSteps prof 1 s (fun s' =>
      s'.cpu.rip = s.cpu.rip.add (mov32rr dst src).length ∧
      s'.cpu.gpr.get dst = ((s.cpu.gpr.get src <<< 32) >>> 32)) := by
  refine ExecSteps.mono (step_mov32rr prof s dst src htf hcode) ?_
  intro s' hst
  refine ⟨hst.rip_eq, ?_⟩
  rw [hst.gprs_eq, gprs_get_set_self]
  have h := bv64_shl_shr_eq_zext (s.cpu.gpr.get src) 32 (by omega) (by omega)
  rw [bv_extractLsb'_zero_eq_setWidth] at h
  exact h.symm

/-- Over unmodified `ZellicX86.run`, 1-instruction `MOVSXD r64, r32` equals `sshiftRight (x <<< 32) 32`. -/
theorem x64_movsxd_sign_extend_eq_shl32_arsh32 (prof : ZellicX86.Profile) (s : ZellicX86.State)
    (dst src : X64Reg) (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (movsxd dst src)) :
    ExecSteps prof 1 s (fun s' =>
      s'.cpu.rip = s.cpu.rip.add 3 ∧
      s'.cpu.gpr.get dst = BitVec.sshiftRight (s.cpu.gpr.get src <<< 32) 32) := by
  refine ExecSteps.mono (step_movsxd prof s dst src htf hcode) ?_
  intro s' hst
  refine ⟨hst.rip_eq, ?_⟩
  rw [hst.gprs_eq, gprs_get_set_self]
  have h := bv64_shl_ashr_eq_sext (s.cpu.gpr.get src) 32 (by omega) (by omega)
  rw [bv_extractLsb'_zero_eq_setWidth] at h
  exact h.symm

end SignZeroExt

/-! ## Section 4: Verified `O(N)` Single-Pass `corpusSuperoptPass : IrProg → IrProg` -/

section CorpusIrPass

/-- Check whether `prog` contains any indirect register call (`callReg`). -/
def progHasCallRegAux (ops : Array (Option IrOp)) (i : Nat) : Bool :=
  if h : i < ops.size then
    match ops[i]! with
    | some (.sbpf (.callReg _)) => true
    | _ => progHasCallRegAux ops (i + 1)
  else false
termination_by ops.size - i

def progHasCallReg (prog : IrProg) : Bool :=
  progHasCallRegAux prog.ops 0

private theorem progHasCallRegAux_false_of_lt (ops : Array (Option IrOp)) :
    ∀ (i pc : Nat), i ≤ pc → progHasCallRegAux ops i = false →
      ∀ r : Reg, ops[pc]! ≠ some (.sbpf (.callReg r)) := by
  intro i
  suffices ∀ (k i pc : Nat), ops.size - i ≤ k → i ≤ pc →
      progHasCallRegAux ops i = false → ∀ r : Reg, ops[pc]! ≠ some (.sbpf (.callReg r)) from
    fun pc hle hf r => this (ops.size - i) i pc (Nat.le_refl _) hle hf r
  intro k
  induction k with
  | zero =>
    intro i pc hsub hle _ r
    have hge : ¬ (pc < ops.size) := by omega
    rw [getElem!_neg ops pc hge]; intro hc; cases hc
  | succ k ih =>
    intro i pc hsub hle hf r
    by_cases hi : i < ops.size
    · unfold progHasCallRegAux at hf
      simp only [hi, ↓reduceDIte] at hf
      by_cases heq : pc = i
      · subst heq
        intro hcr; rw [hcr] at hf; cases hf
      · apply ih (i + 1) pc (by omega) (by omega) _ r
        cases hcur : ops[i]! with
        | none => simpa [hcur] using hf
        | some op =>
          cases op with
          | sbpf insn =>
            cases insn with
            | callReg _ => simp [hcur] at hf
            | _ => simpa [hcur] using hf
          | _ => simpa [hcur] using hf
    · have hge : ¬ (pc < ops.size) := by omega
      rw [getElem!_neg ops pc hge]; intro hc; cases hc

theorem progHasCallReg_false_slot {prog : IrProg} (hno : progHasCallReg prog = false)
    (pc : Nat) (r : Reg) : prog.ops[pc]! ≠ some (.sbpf (.callReg r)) :=
  progHasCallRegAux_false_of_lt prog.ops 0 pc (Nat.zero_le _) hno r

/-- Static non-fallthrough jump, call, return, and `lddw` continuation targets of `op` at `pc`. -/
def corpusLeaderTargets (op : IrOp) (pc : Nat) : List Nat :=
  match op with
  | .sbpf (.ja off) => [jumpTargetPc pc off]
  | .sbpf (.jcc64Imm _ _ off _) | .sbpf (.jcc64Reg _ _ _ off)
  | .sbpf (.jcc32Imm _ _ off _) | .sbpf (.jcc32Reg _ _ _ off) => [jumpTargetPc pc off, pc + 1]
  | .sbpf (.callImm tgt) => [tgt, pc + 1]
  | .sbpf (.callSyscall _) => [pc + 1]
  | .sbpf (.lddw _ _) => [pc + 2]
  | .fusedCmpBranch fb _ =>
    match fb with
    | .movJcc64Imm _ _ tgt ft _ | .movJcc64Reg _ _ _ tgt ft
    | .movJcc32Imm _ _ tgt ft _ | .movJcc32Reg _ _ _ tgt ft
    | .aluImmJcc64Imm _ _ _ _ tgt ft _ | .aluRegJcc64Imm _ _ _ _ tgt ft _
    | .aluImmJcc64Reg _ _ _ _ _ tgt ft | .aluRegJcc64Reg _ _ _ _ _ tgt ft => [tgt, ft]
  | _ => []

/-- Mark a small list of target indices `true` in `arr`. -/
def markTargets (arr : Array Bool) : List Nat → Array Bool
  | [] => arr
  | t :: ts => markTargets (if t < arr.size then arr.set! t true else arr) ts

private theorem markTargets_size (arr : Array Bool) (ts : List Nat) :
    (markTargets arr ts).size = arr.size := by
  induction ts generalizing arr with
  | nil => rfl
  | cons t ts ih =>
    simp only [markTargets]
    rw [ih]
    split <;> simp [array_set_bang_size]

private theorem markTargets_mono (arr : Array Bool) (ts : List Nat) (j : Nat)
    (hj : arr[j]! = true) : (markTargets arr ts)[j]! = true := by
  induction ts generalizing arr with
  | nil => exact hj
  | cons t ts ih =>
    simp only [markTargets]
    apply ih
    split
    · rename_i hlt
      by_cases heq : j = t
      · subst heq; rw [getElem_bang_set_bang_self arr j true hlt]
      · rw [getElem_bang_set_bang_ne arr t j true heq]; exact hj
    · exact hj

private theorem markTargets_mem (arr : Array Bool) (ts : List Nat) (t : Nat)
    (hmem : t ∈ ts) (hlt : t < arr.size) : (markTargets arr ts)[t]! = true := by
  induction ts generalizing arr with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [markTargets]
    rcases List.mem_cons.mp hmem with rfl | htail
    · apply markTargets_mono
      simp only [hlt, ↓reduceIte, getElem_bang_set_bang_self arr t true hlt]
    · apply ih _ htail
      split <;> simp [array_set_bang_size, hlt]

/-- Single `O(N)` pass marking every static branch/call/return/entry leader in `prog`. -/
def computeCorpusLeadersAux (ops : Array (Option IrOp)) (i : Nat) (arr : Array Bool) : Array Bool :=
  if h : i < ops.size then
    let arr' := match ops[i]! with
      | some op => markTargets arr (corpusLeaderTargets op i)
      | none => arr
    computeCorpusLeadersAux ops (i + 1) arr'
  else arr
termination_by ops.size - i

def computeCorpusLeaders (prog : IrProg) : Array Bool :=
  let init := Array.replicate prog.ops.size false
  let init := if prog.entryPc < init.size then init.set! prog.entryPc true else init
  computeCorpusLeadersAux prog.ops 0 init

private theorem computeCorpusLeadersAux_spec (ops : Array (Option IrOp)) :
    ∀ (k i : Nat) (arr : Array Bool),
      ops.size - i ≤ k → arr.size = ops.size →
      let res := computeCorpusLeadersAux ops i arr
      res.size = ops.size ∧
      (∀ j : Nat, arr[j]! = true → res[j]! = true) ∧
      (∀ pc t : Nat, i ≤ pc → pc < ops.size → t < ops.size →
        ∀ op, ops[pc]! = some op → t ∈ corpusLeaderTargets op pc → res[t]! = true) := by
  intro k
  induction k with
  | zero =>
    intro i arr hsub hsz
    have hge : ¬ (i < ops.size) := by omega
    unfold computeCorpusLeadersAux
    simp only [hge, ↓reduceDIte]
    exact ⟨hsz, fun _ h => h, fun pc _ h1 h2 => absurd h2 (by omega)⟩
  | succ k ih =>
    intro i arr hsub hsz
    by_cases hi : i < ops.size
    · unfold computeCorpusLeadersAux
      simp only [hi, ↓reduceDIte]
      let arr' := match ops[i]! with
        | some op => markTargets arr (corpusLeaderTargets op i)
        | none => arr
      have hsz' : arr'.size = ops.size := by
        dsimp only [arr']
        cases ops[i]! with
        | none => exact hsz
        | some op => rw [markTargets_size, hsz]
      have hmono' : ∀ j : Nat, arr[j]! = true → arr'[j]! = true := by
        intro j hj; dsimp only [arr']
        cases ops[i]! with
        | none => exact hj
        | some op => exact markTargets_mono arr _ j hj
      obtain ⟨hszR, hmonoR, htailR⟩ := ih (i + 1) arr' (by omega) hsz'
      refine ⟨hszR, fun j hj => hmonoR j (hmono' j hj), fun pc t h1 h2 ht op hop hmem => ?_⟩
      by_cases heq : pc = i
      · subst heq
        apply hmonoR t
        dsimp only [arr']
        rw [hop]
        exact markTargets_mem arr _ t hmem (by omega)
      · exact htailR pc t (by omega) h2 ht op hop hmem
    · unfold computeCorpusLeadersAux
      simp only [hi, ↓reduceDIte]
      exact ⟨hsz, fun _ h => h, fun pc _ h1 h2 => absurd h2 (by omega)⟩

theorem computeCorpusLeaders_size (prog : IrProg) :
    (computeCorpusLeaders prog).size = prog.ops.size := by
  unfold computeCorpusLeaders
  apply (computeCorpusLeadersAux_spec prog.ops prog.ops.size 0 _ (Nat.le_refl _) _).1
  split <;> simp [array_set_bang_size]

theorem computeCorpusLeaders_entry (prog : IrProg) (h : prog.entryPc < prog.ops.size) :
    (computeCorpusLeaders prog)[prog.entryPc]! = true := by
  unfold computeCorpusLeaders
  have hsz : (if prog.entryPc < (Array.replicate prog.ops.size false).size then
      (Array.replicate prog.ops.size false).set! prog.entryPc true
      else Array.replicate prog.ops.size false).size = prog.ops.size := by
    split <;> simp [array_set_bang_size]
  apply (computeCorpusLeadersAux_spec prog.ops prog.ops.size 0 _ (Nat.le_refl _) hsz).2.1
  have hlt : prog.entryPc < (Array.replicate prog.ops.size false).size := by simpa using h
  simp only [hlt, ↓reduceIte, getElem_bang_set_bang_self _ prog.entryPc true hlt]

theorem computeCorpusLeaders_target (prog : IrProg) (pc t : Nat) (op : IrOp)
    (hpc : pc < prog.ops.size) (ht : t < prog.ops.size)
    (hop : prog.ops[pc]! = some op) (hmem : t ∈ corpusLeaderTargets op pc) :
    (computeCorpusLeaders prog)[t]! = true := by
  unfold computeCorpusLeaders
  have hsz : (if prog.entryPc < (Array.replicate prog.ops.size false).size then
      (Array.replicate prog.ops.size false).set! prog.entryPc true
      else Array.replicate prog.ops.size false).size = prog.ops.size := by
    split <;> simp [array_set_bang_size]
  exact (computeCorpusLeadersAux_spec prog.ops prog.ops.size 0 _ (Nat.le_refl _) hsz).2.2
    pc t (Nat.zero_le _) hpc ht op hop hmem

/-- Match a corpus-top 2-slot shift-pair sign/zero-extension idiom at `(pc, pc + 1)`
    when `pc + 1` is not a basic-block leader:
    - `lsh64 dst, 32; rsh64 dst, 32` → `mov32 dst, dst` (v0/v1/v3) or `or32 dst, 0` (v2)
    - `lsh64 dst, 48; rsh64 dst, 48` → `and64 dst, 0xFFFF`
    - `lsh64 dst, 56; rsh64 dst, 56` → `and64 dst, 0xFF`
    - `lsh64 dst, 32; arsh64 dst, 32` (v2 `explicitSignExt`) → `mov32 dst, dst` (`SXTW`) -/
def matchShiftCollapse (ver : Version) (ops : Array (Option IrOp)) (leaders : Array Bool)
    (numSlots pc : Nat) : Option (Reg × Int32 × Insn) :=
  if pc + 1 < ops.size && pc + 1 < numSlots && !leaders[pc + 1]! then
    match ops[pc]!, ops[pc + 1]! with
    | some (.sbpf (.alu64Imm .lsh dst sh1)), some (.sbpf (.alu64Imm .rsh dst2 sh2)) =>
      if dst == dst2 && decide (dst.toNat < 11) && dst != 10 then
        if sh1 == 32 && sh2 == 32 then
          let rep := if !ver.explicitSignExt then .alu32Reg .mov dst dst else .alu32Imm .or dst 0
          some (dst, 32, rep)
        else if sh1 == 48 && sh2 == 48 then
          some (dst, 48, .alu64Imm .and dst 0xFFFF)
        else if sh1 == 56 && sh2 == 56 then
          some (dst, 56, .alu64Imm .and dst 0xFF)
        else none
      else none
    | some (.sbpf (.alu64Imm .lsh dst sh1)), some (.sbpf (.alu64Imm .arsh dst2 sh2)) =>
      if ver.explicitSignExt && dst == dst2 && decide (dst.toNat < 11) && dst != 10 &&
         sh1 == 32 && sh2 == 32 then
        some (dst, 32, .alu32Reg .mov dst dst)
      else none
    | _, _ => none
  else none

/-- Strictly `O(N)` single-pass loop collapsing matched shift pairs to `[.nop 1, .sbpf repInsn]`. -/
def corpusSuperoptLoop (ver : Version) (orig : Array (Option IrOp)) (leaders : Array Bool)
    (numSlots pc : Nat) (out : Array (Option IrOp)) (matched : Array Bool) :
    Array (Option IrOp) × Array Bool :=
  if h : pc < orig.size then
    match matchShiftCollapse ver orig leaders numSlots pc with
    | some (_, _, repInsn) =>
      let out' := (out.set! pc (some (.nop 1))).set! (pc + 1) (some (.sbpf repInsn))
      let matched' := matched.set! pc true
      corpusSuperoptLoop ver orig leaders numSlots (pc + 2) out' matched'
    | none =>
      corpusSuperoptLoop ver orig leaders numSlots (pc + 1) out matched
  else
    (out, matched)
termination_by orig.size - pc

/-- **Verified `O(N)` Single-Pass Corpus Superoptimizer Pass (`corpusSuperoptPass : IrProg → IrProg`):**
    Collapses corpus-top `lsh 32 + rsh 32`, `lsh 48/56 + rsh 48/56`, and v2 `lsh 32 + arsh 32`
    into `[.nop 1, .sbpf 1-insn-op]`, so block-coalesced JIT executes **1** hardware instruction
    instead of **2** while preserving exact **2** consensus CUs! -/
def corpusSuperoptPass (prog : IrProg) : IrProg :=
  if progHasCallReg prog then prog
  else
    let leaders := computeCorpusLeaders prog
    let (ops', _) := corpusSuperoptLoop prog.version prog.ops leaders prog.numSlots 0
      prog.ops (Array.replicate prog.ops.size false)
    { prog with ops := ops' }

/-- Extract the matched-pair start bitmap produced by `corpusSuperoptLoop` (proof witness). -/
def corpusSuperoptMatched (prog : IrProg) : Array Bool :=
  let leaders := computeCorpusLeaders prog
  (corpusSuperoptLoop prog.version prog.ops leaders prog.numSlots 0
    prog.ops (Array.replicate prog.ops.size false)).2

private theorem matchShiftCollapse_bounds {ver : Version} {ops : Array (Option IrOp)}
    {leaders : Array Bool} {numSlots pc : Nat} {dst : Reg} {sh : Int32} {rep : Insn}
    (hm : matchShiftCollapse ver ops leaders numSlots pc = some (dst, sh, rep)) :
    pc + 1 < ops.size ∧ pc + 1 < numSlots ∧ leaders[pc + 1]! = false ∧
    dst.toNat < 11 ∧ dst ≠ 10 := by
  unfold matchShiftCollapse at hm
  split at hm
  · rename_i hbd
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbd
    obtain ⟨⟨h1, h2⟩, h3⟩ := hbd
    cases h0 : ops[pc]! with
    | none => simp [h0] at hm
    | some o0 =>
      simp only [h0] at hm
      cases o0 with
      | sbpf i0 =>
        cases i0 with
        | alu64Imm op0 d0 s0 =>
          cases op0 with
          | lsh =>
            cases h1' : ops[pc + 1]! with
            | none => simp [h1'] at hm
            | some o1 =>
              simp only [h1'] at hm
              cases o1 with
              | sbpf i1 =>
                cases i1 with
                | alu64Imm op1 d1 s1 =>
                  cases op1 with
                  | rsh =>
                    dsimp only at hm
                    split at hm
                    · rename_i hc
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hc
                      obtain ⟨⟨rfl, hd11⟩, hd10⟩ := hc
                      split at hm
                      · simp only [Option.some.injEq, Prod.mk.injEq] at hm
                        obtain ⟨rfl, _, _⟩ := hm; exact ⟨h1, h2, h3, hd11, hd10⟩
                      · split at hm
                        · simp only [Option.some.injEq, Prod.mk.injEq] at hm
                          obtain ⟨rfl, _, _⟩ := hm; exact ⟨h1, h2, h3, hd11, hd10⟩
                        · split at hm
                          · simp only [Option.some.injEq, Prod.mk.injEq] at hm
                            obtain ⟨rfl, _, _⟩ := hm; exact ⟨h1, h2, h3, hd11, hd10⟩
                          · cases hm
                    · cases hm
                  | arsh =>
                    dsimp only at hm
                    split at hm
                    · rename_i hc
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hc
                      simp only [Option.some.injEq, Prod.mk.injEq] at hm
                      obtain ⟨rfl, _, _⟩ := hm
                      exact ⟨h1, h2, h3, hc.1.1.1.2, hc.1.1.2⟩
                    · cases hm
                  | _ => cases hm
                | _ => cases hm
              | _ => cases hm
          | _ => cases hm
        | _ => cases hm
      | _ => cases hm
  · cases hm

private theorem corpusSuperoptLoop_spec (ver : Version) (orig : Array (Option IrOp))
    (leaders : Array Bool) (numSlots : Nat) :
    ∀ (k pc : Nat) (out : Array (Option IrOp)) (matched : Array Bool),
      orig.size - pc ≤ k →
      out.size = orig.size →
      matched.size = orig.size →
      (∀ j : Nat, pc ≤ j → j < orig.size → out[j]! = orig[j]! ∧ matched[j]! = false) →
      (∀ p : Nat, p < pc → matched[p]! = true →
        p + 1 < pc ∧
        matched[p + 1]! = false ∧
        ∃ dst sh rep,
          matchShiftCollapse ver orig leaders numSlots p = some (dst, sh, rep) ∧
          out[p]! = some (.nop 1) ∧
          out[p + 1]! = some (.sbpf rep)) →
      (∀ p : Nat, p < pc → matched[p]! = false → (p = 0 ∨ matched[p - 1]! = false) →
        out[p]! = orig[p]!) →
      let res := corpusSuperoptLoop ver orig leaders numSlots pc out matched
      res.1.size = orig.size ∧
      res.2.size = orig.size ∧
      (∀ p : Nat, p < orig.size → res.2[p]! = true →
        res.2[p + 1]! = false ∧
        ∃ dst sh rep,
          matchShiftCollapse ver orig leaders numSlots p = some (dst, sh, rep) ∧
          res.1[p]! = some (.nop 1) ∧
          res.1[p + 1]! = some (.sbpf rep)) ∧
      (∀ p : Nat, p < orig.size → res.2[p]! = false → (p = 0 ∨ res.2[p - 1]! = false) →
        res.1[p]! = orig[p]!) := by
  intro k
  induction k with
  | zero =>
    intro pc out matched hsub hszO hszM htail hinvM hinvU
    have hge : ¬ (pc < orig.size) := by omega
    unfold corpusSuperoptLoop
    simp only [hge, ↓reduceDIte]
    refine ⟨hszO, hszM, fun p hp hm => ?_, fun p hp hmf hprev => hinvU p (by omega) hmf hprev⟩
    obtain ⟨_, hnext, hrest⟩ := hinvM p (by omega) hm
    exact ⟨hnext, hrest⟩
  | succ k ih =>
    intro pc out matched hsub hszO hszM htail hinvM hinvU
    by_cases hpc : pc < orig.size
    · unfold corpusSuperoptLoop
      simp only [hpc, ↓reduceDIte]
      cases hm : matchShiftCollapse ver orig leaders numSlots pc with
      | none =>
        have htail' : ∀ j : Nat, pc + 1 ≤ j → j < orig.size → out[j]! = orig[j]! ∧ matched[j]! = false :=
          fun j hj1 hj2 => htail j (by omega) hj2
        have hinvM' : ∀ p : Nat, p < pc + 1 → matched[p]! = true →
            p + 1 < pc + 1 ∧ matched[p + 1]! = false ∧
            ∃ dst sh rep, matchShiftCollapse ver orig leaders numSlots p = some (dst, sh, rep) ∧
              out[p]! = some (.nop 1) ∧ out[p + 1]! = some (.sbpf rep) := by
          intro p hp hmp
          by_cases heq : p = pc
          · subst heq; rw [(htail p (Nat.le_refl _) hpc).2] at hmp; cases hmp
          · obtain ⟨hlt, hn, hr⟩ := hinvM p (by omega) hmp
            exact ⟨by omega, hn, hr⟩
        have hinvU' : ∀ p : Nat, p < pc + 1 → matched[p]! = false →
            (p = 0 ∨ matched[p - 1]! = false) → out[p]! = orig[p]! := by
          intro p hp hmp hprev
          by_cases heq : p = pc
          · subst heq; exact (htail p (Nat.le_refl _) hpc).1
          · exact hinvU p (by omega) hmp hprev
        exact ih (pc + 1) out matched (by omega) hszO hszM htail' hinvM' hinvU'
      | some triple =>
        rcases triple with ⟨dst, sh, rep⟩
        obtain ⟨hpc1_lt, _, _, _, _⟩ := matchShiftCollapse_bounds hm
        let out' := (out.set! pc (some (.nop 1))).set! (pc + 1) (some (.sbpf rep))
        let matched' := matched.set! pc true
        have hszO' : out'.size = orig.size := by simp [out', array_set_bang_size, hszO]
        have hszM' : matched'.size = orig.size := by simp [matched', array_set_bang_size, hszM]
        have htail' : ∀ j : Nat, pc + 2 ≤ j → j < orig.size → out'[j]! = orig[j]! ∧ matched'[j]! = false := by
          intro j hj1 hj2
          have hne1 : j ≠ pc + 1 := by omega
          have hne0 : j ≠ pc := by omega
          simp only [out', matched', getElem_bang_set_bang_ne _ _ j _ hne1,
                     getElem_bang_set_bang_ne _ _ j _ hne0]
          exact htail j (by omega) hj2
        have hinvM' : ∀ p : Nat, p < pc + 2 → matched'[p]! = true →
            p + 1 < pc + 2 ∧ matched'[p + 1]! = false ∧
            ∃ d s r, matchShiftCollapse ver orig leaders numSlots p = some (d, s, r) ∧
              out'[p]! = some (.nop 1) ∧ out'[p + 1]! = some (.sbpf r) := by
          intro p hp hmp
          by_cases heq : p = pc
          · subst heq
            refine ⟨by omega, ?_, dst, sh, rep, hm, ?_, ?_⟩
            · simp only [matched', getElem_bang_set_bang_ne _ p (p + 1) _ (by omega)]
              exact (htail (p + 1) (by omega) hpc1_lt).2
            · simp only [out', getElem_bang_set_bang_ne _ (p + 1) p _ (by omega),
                         getElem_bang_set_bang_self out p _ (by omega)]
            · have hlt1 : p + 1 < (out.set! p (some (.nop 1))).size := by
                rw [array_set_bang_size, hszO]; exact hpc1_lt
              simp only [out', getElem_bang_set_bang_self _ (p + 1) _ hlt1]
          · by_cases heq1 : p = pc + 1
            · subst heq1
              simp only [matched', getElem_bang_set_bang_ne _ pc (pc + 1) _ (by omega)] at hmp
              rw [(htail (pc + 1) (by omega) hpc1_lt).2] at hmp; cases hmp
            · simp only [matched', getElem_bang_set_bang_ne _ pc p _ heq] at hmp
              obtain ⟨hlt, hn, d, s, r, hmp', ho0, ho1⟩ := hinvM p (by omega) hmp
              refine ⟨by omega, ?_, d, s, r, hmp', ?_, ?_⟩
              · rw [getElem_bang_set_bang_ne matched pc (p + 1) true (by omega)]; exact hn
              · rw [getElem_bang_set_bang_ne _ (pc + 1) p _ (by omega),
                    getElem_bang_set_bang_ne _ pc p _ heq]; exact ho0
              · rw [getElem_bang_set_bang_ne _ (pc + 1) (p + 1) _ (by omega),
                    getElem_bang_set_bang_ne _ pc (p + 1) _ (by omega)]; exact ho1
        have hinvU' : ∀ p : Nat, p < pc + 2 → matched'[p]! = false →
            (p = 0 ∨ matched'[p - 1]! = false) → out'[p]! = orig[p]! := by
          intro p hp hmp hprev
          by_cases heq : p = pc
          · subst heq
            simp only [matched', getElem_bang_set_bang_self matched p true (by omega)] at hmp
            cases hmp
          · by_cases heq1 : p = pc + 1
            · subst heq1
              rcases hprev with h0 | hm0
              · omega
              · simp only [matched', show pc + 1 - 1 = pc by omega,
                           getElem_bang_set_bang_self matched pc true (by omega)] at hm0
                cases hm0
            · have hp_lt : p < pc := by omega
              simp only [matched', getElem_bang_set_bang_ne _ pc p _ heq] at hmp
              have hprev' : p = 0 ∨ matched[p - 1]! = false := by
                rcases hprev with h0 | hm0
                · exact Or.inl h0
                · right; rw [getElem_bang_set_bang_ne matched pc (p - 1) true (by omega)] at hm0; exact hm0
              rw [getElem_bang_set_bang_ne _ (pc + 1) p _ heq1,
                  getElem_bang_set_bang_ne _ pc p _ heq]
              exact hinvU p hp_lt hmp hprev'
        exact ih (pc + 2) out' matched' (by omega) hszO' hszM' htail' hinvM' hinvU'
    · unfold corpusSuperoptLoop
      simp only [hpc, ↓reduceDIte]
      refine ⟨hszO, hszM, fun p hp hm => ?_, fun p hp hmf hprev => hinvU p (by omega) hmf hprev⟩
      obtain ⟨_, hnext, hrest⟩ := hinvM p (by omega) hm
      exact ⟨hnext, hrest⟩

private theorem corpusSuperoptPass_spec (prog : IrProg) (hno : progHasCallReg prog = false) :
    let opt := corpusSuperoptPass prog
    let matched := corpusSuperoptMatched prog
    let leaders := computeCorpusLeaders prog
    opt.version = prog.version ∧
    opt.numSlots = prog.numSlots ∧
    opt.ops.size = prog.ops.size ∧
    matched.size = prog.ops.size ∧
    (∀ p : Nat, opt.ops[p]!.isNone = prog.ops[p]!.isNone) ∧
    (∀ p : Nat, p < prog.ops.size → matched[p]! = true →
      matched[p + 1]! = false ∧
      ∃ dst sh rep,
        matchShiftCollapse prog.version prog.ops leaders prog.numSlots p = some (dst, sh, rep) ∧
        opt.ops[p]! = some (.nop 1) ∧
        opt.ops[p + 1]! = some (.sbpf rep)) ∧
    (∀ p : Nat, p < prog.ops.size → matched[p]! = false → (p = 0 ∨ matched[p - 1]! = false) →
      opt.ops[p]! = prog.ops[p]!) := by
  have hspec := corpusSuperoptLoop_spec prog.version prog.ops (computeCorpusLeaders prog) prog.numSlots
    prog.ops.size 0 prog.ops (Array.replicate prog.ops.size false) (Nat.le_refl _) rfl
    (Array.size_replicate ..)
    (fun j _ hj => ⟨rfl, by rw [getElem!_pos _ j (by simpa using hj)]; simp⟩)
    (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun _ h => absurd h (Nat.not_lt_zero _))
  obtain ⟨hszO, hszM, hM, hU⟩ := hspec
  have hopt_eq : corpusSuperoptPass prog =
      { prog with ops := (corpusSuperoptLoop prog.version prog.ops (computeCorpusLeaders prog) prog.numSlots 0
          prog.ops (Array.replicate prog.ops.size false)).1 } := by
    simp [corpusSuperoptPass, hno]
  have hnone : ∀ p : Nat, (corpusSuperoptPass prog).ops[p]!.isNone = prog.ops[p]!.isNone := by
    intro p
    rw [hopt_eq]; dsimp only
    by_cases hp : p < prog.ops.size
    · cases hmp : (corpusSuperoptMatched prog)[p]! with
      | true =>
        obtain ⟨_, _, _, _, hm, ho0, _⟩ := hM p hp hmp
        have horig_some : prog.ops[p]!.isNone = false := by
          unfold matchShiftCollapse at hm
          split at hm
          · cases h0 : prog.ops[p]! <;> simp [h0] at hm ⊢
          · cases hm
        rw [ho0, horig_some]; rfl
      | false =>
        by_cases hp0 : p = 0
        · rw [hU p hp hmp (Or.inl hp0)]
        · cases hmprev : (corpusSuperoptMatched prog)[p - 1]! with
          | false => rw [hU p hp hmp (Or.inr hmprev)]
          | true =>
            obtain ⟨_, _, _, _, hm, _, ho1⟩ := hM (p - 1) (by omega) hmprev
            have hp1 : p - 1 + 1 = p := by omega
            rw [hp1] at ho1
            have horig_some : prog.ops[p]!.isNone = false := by
              unfold matchShiftCollapse at hm
              split at hm
              · cases h0 : prog.ops[p - 1]! with
                | none => simp [h0] at hm
                | some o0 =>
                  simp only [h0, hp1] at hm
                  cases o0 with
                  | sbpf i0 =>
                    cases i0 with
                    | alu64Imm op0 _ _ =>
                      cases op0 with
                      | lsh =>
                        cases h1 : prog.ops[p]! with
                        | none => simp [h1] at hm
                        | some _ => simp [h1]
                      | _ => cases hm
                    | _ => cases hm
                  | _ => cases hm
              · cases hm
            rw [ho1, horig_some]; rfl
    · rw [getElem!_neg _ p (by omega), getElem!_neg prog.ops p hp]
  rw [hopt_eq] at hnone ⊢
  exact ⟨rfl, rfl, hszO, hszM, hnone, hM, hU⟩

/-- Exact 2-step evaluation equivalence for every rule matched by `matchShiftCollapse`. -/
private theorem matchShiftCollapse_eval_eq {ver : Version} {ops : Array (Option IrOp)}
    {leaders : Array Bool} {numSlots pc : Nat} {dst : Reg} {sh : Int32} {rep : Insn}
    (hm : matchShiftCollapse ver ops leaders numSlots pc = some (dst, sh, rep))
    (x : UInt64) :
    ∃ op1 op2 : IrOp,
      ops[pc]! = some op1 ∧ ops[pc + 1]! = some op2 ∧
      op1 = .sbpf (.alu64Imm .lsh dst sh) ∧
      ∃ v1 v2 : UInt64,
        evalAlu64 ver .lsh true x (sext32To64 sh) = some v1 ∧
        (match op2 with
         | .sbpf (.alu64Imm .rsh _ sh2) => evalAlu64 ver .rsh true v1 (sext32To64 sh2) = some v2
         | .sbpf (.alu64Imm .arsh _ sh2) => evalAlu64 ver .arsh true v1 (sext32To64 sh2) = some v2
         | _ => False) ∧
        (match op2 with
         | .sbpf (.alu64Imm op _ sh2) => op2 = .sbpf (.alu64Imm op dst sh2) ∧ (op = .rsh ∨ op = .arsh)
         | _ => False) ∧
        (match rep with
         | .alu32Reg .mov _ _ => evalAlu32 ver .mov false x x = some v2
         | .alu32Imm .or _ imm => evalAlu32 ver .or true x (sext32To64 imm) = some v2
         | .alu64Imm .and _ imm => evalAlu64 ver .and true x (sext32To64 imm) = some v2
         | _ => False) ∧
        (rep = .alu32Reg .mov dst dst ∨ rep = .alu32Imm .or dst 0 ∨
         rep = .alu64Imm .and dst 0xFFFF ∨ rep = .alu64Imm .and dst 0xFF) := by
  unfold matchShiftCollapse at hm
  split at hm
  · cases h0 : ops[pc]! with
    | none => simp [h0] at hm
    | some o0 =>
      simp only [h0] at hm
      cases o0 with
      | sbpf i0 =>
        cases i0 with
        | alu64Imm op0 d0 s0 =>
          cases op0 with
          | lsh =>
            cases h1 : ops[pc + 1]! with
            | none => simp [h1] at hm
            | some o1 =>
              simp only [h1] at hm
              cases o1 with
              | sbpf i1 =>
                cases i1 with
                | alu64Imm op1 d1 s1 =>
                  cases op1 with
                  | rsh =>
                    dsimp only at hm
                    split at hm
                    · rename_i hc
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hc
                      obtain ⟨⟨rfl, _⟩, _⟩ := hc
                      by_cases h32 : (s0 == 32 && s1 == 32) = true
                      · simp only [h32, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
                        simp only [Bool.and_eq_true, beq_iff_eq] at h32
                        obtain ⟨rfl, rfl⟩ := h32
                        cases hex : ver.explicitSignExt with
                        | false =>
                          simp only [hex, Bool.not_false, ↓reduceIte] at hm
                          obtain ⟨rfl, rfl, rfl⟩ := hm
                          exact ⟨.sbpf (.alu64Imm .lsh d0 32), .sbpf (.alu64Imm .rsh d0 32),
                                 rfl, rfl, rfl, x <<< (sext32To64 32 &&& 63), x.toUInt32.toUInt64,
                                 rfl, by simp [evalAlu64, sbpf_zext32_eq_shl32_shr32], ⟨rfl, Or.inl rfl⟩,
                                 by simp [evalAlu32, hex], Or.inl rfl⟩
                        | true =>
                          simp only [hex, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm
                          obtain ⟨rfl, rfl, rfl⟩ := hm
                          refine ⟨.sbpf (.alu64Imm .lsh d0 32), .sbpf (.alu64Imm .rsh d0 32),
                                  rfl, rfl, rfl, x <<< (sext32To64 32 &&& 63), x.toUInt32.toUInt64,
                                  rfl, by simp [evalAlu64, sbpf_zext32_eq_shl32_shr32], ⟨rfl, Or.inl rfl⟩,
                                  ?_, Or.inr (Or.inl rfl)⟩
                          simp only [evalAlu32]
                          have h0u : (sext32To64 0).toUInt32 = 0 := by decide
                          rw [h0u]
                          congr 1; apply UInt64.eq_of_toBitVec_eq; simp [UInt32.toBitVec_or]
                      · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hm
                        by_cases h48 : (s0 == 48 && s1 == 48) = true
                        · simp only [h48, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
                          obtain ⟨rfl, rfl, rfl⟩ := hm
                          simp only [Bool.and_eq_true, beq_iff_eq] at h48
                          obtain ⟨rfl, rfl⟩ := h48
                          exact ⟨.sbpf (.alu64Imm .lsh d0 48), .sbpf (.alu64Imm .rsh d0 48),
                                 rfl, rfl, rfl, x <<< (sext32To64 48 &&& 63), x &&& sext32To64 0xFFFF,
                                 rfl, by simp [evalAlu64, sbpf_zext16_eq_shl48_shr48], ⟨rfl, Or.inl rfl⟩,
                                 rfl, Or.inr (Or.inr (Or.inl rfl))⟩
                        · simp only [h48, Bool.false_eq_true, ↓reduceIte] at hm
                          by_cases h56 : (s0 == 56 && s1 == 56) = true
                          · simp only [h56, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
                            obtain ⟨rfl, rfl, rfl⟩ := hm
                            simp only [Bool.and_eq_true, beq_iff_eq] at h56
                            obtain ⟨rfl, rfl⟩ := h56
                            exact ⟨.sbpf (.alu64Imm .lsh d0 56), .sbpf (.alu64Imm .rsh d0 56),
                                   rfl, rfl, rfl, x <<< (sext32To64 56 &&& 63), x &&& sext32To64 0xFF,
                                   rfl, by simp [evalAlu64, sbpf_zext8_eq_shl56_shr56], ⟨rfl, Or.inl rfl⟩,
                                   rfl, Or.inr (Or.inr (Or.inr rfl))⟩
                          · simp [h56] at hm
                    · cases hm
                  | arsh =>
                    dsimp only at hm
                    split at hm
                    · rename_i hc
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hc
                      obtain ⟨⟨⟨⟨⟨hex, rfl⟩, _⟩, _⟩, rfl⟩, rfl⟩ := hc
                      simp only [Option.some.injEq, Prod.mk.injEq] at hm
                      obtain ⟨rfl, rfl, rfl⟩ := hm
                      exact ⟨.sbpf (.alu64Imm .lsh d0 32), .sbpf (.alu64Imm .arsh d0 32),
                             rfl, rfl, rfl, x <<< (sext32To64 32 &&& 63), sextLow32 x,
                             rfl, by simp [evalAlu64, sbpf_sext32_eq_shl32_arsh32], ⟨rfl, Or.inr rfl⟩,
                             by simp [evalAlu32, hex, sextLow32], Or.inl rfl⟩
                    · cases hm
                  | _ => cases hm
                | _ => cases hm
              | _ => cases hm
          | _ => cases hm
        | _ => cases hm
      | _ => cases hm
  · cases hm

private theorem vmState_setReg_overwrite' (vm : VmState) (r : Reg) (v1 v2 : UInt64) :
    (vm.setReg r v1).setReg r v2 = vm.setReg r v2 := by
  cases vm with | mk regs pc cu fr mem =>
  simp only [VmState.setReg, VmState.mk.injEq, and_true]
  apply Array.ext
  · simp [array_set_bang_size]
  · intro i hi1 hi2
    have hi0 : i < regs.size := by simpa [array_set_bang_size] using hi2
    rw [← getElem!_pos _ i hi1, ← getElem!_pos _ i hi2]
    by_cases heq : i = r.toNat
    · subst heq
      rw [getElem_bang_set_bang_self _ r.toNat v2 (by simpa [array_set_bang_size] using hi0),
          getElem_bang_set_bang_self regs r.toNat v2 hi0]
    · rw [getElem_bang_set_bang_ne _ r.toNat i v2 heq,
          getElem_bang_set_bang_ne _ r.toNat i v1 heq,
          getElem_bang_set_bang_ne _ r.toNat i v2 heq]

private theorem vmState_getReg_setReg_self' (vm : VmState) (r : Reg) (v : UInt64)
    (hlt : r.toNat < vm.regs.size) : (vm.setReg r v).getReg r = v := by
  simp only [VmState.getReg, VmState.setReg]
  exact getElem_bang_set_bang_self vm.regs r.toNat v hlt

private theorem array_push_mem {α : Type} (arr : Array α) (x y : α)
    (h : y ∈ arr.push x) : y ∈ arr ∨ y = x := by
  rw [Array.mem_def, Array.toList_push, List.mem_append, List.mem_singleton] at h
  rcases h with h1 | h2
  · exact Or.inl (Array.mem_def.mpr h1)
  · exact Or.inr h2

private theorem array_pop_mem {α : Type} (arr : Array α) (y : α)
    (h : y ∈ arr.pop) : y ∈ arr := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp h
  have hlt : i < arr.size := by simp [Array.size_pop] at hi; omega
  rw [Array.getElem_pop]
  exact Array.getElem_mem hlt

private theorem array_back_bang_mem {α : Type} [Inhabited α] (arr : Array α) (hpos : 0 < arr.size) :
    arr.back! ∈ arr := by
  unfold Array.back!
  rw [getElem!_pos arr (arr.size - 1) (by omega)]
  exact Array.getElem_mem (by omega)

/-- Predicate stating `pc` is NOT the interior second slot `p + 1` of any collapsed shift pair. -/
def NotMidPair (matched : Array Bool) (pc : Nat) : Prop :=
  pc = 0 ∨ matched[pc - 1]! = false

private theorem notMidPair_of_leader {prog : IrProg} (hno : progHasCallReg prog = false)
    {pc : Nat} (hlt : pc < prog.ops.size) (hl : (computeCorpusLeaders prog)[pc]! = true) :
    NotMidPair (corpusSuperoptMatched prog) pc := by
  by_cases h0 : pc = 0
  · exact Or.inl h0
  · right
    cases hm : (corpusSuperoptMatched prog)[pc - 1]! with
    | false => rfl
    | true =>
      obtain ⟨_, _, _, _, _, hM, _⟩ := corpusSuperoptPass_spec prog hno
      obtain ⟨_, _, _, _, hmatch, _, _⟩ := hM (pc - 1) (by omega) hm
      have hfl := (matchShiftCollapse_bounds hmatch).2.2.1
      rw [show pc - 1 + 1 = pc by omega] at hfl
      rw [hl] at hfl; cases hfl

/-- **Universal `O(N)` Pass Soundness (`corpusSuperopt_sound`):**
    For ALL sBPF `v0..v3` IR programs `prog`, ALL PC-preserving syscall handlers `sys`,
    ALL `fuel : Nat`, and ALL well-formed initial VM states `st` starting at `prog.entryPc`
    with empty call stack `st.frames = #[]`, `corpusSuperoptPass prog` preserves exact
    observable Solana consensus semantics (`OutcomeObsEq`: `ExitCode`, `pc`, exact remaining
    `cu`, `frames`, `mem`, and `r0` on `.ok`)! -/
theorem corpusSuperopt_sound (prog : IrProg) {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq (runIrFuel (corpusSuperoptPass prog) sys fuel st) (runIrFuel prog sys fuel st) := by
  by_cases hcall : progHasCallReg prog = true
  · simp [corpusSuperoptPass, hcall]; exact OutcomeObsEq.refl _
  · have hno : progHasCallReg prog = false := Bool.eq_false_iff.mpr hcall
    let opt := corpusSuperoptPass prog
    let matched := corpusSuperoptMatched prog
    let leaders := computeCorpusLeaders prog
    have hsp := corpusSuperoptPass_spec prog hno
    change opt.version = prog.version ∧ opt.numSlots = prog.numSlots ∧
      opt.ops.size = prog.ops.size ∧ matched.size = prog.ops.size ∧
      (∀ p : Nat, opt.ops[p]!.isNone = prog.ops[p]!.isNone) ∧
      (∀ p : Nat, p < prog.ops.size → matched[p]! = true →
        matched[p + 1]! = false ∧
        ∃ dst sh rep,
          matchShiftCollapse prog.version prog.ops leaders prog.numSlots p = some (dst, sh, rep) ∧
          opt.ops[p]! = some (.nop 1) ∧ opt.ops[p + 1]! = some (.sbpf rep)) ∧
      (∀ p : Nat, p < prog.ops.size → matched[p]! = false → (p = 0 ∨ matched[p - 1]! = false) →
        opt.ops[p]! = prog.ops[p]!) at hsp
    obtain ⟨hver, hslots, hszO, hszM, hnone, hM, hU⟩ := hsp
    have hframes_inv : ∀ (st1 st2 : IrState),
        IrStateValid st1 → IrStateValid st2 → st1.vm = st2.vm → RegsWf st2.vm →
        (st2.vm.pc < prog.ops.size → NotMidPair matched st2.vm.pc) →
        (∀ f ∈ st2.vm.frames, f.returnPc < prog.ops.size → leaders[f.returnPc]! = true) →
        ∀ (bound fuel : Nat), fuel ≤ bound →
          OutcomeObsEq (runIrState opt sys fuel st1) (runIrState prog sys fuel st2) := by
      intro st1 st2 hv1 hv2 hvm hwf2 hnm hfr bound
      induction bound generalizing st1 st2 with
      | zero =>
        intro fuel hle
        have h0 : fuel = 0 := by omega
        subst h0; simp [runIrState, hvm]; exact OutcomeObsEq.refl _
      | succ b ih =>
        intro fuel hle
        cases fuel with
        | zero => simp [runIrState, hvm]; exact OutcomeObsEq.refl _
        | succ n =>
          by_cases hcu : st2.vm.cu ≤ 0
          · have hcu1 : st1.vm.cu ≤ 0 := by rw [hvm]; exact hcu
            simp [runIrState, stepIr, hcu, hcu1, hvm]; exact OutcomeObsEq.refl _
          · by_cases hpc_ge : st2.vm.pc ≥ prog.numSlots
            · simp [runIrState, stepIr, hcu, hpc_ge, hslots, hvm]; exact OutcomeObsEq.refl _
            · by_cases hpc_ops : st2.vm.pc < prog.ops.size
              · cases hmp : matched[st2.vm.pc]! with
                | true =>
                  -- Matched shift-collapse pair at `(pc, pc + 1)`: simulate 2 steps at once!
                  obtain ⟨hnext_f, dst, sh, rep, hm, ho0, ho1⟩ := hM st2.vm.pc hpc_ops hmp
                  obtain ⟨hpc1_ops, hpc1_slots, _, hd11, hd10⟩ := matchShiftCollapse_bounds hm
                  obtain ⟨op1, op2, hp0, hp1, rfl, v1, v2, hev1, hev2, hop2_sh, hrep_ev, hrep_sh⟩ :=
                    matchShiftCollapse_eval_eq hm (st2.vm.getReg dst)
                  have hcu1 : ¬ (st1.vm.cu ≤ 0) := by rw [hvm]; exact hcu
                  have hpc1 : ¬ (st1.vm.pc ≥ opt.numSlots) := by rw [hvm, hslots]; exact hpc_ge
                  have hint1 : Int64.ofInt (1 : Nat) = (1 : Int64) := by decide
                  let st1_1 : IrState := { st1 with vm := { st2.vm with cu := st2.vm.cu - 1, pc := st2.vm.pc + 1 } }
                  let st2_1 : IrState := ({ st2 with vm := { st2.vm with cu := st2.vm.cu - 1 } }).setReg dst v1 (st2.vm.pc + 1)
                  -- Step 1 on `opt`: `.nop 1`
                  have hstep_opt1 : stepIr opt sys st1 = .cont st1_1 := by
                    unfold stepIr
                    simp only [hcu1, hpc1, ↓reduceIte]
                    rw [hvm, ho0]
                    simp only [hint1, st1_1]
                  -- Step 1 on `prog`: `alu64Imm .lsh dst sh`
                  have hstep_orig1 : stepIr prog sys st2 = .cont st2_1 := by
                    unfold stepIr
                    simp only [hcu, hpc_ge, ↓reduceIte, hp0, stepSbpfIr, Insn.slots]
                    have hg1 : ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg dst = st2.vm.getReg dst := rfl
                    rw [hg1, hev1]
                  simp only [runIrState, hstep_opt1, hstep_orig1]
                  cases n with
                  | zero =>
                    -- Fuel ran out after 1 step: both halt `.outOfCompute` with identical `(pc, cu, frames, mem)`!
                    simp only [runIrState]
                    exact ⟨rfl, rfl, rfl, rfl, rfl, fun h => nomatch h⟩
                  | succ m =>
                    -- Step 2 at `pc + 1`:
                    by_cases hcu_mid : st2.vm.cu - 1 ≤ 0
                    · simp only [runIrState, stepIr, st1_1, st2_1, IrState.setReg, VmState.setReg,
                                 hcu_mid, ↓reduceIte]
                      exact ⟨rfl, rfl, rfl, rfl, rfl, fun h => nomatch h⟩
                    · have hcu_o1 : ¬ (st1_1.vm.cu ≤ 0) := hcu_mid
                      have hcu_p1 : ¬ (st2_1.vm.cu ≤ 0) := by simpa [st2_1, IrState.setReg, VmState.setReg] using hcu_mid
                      have hpc_o1 : ¬ (st1_1.vm.pc ≥ opt.numSlots) := by
                        change ¬ (st2.vm.pc + 1 ≥ opt.numSlots); rw [hslots]; omega
                      have hpc_p1 : ¬ (st2_1.vm.pc ≥ prog.numSlots) := by
                        change ¬ (st2.vm.pc + 1 ≥ prog.numSlots); omega
                      have hd_lt : dst.toNat < st2.vm.regs.size := by have := hwf2; unfold RegsWf at this; omega
                      let st1_2 := ({ st1_1 with vm := { st1_1.vm with cu := st1_1.vm.cu - 1 } }).setReg dst v2 (st2.vm.pc + 2)
                      let st2_2 := ({ st2_1 with vm := { st2_1.vm with cu := st2_1.vm.cu - 1 } }).setReg dst v2 (st2.vm.pc + 2)
                      have hstep_opt2 : stepIr opt sys st1_1 = .cont st1_2 := by
                        unfold stepIr
                        simp only [hcu_o1, hpc_o1, ↓reduceIte]
                        have hpc_eq1 : st1_1.vm.pc = st2.vm.pc + 1 := rfl
                        rw [hpc_eq1, ho1]
                        rcases hrep_sh with rfl | rfl | rfl | rfl
                        · simp only [stepSbpfIr, Insn.slots, hver]
                          have hg : ({ st1_1.vm with cu := st1_1.vm.cu - 1 } : VmState).getReg dst = st2.vm.getReg dst := rfl
                          rw [hg, hrep_ev]
                        · simp only [stepSbpfIr, Insn.slots, hver]
                          have hg : ({ st1_1.vm with cu := st1_1.vm.cu - 1 } : VmState).getReg dst = st2.vm.getReg dst := rfl
                          rw [hg, hrep_ev]
                        · simp only [stepSbpfIr, Insn.slots, hver]
                          have hg : ({ st1_1.vm with cu := st1_1.vm.cu - 1 } : VmState).getReg dst = st2.vm.getReg dst := rfl
                          rw [hg, hrep_ev]
                        · simp only [stepSbpfIr, Insn.slots, hver]
                          have hg : ({ st1_1.vm with cu := st1_1.vm.cu - 1 } : VmState).getReg dst = st2.vm.getReg dst := rfl
                          rw [hg, hrep_ev]
                      have hstep_orig2 : stepIr prog sys st2_1 = .cont st2_2 := by
                        unfold stepIr
                        simp only [hcu_p1, hpc_p1, ↓reduceIte]
                        have hpc_eq2 : st2_1.vm.pc = st2.vm.pc + 1 := rfl
                        rw [hpc_eq2, hp1]
                        cases op2 with
                        | sbpf insn2 =>
                          cases insn2 with
                          | alu64Imm aop d2 s2 =>
                            obtain ⟨heq_op2, hkind⟩ := hop2_sh
                            injection heq_op2 with hi2
                            injection hi2 with _ hd2 _
                            subst d2
                            have hg2 : ({ st2_1.vm with cu := st2_1.vm.cu - 1 } : VmState).getReg dst = v1 := by
                              change (st2.vm.setReg dst v1).getReg dst = v1
                              exact vmState_getReg_setReg_self' st2.vm dst v1 hd_lt
                            rcases hkind with rfl | rfl
                            · simp only [stepSbpfIr, Insn.slots]
                              rw [hg2, hev2]; rfl
                            · simp only [stepSbpfIr, Insn.slots]
                              rw [hg2, hev2]; rfl
                          | _ => exact False.elim hop2_sh
                        | _ => exact False.elim hop2_sh
                      simp only [runIrState, hstep_opt2, hstep_orig2]
                      have hv1_1 : IrStateValid st1_1 := by
                        have hv1' : IrStateValid { st1 with vm := st2.vm } := by
                          unfold IrStateValid at hv1 ⊢; simpa [hvm] using hv1
                        exact irStateValid_with_cu_pc hv1' (st2.vm.cu - 1) (st2.vm.pc + 1)
                      have hv1_2 : IrStateValid st1_2 :=
                        irState_setReg_valid (irStateValid_with_cu_pc hv1_1 _ _) dst v2 (st2.vm.pc + 2)
                      have hv2_1 : IrStateValid st2_1 :=
                        irState_setReg_valid (irStateValid_with_cu_pc hv2 _ _) dst v1 (st2.vm.pc + 1)
                      have hv2_2 : IrStateValid st2_2 :=
                        irState_setReg_valid (irStateValid_with_cu_pc hv2_1 _ _) dst v2 (st2.vm.pc + 2)
                      have hvm2 : st1_2.vm = st2_2.vm := by
                        have hset := vmState_setReg_overwrite' st2.vm dst v1 v2
                        have hregs := congrArg VmState.regs hset
                        simp only [VmState.setReg] at hregs
                        simp only [st1_2, st2_2, st1_1, st2_1, IrState.setReg, VmState.setReg, hregs]
                      have hwf2' : RegsWf st2_2.vm := by
                        simpa [st2_2, st2_1, RegsWf, IrState.setReg, VmState.setReg, array_set_bang_size] using hwf2
                      have hnm2 : st2_2.vm.pc < prog.ops.size → NotMidPair matched st2_2.vm.pc := by
                        intro _; right; simpa [st2_2, IrState.setReg] using hnext_f
                      have hfr2 : ∀ f ∈ st2_2.vm.frames, f.returnPc < prog.ops.size → leaders[f.returnPc]! = true := by
                        simpa [st2_2, st2_1, IrState.setReg, VmState.setReg] using hfr
                      exact ih st1_2 st2_2 hv1_2 hv2_2 hvm2 hwf2' hnm2 hfr2 m (by omega)
                | false =>
                  -- Unmatched slot: `opt.ops[pc]! = prog.ops[pc]!`, identical single step!
                  have hop_eq : opt.ops[st2.vm.pc]! = prog.ops[st2.vm.pc]! :=
                    hU st2.vm.pc hpc_ops hmp (hnm hpc_ops)
                  have hstep := stepIr_same_op_eq (prog1 := opt) (prog2 := prog) sys hver hslots hnone
                    hv1 hv2 hvm (by rw [hvm]; exact hop_eq)
                  -- Helper proving next state maintains `NotMidPair` and frame-leader invariant
                  have hpres_next :
                      (∀ st2', stepIr prog sys st2 = .cont st2' →
                        (st2'.vm.pc < prog.ops.size → NotMidPair matched st2'.vm.pc) ∧
                        (∀ f ∈ st2'.vm.frames, f.returnPc < prog.ops.size → leaders[f.returnPc]! = true)) ∧
                      (∀ st2', stepIr prog sys st2 = .contFused2 st2' →
                        (st2'.vm.pc < prog.ops.size → NotMidPair matched st2'.vm.pc) ∧
                        (∀ f ∈ st2'.vm.frames, f.returnPc < prog.ops.size → leaders[f.returnPc]! = true)) := by
                    have hfall : st2.vm.pc + 1 < prog.ops.size → NotMidPair matched (st2.vm.pc + 1) :=
                      fun _ => Or.inr (by simpa using hmp)
                    constructor
                    · intro st2' hst2
                      unfold stepIr at hst2
                      simp only [hcu, hpc_ge, ↓reduceIte] at hst2
                      cases hop : prog.ops[st2.vm.pc]! with
                      | none => simp [hop] at hst2
                      | some op =>
                        simp only [hop] at hst2
                        cases op with
                        | sbpf insn =>
                          dsimp only at hst2
                          unfold stepSbpfIr at hst2
                          cases insn with
                          | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _ =>
                            dsimp only [Insn.slots] at hst2
                            split at hst2
                            · cases hst2
                            · injection hst2 with h; subst h; exact ⟨hfall, hfr⟩
                          | endian _ _ =>
                            dsimp only [Insn.slots] at hst2; injection hst2 with h; subst h; exact ⟨hfall, hfr⟩
                          | lddw _ _ =>
                            dsimp only [Insn.slots] at hst2; injection hst2 with h; subst h
                            exact ⟨fun hlt => notMidPair_of_leader hno hlt
                              (computeCorpusLeaders_target prog st2.vm.pc (st2.vm.pc + 2) _ hpc_ops hlt hop (by simp [corpusLeaderTargets])), hfr⟩
                          | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _ =>
                            dsimp only [Insn.slots] at hst2
                            split at hst2
                            · cases hst2
                            · injection hst2 with h; subst h; exact ⟨hfall, hfr⟩
                          | ja off =>
                            dsimp only at hst2; injection hst2 with h; subst h
                            exact ⟨fun hlt => notMidPair_of_leader hno hlt
                              (computeCorpusLeaders_target prog st2.vm.pc (jumpTargetPc st2.vm.pc off) _ hpc_ops hlt hop (by simp [corpusLeaderTargets])), hfr⟩
                          | jcc64Imm _ _ off _ | jcc64Reg _ _ _ off | jcc32Imm _ _ off _ | jcc32Reg _ _ _ off =>
                            dsimp only [Insn.slots] at hst2; injection hst2 with h; subst h
                            refine ⟨fun hlt => ?_, hfr⟩
                            simp only [IrState.clearWins] at hlt ⊢
                            split at hlt
                            · simp only [*, ↓reduceIte]
                              exact notMidPair_of_leader hno hlt
                                (computeCorpusLeaders_target prog st2.vm.pc (jumpTargetPc st2.vm.pc off) _ hpc_ops hlt hop (by simp [corpusLeaderTargets]))
                            · simp only [*, ↓reduceIte]
                              exact notMidPair_of_leader hno hlt
                                (computeCorpusLeaders_target prog st2.vm.pc (st2.vm.pc + 1) _ hpc_ops hlt hop (by simp [corpusLeaderTargets]))
                          | callImm tgt =>
                            dsimp only [Insn.slots] at hst2
                            split at hst2
                            · cases hst2
                            · injection hst2 with h; subst h
                              refine ⟨fun hlt => notMidPair_of_leader hno hlt
                                (computeCorpusLeaders_target prog st2.vm.pc tgt _ hpc_ops hlt hop (by simp [corpusLeaderTargets])),
                                fun f hf hflt => ?_⟩
                              rcases array_push_mem _ _ f hf with hold | rfl
                              · exact hfr f hold hflt
                              · exact computeCorpusLeaders_target prog st2.vm.pc (st2.vm.pc + 1) _ hpc_ops hflt hop (by simp [corpusLeaderTargets])
                          | callSyscall hash =>
                            dsimp only [Insn.slots] at hst2
                            cases hsc : sys hash { st2.vm with cu := st2.vm.cu - 1, pc := st2.vm.pc + 1 } with
                            | halt _ _ => simp [hsc] at hst2
                            | cont vm' =>
                              simp only [hsc, IrStepOutcome.cont.injEq] at hst2; subst hst2
                              obtain ⟨hpc_sc, hfr_sc⟩ := hsys.pc_frames hash _ vm' (show RegsWf { st2.vm with cu := st2.vm.cu - 1, pc := st2.vm.pc + 1 } from hwf2) hsc
                              refine ⟨fun hlt => ?_, fun f hf hflt => ?_⟩
                              · simp only [IrState.clearWins] at hlt ⊢
                                rw [hpc_sc] at hlt ⊢
                                exact notMidPair_of_leader hno hlt
                                  (computeCorpusLeaders_target prog st2.vm.pc (st2.vm.pc + 1) _ hpc_ops hlt hop (by simp [corpusLeaderTargets]))
                              · simp only [IrState.clearWins] at hf
                                rw [hfr_sc] at hf; exact hfr f hf hflt
                          | callReg r => exact absurd hop (progHasCallReg_false_slot hno st2.vm.pc r)
                          | exit =>
                            dsimp only at hst2
                            split at hst2
                            · rename_i hpos; injection hst2 with h; subst h
                              exact ⟨fun hlt => notMidPair_of_leader hno hlt
                                (hfr st2.vm.frames.back! (array_back_bang_mem _ hpos) hlt),
                                fun f hf hflt => hfr f (array_pop_mem _ f hf) hflt⟩
                            · cases hst2
                        | nop _ | frameBump _ _ _ _ =>
                          dsimp only at hst2; injection hst2 with h; subst h; exact ⟨hfall, hfr⟩
                        | fusedCmpBranch _ _ =>
                          dsimp only at hst2
                          split at hst2
                          · cases hst2
                          · split at hst2 <;> cases hst2
                        | checkedWindow _ _ _ _ body =>
                          dsimp only at hst2
                          cases body with
                          | load _ _ _ _ | storeReg _ _ _ _ | storeImm _ _ _ _ =>
                            simp only [stepFastMemOp] at hst2
                            split at hst2
                            · cases hst2
                            · injection hst2 with h; subst h; exact ⟨hfall, hfr⟩
                        | fastMemLoad _ _ _ _ | fastMemStoreReg _ _ _ _ | fastMemStoreImm _ _ _ _ =>
                          dsimp only at hst2
                          simp only [stepFastMemOp] at hst2
                          split at hst2
                          · cases hst2
                          · injection hst2 with h; subst h; exact ⟨hfall, hfr⟩
                        | fastStackLoad _ _ _ | fastStackStoreReg _ _ _ | fastStackStoreImm _ _ _ =>
                          dsimp only at hst2
                          split at hst2
                          · cases hst2
                          · injection hst2 with h; subst h; exact ⟨hfall, hfr⟩
                    · intro st2' hst2
                      unfold stepIr at hst2
                      simp only [hcu, hpc_ge, ↓reduceIte] at hst2
                      cases hop : prog.ops[st2.vm.pc]! with
                      | none => simp [hop] at hst2
                      | some op =>
                        simp only [hop] at hst2
                        cases op with
                        | fusedCmpBranch fb c =>
                          dsimp only at hst2
                          cases hfb : evalFusedBranch prog.version fb { st2.vm with cu := st2.vm.cu - 1 } with
                          | none => simp [hfb] at hst2
                          | some tgtPc =>
                            simp only [hfb] at hst2
                            split at hst2
                            · cases hst2
                            · injection hst2 with h; subst h
                              have hmem : tgtPc ∈ corpusLeaderTargets (.fusedCmpBranch fb c) st2.vm.pc := by
                                cases fb with
                                | movJcc64Imm _ _ _ _ _ | movJcc64Reg _ _ _ _ _
                                | movJcc32Imm _ _ _ _ _ | movJcc32Reg _ _ _ _ _ =>
                                  simp only [evalFusedBranch, corpusLeaderTargets] at hfb ⊢
                                  injection hfb with ht; subst ht; split <;> simp
                                | aluImmJcc64Imm _ _ _ _ _ _ _ | aluRegJcc64Imm _ _ _ _ _ _ _
                                | aluImmJcc64Reg _ _ _ _ _ _ _ | aluRegJcc64Reg _ _ _ _ _ _ _ =>
                                  simp only [evalFusedBranch, corpusLeaderTargets] at hfb ⊢
                                  split at hfb
                                  · cases hfb
                                  · injection hfb with ht; subst ht; split <;> simp
                              exact ⟨fun hlt => notMidPair_of_leader hno hlt
                                (computeCorpusLeaders_target prog st2.vm.pc tgtPc _ hpc_ops hlt hop hmem), hfr⟩
                        | sbpf insn =>
                          dsimp only at hst2
                          unfold stepSbpfIr at hst2
                          cases insn <;> dsimp only at hst2
                          all_goals try cases hst2
                          all_goals try (split at hst2 <;> cases hst2)
                          · exact absurd hop (progHasCallReg_false_slot hno st2.vm.pc _)
                        | checkedWindow _ _ _ _ body =>
                          dsimp only at hst2
                          cases body <;> (simp only [stepFastMemOp] at hst2; split at hst2 <;> cases hst2)
                        | fastMemLoad _ _ _ _ | fastMemStoreReg _ _ _ _ | fastMemStoreImm _ _ _ _ =>
                          dsimp only at hst2
                          simp only [stepFastMemOp] at hst2; split at hst2 <;> cases hst2
                        | fastStackLoad _ _ _ | fastStackStoreReg _ _ _ | fastStackStoreImm _ _ _ =>
                          dsimp only at hst2
                          split at hst2 <;> cases hst2
                        | nop _ | frameBump _ _ _ _ => dsimp only at hst2; cases hst2
                  simp only [runIrState]
                  cases h1 : stepIr opt sys st1 with
                  | halt c1 vm1 =>
                    cases h2 : stepIr prog sys st2 with
                    | halt c2 vm2 =>
                      simp only [h1, h2] at hstep; rcases hstep with ⟨rfl, rfl⟩; exact OutcomeObsEq.refl _
                    | cont _ | contFused2 _ => simp only [h1, h2] at hstep
                  | cont st1' =>
                    cases h2 : stepIr prog sys st2 with
                    | cont st2' =>
                      simp only [h1, h2] at hstep
                      obtain ⟨hnm', hfr'⟩ := hpres_next.1 st2' h2
                      exact ih st1' st2'
                        ((stepIr_preserves_valid opt sys hv1).1 h1)
                        ((stepIr_preserves_valid prog sys hv2).1 h2)
                        hstep ((stepIr_preserves_regsWf prog hsys.toSyscallWf hwf2).1 h2)
                        hnm' hfr' n (by omega)
                    | halt _ _ | contFused2 _ => simp only [h1, h2] at hstep
                  | contFused2 st1' =>
                    cases h2 : stepIr prog sys st2 with
                    | contFused2 st2' =>
                      simp only [h1, h2] at hstep
                      cases n with
                      | zero => simp [hvm]; exact OutcomeObsEq.refl _
                      | succ m =>
                        obtain ⟨hnm', hfr'⟩ := hpres_next.2 st2' h2
                        exact ih st1' st2'
                          ((stepIr_preserves_valid opt sys hv1).2 h1)
                          ((stepIr_preserves_valid prog sys hv2).2 h2)
                          hstep ((stepIr_preserves_regsWf prog hsys.toSyscallWf hwf2).2 h2)
                          hnm' hfr' m (by omega)
                    | halt _ _ | cont _ => simp only [h1, h2] at hstep
              · -- `pc ≥ prog.ops.size`: both `ops[pc]! = none`, halting `.invalidCallTarget`
                have h1 : opt.ops[st2.vm.pc]! = none := getElem!_neg opt.ops st2.vm.pc (by rw [hszO]; exact hpc_ops)
                have h2 : prog.ops[st2.vm.pc]! = none := getElem!_neg prog.ops st2.vm.pc hpc_ops
                simp [runIrState, stepIr, hcu, hpc_ge, hslots, h1, h2, hvm]
                exact OutcomeObsEq.refl _
    exact hframes_inv { vm := st } { vm := st } (irStateValid_init st) (irStateValid_init st) rfl hwf
      (fun hlt => notMidPair_of_leader hno hlt (by rw [hentry]; exact computeCorpusLeaders_entry prog (by rw [← hentry]; exact hlt)))
      (fun f hf => by rw [hframes] at hf; simp at hf)
      fuel fuel (Nat.le_refl _)

private theorem tryFuseAt_entryPc (prog : IrProg) (idx : Nat) {p' : IrProg}
    (h : tryFuseAt prog idx = some p') : p'.entryPc = prog.entryPc := by
  unfold tryFuseAt at h
  split at h
  · cases h0 : prog.ops[idx]! with
    | none => simp [h0] at h
    | some o0 =>
      cases h1 : prog.ops[idx + 1]! with
      | none => simp [h0, h1] at h
      | some o1 =>
        simp only [h0, h1] at h
        cases hf : tryFusePair prog.ops idx o0 o1 with
        | none => simp [hf] at h
        | some pr =>
          simp only [hf, Option.some.injEq] at h
          subst h; rfl
  · cases h

private theorem fuseCmpBranchAux_entryPc : ∀ (k : Nat) (prog : IrProg),
    (fuseCmpBranchAux k prog).entryPc = prog.entryPc
  | 0, _ => rfl
  | k + 1, prog => by
    simp only [fuseCmpBranchAux]
    rw [fuseCmpBranchAux_entryPc k]
    cases h : tryFuseAt prog k with
    | none => rfl
    | some p' => exact tryFuseAt_entryPc prog k h

private theorem optimizeSbpf_entryPc (prog : VerifiedProgram) :
    (optimizeSbpf prog).entryPc = prog.entryPc := by
  unfold optimizeSbpf optimizeIr Trjitt.Pass.DynamicFrame.dynamicFrame
    Trjitt.Pass.WindowedRce.windowedRce peephole fuseCmpBranch elimIdentities liftSbpf
  split <;> exact fuseCmpBranchAux_entryPc _ _

/-- **Composed End-to-End Pipeline Soundness (`corpusSuperoptPipeline_sound`):**
    Running `optimizeSbpf >>> corpusSuperoptPass` preserves exact Solana consensus execution
    semantics (`OutcomeObsEq`) against `Sbpf.runFuel` for ALL verified sBPF `v0..v3` programs! -/
theorem corpusSuperoptPipeline_sound (prog : VerifiedProgram) {sys : SyscallHandler}
    (hsys : SyscallPcWf sys) (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq
      (runIrFuel (corpusSuperoptPass (optimizeSbpf prog)) sys fuel st)
      (Sbpf.runFuel prog sys fuel st) := by
  have h1 := corpusSuperopt_sound (optimizeSbpf prog) hsys fuel st hwf
    (by rw [optimizeSbpf_entryPc]; exact hentry) hframes
  have h2 := optimizeSbpf_sound prog hsys.toSyscallWf fuel st hwf
  exact h1.trans h2

end CorpusIrPass

#trjitt_verify_axioms pubkey_eq_iff_xor_or_zero
#trjitt_verify_axioms pubkey_eq_u64_iff_xor_or_zero
#trjitt_verify_axioms lnsym_decode_cmp64
#trjitt_verify_axioms decodeCcmpReg_encodeCcmpReg64
#trjitt_verify_axioms lnsym_decode_ccmp_reg64_none
#trjitt_verify_axioms arm64_u128_cmp_ccmp_eq
#trjitt_verify_axioms arm64_pubkey_cmp_3ccmp_eq
#trjitt_verify_axioms lnsym_neon_pubkey_eq_3insns
#trjitt_verify_axioms lnsym_gpr_pubkey_eq_8insns
#trjitt_verify_axioms x64_pubkey_eq_branchless
#trjitt_verify_axioms satSub64_toNat
#trjitt_verify_axioms satSub64_eq_max_sub
#trjitt_verify_axioms lnsym_satSub64_2insns
#trjitt_verify_axioms lnsym_uMin64_2insns
#trjitt_verify_axioms lnsym_uMax64_2insns
#trjitt_verify_axioms decode_cmovcc64rr
#trjitt_verify_axioms step_cmovcc64rr
#trjitt_verify_axioms x64_satSub64_branchless
#trjitt_verify_axioms x64_uMin64_branchless
#trjitt_verify_axioms x64_uMax64_branchless
#trjitt_verify_axioms sbpf_zext32_eq_shl32_shr32
#trjitt_verify_axioms sbpf_sext32_eq_shl32_arsh32
#trjitt_verify_axioms mov32_zero_extend_eq_shl32_shr32
#trjitt_verify_axioms ubfm_zero_extend32_eq_shl32_shr32
#trjitt_verify_axioms sbfm_sxtb_eq_shl56_ashr56
#trjitt_verify_axioms sbfm_sxth_eq_shl48_ashr48
#trjitt_verify_axioms sbfm_sxtw_eq_shl32_ashr32
#trjitt_verify_axioms sbfm_sign_extend_eq_shl_ashr
#trjitt_verify_axioms x64_mov32_zero_extend_eq_shl32_shr32
#trjitt_verify_axioms x64_movsxd_sign_extend_eq_shl32_arsh32
#trjitt_verify_axioms corpusSuperopt_sound
#trjitt_verify_axioms corpusSuperoptPipeline_sound

/-! ## Verified pass instance -/

theorem corpusSuperoptPass_entryPc (prog : IrProg) :
    (corpusSuperoptPass prog).entryPc = prog.entryPc := by
  unfold corpusSuperoptPass
  split <;> rfl

/-- Corpus-mined superoptimization (control-flow sensitive: sound from entry states). -/
def _root_.Trjitt.Pass.Contract.VerifiedIrPass.corpusSuperopt : VerifiedIrPass where
  name       := "corpusSuperoptPass"
  run        := corpusSuperoptPass
  entryPc_eq := corpusSuperoptPass_entryPc
  sound      := fun prog _ hsys fuel st hst =>
    corpusSuperopt_sound prog hsys fuel st hst.regsWf hst.pc hst.frames

#trjitt_verify_axioms corpusSuperoptPass_entryPc

end Trjitt.Pass.CorpusSuperopt
