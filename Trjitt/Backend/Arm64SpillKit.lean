import Trjitt.Backend.Arm64LoadHelper

/-!
# Stores and stack spills on LNSym

Single-step lemmas for the stores the ARM64 helpers make around a host call: 64- and 32-bit words
into the context, and pairs and words spilled relative to the stack pointer. Each step is a
`Wrote`: it moves on by one word, keeps every register and writes one value.
-/

namespace Trjitt.Backend.Arm64SlowMem
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase

/-- One step from `s` to `t` at word `i` that stores the `n`-byte value `v` at `a`. -/
structure Wrote (base : BitVec 64) (i : Nat) (s : ArmState) (a : BitVec 64) (n : Nat)
    (v : BitVec (n * 8)) (t : ArmState) : Prop where
  step    : arm64HostMachine.step s t
  pc      : r .PC t = wordAddr base (i + 1)
  err     : r .ERR t = .None
  program : t.program = s.program
  gpr     : ∀ rn, r (.GPR rn) t = r (.GPR rn) s
  mem     : t.mem = (write_mem_bytes n a v s).mem

theorem Wrote.of_eq {base : BitVec 64} {i : Nat} {s : ArmState} {a : BitVec 64} {n : Nat}
    {v : BitVec (n * 8)} (herr : r .ERR s = .None)
    (h : stepi_arm64_ext s = w .PC (wordAddr base i + 4#64) (write_mem_bytes n a v s)) :
    ∃ t, Wrote base i s a n v t := by
  refine ⟨_, h.symm, r_of_w_same.trans (wordAddr_succ _ _), ?_, ?_, fun rn => ?_, ?_⟩
  · rw [r_of_w_different (by decide), r_of_write_mem_bytes, herr]
  · simp only [w_program, write_mem_bytes_program]
  · rw [r_of_w_different (by simp), r_of_write_mem_bytes]
  · rw [ArmState.mem_w_eq_mem]

section
variable {base : BitVec 64} {i : Nat} {s : ArmState}

/-- `STR Xt, [Xn, #8*imm]`. -/
theorem str64 {rt rn : BitVec 5} (imm : BitVec 12) (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hf : fetch_inst (wordAddr base i) s = some (encodeStr64 rt rn imm)) :
    ∃ t, Wrote base i s (r (.GPR rn) s + (BitVec.zeroExtend 64 imm <<< 3)) 8 (r (.GPR rt) s) t := by
  refine Wrote.of_eq herr ?_
  rw [stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeStr64 rt rn imm)
    ⟨trivial, fun h => absurd (show (3#2 : BitVec 2) = 1#2 from h.1) (by decide)⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)]
  exact Trjitt.Emit.MemAndCallSim.stepi_encodeStr64 s _ rt rn imm h_rt h_rn herr hpc hf

/-- `STR Wt, [Xn, #4*imm]`. -/
theorem str32 {rt rn : BitVec 5} (imm : BitVec 12) (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hf : fetch_inst (wordAddr base i) s = some (encodeStr32 rt rn imm)) :
    ∃ t, Wrote base i s (r (.GPR rn) s + (BitVec.zeroExtend 64 imm <<< 2)) 4
      (BitVec.setWidth 32 (r (.GPR rt) s)) t := by
  refine Wrote.of_eq herr ?_
  rw [stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeStr32 rt rn imm)
    ⟨trivial, fun h => absurd (show (2#2 : BitVec 2) = 1#2 from h.1) (by decide)⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)]
  exact Trjitt.Emit.MemAndCallSim.stepi_encodeStr32 s _ rt rn imm h_rt h_rn herr hpc hf

/-- `STR WZR, [Xn, #4*imm]`. -/
theorem str32zr {rn : BitVec 5} (imm : BitVec 12) (h_rn : rn ≠ 31#5)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hf : fetch_inst (wordAddr base i) s = some (encodeStr32 31#5 rn imm)) :
    ∃ t, Wrote base i s (r (.GPR rn) s + (BitVec.zeroExtend 64 imm <<< 2)) 4 0#32 t := by
  refine Wrote.of_eq herr ?_
  rw [stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeStr32 31#5 rn imm)
    ⟨trivial, fun h => absurd (show (2#2 : BitVec 2) = 1#2 from h.1) (by decide)⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h),
    stepi_eq_of_fetch_inst_of_decode_raw_inst s _ _ _ herr hpc hf (decode_encodeStr32 31#5 rn imm)]
  change write_pc (read_pc s + 4#64)
    (LDST.reg_imm_operation _ 0#1 false false false 32 (some 32) rn 31#5 ((BitVec.zeroExtend 64 imm) <<< 2) s _) = _
  dsimp only [LDST.reg_imm_operation, ldst_read]
  simp only [h_rn, ne_eq, not_true_eq_false, Bool.false_eq_true, false_and,
    ↓reduceIte, read_gpr, read_gpr_zr, read_pc, write_pc, hpc, BitVec.setWidth_eq, BitVec.zeroExtend_eq_setWidth]
  rfl

/-- `STR Xt, [SP, #8*imm]`. -/
theorem str64sp {rt : BitVec 5} (imm : BitVec 12) (h_rt : rt ≠ 31#5) (hsp : CheckSPAlignment s)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hf : fetch_inst (wordAddr base i) s = some (encodeStr64 rt 31#5 imm)) :
    ∃ t, Wrote base i s (r (.GPR 31#5) s + (BitVec.zeroExtend 64 imm <<< 3)) 8 (r (.GPR rt) s) t := by
  refine Wrote.of_eq herr ?_
  rw [stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeStr64 rt 31#5 imm)
    ⟨trivial, fun h => absurd (show (3#2 : BitVec 2) = 1#2 from h.1) (by decide)⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h),
    stepi_eq_of_fetch_inst_of_decode_raw_inst s _ _ _ herr hpc hf (decode_encodeStr64 rt 31#5 imm)]
  change write_pc (read_pc s + 4#64)
    (LDST.reg_imm_operation _ 0#1 false false false 64 (some 64) 31#5 rt ((BitVec.zeroExtend 64 imm) <<< 3) s _) = _
  dsimp only [LDST.reg_imm_operation, ldst_read]
  simp only [h_rt, hsp, ne_eq, not_true_eq_false, not_false_eq_true, Bool.false_eq_true, and_false,
    ↓reduceIte, read_gpr, read_gpr_zr, read_pc, write_pc, hpc, BitVec.setWidth_eq, BitVec.zeroExtend_eq_setWidth]
  rfl

/-- `STP Xa, Xb, [SP, #8*imm]`. -/
theorem stpsp {a b : BitVec 5} (imm : BitVec 7) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hsp : CheckSPAlignment s)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hf : fetch_inst (wordAddr base i) s = some (encodeStp64Signed a b 31#5 imm)) :
    ∃ t, Wrote base i s (r (.GPR 31#5) s + (BitVec.signExtend 64 imm <<< 3)) 16
      ((r (.GPR b) s ++ r (.GPR a) s).cast (by decide)) t := by
  refine Wrote.of_eq herr ?_
  rw [stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeStp64Signed a b 31#5 imm)
    ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)]
  exact Trjitt.Emit.MemAndCallSim.stepi_encodeStp64Signed s _ a b 31#5 imm ha hb (fun _ => hsp) herr hpc hf

/-- `STP Xa, Xb, [SP, #8*imm]!`. -/
theorem stpPre {a b : BitVec 5} (imm : BitVec 7) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hsp : CheckSPAlignment s)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hf : fetch_inst (wordAddr base i) s = some (encodeStp64Pre a b 31#5 imm)) {sp' : BitVec 64}
    (he : r (.GPR 31#5) s + (BitVec.signExtend 64 imm <<< 3) = sp') :
    ∃ t, arm64HostMachine.step s t ∧ r .PC t = wordAddr base (i + 1) ∧ r .ERR t = .None ∧
      t.program = s.program ∧ r (.GPR 31#5) t = sp' ∧ (∀ rn, rn ≠ 31#5 → r (.GPR rn) t = r (.GPR rn) s) ∧
      t.mem = (write_mem_bytes 16 sp' ((r (.GPR b) s ++ r (.GPR a) s).cast (by decide)) s).mem := by
  have hs := stepi_ext_encodeStp64Pre_sp s _ a b _ ha hb hsp herr hpc hf
  dsimp only at hs
  rw [he] at hs
  refine ⟨_, hs.symm, r_of_w_same.trans (wordAddr_succ _ _), ?_, ?_, ?_, fun rn hn => ?_, ?_⟩
  · simp [r_of_w_different, r_of_write_mem_bytes, herr]
  · simp only [w_program, write_mem_bytes_program]
  · rw [r_of_w_different (by decide), r_of_w_same]
  · rw [r_of_w_different (by simp), r_of_w_different (by simp [hn]), r_of_write_mem_bytes]
  · rw [ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem]

/-- `LDR Xt, [SP, #8*imm]`. -/
theorem ldr64sp {rt : BitVec 5} (imm : BitVec 12) (h_rt : rt ≠ 31#5) (hsp : CheckSPAlignment s)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hf : fetch_inst (wordAddr base i) s = some (encodeLdr64 rt 31#5 imm)) :
    ∃ t, arm64HostMachine.step s t ∧ r .PC t = wordAddr base (i + 1) ∧ r .ERR t = .None ∧
      t.program = s.program ∧ t.mem = s.mem ∧
      r (.GPR rt) t = read_mem_bytes 8 (r (.GPR 31#5) s + (BitVec.zeroExtend 64 imm <<< 3)) s ∧
      ∀ rn, rn ≠ rt → r (.GPR rn) t = r (.GPR rn) s := by
  have h : stepi_arm64_ext s = w .PC (wordAddr base i + 4#64) (w (.GPR rt)
      (read_mem_bytes 8 (r (.GPR 31#5) s + (BitVec.zeroExtend 64 imm <<< 3)) s) s) := by
    rw [stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeLdr64 rt 31#5 imm)
      ⟨trivial, fun h => absurd (show (3#2 : BitVec 2) = 1#2 from h.1) (by decide)⟩
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h),
      stepi_eq_of_fetch_inst_of_decode_raw_inst s _ _ _ herr hpc hf (decode_encodeLdr64 rt 31#5 imm)]
    change write_pc (read_pc s + 4#64)
      (LDST.reg_imm_operation _ 1#1 false false false 64 (some 64) 31#5 rt ((BitVec.zeroExtend 64 imm) <<< 3) s _) = _
    dsimp only [LDST.reg_imm_operation]
    simp only [h_rt, hsp, ne_eq, not_true_eq_false, not_false_eq_true, Bool.false_eq_true, and_false,
      ↓reduceIte, Option.get!_some, read_gpr, write_gpr_zr, write_gpr, read_pc, write_pc, hpc,
      BitVec.setWidth_eq, BitVec.zeroExtend_eq_setWidth]
    rfl
  refine ⟨_, h.symm, r_of_w_same.trans (wordAddr_succ _ _), ?_, ?_, ?_, ?_, fun rn hn => ?_⟩
  · rw [r_of_w_different (by decide), r_of_w_different (by simp), herr]
  · simp only [w_program]
  · simp only [ArmState.mem_w_eq_mem]
  · rw [r_of_w_different (by simp), r_of_w_same]
  · rw [r_of_w_different (by simp), r_of_w_different (by simp [hn])]

end

#trjitt_verify_axioms str64
#trjitt_verify_axioms str32
#trjitt_verify_axioms str32zr
#trjitt_verify_axioms str64sp
#trjitt_verify_axioms stpsp
#trjitt_verify_axioms stpPre
#trjitt_verify_axioms ldr64sp

end Trjitt.Backend.Arm64SlowMem
