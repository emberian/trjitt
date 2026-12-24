import Trjitt.Backend.EmittedAt
import Trjitt.Backend.IndexedWinGuard
import Trjitt.Tactics.Arm64StepWp
import Trjitt.Backend.Arm64CoreSpecs

/-!
# The window check of the ARM64 backend
-/

namespace Trjitt.Backend.IndexedWinGuard

open BitVec
open Trjitt.Backend.X64Proofs (EmittedAt emittedAt_split)
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.FrameSpec
open Trjitt.Tactics.StepWp
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64CoreSpecs
open Trjitt.Backend.X64EmitOps

/-! ## Section 2: ARMv8-A Prologue-Initialized 5-Entry Indexed `WinGuard` + Full `LNSym` WP Proof -/

section Arm64IndexedWinGuard

/-! ### 2.1–2.2 Single-Source ARMv8-A Emitters (`Trjitt.Backend.Arm64EmitCore`)
    `arm64RegionTableBytes`, `arm64RegionTablesTotalBytes`, `emitArm64InitRegionSlot`,
    `emitArm64InitRegionTables`, `measureArm64SubSpanWords`, `emitArm64SubSpanFlagsToBuf`,
    `emitArm64SubSpanFlagsToBuf_size`, `measureArm64IndexedWinGuardWords`,
    `emitArm64IndexedWinGuard`, and `emitArm64IndexedWinGuard_size` are defined single-source in
    `Trjitt.Backend.Arm64EmitCore` and consumed directly by `Trjitt.Backend.Arm64Emit`. -/

/-! ### 2.3 Elementary ARMv8-A `stepi_arm64_ext` Specs for `LSR`, Shifted `ADD`, & `SUBS #imm12` -/

/-- 1-step `Arm64StepSpec` for `LSR Xd, Xn, #sh` (`UBFM Xd, Xn, #sh, #63`). -/
theorem stepSpec_lsrImm64 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn : BitVec 5) (sh : BitVec 6) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeLsrImm64 rd rn sh))
      (fun s s' => r .PC s' = addr + 4#64 ∧ r (.GPR rd) s' = r (.GPR rn) s >>> sh.toNat) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeUbfm64 rd rn sh 63#6)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeLsrImm64 s addr rd rn sh h_rd h_rn herr hpc hf]
    refine ⟨arm64Frame_w_pc_w_gpr zones rd h_rd _ _ herr, r_of_w_same, ?_⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

/-- 1-step `Arm64StepSpec` for `ADD Xd, Xn, Xm, LSL #imm6` (`rd, rn, rm ≠ 31#5`). -/
theorem stepSpec_addReg64Lsl (zones : ZoneMap) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (imm6 : BitVec 6)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeAddReg64 rd rn rm 0#2 imm6))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = r (.GPR rn) s + (r (.GPR rm) s <<< imm6.toNat)) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeAddReg64 rd rn rm 0#2 imm6)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeAddReg64Lsl s addr rd rn rm imm6 h_rd h_rn h_rm herr hpc hf]
    refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, r_of_w_same⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

/-- Pure-kernel `LNSym.stepi` execution of `SUBS Xd, Xn, #imm12, LSL #12` (`sh = 1#1`). -/
theorem stepi_encodeSubsImm64_sh1 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (imm12 : BitVec 12) (h_rd : rd ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeSubsImm64 rd rn imm12 1#1)) :
    let imm64 : BitVec 64 := (BitVec.zeroExtend 64 imm12) <<< 12
    stepi s =
      w (.GPR rd) (r (.GPR rn) s - imm64)
        (write_pstate (AddWithCarry (r (.GPR rn) s) (~~~imm64) 1#1).snd
          (w .PC (addr + 4#64) s)) := by
  dsimp only
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch
        (decode_encodeSubsImm64 rd rn imm12 1#1)]
  dsimp only [exec_inst, DPI.exec_add_sub_imm]
  have hsh1 : BitVec.zeroExtend (if (1#1 : BitVec 1) = 1#1 then 64 else 32) ((0#52 ++ imm12) <<< 12) =
      (BitVec.zeroExtend 64 imm12) <<< 12 := by
    show BitVec.zeroExtend 64 ((0#52 ++ imm12) <<< 12) = (BitVec.zeroExtend 64 imm12) <<< 12
    apply BitVec.eq_of_toNat_eq
    have hlt := imm12.isLt
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
               BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
    rw [Nat.mod_eq_of_lt (by omega : imm12.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : imm12.toNat <<< 12 < 2 ^ (52 + 12)),
        Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : imm12.toNat <<< 12 < 2 ^ 64)]
  have hnot : BitVec.zeroExtend (if (1#1 : BitVec 1) = 1#1 then 64 else 32) (~~~((0#52 ++ imm12) <<< 12)) =
      ~~~((BitVec.zeroExtend 64 imm12) <<< 12) := by
    show BitVec.zeroExtend 64 (~~~((0#52 ++ imm12) <<< 12)) = ~~~((BitVec.zeroExtend 64 imm12) <<< 12)
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
    congr 1
  have h1ne0 : ¬ ((1#1 : BitVec 1) = 0#1) := by decide
  have hread : read_gpr (if (1#1 : BitVec 1) = 1#1 then 64 else 32) rn s = r (.GPR rn) s := by
    show read_gpr 64 rn s = r (.GPR rn) s; simp [read_gpr]
  have hwr : ∀ (v : BitVec (if (1#1 : BitVec 1) = 1#1 then 64 else 32)) (st : ArmState),
      write_gpr_zr (if (1#1 : BitVec 1) = 1#1 then 64 else 32) rd v st = w (.GPR rd) v st := by
    intro v st; show write_gpr_zr 64 rd v st = w (.GPR rd) v st; simp [write_gpr_zr, write_gpr, h_rd]
  simp only [h1ne0, h_rd, false_and, ↓reduceIte, hread, hnot, read_pc, write_pc, h_pc, hwr]
  change w (.GPR rd) (AddWithCarry (r (.GPR rn) s) (~~~((BitVec.zeroExtend 64 imm12) <<< 12)) 1#1).fst
    (write_pstate (AddWithCarry (r (.GPR rn) s) (~~~((BitVec.zeroExtend 64 imm12) <<< 12)) 1#1).snd
      (w .PC (addr + 4#64) s)) = _
  rw [fst_AddWithCarry_eq_sub_neg, BitVec.not_not]

/-- Helper: `ConditionHolds Cond.cc` on `SUBS` flags equals `decide (a.toNat < b.toNat)`. -/
private theorem condHolds_cc_of_sub_pstate (a b : BitVec 64) (s0 : ArmState) (rd : BitVec 5) :
    ConditionHolds Cond.cc (w (.GPR rd) (a - b) (write_pstate (AddWithCarry a (~~~b) 1#1).snd s0)) =
      decide (a.toNat < b.toNat) := by
  have hc : read_flag .C (w (.GPR rd) (a - b) (write_pstate (AddWithCarry a (~~~b) 1#1).snd s0)) =
      if b.toNat ≤ a.toNat then 1#1 else 0#1 := by
    rw [read_flag, r_of_w_different (fun h => StateField.noConfusion h)]
    change read_flag .C (write_pstate _ _) = _
    rw [read_flag_C_write_pstate, addWithCarry_sub_carry_flag]
  have h1 : extractLsb' 1 3 Cond.cc = 0b001#3 := by decide
  have h2 : lsb Cond.cc 0 = 1#1 := by decide
  have h3 : Cond.cc ≠ 15#4 := by decide
  simp only [ConditionHolds, h1, h2, h3, ne_eq, not_false_eq_true, _root_.and_self, ↓reduceIte, hc]
  by_cases hlt : a.toNat < b.toNat
  · have hnotle : ¬ (b.toNat ≤ a.toNat) := by omega
    simp [hlt, hnotle]
  · have hle : b.toNat ≤ a.toNat := by omega
    simp [hlt, hle]

/-- 1-step `Arm64StepSpec` for `SUBS Xd, Xn, #imm12 {, LSL #12}` (`sh ∈ {0#1, 1#1}`). -/
theorem stepSpec_subsImm64_sh (zones : ZoneMap) (addr : BitVec 64)
    (rd rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) (h_rd : rd ≠ 31#5) :
    let imm64 : BitVec 64 := if sh = 0#1 then BitVec.zeroExtend 64 imm12 else (BitVec.zeroExtend 64 imm12) <<< 12
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat ||| flagsBit) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeSubsImm64 rd rn imm12 sh))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = r (.GPR rn) s - imm64 ∧
        ConditionHolds Cond.cc s' = decide ((r (.GPR rn) s).toNat < imm64.toNat)) := by
  dsimp only
  refine Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => ?_
  have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeSubsImm64 rd rn imm12 sh)
    ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  by_cases hsh : sh = 0#1
  · subst hsh
    simp only [↓reduceIte] at hf ⊢
    rw [heq, stepi_encodeSubsImm64 s addr rd rn imm12 h_rd herr hpc hf]
    refine ⟨arm64Frame_w_gpr_pstate_pc zones rd h_rd _ _ _ herr, ?_, r_of_w_same, ?_⟩
    · rw [r_of_w_different (fun h => StateField.noConfusion h), r_pc_write_pstate, r_of_w_same]
    · exact condHolds_cc_of_sub_pstate _ _ _ rd
  · have hsh1 : sh = 1#1 := by
      apply BitVec.eq_of_toNat_eq
      have hlt : sh.toNat < 2 := sh.isLt
      have hne : sh.toNat ≠ 0 := fun h => hsh (BitVec.eq_of_toNat_eq h)
      have h1 : (1#1 : BitVec 1).toNat = 1 := rfl
      rw [h1]; omega
    subst hsh1
    simp only [show ¬ ((1#1 : BitVec 1) = 0#1) by decide, ↓reduceIte] at hf ⊢
    rw [heq, stepi_encodeSubsImm64_sh1 s addr rd rn imm12 h_rd herr hpc hf]
    refine ⟨arm64Frame_w_gpr_pstate_pc zones rd h_rd _ _ _ herr, ?_, r_of_w_same, ?_⟩
    · rw [r_of_w_different (fun h => StateField.noConfusion h), r_pc_write_pstate, r_of_w_same]
    · exact condHolds_cc_of_sub_pstate _ _ _ rd

/-- `ConditionHolds Cond.cc` is the negation of `ConditionHolds Cond.cs`. -/
theorem condHolds_cc_eq_not_cs (s : ArmState) :
    ConditionHolds Cond.cc s = !ConditionHolds Cond.cs s := by
  have h1 : extractLsb' 1 3 Cond.cc = 0b001#3 := by decide
  have h2 : lsb Cond.cc 0 = 1#1 := by decide
  have h3 : Cond.cc ≠ 15#4 := by decide
  have h4 : extractLsb' 1 3 Cond.cs = 0b001#3 := by decide
  have h5 : ¬ (lsb Cond.cs 0 = 1#1) := by decide
  simp only [ConditionHolds, h1, h2, h3, h4, h5, ne_eq, not_false_eq_true, _root_.and_self, false_and, ↓reduceIte]

/-- `ConditionHolds (cond ^^^ 1#4)` is the negation of `ConditionHolds cond` for `cond ∈ {Cond.hi, Cond.lt}`. -/
theorem condHolds_invert_hi_lt (cond : BitVec 4) (hc : cond = Cond.hi ∨ cond = Cond.lt) (s : ArmState) :
    ConditionHolds (cond ^^^ 1#4) s = !ConditionHolds cond s := by
  rcases hc with rfl | rfl
  · have h1 : Cond.hi ^^^ 1#4 = Cond.ls := by decide
    have ha : extractLsb' 1 3 Cond.hi = 0b100#3 := by decide
    have hb : ¬ (lsb Cond.hi 0 = 1#1) := by decide
    have hc' : extractLsb' 1 3 Cond.ls = 0b100#3 := by decide
    have hd : lsb Cond.ls 0 = 1#1 := by decide
    have he : Cond.ls ≠ 15#4 := by decide
    rw [h1]; simp only [ConditionHolds, ha, hb, hc', hd, he, ne_eq, not_false_eq_true, _root_.and_self, false_and, ↓reduceIte]
  · change ConditionHolds Cond.ge s = !ConditionHolds Cond.lt s
    simp [ConditionHolds, Cond.ge, Cond.lt, show lsb 10#4 0 = 0#1 by decide, show lsb 11#4 0 = 1#1 by decide]

/-! ### 2.4 Prefix bridge for patched images -/

-- This prefix is only a proof witness. Its underlying array contains
-- exactly the bytes preceding the patched instruction.
private def prefixBytes (b : ByteArray) (n : Nat) : ByteArray := ⟨b.data.extract 0 n⟩

private theorem prefixBytes_size (b : ByteArray) (n : Nat) (hn : n ≤ b.size) :
    (prefixBytes b n).size = n := by
  change (b.data.extract 0 n).size = n
  simp [Nat.min_eq_left hn]

private theorem byteArray_get!_extract_zero (b : ByteArray) (n i : Nat)
    (hn : n ≤ b.size) (hi : i < n) :
    (prefixBytes b n).get! i = b.get! i := by
  have h1 : i < (b.data.extract 0 n).size := by
    change i < (prefixBytes b n).size
    rw [prefixBytes_size b n hn]
    exact hi
  have h2 : i < b.data.size := Nat.lt_of_lt_of_le hi hn
  change (b.data.extract 0 n)[i]! = b.data[i]!
  rw [getElem!_pos _ i h1, getElem!_pos _ i h2, Array.getElem_extract]
  simp

/-- Build a fresh `CodeBuf` whose bytes equal `prefixBytes finalBuf (4 * wOff)`, bridging any
    disjoint `SliceAt finalBuf (4 * wOff) slice` directly to `CodeBuf.IsPrefix` for
    `Arm64CoreSpecs` emitters (`emitAddImm64DeltaToBuf_spec`, `emitMovImm64ToBuf_spec`)! -/
private theorem isPrefix_pushBytes_extract {finalBuf : ByteArray} {off : Nat} {slice : List UInt8}
    (hs : CodeBuf.SliceAt finalBuf off slice) :
    CodeBuf.IsPrefix (CodeBuf.pushBytes (prefixBytes finalBuf off) slice) finalBuf := by
  have hoffLe : off ≤ finalBuf.size := by have := hs.1; omega
  have hexSz : (prefixBytes finalBuf off).size = off := by
    exact prefixBytes_size _ _ hoffLe
  refine ⟨by rw [CodeBuf.pushBytes_size, hexSz]; exact hs.1, fun i hi => ?_⟩
  rw [CodeBuf.pushBytes_size, hexSz] at hi
  by_cases hlt : i < off
  · have hpre := CodeBuf.isPrefix_pushBytes (prefixBytes finalBuf off) slice
    rw [hpre.2 i (by rw [hexSz]; exact hlt)]
    exact (byteArray_get!_extract_zero finalBuf off i hoffLe hlt).symm
  · have hk : i - off < slice.length := by omega
    have hsub := CodeBuf.sliceAt_pushBytes (prefixBytes finalBuf off) slice
    rw [hexSz] at hsub
    have h1 := hsub.2 (i - off) hk
    have h2 := hs.2 (i - off) hk
    have hiEq : off + (i - off) = i := by omega
    rw [hiEq] at h1 h2
    exact h2.trans h1.symm

private theorem emitArm64Word_pushBytes (b : CodeBuf) (w : BitVec 32) :
    (b.emitArm64Word w).bytes = CodeBuf.pushBytes b.bytes (CodeBuf.u32LEBytes (UInt32.ofBitVec w)) := by
  rw [CodeBuf.emitArm64Word, CodeBuf.emitU32LE, CodeBuf.appendWord_eq_pushWord]
  rfl

/-- `emitMovImm64ToBuf` appends a `b`-independent byte list. -/
private theorem emitMovImm64ToBuf_pushBytes (rd : BitVec 5) (imm : UInt64) :
    ∃ ws : List UInt8,
      ∀ b' : CodeBuf, (emitMovImm64ToBuf b' rd imm).bytes = CodeBuf.pushBytes b'.bytes ws := by
  unfold emitMovImm64ToBuf; dsimp only
  split
  · exact ⟨_, fun b' => emitArm64Word_pushBytes b' _⟩
  · split
    · exact ⟨_, fun b' => by rw [emitArm64Word_pushBytes, emitArm64Word_pushBytes, CodeBuf.pushBytes_append]⟩
    · split
      · exact ⟨_, fun b' => emitArm64Word_pushBytes b' _⟩
      · split
        · exact ⟨_, fun b' => emitArm64Word_pushBytes b' _⟩
        · split
          · exact ⟨_, fun b' => emitArm64Word_pushBytes b' _⟩
          · let w0 := CodeBuf.u32LEBytes (UInt32.ofBitVec (encodeMovz64 rd (BitVec.ofNat 16 (imm.toNat % 65536)) 0#2))
            let w1 := if BitVec.ofNat 16 ((imm.toNat / 65536) % 65536) == 0#16 then []
                      else CodeBuf.u32LEBytes (UInt32.ofBitVec (encodeMovk64 rd (BitVec.ofNat 16 ((imm.toNat / 65536) % 65536)) 1#2))
            let w2 := if BitVec.ofNat 16 ((imm.toNat / 4294967296) % 65536) == 0#16 then []
                      else CodeBuf.u32LEBytes (UInt32.ofBitVec (encodeMovk64 rd (BitVec.ofNat 16 ((imm.toNat / 4294967296) % 65536)) 2#2))
            let w3 := if BitVec.ofNat 16 ((imm.toNat / 281474976710656) % 65536) == 0#16 then []
                      else CodeBuf.u32LEBytes (UInt32.ofBitVec (encodeMovk64 rd (BitVec.ofNat 16 ((imm.toNat / 281474976710656) % 65536)) 3#2))
            refine ⟨w0 ++ w1 ++ w2 ++ w3, fun b' => ?_⟩
            dsimp only [w0, w1, w2, w3]
            split <;> split <;> split <;>
              simp [emitArm64Word_pushBytes, CodeBuf.pushBytes_append]

/-- `emitAddImm64DeltaToBuf` appends a `b`-independent byte list. -/
private theorem emitAddImm64DeltaToBuf_pushBytes (rd rn : BitVec 5) (delta : Int32) :
    ∃ ws : List UInt8,
      ∀ b' : CodeBuf, (emitAddImm64DeltaToBuf b' rd rn delta).bytes = CodeBuf.pushBytes b'.bytes ws := by
  unfold emitAddImm64DeltaToBuf; dsimp only
  split
  · split
    · exact ⟨[], fun _ => rfl⟩
    · exact ⟨_, fun b' => emitArm64Word_pushBytes b' _⟩
  · split
    · exact ⟨_, fun b' => emitArm64Word_pushBytes b' _⟩
    · split
      · exact ⟨_, fun b' => emitArm64Word_pushBytes b' _⟩
      · obtain ⟨ws1, h1⟩ := emitMovImm64ToBuf_pushBytes xTmp1 (sext32To64 delta)
        exact ⟨ws1 ++ CodeBuf.u32LEBytes (UInt32.ofBitVec (encodeAddReg64 rd rn xTmp1)), fun b' => by
          rw [emitArm64Word_pushBytes, h1, CodeBuf.pushBytes_append]⟩

/-- Lift `emitAddImm64DeltaToBuf_spec` onto ANY patched `finalBuf` containing the emitted slice at
    word index `wOff` (`EmittedAt b (emitAddImm64DeltaToBuf b rd rn delta) finalBuf (4 * wOff)`). -/
theorem emitAddImm64DeltaToBuf_spec_at (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (rd rn : BitVec 5) (delta : Int32)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rn_t1 : rn ≠ xTmp1)
    (hem : EmittedAt b (emitAddImm64DeltaToBuf b rd rn delta) finalBuf (4 * wOff)) :
    Arm64StepSpec stepi_arm64_ext zones (measureAddImm64DeltaWords rd rn delta)
      (regBit rd.toNat ||| regBit xTmp1.toNat) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + measureAddImm64DeltaWords rd rn delta) ∧
        r (.GPR rd) s' = r (.GPR rn) s + (sext32To64 delta).toBitVec) := by
  obtain ⟨ws, hws⟩ := emitAddImm64DeltaToBuf_pushBytes rd rn delta
  have hszB : (emitAddImm64DeltaToBuf b rd rn delta).bytes.size - b.bytes.size = ws.length := by
    rw [hws b, CodeBuf.pushBytes_size]; omega
  have hsl : CodeBuf.SliceAt finalBuf (4 * wOff) ws := by
    refine ⟨by rw [← hszB]; exact hem.2.1, fun i hi => ?_⟩
    have h1 := hem.2.2 i (by omega)
    have h2 := (CodeBuf.sliceAt_pushBytes b.bytes ws).2 i hi
    rw [← hws b] at h2
    exact h1.trans h2
  have hoffLe : 4 * wOff ≤ finalBuf.size := by have := hsl.1; omega
  let b0 : CodeBuf := { bytes := prefixBytes finalBuf (4 * wOff), pcOffs := #[] }
  have hsz0 : b0.bytes.size = 4 * wOff := prefixBytes_size _ _ hoffLe
  have hpre0 : CodeBuf.IsPrefix (emitAddImm64DeltaToBuf b0 rd rn delta).bytes finalBuf := by
    rw [hws b0]; exact isPrefix_pushBytes_extract hsl
  exact emitAddImm64DeltaToBuf_spec zones base finalBuf b0 wOff rd rn delta h_rd h_rn h_rn_t1 hsz0 hpre0

/-- Lift `emitMovImm64ToBuf_spec` onto ANY patched `finalBuf` via `EmittedAt`. -/
theorem emitMovImm64ToBuf_spec_at (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (rd : BitVec 5) (imm : UInt64) (h_rd : rd ≠ 31#5)
    (hem : EmittedAt b (emitMovImm64ToBuf b rd imm) finalBuf (4 * wOff)) :
    Arm64StepSpec stepi_arm64_ext zones (measureMovImm64Words imm) (regBit rd.toNat) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun _ s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + measureMovImm64Words imm) ∧
        r (.GPR rd) s' = imm.toBitVec) := by
  obtain ⟨ws, hws⟩ := emitMovImm64ToBuf_pushBytes rd imm
  have hszB : (emitMovImm64ToBuf b rd imm).bytes.size - b.bytes.size = ws.length := by
    rw [hws b, CodeBuf.pushBytes_size]; omega
  have hsl : CodeBuf.SliceAt finalBuf (4 * wOff) ws := by
    refine ⟨by rw [← hszB]; exact hem.2.1, fun i hi => ?_⟩
    have h1 := hem.2.2 i (by omega)
    have h2 := (CodeBuf.sliceAt_pushBytes b.bytes ws).2 i hi
    rw [← hws b] at h2
    exact h1.trans h2
  have hoffLe : 4 * wOff ≤ finalBuf.size := by have := hsl.1; omega
  let b0 : CodeBuf := { bytes := prefixBytes finalBuf (4 * wOff), pcOffs := #[] }
  have hsz0 : b0.bytes.size = 4 * wOff := prefixBytes_size _ _ hoffLe
  have hpre0 : CodeBuf.IsPrefix (emitMovImm64ToBuf b0 rd imm).bytes finalBuf := by
    rw [hws b0]; exact isPrefix_pushBytes_extract hsl
  exact emitMovImm64ToBuf_spec zones base finalBuf b0 wOff rd imm h_rd hsz0 hpre0

/-- Single-word `fetch_inst` directly from `EmittedAt b (b.emitArm64Word w) finalBuf (4 * wOff)`. -/
theorem fetch_inst_of_emittedAt_word {s : ArmState} {base : BitVec 64} {finalBuf : ByteArray}
    {b : CodeBuf} {w : BitVec 32} {wOff : Nat}
    (hload : CodeBuf.LoadedArm64 s base finalBuf)
    (hem : EmittedAt b (b.emitArm64Word w) finalBuf (4 * wOff)) :
    fetch_inst (wordAddr base wOff) s = some w := by
  have hsz : (b.emitArm64Word w).bytes.size - b.bytes.size = 4 := by simp
  have hsl : CodeBuf.SliceAt finalBuf (4 * wOff) (CodeBuf.wordsToLEBytes [w]) := by
    have hself := CodeBuf.sliceAt_emitU32LE b (UInt32.ofBitVec w)
    refine ⟨by simpa [CodeBuf.wordsToLEBytes, CodeBuf.u32LEBytes, hsz] using hem.2.1, fun i hi => ?_⟩
    have hi4 : i < 4 := by simpa [CodeBuf.wordsToLEBytes, CodeBuf.u32LEBytes] using hi
    have h1 := hem.2.2 i (by omega)
    have h2 := hself.2 i (by simpa [CodeBuf.u32LEBytes] using hi4)
    simpa [CodeBuf.emitArm64Word, CodeBuf.wordsToLEBytes, List.append_nil] using h1.trans h2
  have hprog := CodeBuf.sliceAt_to_programLoadedAt hload hsl
  simpa [wordAddr] using hprog.fetch_zero

/-- Single-source `Arm64StepSpec` directly on `emitArm64SubSpanFlagsToBuf` across ALL 3 branches
    (`span < 4096`, 4 KiB-aligned `span < 16 MiB`, and arbitrary `span : UInt32`). -/
theorem emitArm64SubSpanFlagsToBuf_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (span : UInt32)
    (hem : EmittedAt b (emitArm64SubSpanFlagsToBuf b span) finalBuf (4 * wOff)) :
    Arm64StepSpec stepi_arm64_ext zones (measureArm64SubSpanWords span)
      (regBit xTmp2.toNat ||| regBit xTmp3.toNat ||| flagsBit) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + measureArm64SubSpanWords span) ∧
        r (.GPR xTmp3) s' = r (.GPR xTmp3) s - span.toUInt64.toBitVec ∧
        ConditionHolds Cond.cc s' = decide ((r (.GPR xTmp3) s).toNat < span.toNat)) := by
  unfold emitArm64SubSpanFlagsToBuf at hem
  unfold measureArm64SubSpanWords
  dsimp only at hem ⊢
  have hsubT3 : (((regBit xTmp3.toNat ||| flagsBit) &&&
      (regBit xTmp2.toNat ||| regBit xTmp3.toNat ||| flagsBit)) ==
      (regBit xTmp3.toNat ||| flagsBit)) = true := by decide
  have hspNat : span.toUInt64.toBitVec.toNat = span.toNat := by
    change span.toUInt64.toNat = span.toNat
    exact UInt32.toNat_toUInt64 span
  by_cases h1 : span.toNat < 4096
  · simp only [h1, ↓reduceIte] at hem ⊢
    have himm : BitVec.zeroExtend 64 (BitVec.ofNat 12 span.toNat) = span.toUInt64.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      rw [hspNat, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hsp := stepSpec_subsImm64_sh zones (wordAddr base wOff) xTmp3 xTmp3
      (BitVec.ofNat 12 span.toNat) 0#1 (by decide)
    simp only [↓reduceIte, himm] at hsp
    refine weakenRegs (hsp.conseq
      (fun s ⟨hl, hpc⟩ => ⟨hpc, fetch_inst_of_emittedAt_word hl hem⟩)
      (fun s s' _ ⟨hl, _⟩ hf ⟨hpc', hval, hcc⟩ =>
        ⟨loadedArm64_of_program_eq hl hf.prog, by rw [hpc', wordAddr_succ], hval,
         by rw [hcc, hspNat]⟩)) hsubT3
  · simp only [h1, ↓reduceIte] at hem ⊢
    by_cases h2 : (span.toNat % 4096 == 0 && decide (span.toNat / 4096 < 4096)) = true
    · simp only [h2, ↓reduceIte] at hem ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
      have himm : (BitVec.zeroExtend 64 (BitVec.ofNat 12 (span.toNat / 4096))) <<< 12 =
          span.toUInt64.toBitVec := by
        apply BitVec.eq_of_toNat_eq
        rw [hspNat, BitVec.toNat_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : span.toNat / 4096 < 2 ^ 12),
            Nat.mod_eq_of_lt (by omega : span.toNat / 4096 < 2 ^ 64), Nat.shiftLeft_eq]
        have hmul : span.toNat / 4096 * 2 ^ 12 = span.toNat := by omega
        rw [hmul, Nat.mod_eq_of_lt (by omega)]
      have hsp := stepSpec_subsImm64_sh zones (wordAddr base wOff) xTmp3 xTmp3
        (BitVec.ofNat 12 (span.toNat / 4096)) 1#1 (by decide)
      simp only [show ¬ ((1#1 : BitVec 1) = 0#1) by decide, ↓reduceIte, himm] at hsp
      refine weakenRegs (hsp.conseq
        (fun s ⟨hl, hpc⟩ => ⟨hpc, fetch_inst_of_emittedAt_word hl hem⟩)
        (fun s s' _ ⟨hl, _⟩ hf ⟨hpc', hval, hcc⟩ =>
          ⟨loadedArm64_of_program_eq hl hf.prog, by rw [hpc', wordAddr_succ], hval,
           by rw [hcc, hspNat]⟩)) hsubT3
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hem ⊢
      let b1 := emitMovImm64ToBuf b xTmp2 span.toUInt64
      have hsz1 : b1.bytes.size - b.bytes.size = 4 * measureMovImm64Words span.toUInt64 := by
        simp [b1]
      obtain ⟨hem1, hem2⟩ := emittedAt_split (isPrefix_emitMovImm64ToBuf b xTmp2 span.toUInt64).1
        (isPrefix_emitArm64Word b1 _) hem
      rw [hsz1, show 4 * wOff + 4 * measureMovImm64Words span.toUInt64 =
            4 * (wOff + measureMovImm64Words span.toUInt64) by omega] at hem2
      have sp1 := emitMovImm64ToBuf_spec_at zones base finalBuf b wOff xTmp2 span.toUInt64 (by decide) hem1
      have sp2 := (stepSpec_subsReg64 zones (wordAddr base (wOff + measureMovImm64Words span.toUInt64))
          xTmp3 xTmp3 xTmp2 (by decide) (by decide) (by decide)).conseq
        (Pre' := fun s => CodeBuf.LoadedArm64 s base finalBuf ∧
          r .PC s = wordAddr base (wOff + measureMovImm64Words span.toUInt64))
        (Post' := fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
          r .PC s' = wordAddr base (wOff + measureMovImm64Words span.toUInt64 + 1) ∧
          r (.GPR xTmp3) s' = r (.GPR xTmp3) s - r (.GPR xTmp2) s ∧
          ConditionHolds Cond.cs s' = decide (r (.GPR xTmp2) s ≤ r (.GPR xTmp3) s))
        (fun s ⟨hl, hpc⟩ => ⟨hpc, fetch_inst_of_emittedAt_word hl hem2⟩)
        (fun s s' _ ⟨hl, _⟩ hf ⟨hpc', hval, _, hcs⟩ =>
          ⟨loadedArm64_of_program_eq hl hf.prog, by rw [hpc', wordAddr_succ], hval, hcs⟩)
      have hor : (regBit xTmp2.toNat ||| (regBit xTmp3.toNat ||| flagsBit)) =
          (regBit xTmp2.toNat ||| regBit xTmp3.toNat ||| flagsBit) := by decide
      rw [← hor]
      refine Arm64StepSpec.seq sp1 sp2 (fun _ _ _ _ _ h => ⟨h.1, h.2.1⟩) ?_
      intro s s1 s2 _ _ hf1 h1p _ h2p
      obtain ⟨_, _, ht2⟩ := h1p
      obtain ⟨hl2, hpc2, hval2, hcs2⟩ := h2p
      have ht3_1 : r (.GPR xTmp3) s1 = r (.GPR xTmp3) s := hf1.gpr xTmp3 (by decide)
      rw [ht2, ht3_1] at hval2 hcs2
      have hcc2 : ConditionHolds Cond.cc s2 = decide ((r (.GPR xTmp3) s).toNat < span.toNat) := by
        rw [condHolds_cc_eq_not_cs, hcs2]
        by_cases hlt : (r (.GPR xTmp3) s).toNat < span.toNat
        · have hnotle : ¬ (span.toUInt64.toBitVec ≤ r (.GPR xTmp3) s) := by
            rw [BitVec.le_def, hspNat]; omega
          simp only [decide_eq_true hlt, decide_eq_false hnotle]; rfl
        · have hle : span.toUInt64.toBitVec ≤ r (.GPR xTmp3) s := by
            rw [BitVec.le_def, hspNat]; omega
          simp only [decide_eq_false hlt, decide_eq_true hle]; rfl
      exact ⟨hl2, by rw [hpc2, Nat.add_assoc], hval2, hcc2⟩

/-! ### 2.5 Full `LNSym` WP Proof: `emitArm64IndexedWinGuard_spec` -/

/-- Memory predicate asserting that the 5-entry `(adj_base, eff_len)` table for `writable`
    resides at `[x29 + tblOff .. x29 + tblOff + 80)` inside ARMv8-A state `s` (anchored at
    permanent entry frame pointer `x29`, valid across all call depths!). -/
def Arm64IndexedTableLoaded (ver : Version) (cfg : AgaveConfig) (arena : NativeArena)
    (m : GuestMem) (writable : Bool) (tblOff : Nat) (s : ArmState) : Prop :=
  ∀ tag : Nat, tag ≤ 4 →
    let entry := mkRegionTableEntry ver cfg arena m writable tag
    let full := read_mem_bytes 16 (r (.GPR 29#5) s + BitVec.ofNat 64 (tblOff + tag * 16)) s
    (entry.effLen ≠ 0 → BitVec.extractLsb' 0 64 full = entry.adjBase) ∧
    BitVec.extractLsb' 64 64 full = entry.effLen.toBitVec

/-- Preservation of `Arm64IndexedTableLoaded` across any pure (`zoneMod = 0`) `Arm64Frame`
    that does not modify `x29` (`FP`). -/
theorem arm64IndexedTableLoaded_of_frame {ver : Version} {cfg : AgaveConfig} {arena : NativeArena}
    {m : GuestMem} {writable : Bool} {tblOff : Nat} {zones : ZoneMap} {rMod : UInt32}
    {s s' : ArmState} (hf : Arm64Frame zones rMod 0 s s')
    (h29 : ((rMod &&& regBit 29) == 0) = true)
    (htbl : Arm64IndexedTableLoaded ver cfg arena m writable tblOff s) :
    Arm64IndexedTableLoaded ver cfg arena m writable tblOff s' := by
  intro tag htag
  have h := htbl tag htag
  rw [hf.gpr 29#5 h29, read_mem_bytes_eq_of_mem_eq hf.mem_eq_of_pure]
  exact h

/-- Resolved conditional branch placement in a `patchArm64Word`-patched `finalBuf` for
    `emitBcondToTarget b cond missTarget near` at word offset `wOff` targeting word `missW`. -/
def Arm64PatchedBcondAt (finalBuf : ByteArray) (wOff missW : Nat) (cond : BitVec 4) (near : Bool) : Prop :=
  if near then
    CodeBuf.SliceAt finalBuf (4 * wOff)
      (CodeBuf.wordsToLEBytes
        [(patchArm64Word (UInt32.ofBitVec (encodeBcond cond 0#19)) fixupBcond19 (4 * wOff) (4 * missW)).toBitVec]) ∧
    -(2 ^ 18 : Int) ≤ (missW : Int) - (wOff : Int) ∧ (missW : Int) - (wOff : Int) < 2 ^ 18
  else
    CodeBuf.SliceAt finalBuf (4 * wOff) (CodeBuf.wordsToLEBytes [encodeBcond (cond ^^^ 1#4) 2#19]) ∧
    CodeBuf.SliceAt finalBuf (4 * (wOff + 1))
      (CodeBuf.wordsToLEBytes
        [(patchArm64Word (UInt32.ofBitVec (encodeB 0#26)) fixupB26 (4 * (wOff + 1)) (4 * missW)).toBitVec]) ∧
    -(2 ^ 25 : Int) ≤ (missW : Int) - ((wOff + 1 : Nat) : Int) ∧
    (missW : Int) - ((wOff + 1 : Nat) : Int) < 2 ^ 25

/-- Execute a patched `emitBcondToTarget` (`near = true` or `near = false`):
    - If `ConditionHolds cond s = true`: lands on `wordAddr base missW` in `1` (near) or `2` (far) steps!
    - If `ConditionHolds cond s = false`: lands on `wordAddr base (wOff + measureBcondWords near)` in `1` step! -/
theorem arm64PatchedBcond_exec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (wOff missW : Nat) (cond : BitVec 4) (hc : cond = Cond.hi ∨ cond = Cond.lt) (near : Bool)
    (s : ArmState)
    (hbr : Arm64PatchedBcondAt finalBuf wOff missW cond near)
    (hload : CodeBuf.LoadedArm64 s base finalBuf)
    (herr : r .ERR s = .None) (hpc : r .PC s = wordAddr base wOff) :
    let k := if ConditionHolds cond s then (if near then 1 else 2) else 1
    Arm64Wp stepi_arm64_ext zones k 0 0
      (fun s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = if ConditionHolds cond s then wordAddr base missW
                   else wordAddr base (wOff + measureBcondWords near)) s := by
  have fetchOfSlice : ∀ (st : ArmState) (wo : Nat) (w : BitVec 32),
      CodeBuf.LoadedArm64 st base finalBuf →
      CodeBuf.SliceAt finalBuf (4 * wo) (CodeBuf.wordsToLEBytes [w]) →
      fetch_inst (wordAddr base wo) st = some w := fun st wo w hl hsl => by
    simpa [wordAddr] using (CodeBuf.sliceAt_to_programLoadedAt hl hsl).fetch_zero
  cases near with
  | true =>
    obtain ⟨hsl, hlo, hhi⟩ := hbr
    have hsp := stepSpec_bcond_patched zones base cond wOff missW hlo hhi
    dsimp only [measureBcondWords]
    cases hcond : ConditionHolds cond s with
    | true =>
      simp only [↓reduceIte]
      refine Arm64Wp.of_spec hsp herr ⟨hpc, fetchOfSlice s wOff _ hload hsl⟩ ?_
      intro s' hf hpc'
      exact ⟨loadedArm64_of_program_eq hload hf.prog, by simpa [hcond] using hpc'⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Arm64Wp.of_spec hsp herr ⟨hpc, fetchOfSlice s wOff _ hload hsl⟩ ?_
      intro s' hf hpc'
      exact ⟨loadedArm64_of_program_eq hload hf.prog, by simpa [hcond] using hpc'⟩
  | false =>
    obtain ⟨hsl1, hsl2, hlo, hhi⟩ := hbr
    have hinv : ConditionHolds (cond ^^^ 1#4) s = !ConditionHolds cond s :=
      condHolds_invert_hi_lt cond hc s
    have hsp1 := stepSpec_bcond zones (wordAddr base wOff) (cond ^^^ 1#4) 2#19
    have h2 : wordAddr base wOff + BitVec.signExtend 64 (2#19 ++ 0b00#2) = wordAddr base (wOff + 2) := by
      have h8 : BitVec.signExtend 64 (2#19 ++ 0b00#2) = 8#64 := by decide
      rw [h8, wordAddr, wordAddr, BitVec.add_assoc]
      congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    dsimp only [measureBcondWords]
    cases hcond : ConditionHolds cond s with
    | true =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hinvF : ConditionHolds (cond ^^^ 1#4) s = false := by rw [hinv, hcond]; rfl
      refine Arm64Wp.step_weaken hsp1 herr ⟨hpc, fetchOfSlice s wOff _ hload hsl1⟩
        (k₂ := 1) (m₂ := 0) (z₂ := 0) (by omega) (by decide) (by decide) ?_
      intro s1 hf1 hpc1
      have hl1 := loadedArm64_of_program_eq hload hf1.prog
      have hpc1' : r .PC s1 = wordAddr base (wOff + 1) := by
        simpa [hinvF, wordAddr_succ] using hpc1
      have hsp2 := stepSpec_b_patched zones base (UInt32.ofBitVec (encodeB 0#26)) (wOff + 1) missW hlo hhi
      refine Arm64Wp.of_spec hsp2 hf1.err ⟨hpc1', fetchOfSlice s1 (wOff + 1) _ hl1 hsl2⟩ ?_
      intro s2 hf2 hpc2
      exact ⟨loadedArm64_of_program_eq hl1 hf2.prog, hpc2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hinvT : ConditionHolds (cond ^^^ 1#4) s = true := by rw [hinv, hcond]; rfl
      refine Arm64Wp.of_spec hsp1 herr ⟨hpc, fetchOfSlice s wOff _ hload hsl1⟩ ?_
      intro s' hf hpc'
      exact ⟨loadedArm64_of_program_eq hload hf.prog, by simp only [hpc', hinvT, ↓reduceIte, h2]⟩

/-- Intermediate `CodeBuf` checkpoints along `emitArm64IndexedWinGuard` (purely for naming the
    exact emitted slices in `Arm64IndexedWinGuardLoaded`). -/
def arm64IdxGuardBufs (b : CodeBuf) (g : WindowGuardPlan) (tblOff : Nat) (missTarget : UInt32)
    (near : Bool) : CodeBuf × CodeBuf × CodeBuf × CodeBuf × CodeBuf × CodeBuf × CodeBuf × CodeBuf × CodeBuf :=
  let wReg := winRegOf g.winSlot
  let b1 := emitAddImm64DeltaToBuf b wReg (gprOf g.baseReg) g.minOff
  let b2 := b1.emitArm64Word (encodeLsrImm64 xTmp1 wReg 32#6)
  let b3 := b2.emitArm64Word (Arm64Emit.encodeCmpImm64 xTmp1 4#12)
  let b4 := emitBcondToTarget b3 Cond.hi missTarget near
  let b5 := b4.emitArm64Word (encodeAddReg64 xTmp2 29#5 xTmp1 0#2 4#6)
  let b6 := b5.emitArm64Word (encodeLdp64Signed xTmp1 xTmp3 xTmp2 (BitVec.ofNat 7 (tblOff / 8)))
  let b7 := emitArm64SubSpanFlagsToBuf b6 g.span
  let b8 := b7.emitArm64Word (encodeCmpUxtw xTmp3 wReg)
  let b9 := emitBcondToTarget b8 Cond.lt missTarget near
  (b1, b2, b3, b4, b5, b6, b7, b8, b9)

/-- Single-source placement of `emitArm64IndexedWinGuard b g tblOff missTarget near` inside a
    patched final ARMv8-A image `finalBuf` starting at word offset `wOff` with both conditional
    exit branches patched to word offset `missW`. -/
structure Arm64IndexedWinGuardLoaded (finalBuf : ByteArray) (b : CodeBuf) (wOff missW : Nat)
    (g : WindowGuardPlan) (tblOff : Nat) (missTarget : UInt32) (near : Bool) : Prop where
  emDelta : EmittedAt b (arm64IdxGuardBufs b g tblOff missTarget near).1 finalBuf (4 * wOff)
  emLsr   : EmittedAt (arm64IdxGuardBufs b g tblOff missTarget near).1
              (arm64IdxGuardBufs b g tblOff missTarget near).2.1
              finalBuf (4 * (wOff + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff))
  emCmp4  : EmittedAt (arm64IdxGuardBufs b g tblOff missTarget near).2.1
              (arm64IdxGuardBufs b g tblOff missTarget near).2.2.1
              finalBuf (4 * (wOff + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff + 1))
  br1     : Arm64PatchedBcondAt finalBuf (wOff + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff + 2) missW Cond.hi near
  emAddSh : EmittedAt (arm64IdxGuardBufs b g tblOff missTarget near).2.2.2.1
              (arm64IdxGuardBufs b g tblOff missTarget near).2.2.2.2.1
              finalBuf (4 * (wOff + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff + 2 + measureBcondWords near))
  emLdp   : EmittedAt (arm64IdxGuardBufs b g tblOff missTarget near).2.2.2.2.1
              (arm64IdxGuardBufs b g tblOff missTarget near).2.2.2.2.2.1
              finalBuf (4 * (wOff + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff + 3 + measureBcondWords near))
  emSub   : EmittedAt (arm64IdxGuardBufs b g tblOff missTarget near).2.2.2.2.2.1
              (arm64IdxGuardBufs b g tblOff missTarget near).2.2.2.2.2.2.1
              finalBuf (4 * (wOff + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff + 4 + measureBcondWords near))
  emCmpR  : EmittedAt (arm64IdxGuardBufs b g tblOff missTarget near).2.2.2.2.2.2.1
              (arm64IdxGuardBufs b g tblOff missTarget near).2.2.2.2.2.2.2.1
              finalBuf (4 * (wOff + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff + 4 + measureBcondWords near + measureArm64SubSpanWords g.span))
  br2     : Arm64PatchedBcondAt finalBuf (wOff + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff + 5 + measureBcondWords near + measureArm64SubSpanWords g.span) missW Cond.lt near
  emAddW  : EmittedAt (arm64IdxGuardBufs b g tblOff missTarget near).2.2.2.2.2.2.2.2
              ((arm64IdxGuardBufs b g tblOff missTarget near).2.2.2.2.2.2.2.2.emitArm64Word
                (encodeAddReg64 (winRegOf g.winSlot) (winRegOf g.winSlot) xTmp1))
              finalBuf (4 * (wOff + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff + 5 + 2 * measureBcondWords near + measureArm64SubSpanWords g.span))


/-- The concrete extended compare uses a non-SP length and either window register. -/
theorem stepSpec_cmpWindow (zones : ZoneMap) (addr : BitVec 64) (slot : UInt8) :
    Arm64StepSpec stepi_arm64_ext zones 1 flagsBit 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeCmpUxtw xTmp3 (winRegOf slot)))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        ConditionHolds Cond.lt s' = decide ((r (.GPR xTmp3) s).toInt <
          (((r (.GPR (winRegOf slot)) s).setWidth 32).setWidth 64).toInt)) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have he : stepi_arm64_ext s =
        write_pstate (AddWithCarry (r (.GPR xTmp3) s)
          (~~~(((r (.GPR (winRegOf slot)) s).setWidth 32).setWidth 64)) 1#1).snd
            (w .PC (addr + 4#64) s) := by
      have hw : winRegOf slot = xWin0 ∨ winRegOf slot = xWin1 := by
        unfold winRegOf; split <;> simp
      rcases hw with h | h <;> rw [h] at hf ⊢ <;>
        simp only [stepi_arm64_ext, read_err, read_pc, herr, hpc, hf] <;> rfl
    rw [he]
    refine ⟨arm64Frame_write_pstate_w_pc zones _ _ herr, ?_, ?_⟩
    · rw [r_pc_write_pstate, r_of_w_same]
    · exact conditionHolds_cmp_eq_evalJcc64 .slt (by decide) _ _ _

theorem signedWindowMiss (len : UInt64) (span : UInt32) (off : BitVec 32)
    (hl : len.toNat ≤ 2 ^ 32) :
    decide ((len.toBitVec - span.toUInt64.toBitVec).toInt < (off.setWidth 64).toInt) =
      decide (len.toNat < span.toNat + off.toNat) := by
  trjitt_bv_arith


/-- Register footprint of `emitArm64IndexedWinGuard`: modifies ONLY `winRegOf slot`,
    `xTmp1`, `xTmp2`, `xTmp3`, and NZCV — leaving ALL 11 guest GPRs, sibling window reg,
    `xCtx`, `xCu`, `xFrameTop`, `xCallDepth`, `x30`, and `SP` 100% untouched! -/
@[inline] def arm64IndexedWinGuardMask (slot : UInt8) : UInt32 :=
  regBit (winRegOf slot).toNat ||| regBit xTmp1.toNat ||| regBit xTmp2.toNat |||
  regBit xTmp3.toNat ||| flagsBit

/-- Every guest GPR `r0..r10`, `xCu`, `xFrameTop`, `xCtx`, and the sibling window register are
    bitmask-disjoint from `arm64IndexedWinGuardMask`. -/
theorem arm64IndexedWinGuardMask_disj_gprOf {r : UInt8} (hr : r.toNat < 11) (slot : UInt8) :
    ((arm64IndexedWinGuardMask slot &&& regBit (gprOf r).toNat) == 0) = true := by
  unfold arm64IndexedWinGuardMask winRegOf
  split
  · exact forall_reg11_bool
      (P := fun x => ((regBit xWin0.toNat ||| regBit xTmp1.toNat ||| regBit xTmp2.toNat |||
        regBit xTmp3.toNat ||| flagsBit) &&& regBit (gprOf x).toNat) == 0) (by decide) hr
  · exact forall_reg11_bool
      (P := fun x => ((regBit xWin1.toNat ||| regBit xTmp1.toNat ||| regBit xTmp2.toNat |||
        regBit xTmp3.toNat ||| flagsBit) &&& regBit (gprOf x).toNat) == 0) (by decide) hr

theorem arm64IndexedWinGuardMask_disj_xCu (slot : UInt8) :
    ((arm64IndexedWinGuardMask slot &&& regBit xCu.toNat) == 0) = true := by
  unfold arm64IndexedWinGuardMask winRegOf; split <;> decide

theorem arm64IndexedWinGuardMask_disj_xFrameTop (slot : UInt8) :
    ((arm64IndexedWinGuardMask slot &&& regBit xFrameTop.toNat) == 0) = true := by
  unfold arm64IndexedWinGuardMask winRegOf; split <;> decide

theorem arm64IndexedWinGuardMask_disj_xCtx (slot : UInt8) :
    ((arm64IndexedWinGuardMask slot &&& regBit xCtx.toNat) == 0) = true := by
  unfold arm64IndexedWinGuardMask winRegOf; split <;> decide

theorem arm64IndexedWinGuardMask_disj_x29 (slot : UInt8) :
    ((arm64IndexedWinGuardMask slot &&& regBit 29) == 0) = true := by
  unfold arm64IndexedWinGuardMask winRegOf; split <;> decide

theorem arm64IndexedWinGuardMask_disj_sibling (slot : UInt8) :
    ((arm64IndexedWinGuardMask slot &&& regBit (if slot == 0 then xWin1 else xWin0).toNat) == 0) = true := by
  unfold arm64IndexedWinGuardMask winRegOf
  cases h : (slot == 0) <;> simp <;> decide

/-- Preservation of `Arm64RegRel vm` across `arm64IndexedWinGuardMask`. -/
theorem arm64RegRel_of_indexedGuardFrame {zones : ZoneMap} {vm : VmState} {slot : UInt8}
    {s s' : ArmState} (hf : Arm64Frame zones (arm64IndexedWinGuardMask slot) 0 s s')
    (hrel : Arm64RegRel vm s) : Arm64RegRel vm s' := by
  refine ⟨hf.err, hrel.2.1, fun reg => ?_⟩
  have hregU8 : reg.val.toUInt8.toNat = reg.val := by
    simp [Nat.toUInt8, Nat.mod_eq_of_lt (by omega : reg.val < 256)]
  have hd := arm64IndexedWinGuardMask_disj_gprOf (r := reg.val.toUInt8) (by rw [hregU8]; exact reg.isLt) slot
  have hcast : gprOf reg.val.toUInt8 = sbpfGpr reg.val := by
    unfold gprOf; rw [hregU8]
  rw [hcast] at hd
  rw [hf.gpr (sbpfGpr reg.val) hd]
  exact hrel.2.2 reg

/-- Helper: `(a >>> 32) <<< 4 = BitVec.ofNat 64 (tag * 16)` when `tag ≤ 4`. -/
private theorem tag_shl4_eq_mul16 (tag : BitVec 64) (_ht : tag.toNat ≤ 4) :
    tag <<< 4 = BitVec.ofNat 64 (tag.toNat * 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]

/-- **Full `LNSym` / `stepi_arm64_ext` Specification of `emitArm64IndexedWinGuard`:**
    Proves directly on the production ARMv8-A indexed `WinGuard` (zero mirror functions, zero
    4-region branch waterfall) that:
    - On fast-path HIT (`indexedWinHits`): lands at `wOff + measureArm64IndexedWinGuardWords g near`
      with `r (.GPR wReg) s' = host_ptr + off32` and full `CheckedWinPtrValid` (`WinValid` for
      `[minOff, minOff + span)`), while preserving ALL 11 guest GPRs (`Arm64RegRel`), `xCu`,
      `xFrameTop`, `xCtx`, sibling window reg, `SP`, `GuestMemMapped`, and `Arm64IndexedTableLoaded`!
    - On MISS (`¬ indexedWinHits`, i.e., `tag > 4` or `eff_len < span` or `off32 > eff_len - span`):
      branches cleanly to `wordAddr base missW` (`slow_or_deopt`) with `wReg = winStart` and ALL
      guest GPRs, `xCu`, `xFrameTop`, `xCtx`, sibling window reg, `SP`, and `GuestMemMapped` intact! -/
theorem emitArm64IndexedWinGuard_spec (zones : ZoneMap) (ver : Version) (cfg : AgaveConfig)
    (arena : NativeArena) (vm : VmState) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff missW : Nat) (g : WindowGuardPlan) (tblOff : Nat)
    (missTarget : UInt32) (near : Bool) (s : ArmState)
    (hreg : g.baseReg.toNat < 11)
    (hspanPos : 0 < g.span.toNat)
    (htblOff : tblOff = 0 ∨ tblOff = 80)
    (hbands : CanonicalRegionBands vm.mem)
    (hrel : Arm64RegRel vm s)
    (hmem : GuestMemMapped arena vm.mem s)
    (htbl : Arm64IndexedTableLoaded ver cfg arena vm.mem g.writable tblOff s)
    (hcode : Arm64IndexedWinGuardLoaded finalBuf b wOff missW g tblOff missTarget near)
    (hload : CodeBuf.LoadedArm64 s base finalBuf)
    (hpc : r .PC s = wordAddr base wOff) :
    let winStart := vm.getReg g.baseReg + sext32To64 g.minOff
    ∃ k : Nat,
      let s' := runSteps stepi_arm64_ext k s
      Arm64Frame zones (arm64IndexedWinGuardMask g.winSlot) 0 s s' ∧
      CodeBuf.LoadedArm64 s' base finalBuf ∧
      Arm64RegRel vm s' ∧
      GuestMemMapped arena vm.mem s' ∧
      Arm64IndexedTableLoaded ver cfg arena vm.mem g.writable tblOff s' ∧
      r (.GPR xCu) s' = r (.GPR xCu) s ∧
      r (.GPR xFrameTop) s' = r (.GPR xFrameTop) s ∧
      r (.GPR 31#5) s' = r (.GPR 31#5) s ∧
      (indexedWinHits ver cfg arena vm.mem g winStart →
        r .PC s' = wordAddr base (wOff + measureArm64IndexedWinGuardWords g near) ∧
        CheckedWinPtrValid arena vm g (r (.GPR (winRegOf g.winSlot)) s')) ∧
      (¬ indexedWinHits ver cfg arena vm.mem g winStart →
        r .PC s' = wordAddr base missW ∧
        r (.GPR (winRegOf g.winSlot)) s' = winStart.toBitVec) := by
  dsimp only
  let wReg := winRegOf g.winSlot
  let winStart : UInt64 := vm.getReg g.baseReg + sext32To64 g.minOff
  let tag : Nat := (winStart.toBitVec >>> 32).toNat
  let off32 : Nat := (winStart.toBitVec.setWidth 32).toNat
  let entry := mkRegionTableEntry ver cfg arena vm.mem g.writable tag
  let mask := arm64IndexedWinGuardMask g.winSlot
  let nDelta := measureAddImm64DeltaWords wReg (gprOf g.baseReg) g.minOff
  let nBr := measureBcondWords near
  let nSub := measureArm64SubSpanWords g.span
  -- Helper: finish any intermediate `Arm64Wp` with frame mask `m ⊆ mask` and zone `0` into the existential goal.
  have finish : ∀ {k : Nat} {m : UInt32}
      (hm : ((m &&& mask) == m) = true)
      (hwp : Arm64Wp stepi_arm64_ext zones k m 0 (fun s' =>
        CodeBuf.LoadedArm64 s' base finalBuf ∧
        (indexedWinHits ver cfg arena vm.mem g winStart →
          r .PC s' = wordAddr base (wOff + measureArm64IndexedWinGuardWords g near) ∧
          CheckedWinPtrValid arena vm g (r (.GPR wReg) s')) ∧
        (¬ indexedWinHits ver cfg arena vm.mem g winStart →
          r .PC s' = wordAddr base missW ∧
          r (.GPR wReg) s' = winStart.toBitVec)) s),
      ∃ k' : Nat,
        let s' := runSteps stepi_arm64_ext k' s
        Arm64Frame zones mask 0 s s' ∧
        CodeBuf.LoadedArm64 s' base finalBuf ∧
        Arm64RegRel vm s' ∧
        GuestMemMapped arena vm.mem s' ∧
        Arm64IndexedTableLoaded ver cfg arena vm.mem g.writable tblOff s' ∧
        r (.GPR xCu) s' = r (.GPR xCu) s ∧
        r (.GPR xFrameTop) s' = r (.GPR xFrameTop) s ∧
        r (.GPR 31#5) s' = r (.GPR 31#5) s ∧
        (indexedWinHits ver cfg arena vm.mem g winStart →
          r .PC s' = wordAddr base (wOff + measureArm64IndexedWinGuardWords g near) ∧
          CheckedWinPtrValid arena vm g (r (.GPR wReg) s')) ∧
        (¬ indexedWinHits ver cfg arena vm.mem g winStart →
          r .PC s' = wordAddr base missW ∧
          r (.GPR wReg) s' = winStart.toBitVec) := by
    intro k m hm ⟨hf, hl', hhit', hmiss'⟩
    have hfw : Arm64Frame zones mask 0 s (runSteps stepi_arm64_ext k s) := hf.weaken hm (by decide)
    exact ⟨k, hfw, hl', arm64RegRel_of_indexedGuardFrame hfw hrel,
           hfw.preserve_guestMemMapped_pure hmem,
           arm64IndexedTableLoaded_of_frame hfw (arm64IndexedWinGuardMask_disj_x29 g.winSlot) htbl,
           hfw.gpr xCu (arm64IndexedWinGuardMask_disj_xCu g.winSlot),
           hfw.gpr xFrameTop (arm64IndexedWinGuardMask_disj_xFrameTop g.winSlot),
           hfw.sp, hhit', hmiss'⟩
  -- Mask subset lemmas (decidable over `g.winSlot == 0` split)
  have hm_delta : (((regBit wReg.toNat ||| regBit xTmp1.toNat) &&& mask) ==
      (regBit wReg.toNat ||| regBit xTmp1.toNat)) = true := by
    dsimp only [mask, arm64IndexedWinGuardMask, wReg, winRegOf]; split <;> decide
  have hm_t1 : ((regBit xTmp1.toNat &&& mask) == regBit xTmp1.toNat) = true := by
    dsimp only [mask, arm64IndexedWinGuardMask, wReg, winRegOf]; split <;> decide
  have hm_t2 : ((regBit xTmp2.toNat &&& mask) == regBit xTmp2.toNat) = true := by
    dsimp only [mask, arm64IndexedWinGuardMask, wReg, winRegOf]; split <;> decide
  have hm_fl : ((flagsBit &&& mask) == flagsBit) = true := by
    dsimp only [mask, arm64IndexedWinGuardMask, wReg, winRegOf]; split <;> decide
  have hm_t13 : (((regBit xTmp1.toNat ||| regBit xTmp3.toNat) &&& mask) ==
      (regBit xTmp1.toNat ||| regBit xTmp3.toNat)) = true := by
    dsimp only [mask, arm64IndexedWinGuardMask, wReg, winRegOf]; split <;> decide
  have hm_sub : (((regBit xTmp2.toNat ||| regBit xTmp3.toNat ||| flagsBit) &&& mask) ==
      (regBit xTmp2.toNat ||| regBit xTmp3.toNat ||| flagsBit)) = true := by
    dsimp only [mask, arm64IndexedWinGuardMask, wReg, winRegOf]; split <;> decide
  have hm_w : ((regBit wReg.toNat &&& mask) == regBit wReg.toNat) = true := by
    dsimp only [mask, arm64IndexedWinGuardMask, wReg, winRegOf]; split <;> decide
  have hwReg_ne_t1 : wReg ≠ xTmp1 := winRegOf_ne_xTmp1 g.winSlot
  have hwReg_ne_t2 : wReg ≠ xTmp2 := winRegOf_ne_xTmp2 g.winSlot
  have hwReg_ne_t3 : wReg ≠ xTmp3 := winRegOf_ne_xTmp3 g.winSlot
  have hwReg_ne_31 : wReg ≠ 31#5 := winRegOf_ne_31 g.winSlot
  -- Base register value at `s`
  have hbaseVal : r (.GPR (gprOf g.baseReg)) s = (vm.getReg g.baseReg).toBitVec := by
    have hr := arm64RegRel_read hrel hreg
    unfold gprOf; rw [hr]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (vm.getReg g.baseReg).toBitVec.isLt
  -- Helper to chain same-mask zero-zone WP steps cleanly
  have bindMask : ∀ {k₁ k₂ : Nat} {Q₁ Q₂ : ArmState → Prop},
      Arm64Wp stepi_arm64_ext zones k₁ mask 0 Q₁ s →
      (∀ s₁, Arm64Frame zones mask 0 s s₁ → Q₁ s₁ →
        Arm64Wp stepi_arm64_ext zones k₂ mask 0 Q₂ s₁) →
      Arm64Wp stepi_arm64_ext zones (k₁ + k₂) mask 0 Q₂ s :=
    fun wp k => Arm64Wp.weaken (Arm64Wp.bind wp k) (by simp) (by decide) (fun _ _ h => h)
  -- Step 1: `emitAddImm64DeltaToBuf` -> `wReg := winStart`
  have sp1 := emitAddImm64DeltaToBuf_spec_at zones base finalBuf b wOff wReg (gprOf g.baseReg) g.minOff
    hwReg_ne_31 (gprOf_ne_31 hreg) (gprOf_ne_xTmp1 hreg) hcode.emDelta
  have wp1 : Arm64Wp stepi_arm64_ext zones nDelta mask 0
      (fun s1 => CodeBuf.LoadedArm64 s1 base finalBuf ∧
        r .PC s1 = wordAddr base (wOff + nDelta) ∧
        r (.GPR wReg) s1 = winStart.toBitVec) s :=
    Arm64Wp.weaken
      (Arm64Wp.of_spec sp1 hrel.1 ⟨hload, hpc⟩ fun _ _ h => h)
      hm_delta (by decide) fun s1 _ ⟨hl1, hpc1, hw1⟩ =>
        ⟨hl1, hpc1, by rw [hw1, hbaseVal]; rfl⟩
  -- Step 2: `LSR xTmp1, wReg, #32`
  have wp2 : Arm64Wp stepi_arm64_ext zones (nDelta + 1) mask 0
      (fun s2 => CodeBuf.LoadedArm64 s2 base finalBuf ∧
        r .PC s2 = wordAddr base (wOff + nDelta + 1) ∧
        r (.GPR wReg) s2 = winStart.toBitVec ∧
        r (.GPR xTmp1) s2 = winStart.toBitVec >>> 32) s := by
    refine bindMask wp1 fun s1 hf1 ⟨hl1, hpc1, hw1⟩ => ?_
    refine Arm64Wp.weaken
      (Arm64Wp.of_spec (stepSpec_lsrImm64 zones (wordAddr base (wOff + nDelta)) xTmp1 wReg 32#6
          (by decide) hwReg_ne_31) hf1.err ⟨hpc1, fetch_inst_of_emittedAt_word hl1 hcode.emLsr⟩
        fun s2 hf2 ⟨hpc2, ht1⟩ =>
          ⟨loadedArm64_of_program_eq hl1 hf2.prog, by rw [hpc2, wordAddr_succ],
           by rw [hf2.gpr wReg (regBit_disj_of_ne hwReg_ne_t1.symm), hw1],
           by rw [ht1, hw1]; rfl⟩)
      hm_t1 (by decide) (fun _ _ h => h)
  -- Step 3: `CMP xTmp1, #4`
  have wp3 : Arm64Wp stepi_arm64_ext zones (nDelta + 1 + 1) mask 0
      (fun s3 => CodeBuf.LoadedArm64 s3 base finalBuf ∧
        r .PC s3 = wordAddr base (wOff + nDelta + 2) ∧
        r (.GPR wReg) s3 = winStart.toBitVec ∧
        r (.GPR xTmp1) s3 = winStart.toBitVec >>> 32 ∧
        ConditionHolds Cond.hi s3 = decide (4 < tag)) s := by
    refine bindMask wp2 fun s2 hf2 ⟨hl2, hpc2, hw2, ht1_2⟩ => ?_
    refine Arm64Wp.weaken
      (Arm64Wp.of_spec (stepSpec_cmpImm64 zones (wordAddr base (wOff + nDelta + 1)) xTmp1 4#12)
        hf2.err ⟨hpc2, fetch_inst_of_emittedAt_word hl2 hcode.emCmp4⟩
        fun s3 hf3 ⟨hpc3, hcmp3⟩ => ?_)
      hm_fl (by decide) (fun _ _ h => h)
    have hhi3 : ConditionHolds Cond.hi s3 = decide (4 < tag) := by
      have hc := hcmp3 .gt (by decide)
      rw [show jmpCondToArmCond .gt = Cond.hi from rfl] at hc
      rw [hc, ht1_2]
      unfold evalJcc64
      change decide (4 < (winStart.toBitVec >>> 32).toNat) = decide (4 < tag)
      rfl
    exact ⟨loadedArm64_of_program_eq hl2 hf3.prog,
           by rw [hpc3, wordAddr_succ, Nat.add_assoc],
           by rw [hf3.gpr wReg (flagsBit_disj_bv5 hwReg_ne_31), hw2],
           by rw [hf3.gpr xTmp1 (by decide), ht1_2],
           hhi3⟩
  -- Branch 1: `B.HI missTarget` (`tag > 4` -> MISS!)
  by_cases htagHi : 4 < tag
  · -- Miss at Branch 1: `tag > 4`
    have hnotHit : ¬ indexedWinHits ver cfg arena vm.mem g winStart := fun ⟨hle, _, _⟩ => by omega
    refine finish (by simp) (bindMask (k₂ := if near then 1 else 2) wp3 fun s3 hf3 ⟨hl3, hpc3, hw3, _, hhi3⟩ => ?_)
    have hcondT : ConditionHolds Cond.hi s3 = true := by rw [hhi3, decide_eq_true htagHi]
    have hbr := arm64PatchedBcond_exec zones base finalBuf (wOff + nDelta + 2) missW Cond.hi
      (Or.inl rfl) near s3 hcode.br1 hl3 hf3.err hpc3
    simp only [hcondT, ↓reduceIte] at hbr
    exact Arm64Wp.weaken hbr (by simp) (by decide) fun s4 hf4 ⟨hl4, hpc4⟩ =>
      ⟨hl4, fun hh => absurd hh hnotHit,
       fun _ => ⟨hpc4, by rw [hf4.gpr wReg (by simp), hw3]⟩⟩
  · -- Fallthrough Branch 1: `tag ≤ 4`
    have htagLe : tag ≤ 4 := by omega
    have wp4 : Arm64Wp stepi_arm64_ext zones (nDelta + 1 + 1 + 1) mask 0
        (fun s4 => CodeBuf.LoadedArm64 s4 base finalBuf ∧
          r .PC s4 = wordAddr base (wOff + nDelta + 2 + nBr) ∧
          r (.GPR wReg) s4 = winStart.toBitVec ∧
          r (.GPR xTmp1) s4 = winStart.toBitVec >>> 32) s := by
      refine bindMask wp3 fun s3 hf3 ⟨hl3, hpc3, hw3, ht1_3, hhi3⟩ => ?_
      have hcondF : ConditionHolds Cond.hi s3 = false := by rw [hhi3, decide_eq_false htagHi]
      have hbr := arm64PatchedBcond_exec zones base finalBuf (wOff + nDelta + 2) missW Cond.hi
        (Or.inl rfl) near s3 hcode.br1 hl3 hf3.err hpc3
      simp only [hcondF, Bool.false_eq_true, ↓reduceIte] at hbr
      exact Arm64Wp.weaken hbr (by simp) (by decide) fun s4 hf4 ⟨hl4, hpc4⟩ =>
        ⟨hl4, hpc4, by rw [hf4.gpr wReg (by simp), hw3], by rw [hf4.gpr xTmp1 (by simp), ht1_3]⟩
    -- Address the tag first, then select the table in the paired load.
    have wp6 : Arm64Wp stepi_arm64_ext zones (nDelta + 1 + 1 + 1 + 1) mask 0
        (fun s6 => CodeBuf.LoadedArm64 s6 base finalBuf ∧
          r .PC s6 = wordAddr base (wOff + nDelta + 3 + nBr) ∧
          r (.GPR wReg) s6 = winStart.toBitVec ∧
          r (.GPR xTmp2) s6 = r (.GPR 29#5) s + BitVec.ofNat 64 (tag * 16)) s := by
      refine bindMask wp4 fun s4 hf4 ⟨hl4, hpc4, hw4, ht1_4⟩ => ?_
      refine Arm64Wp.weaken
        (Arm64Wp.of_spec (stepSpec_addReg64Lsl zones (wordAddr base (wOff + nDelta + 2 + nBr))
            xTmp2 29#5 xTmp1 4#6 (by decide) (by decide) (by decide))
          hf4.err ⟨hpc4, fetch_inst_of_emittedAt_word hl4 hcode.emAddSh⟩
          fun s6 hf6 ⟨hpc6, ht2_6⟩ =>
            ⟨loadedArm64_of_program_eq hl4 hf6.prog,
             by rw [hpc6, wordAddr_succ]; congr 1; omega,
             by rw [hf6.gpr wReg (regBit_disj_of_ne hwReg_ne_t2.symm), hw4],
             by rw [ht2_6, hf4.gpr 29#5 (arm64IndexedWinGuardMask_disj_x29 g.winSlot), ht1_4,
                    show (4#6 : BitVec 6).toNat = 4 by decide,
                    tag_shl4_eq_mul16 (winStart.toBitVec >>> 32) htagLe]⟩)
        hm_t2 (by decide) (fun _ _ h => h)
    -- Step 4c: `LDP xTmp1, xTmp3, [xTmp2, #tblOff]` -> `xTmp1 = entry.adjBase`, `xTmp3 = entry.effLen`
    have wp7 : Arm64Wp stepi_arm64_ext zones (nDelta + 1 + 1 + 1 + 1 + 1) mask 0
        (fun s7 => CodeBuf.LoadedArm64 s7 base finalBuf ∧
          r .PC s7 = wordAddr base (wOff + nDelta + 4 + nBr) ∧
          r (.GPR wReg) s7 = winStart.toBitVec ∧
          (entry.effLen ≠ 0 → r (.GPR xTmp1) s7 = entry.adjBase) ∧
          r (.GPR xTmp3) s7 = entry.effLen.toBitVec) s := by
      refine bindMask wp6 fun s6 hf6 ⟨hl6, hpc6, hw6, ht2_6⟩ => ?_
      have hldpOff : (BitVec.signExtend 64 (BitVec.ofNat 7 (tblOff / 8)) <<< 3) =
          BitVec.ofNat 64 tblOff := by rcases htblOff with rfl | rfl <;> decide
      refine Arm64Wp.weaken
        (Arm64Wp.of_spec (stepSpec_ldp64Signed zones (wordAddr base (wOff + nDelta + 3 + nBr))
            xTmp1 xTmp3 xTmp2 (BitVec.ofNat 7 (tblOff / 8)) (by decide) (by decide) (by decide))
          hf6.err ⟨hpc6, fetch_inst_of_emittedAt_word hl6 hcode.emLdp, fun h => absurd h (by decide)⟩
          fun s7 hf7 ⟨hpc7, ht1_7, ht3_7⟩ => by
            have hmem6 : s6.mem = s.mem := hf6.mem_eq_of_pure
            have hread := htbl tag htagLe
            rw [ht2_6, hldpOff, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm (tag * 16), read_mem_bytes_eq_of_mem_eq hmem6] at ht1_7 ht3_7
            exact ⟨loadedArm64_of_program_eq hl6 hf7.prog,
                   by rw [hpc7, wordAddr_succ]; congr 1; omega,
                   by rw [hf7.gpr wReg (u32_disj_or_intro (regBit_disj_of_ne hwReg_ne_t1.symm)
                            (regBit_disj_of_ne hwReg_ne_t3.symm)), hw6],
                   fun hl => ht1_7.trans (hread.1 hl), ht3_7.trans hread.2⟩)
        hm_t13 (by decide) (fun _ _ h => h)
    -- Step 5: `SUBS xTmp3, xTmp3, #span`
    have wp8 : Arm64Wp stepi_arm64_ext zones (nDelta + 1 + 1 + 1 + 1 + 1 + nSub) mask 0
        (fun s8 => CodeBuf.LoadedArm64 s8 base finalBuf ∧
          r .PC s8 = wordAddr base (wOff + nDelta + 4 + nBr + nSub) ∧
          r (.GPR wReg) s8 = winStart.toBitVec ∧
          (entry.effLen ≠ 0 → r (.GPR xTmp1) s8 = entry.adjBase) ∧
          r (.GPR xTmp3) s8 = entry.effLen.toBitVec - g.span.toUInt64.toBitVec ∧
          ConditionHolds Cond.cc s8 = decide (entry.effLen.toNat < g.span.toNat)) s := by
      refine bindMask wp7 fun s7 hf7 ⟨hl7, hpc7, hw7, ht1_7, ht3_7⟩ => ?_
      have hspSub := emitArm64SubSpanFlagsToBuf_spec zones base finalBuf
        (arm64IdxGuardBufs b g tblOff missTarget near).2.2.2.2.2.1
        (wOff + nDelta + 4 + nBr) g.span hcode.emSub
      refine Arm64Wp.weaken
        (Arm64Wp.of_spec hspSub hf7.err ⟨hl7, hpc7⟩ fun s8 hf8 ⟨hl8, hpc8, ht3_8, hcc8⟩ => by
          have hw8 : r (.GPR wReg) s8 = winStart.toBitVec := by
            rw [hf8.gpr wReg (u32_disj_or_intro
              (u32_disj_or_intro (regBit_disj_of_ne hwReg_ne_t2.symm) (regBit_disj_of_ne hwReg_ne_t3.symm))
              (flagsBit_disj_bv5 hwReg_ne_31)), hw7]
          have ht1_8 : entry.effLen ≠ 0 → r (.GPR xTmp1) s8 = entry.adjBase := fun hl => by
            rw [hf8.gpr xTmp1 (by decide), ht1_7 hl]
          rw [ht3_7] at ht3_8 hcc8
          exact ⟨hl8, hpc8, hw8, ht1_8, ht3_8, hcc8⟩)
        hm_sub (by decide) (fun _ _ h => h)
    have wp11 : Arm64Wp stepi_arm64_ext zones (nDelta + 1 + 1 + 1 + 1 + 1 + nSub + 1) mask 0
        (fun s11 => CodeBuf.LoadedArm64 s11 base finalBuf ∧
          r .PC s11 = wordAddr base (wOff + nDelta + 5 + nBr + nSub) ∧
          r (.GPR wReg) s11 = winStart.toBitVec ∧
          (entry.effLen ≠ 0 → r (.GPR xTmp1) s11 = entry.adjBase) ∧
          ConditionHolds Cond.lt s11 = decide (entry.effLen.toNat < g.span.toNat + off32)) s := by
      refine bindMask wp8 fun s8 hf8 ⟨hl8, hpc8, hw8, ht1_8, ht3_8, _⟩ => ?_
      refine Arm64Wp.weaken
        (Arm64Wp.of_spec (stepSpec_cmpWindow zones (wordAddr base (wOff + nDelta + 4 + nBr + nSub))
            g.winSlot)
          hf8.err ⟨hpc8, fetch_inst_of_emittedAt_word hl8 hcode.emCmpR⟩
          fun s11 hf11 ⟨hpc11, hcmp11⟩ =>
            ⟨loadedArm64_of_program_eq hl8 hf11.prog,
             by rw [hpc11, wordAddr_succ]; congr 1; omega,
             by rw [hf11.gpr wReg (flagsBit_disj_bv5 hwReg_ne_31), hw8],
             fun hl => by rw [hf11.gpr xTmp1 (by decide), ht1_8 hl],
             by
               rw [hcmp11, ht3_8, hw8]
               exact signedWindowMiss _ _ _ (mkRegionTableEntry_effLen_le ver cfg arena vm.mem g.writable tag)⟩)
        hm_fl (by decide) (fun _ _ h => h)
    -- Branch 2: `B.LT missTarget` (`off32 > eff_len - span` -> MISS!)
    by_cases hoffHi : entry.effLen.toNat < g.span.toNat + off32
    · have hnotHit : ¬ indexedWinHits ver cfg arena vm.mem g winStart := by
        intro ⟨_, he, hle⟩
        dsimp only [entry, tag, off32] at hoffHi
        omega
      refine finish (by simp) (bindMask (k₂ := if near then 1 else 2) wp11 fun s11 hf11 ⟨hl11, hpc11, hw11, _, hhi11⟩ => ?_)
      have hcondT : ConditionHolds Cond.lt s11 = true := by rw [hhi11, decide_eq_true hoffHi]
      have hbr := arm64PatchedBcond_exec zones base finalBuf (wOff + nDelta + 5 + nBr + nSub)
        missW Cond.lt (Or.inr rfl) near s11 hcode.br2 hl11 hf11.err hpc11
      simp only [hcondT, ↓reduceIte] at hbr
      exact Arm64Wp.weaken hbr (by simp) (by decide) fun s12 hf12 ⟨hl12, hpc12⟩ =>
        ⟨hl12, fun hh => absurd hh hnotHit,
         fun _ => ⟨hpc12, by rw [hf12.gpr wReg (by simp), hw11]⟩⟩
    · -- FAST-PATH HIT!! Fallthrough Branch 2 -> `ADD wReg, wReg, xTmp1`!
      have hspanLe : g.span.toNat ≤ entry.effLen.toNat := by omega
      have hoffLe : off32 ≤ entry.effLen.toNat - g.span.toNat := by omega
      have hhit : indexedWinHits ver cfg arena vm.mem g winStart := ⟨htagLe, hspanLe, hoffLe⟩
      have hvalid := (indexedTableHit_sound ver cfg arena vm g hbands hspanPos hhit).1
      have wp12 : Arm64Wp stepi_arm64_ext zones (nDelta + 1 + 1 + 1 + 1 + 1 + nSub + 1 + 1) mask 0
          (fun s12 => CodeBuf.LoadedArm64 s12 base finalBuf ∧
            r .PC s12 = wordAddr base (wOff + nDelta + 5 + 2 * nBr + nSub) ∧
            r (.GPR wReg) s12 = winStart.toBitVec ∧
            r (.GPR xTmp1) s12 = entry.adjBase) s := by
        refine bindMask wp11 fun s11 hf11 ⟨hl11, hpc11, hw11, ht1_11, hhi11⟩ => ?_
        have hcondF : ConditionHolds Cond.lt s11 = false := by rw [hhi11, decide_eq_false hoffHi]
        have hbr := arm64PatchedBcond_exec zones base finalBuf (wOff + nDelta + 5 + nBr + nSub)
          missW Cond.lt (Or.inr rfl) near s11 hcode.br2 hl11 hf11.err hpc11
        simp only [hcondF, Bool.false_eq_true, ↓reduceIte] at hbr
        exact Arm64Wp.weaken hbr (by simp) (by decide) fun s12 hf12 ⟨hl12, hpc12⟩ =>
          ⟨hl12, by rw [hpc12]; congr 1; omega,
           by rw [hf12.gpr wReg (by simp), hw11],
           by rw [hf12.gpr xTmp1 (by simp), ht1_11 fun h0 => by rw [h0] at hspanLe; exact absurd (Nat.lt_of_lt_of_le hspanPos hspanLe) (Nat.lt_irrefl 0)]⟩
      -- Step 7: `ADD wReg, wReg, xTmp1` -> `wReg = winStart + adj_base = host_ptr + off32`!
      refine finish (by simp) (bindMask (k₂ := 1) wp12 fun s12 hf12 ⟨hl12, hpc12, hw12, ht1_12⟩ => ?_)
      refine Arm64Wp.weaken
        (Arm64Wp.of_spec (stepSpec_addReg64 zones (wordAddr base (wOff + nDelta + 5 + 2 * nBr + nSub))
            wReg wReg xTmp1 hwReg_ne_31 hwReg_ne_31 (by decide))
          hf12.err ⟨hpc12, fetch_inst_of_emittedAt_word hl12 hcode.emAddW⟩
          fun s13 hf13 ⟨hpc13, hw13⟩ =>
            ⟨loadedArm64_of_program_eq hl12 hf13.prog,
             fun _ => ⟨by rw [hpc13, wordAddr_succ]; unfold measureArm64IndexedWinGuardWords; dsimp only [nDelta, nBr, nSub, wReg]; congr 1; omega,
                       by rw [hw13, hw12, ht1_12]; exact hvalid⟩,
             fun hnh => absurd hhit hnh⟩)
        hm_w (by decide) (fun _ _ h => h)

end Arm64IndexedWinGuard

#trjitt_verify_axioms stepSpec_cmpWindow
#trjitt_verify_axioms signedWindowMiss
#trjitt_verify_axioms emitArm64SubSpanFlagsToBuf_spec
#trjitt_verify_axioms emitArm64IndexedWinGuard_spec
#trjitt_verify_axioms emitArm64SubSpanFlagsToBuf_size
#trjitt_verify_axioms emitArm64IndexedWinGuard_size

end Trjitt.Backend.IndexedWinGuard
