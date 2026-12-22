import Trjitt.Backend.Simd8Select
import Trjitt.Backend.BitVecBridges
import Trjitt.AxiomGate

/-!
# Soundness of the 8-lane lane-operation selection (`Trjitt.Backend.Simd8SelectSound`)

For the lane operations `Trjitt.Backend.Simd8Select` selects (the lists the emitter encodes):

* in a lane whose mask bit is set, the operations selected for a 64-bit ALU instruction leave
  `evalAlu64` of the operands in the destination register (`alu64Sel_active`) and change no
  other guest register (`alu64Sel_frame`); likewise `evalEndian` (`endianSel_active`,
  `endianSel_frame`);
* in a lane whose mask bit is clear they change no guest register (`alu64Sel_inactive`,
  `endianSel_inactive`);
* the same for every 32-bit ALU instruction the selection covers (`alu32Sel_active`,
  `alu32Sel_frame`, `alu32Sel_inactive`), multiplies and shifts included;
* the predicate selected for a branch is `evalJcc64` or `evalJcc32`, for all eleven conditions
  (`jccSel_eval64`, `jccSel_eval32`);
* eight lanes run under an opmask are eight independent machines (`alu64_lanes8`).

Guest registers are vector registers `0..15` (`r0..r10` and the compute meter are `0..11`); the
selection's scratch registers are `16` and `17`.

`Trjitt.Backend.Simd8MemCtrlProofs` continues with memory, branches and metering. Not proved: that
the processor's instructions behave as `LOp.eval` and `LCmp.eval` say, and that the encoder's bytes
are those instructions (compared with `llvm-mc` by `tests/avx512_encoder_llvm_mc.py`).
-/

namespace Trjitt.Backend.Simd8Select

open Trjitt Trjitt.Sbpf

/-- The constant vectors hold their constants in this lane. -/
structure ConstsOk (st : Lane) : Prop where
  h63  : st z63 = 63
  hM16 : st zM16 = 0xFFFF
  hM32 : st zM32 = 0xFFFFFFFF

/-- A register operand is a guest register. -/
def LSrc.Guest : LSrc → Prop
  | .reg z => z < 16
  | .const _ => True

@[simp] theorem Lane.set_same (st : Lane) (r : Nat) (v : UInt64) : st.set r v r = v := by
  simp [Lane.set]

theorem Lane.set_ne (st : Lane) {r i : Nat} (v : UInt64) (h : i ≠ r) : st.set r v i = st i := by
  simp [Lane.set, h]

/-! ## Arithmetic facts -/

theorem and63_lt (x : UInt64) : (x &&& 63) < 64 := by
  rw [UInt64.lt_iff_toNat_lt, Trjitt.Backend.BitVecBridges.uint64_and63_eq_cl_mod64]
  exact Nat.mod_lt _ (by decide)

theorem and31_lt (x : UInt64) : (x &&& 31) < 64 := by
  rw [UInt64.lt_iff_toNat_lt, Trjitt.Backend.BitVecBridges.uint64_and31_eq_cl_mod32]
  exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)

theorem and63_toNat_lt (x : UInt64) : (x &&& 63).toNat < 64 := by
  rw [Trjitt.Backend.BitVecBridges.uint64_and63_eq_cl_mod64]
  exact Nat.mod_lt _ (by decide)

theorem toNat_toUInt64 (x : UInt64) : x.toNat.toUInt64 = x := UInt64.ofNat_toNat

theorem arsh64_and63 (a b : UInt64) : arsh64 a (b &&& 63) = arsh64 a b := by
  have h : (b &&& 63) &&& 63 = b &&& 63 := by
    rw [UInt64.and_assoc]
    rfl
  unfold arsh64
  rw [h]

theorem shl32_zext (b : UInt64) : (b &&& 0xFFFFFFFF) <<< (32 : UInt64) = b <<< (32 : UInt64) := by
  trjitt_bv_arith

/-! ## 64-bit ALU -/

/-- Unfolds a selected list on a lane. -/
macro "lane_simp" : tactic =>
  `(tactic| simp only [run, List.foldl, LOp.eval, LSrc.val, LBin.eval, LSh.eval, Lane.set,
      Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_and,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte, zT0, zT1, z63, zM16, zM32])

theorem alu64Sel_active (ver : Version) (op : AluOp) (d : Nat) (rhs : LSrc) (isImm : Bool)
    (ops : List LOp) (st : Lane) (hd : d < 16) (hr : rhs.Guest) (hc : ConstsOk st)
    (h : alu64Sel ver op d rhs isImm = some ops) :
    evalAlu64 ver op isImm (st d) (rhs.val st) = some (run true st ops d) := by
  have h63 := hc.h63
  simp only [z63] at h63
  have hd16 : d ≠ 16 := by omega
  cases op <;> simp only [alu64Sel] at h
  case add | mul | or | and | xor =>
    cases h; lane_simp; simp [evalAlu64]
  case sub =>
    split at h
    · rename_i hsw
      cases rhs with
      | const c => cases h; lane_simp; simp [evalAlu64, hsw, hd16]
      | reg z => cases h; lane_simp; simp [evalAlu64, hsw]
    · rename_i hsw
      cases h; lane_simp; simp [evalAlu64, hsw]
  case lsh =>
    cases rhs with
    | const c =>
      have hle : c.toNat &&& 63 ≤ 63 := Nat.and_le_right
      cases h; lane_simp
      simp [evalAlu64]
      omega
    | reg z =>
      have hz : z < 16 := hr
      have hz16 : z ≠ 16 := by omega
      cases h; lane_simp
      simp [evalAlu64, hd16, h63, and63_lt]
  case rsh =>
    cases rhs with
    | const c =>
      have hle : c.toNat &&& 63 ≤ 63 := Nat.and_le_right
      cases h; lane_simp
      simp [evalAlu64]
      omega
    | reg z =>
      cases h; lane_simp
      simp [evalAlu64, hd16, h63, and63_lt]
  case arsh =>
    cases rhs with
    | const c =>
      have hle : c.toNat &&& 63 ≤ 63 := Nat.and_le_right
      cases h; lane_simp
      simp [evalAlu64, arsh64_and63]
      omega
    | reg z =>
      cases h; lane_simp
      simp [evalAlu64, hd16, h63, and63_lt, arsh64_and63]
  case neg =>
    cases h; lane_simp; simp [evalAlu64, hd16]
  case mov =>
    cases h; lane_simp; simp [evalAlu64]
  case hor64 =>
    cases rhs with
    | const c => cases h; lane_simp; simp [evalAlu64, zext32]
    | reg z =>
      cases h; lane_simp
      simp [evalAlu64, zext32, hd16, shl32_zext]
  all_goals cases h

/-- No guest register other than the destination changes in an active lane. -/
theorem alu64Sel_frame (ver : Version) (op : AluOp) (d : Nat) (rhs : LSrc) (isImm : Bool)
    (ops : List LOp) (st : Lane) (act : Bool) (r : Nat) (hr16 : r < 16) (hrd : r ≠ d)
    (h : alu64Sel ver op d rhs isImm = some ops) :
    run act st ops r = st r := by
  have hr0 : r ≠ 16 := by omega
  cases op <;> simp only [alu64Sel] at h <;>
    (try split at h) <;> (try cases rhs) <;> (try cases h) <;>
    cases act <;> lane_simp <;> simp [hr0, hrd]

/-- No guest register changes in a lane whose mask bit is clear. -/
theorem alu64Sel_inactive (ver : Version) (op : AluOp) (d : Nat) (rhs : LSrc) (isImm : Bool)
    (ops : List LOp) (st : Lane) (r : Nat) (hr16 : r < 16)
    (h : alu64Sel ver op d rhs isImm = some ops) :
    run false st ops r = st r := by
  have hr0 : r ≠ 16 := by omega
  cases op <;> simp only [alu64Sel] at h <;>
    (try split at h) <;> (try cases rhs) <;> (try cases h) <;>
    lane_simp <;> simp [hr0]

/-! ## Endianness -/

theorem endianSel_active (kind : EndianKind) (d : Nat) (st : Lane) (hc : ConstsOk st) :
    run true st (endianSel kind d) d = evalEndian kind (st d) := by
  have h16 := hc.hM16
  have h32 := hc.hM32
  simp only [zM16, zM32] at h16 h32
  cases kind <;> simp only [endianSel] <;> lane_simp <;>
    simp [evalEndian, bswapVal, h16, h32]

theorem endianSel_frame (kind : EndianKind) (d : Nat) (st : Lane) (act : Bool) (r : Nat)
    (hrd : r ≠ d) : run act st (endianSel kind d) r = st r := by
  cases kind <;> cases act <;> simp only [endianSel] <;> lane_simp <;> simp [hrd]

theorem endianSel_inactive (kind : EndianKind) (d : Nat) (st : Lane) (r : Nat) :
    run false st (endianSel kind d) r = st r := by
  cases kind <;> simp only [endianSel] <;> lane_simp <;> simp [run]

/-! ## 64-bit branch predicates -/

theorem jccSel_eval64 (c : JmpCond) (d : Nat) (rhs : LSrc) (st : Lane) :
    (jccSel true c d rhs).eval st = evalJcc64 c (st d) (rhs.val st) := by
  cases c <;> simp [jccSel, JccSel.eval, run, condCmp, LCmp.eval, evalJcc64]

/-! ## 32-bit ALU and branch predicates -/

theorem and_m32 (x : UInt64) : x &&& 0xFFFFFFFF = x.toUInt32.toUInt64 := by
  trjitt_bv_arith

theorem sext_shl_sra (x : UInt64) :
    arsh64 (x <<< (32 : UInt64)) 32 = sext32To64 (Int32.ofUInt32 x.toUInt32) := by
  have h := Trjitt.Backend.BitVecBridges.sbpf_sext32_eq_shl32_arsh32 x
  have h32m : (sext32To64 32 &&& 63) = (32 : UInt64) := by decide
  have h32 : sext32To64 32 = (32 : UInt64) := by decide
  rw [h32m, h32] at h
  exact h

theorem mul_lo32 (a b : UInt64) :
    ((a &&& 0xFFFFFFFF) * (b &&& 0xFFFFFFFF)).toUInt32 = a.toUInt32 * b.toUInt32 := by
  rw [and_m32, and_m32, UInt64.toUInt32_mul, UInt32.toUInt32_toUInt64, UInt32.toUInt32_toUInt64]

/-- `mul_lo32` with the operands already zero-extended. -/
theorem mul_lo32_zext (a b : UInt32) : (a.toUInt64 * b.toUInt64).toUInt32 = a * b := by
  rw [UInt64.toUInt32_mul, UInt32.toUInt32_toUInt64, UInt32.toUInt32_toUInt64]

theorem shl_lt_iff (a b : UInt64) :
    (a <<< (32 : UInt64) < b <<< (32 : UInt64)) ↔ a.toUInt32 < b.toUInt32 := by
  rw [UInt64.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt]
  have h : ∀ x : UInt64, (x <<< (32 : UInt64)).toNat = x.toUInt32.toNat * 2 ^ 32 := by
    intro x
    have hx := x.toNat_lt
    simp [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  rw [h, h]; omega

theorem shl_toInt (x : UInt64) :
    (Int64.ofUInt64 (x <<< (32 : UInt64))).toInt = (Int32.ofUInt32 x.toUInt32).toInt * 2 ^ 32 := by
  have h : (x <<< (32 : UInt64)).toNat = x.toUInt32.toNat * 2 ^ 32 := by
    have hx := x.toNat_lt
    simp [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have h1 : (Int64.ofUInt64 (x <<< (32 : UInt64))).toInt = (x <<< (32 : UInt64)).toBitVec.toInt := rfl
  have h2 : (Int32.ofUInt32 x.toUInt32).toInt = x.toUInt32.toBitVec.toInt := rfl
  rw [h1, h2, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  have h3 : (x <<< (32 : UInt64)).toBitVec.toNat = x.toUInt32.toBitVec.toNat * 2 ^ 32 := h
  have h4 := x.toUInt32.toBitVec.isLt
  rw [h3]
  split <;> split <;> omega

theorem shl32_toNat (x : UInt64) :
    (x <<< (32 : UInt64)).toNat = x.toUInt32.toNat * 2 ^ 32 := by
  have hx := x.toNat_lt
  simp [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem shl_and_ne (a b : UInt64) :
    (((a <<< (32 : UInt64)) &&& (b <<< (32 : UInt64))) != 0) = ((a.toUInt32 &&& b.toUInt32) != 0) := by
  have h1 : (a <<< (32 : UInt64)) &&& (b <<< (32 : UInt64)) = (a &&& b) <<< (32 : UInt64) := by
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft]
    exact (BitVec.shiftLeft_and_distrib ..).symm
  have h2 : ∀ x : UInt64, (x <<< (32 : UInt64) = 0) ↔ x.toUInt32 = 0 := by
    intro x
    rw [← UInt64.toNat_inj, ← UInt32.toNat_inj, shl32_toNat, UInt64.toNat_zero, UInt32.toNat_zero]
    omega
  rw [h1, ← UInt64.toUInt32_and, Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, h2]

theorem and31_u32 (b : UInt64) : (b &&& 31).toUInt32 = b.toUInt32 &&& 31 := by simp

theorem and31_lt32 (x : UInt64) : (x &&& 31) < 32 := by
  rw [UInt64.lt_iff_toNat_lt, Trjitt.Backend.BitVecBridges.uint64_and31_eq_cl_mod32]
  exact Nat.mod_lt _ (by decide)

theorem lsh32_lane (a b : UInt64) :
    (a <<< (b &&& 31)).toUInt32 = a.toUInt32 <<< (b.toUInt32 &&& 31) := by
  have hb := and31_lt32 b
  rw [UInt64.toUInt32_shiftLeft _ _ hb, and31_u32]

theorem rsh32_lane (a b : UInt64) :
    (a &&& 0xFFFFFFFF) >>> (b &&& 31) = (a.toUInt32 >>> (b.toUInt32 &&& 31)).toUInt64 := by
  rw [and_m32]
  apply UInt64.toNat_inj.mp
  have hb : (b &&& 31).toNat < 32 := UInt64.lt_iff_toNat_lt.mp (and31_lt32 b)
  have hb2 : (b.toUInt32 &&& 31).toNat = (b &&& 31).toNat := by
    rw [← and31_u32, UInt64.toNat_toUInt32]; omega
  simp only [UInt64.toNat_shiftRight, UInt32.toNat_shiftRight, UInt32.toNat_toUInt64, hb2]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem shl32_toBitVec (x : UInt64) : (x <<< (32 : UInt64)).toBitVec = x.toBitVec <<< 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change (x <<< (32 : UInt64)).toNat = x.toNat * 2 ^ 32 % 2 ^ 64
  rw [shl32_toNat, UInt64.toNat_toUInt32]
  omega

/-- An arithmetic shift of the low half taken from the high half. -/
theorem sra_shl32_low (x : BitVec 64) (s : Nat) (hs : s < 32) :
    (((x <<< 32).sshiftRight (32 + s)).setWidth 32) = (x.setWidth 32).sshiftRight s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.msb_eq_getLsbD_last]
  by_cases h : s + i < 32
  · simp [hi, h, show 32 + s + i < 64 by omega, show ¬ 32 + s + i < 32 by omega,
      show ¬ 64 ≤ i by omega, show ¬ 32 ≤ i by omega, show 32 + s + i - 32 = s + i by omega]
  · simp [hi, h, show ¬ 32 + s + i < 64 by omega, show ¬ 64 ≤ i by omega, show ¬ 32 ≤ i by omega]

theorem arsh32_const_lane (a : UInt64) (b : UInt64) :
    (arsh64 (a <<< (32 : UInt64)) ((32 + (b &&& 31).toNat).toUInt64)).toUInt32.toUInt64 =
      arsh32 a b := by
  have hs : (b &&& 31).toNat < 32 := UInt64.lt_iff_toNat_lt.mp (and31_lt32 b)
  apply UInt64.toBitVec_inj.mp
  rw [BitVecBridges.arsh32_toBitVec, ← BitVecBridges.uint64_and31_eq_cl_mod32,
    BitVecBridges.uint32_toUInt64_toBitVec, BitVecBridges.uint64_toUInt32_toBitVec]
  have := BitVecBridges.arsh64_toBitVec_eq_sshiftRight (a <<< (32 : UInt64)) (32 + (b &&& 31).toNat)
    (by omega) (by omega)
  rw [show (32 + (b &&& 31).toNat).toUInt64 = UInt64.ofNat (32 + (b &&& 31).toNat) from rfl, this, shl32_toBitVec]
  exact congrArg (BitVec.setWidth 64) (sra_shl32_low a.toBitVec _ hs)

theorem arsh64_add (x : UInt64) (n s : Nat) (hn : 0 < n) (h : n + s < 64) :
    arsh64 (arsh64 x (UInt64.ofNat n)) (UInt64.ofNat s) = arsh64 x (UInt64.ofNat (n + s)) := by
  apply UInt64.toBitVec_inj.mp
  have hw : ((UInt64.ofNat s).toBitVec.setWidth 8).toNat % 64 = s := by
    rw [BitVec.toNat_setWidth, UInt64.toNat_toBitVec, UInt64.toNat_ofNat']
    omega
  rw [BitVecBridges.arsh64_toBitVec, hw,
    BitVecBridges.arsh64_toBitVec_eq_sshiftRight x n hn (by omega),
    BitVecBridges.arsh64_toBitVec_eq_sshiftRight x (n + s) (by omega) h, BitVec.sshiftRight_add]

theorem arsh32_lane (a b : UInt64) :
    (arsh64 (arsh64 (a <<< (32 : UInt64)) 32) (b &&& 31)).toUInt32.toUInt64 = arsh32 a b := by
  have hs : (b &&& 31).toNat < 32 := UInt64.lt_iff_toNat_lt.mp (and31_lt32 b)
  have h := arsh64_add (a <<< (32 : UInt64)) 32 (b &&& 31).toNat (by omega) (by omega)
  rw [UInt64.ofNat_toNat] at h
  rw [show (32 : UInt64) = UInt64.ofNat 32 from rfl] at *
  rw [h]
  exact arsh32_const_lane a b

set_option linter.unusedSimpArgs false in
/-- **32-bit ALU selection.** In an active lane the operations selected for a 32-bit ALU
    instruction leave `evalAlu32` of the operands in the destination register, for every
    operation the selection does not leave to the runtime, every version and both operand forms. -/
theorem alu32Sel_active (ver : Version) (op : AluOp) (d : Nat) (rhs : LSrc) (isImm : Bool)
    (ops : List LOp) (st : Lane) (hd : d < 16) (hr : rhs.Guest) (hc : ConstsOk st)
    (h : alu32Sel ver op d rhs isImm = some ops) :
    evalAlu32 ver op isImm (st d) (rhs.val st) = some (run true st ops d) := by
  have hM32 := hc.hM32
  simp only [zM32] at hM32
  have hd16 : d ≠ 16 := by omega
  have hd17 : d ≠ 17 := by omega
  have h32 : (32 : Nat).toUInt64 = (32 : UInt64) := rfl
  have hlt : ∀ x : UInt64, (x &&& 31) < 64 := and31_lt
  have hltN : ∀ x : UInt64, (x &&& 31).toNat < 64 := fun x => UInt64.lt_iff_toNat_lt.mp (hlt x)
  have hltN32 : ∀ x : UInt64, 32 + (x &&& 31).toNat < 64 := fun x => by
    have := UInt64.lt_iff_toNat_lt.mp (and31_lt32 x)
    change (x &&& 31).toNat < 32 at this
    omega
  cases op
  case lsh | rsh | arsh =>
    all_goals cases rhs with
    | const c =>
      simp only [alu32Sel, ext32, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      lane_simp
      simp only [hltN, hltN32, hM32, h32, toNat_toUInt64, and_m32, evalAlu32, lsh32_lane,
        arsh32_const_lane, ↓reduceIte, Nat.reduceLT, reduceCtorEq, Nat.reduceEqDiff, hd16, hd17,
        ← rsh32_lane]
    | reg z =>
      have hz : z < 16 := hr
      have hz16 : z ≠ 16 := by omega
      have hz17 : z ≠ 17 := by omega
      simp only [alu32Sel, ext32, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      lane_simp
      simp only [hlt, hM32, h32, and_m32, evalAlu32, lsh32_lane, arsh32_lane, ↓reduceIte,
        Nat.reduceLT, Nat.reduceEqDiff, hd16, hd17, hz16, hz17, ← rsh32_lane]
  case mul =>
    cases ver <;> cases rhs <;>
    simp only [alu32Sel, ext32, Version.explicitSignExt, Version.enablePqr, Bool.not_true,
      Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, Option.some.injEq] at h <;>
    subst h <;> lane_simp <;>
    simp only [evalAlu32, Version.explicitSignExt, Version.enablePqr, hd16, hd17, hM32, h32,
      sext_shl_sra, and_m32, mul_lo32_zext, ↓reduceIte, Bool.false_eq_true, Nat.reduceLT, Nat.reduceEqDiff]
  all_goals
    cases ver <;> cases isImm <;> cases rhs <;>
    simp only [alu32Sel, ext32, Version.explicitSignExt, Version.swapSubImm, Version.enablePqr,
      Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.true_and,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> lane_simp <;>
    simp [evalAlu32, Version.explicitSignExt, Version.swapSubImm, Version.enablePqr, hd16, hd17,
      hM32, h32, sext_shl_sra, and_m32, mul_lo32]

set_option linter.unusedSimpArgs false in
/-- No guest register other than the destination changes in an active lane. -/
theorem alu32Sel_frame (ver : Version) (op : AluOp) (d : Nat) (rhs : LSrc) (isImm : Bool)
    (ops : List LOp) (st : Lane) (act : Bool) (r : Nat) (hr16 : r < 16) (hrd : r ≠ d)
    (h : alu32Sel ver op d rhs isImm = some ops) :
    run act st ops r = st r := by
  have hr0 : r ≠ 16 := by omega
  have hr1 : r ≠ 17 := by omega
  cases op <;> simp only [alu32Sel, ext32] at h <;>
    (try split at h) <;> (try cases rhs) <;> (try split at h) <;> (try cases h) <;>
    (try split) <;> cases act <;> lane_simp <;> simp [hr0, hr1, hrd]

set_option linter.unusedSimpArgs false in
/-- No guest register changes in a lane whose mask bit is clear. -/
theorem alu32Sel_inactive (ver : Version) (op : AluOp) (d : Nat) (rhs : LSrc) (isImm : Bool)
    (ops : List LOp) (st : Lane) (r : Nat) (hr16 : r < 16)
    (h : alu32Sel ver op d rhs isImm = some ops) :
    run false st ops r = st r := by
  have hr0 : r ≠ 16 := by omega
  have hr1 : r ≠ 17 := by omega
  cases op <;> simp only [alu32Sel, ext32] at h <;>
    (try split at h) <;> (try cases rhs) <;> (try split at h) <;> (try cases h) <;>
    (try split) <;> lane_simp <;> simp [hr0, hr1]

set_option linter.unusedSimpArgs false in
/-- **32-bit branch predicates.** The predicate selected for a 32-bit branch is `evalJcc32`, for
    all eleven conditions: comparing both operands shifted left by 32 keeps equality, the bit
    test, the unsigned order and the signed order of the low halves. -/
theorem jccSel_eval32 (c : JmpCond) (d : Nat) (rhs : LSrc) (st : Lane) (hd : d < 16)
    (hr : rhs.Guest) : (jccSel false c d rhs).eval st = evalJcc32 c (st d) (rhs.val st) := by
  have _ := hd
  have h32 : (32 : Nat).toUInt64 = (32 : UInt64) := rfl
  have key : ∀ a b : UInt64, (condCmp c).eval (a <<< (32 : UInt64)) (b <<< (32 : UInt64)) =
      evalJcc32 c a b := by
    intro a b
    have hinj : (a <<< (32 : UInt64) = b <<< (32 : UInt64)) ↔ a.toUInt32 = b.toUInt32 := by
      rw [← UInt64.toNat_inj, ← UInt32.toNat_inj, shl32_toNat, shl32_toNat]; omega
    cases c <;> simp only [condCmp, LCmp.eval, evalJcc32]
    case eq => rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, hinj]
    case ne => rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq, hinj]
    case set => exact shl_and_ne a b
    case gt | lt => exact decide_eq_decide.mpr (shl_lt_iff _ _)
    case ge | le =>
      refine decide_eq_decide.mpr ?_
      first
        | (rw [ge_iff_le, ge_iff_le, ← UInt64.not_lt, ← UInt32.not_lt, shl_lt_iff])
        | (rw [← UInt64.not_lt, ← UInt32.not_lt, shl_lt_iff])
    case sgt | slt =>
      refine decide_eq_decide.mpr ?_
      first
        | (rw [gt_iff_lt, gt_iff_lt, Int64.lt_iff_toInt_lt, Int32.lt_iff_toInt_lt, shl_toInt,
            shl_toInt]; omega)
        | (rw [Int64.lt_iff_toInt_lt, Int32.lt_iff_toInt_lt, shl_toInt, shl_toInt]; omega)
    case sge | sle =>
      refine decide_eq_decide.mpr ?_
      first
        | (rw [ge_iff_le, ge_iff_le, Int64.le_iff_toInt_le, Int32.le_iff_toInt_le, shl_toInt,
            shl_toInt]; omega)
        | (rw [Int64.le_iff_toInt_le, Int32.le_iff_toInt_le, shl_toInt, shl_toInt]; omega)
  cases rhs with
  | const v =>
    simp only [jccSel, JccSel.eval, run, LOp.eval, LSh.eval, Lane.set, LSrc.val, List.foldl, zT0,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, h32, key]
  | reg z =>
    have hz : z < 16 := hr
    have hz16 : z ≠ 16 := by omega
    simp only [jccSel, JccSel.eval, run, LOp.eval, LSh.eval, Lane.set, LSrc.val, List.foldl, zT0,
      zT1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, Nat.reduceEqDiff, h32, key,
      hz16]

/-- The preparation of a branch predicate changes no guest register. -/
theorem jccSel_prep_frame (is64 : Bool) (c : JmpCond) (d : Nat) (rhs : LSrc) (st : Lane) (act : Bool)
    (r : Nat) (hr16 : r < 16) : run act st (jccSel is64 c d rhs).prep r = st r := by
  have hr0 : r ≠ 16 := by omega
  have hr1 : r ≠ 17 := by omega
  cases is64 <;> cases rhs <;> cases act <;> simp only [jccSel, Bool.false_eq_true, ↓reduceIte] <;>
    lane_simp <;> simp [hr0, hr1]

/-! ## Eight lanes -/

/-- Eight lanes of vector registers. -/
abbrev Lanes8 := Fin 8 → Lane

/-- A selected list applied to all lanes under opmask `k`. -/
def run8 (k : Fin 8 → Bool) (s : Lanes8) (ops : List LOp) : Lanes8 := fun i => run (k i) (s i) ops

/-- Under an opmask, the lanes are eight independent machines: a lane in the mask gets the sBPF
    result in the destination and keeps its other guest registers; a lane outside the mask keeps
    all of them. -/
theorem alu64_lanes8 (ver : Version) (op : AluOp) (d : Nat) (rhs : LSrc) (isImm : Bool)
    (ops : List LOp) (k : Fin 8 → Bool) (s : Lanes8) (hd : d < 16) (hr : rhs.Guest)
    (hc : ∀ i, ConstsOk (s i)) (h : alu64Sel ver op d rhs isImm = some ops) (i : Fin 8) :
    (k i = true →
      evalAlu64 ver op isImm (s i d) (rhs.val (s i)) = some (run8 k s ops i d) ∧
      ∀ r, r < 16 → r ≠ d → run8 k s ops i r = s i r) ∧
    (k i = false → ∀ r, r < 16 → run8 k s ops i r = s i r) := by
  constructor
  · intro hk
    simp only [run8, hk]
    exact ⟨alu64Sel_active ver op d rhs isImm ops (s i) hd hr (hc i) h,
      fun r hr16 hrd => alu64Sel_frame ver op d rhs isImm ops (s i) true r hr16 hrd h⟩
  · intro hk r hr16
    simp only [run8, hk]
    exact alu64Sel_inactive ver op d rhs isImm ops (s i) r hr16 h

#trjitt_verify_axioms alu64Sel_active
#trjitt_verify_axioms alu64Sel_frame
#trjitt_verify_axioms alu64Sel_inactive
#trjitt_verify_axioms endianSel_active
#trjitt_verify_axioms endianSel_inactive
#trjitt_verify_axioms jccSel_eval64
#trjitt_verify_axioms alu64_lanes8
#trjitt_verify_axioms alu32Sel_active
#trjitt_verify_axioms alu32Sel_frame
#trjitt_verify_axioms alu32Sel_inactive
#trjitt_verify_axioms jccSel_eval32
#trjitt_verify_axioms jccSel_prep_frame

end Trjitt.Backend.Simd8Select
