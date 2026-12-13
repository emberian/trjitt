import Trjitt.AxiomGate
import Trjitt.Pass.Pipeline
import Trjitt.Emit.Arm64Encoder
import Trjitt.Emit.ConstDiv
import Trjitt.Emit.Arm64

/-!
# Kernel-Verified FBIP Unboxed `UInt32` / Single-`ByteArray` Fast Emitters & Linear Passes (`Trjitt.FastEmit`)

Accelerates the Lean 4 compiler & ARMv8-A JIT pipeline to microsecond (`µs`) compilation latency
without sacrificing a single bit of formal soundness:

1. **Unboxed `UInt32` ARMv8-A Word Encoders (`fastAddImm64` .. `fastLdp64Signed`):**
   - Pure scalar `UInt32` bit-packing (`0` `BitVec`/`Nat`/`Int` heap allocations, `0` calls to
     `BitVec.setWidth`/`BitVec.shiftLeft`/`lean_nat_lor`), with **universal (`∀`) exact equivalence
     theorems** against `Trjitt.Emit.Arm64Encoder.encode*`.
2. **Zero-Alloc Single-`ByteArray` Instruction Streaming & `@[csimp]` `wordsToBytes`:**
   - `@[csimp] wordsToBytes_eq_fastWordsToBytes`: pre-allocated `ByteArray.emptyWithCapacity (ws.size * 4)`
     linear little-endian serialization.
   - `fastEmitMovImm64`, `fastEmitGuardedDiv64`, `fastEmitGuardedDiv32`, `fastEmitEndian`,
     `fastEmitAlu64Op`, `fastEmitAlu32Op`, `fastEmitAluInsn`, `fastCompileAluBlock`,
     `fastEmitMemTranslate`, `fastEmitHostLoad`, `fastEmitHostStore`, `fastEmitWindowCheck`,
     `fastEmitPrologue`, `fastEmitEpilogues`, `fastEmitSbpfInsnAt`, `fastEmitFusedBranchAt`:
     stream `UInt32` words directly into a uniquely owned `ByteArray` in-place (FBIP), universally
     proved bit-identical to `appendWordsLE buf (Arm64.emit* ...)`.
   - Zero-allocation Pass-1 word-length functions (`lenMovImm64`, `lenAluInsn`, `lenSbpfInsnAt`,
     `lenMemTranslate`, `lenWindowCheck`, `lenFusedBranchAt`, `lenIrOpAt`, `lenIrOpHotAt`, ...)
     universally proved equal to `(Arm64.emit* ...).length`.
3. **Single-Buffer `O(N)` 2-Pass ARMv8-A Compilers (`fastCompileSbpfArm64`, `fastCompileIrArm64`):**
   - Pass 1 measures exact block offsets in pure integer arithmetic (`0` `List`/`BitVec` allocations).
   - Pass 2 allocates ONE exact-capacity `ByteArray` and streams every word straight into it via the
     kernel-verified `fastEmit*` primitives (zero per-block intermediate arrays or `List` appends).
4. **`@[csimp]` Linear-Time In-Place FBIP Optimization Passes:**
   - `fastRegDeadAt` (`@[csimp]` for `Peephole.regDeadAt`): zero `List Nat` successor allocations.
   - `fastFuseCmpBranch` (`@[csimp]` for `Peephole.fuseCmpBranch`): destructures `IrProg` and updates
     `ops` linearly with refcount 1 (eliminating `O(N * F)` array copies from `Option IrProg`).
   - `fastWindowedRce` (`@[csimp]` for `WindowedRce.windowedRce`): replaces `O(K^2)` `sites ++ [(pc, fop)]`
     with `O(1)` cons + `O(K)` reverse and uniquely owned `ops`.
   - `fastDynamicFrame` (`@[csimp]` for `DynamicFrame.dynamicFrame`): replaces `O(K^2)` `sites ++ [(pc, sop)]`
     with `O(1)` cons + `O(K)` reverse and uniquely owned `ops`.
   - `fastOptimizeIr` & `fastOptimizeSbpf` (`@[csimp]` for `Pipeline.optimizeIr` / `Pipeline.optimizeSbpf`).
   - `fastSext32To64` (`@[csimp]` for `Sbpf.sext32To64`): single unboxed `Int32.toInt64.toUInt64`
     instruction with zero `Int` heap allocation.

Strictly standard Lean kernel axioms (`[propext, Classical.choice, Quot.sound]`);
ZERO `sorry`, ZERO `bv_decide`, ZERO `native_decide`.
-/

namespace Trjitt.FastEmit

open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Pass.Peephole
open Trjitt.Pass.WindowedRce
open Trjitt.Pass.DynamicFrame
open Trjitt.Pass.Pipeline
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.ConstDiv
open Trjitt.Emit.Arm64

/-! ## 1. Pure-Kernel `UInt32` / `UInt64` / `Int32` / `Int16` ↔ `BitVec` Bridges -/

section Bridges

theorem bv32_ofNat_u32_toNat (x : UInt32) : BitVec.ofNat 32 x.toNat = x.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt x.toBitVec.isLt

theorem u32_ofBitVec_toBitVec (w : BitVec 32) : (UInt32.ofBitVec w).toBitVec = w := rfl

theorem bv_ofNat_u32_ofNat_toNat {k : Nat} (hk : k ≤ 32) (v : BitVec k) :
    BitVec.ofNat k (UInt32.ofNat v.toNat).toNat = v := by
  apply BitVec.eq_of_toNat_eq
  have hpow : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hk
  have hv : v.toNat < 2 ^ k := v.isLt
  have h32 : v.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le hv hpow
  rw [BitVec.toNat_ofNat, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt hv]

theorem u32_and_mask_toBitVec (x : UInt32) (k : Nat) (hk : k ≤ 32) :
    (x &&& UInt32.ofNat (2 ^ k - 1)).toBitVec = (BitVec.ofNat k x.toNat).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt32.toBitVec_and, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hpow : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hk
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hlt1 : 2 ^ k - 1 < 2 ^ 32 := by omega
  have hmask : (UInt32.ofNat (2 ^ k - 1)).toBitVec.toNat = 2 ^ k - 1 := by
    change (BitVec.ofNat 32 (2 ^ k - 1)).toNat = 2 ^ k - 1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1]
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
  have hmod : x.toBitVec.toNat % 2 ^ k < 2 ^ 32 := Nat.lt_of_lt_of_le (Nat.mod_lt _ hpos) hpow
  exact (Nat.mod_eq_of_lt hmod).symm

theorem u32_mask_1 (x : UInt32) : (x &&& 0x1).toBitVec = (BitVec.ofNat 1 x.toNat).setWidth 32 :=
  u32_and_mask_toBitVec x 1 (by decide)

theorem u32_mask_2 (x : UInt32) : (x &&& 0x3).toBitVec = (BitVec.ofNat 2 x.toNat).setWidth 32 :=
  u32_and_mask_toBitVec x 2 (by decide)

theorem u32_mask_4 (x : UInt32) : (x &&& 0xF).toBitVec = (BitVec.ofNat 4 x.toNat).setWidth 32 :=
  u32_and_mask_toBitVec x 4 (by decide)

theorem u32_mask_5 (x : UInt32) : (x &&& 0x1F).toBitVec = (BitVec.ofNat 5 x.toNat).setWidth 32 :=
  u32_and_mask_toBitVec x 5 (by decide)

theorem u32_mask_6 (x : UInt32) : (x &&& 0x3F).toBitVec = (BitVec.ofNat 6 x.toNat).setWidth 32 :=
  u32_and_mask_toBitVec x 6 (by decide)

theorem u32_mask_7 (x : UInt32) : (x &&& 0x7F).toBitVec = (BitVec.ofNat 7 x.toNat).setWidth 32 :=
  u32_and_mask_toBitVec x 7 (by decide)

theorem u32_mask_9 (x : UInt32) : (x &&& 0x1FF).toBitVec = (BitVec.ofNat 9 x.toNat).setWidth 32 :=
  u32_and_mask_toBitVec x 9 (by decide)

theorem u32_mask_12 (x : UInt32) : (x &&& 0xFFF).toBitVec = (BitVec.ofNat 12 x.toNat).setWidth 32 :=
  u32_and_mask_toBitVec x 12 (by decide)

theorem u32_mask_16 (x : UInt32) : (x &&& 0xFFFF).toBitVec = (BitVec.ofNat 16 x.toNat).setWidth 32 :=
  u32_and_mask_toBitVec x 16 (by decide)

theorem u32_mask_19 (x : UInt32) : (x &&& 0x7FFFF).toBitVec = (BitVec.ofNat 19 x.toNat).setWidth 32 :=
  u32_and_mask_toBitVec x 19 (by decide)

theorem u32_mask_26 (x : UInt32) : (x &&& 0x03FFFFFF).toBitVec = (BitVec.ofNat 26 x.toNat).setWidth 32 :=
  u32_and_mask_toBitVec x 26 (by decide)

theorem u32_shl_toBitVec (x : UInt32) (s : Nat) (hs : s < 32) :
    (x <<< UInt32.ofNat s).toBitVec = x.toBitVec <<< s := by
  rw [UInt32.toBitVec_shiftLeft]
  have hs32 : s < 2 ^ 32 := Nat.lt_trans hs (by decide)
  have h1 : (UInt32.ofNat s).toBitVec.toNat = s := by
    change (BitVec.ofNat 32 s).toNat = s
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs32]
  have hmod : ((UInt32.ofNat s).toBitVec % 32#32).toNat = s := by
    rw [BitVec.toNat_umod, h1]
    have h32 : (32#32 : BitVec 32).toNat = 32 := by decide
    rw [h32, Nat.mod_eq_of_lt hs]
  change x.toBitVec <<< ((UInt32.ofNat s).toBitVec % 32#32).toNat = x.toBitVec <<< s
  rw [hmod]

theorem u32_shl_5  (x : UInt32) : (x <<< 5).toBitVec  = x.toBitVec <<< 5  := u32_shl_toBitVec x 5  (by decide)
theorem u32_shl_10 (x : UInt32) : (x <<< 10).toBitVec = x.toBitVec <<< 10 := u32_shl_toBitVec x 10 (by decide)
theorem u32_shl_12 (x : UInt32) : (x <<< 12).toBitVec = x.toBitVec <<< 12 := u32_shl_toBitVec x 12 (by decide)
theorem u32_shl_15 (x : UInt32) : (x <<< 15).toBitVec = x.toBitVec <<< 15 := u32_shl_toBitVec x 15 (by decide)
theorem u32_shl_16 (x : UInt32) : (x <<< 16).toBitVec = x.toBitVec <<< 16 := u32_shl_toBitVec x 16 (by decide)
theorem u32_shl_21 (x : UInt32) : (x <<< 21).toBitVec = x.toBitVec <<< 21 := u32_shl_toBitVec x 21 (by decide)
theorem u32_shl_22 (x : UInt32) : (x <<< 22).toBitVec = x.toBitVec <<< 22 := u32_shl_toBitVec x 22 (by decide)

private theorem bv32_ofNat_sub_eq_ofInt (tgt cur : Nat) :
    BitVec.ofNat 32 tgt - BitVec.ofNat 32 cur = BitVec.ofInt 32 ((tgt : Int) - (cur : Int)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have h1 : (tgt % 2 ^ 32 : Nat) < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have h2 : (cur % 2 ^ 32 : Nat) < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hsub : ((((2 ^ 32 - cur % 2 ^ 32 + tgt % 2 ^ 32) % 2 ^ 32 : Nat) : Int)) =
      ((tgt : Int) - (cur : Int)) % (2 ^ 32 : Nat) := by omega
  have hnn : 0 ≤ ((tgt : Int) - (cur : Int)) % (2 ^ 32 : Nat) :=
    Int.emod_nonneg _ (by decide)
  omega

/-- Universal signed-offset bridge: `UInt32` modular subtraction matches `BitVec.ofInt k (tgt - cur)`
    for every `k ≤ 32` (`7, 9, 19, 26`) and ALL `tgt cur : Nat` with zero `Int` allocation! -/
theorem bv_ofNat_u32_sub_eq_ofInt {k : Nat} (hk : k ≤ 32) (tgt cur : Nat) :
    BitVec.ofNat k (tgt.toUInt32 - cur.toUInt32).toNat =
      BitVec.ofInt k ((tgt : Int) - (cur : Int)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have hpow_pos : (2 ^ k : Nat) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos k)
  have hdvd : ((2 ^ k : Nat) : Int) ∣ ((2 ^ 32 : Nat) : Int) := by
    exact Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 hk)
  have hbv : (tgt.toUInt32 - cur.toUInt32).toBitVec =
      BitVec.ofInt 32 ((tgt : Int) - (cur : Int)) := by
    rw [UInt32.toBitVec_sub]
    exact bv32_ofNat_sub_eq_ofInt tgt cur
  have hsub : ((tgt.toUInt32 - cur.toUInt32).toNat : Int) =
      ((tgt : Int) - (cur : Int)) % ((2 ^ 32 : Nat) : Int) := by
    have h1 := congrArg BitVec.toNat hbv
    rw [BitVec.toNat_ofInt] at h1
    change (tgt.toUInt32 - cur.toUInt32).toNat = _ at h1
    rw [h1]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hmod : (((tgt : Int) - (cur : Int)) % ((2 ^ 32 : Nat) : Int)) % ((2 ^ k : Nat) : Int) =
      ((tgt : Int) - (cur : Int)) % ((2 ^ k : Nat) : Int) :=
    Int.emod_emod_of_dvd _ hdvd
  have hnnk : 0 ≤ ((tgt : Int) - (cur : Int)) % ((2 ^ k : Nat) : Int) :=
    Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hpow_pos)
  have hcast : (((tgt.toUInt32 - cur.toUInt32).toNat % 2 ^ k : Nat) : Int) =
      ((tgt : Int) - (cur : Int)) % ((2 ^ k : Nat) : Int) := by
    rw [Int.natCast_emod, hsub, hmod]
  omega

/-- Universal signed-offset bridge from arbitrary `off : Int` via `Int32.ofInt off`. -/
theorem bv_ofNat_i32_toUInt32_eq_ofInt {k : Nat} (hk : k ≤ 32) (off : Int) :
    BitVec.ofNat k (Int32.ofInt off).toUInt32.toNat = BitVec.ofInt k off := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have hpow_pos : (2 ^ k : Nat) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos k)
  have hdvd : ((2 ^ k : Nat) : Int) ∣ ((2 ^ 32 : Nat) : Int) :=
    Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 hk)
  have hbv : (Int32.ofInt off).toUInt32.toNat = (off % ((2 ^ 32 : Nat) : Int)).toNat := by
    change (BitVec.ofInt 32 off).toNat = _
    rw [BitVec.toNat_ofInt]
  have hnn32 : 0 ≤ off % ((2 ^ 32 : Nat) : Int) := Int.emod_nonneg _ (by decide)
  have hnnk : 0 ≤ off % ((2 ^ k : Nat) : Int) :=
    Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hpow_pos)
  have hmod : (off % ((2 ^ 32 : Nat) : Int)) % ((2 ^ k : Nat) : Int) = off % ((2 ^ k : Nat) : Int) :=
    Int.emod_emod_of_dvd _ hdvd
  have hcast : ((((Int32.ofInt off).toUInt32.toNat) % 2 ^ k : Nat) : Int) =
      off % ((2 ^ k : Nat) : Int) := by
    rw [Int.natCast_emod, hbv, Int.toNat_of_nonneg hnn32, hmod]
  omega

theorem bv_ofNat_u32_ofNat_eq {k : Nat} (hk : k ≤ 32) (n : Nat) :
    BitVec.ofNat k n.toUInt32.toNat = BitVec.ofNat k n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, UInt32.toNat_ofNat']
  have hdvd : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk
  exact Nat.mod_mod_of_dvd n hdvd

private theorem bv_signExtend_eq_ofInt_toInt {w v : Nat} (hw1 : 1 ≤ w) (hw : w ≤ v) (x : BitVec w) :
    BitVec.signExtend v x = BitVec.ofInt v x.toInt := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend, Nat.min_eq_right hw, BitVec.toInt_ofInt]
  have hx := x.toInt_lt
  have hx2 := x.le_toInt
  have h2w : ((2 ^ w : Nat) : Int) = 2 * (2 ^ (w - 1) : Int) := by
    obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by simp [Nat.pow_succ, Nat.mul_comm]
    exact_mod_cast this
  have h2v : ((2 ^ v : Nat) : Int) = 2 * (2 ^ (v - 1) : Int) := by
    obtain ⟨k, rfl⟩ : ∃ k, v = k + 1 := ⟨v - 1, by omega⟩
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by simp [Nat.pow_succ, Nat.mul_comm]
    exact_mod_cast this
  have hpow : (2 ^ (w - 1) : Int) ≤ (2 ^ (v - 1) : Int) := by
    have : 2 ^ (w - 1) ≤ 2 ^ (v - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast this
  have hL : x.toInt.bmod (2 ^ w) = x.toInt := Int.bmod_eq_of_le (by omega) (by omega)
  have hR : x.toInt.bmod (2 ^ v) = x.toInt := Int.bmod_eq_of_le (by omega) (by omega)
  rw [hL, hR]

/-- Exact unboxed `sext32To64` (1 `sxtw` instruction, zero `Int` allocation). -/
@[inline] def fastSext32To64 (x : Int32) : UInt64 :=
  x.toInt64.toUInt64

@[csimp] theorem sext32To64_eq_fast : Trjitt.Sbpf.sext32To64 = fastSext32To64 := by
  funext x
  unfold Trjitt.Sbpf.sext32To64 fastSext32To64
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.ofInt 64 x.toBitVec.toInt = BitVec.signExtend 64 x.toBitVec
  exact (bv_signExtend_eq_ofInt_toInt (by decide) (by decide) x.toBitVec).symm

theorem fastSext16To64_eq (off : Int16) :
    off.toInt64.toUInt64 = sextInt64 off.toInt := by
  unfold sextInt64
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.signExtend 64 off.toBitVec = BitVec.ofInt 64 off.toBitVec.toInt
  exact bv_signExtend_eq_ofInt_toInt (by decide) (by decide) off.toBitVec

/-- Exact unboxed `imm12` range check for `Int32` (`0 ≤ imm.toInt ∧ imm.toInt < 4096`). -/
theorem i32_in_imm12_iff (imm : Int32) :
    (imm.toUInt32 < 4096) ↔ (0 ≤ imm.toInt ∧ imm.toInt < 4096) := by
  have hbv : imm.toInt = imm.toBitVec.toInt := rfl
  have hu : imm.toUInt32.toNat = imm.toBitVec.toNat := rfl
  have hlt : imm.toBitVec.toNat < 2 ^ 32 := imm.toBitVec.isLt
  rw [hbv, BitVec.toInt_eq_toNat_cond, UInt32.lt_iff_toNat_lt, hu]
  change imm.toBitVec.toNat < 4096 ↔ _
  split <;> omega

theorem i32_imm12_toNat (imm : Int32) (h : imm.toUInt32 < 4096) :
    imm.toInt.toNat = imm.toUInt32.toNat := by
  have h1 := (i32_in_imm12_iff imm).mp h
  have hbv : imm.toInt = imm.toBitVec.toInt := rfl
  have hu : imm.toUInt32.toNat = imm.toBitVec.toNat := rfl
  rw [hbv, BitVec.toInt_eq_toNat_cond] at h1 ⊢
  rw [hu]
  by_cases hc : 2 * imm.toBitVec.toNat < 2 ^ 32 <;> simp only [hc, ↓reduceIte] at h1 ⊢ <;> omega

/-- Exact unboxed `Int32` zero, positive/negative `imm12`, and `LSL #12` shifted `imm12` checks. -/
theorem i32_zero_iff (imm : Int32) : (imm.toUInt32 == 0) = (imm.toInt == 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  have hbv : imm.toInt = imm.toBitVec.toInt := rfl
  have hu : imm.toUInt32.toNat = imm.toBitVec.toNat := rfl
  have hlt : imm.toBitVec.toNat < 2 ^ 32 := imm.toBitVec.isLt
  constructor
  · intro h
    have h0 : imm.toUInt32.toNat = 0 := by rw [h]; rfl
    rw [hbv, BitVec.toInt_eq_toNat_cond]
    rw [hu] at h0; simp [h0]
  · intro h
    rw [hbv, BitVec.toInt_eq_toNat_cond] at h
    have h0 : imm.toBitVec.toNat = 0 := by
      by_cases hc : 2 * imm.toBitVec.toNat < 2 ^ 32 <;> simp only [hc, ↓reduceIte] at h <;> omega
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change imm.toBitVec.toNat = 0; exact h0

theorem i32_pos_imm12_iff (imm : Int32) :
    (0 < imm.toUInt32 ∧ imm.toUInt32 < 4096) ↔ (0 < imm.toInt ∧ imm.toInt < 4096) := by
  have hbv : imm.toInt = imm.toBitVec.toInt := rfl
  have hu : imm.toUInt32.toNat = imm.toBitVec.toNat := rfl
  have hlt : imm.toBitVec.toNat < 2 ^ 32 := imm.toBitVec.isLt
  rw [hbv, BitVec.toInt_eq_toNat_cond, UInt32.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt, hu]
  change (0 < imm.toBitVec.toNat ∧ imm.toBitVec.toNat < 4096) ↔ _
  split <;> omega

theorem i32_neg_imm12_iff (imm : Int32) :
    (0 < (0 - imm.toUInt32) ∧ (0 - imm.toUInt32) < 4096) ↔ (-4096 < imm.toInt ∧ imm.toInt < 0) := by
  have hbv : imm.toInt = imm.toBitVec.toInt := rfl
  have hlt : imm.toBitVec.toNat < 2 ^ 32 := imm.toBitVec.isLt
  have hneg : (0 - imm.toUInt32).toNat = (2 ^ 32 - imm.toBitVec.toNat) % 2 ^ 32 := by
    change (0#32 - imm.toBitVec).toNat = _
    rw [BitVec.toNat_sub]; simp
  rw [hbv, BitVec.toInt_eq_toNat_cond, UInt32.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt, hneg]
  change (0 < (4294967296 - imm.toBitVec.toNat) % 4294967296 ∧
          (4294967296 - imm.toBitVec.toNat) % 4294967296 < 4096) ↔ _
  split <;> omega

theorem i32_neg_imm12_toNat (imm : Int32) (h : 0 < (0 - imm.toUInt32) ∧ (0 - imm.toUInt32) < 4096) :
    (-imm.toInt).toNat = (0 - imm.toUInt32).toNat := by
  have h1 := (i32_neg_imm12_iff imm).mp h
  have hbv : imm.toInt = imm.toBitVec.toInt := rfl
  have hlt : imm.toBitVec.toNat < 2 ^ 32 := imm.toBitVec.isLt
  have hneg : (0 - imm.toUInt32).toNat = (2 ^ 32 - imm.toBitVec.toNat) % 2 ^ 32 := by
    change (0#32 - imm.toBitVec).toNat = _
    rw [BitVec.toNat_sub]; simp
  rw [hbv, BitVec.toInt_eq_toNat_cond] at h1 ⊢
  rw [hneg]
  by_cases hc : 2 * imm.toBitVec.toNat < 2 ^ 32 <;> simp only [hc, ↓reduceIte] at h1 ⊢ <;> omega

theorem i32_pos_imm12_sh1_iff (imm : Int32) :
    (0 < imm.toUInt32 ∧ imm.toUInt32 < 0x1000000 ∧ ((imm.toUInt32 &&& 0xFFF) == 0) = true) ↔
    (0 < imm.toInt ∧ imm.toInt < 4096 * 4096 ∧ (imm.toInt % 4096 == 0) = true) := by
  have hbv : imm.toInt = imm.toBitVec.toInt := rfl
  have hu : imm.toUInt32.toNat = imm.toBitVec.toNat := rfl
  have hlt : imm.toBitVec.toNat < 2 ^ 32 := imm.toBitVec.isLt
  have hand : (imm.toUInt32 &&& 0xFFF).toNat = imm.toBitVec.toNat % 4096 := by
    rw [UInt32.toNat_and, hu]
    have hm : (0xFFF : UInt32).toNat = 2 ^ 12 - 1 := by decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  have hmod_iff : ((imm.toUInt32 &&& 0xFFF) == 0) = true ↔ imm.toBitVec.toNat % 4096 = 0 := by
    simp only [beq_iff_eq]
    constructor
    · intro h; have : (imm.toUInt32 &&& 0xFFF).toNat = 0 := by rw [h]; rfl
      omega
    · intro h; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (imm.toUInt32 &&& 0xFFF).toNat = 0; omega
  rw [hbv, BitVec.toInt_eq_toNat_cond, UInt32.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt, hu, hmod_iff]
  simp only [beq_iff_eq]
  change (0 < imm.toBitVec.toNat ∧ imm.toBitVec.toNat < 16777216 ∧ imm.toBitVec.toNat % 4096 = 0) ↔ _
  split <;> omega

theorem i32_pos_imm12_sh1_toNat (imm : Int32)
    (h : 0 < imm.toUInt32 ∧ imm.toUInt32 < 0x1000000 ∧ ((imm.toUInt32 &&& 0xFFF) == 0) = true) :
    imm.toInt.toNat / 4096 = (imm.toUInt32 >>> 12).toNat := by
  have h1 := (i32_pos_imm12_sh1_iff imm).mp h
  have hbv : imm.toInt = imm.toBitVec.toInt := rfl
  have hu : imm.toUInt32.toNat = imm.toBitVec.toNat := rfl
  have hsh : (imm.toUInt32 >>> 12).toNat = imm.toBitVec.toNat / 4096 := by
    rw [UInt32.toNat_shiftRight, hu]
    have h12 : (12 : UInt32).toNat % 32 = 12 := by decide
    rw [h12, Nat.shiftRight_eq_div_pow]
  rw [hbv, BitVec.toInt_eq_toNat_cond] at h1 ⊢
  rw [hsh]
  by_cases hc : 2 * imm.toBitVec.toNat < 2 ^ 32 <;> simp only [hc, ↓reduceIte] at h1 ⊢ <;> omega

theorem i32_neg_imm12_sh1_iff (imm : Int32) :
    (0 < (0 - imm.toUInt32) ∧ (0 - imm.toUInt32) < 0x1000000 ∧ (((0 - imm.toUInt32) &&& 0xFFF) == 0) = true) ↔
    (-4096 * 4096 < imm.toInt ∧ imm.toInt < 0 ∧ ((-imm.toInt) % 4096 == 0) = true) := by
  have hbv : imm.toInt = imm.toBitVec.toInt := rfl
  have hlt : imm.toBitVec.toNat < 2 ^ 32 := imm.toBitVec.isLt
  have hneg : (0 - imm.toUInt32).toNat = (2 ^ 32 - imm.toBitVec.toNat) % 2 ^ 32 := by
    change (0#32 - imm.toBitVec).toNat = _
    rw [BitVec.toNat_sub]; simp
  have hand : ((0 - imm.toUInt32) &&& 0xFFF).toNat = (0 - imm.toUInt32).toNat % 4096 := by
    rw [UInt32.toNat_and]
    have hm : (0xFFF : UInt32).toNat = 2 ^ 12 - 1 := by decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  have hmod_iff : (((0 - imm.toUInt32) &&& 0xFFF) == 0) = true ↔ (0 - imm.toUInt32).toNat % 4096 = 0 := by
    simp only [beq_iff_eq]
    constructor
    · intro h; have : ((0 - imm.toUInt32) &&& 0xFFF).toNat = 0 := by rw [h]; rfl
      omega
    · intro h; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change ((0 - imm.toUInt32) &&& 0xFFF).toNat = 0; omega
  rw [hbv, BitVec.toInt_eq_toNat_cond, UInt32.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt, hmod_iff, hneg]
  simp only [beq_iff_eq]
  change (0 < (4294967296 - imm.toBitVec.toNat) % 4294967296 ∧
          (4294967296 - imm.toBitVec.toNat) % 4294967296 < 16777216 ∧
          ((4294967296 - imm.toBitVec.toNat) % 4294967296) % 4096 = 0) ↔ _
  split <;> omega

theorem i32_neg_imm12_sh1_toNat (imm : Int32)
    (h : 0 < (0 - imm.toUInt32) ∧ (0 - imm.toUInt32) < 0x1000000 ∧ (((0 - imm.toUInt32) &&& 0xFFF) == 0) = true) :
    (-imm.toInt).toNat / 4096 = ((0 - imm.toUInt32) >>> 12).toNat := by
  have h1 := (i32_neg_imm12_sh1_iff imm).mp h
  have hbv : imm.toInt = imm.toBitVec.toInt := rfl
  have hlt : imm.toBitVec.toNat < 2 ^ 32 := imm.toBitVec.isLt
  have hneg : (0 - imm.toUInt32).toNat = (2 ^ 32 - imm.toBitVec.toNat) % 2 ^ 32 := by
    change (0#32 - imm.toBitVec).toNat = _
    rw [BitVec.toNat_sub]; simp
  have hsh : ((0 - imm.toUInt32) >>> 12).toNat = (0 - imm.toUInt32).toNat / 4096 := by
    rw [UInt32.toNat_shiftRight]
    have h12 : (12 : UInt32).toNat % 32 = 12 := by decide
    rw [h12, Nat.shiftRight_eq_div_pow]
  rw [hbv, BitVec.toInt_eq_toNat_cond] at h1 ⊢
  rw [hsh, hneg]
  by_cases hc : 2 * imm.toBitVec.toNat < 2 ^ 32 <;> simp only [hc, ↓reduceIte] at h1 ⊢ <;> omega

/-- Exact unboxed 16-bit signed offset checks (`0 < off < 4096` and `-4096 < off < 0`). -/
theorem i16_pos_imm12_iff (off : Int16) :
    (0 < off.toUInt16 ∧ off.toUInt16 < 4096) ↔ (0 < off.toInt ∧ off.toInt < 4096) := by
  have hbv : off.toInt = off.toBitVec.toInt := rfl
  have hu : off.toUInt16.toNat = off.toBitVec.toNat := rfl
  have hlt : off.toBitVec.toNat < 2 ^ 16 := off.toBitVec.isLt
  rw [hbv, BitVec.toInt_eq_toNat_cond, UInt16.lt_iff_toNat_lt, UInt16.lt_iff_toNat_lt, hu]
  change (0 < off.toBitVec.toNat ∧ off.toBitVec.toNat < 4096) ↔ _
  split <;> omega

theorem i16_neg_imm12_iff (off : Int16) :
    (0 < (0 - off.toUInt16) ∧ (0 - off.toUInt16) < 4096) ↔ (-4096 < off.toInt ∧ off.toInt < 0) := by
  have hbv : off.toInt = off.toBitVec.toInt := rfl
  have hlt : off.toBitVec.toNat < 2 ^ 16 := off.toBitVec.isLt
  have hneg : (0 - off.toUInt16).toNat = (2 ^ 16 - off.toBitVec.toNat) % 2 ^ 16 := by
    change (0#16 - off.toBitVec).toNat = _
    rw [BitVec.toNat_sub]
    simp
  rw [hbv, BitVec.toInt_eq_toNat_cond, UInt16.lt_iff_toNat_lt, UInt16.lt_iff_toNat_lt, hneg]
  change (0 < (65536 - off.toBitVec.toNat) % 65536 ∧ (65536 - off.toBitVec.toNat) % 65536 < 4096) ↔ _
  split <;> omega

theorem i16_pos_imm12_toNat (off : Int16) (h : 0 < off.toUInt16 ∧ off.toUInt16 < 4096) :
    off.toInt.toNat = off.toUInt16.toNat := by
  have h1 := (i16_pos_imm12_iff off).mp h
  have hbv : off.toInt = off.toBitVec.toInt := rfl
  have hu : off.toUInt16.toNat = off.toBitVec.toNat := rfl
  rw [hbv, BitVec.toInt_eq_toNat_cond] at h1 ⊢
  rw [hu]
  by_cases hc : 2 * off.toBitVec.toNat < 2 ^ 16 <;> simp only [hc, ↓reduceIte] at h1 ⊢ <;> omega

theorem i16_neg_imm12_toNat (off : Int16) (h : 0 < (0 - off.toUInt16) ∧ (0 - off.toUInt16) < 4096) :
    (-off.toInt).toNat = (0 - off.toUInt16).toNat := by
  have h1 := (i16_neg_imm12_iff off).mp h
  have hbv : off.toInt = off.toBitVec.toInt := rfl
  have hlt : off.toBitVec.toNat < 2 ^ 16 := off.toBitVec.isLt
  have hneg : (0 - off.toUInt16).toNat = (2 ^ 16 - off.toBitVec.toNat) % 2 ^ 16 := by
    change (0#16 - off.toBitVec).toNat = _
    rw [BitVec.toNat_sub]
    simp
  rw [hbv, BitVec.toInt_eq_toNat_cond] at h1 ⊢
  rw [hneg]
  by_cases hc : 2 * off.toBitVec.toNat < 2 ^ 16 <;> simp only [hc, ↓reduceIte] at h1 ⊢ <;> omega

theorem u64_chunk0 (imm : UInt64) : (imm &&& 0xFFFF).toUInt32.toNat = imm.toNat % 65536 := by
  rw [UInt64.toNat_toUInt32, UInt64.toNat_and]
  have h1 : (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 := by decide
  rw [h1, Nat.and_two_pow_sub_one_eq_mod]
  have hlt : imm.toNat % 2 ^ 16 < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  exact Nat.mod_eq_of_lt hlt

theorem u64_chunk1 (imm : UInt64) :
    ((imm >>> 16) &&& 0xFFFF).toUInt32.toNat = (imm.toNat / 65536) % 65536 := by
  rw [UInt64.toNat_toUInt32, UInt64.toNat_and, UInt64.toNat_shiftRight]
  have h1 : (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 := by decide
  have h16 : (16 : UInt64).toNat % 64 = 16 := by decide
  rw [h1, h16, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  have hlt : (imm.toNat / 2 ^ 16) % 2 ^ 16 < 2 ^ 32 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  exact Nat.mod_eq_of_lt hlt

theorem u64_chunk2 (imm : UInt64) :
    ((imm >>> 32) &&& 0xFFFF).toUInt32.toNat = (imm.toNat / 4294967296) % 65536 := by
  rw [UInt64.toNat_toUInt32, UInt64.toNat_and, UInt64.toNat_shiftRight]
  have h1 : (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 := by decide
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [h1, h32, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  have hlt : (imm.toNat / 2 ^ 32) % 2 ^ 16 < 2 ^ 32 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  exact Nat.mod_eq_of_lt hlt

theorem u64_chunk3 (imm : UInt64) :
    (imm >>> 48).toUInt32.toNat = (imm.toNat / 281474976710656) % 65536 := by
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
  have h48 : (48 : UInt64).toNat % 64 = 48 := by decide
  rw [h48, Nat.shiftRight_eq_div_pow]
  have himm : imm.toNat < 2 ^ 64 := imm.toBitVec.isLt
  have hq : imm.toNat / 2 ^ 48 < 2 ^ 16 := by omega
  have h32 : imm.toNat / 2 ^ 48 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt hq]

end Bridges

/-! ## 2. Unboxed `UInt32` ARMv8-A Word Encoders & Universal Equivalence Proofs -/

section FastWordEncoders

/-! ### 2.1 Unboxed `UInt32` Register & Condition Constants -/

@[inline] def fastSbpfGpr (r : Reg) : UInt32 := r.toUInt32 + 1

abbrev uCtx       : UInt32 := 0
abbrev uCu        : UInt32 := 12
abbrev uTmp1      : UInt32 := 13
abbrev uTmp2      : UInt32 := 14
abbrev uTmp3      : UInt32 := 15
abbrev uWin       : UInt32 := 16
abbrev uSWin      : UInt32 := 17
abbrev uCallDepth : UInt32 := 19
abbrev uLr        : UInt32 := 30
abbrev uSpZr      : UInt32 := 31

namespace FastCond
abbrev eq : UInt32 := 0x0
abbrev ne : UInt32 := 0x1
abbrev cs : UInt32 := 0x2
abbrev hs : UInt32 := 0x2
abbrev cc : UInt32 := 0x3
abbrev lo : UInt32 := 0x3
abbrev mi : UInt32 := 0x4
abbrev pl : UInt32 := 0x5
abbrev hi : UInt32 := 0x8
abbrev ls : UInt32 := 0x9
abbrev ge : UInt32 := 0xa
abbrev lt : UInt32 := 0xb
abbrev gt : UInt32 := 0xc
abbrev le : UInt32 := 0xd
abbrev al : UInt32 := 0xe
end FastCond

@[inline] def fastJmpCondToArmCond : Sbpf.JmpCond → UInt32
  | .eq  => FastCond.eq
  | .ne  => FastCond.ne
  | .gt  => FastCond.hi
  | .ge  => FastCond.hs
  | .lt  => FastCond.lo
  | .le  => FastCond.ls
  | .sgt => FastCond.gt
  | .sge => FastCond.ge
  | .slt => FastCond.lt
  | .sle => FastCond.le
  | .set => FastCond.ne

theorem fastJmpCondToArmCond_eq (c : Sbpf.JmpCond) :
    BitVec.ofNat 4 (fastJmpCondToArmCond c).toNat = jmpCondToArmCond c := by
  cases c <;> rfl

theorem fastSbpfGpr_eq (r : Reg) :
    BitVec.ofNat 5 (fastSbpfGpr r).toNat = sbpfGpr r.toNat := by
  unfold fastSbpfGpr sbpfGpr
  apply BitVec.eq_of_toNat_eq
  have hr : r.toNat < 256 := r.toBitVec.isLt
  have h1 : (r.toUInt32 + 1).toNat = r.toNat + 1 := by
    rw [UInt32.toNat_add, UInt8.toNat_toUInt32]
    have h1' : (1 : UInt32).toNat = 1 := rfl
    rw [h1', Nat.mod_eq_of_lt (by omega)]
  simp [h1]

/-! ### 2.2 Unboxed `UInt32` DPI / DPR / BR / LDST Instruction Word Encoders -/

-- DPI: Add/Sub Immediate
@[inline] def fastAddImm64 (rd rn imm12 : UInt32) (sh : UInt32 := 0) : UInt32 :=
  (0x91000000 : UInt32) ||| ((sh &&& 0x1) <<< 22) ||| ((imm12 &&& 0xFFF) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastAddsImm64 (rd rn imm12 : UInt32) (sh : UInt32 := 0) : UInt32 :=
  (0xb1000000 : UInt32) ||| ((sh &&& 0x1) <<< 22) ||| ((imm12 &&& 0xFFF) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastSubImm64 (rd rn imm12 : UInt32) (sh : UInt32 := 0) : UInt32 :=
  (0xd1000000 : UInt32) ||| ((sh &&& 0x1) <<< 22) ||| ((imm12 &&& 0xFFF) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastSubsImm64 (rd rn imm12 : UInt32) (sh : UInt32 := 0) : UInt32 :=
  (0xf1000000 : UInt32) ||| ((sh &&& 0x1) <<< 22) ||| ((imm12 &&& 0xFFF) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastAddImm32 (rd rn imm12 : UInt32) (sh : UInt32 := 0) : UInt32 :=
  (0x11000000 : UInt32) ||| ((sh &&& 0x1) <<< 22) ||| ((imm12 &&& 0xFFF) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastAddsImm32 (rd rn imm12 : UInt32) (sh : UInt32 := 0) : UInt32 :=
  (0x31000000 : UInt32) ||| ((sh &&& 0x1) <<< 22) ||| ((imm12 &&& 0xFFF) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastSubImm32 (rd rn imm12 : UInt32) (sh : UInt32 := 0) : UInt32 :=
  (0x51000000 : UInt32) ||| ((sh &&& 0x1) <<< 22) ||| ((imm12 &&& 0xFFF) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastSubsImm32 (rd rn imm12 : UInt32) (sh : UInt32 := 0) : UInt32 :=
  (0x71000000 : UInt32) ||| ((sh &&& 0x1) <<< 22) ||| ((imm12 &&& 0xFFF) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

-- DPI: Move Wide Immediate & Bitfield
@[inline] def fastMovz64 (rd imm16 : UInt32) (hw : UInt32 := 0) : UInt32 :=
  (0xd2800000 : UInt32) ||| ((hw &&& 0x3) <<< 21) ||| ((imm16 &&& 0xFFFF) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastMovn64 (rd imm16 : UInt32) (hw : UInt32 := 0) : UInt32 :=
  (0x92800000 : UInt32) ||| ((hw &&& 0x3) <<< 21) ||| ((imm16 &&& 0xFFFF) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastMovk64 (rd imm16 hw : UInt32) : UInt32 :=
  (0xf2800000 : UInt32) ||| ((hw &&& 0x3) <<< 21) ||| ((imm16 &&& 0xFFFF) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastMovz32 (rd imm16 : UInt32) (hw : UInt32 := 0) : UInt32 :=
  (0x52800000 : UInt32) ||| ((hw &&& 0x3) <<< 21) ||| ((imm16 &&& 0xFFFF) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastMovn32 (rd imm16 : UInt32) (hw : UInt32 := 0) : UInt32 :=
  (0x12800000 : UInt32) ||| ((hw &&& 0x3) <<< 21) ||| ((imm16 &&& 0xFFFF) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastMovk32 (rd imm16 hw : UInt32) : UInt32 :=
  (0x72800000 : UInt32) ||| ((hw &&& 0x3) <<< 21) ||| ((imm16 &&& 0xFFFF) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastAndImm64 (rd rn immr imms : UInt32) : UInt32 :=
  (0x92400000 : UInt32) ||| ((immr &&& 0x3F) <<< 16) ||| ((imms &&& 0x3F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastAndLowBits64 (rd rn : UInt32) (k : Nat) : UInt32 :=
  fastAndImm64 rd rn 0 (k - 1).toUInt32

@[inline] def fastUbfm64 (rd rn immr imms : UInt32) : UInt32 :=
  (0xd3400000 : UInt32) ||| ((immr &&& 0x3F) <<< 16) ||| ((imms &&& 0x3F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastSbfm64 (rd rn immr imms : UInt32) : UInt32 :=
  (0x93400000 : UInt32) ||| ((immr &&& 0x3F) <<< 16) ||| ((imms &&& 0x3F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastUbfm32 (rd rn immr imms : UInt32) : UInt32 :=
  (0x53000000 : UInt32) ||| ((immr &&& 0x1F) <<< 16) ||| ((imms &&& 0x1F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastSbfm32 (rd rn immr imms : UInt32) : UInt32 :=
  (0x13000000 : UInt32) ||| ((immr &&& 0x1F) <<< 16) ||| ((imms &&& 0x1F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] abbrev fastSxtw (rd rn : UInt32) : UInt32 := fastSbfm64 rd rn 0 31
@[inline] abbrev fastUxth64 (rd rn : UInt32) : UInt32 := fastUbfm64 rd rn 0 15
@[inline] def fastLslImm64 (rd rn : UInt32) (sh : Nat) : UInt32 :=
  fastUbfm64 rd rn ((64 - sh) % 64).toUInt32 (63 - sh).toUInt32
@[inline] def fastLsrImm64 (rd rn sh : UInt32) : UInt32 := fastUbfm64 rd rn sh 63
@[inline] def fastAsrImm64 (rd rn sh : UInt32) : UInt32 := fastSbfm64 rd rn sh 63
@[inline] def fastUbfx64 (rd rn : UInt32) (lsb width : Nat) : UInt32 :=
  fastUbfm64 rd rn lsb.toUInt32 (lsb + width - 1).toUInt32
@[inline] def fastLslImm32 (rd rn : UInt32) (sh : Nat) : UInt32 :=
  fastUbfm32 rd rn ((32 - sh) % 32).toUInt32 (31 - sh).toUInt32
@[inline] def fastLsrImm32 (rd rn sh : UInt32) : UInt32 := fastUbfm32 rd rn sh 31
@[inline] def fastAsrImm32 (rd rn sh : UInt32) : UInt32 := fastSbfm32 rd rn sh 31

-- DPR: Add/Sub/Logical Shifted Register
@[inline] def fastAddReg64 (rd rn rm : UInt32) (shift : UInt32 := 0) (imm6 : UInt32 := 0) : UInt32 :=
  (0x8b000000 : UInt32) ||| ((shift &&& 0x3) <<< 22) ||| ((rm &&& 0x1F) <<< 16) ||| ((imm6 &&& 0x3F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastAddsReg64 (rd rn rm : UInt32) (shift : UInt32 := 0) (imm6 : UInt32 := 0) : UInt32 :=
  (0xab000000 : UInt32) ||| ((shift &&& 0x3) <<< 22) ||| ((rm &&& 0x1F) <<< 16) ||| ((imm6 &&& 0x3F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastSubReg64 (rd rn rm : UInt32) (shift : UInt32 := 0) (imm6 : UInt32 := 0) : UInt32 :=
  (0xcb000000 : UInt32) ||| ((shift &&& 0x3) <<< 22) ||| ((rm &&& 0x1F) <<< 16) ||| ((imm6 &&& 0x3F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastSubsReg64 (rd rn rm : UInt32) (shift : UInt32 := 0) (imm6 : UInt32 := 0) : UInt32 :=
  (0xeb000000 : UInt32) ||| ((shift &&& 0x3) <<< 22) ||| ((rm &&& 0x1F) <<< 16) ||| ((imm6 &&& 0x3F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastAddReg32 (rd rn rm : UInt32) (shift : UInt32 := 0) (imm6 : UInt32 := 0) : UInt32 :=
  (0x0b000000 : UInt32) ||| ((shift &&& 0x3) <<< 22) ||| ((rm &&& 0x1F) <<< 16) ||| ((imm6 &&& 0x3F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastSubReg32 (rd rn rm : UInt32) (shift : UInt32 := 0) (imm6 : UInt32 := 0) : UInt32 :=
  (0x4b000000 : UInt32) ||| ((shift &&& 0x3) <<< 22) ||| ((rm &&& 0x1F) <<< 16) ||| ((imm6 &&& 0x3F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastSubsReg32 (rd rn rm : UInt32) (shift : UInt32 := 0) (imm6 : UInt32 := 0) : UInt32 :=
  (0x6b000000 : UInt32) ||| ((shift &&& 0x3) <<< 22) ||| ((rm &&& 0x1F) <<< 16) ||| ((imm6 &&& 0x3F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastAndReg64 (rd rn rm : UInt32) (shift : UInt32 := 0) (imm6 : UInt32 := 0) : UInt32 :=
  (0x8a000000 : UInt32) ||| ((shift &&& 0x3) <<< 22) ||| ((rm &&& 0x1F) <<< 16) ||| ((imm6 &&& 0x3F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastOrrReg64 (rd rn rm : UInt32) (shift : UInt32 := 0) (imm6 : UInt32 := 0) : UInt32 :=
  (0xaa000000 : UInt32) ||| ((shift &&& 0x3) <<< 22) ||| ((rm &&& 0x1F) <<< 16) ||| ((imm6 &&& 0x3F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastEorReg64 (rd rn rm : UInt32) (shift : UInt32 := 0) (imm6 : UInt32 := 0) : UInt32 :=
  (0xca000000 : UInt32) ||| ((shift &&& 0x3) <<< 22) ||| ((rm &&& 0x1F) <<< 16) ||| ((imm6 &&& 0x3F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastAndsReg64 (rd rn rm : UInt32) (shift : UInt32 := 0) (imm6 : UInt32 := 0) : UInt32 :=
  (0xea000000 : UInt32) ||| ((shift &&& 0x3) <<< 22) ||| ((rm &&& 0x1F) <<< 16) ||| ((imm6 &&& 0x3F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastAndReg32 (rd rn rm : UInt32) (shift : UInt32 := 0) (imm6 : UInt32 := 0) : UInt32 :=
  (0x0a000000 : UInt32) ||| ((shift &&& 0x3) <<< 22) ||| ((rm &&& 0x1F) <<< 16) ||| ((imm6 &&& 0x3F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastOrrReg32 (rd rn rm : UInt32) (shift : UInt32 := 0) (imm6 : UInt32 := 0) : UInt32 :=
  (0x2a000000 : UInt32) ||| ((shift &&& 0x3) <<< 22) ||| ((rm &&& 0x1F) <<< 16) ||| ((imm6 &&& 0x3F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastEorReg32 (rd rn rm : UInt32) (shift : UInt32 := 0) (imm6 : UInt32 := 0) : UInt32 :=
  (0x4a000000 : UInt32) ||| ((shift &&& 0x3) <<< 22) ||| ((rm &&& 0x1F) <<< 16) ||| ((imm6 &&& 0x3F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastAndsReg32 (rd rn rm : UInt32) (shift : UInt32 := 0) (imm6 : UInt32 := 0) : UInt32 :=
  (0x6a000000 : UInt32) ||| ((shift &&& 0x3) <<< 22) ||| ((rm &&& 0x1F) <<< 16) ||| ((imm6 &&& 0x3F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] abbrev fastMovReg64 (rd rm : UInt32) : UInt32 := fastOrrReg64 rd 31 rm
@[inline] abbrev fastMovReg32 (rd rm : UInt32) : UInt32 := fastOrrReg32 rd 31 rm
@[inline] abbrev fastNegReg64 (rd rm : UInt32) : UInt32 := fastSubReg64 rd 31 rm
@[inline] abbrev fastNegReg32 (rd rm : UInt32) : UInt32 := fastSubReg32 rd 31 rm
@[inline] abbrev fastCmpReg64 (rn rm : UInt32) : UInt32 := fastSubsReg64 31 rn rm
@[inline] abbrev fastCmpReg32 (rn rm : UInt32) : UInt32 := fastSubsReg32 31 rn rm
@[inline] abbrev fastCmpImm64 (rn imm12 : UInt32) : UInt32 := fastSubsImm64 31 rn imm12
@[inline] abbrev fastTstReg64 (rn rm : UInt32) : UInt32 := fastAndsReg64 31 rn rm
@[inline] abbrev fastTstReg32 (rn rm : UInt32) : UInt32 := fastAndsReg32 31 rn rm

@[inline] def fastCsel64 (rd rn rm cond : UInt32) : UInt32 :=
  (0x9a800000 : UInt32) ||| ((rm &&& 0x1F) <<< 16) ||| ((cond &&& 0xF) <<< 12) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastCsel32 (rd rn rm cond : UInt32) : UInt32 :=
  (0x1a800000 : UInt32) ||| ((rm &&& 0x1F) <<< 16) ||| ((cond &&& 0xF) <<< 12) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

-- DPR: Shifts, Division, Multiply-Add/Sub, Byte Reverse
@[inline] def fastLslv64 (rd rn rm : UInt32) : UInt32 :=
  (0x9ac02000 : UInt32) ||| ((rm &&& 0x1F) <<< 16) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastLsrv64 (rd rn rm : UInt32) : UInt32 :=
  (0x9ac02400 : UInt32) ||| ((rm &&& 0x1F) <<< 16) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastAsrv64 (rd rn rm : UInt32) : UInt32 :=
  (0x9ac02800 : UInt32) ||| ((rm &&& 0x1F) <<< 16) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastRorv64 (rd rn rm : UInt32) : UInt32 :=
  (0x9ac02c00 : UInt32) ||| ((rm &&& 0x1F) <<< 16) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastLslv32 (rd rn rm : UInt32) : UInt32 :=
  (0x1ac02000 : UInt32) ||| ((rm &&& 0x1F) <<< 16) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastLsrv32 (rd rn rm : UInt32) : UInt32 :=
  (0x1ac02400 : UInt32) ||| ((rm &&& 0x1F) <<< 16) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastAsrv32 (rd rn rm : UInt32) : UInt32 :=
  (0x1ac02800 : UInt32) ||| ((rm &&& 0x1F) <<< 16) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastRorv32 (rd rn rm : UInt32) : UInt32 :=
  (0x1ac02c00 : UInt32) ||| ((rm &&& 0x1F) <<< 16) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastUdiv64 (rd rn rm : UInt32) : UInt32 :=
  (0x9ac00800 : UInt32) ||| ((rm &&& 0x1F) <<< 16) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastSdiv64 (rd rn rm : UInt32) : UInt32 :=
  (0x9ac00c00 : UInt32) ||| ((rm &&& 0x1F) <<< 16) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastUdiv32 (rd rn rm : UInt32) : UInt32 :=
  (0x1ac00800 : UInt32) ||| ((rm &&& 0x1F) <<< 16) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastSdiv32 (rd rn rm : UInt32) : UInt32 :=
  (0x1ac00c00 : UInt32) ||| ((rm &&& 0x1F) <<< 16) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastMadd64 (rd rn rm ra : UInt32) : UInt32 :=
  (0x9b000000 : UInt32) ||| ((rm &&& 0x1F) <<< 16) ||| ((ra &&& 0x1F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastMsub64 (rd rn rm ra : UInt32) : UInt32 :=
  (0x9b008000 : UInt32) ||| ((rm &&& 0x1F) <<< 16) ||| ((ra &&& 0x1F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastMadd32 (rd rn rm ra : UInt32) : UInt32 :=
  (0x1b000000 : UInt32) ||| ((rm &&& 0x1F) <<< 16) ||| ((ra &&& 0x1F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastMsub32 (rd rn rm ra : UInt32) : UInt32 :=
  (0x1b008000 : UInt32) ||| ((rm &&& 0x1F) <<< 16) ||| ((ra &&& 0x1F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastUmulh64 (rd rn rm : UInt32) : UInt32 :=
  (0x9bc07c00 : UInt32) ||| ((rm &&& 0x1F) <<< 16) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastSmulh64 (rd rn rm : UInt32) : UInt32 :=
  (0x9b407c00 : UInt32) ||| ((rm &&& 0x1F) <<< 16) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] abbrev fastMul64 (rd rn rm : UInt32) : UInt32 := fastMadd64 rd rn rm 31
@[inline] abbrev fastMul32 (rd rn rm : UInt32) : UInt32 := fastMadd32 rd rn rm 31

@[inline] def fastRev16_32 (rd rn : UInt32) : UInt32 :=
  (0x5ac00400 : UInt32) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastRev32 (rd rn : UInt32) : UInt32 :=
  (0x5ac00800 : UInt32) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

@[inline] def fastRev64 (rd rn : UInt32) : UInt32 :=
  (0xdac00c00 : UInt32) ||| ((rn &&& 0x1F) <<< 5) ||| (rd &&& 0x1F)

-- BR: Branches
@[inline] def fastB (imm26 : UInt32) : UInt32 :=
  (0x14000000 : UInt32) ||| (imm26 &&& 0x03FFFFFF)

@[inline] def fastBl (imm26 : UInt32) : UInt32 :=
  (0x94000000 : UInt32) ||| (imm26 &&& 0x03FFFFFF)

@[inline] def fastBcond (cond imm19 : UInt32) : UInt32 :=
  (0x54000000 : UInt32) ||| ((imm19 &&& 0x7FFFF) <<< 5) ||| (cond &&& 0xF)

@[inline] def fastCbz64 (rt imm19 : UInt32) : UInt32 :=
  (0xb4000000 : UInt32) ||| ((imm19 &&& 0x7FFFF) <<< 5) ||| (rt &&& 0x1F)

@[inline] def fastCbnz64 (rt imm19 : UInt32) : UInt32 :=
  (0xb5000000 : UInt32) ||| ((imm19 &&& 0x7FFFF) <<< 5) ||| (rt &&& 0x1F)

@[inline] def fastCbz32 (rt imm19 : UInt32) : UInt32 :=
  (0x34000000 : UInt32) ||| ((imm19 &&& 0x7FFFF) <<< 5) ||| (rt &&& 0x1F)

@[inline] def fastCbnz32 (rt imm19 : UInt32) : UInt32 :=
  (0x35000000 : UInt32) ||| ((imm19 &&& 0x7FFFF) <<< 5) ||| (rt &&& 0x1F)

@[inline] def fastBr (rn : UInt32) : UInt32 :=
  (0xd61f0000 : UInt32) ||| ((rn &&& 0x1F) <<< 5)

@[inline] def fastBlr (rn : UInt32) : UInt32 :=
  (0xd63f0000 : UInt32) ||| ((rn &&& 0x1F) <<< 5)

@[inline] def fastRet (rn : UInt32 := 30) : UInt32 :=
  (0xd65f0000 : UInt32) ||| ((rn &&& 0x1F) <<< 5)

@[inline] def fastNop : UInt32 := 0xd503201f

-- LDST: Loads, Stores, Load/Store Pairs
@[inline] def fastLdr64 (rt rn : UInt32) (imm12 : UInt32 := 0) : UInt32 :=
  (0xf9400000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rt &&& 0x1F)

@[inline] def fastStr64 (rt rn : UInt32) (imm12 : UInt32 := 0) : UInt32 :=
  (0xf9000000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rt &&& 0x1F)

@[inline] def fastLdr32 (rt rn : UInt32) (imm12 : UInt32 := 0) : UInt32 :=
  (0xb9400000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rt &&& 0x1F)

@[inline] def fastStr32 (rt rn : UInt32) (imm12 : UInt32 := 0) : UInt32 :=
  (0xb9000000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rt &&& 0x1F)

@[inline] def fastLdrh (rt rn : UInt32) (imm12 : UInt32 := 0) : UInt32 :=
  (0x79400000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rt &&& 0x1F)

@[inline] def fastStrh (rt rn : UInt32) (imm12 : UInt32 := 0) : UInt32 :=
  (0x79000000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rt &&& 0x1F)

@[inline] def fastLdrb (rt rn : UInt32) (imm12 : UInt32 := 0) : UInt32 :=
  (0x39400000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rt &&& 0x1F)

@[inline] def fastStrb (rt rn : UInt32) (imm12 : UInt32 := 0) : UInt32 :=
  (0x39000000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rt &&& 0x1F)

@[inline] def fastLdur64 (rt rn : UInt32) (imm9 : UInt32 := 0) : UInt32 :=
  (0xf8400000 : UInt32) ||| ((imm9 &&& 0x1FF) <<< 12) ||| ((rn &&& 0x1F) <<< 5) ||| (rt &&& 0x1F)

@[inline] def fastStur64 (rt rn : UInt32) (imm9 : UInt32 := 0) : UInt32 :=
  (0xf8000000 : UInt32) ||| ((imm9 &&& 0x1FF) <<< 12) ||| ((rn &&& 0x1F) <<< 5) ||| (rt &&& 0x1F)

@[inline] def fastStp64Pre (rt rt2 rn imm7 : UInt32) : UInt32 :=
  (0xa9800000 : UInt32) ||| ((imm7 &&& 0x7F) <<< 15) ||| ((rt2 &&& 0x1F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rt &&& 0x1F)

@[inline] def fastLdp64Post (rt rt2 rn imm7 : UInt32) : UInt32 :=
  (0xa8c00000 : UInt32) ||| ((imm7 &&& 0x7F) <<< 15) ||| ((rt2 &&& 0x1F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rt &&& 0x1F)

@[inline] def fastStp64Signed (rt rt2 rn imm7 : UInt32) : UInt32 :=
  (0xa9000000 : UInt32) ||| ((imm7 &&& 0x7F) <<< 15) ||| ((rt2 &&& 0x1F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rt &&& 0x1F)

@[inline] def fastLdp64Signed (rt rt2 rn imm7 : UInt32) : UInt32 :=
  (0xa9400000 : UInt32) ||| ((imm7 &&& 0x7F) <<< 15) ||| ((rt2 &&& 0x1F) <<< 10) ||| ((rn &&& 0x1F) <<< 5) ||| (rt &&& 0x1F)

/-! ### 2.3 Universal Exact Equivalence Proofs (`∀ rd rn rm imm, BitVec.ofNat 32 (fast...).toNat = encode...`) -/

macro "trjitt_fast_enc_proof" : tactic =>
  `(tactic| (
    rw [bv32_ofNat_u32_toNat]
    simp only [UInt32.toBitVec_or,
      u32_shl_5, u32_shl_10, u32_shl_12, u32_shl_15, u32_shl_16, u32_shl_21, u32_shl_22,
      u32_mask_1, u32_mask_2, u32_mask_4, u32_mask_5, u32_mask_6, u32_mask_7, u32_mask_9,
      u32_mask_12, u32_mask_16, u32_mask_19, u32_mask_26]
    rfl))

-- Generic `UInt32`-parameterized universal equivalence theorems (for streaming ByteArray proofs):
theorem fastAddImm64_toBitVec (rd rn imm12 sh : UInt32) :
    BitVec.ofNat 32 (fastAddImm64 rd rn imm12 sh).toNat =
      encodeAddImm64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 12 imm12.toNat) (BitVec.ofNat 1 sh.toNat) := by
  unfold fastAddImm64 encodeAddImm64; trjitt_fast_enc_proof

theorem fastAddsImm64_toBitVec (rd rn imm12 sh : UInt32) :
    BitVec.ofNat 32 (fastAddsImm64 rd rn imm12 sh).toNat =
      encodeAddsImm64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 12 imm12.toNat) (BitVec.ofNat 1 sh.toNat) := by
  unfold fastAddsImm64 encodeAddsImm64; trjitt_fast_enc_proof

theorem fastSubImm64_toBitVec (rd rn imm12 sh : UInt32) :
    BitVec.ofNat 32 (fastSubImm64 rd rn imm12 sh).toNat =
      encodeSubImm64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 12 imm12.toNat) (BitVec.ofNat 1 sh.toNat) := by
  unfold fastSubImm64 encodeSubImm64; trjitt_fast_enc_proof

theorem fastSubsImm64_toBitVec (rd rn imm12 sh : UInt32) :
    BitVec.ofNat 32 (fastSubsImm64 rd rn imm12 sh).toNat =
      encodeSubsImm64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 12 imm12.toNat) (BitVec.ofNat 1 sh.toNat) := by
  unfold fastSubsImm64 encodeSubsImm64; trjitt_fast_enc_proof

theorem fastAddImm32_toBitVec (rd rn imm12 sh : UInt32) :
    BitVec.ofNat 32 (fastAddImm32 rd rn imm12 sh).toNat =
      encodeAddImm32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 12 imm12.toNat) (BitVec.ofNat 1 sh.toNat) := by
  unfold fastAddImm32 encodeAddImm32; trjitt_fast_enc_proof

theorem fastAddsImm32_toBitVec (rd rn imm12 sh : UInt32) :
    BitVec.ofNat 32 (fastAddsImm32 rd rn imm12 sh).toNat =
      encodeAddsImm32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 12 imm12.toNat) (BitVec.ofNat 1 sh.toNat) := by
  unfold fastAddsImm32 encodeAddsImm32; trjitt_fast_enc_proof

theorem fastSubImm32_toBitVec (rd rn imm12 sh : UInt32) :
    BitVec.ofNat 32 (fastSubImm32 rd rn imm12 sh).toNat =
      encodeSubImm32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 12 imm12.toNat) (BitVec.ofNat 1 sh.toNat) := by
  unfold fastSubImm32 encodeSubImm32; trjitt_fast_enc_proof

theorem fastSubsImm32_toBitVec (rd rn imm12 sh : UInt32) :
    BitVec.ofNat 32 (fastSubsImm32 rd rn imm12 sh).toNat =
      encodeSubsImm32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 12 imm12.toNat) (BitVec.ofNat 1 sh.toNat) := by
  unfold fastSubsImm32 encodeSubsImm32; trjitt_fast_enc_proof

theorem fastMovz64_toBitVec (rd imm16 hw : UInt32) :
    BitVec.ofNat 32 (fastMovz64 rd imm16 hw).toNat =
      encodeMovz64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 16 imm16.toNat) (BitVec.ofNat 2 hw.toNat) := by
  unfold fastMovz64 encodeMovz64; trjitt_fast_enc_proof

theorem fastMovn64_toBitVec (rd imm16 hw : UInt32) :
    BitVec.ofNat 32 (fastMovn64 rd imm16 hw).toNat =
      encodeMovn64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 16 imm16.toNat) (BitVec.ofNat 2 hw.toNat) := by
  unfold fastMovn64 encodeMovn64; trjitt_fast_enc_proof

theorem fastMovk64_toBitVec (rd imm16 hw : UInt32) :
    BitVec.ofNat 32 (fastMovk64 rd imm16 hw).toNat =
      encodeMovk64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 16 imm16.toNat) (BitVec.ofNat 2 hw.toNat) := by
  unfold fastMovk64 encodeMovk64; trjitt_fast_enc_proof

theorem fastMovz32_toBitVec (rd imm16 hw : UInt32) :
    BitVec.ofNat 32 (fastMovz32 rd imm16 hw).toNat =
      encodeMovz32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 16 imm16.toNat) (BitVec.ofNat 2 hw.toNat) := by
  unfold fastMovz32 encodeMovz32; trjitt_fast_enc_proof

theorem fastMovn32_toBitVec (rd imm16 hw : UInt32) :
    BitVec.ofNat 32 (fastMovn32 rd imm16 hw).toNat =
      encodeMovn32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 16 imm16.toNat) (BitVec.ofNat 2 hw.toNat) := by
  unfold fastMovn32 encodeMovn32; trjitt_fast_enc_proof

theorem fastMovk32_toBitVec (rd imm16 hw : UInt32) :
    BitVec.ofNat 32 (fastMovk32 rd imm16 hw).toNat =
      encodeMovk32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 16 imm16.toNat) (BitVec.ofNat 2 hw.toNat) := by
  unfold fastMovk32 encodeMovk32; trjitt_fast_enc_proof

theorem fastAndImm64_toBitVec (rd rn immr imms : UInt32) :
    BitVec.ofNat 32 (fastAndImm64 rd rn immr imms).toNat =
      encodeAndImm64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 6 immr.toNat) (BitVec.ofNat 6 imms.toNat) := by
  unfold fastAndImm64 encodeAndImm64; trjitt_fast_enc_proof

theorem fastAndLowBits64_toBitVec (rd rn : UInt32) (k : Nat) :
    BitVec.ofNat 32 (fastAndLowBits64 rd rn k).toNat =
      encodeAndLowBits64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) k := by
  unfold fastAndLowBits64 encodeAndLowBits64
  rw [fastAndImm64_toBitVec, bv_ofNat_u32_ofNat_eq (by decide)]; rfl

theorem fastUbfm64_toBitVec (rd rn immr imms : UInt32) :
    BitVec.ofNat 32 (fastUbfm64 rd rn immr imms).toNat =
      encodeUbfm64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 6 immr.toNat) (BitVec.ofNat 6 imms.toNat) := by
  unfold fastUbfm64 encodeUbfm64; trjitt_fast_enc_proof

theorem fastSbfm64_toBitVec (rd rn immr imms : UInt32) :
    BitVec.ofNat 32 (fastSbfm64 rd rn immr imms).toNat =
      encodeSbfm64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 6 immr.toNat) (BitVec.ofNat 6 imms.toNat) := by
  unfold fastSbfm64 encodeSbfm64; trjitt_fast_enc_proof

theorem fastUbfm32_toBitVec (rd rn immr imms : UInt32) :
    BitVec.ofNat 32 (fastUbfm32 rd rn immr imms).toNat =
      encodeUbfm32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 immr.toNat) (BitVec.ofNat 5 imms.toNat) := by
  unfold fastUbfm32 encodeUbfm32; trjitt_fast_enc_proof

theorem fastSbfm32_toBitVec (rd rn immr imms : UInt32) :
    BitVec.ofNat 32 (fastSbfm32 rd rn immr imms).toNat =
      encodeSbfm32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 immr.toNat) (BitVec.ofNat 5 imms.toNat) := by
  unfold fastSbfm32 encodeSbfm32; trjitt_fast_enc_proof

theorem fastLslImm64_toBitVec (rd rn : UInt32) (sh : Nat) :
    BitVec.ofNat 32 (fastLslImm64 rd rn sh).toNat =
      encodeLslImm64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) sh := by
  unfold fastLslImm64 encodeLslImm64
  rw [fastUbfm64_toBitVec, bv_ofNat_u32_ofNat_eq (by decide), bv_ofNat_u32_ofNat_eq (by decide)]

theorem fastLsrImm64_toBitVec (rd rn sh : UInt32) :
    BitVec.ofNat 32 (fastLsrImm64 rd rn sh).toNat =
      encodeLsrImm64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 6 sh.toNat) := by
  unfold fastLsrImm64 encodeLsrImm64
  rw [fastUbfm64_toBitVec]; rfl

theorem fastAsrImm64_toBitVec (rd rn sh : UInt32) :
    BitVec.ofNat 32 (fastAsrImm64 rd rn sh).toNat =
      encodeAsrImm64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 6 sh.toNat) := by
  unfold fastAsrImm64 encodeAsrImm64
  rw [fastSbfm64_toBitVec]; rfl

theorem fastUbfx64_toBitVec (rd rn : UInt32) (lsb width : Nat) :
    BitVec.ofNat 32 (fastUbfx64 rd rn lsb width).toNat =
      encodeUbfx64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) lsb width := by
  unfold fastUbfx64 encodeUbfx64
  rw [fastUbfm64_toBitVec, bv_ofNat_u32_ofNat_eq (by decide), bv_ofNat_u32_ofNat_eq (by decide)]

theorem fastLslImm32_toBitVec (rd rn : UInt32) (sh : Nat) :
    BitVec.ofNat 32 (fastLslImm32 rd rn sh).toNat =
      encodeLslImm32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) sh := by
  unfold fastLslImm32 encodeLslImm32
  rw [fastUbfm32_toBitVec, bv_ofNat_u32_ofNat_eq (by decide), bv_ofNat_u32_ofNat_eq (by decide)]

theorem fastLsrImm32_toBitVec (rd rn sh : UInt32) :
    BitVec.ofNat 32 (fastLsrImm32 rd rn sh).toNat =
      encodeLsrImm32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 sh.toNat) := by
  unfold fastLsrImm32 encodeLsrImm32
  rw [fastUbfm32_toBitVec]; rfl

theorem fastAsrImm32_toBitVec (rd rn sh : UInt32) :
    BitVec.ofNat 32 (fastAsrImm32 rd rn sh).toNat =
      encodeAsrImm32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 sh.toNat) := by
  unfold fastAsrImm32 encodeAsrImm32
  rw [fastSbfm32_toBitVec]; rfl

theorem fastCsel64_toBitVec (rd rn rm cond : UInt32) :
    BitVec.ofNat 32 (fastCsel64 rd rn rm cond).toNat =
      encodeCsel64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) (BitVec.ofNat 4 cond.toNat) := by
  unfold fastCsel64 encodeCsel64; trjitt_fast_enc_proof

theorem fastCsel32_toBitVec (rd rn rm cond : UInt32) :
    BitVec.ofNat 32 (fastCsel32 rd rn rm cond).toNat =
      encodeCsel32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) (BitVec.ofNat 4 cond.toNat) := by
  unfold fastCsel32 encodeCsel32; trjitt_fast_enc_proof

theorem fastRorv64_toBitVec (rd rn rm : UInt32) :
    BitVec.ofNat 32 (fastRorv64 rd rn rm).toNat =
      encodeRorv64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) := by
  unfold fastRorv64 encodeRorv64; trjitt_fast_enc_proof

theorem fastRorv32_toBitVec (rd rn rm : UInt32) :
    BitVec.ofNat 32 (fastRorv32 rd rn rm).toNat =
      encodeRorv32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) := by
  unfold fastRorv32 encodeRorv32; trjitt_fast_enc_proof

theorem fastAddReg64_toBitVec (rd rn rm shift imm6 : UInt32) :
    BitVec.ofNat 32 (fastAddReg64 rd rn rm shift imm6).toNat =
      encodeAddReg64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) (BitVec.ofNat 2 shift.toNat) (BitVec.ofNat 6 imm6.toNat) := by
  unfold fastAddReg64 encodeAddReg64; trjitt_fast_enc_proof

theorem fastAddsReg64_toBitVec (rd rn rm shift imm6 : UInt32) :
    BitVec.ofNat 32 (fastAddsReg64 rd rn rm shift imm6).toNat =
      encodeAddsReg64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) (BitVec.ofNat 2 shift.toNat) (BitVec.ofNat 6 imm6.toNat) := by
  unfold fastAddsReg64 encodeAddsReg64; trjitt_fast_enc_proof

theorem fastSubReg64_toBitVec (rd rn rm shift imm6 : UInt32) :
    BitVec.ofNat 32 (fastSubReg64 rd rn rm shift imm6).toNat =
      encodeSubReg64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) (BitVec.ofNat 2 shift.toNat) (BitVec.ofNat 6 imm6.toNat) := by
  unfold fastSubReg64 encodeSubReg64; trjitt_fast_enc_proof

theorem fastSubsReg64_toBitVec (rd rn rm shift imm6 : UInt32) :
    BitVec.ofNat 32 (fastSubsReg64 rd rn rm shift imm6).toNat =
      encodeSubsReg64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) (BitVec.ofNat 2 shift.toNat) (BitVec.ofNat 6 imm6.toNat) := by
  unfold fastSubsReg64 encodeSubsReg64; trjitt_fast_enc_proof

theorem fastAddReg32_toBitVec (rd rn rm shift imm6 : UInt32) :
    BitVec.ofNat 32 (fastAddReg32 rd rn rm shift imm6).toNat =
      encodeAddReg32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) (BitVec.ofNat 2 shift.toNat) (BitVec.ofNat 6 imm6.toNat) := by
  unfold fastAddReg32 encodeAddReg32; trjitt_fast_enc_proof

theorem fastSubReg32_toBitVec (rd rn rm shift imm6 : UInt32) :
    BitVec.ofNat 32 (fastSubReg32 rd rn rm shift imm6).toNat =
      encodeSubReg32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) (BitVec.ofNat 2 shift.toNat) (BitVec.ofNat 6 imm6.toNat) := by
  unfold fastSubReg32 encodeSubReg32; trjitt_fast_enc_proof

theorem fastSubsReg32_toBitVec (rd rn rm shift imm6 : UInt32) :
    BitVec.ofNat 32 (fastSubsReg32 rd rn rm shift imm6).toNat =
      encodeSubsReg32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) (BitVec.ofNat 2 shift.toNat) (BitVec.ofNat 6 imm6.toNat) := by
  unfold fastSubsReg32 encodeSubsReg32; trjitt_fast_enc_proof

theorem fastAndReg64_toBitVec (rd rn rm shift imm6 : UInt32) :
    BitVec.ofNat 32 (fastAndReg64 rd rn rm shift imm6).toNat =
      encodeAndReg64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) (BitVec.ofNat 2 shift.toNat) (BitVec.ofNat 6 imm6.toNat) := by
  unfold fastAndReg64 encodeAndReg64; trjitt_fast_enc_proof

theorem fastOrrReg64_toBitVec (rd rn rm shift imm6 : UInt32) :
    BitVec.ofNat 32 (fastOrrReg64 rd rn rm shift imm6).toNat =
      encodeOrrReg64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) (BitVec.ofNat 2 shift.toNat) (BitVec.ofNat 6 imm6.toNat) := by
  unfold fastOrrReg64 encodeOrrReg64; trjitt_fast_enc_proof

theorem fastEorReg64_toBitVec (rd rn rm shift imm6 : UInt32) :
    BitVec.ofNat 32 (fastEorReg64 rd rn rm shift imm6).toNat =
      encodeEorReg64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) (BitVec.ofNat 2 shift.toNat) (BitVec.ofNat 6 imm6.toNat) := by
  unfold fastEorReg64 encodeEorReg64; trjitt_fast_enc_proof

theorem fastAndsReg64_toBitVec (rd rn rm shift imm6 : UInt32) :
    BitVec.ofNat 32 (fastAndsReg64 rd rn rm shift imm6).toNat =
      encodeAndsReg64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) (BitVec.ofNat 2 shift.toNat) (BitVec.ofNat 6 imm6.toNat) := by
  unfold fastAndsReg64 encodeAndsReg64; trjitt_fast_enc_proof

theorem fastAndReg32_toBitVec (rd rn rm shift imm6 : UInt32) :
    BitVec.ofNat 32 (fastAndReg32 rd rn rm shift imm6).toNat =
      encodeAndReg32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) (BitVec.ofNat 2 shift.toNat) (BitVec.ofNat 6 imm6.toNat) := by
  unfold fastAndReg32 encodeAndReg32; trjitt_fast_enc_proof

theorem fastOrrReg32_toBitVec (rd rn rm shift imm6 : UInt32) :
    BitVec.ofNat 32 (fastOrrReg32 rd rn rm shift imm6).toNat =
      encodeOrrReg32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) (BitVec.ofNat 2 shift.toNat) (BitVec.ofNat 6 imm6.toNat) := by
  unfold fastOrrReg32 encodeOrrReg32; trjitt_fast_enc_proof

theorem fastEorReg32_toBitVec (rd rn rm shift imm6 : UInt32) :
    BitVec.ofNat 32 (fastEorReg32 rd rn rm shift imm6).toNat =
      encodeEorReg32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) (BitVec.ofNat 2 shift.toNat) (BitVec.ofNat 6 imm6.toNat) := by
  unfold fastEorReg32 encodeEorReg32; trjitt_fast_enc_proof

theorem fastAndsReg32_toBitVec (rd rn rm shift imm6 : UInt32) :
    BitVec.ofNat 32 (fastAndsReg32 rd rn rm shift imm6).toNat =
      encodeAndsReg32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) (BitVec.ofNat 2 shift.toNat) (BitVec.ofNat 6 imm6.toNat) := by
  unfold fastAndsReg32 encodeAndsReg32; trjitt_fast_enc_proof

theorem fastLslv64_toBitVec (rd rn rm : UInt32) :
    BitVec.ofNat 32 (fastLslv64 rd rn rm).toNat =
      encodeLslv64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) := by
  unfold fastLslv64 encodeLslv64; trjitt_fast_enc_proof

theorem fastLsrv64_toBitVec (rd rn rm : UInt32) :
    BitVec.ofNat 32 (fastLsrv64 rd rn rm).toNat =
      encodeLsrv64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) := by
  unfold fastLsrv64 encodeLsrv64; trjitt_fast_enc_proof

theorem fastAsrv64_toBitVec (rd rn rm : UInt32) :
    BitVec.ofNat 32 (fastAsrv64 rd rn rm).toNat =
      encodeAsrv64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) := by
  unfold fastAsrv64 encodeAsrv64; trjitt_fast_enc_proof

theorem fastLslv32_toBitVec (rd rn rm : UInt32) :
    BitVec.ofNat 32 (fastLslv32 rd rn rm).toNat =
      encodeLslv32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) := by
  unfold fastLslv32 encodeLslv32; trjitt_fast_enc_proof

theorem fastLsrv32_toBitVec (rd rn rm : UInt32) :
    BitVec.ofNat 32 (fastLsrv32 rd rn rm).toNat =
      encodeLsrv32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) := by
  unfold fastLsrv32 encodeLsrv32; trjitt_fast_enc_proof

theorem fastAsrv32_toBitVec (rd rn rm : UInt32) :
    BitVec.ofNat 32 (fastAsrv32 rd rn rm).toNat =
      encodeAsrv32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) := by
  unfold fastAsrv32 encodeAsrv32; trjitt_fast_enc_proof

theorem fastUdiv64_toBitVec (rd rn rm : UInt32) :
    BitVec.ofNat 32 (fastUdiv64 rd rn rm).toNat =
      encodeUdiv64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) := by
  unfold fastUdiv64 encodeUdiv64; trjitt_fast_enc_proof

theorem fastSdiv64_toBitVec (rd rn rm : UInt32) :
    BitVec.ofNat 32 (fastSdiv64 rd rn rm).toNat =
      encodeSdiv64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) := by
  unfold fastSdiv64 encodeSdiv64; trjitt_fast_enc_proof

theorem fastUdiv32_toBitVec (rd rn rm : UInt32) :
    BitVec.ofNat 32 (fastUdiv32 rd rn rm).toNat =
      encodeUdiv32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) := by
  unfold fastUdiv32 encodeUdiv32; trjitt_fast_enc_proof

theorem fastSdiv32_toBitVec (rd rn rm : UInt32) :
    BitVec.ofNat 32 (fastSdiv32 rd rn rm).toNat =
      encodeSdiv32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) := by
  unfold fastSdiv32 encodeSdiv32; trjitt_fast_enc_proof

theorem fastMadd64_toBitVec (rd rn rm ra : UInt32) :
    BitVec.ofNat 32 (fastMadd64 rd rn rm ra).toNat =
      encodeMadd64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) (BitVec.ofNat 5 ra.toNat) := by
  unfold fastMadd64 encodeMadd64; trjitt_fast_enc_proof

theorem fastMsub64_toBitVec (rd rn rm ra : UInt32) :
    BitVec.ofNat 32 (fastMsub64 rd rn rm ra).toNat =
      encodeMsub64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) (BitVec.ofNat 5 ra.toNat) := by
  unfold fastMsub64 encodeMsub64; trjitt_fast_enc_proof

theorem fastMadd32_toBitVec (rd rn rm ra : UInt32) :
    BitVec.ofNat 32 (fastMadd32 rd rn rm ra).toNat =
      encodeMadd32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) (BitVec.ofNat 5 ra.toNat) := by
  unfold fastMadd32 encodeMadd32; trjitt_fast_enc_proof

theorem fastMsub32_toBitVec (rd rn rm ra : UInt32) :
    BitVec.ofNat 32 (fastMsub32 rd rn rm ra).toNat =
      encodeMsub32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) (BitVec.ofNat 5 ra.toNat) := by
  unfold fastMsub32 encodeMsub32; trjitt_fast_enc_proof

theorem fastUmulh64_toBitVec (rd rn rm : UInt32) :
    BitVec.ofNat 32 (fastUmulh64 rd rn rm).toNat =
      encodeUmulh64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) := by
  unfold fastUmulh64 encodeUmulh64; trjitt_fast_enc_proof

theorem fastSmulh64_toBitVec (rd rn rm : UInt32) :
    BitVec.ofNat 32 (fastSmulh64 rd rn rm).toNat =
      encodeSmulh64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 5 rm.toNat) := by
  unfold fastSmulh64 encodeSmulh64; trjitt_fast_enc_proof

theorem fastRev16_32_toBitVec (rd rn : UInt32) :
    BitVec.ofNat 32 (fastRev16_32 rd rn).toNat =
      encodeRev16_32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) := by
  unfold fastRev16_32 encodeRev16_32; trjitt_fast_enc_proof

theorem fastRev32_toBitVec (rd rn : UInt32) :
    BitVec.ofNat 32 (fastRev32 rd rn).toNat =
      encodeRev32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) := by
  unfold fastRev32 encodeRev32; trjitt_fast_enc_proof

theorem fastRev64_toBitVec (rd rn : UInt32) :
    BitVec.ofNat 32 (fastRev64 rd rn).toNat =
      encodeRev64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rn.toNat) := by
  unfold fastRev64 encodeRev64; trjitt_fast_enc_proof

theorem fastB_toBitVec (imm26 : UInt32) :
    BitVec.ofNat 32 (fastB imm26).toNat = encodeB (BitVec.ofNat 26 imm26.toNat) := by
  unfold fastB encodeB; trjitt_fast_enc_proof

theorem fastBl_toBitVec (imm26 : UInt32) :
    BitVec.ofNat 32 (fastBl imm26).toNat = encodeBl (BitVec.ofNat 26 imm26.toNat) := by
  unfold fastBl encodeBl; trjitt_fast_enc_proof

theorem fastBcond_toBitVec (cond imm19 : UInt32) :
    BitVec.ofNat 32 (fastBcond cond imm19).toNat =
      encodeBcond (BitVec.ofNat 4 cond.toNat) (BitVec.ofNat 19 imm19.toNat) := by
  unfold fastBcond encodeBcond; trjitt_fast_enc_proof

theorem fastCbz64_toBitVec (rt imm19 : UInt32) :
    BitVec.ofNat 32 (fastCbz64 rt imm19).toNat =
      encodeCbz64 (BitVec.ofNat 5 rt.toNat) (BitVec.ofNat 19 imm19.toNat) := by
  unfold fastCbz64 encodeCbz64; trjitt_fast_enc_proof

theorem fastCbnz64_toBitVec (rt imm19 : UInt32) :
    BitVec.ofNat 32 (fastCbnz64 rt imm19).toNat =
      encodeCbnz64 (BitVec.ofNat 5 rt.toNat) (BitVec.ofNat 19 imm19.toNat) := by
  unfold fastCbnz64 encodeCbnz64; trjitt_fast_enc_proof

theorem fastCbz32_toBitVec (rt imm19 : UInt32) :
    BitVec.ofNat 32 (fastCbz32 rt imm19).toNat =
      encodeCbz32 (BitVec.ofNat 5 rt.toNat) (BitVec.ofNat 19 imm19.toNat) := by
  unfold fastCbz32 encodeCbz32; trjitt_fast_enc_proof

theorem fastCbnz32_toBitVec (rt imm19 : UInt32) :
    BitVec.ofNat 32 (fastCbnz32 rt imm19).toNat =
      encodeCbnz32 (BitVec.ofNat 5 rt.toNat) (BitVec.ofNat 19 imm19.toNat) := by
  unfold fastCbnz32 encodeCbnz32; trjitt_fast_enc_proof

theorem fastBr_toBitVec (rn : UInt32) :
    BitVec.ofNat 32 (fastBr rn).toNat = encodeBr (BitVec.ofNat 5 rn.toNat) := by
  unfold fastBr encodeBr; trjitt_fast_enc_proof

theorem fastBlr_toBitVec (rn : UInt32) :
    BitVec.ofNat 32 (fastBlr rn).toNat = encodeBlr (BitVec.ofNat 5 rn.toNat) := by
  unfold fastBlr encodeBlr; trjitt_fast_enc_proof

theorem fastRet_toBitVec (rn : UInt32) :
    BitVec.ofNat 32 (fastRet rn).toNat = encodeRet (BitVec.ofNat 5 rn.toNat) := by
  unfold fastRet encodeRet; trjitt_fast_enc_proof

theorem fastNop_toBitVec : BitVec.ofNat 32 fastNop.toNat = encodeNop := rfl

theorem fastLdr64_toBitVec (rt rn imm12 : UInt32) :
    BitVec.ofNat 32 (fastLdr64 rt rn imm12).toNat =
      encodeLdr64 (BitVec.ofNat 5 rt.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 12 imm12.toNat) := by
  unfold fastLdr64 encodeLdr64; trjitt_fast_enc_proof

theorem fastStr64_toBitVec (rt rn imm12 : UInt32) :
    BitVec.ofNat 32 (fastStr64 rt rn imm12).toNat =
      encodeStr64 (BitVec.ofNat 5 rt.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 12 imm12.toNat) := by
  unfold fastStr64 encodeStr64; trjitt_fast_enc_proof

theorem fastLdr32_toBitVec (rt rn imm12 : UInt32) :
    BitVec.ofNat 32 (fastLdr32 rt rn imm12).toNat =
      encodeLdr32 (BitVec.ofNat 5 rt.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 12 imm12.toNat) := by
  unfold fastLdr32 encodeLdr32; trjitt_fast_enc_proof

theorem fastStr32_toBitVec (rt rn imm12 : UInt32) :
    BitVec.ofNat 32 (fastStr32 rt rn imm12).toNat =
      encodeStr32 (BitVec.ofNat 5 rt.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 12 imm12.toNat) := by
  unfold fastStr32 encodeStr32; trjitt_fast_enc_proof

theorem fastLdrh_toBitVec (rt rn imm12 : UInt32) :
    BitVec.ofNat 32 (fastLdrh rt rn imm12).toNat =
      encodeLdrh (BitVec.ofNat 5 rt.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 12 imm12.toNat) := by
  unfold fastLdrh encodeLdrh; trjitt_fast_enc_proof

theorem fastStrh_toBitVec (rt rn imm12 : UInt32) :
    BitVec.ofNat 32 (fastStrh rt rn imm12).toNat =
      encodeStrh (BitVec.ofNat 5 rt.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 12 imm12.toNat) := by
  unfold fastStrh encodeStrh; trjitt_fast_enc_proof

theorem fastLdrb_toBitVec (rt rn imm12 : UInt32) :
    BitVec.ofNat 32 (fastLdrb rt rn imm12).toNat =
      encodeLdrb (BitVec.ofNat 5 rt.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 12 imm12.toNat) := by
  unfold fastLdrb encodeLdrb; trjitt_fast_enc_proof

theorem fastStrb_toBitVec (rt rn imm12 : UInt32) :
    BitVec.ofNat 32 (fastStrb rt rn imm12).toNat =
      encodeStrb (BitVec.ofNat 5 rt.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 12 imm12.toNat) := by
  unfold fastStrb encodeStrb; trjitt_fast_enc_proof

theorem fastLdur64_toBitVec (rt rn imm9 : UInt32) :
    BitVec.ofNat 32 (fastLdur64 rt rn imm9).toNat =
      encodeLdur64 (BitVec.ofNat 5 rt.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 9 imm9.toNat) := by
  unfold fastLdur64 encodeLdur64; trjitt_fast_enc_proof

theorem fastStur64_toBitVec (rt rn imm9 : UInt32) :
    BitVec.ofNat 32 (fastStur64 rt rn imm9).toNat =
      encodeStur64 (BitVec.ofNat 5 rt.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 9 imm9.toNat) := by
  unfold fastStur64 encodeStur64; trjitt_fast_enc_proof

theorem fastStp64Pre_toBitVec (rt rt2 rn imm7 : UInt32) :
    BitVec.ofNat 32 (fastStp64Pre rt rt2 rn imm7).toNat =
      encodeStp64Pre (BitVec.ofNat 5 rt.toNat) (BitVec.ofNat 5 rt2.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 7 imm7.toNat) := by
  unfold fastStp64Pre encodeStp64Pre; trjitt_fast_enc_proof

theorem fastLdp64Post_toBitVec (rt rt2 rn imm7 : UInt32) :
    BitVec.ofNat 32 (fastLdp64Post rt rt2 rn imm7).toNat =
      encodeLdp64Post (BitVec.ofNat 5 rt.toNat) (BitVec.ofNat 5 rt2.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 7 imm7.toNat) := by
  unfold fastLdp64Post encodeLdp64Post; trjitt_fast_enc_proof

theorem fastStp64Signed_toBitVec (rt rt2 rn imm7 : UInt32) :
    BitVec.ofNat 32 (fastStp64Signed rt rt2 rn imm7).toNat =
      encodeStp64Signed (BitVec.ofNat 5 rt.toNat) (BitVec.ofNat 5 rt2.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 7 imm7.toNat) := by
  unfold fastStp64Signed encodeStp64Signed; trjitt_fast_enc_proof

theorem fastLdp64Signed_toBitVec (rt rt2 rn imm7 : UInt32) :
    BitVec.ofNat 32 (fastLdp64Signed rt rt2 rn imm7).toNat =
      encodeLdp64Signed (BitVec.ofNat 5 rt.toNat) (BitVec.ofNat 5 rt2.toNat) (BitVec.ofNat 5 rn.toNat) (BitVec.ofNat 7 imm7.toNat) := by
  unfold fastLdp64Signed encodeLdp64Signed; trjitt_fast_enc_proof

-- BitVec-parameterized exact equivalence corollaries & `@[csimp]` overrides:
theorem fastAddImm64_eq (rd rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    BitVec.ofNat 32 (fastAddImm64 rd.toNat.toUInt32 rn.toNat.toUInt32 imm12.toNat.toUInt32 sh.toNat.toUInt32).toNat =
      encodeAddImm64 rd rn imm12 sh := by
  rw [fastAddImm64_toBitVec,
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide),
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide)]

theorem fastSubImm64_eq (rd rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    BitVec.ofNat 32 (fastSubImm64 rd.toNat.toUInt32 rn.toNat.toUInt32 imm12.toNat.toUInt32 sh.toNat.toUInt32).toNat =
      encodeSubImm64 rd rn imm12 sh := by
  rw [fastSubImm64_toBitVec,
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide),
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide)]

theorem fastAddReg64_eq (rd rn rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) :
    BitVec.ofNat 32 (fastAddReg64 rd.toNat.toUInt32 rn.toNat.toUInt32 rm.toNat.toUInt32 shift.toNat.toUInt32 imm6.toNat.toUInt32).toNat =
      encodeAddReg64 rd rn rm shift imm6 := by
  rw [fastAddReg64_toBitVec,
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide),
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide),
      bv_ofNat_u32_ofNat_toNat (by decide)]

theorem fastSubReg64_eq (rd rn rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) :
    BitVec.ofNat 32 (fastSubReg64 rd.toNat.toUInt32 rn.toNat.toUInt32 rm.toNat.toUInt32 shift.toNat.toUInt32 imm6.toNat.toUInt32).toNat =
      encodeSubReg64 rd rn rm shift imm6 := by
  rw [fastSubReg64_toBitVec,
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide),
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide),
      bv_ofNat_u32_ofNat_toNat (by decide)]

theorem fastAndReg64_eq (rd rn rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) :
    BitVec.ofNat 32 (fastAndReg64 rd.toNat.toUInt32 rn.toNat.toUInt32 rm.toNat.toUInt32 shift.toNat.toUInt32 imm6.toNat.toUInt32).toNat =
      encodeAndReg64 rd rn rm shift imm6 := by
  rw [fastAndReg64_toBitVec,
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide),
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide),
      bv_ofNat_u32_ofNat_toNat (by decide)]

theorem fastOrrReg64_eq (rd rn rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) :
    BitVec.ofNat 32 (fastOrrReg64 rd.toNat.toUInt32 rn.toNat.toUInt32 rm.toNat.toUInt32 shift.toNat.toUInt32 imm6.toNat.toUInt32).toNat =
      encodeOrrReg64 rd rn rm shift imm6 := by
  rw [fastOrrReg64_toBitVec,
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide),
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide),
      bv_ofNat_u32_ofNat_toNat (by decide)]

theorem fastEorReg64_eq (rd rn rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) :
    BitVec.ofNat 32 (fastEorReg64 rd.toNat.toUInt32 rn.toNat.toUInt32 rm.toNat.toUInt32 shift.toNat.toUInt32 imm6.toNat.toUInt32).toNat =
      encodeEorReg64 rd rn rm shift imm6 := by
  rw [fastEorReg64_toBitVec,
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide),
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide),
      bv_ofNat_u32_ofNat_toNat (by decide)]

theorem fastMovz64_eq (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) :
    BitVec.ofNat 32 (fastMovz64 rd.toNat.toUInt32 imm16.toNat.toUInt32 hw.toNat.toUInt32).toNat =
      encodeMovz64 rd imm16 hw := by
  rw [fastMovz64_toBitVec,
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide),
      bv_ofNat_u32_ofNat_toNat (by decide)]

theorem fastMovk64_eq (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) :
    BitVec.ofNat 32 (fastMovk64 rd.toNat.toUInt32 imm16.toNat.toUInt32 hw.toNat.toUInt32).toNat =
      encodeMovk64 rd imm16 hw := by
  rw [fastMovk64_toBitVec,
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide),
      bv_ofNat_u32_ofNat_toNat (by decide)]

theorem fastLdr64_eq (rt rn : BitVec 5) (imm12 : BitVec 12) :
    BitVec.ofNat 32 (fastLdr64 rt.toNat.toUInt32 rn.toNat.toUInt32 imm12.toNat.toUInt32).toNat =
      encodeLdr64 rt rn imm12 := by
  rw [fastLdr64_toBitVec,
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide),
      bv_ofNat_u32_ofNat_toNat (by decide)]

theorem fastStr64_eq (rt rn : BitVec 5) (imm12 : BitVec 12) :
    BitVec.ofNat 32 (fastStr64 rt.toNat.toUInt32 rn.toNat.toUInt32 imm12.toNat.toUInt32).toNat =
      encodeStr64 rt rn imm12 := by
  rw [fastStr64_toBitVec,
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide),
      bv_ofNat_u32_ofNat_toNat (by decide)]

theorem fastLdp64Signed_eq (rt rt2 rn : BitVec 5) (imm7 : BitVec 7) :
    BitVec.ofNat 32 (fastLdp64Signed rt.toNat.toUInt32 rt2.toNat.toUInt32 rn.toNat.toUInt32 imm7.toNat.toUInt32).toNat =
      encodeLdp64Signed rt rt2 rn imm7 := by
  rw [fastLdp64Signed_toBitVec,
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide),
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide)]

theorem fastStp64Signed_eq (rt rt2 rn : BitVec 5) (imm7 : BitVec 7) :
    BitVec.ofNat 32 (fastStp64Signed rt.toNat.toUInt32 rt2.toNat.toUInt32 rn.toNat.toUInt32 imm7.toNat.toUInt32).toNat =
      encodeStp64Signed rt rt2 rn imm7 := by
  rw [fastStp64Signed_toBitVec,
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide),
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide)]

theorem fastB_eq (imm26 : BitVec 26) :
    BitVec.ofNat 32 (fastB imm26.toNat.toUInt32).toNat = encodeB imm26 := by
  rw [fastB_toBitVec, bv_ofNat_u32_ofNat_toNat (by decide)]

theorem fastBcond_eq (cond : BitVec 4) (imm19 : BitVec 19) :
    BitVec.ofNat 32 (fastBcond cond.toNat.toUInt32 imm19.toNat.toUInt32).toNat =
      encodeBcond cond imm19 := by
  rw [fastBcond_toBitVec,
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide)]

theorem fastCbz64_eq (rt : BitVec 5) (imm19 : BitVec 19) :
    BitVec.ofNat 32 (fastCbz64 rt.toNat.toUInt32 imm19.toNat.toUInt32).toNat =
      encodeCbz64 rt imm19 := by
  rw [fastCbz64_toBitVec,
      bv_ofNat_u32_ofNat_toNat (by decide), bv_ofNat_u32_ofNat_toNat (by decide)]

theorem fastRet_eq (rn : BitVec 5) :
    BitVec.ofNat 32 (fastRet rn.toNat.toUInt32).toNat = encodeRet rn := by
  rw [fastRet_toBitVec, bv_ofNat_u32_ofNat_toNat (by decide)]

end FastWordEncoders

/-! ## 3. Single-Buffer FBIP `ByteArray` Writer & `@[csimp]` `wordsToBytes` -/

section SingleByteArray

/-- Append one 32-bit little-endian ARMv8-A word directly into a uniquely owned `ByteArray`
    in-place (zero `BitVec` / `List` cons allocations). -/
@[inline] def pushWordLE (buf : ByteArray) (w : UInt32) : ByteArray :=
  buf |>.push w.toUInt8
      |>.push (w >>> 8).toUInt8
      |>.push (w >>> 16).toUInt8
      |>.push (w >>> 24).toUInt8

@[inline] abbrev _root_.ByteArray.pushWordLE (buf : ByteArray) (w : UInt32) : ByteArray :=
  Trjitt.FastEmit.pushWordLE buf w

private theorem u32_and_ff_toUInt8 (u : UInt32) : (u &&& 0xFF).toUInt8 = u.toUInt8 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (u &&& 0xFF).toUInt8.toNat = u.toUInt8.toNat
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_and]
  have hff : (0xFF : UInt32).toNat = 2 ^ 8 - 1 := by decide
  rw [hff, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

/-- Canonical specification: serialize a `List (BitVec 32)` in little-endian order onto `buf`. -/
def appendWordsLE (buf : ByteArray) : List (BitVec 32) → ByteArray
  | [] => buf
  | w :: rest => appendWordsLE (pushWordLE buf (UInt32.ofBitVec w)) rest

@[simp] theorem appendWordsLE_nil (buf : ByteArray) : appendWordsLE buf [] = buf := rfl

@[simp] theorem appendWordsLE_cons (buf : ByteArray) (w : BitVec 32) (rest : List (BitVec 32)) :
    appendWordsLE buf (w :: rest) = appendWordsLE (pushWordLE buf (UInt32.ofBitVec w)) rest := rfl

theorem appendWordsLE_append (buf : ByteArray) (xs ys : List (BitVec 32)) :
    appendWordsLE buf (xs ++ ys) = appendWordsLE (appendWordsLE buf xs) ys := by
  induction xs generalizing buf with
  | nil => rfl
  | cons w rest ih => exact ih (pushWordLE buf (UInt32.ofBitVec w))

theorem pushWordLE_eq_appendWordsLE_singleton (buf : ByteArray) (w : UInt32) (bv : BitVec 32)
    (h : BitVec.ofNat 32 w.toNat = bv) :
    pushWordLE buf w = appendWordsLE buf [bv] := by
  have hw : UInt32.ofBitVec bv = w := by
    apply UInt32.eq_of_toBitVec_eq
    rw [u32_ofBitVec_toBitVec, ← h, bv32_ofNat_u32_toNat]
  simp [appendWordsLE, hw]

theorem pushWordLE_size (buf : ByteArray) (w : UInt32) :
    (pushWordLE buf w).size = buf.size + 4 := by
  simp [pushWordLE, ByteArray.size_push]

theorem appendWordsLE_size (buf : ByteArray) (ws : List (BitVec 32)) :
    (appendWordsLE buf ws).size = buf.size + 4 * ws.length := by
  induction ws generalizing buf with
  | nil => simp
  | cons w rest ih =>
    simp only [appendWordsLE_cons, List.length_cons]
    rw [ih, pushWordLE_size]
    omega

/-- Pre-allocated single-buffer indexed loop serializing `Array (BitVec 32)` to `ByteArray`. -/
def fastWordsToBytesLoop (ws : Array (BitVec 32)) (i : Nat) (acc : ByteArray) : ByteArray :=
  if h : i < ws.size then
    fastWordsToBytesLoop ws (i + 1) (pushWordLE acc (UInt32.ofBitVec ws[i]))
  else
    acc
termination_by ws.size - i

/-- Pre-allocated single-buffer `wordsToBytes` implementation (`@[csimp]` target). -/
def fastWordsToBytes (ws : Array (BitVec 32)) : ByteArray :=
  fastWordsToBytesLoop ws 0 (ByteArray.emptyWithCapacity (ws.size * 4))

private theorem fastWordsToBytesLoop_eq_foldl (ws : Array (BitVec 32)) :
    ∀ (i : Nat) (acc : ByteArray),
      fastWordsToBytesLoop ws i acc =
        (ws.toList.drop i).foldl (fun out w => pushWordLE out (UInt32.ofBitVec w)) acc := by
  intro i
  induction hlen : ws.size - i generalizing i with
  | zero =>
    intro acc
    have hge : ws.size ≤ i := by omega
    have hdrop : ws.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using hge)
    unfold fastWordsToBytesLoop
    have hnot : ¬ i < ws.size := by omega
    simp [hnot, hdrop]
  | succ d ih =>
    intro acc
    have hlt : i < ws.size := by omega
    unfold fastWordsToBytesLoop
    simp only [hlt, ↓reduceDIte]
    rw [ih (i + 1) (by omega)]
    have hdrop : ws.toList.drop i = ws[i] :: ws.toList.drop (i + 1) := by
      have hi' : i < ws.toList.length := by simpa using hlt
      rw [List.drop_eq_getElem_cons hi']
      rfl
    rw [hdrop, List.foldl_cons]

/-- Universal `@[csimp]` replacement for `Arm64Encoder.wordsToBytes`:
    pre-allocated single-buffer linear serialization using `pushWordLE`. -/
@[csimp] theorem wordsToBytes_eq_fastWordsToBytes :
    Trjitt.Emit.Arm64Encoder.wordsToBytes = fastWordsToBytes := by
  funext ws
  unfold Trjitt.Emit.Arm64Encoder.wordsToBytes fastWordsToBytes
  rw [fastWordsToBytesLoop_eq_foldl ws 0, List.drop_zero]
  simp only [Id.run, pure, Bind.bind]
  rw [← Array.forIn_toList]
  have hstep : ∀ (xs : List (BitVec 32)) (acc : ByteArray),
      (forIn xs acc (fun w out =>
        ForInStep.yield
          ((((out.push (UInt32.ofBitVec w &&& 0xFF).toUInt8).push
            ((UInt32.ofBitVec w >>> 8) &&& 0xFF).toUInt8).push
            ((UInt32.ofBitVec w >>> 16) &&& 0xFF).toUInt8).push
            ((UInt32.ofBitVec w >>> 24) &&& 0xFF).toUInt8)) : Id ByteArray) =
      xs.foldl (fun out w => pushWordLE out (UInt32.ofBitVec w)) acc := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons w rest ih =>
      intro acc
      rw [List.forIn_cons, List.foldl_cons]
      simp only [Bind.bind]
      have hpush :
          (((acc.push (UInt32.ofBitVec w &&& 0xFF).toUInt8).push
            ((UInt32.ofBitVec w >>> 8) &&& 0xFF).toUInt8).push
            ((UInt32.ofBitVec w >>> 16) &&& 0xFF).toUInt8).push
            ((UInt32.ofBitVec w >>> 24) &&& 0xFF).toUInt8 =
          pushWordLE acc (UInt32.ofBitVec w) := by
        simp only [pushWordLE, u32_and_ff_toUInt8]
      rw [hpush]
      exact ih (pushWordLE acc (UInt32.ofBitVec w))
  exact hstep ws.toList (ByteArray.emptyWithCapacity (ws.size * 4))

end SingleByteArray

/-! ## 4. Kernel-Verified Single-`ByteArray` Unboxed `UInt32` Emitters & Exact Pass-1 Lengths -/

section VerifiedFastEmitters

/-! ### 4.1 64-Bit Constant Materialization (`fastEmitMovImm64` & `lenMovImm64`) -/

@[inline] def lenMovImm64 (imm : UInt64) : Nat :=
  1 +
  (if ((imm >>> 16) &&& 0xFFFF) == 0 then 0 else 1) +
  (if ((imm >>> 32) &&& 0xFFFF) == 0 then 0 else 1) +
  (if (imm >>> 48) == 0 then 0 else 1)

@[inline] def fastEmitMovImm64 (buf : ByteArray) (rd : UInt32) (imm : UInt64) : ByteArray :=
  let h0 : UInt32 := (imm &&& 0xFFFF).toUInt32
  let h1 : UInt32 := ((imm >>> 16) &&& 0xFFFF).toUInt32
  let h2 : UInt32 := ((imm >>> 32) &&& 0xFFFF).toUInt32
  let h3 : UInt32 := (imm >>> 48).toUInt32
  let buf := pushWordLE buf (fastMovz64 rd h0 0)
  let buf := if h1 == 0 then buf else pushWordLE buf (fastMovk64 rd h1 1)
  let buf := if h2 == 0 then buf else pushWordLE buf (fastMovk64 rd h2 2)
  if h3 == 0 then buf else pushWordLE buf (fastMovk64 rd h3 3)

private theorem u64_chunk1_eq_zero_iff (imm : UInt64) :
    (((imm >>> 16) &&& 0xFFFF).toUInt32 == 0) =
      decide (BitVec.ofNat 16 ((imm.toNat / 65536) % 65536) = 0#16) := by
  have h1 := u64_chunk1 imm
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq; simp [← h1, h]
  · intro h
    have h2 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h2
    have hlt : (imm.toNat / 65536) % 65536 < 65536 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt hlt] at h2
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((imm >>> 16) &&& 0xFFFF).toUInt32.toNat = 0
    rw [h1, h2]

private theorem u64_chunk2_eq_zero_iff (imm : UInt64) :
    (((imm >>> 32) &&& 0xFFFF).toUInt32 == 0) =
      decide (BitVec.ofNat 16 ((imm.toNat / 4294967296) % 65536) = 0#16) := by
  have h2 := u64_chunk2 imm
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq; simp [← h2, h]
  · intro h
    have h3 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h3
    have hlt : (imm.toNat / 4294967296) % 65536 < 65536 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt hlt] at h3
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((imm >>> 32) &&& 0xFFFF).toUInt32.toNat = 0
    rw [h2, h3]

private theorem u64_chunk3_eq_zero_iff (imm : UInt64) :
    ((imm >>> 48).toUInt32 == 0) =
      decide (BitVec.ofNat 16 ((imm.toNat / 281474976710656) % 65536) = 0#16) := by
  have h3 := u64_chunk3 imm
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq; simp [← h3, h]
  · intro h
    have h4 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h4
    have hlt : (imm.toNat / 281474976710656) % 65536 < 65536 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt hlt] at h4
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (imm >>> 48).toUInt32.toNat = 0
    rw [h3, h4]

private theorem u64_chunk1_64_zero_iff (imm : UInt64) :
    (((imm >>> 16) &&& 0xFFFF) == 0) = (((imm >>> 16) &&& 0xFFFF).toUInt32 == 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h; rw [h]; rfl
  · intro h
    have hn : ((imm >>> 16) &&& 0xFFFF).toNat < 2 ^ 32 := by
      rw [UInt64.toNat_and]
      have hff : (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 := by decide
      rw [hff, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    have ht : ((imm >>> 16) &&& 0xFFFF).toUInt32.toNat = 0 := by rw [h]; rfl
    rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt hn] at ht
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact ht

private theorem u64_chunk2_64_zero_iff (imm : UInt64) :
    (((imm >>> 32) &&& 0xFFFF) == 0) = (((imm >>> 32) &&& 0xFFFF).toUInt32 == 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h; rw [h]; rfl
  · intro h
    have hn : ((imm >>> 32) &&& 0xFFFF).toNat < 2 ^ 32 := by
      rw [UInt64.toNat_and]
      have hff : (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 := by decide
      rw [hff, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    have ht : ((imm >>> 32) &&& 0xFFFF).toUInt32.toNat = 0 := by rw [h]; rfl
    rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt hn] at ht
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact ht

private theorem u64_chunk3_64_zero_iff (imm : UInt64) :
    ((imm >>> 48) == 0) = ((imm >>> 48).toUInt32 == 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h; rw [h]; rfl
  · intro h
    have hn : (imm >>> 48).toNat < 2 ^ 32 := by
      rw [UInt64.toNat_shiftRight]
      have h48 : (48 : UInt64).toNat % 64 = 48 := by decide
      rw [h48, Nat.shiftRight_eq_div_pow]
      have himm : imm.toNat < 2 ^ 64 := imm.toBitVec.isLt
      omega
    have ht : (imm >>> 48).toUInt32.toNat = 0 := by rw [h]; rfl
    rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt hn] at ht
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact ht

theorem lenMovImm64_eq (rd : BitVec 5) (imm : UInt64) :
    lenMovImm64 imm = (emitMovImm64 rd imm).length := by
  unfold lenMovImm64 emitMovImm64
  rw [u64_chunk1_64_zero_iff, u64_chunk2_64_zero_iff, u64_chunk3_64_zero_iff,
      u64_chunk1_eq_zero_iff, u64_chunk2_eq_zero_iff, u64_chunk3_eq_zero_iff]
  simp only [List.length_append, List.length_cons, List.length_nil, decide_eq_true_eq]
  split <;> split <;> split <;> simp

/-- Universal exact equivalence of `fastEmitMovImm64` against `Arm64.emitMovImm64`! -/
theorem fastEmitMovImm64_eq (buf : ByteArray) (rd : UInt32) (imm : UInt64) :
    fastEmitMovImm64 buf rd imm =
      appendWordsLE buf (emitMovImm64 (BitVec.ofNat 5 rd.toNat) imm) := by
  unfold fastEmitMovImm64 emitMovImm64
  simp only [appendWordsLE_append]
  have h0 : pushWordLE buf (fastMovz64 rd (imm &&& 0xFFFF).toUInt32 0) =
      appendWordsLE buf [encodeMovz64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 16 (imm.toNat % 65536)) 0#2] := by
    apply pushWordLE_eq_appendWordsLE_singleton
    rw [fastMovz64_toBitVec, u64_chunk0]; rfl
  rw [h0]
  have hc1 := u64_chunk1_eq_zero_iff imm
  have hc2 := u64_chunk2_eq_zero_iff imm
  have hc3 := u64_chunk3_eq_zero_iff imm
  rw [hc1, hc2, hc3]
  have hk1 : ∀ b,
      (if decide (BitVec.ofNat 16 (imm.toNat / 65536 % 65536) = 0#16) = true then b
       else pushWordLE b (fastMovk64 rd ((imm >>> 16) &&& 0xFFFF).toUInt32 1)) =
      appendWordsLE b
        (if BitVec.ofNat 16 (imm.toNat / 65536 % 65536) = 0#16 then []
         else [encodeMovk64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 16 (imm.toNat / 65536 % 65536)) 1#2]) := by
    intro b
    by_cases h : BitVec.ofNat 16 (imm.toNat / 65536 % 65536) = 0#16
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      apply pushWordLE_eq_appendWordsLE_singleton
      rw [fastMovk64_toBitVec, u64_chunk1]; rfl
  have hk2 : ∀ b,
      (if decide (BitVec.ofNat 16 (imm.toNat / 4294967296 % 65536) = 0#16) = true then b
       else pushWordLE b (fastMovk64 rd ((imm >>> 32) &&& 0xFFFF).toUInt32 2)) =
      appendWordsLE b
        (if BitVec.ofNat 16 (imm.toNat / 4294967296 % 65536) = 0#16 then []
         else [encodeMovk64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 16 (imm.toNat / 4294967296 % 65536)) 2#2]) := by
    intro b
    by_cases h : BitVec.ofNat 16 (imm.toNat / 4294967296 % 65536) = 0#16
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      apply pushWordLE_eq_appendWordsLE_singleton
      rw [fastMovk64_toBitVec, u64_chunk2]; rfl
  have hk3 : ∀ b,
      (if decide (BitVec.ofNat 16 (imm.toNat / 281474976710656 % 65536) = 0#16) = true then b
       else pushWordLE b (fastMovk64 rd (imm >>> 48).toUInt32 3)) =
      appendWordsLE b
        (if BitVec.ofNat 16 (imm.toNat / 281474976710656 % 65536) = 0#16 then []
         else [encodeMovk64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 16 (imm.toNat / 281474976710656 % 65536)) 3#2]) := by
    intro b
    by_cases h : BitVec.ofNat 16 (imm.toNat / 281474976710656 % 65536) = 0#16
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      apply pushWordLE_eq_appendWordsLE_singleton
      rw [fastMovk64_toBitVec, u64_chunk3]; rfl
  rw [hk1, hk2, hk3]

/-! ### 4.2 Guarded Division, ALU64, ALU32, Endian & ALU Block Streaming -/

@[inline] def lenGuardedDiv (isMod isSigned : Bool) : Nat :=
  if !isSigned then (if !isMod then 2 else 3)
  else (if !isMod then 7 else 8)

@[inline] def fastEmitGuardedDiv64 (buf : ByteArray) (isMod isSigned : Bool)
    (rd rdiv trapOff : UInt32) : ByteArray :=
  let buf := pushWordLE buf (fastCbz64 rdiv trapOff)
  if !isSigned then
    if !isMod then
      pushWordLE buf (fastUdiv64 rd rd rdiv)
    else
      buf |>.pushWordLE (fastUdiv64 uTmp2 rd rdiv)
          |>.pushWordLE (fastMsub64 rd uTmp2 rdiv rd)
  else
    let buf := buf
      |>.pushWordLE (fastAddImm64 uTmp2 rdiv 1 0)
      |>.pushWordLE (fastCbnz64 uTmp2 4)
      |>.pushWordLE (fastMovz64 uTmp3 0x8000 3)
      |>.pushWordLE (fastEorReg64 uTmp2 rd uTmp3)
      |>.pushWordLE (fastCbz64 uTmp2 (trapOff - 5))
    if !isMod then
      pushWordLE buf (fastSdiv64 rd rd rdiv)
    else
      buf |>.pushWordLE (fastSdiv64 uTmp2 rd rdiv)
          |>.pushWordLE (fastMsub64 rd uTmp2 rdiv rd)

@[inline] def fastEmitGuardedDiv32 (buf : ByteArray) (isMod isSigned : Bool)
    (rd rdiv trapOff : UInt32) : ByteArray :=
  let buf := pushWordLE buf (fastCbz32 rdiv trapOff)
  if !isSigned then
    if !isMod then
      pushWordLE buf (fastUdiv32 rd rd rdiv)
    else
      buf |>.pushWordLE (fastUdiv32 uTmp2 rd rdiv)
          |>.pushWordLE (fastMsub32 rd uTmp2 rdiv rd)
  else
    let buf := buf
      |>.pushWordLE (fastAddImm32 uTmp2 rdiv 1 0)
      |>.pushWordLE (fastCbnz32 uTmp2 4)
      |>.pushWordLE (fastMovz32 uTmp3 0x8000 1)
      |>.pushWordLE (fastEorReg32 uTmp2 rd uTmp3)
      |>.pushWordLE (fastCbz32 uTmp2 (trapOff - 5))
    if !isMod then
      pushWordLE buf (fastSdiv32 rd rd rdiv)
    else
      buf |>.pushWordLE (fastSdiv32 uTmp2 rd rdiv)
          |>.pushWordLE (fastMsub32 rd uTmp2 rdiv rd)

theorem lenGuardedDiv64_eq (isMod isSigned : Bool) (rd rdiv : BitVec 5) (trapOff : Int) :
    lenGuardedDiv isMod isSigned = (emitGuardedDiv64 isMod isSigned rd rdiv trapOff).length := by
  cases isSigned <;> cases isMod <;> rfl

theorem lenGuardedDiv32_eq (isMod isSigned : Bool) (rd rdiv : BitVec 5) (trapOff : Int) :
    lenGuardedDiv isMod isSigned = (emitGuardedDiv32 isMod isSigned rd rdiv trapOff).length := by
  cases isSigned <;> cases isMod <;> rfl

private theorem i32_sub_nat_toUInt32 (off : Int) (k : Nat) :
    (Int32.ofInt off).toUInt32 - k.toUInt32 = (Int32.ofInt (off - (k : Int))).toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  rw [UInt32.toBitVec_sub]
  change BitVec.ofInt 32 off - BitVec.ofNat 32 k = BitVec.ofInt 32 (off - (k : Int))
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have h1 : 0 ≤ off % (2 ^ 32 : Nat) := Int.emod_nonneg _ (by decide)
  have h2 : 0 ≤ (off - (k : Int)) % (2 ^ 32 : Nat) := Int.emod_nonneg _ (by decide)
  omega

private theorem u32_ofBitVec_eq {w : UInt32} {bv : BitVec 32} (h : BitVec.ofNat 32 w.toNat = bv) :
    UInt32.ofBitVec bv = w := by
  apply UInt32.eq_of_toBitVec_eq
  rw [u32_ofBitVec_toBitVec, ← h, bv32_ofNat_u32_toNat]

private theorem pushWordLE_congr {b1 b2 : ByteArray} {w : UInt32} {bv : BitVec 32}
    (hb : b1 = b2) (hw : BitVec.ofNat 32 w.toNat = bv) :
    pushWordLE b1 w = pushWordLE b2 (UInt32.ofBitVec bv) := by
  rw [hb, u32_ofBitVec_eq hw]

private theorem bv_u1_0 : BitVec.ofNat 1 (0 : UInt32).toNat = 0#1 := rfl
private theorem bv_u1_1 : BitVec.ofNat 1 (1 : UInt32).toNat = 1#1 := rfl
private theorem bv_u2_0 : BitVec.ofNat 2 (0 : UInt32).toNat = 0#2 := rfl
private theorem bv_u2_1 : BitVec.ofNat 2 (1 : UInt32).toNat = 1#2 := rfl
private theorem bv_u2_2 : BitVec.ofNat 2 (2 : UInt32).toNat = 2#2 := rfl
private theorem bv_u2_3 : BitVec.ofNat 2 (3 : UInt32).toNat = 3#2 := rfl
private theorem bv_u5_31 : BitVec.ofNat 5 (31 : UInt32).toNat = 31#5 := rfl
private theorem bv_u6_0 : BitVec.ofNat 6 (0 : UInt32).toNat = 0#6 := rfl
private theorem bv_u6_15 : BitVec.ofNat 6 (15 : UInt32).toNat = 15#6 := rfl
private theorem bv_u6_31 : BitVec.ofNat 6 (31 : UInt32).toNat = 31#6 := rfl
private theorem bv_u6_32 : BitVec.ofNat 6 (32 : UInt32).toNat = 32#6 := rfl
private theorem bv_u12_0 : BitVec.ofNat 12 (0 : UInt32).toNat = 0#12 := rfl
private theorem bv_u12_13 : BitVec.ofNat 12 (13 : UInt32).toNat = 13#12 := rfl
private theorem bv_u12_14 : BitVec.ofNat 12 (14 : UInt32).toNat = 14#12 := rfl
private theorem bv_u12_15 : BitVec.ofNat 12 (15 : UInt32).toNat = 15#12 := rfl
private theorem bv_u12_16 : BitVec.ofNat 12 (16 : UInt32).toNat = 16#12 := rfl
private theorem bv_u12_17 : BitVec.ofNat 12 (17 : UInt32).toNat = 17#12 := rfl
private theorem bv_u12_18 : BitVec.ofNat 12 (18 : UInt32).toNat = 18#12 := rfl
private theorem bv_u12_19 : BitVec.ofNat 12 (19 : UInt32).toNat = 19#12 := rfl
private theorem bv_u12_20 : BitVec.ofNat 12 (20 : UInt32).toNat = 20#12 := rfl
private theorem bv_u12_21 : BitVec.ofNat 12 (21 : UInt32).toNat = 21#12 := rfl
private theorem bv_u12_25 : BitVec.ofNat 12 (25 : UInt32).toNat = 25#12 := rfl
private theorem bv_u12_26 : BitVec.ofNat 12 (26 : UInt32).toNat = 26#12 := rfl
private theorem bv_u12_27 : BitVec.ofNat 12 (27 : UInt32).toNat = 27#12 := rfl
private theorem bv_u12_28 : BitVec.ofNat 12 (28 : UInt32).toNat = 28#12 := rfl
private theorem bv_u12_29 : BitVec.ofNat 12 (29 : UInt32).toNat = 29#12 := rfl
private theorem bv_u12_30 : BitVec.ofNat 12 (30 : UInt32).toNat = 30#12 := rfl
private theorem bv_u16_0 : BitVec.ofNat 16 (0 : UInt32).toNat = 0#16 := rfl
private theorem bv_u16_2 : BitVec.ofNat 16 (2 : UInt32).toNat = 2#16 := rfl
private theorem bv_u16_3 : BitVec.ofNat 16 (3 : UInt32).toNat = 3#16 := rfl
private theorem bv_u16_4 : BitVec.ofNat 16 (4 : UInt32).toNat = 4#16 := rfl
private theorem bv_uTmp1 : BitVec.ofNat 5 uTmp1.toNat = xTmp1 := rfl
private theorem bv_uTmp2 : BitVec.ofNat 5 uTmp2.toNat = xTmp2 := rfl
private theorem bv_uTmp3 : BitVec.ofNat 5 uTmp3.toNat = xTmp3 := rfl
private theorem bv_uCtx  : BitVec.ofNat 5 uCtx.toNat  = xCtx  := rfl
private theorem bv_uCu   : BitVec.ofNat 5 uCu.toNat   = xCu   := rfl
private theorem bv_uWin  : BitVec.ofNat 5 uWin.toNat  = xWin  := rfl
private theorem bv_uSWin : BitVec.ofNat 5 uSWin.toNat = xSWin := rfl
private theorem bv_uCallDepth : BitVec.ofNat 5 uCallDepth.toNat = xCallDepth := rfl

theorem fastEmitGuardedDiv64_eq (buf : ByteArray) (isMod isSigned : Bool)
    (rd rdiv : UInt32) (trapOff : Int) :
    fastEmitGuardedDiv64 buf isMod isSigned rd rdiv (Int32.ofInt trapOff).toUInt32 =
      appendWordsLE buf
        (emitGuardedDiv64 isMod isSigned (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rdiv.toNat) trapOff) := by
  unfold fastEmitGuardedDiv64 emitGuardedDiv64
  cases isSigned <;> cases isMod <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, appendWordsLE_cons, appendWordsLE_nil]
  · apply pushWordLE_congr _ (fastUdiv64_toBitVec rd rd rdiv)
    exact pushWordLE_congr rfl (by
      rw [fastCbz64_toBitVec, bv_ofNat_i32_toUInt32_eq_ofInt (by decide : 19 ≤ 32) trapOff])
  · apply pushWordLE_congr _ (by rw [fastMsub64_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastUdiv64_toBitVec]; rfl)
    exact pushWordLE_congr rfl (by
      rw [fastCbz64_toBitVec, bv_ofNat_i32_toUInt32_eq_ofInt (by decide : 19 ≤ 32) trapOff])
  · apply pushWordLE_congr _ (fastSdiv64_toBitVec rd rd rdiv)
    apply pushWordLE_congr _ (by
      rw [show (5 : UInt32) = (5 : Nat).toUInt32 from rfl, i32_sub_nat_toUInt32,
          fastCbz64_toBitVec, bv_ofNat_i32_toUInt32_eq_ofInt (by decide : 19 ≤ 32) (trapOff - ((5 : Nat) : Int))]; rfl)
    apply pushWordLE_congr _ (by rw [fastEorReg64_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastMovz64_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastCbnz64_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastAddImm64_toBitVec]; rfl)
    exact pushWordLE_congr rfl (by
      rw [fastCbz64_toBitVec, bv_ofNat_i32_toUInt32_eq_ofInt (by decide : 19 ≤ 32) trapOff])
  · apply pushWordLE_congr _ (by rw [fastMsub64_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastSdiv64_toBitVec]; rfl)
    apply pushWordLE_congr _ (by
      rw [show (5 : UInt32) = (5 : Nat).toUInt32 from rfl, i32_sub_nat_toUInt32,
          fastCbz64_toBitVec, bv_ofNat_i32_toUInt32_eq_ofInt (by decide : 19 ≤ 32) (trapOff - ((5 : Nat) : Int))]; rfl)
    apply pushWordLE_congr _ (by rw [fastEorReg64_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastMovz64_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastCbnz64_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastAddImm64_toBitVec]; rfl)
    exact pushWordLE_congr rfl (by
      rw [fastCbz64_toBitVec, bv_ofNat_i32_toUInt32_eq_ofInt (by decide : 19 ≤ 32) trapOff])

theorem fastEmitGuardedDiv32_eq (buf : ByteArray) (isMod isSigned : Bool)
    (rd rdiv : UInt32) (trapOff : Int) :
    fastEmitGuardedDiv32 buf isMod isSigned rd rdiv (Int32.ofInt trapOff).toUInt32 =
      appendWordsLE buf
        (emitGuardedDiv32 isMod isSigned (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rdiv.toNat) trapOff) := by
  unfold fastEmitGuardedDiv32 emitGuardedDiv32
  cases isSigned <;> cases isMod <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, appendWordsLE_cons, appendWordsLE_nil]
  · apply pushWordLE_congr _ (fastUdiv32_toBitVec rd rd rdiv)
    exact pushWordLE_congr rfl (by
      rw [fastCbz32_toBitVec, bv_ofNat_i32_toUInt32_eq_ofInt (by decide : 19 ≤ 32) trapOff])
  · apply pushWordLE_congr _ (by rw [fastMsub32_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastUdiv32_toBitVec]; rfl)
    exact pushWordLE_congr rfl (by
      rw [fastCbz32_toBitVec, bv_ofNat_i32_toUInt32_eq_ofInt (by decide : 19 ≤ 32) trapOff])
  · apply pushWordLE_congr _ (fastSdiv32_toBitVec rd rd rdiv)
    apply pushWordLE_congr _ (by
      rw [show (5 : UInt32) = (5 : Nat).toUInt32 from rfl, i32_sub_nat_toUInt32,
          fastCbz32_toBitVec, bv_ofNat_i32_toUInt32_eq_ofInt (by decide : 19 ≤ 32) (trapOff - ((5 : Nat) : Int))]; rfl)
    apply pushWordLE_congr _ (by rw [fastEorReg32_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastMovz32_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastCbnz32_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastAddImm32_toBitVec]; rfl)
    exact pushWordLE_congr rfl (by
      rw [fastCbz32_toBitVec, bv_ofNat_i32_toUInt32_eq_ofInt (by decide : 19 ≤ 32) trapOff])
  · apply pushWordLE_congr _ (by rw [fastMsub32_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastSdiv32_toBitVec]; rfl)
    apply pushWordLE_congr _ (by
      rw [show (5 : UInt32) = (5 : Nat).toUInt32 from rfl, i32_sub_nat_toUInt32,
          fastCbz32_toBitVec, bv_ofNat_i32_toUInt32_eq_ofInt (by decide : 19 ≤ 32) (trapOff - ((5 : Nat) : Int))]; rfl)
    apply pushWordLE_congr _ (by rw [fastEorReg32_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastMovz32_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastCbnz32_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastAddImm32_toBitVec]; rfl)
    exact pushWordLE_congr rfl (by
      rw [fastCbz32_toBitVec, bv_ofNat_i32_toUInt32_eq_ofInt (by decide : 19 ≤ 32) trapOff])

@[inline] def lenAlu64Op (ver : Sbpf.Version) (op : Sbpf.AluOp) (isImm : Bool) : Nat :=
  match op with
  | .hor64 => 2
  | .div   => if isImm && ver.enablePqr then 3 else 2
  | .mod   => if isImm && ver.enablePqr then 4 else 3
  | .sdiv  => 7
  | .smod  => 8
  | .uhmul => if isImm then 2 else 1
  | _      => 1

@[inline] def fastEmitAlu64Op (buf : ByteArray) (ver : Sbpf.Version) (op : Sbpf.AluOp)
    (isImm : Bool) (rd rsrc trapOff : UInt32) : ByteArray :=
  match op with
  | .add   => pushWordLE buf (fastAddReg64 rd rd rsrc)
  | .sub   => if isImm && ver.swapSubImm then pushWordLE buf (fastSubReg64 rd rsrc rd)
              else pushWordLE buf (fastSubReg64 rd rd rsrc)
  | .mul   => pushWordLE buf (fastMul64 rd rd rsrc)
  | .or    => pushWordLE buf (fastOrrReg64 rd rd rsrc)
  | .and   => pushWordLE buf (fastAndReg64 rd rd rsrc)
  | .lsh   => pushWordLE buf (fastLslv64 rd rd rsrc)
  | .rsh   => pushWordLE buf (fastLsrv64 rd rd rsrc)
  | .neg   => pushWordLE buf (fastNegReg64 rd rd)
  | .xor   => pushWordLE buf (fastEorReg64 rd rd rsrc)
  | .mov   => pushWordLE buf (fastMovReg64 rd rsrc)
  | .arsh  => pushWordLE buf (fastAsrv64 rd rd rsrc)
  | .hor64 => pushWordLE (pushWordLE buf (fastMovReg32 uTmp2 rsrc)) (fastOrrReg64 rd rd uTmp2 0 32)
  | .div   =>
    if isImm && ver.enablePqr then
      fastEmitGuardedDiv64 (pushWordLE buf (fastMovReg32 uTmp1 rsrc)) false false rd uTmp1 (trapOff - 1)
    else
      fastEmitGuardedDiv64 buf false false rd rsrc trapOff
  | .mod   =>
    if isImm && ver.enablePqr then
      fastEmitGuardedDiv64 (pushWordLE buf (fastMovReg32 uTmp1 rsrc)) true false rd uTmp1 (trapOff - 1)
    else
      fastEmitGuardedDiv64 buf true false rd rsrc trapOff
  | .sdiv  => fastEmitGuardedDiv64 buf false true rd rsrc trapOff
  | .smod  => fastEmitGuardedDiv64 buf true true rd rsrc trapOff
  | .uhmul =>
    if isImm then
      pushWordLE (pushWordLE buf (fastMovReg32 uTmp1 rsrc)) (fastUmulh64 rd rd uTmp1)
    else
      pushWordLE buf (fastUmulh64 rd rd rsrc)
  | .shmul => pushWordLE buf (fastSmulh64 rd rd rsrc)

theorem lenAlu64Op_eq (ver : Sbpf.Version) (op : Sbpf.AluOp) (isImm : Bool)
    (rd rsrc : BitVec 5) (trapOff : Int) :
    lenAlu64Op ver op isImm = (emitAlu64Op ver op isImm rd rsrc trapOff).length := by
  cases op <;> cases isImm <;> cases ver <;> rfl

private theorem fastEmitAlu64Op_hor64 (buf : ByteArray) (rd rsrc : UInt32) :
    pushWordLE (pushWordLE buf (fastMovReg32 uTmp2 rsrc)) (fastOrrReg64 rd rd uTmp2 0 32) =
      appendWordsLE buf
        [encodeMovReg32 xTmp2 (BitVec.ofNat 5 rsrc.toNat),
         encodeOrrReg64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rd.toNat) xTmp2 0#2 32#6] := by
  simp only [appendWordsLE_cons, appendWordsLE_nil]
  apply pushWordLE_congr _ (by rw [fastOrrReg64_toBitVec, bv_uTmp2, bv_u2_0, bv_u6_32])
  exact pushWordLE_congr rfl (by dsimp only [encodeMovReg32]; rw [fastOrrReg32_toBitVec, bv_uTmp2, bv_u5_31, bv_u2_0, bv_u6_0])

private theorem fastEmitAlu64Op_divPqr (buf : ByteArray) (isMod : Bool) (rd rsrc : UInt32) (trapOff : Int) :
    fastEmitGuardedDiv64 (pushWordLE buf (fastMovReg32 uTmp1 rsrc)) isMod false rd uTmp1
        ((Int32.ofInt trapOff).toUInt32 - 1) =
      appendWordsLE buf
        (encodeMovReg32 xTmp1 (BitVec.ofNat 5 rsrc.toNat) ::
          emitGuardedDiv64 isMod false (BitVec.ofNat 5 rd.toNat) xTmp1 (trapOff - 1)) := by
  simp only [appendWordsLE_cons]
  have hm : UInt32.ofBitVec (encodeMovReg32 xTmp1 (BitVec.ofNat 5 rsrc.toNat)) = fastMovReg32 uTmp1 rsrc :=
    u32_ofBitVec_eq (by dsimp only [encodeMovReg32]; rw [fastOrrReg32_toBitVec, bv_uTmp1, bv_u5_31, bv_u2_0, bv_u6_0])
  have hsub : (Int32.ofInt trapOff).toUInt32 - 1 = (Int32.ofInt (trapOff - 1)).toUInt32 :=
    i32_sub_nat_toUInt32 trapOff 1
  rw [hm, hsub]
  have hdiv := fastEmitGuardedDiv64_eq (pushWordLE buf (fastMovReg32 uTmp1 rsrc)) isMod false rd uTmp1 (trapOff - 1)
  rw [bv_uTmp1] at hdiv
  exact hdiv

private theorem fastEmitAlu64Op_uhmulImm (buf : ByteArray) (rd rsrc : UInt32) :
    pushWordLE (pushWordLE buf (fastMovReg32 uTmp1 rsrc)) (fastUmulh64 rd rd uTmp1) =
      appendWordsLE buf
        [encodeMovReg32 xTmp1 (BitVec.ofNat 5 rsrc.toNat),
         encodeUmulh64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rd.toNat) xTmp1] := by
  simp only [appendWordsLE_cons, appendWordsLE_nil]
  apply pushWordLE_congr _ (by rw [fastUmulh64_toBitVec, bv_uTmp1])
  exact pushWordLE_congr rfl (by dsimp only [encodeMovReg32]; rw [fastOrrReg32_toBitVec, bv_uTmp1, bv_u5_31, bv_u2_0, bv_u6_0])

theorem fastEmitAlu64Op_eq (buf : ByteArray) (ver : Sbpf.Version) (op : Sbpf.AluOp)
    (isImm : Bool) (rd rsrc : UInt32) (trapOff : Int) :
    fastEmitAlu64Op buf ver op isImm rd rsrc (Int32.ofInt trapOff).toUInt32 =
      appendWordsLE buf
        (emitAlu64Op ver op isImm (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rsrc.toNat) trapOff) := by
  cases op with
  | add   =>
    unfold fastEmitAlu64Op emitAlu64Op; dsimp only
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (by rw [fastAddReg64_toBitVec, bv_u2_0, bv_u6_0])
  | sub   =>
    unfold fastEmitAlu64Op emitAlu64Op; dsimp only
    by_cases h : (isImm && ver.swapSubImm) = true
    · simp only [h, ↓reduceIte]
      exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (by rw [fastSubReg64_toBitVec, bv_u2_0, bv_u6_0])
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (by rw [fastSubReg64_toBitVec, bv_u2_0, bv_u6_0])
  | mul   =>
    unfold fastEmitAlu64Op emitAlu64Op; dsimp only
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (by dsimp only [encodeMul64]; rw [fastMadd64_toBitVec, bv_u5_31])
  | or    =>
    unfold fastEmitAlu64Op emitAlu64Op; dsimp only
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (by rw [fastOrrReg64_toBitVec, bv_u2_0, bv_u6_0])
  | and   =>
    unfold fastEmitAlu64Op emitAlu64Op; dsimp only
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (by rw [fastAndReg64_toBitVec, bv_u2_0, bv_u6_0])
  | lsh   =>
    unfold fastEmitAlu64Op emitAlu64Op; dsimp only
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastLslv64_toBitVec rd rd rsrc)
  | rsh   =>
    unfold fastEmitAlu64Op emitAlu64Op; dsimp only
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastLsrv64_toBitVec rd rd rsrc)
  | neg   =>
    unfold fastEmitAlu64Op emitAlu64Op; dsimp only
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (by dsimp only [encodeNegReg64]; rw [fastSubReg64_toBitVec, bv_u5_31, bv_u2_0, bv_u6_0])
  | xor   =>
    unfold fastEmitAlu64Op emitAlu64Op; dsimp only
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (by rw [fastEorReg64_toBitVec, bv_u2_0, bv_u6_0])
  | mov   =>
    unfold fastEmitAlu64Op emitAlu64Op; dsimp only
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (by dsimp only [encodeMovReg64]; rw [fastOrrReg64_toBitVec, bv_u5_31, bv_u2_0, bv_u6_0])
  | arsh  =>
    unfold fastEmitAlu64Op emitAlu64Op; dsimp only
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastAsrv64_toBitVec rd rd rsrc)
  | hor64 => exact fastEmitAlu64Op_hor64 buf rd rsrc
  | div   =>
    unfold fastEmitAlu64Op emitAlu64Op; dsimp only
    by_cases h : (isImm && ver.enablePqr) = true
    · simp only [h, ↓reduceIte]; exact fastEmitAlu64Op_divPqr buf false rd rsrc trapOff
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact fastEmitGuardedDiv64_eq buf false false rd rsrc trapOff
  | mod   =>
    unfold fastEmitAlu64Op emitAlu64Op; dsimp only
    by_cases h : (isImm && ver.enablePqr) = true
    · simp only [h, ↓reduceIte]; exact fastEmitAlu64Op_divPqr buf true rd rsrc trapOff
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact fastEmitGuardedDiv64_eq buf true false rd rsrc trapOff
  | sdiv  => exact fastEmitGuardedDiv64_eq buf false true rd rsrc trapOff
  | smod  => exact fastEmitGuardedDiv64_eq buf true true rd rsrc trapOff
  | uhmul =>
    unfold fastEmitAlu64Op emitAlu64Op; dsimp only
    by_cases h : isImm = true
    · simp only [h, ↓reduceIte]; exact fastEmitAlu64Op_uhmulImm buf rd rsrc
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastUmulh64_toBitVec rd rd rsrc)
  | shmul =>
    unfold fastEmitAlu64Op emitAlu64Op; dsimp only
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastSmulh64_toBitVec rd rd rsrc)

@[inline] def lenAlu32Op (ver : Sbpf.Version) (op : Sbpf.AluOp) : Nat :=
  let extLen := if ver.explicitSignExt then 0 else 1
  match op with
  | .add | .sub => 1 + extLen
  | .mul  => if ver.enablePqr then 1 else 1 + extLen
  | .div  => 2
  | .mod  => 3
  | .sdiv => 7
  | .smod => 8
  | _     => 1

@[inline] def fastEmitAlu32Op (buf : ByteArray) (ver : Sbpf.Version) (op : Sbpf.AluOp)
    (isImm : Bool) (rd rsrc trapOff : UInt32) : ByteArray :=
  let emitExt (b : ByteArray) : ByteArray :=
    if ver.explicitSignExt then b else pushWordLE b (fastSxtw rd rd)
  match op with
  | .add  => emitExt (pushWordLE buf (fastAddReg32 rd rd rsrc))
  | .sub  =>
    let b := if isImm && ver.swapSubImm then pushWordLE buf (fastSubReg32 rd rsrc rd)
             else pushWordLE buf (fastSubReg32 rd rd rsrc)
    emitExt b
  | .mul  =>
    let b := pushWordLE buf (fastMul32 rd rd rsrc)
    if ver.enablePqr then b else emitExt b
  | .or   => pushWordLE buf (fastOrrReg32 rd rd rsrc)
  | .and  => pushWordLE buf (fastAndReg32 rd rd rsrc)
  | .lsh  => pushWordLE buf (fastLslv32 rd rd rsrc)
  | .rsh  => pushWordLE buf (fastLsrv32 rd rd rsrc)
  | .neg  => pushWordLE buf (fastNegReg32 rd rd)
  | .xor  => pushWordLE buf (fastEorReg32 rd rd rsrc)
  | .mov  =>
    if !isImm && ver.explicitSignExt then pushWordLE buf (fastSxtw rd rsrc)
    else pushWordLE buf (fastMovReg32 rd rsrc)
  | .arsh => pushWordLE buf (fastAsrv32 rd rd rsrc)
  | .div  => fastEmitGuardedDiv32 buf false false rd rsrc trapOff
  | .mod  => fastEmitGuardedDiv32 buf true false rd rsrc trapOff
  | .sdiv => fastEmitGuardedDiv32 buf false true rd rsrc trapOff
  | .smod => fastEmitGuardedDiv32 buf true true rd rsrc trapOff
  | .uhmul | .shmul | .hor64 => pushWordLE buf (fastB trapOff)

theorem lenAlu32Op_eq (ver : Sbpf.Version) (op : Sbpf.AluOp) (isImm : Bool)
    (rd rsrc : BitVec 5) (trapOff : Int) :
    lenAlu32Op ver op = (emitAlu32Op ver op isImm rd rsrc trapOff).length := by
  cases op <;> cases isImm <;> cases ver <;> rfl

theorem fastEmitAlu32Op_eq (buf : ByteArray) (ver : Sbpf.Version) (op : Sbpf.AluOp)
    (isImm : Bool) (rd rsrc : UInt32) (trapOff : Int) :
    fastEmitAlu32Op buf ver op isImm rd rsrc (Int32.ofInt trapOff).toUInt32 =
      appendWordsLE buf
        (emitAlu32Op ver op isImm (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rsrc.toNat) trapOff) := by
  have hext : ∀ b,
      (if ver.explicitSignExt = true then b else pushWordLE b (fastSxtw rd rd)) =
      appendWordsLE b
        (if ver.explicitSignExt = true then [] else [encodeSxtw (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rd.toNat)]) := by
    intro b
    cases ver.explicitSignExt
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastSbfm64_toBitVec rd rd 0 31)
    · simp
  cases op with
  | add =>
    unfold fastEmitAlu32Op emitAlu32Op; dsimp only
    rw [appendWordsLE_append, hext,
        pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastAddReg32_toBitVec rd rd rsrc 0 0)]; rfl
  | sub =>
    unfold fastEmitAlu32Op emitAlu32Op; dsimp only
    rw [appendWordsLE_append, hext]
    split
    · rw [pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastSubReg32_toBitVec rd rsrc rd 0 0)]; rfl
    · rw [pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastSubReg32_toBitVec rd rd rsrc 0 0)]; rfl
  | mul =>
    unfold fastEmitAlu32Op emitAlu32Op; dsimp only
    split
    · exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastMadd32_toBitVec rd rd rsrc 31)
    · rw [appendWordsLE_append, hext,
          pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastMadd32_toBitVec rd rd rsrc 31)]; rfl
  | or   => exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastOrrReg32_toBitVec rd rd rsrc 0 0)
  | and  => exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastAndReg32_toBitVec rd rd rsrc 0 0)
  | lsh  => exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastLslv32_toBitVec rd rd rsrc)
  | rsh  => exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastLsrv32_toBitVec rd rd rsrc)
  | neg  => exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastSubReg32_toBitVec rd 31 rd 0 0)
  | xor  => exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastEorReg32_toBitVec rd rd rsrc 0 0)
  | mov  =>
    unfold fastEmitAlu32Op emitAlu32Op; dsimp only
    split
    · exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastSbfm64_toBitVec rd rsrc 0 31)
    · exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastOrrReg32_toBitVec rd 31 rsrc 0 0)
  | arsh => exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastAsrv32_toBitVec rd rd rsrc)
  | div  => exact fastEmitGuardedDiv32_eq buf false false rd rsrc trapOff
  | mod  => exact fastEmitGuardedDiv32_eq buf true false rd rsrc trapOff
  | sdiv => exact fastEmitGuardedDiv32_eq buf false true rd rsrc trapOff
  | smod => exact fastEmitGuardedDiv32_eq buf true true rd rsrc trapOff
  | uhmul | shmul | hor64 =>
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _
      (by rw [fastB_toBitVec, bv_ofNat_i32_toUInt32_eq_ofInt (by decide)])

@[inline] def lenEndian : Sbpf.EndianKind → Nat
  | .le64 => 0
  | .be16 => 2
  | _     => 1

@[inline] def fastEmitEndian (buf : ByteArray) (k : Sbpf.EndianKind) (rd : UInt32) : ByteArray :=
  match k with
  | .le16 => pushWordLE buf (fastUxth64 rd rd)
  | .le32 => pushWordLE buf (fastMovReg32 rd rd)
  | .le64 => buf
  | .be16 => pushWordLE (pushWordLE buf (fastRev16_32 rd rd)) (fastUxth64 rd rd)
  | .be32 => pushWordLE buf (fastRev32 rd rd)
  | .be64 => pushWordLE buf (fastRev64 rd rd)

theorem lenEndian_eq (k : Sbpf.EndianKind) (rd : BitVec 5) :
    lenEndian k = (emitEndian k rd).length := by
  cases k <;> rfl

theorem fastEmitEndian_eq (buf : ByteArray) (k : Sbpf.EndianKind) (rd : UInt32) :
    fastEmitEndian buf k rd = appendWordsLE buf (emitEndian k (BitVec.ofNat 5 rd.toNat)) := by
  cases k with
  | le16 => exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastUbfm64_toBitVec rd rd 0 15)
  | le32 => exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastOrrReg32_toBitVec rd 31 rd 0 0)
  | le64 => rfl
  | be16 =>
    simp only [fastEmitEndian, emitEndian, appendWordsLE_cons, appendWordsLE_nil]
    apply pushWordLE_congr _ (by rw [fastUbfm64_toBitVec]; rfl)
    exact pushWordLE_congr rfl (fastRev16_32_toBitVec rd rd)
  | be32 => exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastRev32_toBitVec rd rd)
  | be64 => exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastRev64_toBitVec rd rd)

theorem emitImm64_eq_emitMovImm64 (rd : BitVec 5) (imm : UInt64) :
    emitImm64 rd imm = emitMovImm64 rd imm := rfl

@[inline] def lenConstUdiv64 (plan : Udiv64Magic) : Nat :=
  match plan with
  | .one => 0
  | .pow2 _ => 1
  | .mulShift m sh => lenMovImm64 m + 1 + (if sh == 0 then 0 else 1)
  | .mulAddShift mLow sh => lenMovImm64 mLow + 3 + (if sh ≤ 1 then 0 else 1)

@[inline] def fastEmitConstUdiv64 (buf : ByteArray) (rd tmp1 tmp2 : UInt32) (plan : Udiv64Magic) : ByteArray :=
  match plan with
  | .one => buf
  | .pow2 k => pushWordLE buf (fastLsrImm64 rd rd k.toUInt32)
  | .mulShift m sh =>
    let buf := fastEmitMovImm64 buf tmp1 m
    let buf := pushWordLE buf (fastUmulh64 rd rd tmp1)
    if sh == 0 then buf else pushWordLE buf (fastLsrImm64 rd rd sh.toUInt32)
  | .mulAddShift mLow sh =>
    let buf := fastEmitMovImm64 buf tmp1 mLow
    let buf := buf
      |>.pushWordLE (fastUmulh64 tmp2 rd tmp1)
      |>.pushWordLE (fastSubReg64 rd rd tmp2)
      |>.pushWordLE (fastAddReg64 rd tmp2 rd 1 1)
    if sh ≤ 1 then buf else pushWordLE buf (fastLsrImm64 rd rd (sh - 1).toUInt32)

theorem lenConstUdiv64_eq (rd tmp1 tmp2 : BitVec 5) (plan : Udiv64Magic) :
    lenConstUdiv64 plan = (emitConstUdiv64 rd tmp1 tmp2 plan).length := by
  cases plan with
  | one => rfl
  | pow2 k => rfl
  | mulShift m sh =>
    unfold lenConstUdiv64 emitConstUdiv64; dsimp only
    rw [emitImm64_eq_emitMovImm64, List.length_append, List.length_append, lenMovImm64_eq tmp1 m]
    split <;> simp
  | mulAddShift mLow sh =>
    unfold lenConstUdiv64 emitConstUdiv64; dsimp only
    rw [emitImm64_eq_emitMovImm64, List.length_append, List.length_append, lenMovImm64_eq tmp1 mLow]
    split <;> simp

theorem fastEmitConstUdiv64_eq (buf : ByteArray) (rd tmp1 tmp2 : UInt32) (plan : Udiv64Magic) :
    fastEmitConstUdiv64 buf rd tmp1 tmp2 plan =
      appendWordsLE buf
        (emitConstUdiv64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 tmp1.toNat) (BitVec.ofNat 5 tmp2.toNat) plan) := by
  cases plan with
  | one => rfl
  | pow2 k =>
    unfold fastEmitConstUdiv64 emitConstUdiv64
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _
      (by rw [fastLsrImm64_toBitVec, bv_ofNat_u32_ofNat_eq (by decide)])
  | mulShift m sh =>
    unfold fastEmitConstUdiv64 emitConstUdiv64; dsimp only
    rw [emitImm64_eq_emitMovImm64, appendWordsLE_append, appendWordsLE_append, fastEmitMovImm64_eq,
        pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastUmulh64_toBitVec rd rd tmp1)]
    split
    · rfl
    · exact pushWordLE_eq_appendWordsLE_singleton _ _ _
        (by rw [fastLsrImm64_toBitVec, bv_ofNat_u32_ofNat_eq (by decide)])
  | mulAddShift mLow sh =>
    unfold fastEmitConstUdiv64 emitConstUdiv64; dsimp only
    rw [emitImm64_eq_emitMovImm64, appendWordsLE_append, appendWordsLE_append, fastEmitMovImm64_eq buf tmp1 mLow]
    have h3 : ∀ b : ByteArray,
        (b |>.pushWordLE (fastUmulh64 tmp2 rd tmp1)
           |>.pushWordLE (fastSubReg64 rd rd tmp2)
           |>.pushWordLE (fastAddReg64 rd tmp2 rd 1 1)) =
        appendWordsLE b
          [encodeUmulh64 (BitVec.ofNat 5 tmp2.toNat) (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 tmp1.toNat),
           encodeSubReg64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 tmp2.toNat),
           encodeAddReg64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 tmp2.toNat) (BitVec.ofNat 5 rd.toNat) 1#2 1#6] := by
      intro b
      simp only [appendWordsLE_cons, appendWordsLE_nil]
      rw [u32_ofBitVec_eq (fastUmulh64_toBitVec tmp2 rd tmp1),
          u32_ofBitVec_eq (show BitVec.ofNat 32 (fastSubReg64 rd rd tmp2 0 0).toNat =
              encodeSubReg64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 tmp2.toNat) 0#2 0#6
              from fastSubReg64_toBitVec rd rd tmp2 0 0),
          u32_ofBitVec_eq (show BitVec.ofNat 32 (fastAddReg64 rd tmp2 rd 1 1).toNat =
              encodeAddReg64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 tmp2.toNat) (BitVec.ofNat 5 rd.toNat) 1#2 1#6
              from fastAddReg64_toBitVec rd tmp2 rd 1 1)]
    rw [h3]
    by_cases hsh : sh ≤ 1
    · simp only [hsh, ↓reduceIte, appendWordsLE_nil]
    · simp only [hsh, ↓reduceIte]
      exact pushWordLE_eq_appendWordsLE_singleton _ _ _
        (by rw [fastLsrImm64_toBitVec, bv_ofNat_u32_ofNat_eq (by decide)])

@[inline] def lenConstUmod64 (d : UInt64) (plan : Udiv64Magic) : Nat :=
  match plan with
  | .one => 1
  | .pow2 _ => 1
  | .mulShift m sh => lenMovImm64 m + 1 + (if sh == 0 then 0 else 1) + lenMovImm64 d + 1
  | .mulAddShift mLow sh => lenMovImm64 mLow + 3 + (if sh ≤ 1 then 0 else 1) + lenMovImm64 d + 1

@[inline] def fastEmitConstUmod64 (buf : ByteArray) (rd tmp1 tmp2 tmp3 : UInt32)
    (d : UInt64) (plan : Udiv64Magic) : ByteArray :=
  match plan with
  | .one => pushWordLE buf (fastMovz64 rd 0 0)
  | .pow2 k => pushWordLE buf (fastAndLowBits64 rd rd k)
  | .mulShift m sh =>
    let buf := fastEmitMovImm64 buf tmp1 m
    let buf := pushWordLE buf (fastUmulh64 tmp2 rd tmp1)
    let buf := if sh == 0 then buf else pushWordLE buf (fastLsrImm64 tmp2 tmp2 sh.toUInt32)
    let buf := fastEmitMovImm64 buf tmp1 d
    pushWordLE buf (fastMsub64 rd tmp2 tmp1 rd)
  | .mulAddShift mLow sh =>
    let buf := fastEmitMovImm64 buf tmp1 mLow
    let buf := buf
      |>.pushWordLE (fastUmulh64 tmp2 rd tmp1)
      |>.pushWordLE (fastSubReg64 tmp3 rd tmp2)
      |>.pushWordLE (fastAddReg64 tmp2 tmp2 tmp3 1 1)
    let buf := if sh ≤ 1 then buf else pushWordLE buf (fastLsrImm64 tmp2 tmp2 (sh - 1).toUInt32)
    let buf := fastEmitMovImm64 buf tmp1 d
    pushWordLE buf (fastMsub64 rd tmp2 tmp1 rd)

theorem lenConstUmod64_eq (rd tmp1 tmp2 tmp3 : BitVec 5) (d : UInt64) (plan : Udiv64Magic) :
    lenConstUmod64 d plan = (emitConstUmod64 rd tmp1 tmp2 tmp3 d plan).length := by
  cases plan with
  | one => rfl
  | pow2 k => rfl
  | mulShift m sh =>
    unfold lenConstUmod64 emitConstUmod64; dsimp only
    rw [emitImm64_eq_emitMovImm64, emitImm64_eq_emitMovImm64]
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [lenMovImm64_eq tmp1 m, lenMovImm64_eq tmp1 d]
    split <;> simp <;> omega
  | mulAddShift mLow sh =>
    unfold lenConstUmod64 emitConstUmod64; dsimp only
    rw [emitImm64_eq_emitMovImm64, emitImm64_eq_emitMovImm64]
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [lenMovImm64_eq tmp1 mLow, lenMovImm64_eq tmp1 d]
    split <;> simp <;> omega

theorem fastEmitConstUmod64_eq (buf : ByteArray) (rd tmp1 tmp2 tmp3 : UInt32)
    (d : UInt64) (plan : Udiv64Magic) :
    fastEmitConstUmod64 buf rd tmp1 tmp2 tmp3 d plan =
      appendWordsLE buf
        (emitConstUmod64 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 tmp1.toNat)
          (BitVec.ofNat 5 tmp2.toNat) (BitVec.ofNat 5 tmp3.toNat) d plan) := by
  cases plan with
  | one =>
    unfold fastEmitConstUmod64 emitConstUmod64
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastMovz64_toBitVec rd 0 0)
  | pow2 k =>
    unfold fastEmitConstUmod64 emitConstUmod64
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastAndLowBits64_toBitVec rd rd k)
  | mulShift m sh =>
    unfold fastEmitConstUmod64 emitConstUmod64; dsimp only
    rw [emitImm64_eq_emitMovImm64, emitImm64_eq_emitMovImm64,
        appendWordsLE_append, appendWordsLE_append, appendWordsLE_append, appendWordsLE_append,
        fastEmitMovImm64_eq,
        pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastUmulh64_toBitVec tmp2 rd tmp1)]
    have hsh :
        ∀ b, (if (sh == 0) = true then b else pushWordLE b (fastLsrImm64 tmp2 tmp2 sh.toUInt32)) =
          appendWordsLE b (if (sh == 0) = true then [] else [encodeLsrImm64 (BitVec.ofNat 5 tmp2.toNat) (BitVec.ofNat 5 tmp2.toNat) (BitVec.ofNat 6 sh)]) := by
      intro b; split
      · rfl
      · exact pushWordLE_eq_appendWordsLE_singleton _ _ _
          (by rw [fastLsrImm64_toBitVec, bv_ofNat_u32_ofNat_eq (by decide)])
    rw [hsh, fastEmitMovImm64_eq]
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastMsub64_toBitVec rd tmp2 tmp1 rd)
  | mulAddShift mLow sh =>
    unfold fastEmitConstUmod64 emitConstUmod64; dsimp only
    rw [emitImm64_eq_emitMovImm64, emitImm64_eq_emitMovImm64,
        appendWordsLE_append, appendWordsLE_append, appendWordsLE_append, appendWordsLE_append,
        fastEmitMovImm64_eq buf tmp1 mLow]
    have h3 : ∀ b : ByteArray,
        (b |>.pushWordLE (fastUmulh64 tmp2 rd tmp1)
           |>.pushWordLE (fastSubReg64 tmp3 rd tmp2)
           |>.pushWordLE (fastAddReg64 tmp2 tmp2 tmp3 1 1)) =
        appendWordsLE b
          [encodeUmulh64 (BitVec.ofNat 5 tmp2.toNat) (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 tmp1.toNat),
           encodeSubReg64 (BitVec.ofNat 5 tmp3.toNat) (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 tmp2.toNat),
           encodeAddReg64 (BitVec.ofNat 5 tmp2.toNat) (BitVec.ofNat 5 tmp2.toNat) (BitVec.ofNat 5 tmp3.toNat) 1#2 1#6] := by
      intro b
      simp only [appendWordsLE_cons, appendWordsLE_nil]
      rw [u32_ofBitVec_eq (fastUmulh64_toBitVec tmp2 rd tmp1),
          u32_ofBitVec_eq (show BitVec.ofNat 32 (fastSubReg64 tmp3 rd tmp2 0 0).toNat =
              encodeSubReg64 (BitVec.ofNat 5 tmp3.toNat) (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 tmp2.toNat) 0#2 0#6
              from fastSubReg64_toBitVec tmp3 rd tmp2 0 0),
          u32_ofBitVec_eq (show BitVec.ofNat 32 (fastAddReg64 tmp2 tmp2 tmp3 1 1).toNat =
              encodeAddReg64 (BitVec.ofNat 5 tmp2.toNat) (BitVec.ofNat 5 tmp2.toNat) (BitVec.ofNat 5 tmp3.toNat) 1#2 1#6
              from fastAddReg64_toBitVec tmp2 tmp2 tmp3 1 1)]
    rw [h3]
    have hsh :
        ∀ b, (if sh ≤ 1 then b else pushWordLE b (fastLsrImm64 tmp2 tmp2 (sh - 1).toUInt32)) =
          appendWordsLE b (if sh ≤ 1 then [] else [encodeLsrImm64 (BitVec.ofNat 5 tmp2.toNat) (BitVec.ofNat 5 tmp2.toNat) (BitVec.ofNat 6 (sh - 1))]) := by
      intro b; split
      · rfl
      · exact pushWordLE_eq_appendWordsLE_singleton _ _ _
          (by rw [fastLsrImm64_toBitVec, bv_ofNat_u32_ofNat_eq (by decide)])
    rw [hsh, fastEmitMovImm64_eq]
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastMsub64_toBitVec rd tmp2 tmp1 rd)

@[inline] def lenConstUdiv32 (plan : Udiv32Magic) : Nat :=
  match plan with
  | .one => 1
  | .pow2 _ => 1
  | .umulh m => 1 + lenMovImm64 m + 1

@[inline] def fastEmitConstUdiv32 (buf : ByteArray) (rd tmp1 tmp2 : UInt32) (plan : Udiv32Magic) : ByteArray :=
  match plan with
  | .one => pushWordLE buf (fastMovReg32 rd rd)
  | .pow2 k => pushWordLE buf (fastLsrImm32 rd rd k.toUInt32)
  | .umulh m =>
    let buf := pushWordLE buf (fastMovReg32 tmp2 rd)
    let buf := fastEmitMovImm64 buf tmp1 m
    pushWordLE buf (fastUmulh64 rd tmp2 tmp1)

theorem lenConstUdiv32_eq (rd tmp1 tmp2 : BitVec 5) (plan : Udiv32Magic) :
    lenConstUdiv32 plan = (emitConstUdiv32 rd tmp1 tmp2 plan).length := by
  cases plan with
  | one => rfl
  | pow2 k => rfl
  | umulh m =>
    unfold lenConstUdiv32 emitConstUdiv32; dsimp only
    rw [emitImm64_eq_emitMovImm64, List.length_append, List.length_append, lenMovImm64_eq tmp1 m]; rfl

theorem fastEmitConstUdiv32_eq (buf : ByteArray) (rd tmp1 tmp2 : UInt32) (plan : Udiv32Magic) :
    fastEmitConstUdiv32 buf rd tmp1 tmp2 plan =
      appendWordsLE buf
        (emitConstUdiv32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 tmp1.toNat) (BitVec.ofNat 5 tmp2.toNat) plan) := by
  cases plan with
  | one =>
    unfold fastEmitConstUdiv32 emitConstUdiv32
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastOrrReg32_toBitVec rd 31 rd 0 0)
  | pow2 k =>
    unfold fastEmitConstUdiv32 emitConstUdiv32
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _
      (by rw [fastLsrImm32_toBitVec, bv_ofNat_u32_ofNat_eq (by decide)])
  | umulh m =>
    unfold fastEmitConstUdiv32 emitConstUdiv32; dsimp only
    rw [emitImm64_eq_emitMovImm64, appendWordsLE_append, appendWordsLE_append,
        pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastOrrReg32_toBitVec tmp2 31 rd 0 0),
        fastEmitMovImm64_eq]
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastUmulh64_toBitVec rd tmp2 tmp1)

@[inline] def lenConstUmod32 (d : UInt32) (plan : Udiv32Magic) : Nat :=
  match plan with
  | .one => 1
  | .pow2 _ => 1
  | .umulh m => 1 + lenMovImm64 m + 1 + lenMovImm64 d.toUInt64 + 1

@[inline] def fastEmitConstUmod32 (buf : ByteArray) (rd tmp1 tmp2 tmp3 : UInt32)
    (d : UInt32) (plan : Udiv32Magic) : ByteArray :=
  match plan with
  | .one => pushWordLE buf (fastMovz64 rd 0 0)
  | .pow2 k => pushWordLE buf (fastAndLowBits64 rd rd k)
  | .umulh m =>
    let buf := pushWordLE buf (fastMovReg32 tmp2 rd)
    let buf := fastEmitMovImm64 buf tmp1 m
    let buf := pushWordLE buf (fastUmulh64 tmp3 tmp2 tmp1)
    let buf := fastEmitMovImm64 buf tmp1 d.toUInt64
    pushWordLE buf (fastMsub32 rd tmp3 tmp1 rd)

theorem lenConstUmod32_eq (rd tmp1 tmp2 tmp3 : BitVec 5) (d : UInt32) (plan : Udiv32Magic) :
    lenConstUmod32 d plan = (emitConstUmod32 rd tmp1 tmp2 tmp3 d plan).length := by
  cases plan with
  | one => rfl
  | pow2 k => rfl
  | umulh m =>
    unfold lenConstUmod32 emitConstUmod32; dsimp only
    rw [emitImm64_eq_emitMovImm64, emitImm64_eq_emitMovImm64]
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [lenMovImm64_eq tmp1 m, lenMovImm64_eq tmp1 d.toUInt64]

theorem fastEmitConstUmod32_eq (buf : ByteArray) (rd tmp1 tmp2 tmp3 : UInt32)
    (d : UInt32) (plan : Udiv32Magic) :
    fastEmitConstUmod32 buf rd tmp1 tmp2 tmp3 d plan =
      appendWordsLE buf
        (emitConstUmod32 (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 tmp1.toNat)
          (BitVec.ofNat 5 tmp2.toNat) (BitVec.ofNat 5 tmp3.toNat) d plan) := by
  cases plan with
  | one =>
    unfold fastEmitConstUmod32 emitConstUmod32
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastMovz64_toBitVec rd 0 0)
  | pow2 k =>
    unfold fastEmitConstUmod32 emitConstUmod32
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastAndLowBits64_toBitVec rd rd k)
  | umulh m =>
    unfold fastEmitConstUmod32 emitConstUmod32; dsimp only
    rw [emitImm64_eq_emitMovImm64, emitImm64_eq_emitMovImm64,
        appendWordsLE_append, appendWordsLE_append, appendWordsLE_append, appendWordsLE_append,
        pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastOrrReg32_toBitVec tmp2 31 rd 0 0),
        fastEmitMovImm64_eq,
        pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastUmulh64_toBitVec tmp3 tmp2 tmp1),
        fastEmitMovImm64_eq]
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastMsub32_toBitVec rd tmp3 tmp1 rd)

@[inline] def lenAluInsn (ver : Sbpf.Version) (insn : Sbpf.Insn) : Nat :=
  match insn with
  | .alu64Imm op _ imm =>
    let b := fastSext32To64 imm
    let u := imm.toUInt32
    let neg := 0 - u
    match op with
    | .mov => lenMovImm64 b
    | .neg => 1
    | .add =>
      if u == 0 then 0
      else if 0 < u && u < 4096 then 1
      else if 0 < neg && neg < 4096 then 1
      else if 0 < u && u < 0x1000000 && (u &&& 0xFFF) == 0 then 1
      else if 0 < neg && neg < 0x1000000 && (neg &&& 0xFFF) == 0 then 1
      else lenMovImm64 b + 1
    | .sub =>
      if !ver.swapSubImm && u == 0 then 0
      else if !ver.swapSubImm && 0 < u && u < 4096 then 1
      else if !ver.swapSubImm && 0 < neg && neg < 4096 then 1
      else if !ver.swapSubImm && 0 < u && u < 0x1000000 && (u &&& 0xFFF) == 0 then 1
      else if !ver.swapSubImm && 0 < neg && neg < 0x1000000 && (neg &&& 0xFFF) == 0 then 1
      else lenMovImm64 b + lenAlu64Op ver .sub true
    | .lsh | .rsh | .arsh =>
      if (b &&& 63).toNat == 0 then 0 else 1
    | .div =>
      let d := if ver.enablePqr then Sbpf.zext32 b else b
      match chooseUdiv64Magic d with
      | some plan => lenConstUdiv64 plan
      | none => lenMovImm64 b + lenAlu64Op ver .div true
    | .mod =>
      let d := if ver.enablePqr then Sbpf.zext32 b else b
      match chooseUdiv64Magic d with
      | some plan => lenConstUmod64 d plan
      | none => lenMovImm64 b + lenAlu64Op ver .mod true
    | _ => lenMovImm64 b + lenAlu64Op ver op true
  | .alu64Reg op _ _ => lenAlu64Op ver op false
  | .alu32Imm op _ imm =>
    let b := fastSext32To64 imm
    match op with
    | .neg => 1
    | .mov => lenMovImm64 b.toUInt32.toUInt64
    | .lsh | .rsh | .arsh => 1
    | .div =>
      match chooseUdiv32Magic b.toUInt32 with
      | some plan => lenConstUdiv32 plan
      | none => lenMovImm64 b + lenAlu32Op ver .div
    | .mod =>
      match chooseUdiv32Magic b.toUInt32 with
      | some plan => lenConstUmod32 b.toUInt32 plan
      | none => lenMovImm64 b + lenAlu32Op ver .mod
    | _ => lenMovImm64 b + lenAlu32Op ver op
  | .alu32Reg op _ _ => lenAlu32Op ver op
  | .lddw _ imm      => lenMovImm64 imm
  | .endian k _      => lenEndian k
  | _                => 0

@[inline] def fastEmitAluInsn (buf : ByteArray) (ver : Sbpf.Version) (insn : Sbpf.Insn)
    (trapOff : UInt32) : ByteArray :=
  match insn with
  | .alu64Imm op dst imm =>
    let rd := fastSbpfGpr dst
    let b := fastSext32To64 imm
    let u := imm.toUInt32
    let neg := 0 - u
    match op with
    | .mov => fastEmitMovImm64 buf rd b
    | .neg => pushWordLE buf (fastNegReg64 rd rd)
    | .add =>
      if u == 0 then buf
      else if 0 < u && u < 4096 then
        pushWordLE buf (fastAddImm64 rd rd u 0)
      else if 0 < neg && neg < 4096 then
        pushWordLE buf (fastSubImm64 rd rd neg 0)
      else if 0 < u && u < 0x1000000 && (u &&& 0xFFF) == 0 then
        pushWordLE buf (fastAddImm64 rd rd (u >>> 12) 1)
      else if 0 < neg && neg < 0x1000000 && (neg &&& 0xFFF) == 0 then
        pushWordLE buf (fastSubImm64 rd rd (neg >>> 12) 1)
      else
        let buf := fastEmitMovImm64 buf uTmp1 b
        pushWordLE buf (fastAddReg64 rd rd uTmp1)
    | .sub =>
      if !ver.swapSubImm && u == 0 then buf
      else if !ver.swapSubImm && 0 < u && u < 4096 then
        pushWordLE buf (fastSubImm64 rd rd u 0)
      else if !ver.swapSubImm && 0 < neg && neg < 4096 then
        pushWordLE buf (fastAddImm64 rd rd neg 0)
      else if !ver.swapSubImm && 0 < u && u < 0x1000000 && (u &&& 0xFFF) == 0 then
        pushWordLE buf (fastSubImm64 rd rd (u >>> 12) 1)
      else if !ver.swapSubImm && 0 < neg && neg < 0x1000000 && (neg &&& 0xFFF) == 0 then
        pushWordLE buf (fastAddImm64 rd rd (neg >>> 12) 1)
      else
        let iwLen := (lenMovImm64 b).toUInt32
        let buf := fastEmitMovImm64 buf uTmp1 b
        fastEmitAlu64Op buf ver .sub true rd uTmp1 (trapOff - iwLen)
    | .lsh =>
      let sh := (b &&& 63).toNat
      if sh == 0 then buf else pushWordLE buf (fastLslImm64 rd rd sh)
    | .rsh =>
      let sh := (b &&& 63).toNat
      if sh == 0 then buf else pushWordLE buf (fastLsrImm64 rd rd sh.toUInt32)
    | .arsh =>
      let sh := (b &&& 63).toNat
      if sh == 0 then buf else pushWordLE buf (fastAsrImm64 rd rd sh.toUInt32)
    | .div =>
      let d := if ver.enablePqr then Sbpf.zext32 b else b
      match chooseUdiv64Magic d with
      | some plan => fastEmitConstUdiv64 buf rd uTmp1 uTmp2 plan
      | none =>
        let iwLen := (lenMovImm64 b).toUInt32
        let buf := fastEmitMovImm64 buf uTmp1 b
        fastEmitAlu64Op buf ver .div true rd uTmp1 (trapOff - iwLen)
    | .mod =>
      let d := if ver.enablePqr then Sbpf.zext32 b else b
      match chooseUdiv64Magic d with
      | some plan => fastEmitConstUmod64 buf rd uTmp1 uTmp2 uTmp3 d plan
      | none =>
        let iwLen := (lenMovImm64 b).toUInt32
        let buf := fastEmitMovImm64 buf uTmp1 b
        fastEmitAlu64Op buf ver .mod true rd uTmp1 (trapOff - iwLen)
    | _ =>
      let iwLen := (lenMovImm64 b).toUInt32
      let buf := fastEmitMovImm64 buf uTmp1 b
      fastEmitAlu64Op buf ver op true rd uTmp1 (trapOff - iwLen)
  | .alu64Reg op dst src =>
    fastEmitAlu64Op buf ver op false (fastSbpfGpr dst) (fastSbpfGpr src) trapOff
  | .alu32Imm op dst imm =>
    let rd := fastSbpfGpr dst
    let b := fastSext32To64 imm
    match op with
    | .neg => pushWordLE buf (fastNegReg32 rd rd)
    | .mov => fastEmitMovImm64 buf rd b.toUInt32.toUInt64
    | .lsh =>
      let sh := (b.toUInt32 &&& 31).toNat
      if sh == 0 then pushWordLE buf (fastMovReg32 rd rd) else pushWordLE buf (fastLslImm32 rd rd sh)
    | .rsh =>
      let sh := (b.toUInt32 &&& 31).toNat
      pushWordLE buf (fastLsrImm32 rd rd sh.toUInt32)
    | .arsh =>
      let sh := (b.toUInt32 &&& 31).toNat
      pushWordLE buf (fastAsrImm32 rd rd sh.toUInt32)
    | .div =>
      match chooseUdiv32Magic b.toUInt32 with
      | some plan => fastEmitConstUdiv32 buf rd uTmp1 uTmp2 plan
      | none =>
        let iwLen := (lenMovImm64 b).toUInt32
        let buf := fastEmitMovImm64 buf uTmp1 b
        fastEmitAlu32Op buf ver .div true rd uTmp1 (trapOff - iwLen)
    | .mod =>
      match chooseUdiv32Magic b.toUInt32 with
      | some plan => fastEmitConstUmod32 buf rd uTmp1 uTmp2 uTmp3 b.toUInt32 plan
      | none =>
        let iwLen := (lenMovImm64 b).toUInt32
        let buf := fastEmitMovImm64 buf uTmp1 b
        fastEmitAlu32Op buf ver .mod true rd uTmp1 (trapOff - iwLen)
    | _ =>
      let iwLen := (lenMovImm64 b).toUInt32
      let buf := fastEmitMovImm64 buf uTmp1 b
      fastEmitAlu32Op buf ver op true rd uTmp1 (trapOff - iwLen)
  | .alu32Reg op dst src =>
    fastEmitAlu32Op buf ver op false (fastSbpfGpr dst) (fastSbpfGpr src) trapOff
  | .lddw dst imm =>
    fastEmitMovImm64 buf (fastSbpfGpr dst) imm
  | .endian k dst =>
    fastEmitEndian buf k (fastSbpfGpr dst)
  | _ => buf

private theorem bool_and_iff_prop {a b : Bool} {P Q : Prop} [Decidable P] [Decidable Q]
    (h : (a = true ∧ b = true) ↔ (P ∧ Q)) :
    ((a && b) = true) ↔ (P ∧ Q) := by
  rw [Bool.and_eq_true]; exact h

private theorem bool_and3_iff_prop {a b c : Bool} {P Q R : Prop}
    (h : (a = true ∧ b = true ∧ c = true) ↔ (P ∧ Q ∧ R)) :
    ((a && b && c) = true) ↔ (P ∧ Q ∧ R) := by
  rw [Bool.and_eq_true, Bool.and_eq_true, and_assoc]; exact h

theorem lenAluInsn_eq (ver : Sbpf.Version) (insn : Sbpf.Insn) (trapOff : Int) :
    lenAluInsn ver insn = (emitAluInsn ver insn trapOff).length := by
  cases insn with
  | alu64Imm op dst imm =>
    unfold lenAluInsn emitAluInsn; dsimp only
    have hb : fastSext32To64 imm = Sbpf.sext32To64 imm := by rw [sext32To64_eq_fast]
    rw [hb]
    cases op with
    | mov => exact lenMovImm64_eq _ _
    | neg => rfl
    | add =>
      dsimp only
      have h0 := i32_zero_iff imm
      have hp := i32_pos_imm12_iff imm
      have hn := i32_neg_imm12_iff imm
      have hps := i32_pos_imm12_sh1_iff imm
      have hns := i32_neg_imm12_sh1_iff imm
      by_cases hz : imm.toInt = 0
      · have hzU : (imm.toUInt32 == 0) = true := by rw [h0]; exact beq_iff_eq.mpr hz
        simp only [hz, hzU, ↓reduceIte]; rfl
      · have hzU : (imm.toUInt32 == 0) = false := by rw [h0]; exact beq_eq_false_iff_ne.mpr hz
        simp only [hz, hzU, Bool.false_eq_true, ↓reduceIte]
        by_cases c1 : 0 < imm.toUInt32 ∧ imm.toUInt32 < 4096
        · have c1' := hp.mp c1
          simp only [c1.1, c1.2, c1'.1, c1'.2, decide_true, Bool.and_self, and_self, ↓reduceIte]; rfl
        · have c1b : (decide (0 < imm.toUInt32) && decide (imm.toUInt32 < 4096)) = false := by
            by_cases a : 0 < imm.toUInt32 <;> by_cases b : imm.toUInt32 < 4096
            · exact absurd ⟨a, b⟩ c1
            all_goals simp only [a, b, decide_true, decide_false, Bool.false_and, Bool.and_false]
          have c1' : ¬ (0 < imm.toInt ∧ imm.toInt < 4096) := fun hc => c1 (hp.mpr hc)
          simp only [c1b, c1', Bool.false_eq_true, ↓reduceIte]
          by_cases c2 : 0 < (0 - imm.toUInt32) ∧ (0 - imm.toUInt32) < 4096
          · have c2' := hn.mp c2
            simp only [c2.1, c2.2, c2'.1, c2'.2, decide_true, Bool.and_self, and_self, ↓reduceIte]; rfl
          · have c2b : (decide (0 < 0 - imm.toUInt32) && decide (0 - imm.toUInt32 < 4096)) = false := by
              by_cases a : 0 < 0 - imm.toUInt32 <;> by_cases b : 0 - imm.toUInt32 < 4096
              · exact absurd ⟨a, b⟩ c2
              all_goals simp only [a, b, decide_true, decide_false, Bool.false_and, Bool.and_false]
            have c2' : ¬ (-4096 < imm.toInt ∧ imm.toInt < 0) := fun hc => c2 (hn.mpr hc)
            simp only [c2b, c2', Bool.false_eq_true, ↓reduceIte]
            by_cases c3 : 0 < imm.toUInt32 ∧ imm.toUInt32 < 0x1000000 ∧ ((imm.toUInt32 &&& 0xFFF) == 0) = true
            · have c3' := hps.mp c3
              have c3m : imm.toInt % 4096 = 0 := beq_iff_eq.mp c3'.2.2
              simp only [c3.1, c3.2.1, c3.2.2, c3'.1, c3'.2.1, c3m, decide_true, Bool.and_self, and_self, ↓reduceIte]; rfl
            · have c3b : (decide (0 < imm.toUInt32) && decide (imm.toUInt32 < 0x1000000) && ((imm.toUInt32 &&& 0xFFF) == 0)) = false := by
                by_cases a : 0 < imm.toUInt32 <;> by_cases b : imm.toUInt32 < 0x1000000 <;> by_cases c : ((imm.toUInt32 &&& 0xFFF) == 0) = true
                · exact absurd ⟨a, b, c⟩ c3
                all_goals simp only [a, b, c, decide_true, decide_false, Bool.false_and, Bool.and_false, Bool.true_and]
              have c3' : ¬ (0 < imm.toInt ∧ imm.toInt < 4096 * 4096 ∧ imm.toInt % 4096 = 0) := fun hc =>
                c3 (hps.mpr ⟨hc.1, hc.2.1, beq_iff_eq.mpr hc.2.2⟩)
              simp only [c3b, c3', Bool.false_eq_true, ↓reduceIte]
              by_cases c4 : 0 < (0 - imm.toUInt32) ∧ (0 - imm.toUInt32) < 0x1000000 ∧ (((0 - imm.toUInt32) &&& 0xFFF) == 0) = true
              · have c4' := hns.mp c4
                have c4m : (-imm.toInt) % 4096 = 0 := beq_iff_eq.mp c4'.2.2
                simp only [c4.1, c4.2.1, c4.2.2, c4'.1, c4'.2.1, c4m, decide_true, Bool.and_self, and_self, ↓reduceIte]; rfl
              · have c4b : (decide (0 < 0 - imm.toUInt32) && decide (0 - imm.toUInt32 < 0x1000000) && (((0 - imm.toUInt32) &&& 0xFFF) == 0)) = false := by
                  by_cases a : 0 < 0 - imm.toUInt32 <;> by_cases b : 0 - imm.toUInt32 < 0x1000000 <;> by_cases c : (((0 - imm.toUInt32) &&& 0xFFF) == 0) = true
                  · exact absurd ⟨a, b, c⟩ c4
                  all_goals simp only [a, b, c, decide_true, decide_false, Bool.false_and, Bool.and_false, Bool.true_and]
                have c4' : ¬ (-4096 * 4096 < imm.toInt ∧ imm.toInt < 0 ∧ (-imm.toInt) % 4096 = 0) := fun hc =>
                  c4 (hns.mpr ⟨hc.1, hc.2.1, beq_iff_eq.mpr hc.2.2⟩)
                simp only [c4b, c4', Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
                rw [lenMovImm64_eq xTmp1]
    | sub =>
      dsimp only
      cases hsw : ver.swapSubImm
      · simp only [Bool.not_false, Bool.true_and, true_and]
        have h0 := i32_zero_iff imm
        have hp := i32_pos_imm12_iff imm
        have hn := i32_neg_imm12_iff imm
        have hps := i32_pos_imm12_sh1_iff imm
        have hns := i32_neg_imm12_sh1_iff imm
        by_cases hz : imm.toInt = 0
        · have hzU : (imm.toUInt32 == 0) = true := by rw [h0]; exact beq_iff_eq.mpr hz
          simp only [hz, hzU, ↓reduceIte]; rfl
        · have hzU : (imm.toUInt32 == 0) = false := by rw [h0]; exact beq_eq_false_iff_ne.mpr hz
          simp only [hz, hzU, Bool.false_eq_true, ↓reduceIte]
          by_cases c1 : 0 < imm.toUInt32 ∧ imm.toUInt32 < 4096
          · have c1' := hp.mp c1
            simp only [c1.1, c1.2, c1'.1, c1'.2, decide_true, Bool.and_self, and_self, ↓reduceIte]; rfl
          · have c1b : (decide (0 < imm.toUInt32) && decide (imm.toUInt32 < 4096)) = false := by
              by_cases a : 0 < imm.toUInt32 <;> by_cases b : imm.toUInt32 < 4096
              · exact absurd ⟨a, b⟩ c1
              all_goals simp only [a, b, decide_true, decide_false, Bool.false_and, Bool.and_false]
            have c1' : ¬ (0 < imm.toInt ∧ imm.toInt < 4096) := fun hc => c1 (hp.mpr hc)
            simp only [c1b, c1', Bool.false_eq_true, ↓reduceIte]
            by_cases c2 : 0 < (0 - imm.toUInt32) ∧ (0 - imm.toUInt32) < 4096
            · have c2' := hn.mp c2
              simp only [c2.1, c2.2, c2'.1, c2'.2, decide_true, Bool.and_self, and_self, ↓reduceIte]; rfl
            · have c2b : (decide (0 < 0 - imm.toUInt32) && decide (0 - imm.toUInt32 < 4096)) = false := by
                by_cases a : 0 < 0 - imm.toUInt32 <;> by_cases b : 0 - imm.toUInt32 < 4096
                · exact absurd ⟨a, b⟩ c2
                all_goals simp only [a, b, decide_true, decide_false, Bool.false_and, Bool.and_false]
              have c2' : ¬ (-4096 < imm.toInt ∧ imm.toInt < 0) := fun hc => c2 (hn.mpr hc)
              simp only [c2b, c2', Bool.false_eq_true, ↓reduceIte]
              by_cases c3 : 0 < imm.toUInt32 ∧ imm.toUInt32 < 0x1000000 ∧ ((imm.toUInt32 &&& 0xFFF) == 0) = true
              · have c3' := hps.mp c3
                have c3m : imm.toInt % 4096 = 0 := beq_iff_eq.mp c3'.2.2
                simp only [c3.1, c3.2.1, c3.2.2, c3'.1, c3'.2.1, c3m, decide_true, Bool.and_self, and_self, ↓reduceIte]; rfl
              · have c3b : (decide (0 < imm.toUInt32) && decide (imm.toUInt32 < 0x1000000) && ((imm.toUInt32 &&& 0xFFF) == 0)) = false := by
                  by_cases a : 0 < imm.toUInt32 <;> by_cases b : imm.toUInt32 < 0x1000000 <;> by_cases c : ((imm.toUInt32 &&& 0xFFF) == 0) = true
                  · exact absurd ⟨a, b, c⟩ c3
                  all_goals simp only [a, b, c, decide_true, decide_false, Bool.false_and, Bool.and_false, Bool.true_and]
                have c3' : ¬ (0 < imm.toInt ∧ imm.toInt < 4096 * 4096 ∧ imm.toInt % 4096 = 0) := fun hc =>
                  c3 (hps.mpr ⟨hc.1, hc.2.1, beq_iff_eq.mpr hc.2.2⟩)
                simp only [c3b, c3', Bool.false_eq_true, ↓reduceIte]
                by_cases c4 : 0 < (0 - imm.toUInt32) ∧ (0 - imm.toUInt32) < 0x1000000 ∧ (((0 - imm.toUInt32) &&& 0xFFF) == 0) = true
                · have c4' := hns.mp c4
                  have c4m : (-imm.toInt) % 4096 = 0 := beq_iff_eq.mp c4'.2.2
                  simp only [c4.1, c4.2.1, c4.2.2, c4'.1, c4'.2.1, c4m, decide_true, Bool.and_self, and_self, ↓reduceIte]; rfl
                · have c4b : (decide (0 < 0 - imm.toUInt32) && decide (0 - imm.toUInt32 < 0x1000000) && (((0 - imm.toUInt32) &&& 0xFFF) == 0)) = false := by
                    by_cases a : 0 < 0 - imm.toUInt32 <;> by_cases b : 0 - imm.toUInt32 < 0x1000000 <;> by_cases c : (((0 - imm.toUInt32) &&& 0xFFF) == 0) = true
                    · exact absurd ⟨a, b, c⟩ c4
                    all_goals simp only [a, b, c, decide_true, decide_false, Bool.false_and, Bool.and_false, Bool.true_and]
                  have c4' : ¬ (-4096 * 4096 < imm.toInt ∧ imm.toInt < 0 ∧ (-imm.toInt) % 4096 = 0) := fun hc =>
                    c4 (hns.mpr ⟨hc.1, hc.2.1, beq_iff_eq.mpr hc.2.2⟩)
                  simp only [c4b, c4', Bool.false_eq_true, ↓reduceIte, List.length_append]
                  rw [lenMovImm64_eq xTmp1, lenAlu64Op_eq ver .sub true (sbpfGpr dst.toNat) xTmp1]
      · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, false_and, ↓reduceIte, List.length_append]
        rw [lenMovImm64_eq xTmp1, lenAlu64Op_eq ver .sub true (sbpfGpr dst.toNat) xTmp1]
    | lsh | rsh | arsh =>
      dsimp only
      by_cases hsh : (sext32To64 imm &&& 63).toNat = 0
      · simp only [hsh, beq_self_eq_true, ↓reduceIte]; rfl
      · have hshb : ((sext32To64 imm &&& 63).toNat == 0) = false := beq_eq_false_iff_ne.mpr hsh
        simp only [hsh, hshb, Bool.false_eq_true, ↓reduceIte]; rfl
    | div =>
      dsimp only
      cases chooseUdiv64Magic (if ver.enablePqr = true then zext32 (sext32To64 imm) else sext32To64 imm) with
      | some plan => exact lenConstUdiv64_eq _ _ _ plan
      | none => rw [List.length_append, lenMovImm64_eq, lenAlu64Op_eq]
    | mod =>
      dsimp only
      cases chooseUdiv64Magic (if ver.enablePqr = true then zext32 (sext32To64 imm) else sext32To64 imm) with
      | some plan => exact lenConstUmod64_eq _ _ _ _ _ plan
      | none => rw [List.length_append, lenMovImm64_eq, lenAlu64Op_eq]
    | _ =>
      dsimp only; rw [List.length_append, lenMovImm64_eq, lenAlu64Op_eq]
  | alu64Reg op dst src => exact lenAlu64Op_eq ver op false _ _ trapOff
  | alu32Imm op dst imm =>
    unfold lenAluInsn emitAluInsn; dsimp only
    have hb : fastSext32To64 imm = Sbpf.sext32To64 imm := by rw [sext32To64_eq_fast]
    rw [hb]
    cases op with
    | neg => rfl
    | mov => exact lenMovImm64_eq _ _
    | lsh => dsimp only; split <;> rfl
    | rsh => rfl
    | arsh => rfl
    | div =>
      dsimp only
      cases chooseUdiv32Magic (sext32To64 imm).toUInt32 with
      | some plan => exact lenConstUdiv32_eq _ _ _ plan
      | none => rw [List.length_append, lenMovImm64_eq, lenAlu32Op_eq]
    | mod =>
      dsimp only
      cases chooseUdiv32Magic (sext32To64 imm).toUInt32 with
      | some plan => exact lenConstUmod32_eq _ _ _ _ _ plan
      | none => rw [List.length_append, lenMovImm64_eq, lenAlu32Op_eq]
    | _ => dsimp only; rw [List.length_append, lenMovImm64_eq, lenAlu32Op_eq]
  | alu32Reg op dst src => exact lenAlu32Op_eq ver op false _ _ trapOff
  | lddw dst imm => exact lenMovImm64_eq _ _
  | endian k dst => exact lenEndian_eq k _
  | _ => rfl

/-- Universal exact byte-equivalence of `fastEmitAluInsn` against `Arm64.emitAluInsn`! -/
theorem fastEmitAluInsn_eq (buf : ByteArray) (ver : Sbpf.Version) (insn : Sbpf.Insn) (trapOff : Int) :
    fastEmitAluInsn buf ver insn (Int32.ofInt trapOff).toUInt32 =
      appendWordsLE buf (emitAluInsn ver insn trapOff) := by
  have hb : ∀ imm : Int32, fastSext32To64 imm = Sbpf.sext32To64 imm := fun imm => by
    rw [sext32To64_eq_fast]
  cases insn with
  | alu64Imm op dst imm =>
    unfold fastEmitAluInsn emitAluInsn; dsimp only
    rw [hb imm]
    cases op with
    | mov =>
      rw [fastEmitMovImm64_eq, fastSbpfGpr_eq]
    | neg =>
      exact pushWordLE_eq_appendWordsLE_singleton _ _ _
        (by dsimp only [encodeNegReg64]; rw [fastSubReg64_toBitVec, fastSbpfGpr_eq, bv_u5_31, bv_u2_0, bv_u6_0])
    | add =>
      dsimp only
      have h0 := i32_zero_iff imm
      have hp := i32_pos_imm12_iff imm
      have hn := i32_neg_imm12_iff imm
      have hps := i32_pos_imm12_sh1_iff imm
      have hns := i32_neg_imm12_sh1_iff imm
      by_cases hz : imm.toInt = 0
      · have hzU : (imm.toUInt32 == 0) = true := by rw [h0]; exact beq_iff_eq.mpr hz
        simp only [hz, hzU, ↓reduceIte]; rfl
      · have hzU : (imm.toUInt32 == 0) = false := by rw [h0]; exact beq_eq_false_iff_ne.mpr hz
        simp only [hz, hzU, Bool.false_eq_true, ↓reduceIte]
        by_cases c1 : 0 < imm.toUInt32 ∧ imm.toUInt32 < 4096
        · have c1' := hp.mp c1
          simp only [c1.1, c1.2, c1'.1, c1'.2, decide_true, Bool.and_self, and_self, ↓reduceIte]
          apply pushWordLE_eq_appendWordsLE_singleton
          rw [fastAddImm64_toBitVec, fastSbpfGpr_eq, i32_imm12_toNat imm c1.2, bv_u1_0]
        · have c1b : (decide (0 < imm.toUInt32) && decide (imm.toUInt32 < 4096)) = false := by
            by_cases a : 0 < imm.toUInt32 <;> by_cases b : imm.toUInt32 < 4096
            · exact absurd ⟨a, b⟩ c1
            all_goals simp only [a, b, decide_true, decide_false, Bool.false_and, Bool.and_false]
          have c1' : ¬ (0 < imm.toInt ∧ imm.toInt < 4096) := fun hc => c1 (hp.mpr hc)
          simp only [c1b, c1', Bool.false_eq_true, ↓reduceIte]
          by_cases c2 : 0 < (0 - imm.toUInt32) ∧ (0 - imm.toUInt32) < 4096
          · have c2' := hn.mp c2
            simp only [c2.1, c2.2, c2'.1, c2'.2, decide_true, Bool.and_self, and_self, ↓reduceIte]
            apply pushWordLE_eq_appendWordsLE_singleton
            rw [fastSubImm64_toBitVec, fastSbpfGpr_eq, i32_neg_imm12_toNat imm c2, bv_u1_0]
          · have c2b : (decide (0 < 0 - imm.toUInt32) && decide (0 - imm.toUInt32 < 4096)) = false := by
              by_cases a : 0 < 0 - imm.toUInt32 <;> by_cases b : 0 - imm.toUInt32 < 4096
              · exact absurd ⟨a, b⟩ c2
              all_goals simp only [a, b, decide_true, decide_false, Bool.false_and, Bool.and_false]
            have c2' : ¬ (-4096 < imm.toInt ∧ imm.toInt < 0) := fun hc => c2 (hn.mpr hc)
            simp only [c2b, c2', Bool.false_eq_true, ↓reduceIte]
            by_cases c3 : 0 < imm.toUInt32 ∧ imm.toUInt32 < 0x1000000 ∧ ((imm.toUInt32 &&& 0xFFF) == 0) = true
            · have c3' := hps.mp c3
              have c3m : imm.toInt % 4096 = 0 := beq_iff_eq.mp c3'.2.2
              simp only [c3.1, c3.2.1, c3.2.2, c3'.1, c3'.2.1, c3m, decide_true, Bool.and_self, and_self, ↓reduceIte]
              apply pushWordLE_eq_appendWordsLE_singleton
              rw [fastAddImm64_toBitVec, fastSbpfGpr_eq, i32_pos_imm12_sh1_toNat imm c3, bv_u1_1]
            · have c3b : (decide (0 < imm.toUInt32) && decide (imm.toUInt32 < 0x1000000) && ((imm.toUInt32 &&& 0xFFF) == 0)) = false := by
                by_cases a : 0 < imm.toUInt32 <;> by_cases b : imm.toUInt32 < 0x1000000 <;> by_cases c : ((imm.toUInt32 &&& 0xFFF) == 0) = true
                · exact absurd ⟨a, b, c⟩ c3
                all_goals simp only [a, b, c, decide_true, decide_false, Bool.false_and, Bool.and_false, Bool.true_and]
              have c3' : ¬ (0 < imm.toInt ∧ imm.toInt < 4096 * 4096 ∧ imm.toInt % 4096 = 0) := fun hc =>
                c3 (hps.mpr ⟨hc.1, hc.2.1, beq_iff_eq.mpr hc.2.2⟩)
              simp only [c3b, c3', Bool.false_eq_true, ↓reduceIte]
              by_cases c4 : 0 < (0 - imm.toUInt32) ∧ (0 - imm.toUInt32) < 0x1000000 ∧ (((0 - imm.toUInt32) &&& 0xFFF) == 0) = true
              · have c4' := hns.mp c4
                have c4m : (-imm.toInt) % 4096 = 0 := beq_iff_eq.mp c4'.2.2
                simp only [c4.1, c4.2.1, c4.2.2, c4'.1, c4'.2.1, c4m, decide_true, Bool.and_self, and_self, ↓reduceIte]
                apply pushWordLE_eq_appendWordsLE_singleton
                rw [fastSubImm64_toBitVec, fastSbpfGpr_eq, i32_neg_imm12_sh1_toNat imm c4, bv_u1_1]
              · have c4b : (decide (0 < 0 - imm.toUInt32) && decide (0 - imm.toUInt32 < 0x1000000) && (((0 - imm.toUInt32) &&& 0xFFF) == 0)) = false := by
                  by_cases a : 0 < 0 - imm.toUInt32 <;> by_cases b : 0 - imm.toUInt32 < 0x1000000 <;> by_cases c : (((0 - imm.toUInt32) &&& 0xFFF) == 0) = true
                  · exact absurd ⟨a, b, c⟩ c4
                  all_goals simp only [a, b, c, decide_true, decide_false, Bool.false_and, Bool.and_false, Bool.true_and]
                have c4' : ¬ (-4096 * 4096 < imm.toInt ∧ imm.toInt < 0 ∧ (-imm.toInt) % 4096 = 0) := fun hc =>
                  c4 (hns.mpr ⟨hc.1, hc.2.1, beq_iff_eq.mpr hc.2.2⟩)
                simp only [c4b, c4', Bool.false_eq_true, ↓reduceIte, appendWordsLE_append]
                rw [fastEmitMovImm64_eq, bv_uTmp1]
                exact pushWordLE_eq_appendWordsLE_singleton _ _ _
                  (by rw [fastAddReg64_toBitVec, fastSbpfGpr_eq, bv_uTmp1, bv_u2_0, bv_u6_0])
    | sub =>
      dsimp only
      cases hsw : ver.swapSubImm
      · simp only [Bool.not_false, Bool.true_and, true_and]
        have h0 := i32_zero_iff imm
        have hp := i32_pos_imm12_iff imm
        have hn := i32_neg_imm12_iff imm
        have hps := i32_pos_imm12_sh1_iff imm
        have hns := i32_neg_imm12_sh1_iff imm
        by_cases hz : imm.toInt = 0
        · have hzU : (imm.toUInt32 == 0) = true := by rw [h0]; exact beq_iff_eq.mpr hz
          simp only [hz, hzU, ↓reduceIte]; rfl
        · have hzU : (imm.toUInt32 == 0) = false := by rw [h0]; exact beq_eq_false_iff_ne.mpr hz
          simp only [hz, hzU, Bool.false_eq_true, ↓reduceIte]
          by_cases c1 : 0 < imm.toUInt32 ∧ imm.toUInt32 < 4096
          · have c1' := hp.mp c1
            simp only [c1.1, c1.2, c1'.1, c1'.2, decide_true, Bool.and_self, and_self, ↓reduceIte]
            apply pushWordLE_eq_appendWordsLE_singleton
            rw [fastSubImm64_toBitVec, fastSbpfGpr_eq, i32_imm12_toNat imm c1.2, bv_u1_0]
          · have c1b : (decide (0 < imm.toUInt32) && decide (imm.toUInt32 < 4096)) = false := by
              by_cases a : 0 < imm.toUInt32 <;> by_cases b : imm.toUInt32 < 4096
              · exact absurd ⟨a, b⟩ c1
              all_goals simp only [a, b, decide_true, decide_false, Bool.false_and, Bool.and_false]
            have c1' : ¬ (0 < imm.toInt ∧ imm.toInt < 4096) := fun hc => c1 (hp.mpr hc)
            simp only [c1b, c1', Bool.false_eq_true, ↓reduceIte]
            by_cases c2 : 0 < (0 - imm.toUInt32) ∧ (0 - imm.toUInt32) < 4096
            · have c2' := hn.mp c2
              simp only [c2.1, c2.2, c2'.1, c2'.2, decide_true, Bool.and_self, and_self, ↓reduceIte]
              apply pushWordLE_eq_appendWordsLE_singleton
              rw [fastAddImm64_toBitVec, fastSbpfGpr_eq, i32_neg_imm12_toNat imm c2, bv_u1_0]
            · have c2b : (decide (0 < 0 - imm.toUInt32) && decide (0 - imm.toUInt32 < 4096)) = false := by
                by_cases a : 0 < 0 - imm.toUInt32 <;> by_cases b : 0 - imm.toUInt32 < 4096
                · exact absurd ⟨a, b⟩ c2
                all_goals simp only [a, b, decide_true, decide_false, Bool.false_and, Bool.and_false]
              have c2' : ¬ (-4096 < imm.toInt ∧ imm.toInt < 0) := fun hc => c2 (hn.mpr hc)
              simp only [c2b, c2', Bool.false_eq_true, ↓reduceIte]
              by_cases c3 : 0 < imm.toUInt32 ∧ imm.toUInt32 < 0x1000000 ∧ ((imm.toUInt32 &&& 0xFFF) == 0) = true
              · have c3' := hps.mp c3
                have c3m : imm.toInt % 4096 = 0 := beq_iff_eq.mp c3'.2.2
                simp only [c3.1, c3.2.1, c3.2.2, c3'.1, c3'.2.1, c3m, decide_true, Bool.and_self, and_self, ↓reduceIte]
                apply pushWordLE_eq_appendWordsLE_singleton
                rw [fastSubImm64_toBitVec, fastSbpfGpr_eq, i32_pos_imm12_sh1_toNat imm c3, bv_u1_1]
              · have c3b : (decide (0 < imm.toUInt32) && decide (imm.toUInt32 < 0x1000000) && ((imm.toUInt32 &&& 0xFFF) == 0)) = false := by
                  by_cases a : 0 < imm.toUInt32 <;> by_cases b : imm.toUInt32 < 0x1000000 <;> by_cases c : ((imm.toUInt32 &&& 0xFFF) == 0) = true
                  · exact absurd ⟨a, b, c⟩ c3
                  all_goals simp only [a, b, c, decide_true, decide_false, Bool.false_and, Bool.and_false, Bool.true_and]
                have c3' : ¬ (0 < imm.toInt ∧ imm.toInt < 4096 * 4096 ∧ imm.toInt % 4096 = 0) := fun hc =>
                  c3 (hps.mpr ⟨hc.1, hc.2.1, beq_iff_eq.mpr hc.2.2⟩)
                simp only [c3b, c3', Bool.false_eq_true, ↓reduceIte]
                by_cases c4 : 0 < (0 - imm.toUInt32) ∧ (0 - imm.toUInt32) < 0x1000000 ∧ (((0 - imm.toUInt32) &&& 0xFFF) == 0) = true
                · have c4' := hns.mp c4
                  have c4m : (-imm.toInt) % 4096 = 0 := beq_iff_eq.mp c4'.2.2
                  simp only [c4.1, c4.2.1, c4.2.2, c4'.1, c4'.2.1, c4m, decide_true, Bool.and_self, and_self, ↓reduceIte]
                  apply pushWordLE_eq_appendWordsLE_singleton
                  rw [fastAddImm64_toBitVec, fastSbpfGpr_eq, i32_neg_imm12_sh1_toNat imm c4, bv_u1_1]
                · have c4b : (decide (0 < 0 - imm.toUInt32) && decide (0 - imm.toUInt32 < 0x1000000) && (((0 - imm.toUInt32) &&& 0xFFF) == 0)) = false := by
                    by_cases a : 0 < 0 - imm.toUInt32 <;> by_cases b : 0 - imm.toUInt32 < 0x1000000 <;> by_cases c : (((0 - imm.toUInt32) &&& 0xFFF) == 0) = true
                    · exact absurd ⟨a, b, c⟩ c4
                    all_goals simp only [a, b, c, decide_true, decide_false, Bool.false_and, Bool.and_false, Bool.true_and]
                  have c4' : ¬ (-4096 * 4096 < imm.toInt ∧ imm.toInt < 0 ∧ (-imm.toInt) % 4096 = 0) := fun hc =>
                    c4 (hns.mpr ⟨hc.1, hc.2.1, beq_iff_eq.mpr hc.2.2⟩)
                  simp only [c4b, c4', Bool.false_eq_true, ↓reduceIte, appendWordsLE_append]
                  rw [lenMovImm64_eq xTmp1, i32_sub_nat_toUInt32, fastEmitMovImm64_eq, fastEmitAlu64Op_eq,
                      fastSbpfGpr_eq, bv_uTmp1]
      · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, false_and, ↓reduceIte, appendWordsLE_append]
        rw [lenMovImm64_eq xTmp1, i32_sub_nat_toUInt32, fastEmitMovImm64_eq, fastEmitAlu64Op_eq,
            fastSbpfGpr_eq, bv_uTmp1]
    | lsh =>
      dsimp only
      by_cases hsh : (sext32To64 imm &&& 63).toNat = 0
      · simp only [hsh, beq_self_eq_true, ↓reduceIte]; rfl
      · have hshb : ((sext32To64 imm &&& 63).toNat == 0) = false := beq_eq_false_iff_ne.mpr hsh
        simp only [hsh, hshb, Bool.false_eq_true, ↓reduceIte]
        exact pushWordLE_eq_appendWordsLE_singleton _ _ _
          (by rw [fastLslImm64_toBitVec, fastSbpfGpr_eq])
    | rsh =>
      dsimp only
      by_cases hsh : (sext32To64 imm &&& 63).toNat = 0
      · simp only [hsh, beq_self_eq_true, ↓reduceIte]; rfl
      · have hshb : ((sext32To64 imm &&& 63).toNat == 0) = false := beq_eq_false_iff_ne.mpr hsh
        simp only [hsh, hshb, Bool.false_eq_true, ↓reduceIte]
        exact pushWordLE_eq_appendWordsLE_singleton _ _ _
          (by rw [fastLsrImm64_toBitVec, fastSbpfGpr_eq, bv_ofNat_u32_ofNat_eq (by decide)])
    | arsh =>
      dsimp only
      by_cases hsh : (sext32To64 imm &&& 63).toNat = 0
      · simp only [hsh, beq_self_eq_true, ↓reduceIte]; rfl
      · have hshb : ((sext32To64 imm &&& 63).toNat == 0) = false := beq_eq_false_iff_ne.mpr hsh
        simp only [hsh, hshb, Bool.false_eq_true, ↓reduceIte]
        exact pushWordLE_eq_appendWordsLE_singleton _ _ _
          (by rw [fastAsrImm64_toBitVec, fastSbpfGpr_eq, bv_ofNat_u32_ofNat_eq (by decide)])
    | div =>
      dsimp only
      cases chooseUdiv64Magic (if ver.enablePqr = true then zext32 (sext32To64 imm) else sext32To64 imm) with
      | some plan =>
        dsimp only
        rw [fastEmitConstUdiv64_eq, fastSbpfGpr_eq, bv_uTmp1, bv_uTmp2]
      | none =>
        dsimp only
        rw [appendWordsLE_append, lenMovImm64_eq xTmp1, i32_sub_nat_toUInt32,
            fastEmitMovImm64_eq, fastEmitAlu64Op_eq, fastSbpfGpr_eq, bv_uTmp1]
    | mod =>
      dsimp only
      cases chooseUdiv64Magic (if ver.enablePqr = true then zext32 (sext32To64 imm) else sext32To64 imm) with
      | some plan =>
        dsimp only
        rw [fastEmitConstUmod64_eq, fastSbpfGpr_eq, bv_uTmp1, bv_uTmp2, bv_uTmp3]
      | none =>
        dsimp only
        rw [appendWordsLE_append, lenMovImm64_eq xTmp1, i32_sub_nat_toUInt32,
            fastEmitMovImm64_eq, fastEmitAlu64Op_eq, fastSbpfGpr_eq, bv_uTmp1]
    | _ =>
      dsimp only
      rw [appendWordsLE_append, lenMovImm64_eq xTmp1, i32_sub_nat_toUInt32,
          fastEmitMovImm64_eq, fastEmitAlu64Op_eq, fastSbpfGpr_eq, bv_uTmp1]
  | alu64Reg op dst src =>
    unfold fastEmitAluInsn emitAluInsn; dsimp only
    rw [fastEmitAlu64Op_eq, fastSbpfGpr_eq, fastSbpfGpr_eq]
  | alu32Imm op dst imm =>
    unfold fastEmitAluInsn emitAluInsn; dsimp only
    rw [hb imm]
    cases op with
    | neg =>
      exact pushWordLE_eq_appendWordsLE_singleton _ _ _
        (by dsimp only [encodeNegReg32]; rw [fastSubReg32_toBitVec, fastSbpfGpr_eq, bv_u5_31, bv_u2_0, bv_u6_0])
    | mov =>
      rw [fastEmitMovImm64_eq, fastSbpfGpr_eq]
    | lsh =>
      dsimp only
      by_cases hsh : ((sext32To64 imm).toUInt32 &&& 31).toNat = 0
      · simp only [hsh, beq_self_eq_true, ↓reduceIte]
        exact pushWordLE_eq_appendWordsLE_singleton _ _ _
          (by dsimp only [encodeMovReg32]; rw [fastOrrReg32_toBitVec, fastSbpfGpr_eq, bv_u5_31, bv_u2_0, bv_u6_0])
      · have hshb : (((sext32To64 imm).toUInt32 &&& 31).toNat == 0) = false := beq_eq_false_iff_ne.mpr hsh
        simp only [hsh, hshb, Bool.false_eq_true, ↓reduceIte]
        exact pushWordLE_eq_appendWordsLE_singleton _ _ _
          (by rw [fastLslImm32_toBitVec, fastSbpfGpr_eq])
    | rsh =>
      exact pushWordLE_eq_appendWordsLE_singleton _ _ _
        (by rw [fastLsrImm32_toBitVec, fastSbpfGpr_eq, bv_ofNat_u32_ofNat_eq (by decide)])
    | arsh =>
      exact pushWordLE_eq_appendWordsLE_singleton _ _ _
        (by rw [fastAsrImm32_toBitVec, fastSbpfGpr_eq, bv_ofNat_u32_ofNat_eq (by decide)])
    | div =>
      dsimp only
      cases chooseUdiv32Magic (sext32To64 imm).toUInt32 with
      | some plan =>
        dsimp only
        rw [fastEmitConstUdiv32_eq, fastSbpfGpr_eq, bv_uTmp1, bv_uTmp2]
      | none =>
        dsimp only
        rw [appendWordsLE_append, lenMovImm64_eq xTmp1, i32_sub_nat_toUInt32,
            fastEmitMovImm64_eq, fastEmitAlu32Op_eq, fastSbpfGpr_eq, bv_uTmp1]
    | mod =>
      dsimp only
      cases chooseUdiv32Magic (sext32To64 imm).toUInt32 with
      | some plan =>
        dsimp only
        rw [fastEmitConstUmod32_eq, fastSbpfGpr_eq, bv_uTmp1, bv_uTmp2, bv_uTmp3]
      | none =>
        dsimp only
        rw [appendWordsLE_append, lenMovImm64_eq xTmp1, i32_sub_nat_toUInt32,
            fastEmitMovImm64_eq, fastEmitAlu32Op_eq, fastSbpfGpr_eq, bv_uTmp1]
    | _ =>
      dsimp only
      rw [appendWordsLE_append, lenMovImm64_eq xTmp1, i32_sub_nat_toUInt32,
          fastEmitMovImm64_eq, fastEmitAlu32Op_eq, fastSbpfGpr_eq, bv_uTmp1]
  | alu32Reg op dst src =>
    unfold fastEmitAluInsn emitAluInsn; dsimp only
    rw [fastEmitAlu32Op_eq, fastSbpfGpr_eq, fastSbpfGpr_eq]
  | lddw dst imm =>
    unfold fastEmitAluInsn emitAluInsn; dsimp only
    rw [fastEmitMovImm64_eq, fastSbpfGpr_eq]
  | endian k dst =>
    unfold fastEmitAluInsn emitAluInsn; dsimp only
    rw [fastEmitEndian_eq, fastSbpfGpr_eq]
  | _ => rfl

/-- Zero-allocation single-buffer ALU block emitter matching `Arm64.compileAluBlockWords`. -/
def fastCompileAluBlock (buf : ByteArray) (ver : Sbpf.Version) :
    List Sbpf.Insn → UInt32 → ByteArray
  | [], _ => buf
  | insn :: rest, trapOff =>
    let wLen := (lenAluInsn ver insn).toUInt32
    let buf' := fastEmitAluInsn buf ver insn trapOff
    fastCompileAluBlock buf' ver rest (trapOff - wLen)

/-- Universal exact byte-equivalence of `fastCompileAluBlock` against `compileAluBlockWords`! -/
theorem fastCompileAluBlock_eq (buf : ByteArray) (ver : Sbpf.Version)
    (blk : List Sbpf.Insn) (trapOff : Int) :
    fastCompileAluBlock buf ver blk (Int32.ofInt trapOff).toUInt32 =
      appendWordsLE buf (compileAluBlockWords ver blk trapOff) := by
  induction blk generalizing buf trapOff with
  | nil => rfl
  | cons insn rest ih =>
    unfold fastCompileAluBlock compileAluBlockWords; dsimp only
    rw [appendWordsLE_append, lenAluInsn_eq ver insn trapOff, i32_sub_nat_toUInt32,
        fastEmitAluInsn_eq, ih]

/-! ### 4.3 Memory Translation, Host Load/Store, Window Check, Prologue & Epilogues -/

@[inline] def lenAddrOffsetI16 (off : Int16) : Nat :=
  let u := off.toUInt16
  if u == 0 then 1
  else if 0 < u && u < 4096 then 1
  else
    let neg := 0 - u
    if 0 < neg && neg < 4096 then 1
    else lenMovImm64 off.toInt64.toUInt64 + 1

@[inline] def fastEmitAddrOffsetI16 (buf : ByteArray) (baseReg : UInt32) (off : Int16) : ByteArray :=
  let u := off.toUInt16
  if u == 0 then
    pushWordLE buf (fastMovReg64 uTmp1 baseReg)
  else if 0 < u && u < 4096 then
    pushWordLE buf (fastAddImm64 uTmp1 baseReg u.toUInt32 0)
  else
    let neg := 0 - u
    if 0 < neg && neg < 4096 then
      pushWordLE buf (fastSubImm64 uTmp1 baseReg neg.toUInt32 0)
    else
      let buf := fastEmitMovImm64 buf uTmp1 off.toInt64.toUInt64
      pushWordLE buf (fastAddReg64 uTmp1 baseReg uTmp1)

@[inline] def lenMemTranslate (isWrite : Bool) (off : Int16) : Nat :=
  lenAddrOffsetI16 off + (if isWrite then 3 else 4) * 11 + 1

@[inline] private def fastEmitMemRegCheck (buf : ByteArray)
    (baseLoadW ptrOff lenOff wBytes doneRel : UInt32) : ByteArray :=
  buf
    |>.pushWordLE baseLoadW
    |>.pushWordLE (fastSubsReg64 uTmp2 uTmp1 uTmp3)
    |>.pushWordLE (fastBcond FastCond.lo 9)
    |>.pushWordLE (fastLdr64 uTmp3 uCtx lenOff)
    |>.pushWordLE (fastSubsImm64 uTmp3 uTmp3 wBytes 0)
    |>.pushWordLE (fastBcond FastCond.lo 6)
    |>.pushWordLE (fastCmpReg64 uTmp2 uTmp3)
    |>.pushWordLE (fastBcond FastCond.hi 4)
    |>.pushWordLE (fastLdr64 uTmp3 uCtx ptrOff)
    |>.pushWordLE (fastAddReg64 uTmp1 uTmp3 uTmp2)
    |>.pushWordLE (fastB doneRel)

def fastEmitMemTranslate (buf : ByteArray) (ver : Sbpf.Version)
    (w : Sbpf.MemWidth) (isWrite : Bool) (baseReg : UInt32) (off : Int16)
    (trapOff : UInt32) : ByteArray :=
  let addrLen := lenAddrOffsetI16 off
  let buf := fastEmitAddrOffsetI16 buf baseReg off
  let wBytes : UInt32 := w.bytes.toUInt32
  if isWrite then
    -- 3 store-view regions: stack (hi=2, 25, 26), input (hi=4, 29, 30), heap (hi=3, 27, 28); totalRegWords = 34
    let buf := fastEmitMemRegCheck buf (fastMovz64 uTmp3 2 2) 25 26 wBytes 24
    let buf := fastEmitMemRegCheck buf (fastMovz64 uTmp3 4 2) 29 30 wBytes 13
    let buf := fastEmitMemRegCheck buf (fastMovz64 uTmp3 3 2) 27 28 wBytes 2
    pushWordLE buf (fastB (trapOff - (addrLen + 33).toUInt32))
  else
    -- 4 regions: stack, input, heap, rodata; totalRegWords = 45
    let roBaseW : UInt32 :=
      if ver.lowerRodataVaddr then fastMovz64 uTmp3 0 2 else fastLdr64 uTmp3 uCtx 21
    let buf := fastEmitMemRegCheck buf (fastMovz64 uTmp3 2 2) 15 16 wBytes 35
    let buf := fastEmitMemRegCheck buf (fastMovz64 uTmp3 4 2) 19 20 wBytes 24
    let buf := fastEmitMemRegCheck buf (fastMovz64 uTmp3 3 2) 17 18 wBytes 13
    let buf := fastEmitMemRegCheck buf roBaseW 13 14 wBytes 2
    pushWordLE buf (fastB (trapOff - (addrLen + 44).toUInt32))

private theorem i16_zero_iff (off : Int16) :
    (off.toUInt16 == 0) = (off.toInt == 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  have hbv : off.toInt = off.toBitVec.toInt := rfl
  have hu : off.toUInt16.toNat = off.toBitVec.toNat := rfl
  have hlt : off.toBitVec.toNat < 2 ^ 16 := off.toBitVec.isLt
  rw [hbv, BitVec.toInt_eq_toNat_cond]
  constructor
  · intro h
    have h0 : off.toBitVec.toNat = 0 := by rw [← hu, h]; rfl
    simp [h0]
  · intro h
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change off.toBitVec.toNat = 0
    split at h <;> omega

private theorem fastEmitAddrOffsetI16_eq_aux (buf : ByteArray) (baseReg : UInt32) (off : Int16) :
    let addrWords : List (BitVec 32) :=
      if off.toInt == 0 then [encodeMovReg64 xTmp1 (BitVec.ofNat 5 baseReg.toNat)]
      else if 0 < off.toInt && off.toInt < 4096 then
        [encodeAddImm64 xTmp1 (BitVec.ofNat 5 baseReg.toNat) (BitVec.ofNat 12 off.toInt.toNat) 0#1]
      else if -4096 < off.toInt && off.toInt < 0 then
        [encodeSubImm64 xTmp1 (BitVec.ofNat 5 baseReg.toNat) (BitVec.ofNat 12 (-off.toInt).toNat) 0#1]
      else
        emitMovImm64 xTmp1 (sextInt64 off.toInt) ++ [encodeAddReg64 xTmp1 (BitVec.ofNat 5 baseReg.toNat) xTmp1]
    fastEmitAddrOffsetI16 buf baseReg off = appendWordsLE buf addrWords ∧
    lenAddrOffsetI16 off = addrWords.length := by
  unfold fastEmitAddrOffsetI16 lenAddrOffsetI16
  have hz := i16_zero_iff off
  have hpos := i16_pos_imm12_iff off
  have hneg := i16_neg_imm12_iff off
  by_cases h0 : (off.toUInt16 == 0) = true
  · have h0' : (off.toInt == 0) = true := by rw [← hz, h0]
    simp only [h0, h0', ↓reduceIte]
    exact ⟨pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastOrrReg64_toBitVec uTmp1 31 baseReg 0 0), rfl⟩
  · have h0f : (off.toUInt16 == 0) = false := Bool.eq_false_iff.mpr h0
    have h0' : (off.toInt == 0) = false := by rw [← hz, h0f]
    simp only [h0f, h0', Bool.false_eq_true, ↓reduceIte]
    by_cases hp : 0 < off.toUInt16 ∧ off.toUInt16 < 4096
    · have hp' := hpos.mp hp
      simp only [hp.1, hp.2, hp'.1, hp'.2, decide_true, Bool.and_self, ↓reduceIte]
      refine ⟨pushWordLE_eq_appendWordsLE_singleton _ _ _ ?_, rfl⟩
      rw [fastAddImm64_toBitVec, i16_pos_imm12_toNat off hp, UInt16.toNat_toUInt32]; rfl
    · have hpb : (decide (0 < off.toUInt16) && decide (off.toUInt16 < 4096)) = false := by
        by_cases a : 0 < off.toUInt16 <;> by_cases b : off.toUInt16 < 4096 <;> simp_all
      have hpb' : (decide (0 < off.toInt) && decide (off.toInt < 4096)) = false := by
        by_cases a : 0 < off.toInt <;> by_cases b : off.toInt < 4096
        · exact absurd (hpos.mpr ⟨a, b⟩) hp
        · simp [b]
        · simp [a]
        · simp [a]
      simp only [hpb, hpb', Bool.false_eq_true, ↓reduceIte]
      by_cases hn : 0 < (0 - off.toUInt16) ∧ (0 - off.toUInt16) < 4096
      · have hn' := hneg.mp hn
        simp only [hn.1, hn.2, hn'.1, hn'.2, decide_true, Bool.and_self, ↓reduceIte]
        refine ⟨pushWordLE_eq_appendWordsLE_singleton _ _ _ ?_, rfl⟩
        rw [fastSubImm64_toBitVec, i16_neg_imm12_toNat off hn, UInt16.toNat_toUInt32]; rfl
      · have hnb : (decide (0 < 0 - off.toUInt16) && decide (0 - off.toUInt16 < 4096)) = false := by
          by_cases a : 0 < 0 - off.toUInt16 <;> by_cases b : 0 - off.toUInt16 < 4096
          · exact absurd ⟨a, b⟩ hn
          all_goals simp only [a, b, decide_true, decide_false, Bool.false_and, Bool.and_false]
        have hnb' : (decide (-4096 < off.toInt) && decide (off.toInt < 0)) = false := by
          by_cases a : -4096 < off.toInt <;> by_cases b : off.toInt < 0
          · exact absurd (hneg.mpr ⟨a, b⟩) hn
          · simp [b]
          · simp [a]
          · simp [a]
        simp only [hnb, hnb', Bool.false_eq_true, ↓reduceIte, appendWordsLE_append, List.length_append,
          List.length_cons, List.length_nil]
        rw [fastSext16To64_eq]
        refine ⟨?_, by rw [lenMovImm64_eq xTmp1]⟩
        rw [fastEmitMovImm64_eq]
        exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastAddReg64_toBitVec uTmp1 baseReg uTmp1 0 0)

theorem lenMemTranslate_eq (ver : Sbpf.Version) (w : Sbpf.MemWidth) (isWrite : Bool)
    (baseReg : BitVec 5) (off : Int16) (trapOff : Int) :
    lenMemTranslate isWrite off = (emitMemTranslate ver w isWrite baseReg off trapOff).length := by
  have hbase : BitVec.ofNat 5 baseReg.toNat.toUInt32.toNat = baseReg := bv_ofNat_u32_ofNat_toNat (by decide) baseReg
  have ha := (fastEmitAddrOffsetI16_eq_aux ByteArray.empty baseReg.toNat.toUInt32 off).2
  rw [hbase] at ha
  unfold lenMemTranslate emitMemTranslate
  cases isWrite <;> cases ver <;>
    simp [emitMemTranslate.emitRegs, ha]

theorem fastEmitMemTranslate_eq (buf : ByteArray) (ver : Sbpf.Version)
    (w : Sbpf.MemWidth) (isWrite : Bool) (baseReg : UInt32) (off : Int16) (trapOff : Int) :
    fastEmitMemTranslate buf ver w isWrite baseReg off (Int32.ofInt trapOff).toUInt32 =
      appendWordsLE buf
        (emitMemTranslate ver w isWrite (BitVec.ofNat 5 baseReg.toNat) off trapOff) := by
  have ha := fastEmitAddrOffsetI16_eq_aux buf baseReg off
  have hw : BitVec.ofNat 12 w.bytes.toUInt32.toNat = BitVec.ofNat 12 w.bytes.toNat := by
    cases w <;> rfl
  have hchk : ∀ b (baseLoadW : UInt32) (baseLoadBv : BitVec 32) (ptrOff lenOff doneRel : UInt32) (doneInt : Int),
      BitVec.ofNat 32 baseLoadW.toNat = baseLoadBv →
      BitVec.ofNat 26 doneRel.toNat = BitVec.ofInt 26 doneInt →
      fastEmitMemRegCheck b baseLoadW ptrOff lenOff w.bytes.toUInt32 doneRel =
      appendWordsLE b [
        baseLoadBv,
        encodeSubsReg64 xTmp2 xTmp1 xTmp3,
        encodeBcond Cond.lo (BitVec.ofInt 19 9),
        encodeLdr64 xTmp3 xCtx (BitVec.ofNat 12 lenOff.toNat),
        encodeSubsImm64 xTmp3 xTmp3 (BitVec.ofNat 12 w.bytes.toNat) 0#1,
        encodeBcond Cond.lo (BitVec.ofInt 19 6),
        encodeCmpReg64 xTmp2 xTmp3,
        encodeBcond Cond.hi (BitVec.ofInt 19 4),
        encodeLdr64 xTmp3 xCtx (BitVec.ofNat 12 ptrOff.toNat),
        encodeAddReg64 xTmp1 xTmp3 xTmp2,
        encodeB (BitVec.ofInt 26 doneInt)
      ] := by
    intro b baseLoadW baseLoadBv ptrOff lenOff doneRel doneInt hbase hdone
    unfold fastEmitMemRegCheck
    simp only [appendWordsLE_cons, appendWordsLE_nil]
    apply pushWordLE_congr _ (by rw [fastB_toBitVec, hdone])
    apply pushWordLE_congr _ (by rw [fastAddReg64_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastLdr64_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastBcond_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastSubsReg64_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastBcond_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastSubsImm64_toBitVec, hw]; rfl)
    apply pushWordLE_congr _ (by rw [fastLdr64_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastBcond_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastSubsReg64_toBitVec]; rfl)
    exact pushWordLE_congr rfl hbase
  unfold fastEmitMemTranslate emitMemTranslate
  cases isWrite with
  | true =>
    simp only [↓reduceIte, emitMemTranslate.emitRegs, List.length_cons, List.length_nil,
      show (25#12 == 13#12) = false from rfl, show (29#12 == 13#12) = false from rfl,
      show (27#12 == 13#12) = false from rfl, Bool.false_and, Bool.false_eq_true,
      appendWordsLE_append, appendWordsLE_nil]
    rw [ha.1, ha.2]
    rw [hchk _ _ (encodeMovz64 xTmp3 2#16 2#2) 25 26 24 (((0 + 1 + 1 + 1) * 11 + 1 : Nat) - ((0 * 11 + 10 : Nat) : Int))
          (by rw [fastMovz64_toBitVec, bv_uTmp3, bv_u16_2, bv_u2_2]) (by decide),
        hchk _ _ (encodeMovz64 xTmp3 4#16 2#2) 29 30 13 (((0 + 1 + 1 + 1) * 11 + 1 : Nat) - (((0 + 1) * 11 + 10 : Nat) : Int))
          (by rw [fastMovz64_toBitVec, bv_uTmp3, bv_u16_4, bv_u2_2]) (by decide),
        hchk _ _ (encodeMovz64 xTmp3 3#16 2#2) 27 28 2 (((0 + 1 + 1 + 1) * 11 + 1 : Nat) - (((0 + 1 + 1) * 11 + 10 : Nat) : Int))
          (by rw [fastMovz64_toBitVec, bv_uTmp3, bv_u16_3, bv_u2_2]) (by decide),
        bv_u12_25, bv_u12_26, bv_u12_29, bv_u12_30, bv_u12_27, bv_u12_28]
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (by
      rw [i32_sub_nat_toUInt32, fastB_toBitVec, bv_ofNat_i32_toUInt32_eq_ofInt (by decide : 26 ≤ 32)])
  | false =>
    cases hv : ver.lowerRodataVaddr
    · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      simp only [emitMemTranslate.emitRegs, hv, List.length_cons, List.length_nil,
        show (15#12 == 13#12) = false from rfl, show (19#12 == 13#12) = false from rfl,
        show (17#12 == 13#12) = false from rfl, show (13#12 == 13#12) = true from rfl,
        Bool.false_and, Bool.true_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        appendWordsLE_append, appendWordsLE_nil]
      rw [ha.1, ha.2]
      rw [hchk _ _ (encodeMovz64 xTmp3 2#16 2#2) 15 16 35 (((0 + 1 + 1 + 1 + 1) * 11 + 1 : Nat) - ((0 * 11 + 10 : Nat) : Int))
            (by rw [fastMovz64_toBitVec, bv_uTmp3, bv_u16_2, bv_u2_2]) (by decide),
          hchk _ _ (encodeMovz64 xTmp3 4#16 2#2) 19 20 24 (((0 + 1 + 1 + 1 + 1) * 11 + 1 : Nat) - (((0 + 1) * 11 + 10 : Nat) : Int))
            (by rw [fastMovz64_toBitVec, bv_uTmp3, bv_u16_4, bv_u2_2]) (by decide),
          hchk _ _ (encodeMovz64 xTmp3 3#16 2#2) 17 18 13 (((0 + 1 + 1 + 1 + 1) * 11 + 1 : Nat) - (((0 + 1 + 1) * 11 + 10 : Nat) : Int))
            (by rw [fastMovz64_toBitVec, bv_uTmp3, bv_u16_3, bv_u2_2]) (by decide),
          hchk _ _ (encodeLdr64 xTmp3 xCtx 21#12) 13 14 2 (((0 + 1 + 1 + 1 + 1) * 11 + 1 : Nat) - (((0 + 1 + 1 + 1) * 11 + 10 : Nat) : Int))
            (by rw [fastLdr64_toBitVec, bv_uTmp3, bv_uCtx, bv_u12_21]) (by decide),
          bv_u12_15, bv_u12_16, bv_u12_19, bv_u12_20, bv_u12_17, bv_u12_18, bv_u12_13, bv_u12_14]
      exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (by
        rw [i32_sub_nat_toUInt32, fastB_toBitVec, bv_ofNat_i32_toUInt32_eq_ofInt (by decide : 26 ≤ 32)])
    · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      simp only [emitMemTranslate.emitRegs, hv, List.length_cons, List.length_nil,
        show (15#12 == 13#12) = false from rfl, show (19#12 == 13#12) = false from rfl,
        show (17#12 == 13#12) = false from rfl, show (13#12 == 13#12) = true from rfl,
        Bool.false_and, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        appendWordsLE_append, appendWordsLE_nil]
      rw [ha.1, ha.2]
      rw [hchk _ _ (encodeMovz64 xTmp3 2#16 2#2) 15 16 35 (((0 + 1 + 1 + 1 + 1) * 11 + 1 : Nat) - ((0 * 11 + 10 : Nat) : Int))
            (by rw [fastMovz64_toBitVec, bv_uTmp3, bv_u16_2, bv_u2_2]) (by decide),
          hchk _ _ (encodeMovz64 xTmp3 4#16 2#2) 19 20 24 (((0 + 1 + 1 + 1 + 1) * 11 + 1 : Nat) - (((0 + 1) * 11 + 10 : Nat) : Int))
            (by rw [fastMovz64_toBitVec, bv_uTmp3, bv_u16_4, bv_u2_2]) (by decide),
          hchk _ _ (encodeMovz64 xTmp3 3#16 2#2) 17 18 13 (((0 + 1 + 1 + 1 + 1) * 11 + 1 : Nat) - (((0 + 1 + 1) * 11 + 10 : Nat) : Int))
            (by rw [fastMovz64_toBitVec, bv_uTmp3, bv_u16_3, bv_u2_2]) (by decide),
          hchk _ _ (encodeMovz64 xTmp3 0#16 2#2) 13 14 2 (((0 + 1 + 1 + 1 + 1) * 11 + 1 : Nat) - (((0 + 1 + 1 + 1) * 11 + 10 : Nat) : Int))
            (by rw [fastMovz64_toBitVec, bv_uTmp3, bv_u16_0, bv_u2_2]) (by decide),
          bv_u12_15, bv_u12_16, bv_u12_19, bv_u12_20, bv_u12_17, bv_u12_18, bv_u12_13, bv_u12_14]
      exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (by
        rw [i32_sub_nat_toUInt32, fastB_toBitVec, bv_ofNat_i32_toUInt32_eq_ofInt (by decide : 26 ≤ 32)])

@[inline] def lenHostLoad (w : Sbpf.MemWidth) (byteOff : Nat := 0) : Nat :=
  match w with
  | .b1 => if byteOff < 4096 then 1 else lenMovImm64 (UInt64.ofNat byteOff) + 2
  | .b2 => if byteOff % 2 == 0 && byteOff / 2 < 4096 then 1 else lenMovImm64 (UInt64.ofNat byteOff) + 2
  | .b4 => if byteOff % 4 == 0 && byteOff / 4 < 4096 then 1 else lenMovImm64 (UInt64.ofNat byteOff) + 2
  | .b8 => if byteOff % 8 == 0 && byteOff / 8 < 4096 then 1 else lenMovImm64 (UInt64.ofNat byteOff) + 2

@[inline] def fastEmitHostLoad (buf : ByteArray) (w : Sbpf.MemWidth) (rd addrReg : UInt32)
    (byteOff : Nat := 0) : ByteArray :=
  match w with
  | .b1 =>
    if byteOff < 4096 then pushWordLE buf (fastLdrb rd addrReg byteOff.toUInt32)
    else
      let buf := fastEmitMovImm64 buf uTmp1 (UInt64.ofNat byteOff)
      pushWordLE (pushWordLE buf (fastAddReg64 uTmp1 addrReg uTmp1)) (fastLdrb rd uTmp1 0)
  | .b2 =>
    if byteOff % 2 == 0 && byteOff / 2 < 4096 then pushWordLE buf (fastLdrh rd addrReg (byteOff / 2).toUInt32)
    else
      let buf := fastEmitMovImm64 buf uTmp1 (UInt64.ofNat byteOff)
      pushWordLE (pushWordLE buf (fastAddReg64 uTmp1 addrReg uTmp1)) (fastLdrh rd uTmp1 0)
  | .b4 =>
    if byteOff % 4 == 0 && byteOff / 4 < 4096 then pushWordLE buf (fastLdr32 rd addrReg (byteOff / 4).toUInt32)
    else
      let buf := fastEmitMovImm64 buf uTmp1 (UInt64.ofNat byteOff)
      pushWordLE (pushWordLE buf (fastAddReg64 uTmp1 addrReg uTmp1)) (fastLdr32 rd uTmp1 0)
  | .b8 =>
    if byteOff % 8 == 0 && byteOff / 8 < 4096 then pushWordLE buf (fastLdr64 rd addrReg (byteOff / 8).toUInt32)
    else
      let buf := fastEmitMovImm64 buf uTmp1 (UInt64.ofNat byteOff)
      pushWordLE (pushWordLE buf (fastAddReg64 uTmp1 addrReg uTmp1)) (fastLdr64 rd uTmp1 0)

@[inline] def lenHostStore (w : Sbpf.MemWidth) (byteOff : Nat := 0) : Nat :=
  lenHostLoad w byteOff

@[inline] def fastEmitHostStore (buf : ByteArray) (w : Sbpf.MemWidth) (valReg addrReg : UInt32)
    (byteOff : Nat := 0) : ByteArray :=
  match w with
  | .b1 =>
    if byteOff < 4096 then pushWordLE buf (fastStrb valReg addrReg byteOff.toUInt32)
    else
      let buf := fastEmitMovImm64 buf uTmp1 (UInt64.ofNat byteOff)
      pushWordLE (pushWordLE buf (fastAddReg64 uTmp1 addrReg uTmp1)) (fastStrb valReg uTmp1 0)
  | .b2 =>
    if byteOff % 2 == 0 && byteOff / 2 < 4096 then pushWordLE buf (fastStrh valReg addrReg (byteOff / 2).toUInt32)
    else
      let buf := fastEmitMovImm64 buf uTmp1 (UInt64.ofNat byteOff)
      pushWordLE (pushWordLE buf (fastAddReg64 uTmp1 addrReg uTmp1)) (fastStrh valReg uTmp1 0)
  | .b4 =>
    if byteOff % 4 == 0 && byteOff / 4 < 4096 then pushWordLE buf (fastStr32 valReg addrReg (byteOff / 4).toUInt32)
    else
      let buf := fastEmitMovImm64 buf uTmp1 (UInt64.ofNat byteOff)
      pushWordLE (pushWordLE buf (fastAddReg64 uTmp1 addrReg uTmp1)) (fastStr32 valReg uTmp1 0)
  | .b8 =>
    if byteOff % 8 == 0 && byteOff / 8 < 4096 then pushWordLE buf (fastStr64 valReg addrReg (byteOff / 8).toUInt32)
    else
      let buf := fastEmitMovImm64 buf uTmp1 (UInt64.ofNat byteOff)
      pushWordLE (pushWordLE buf (fastAddReg64 uTmp1 addrReg uTmp1)) (fastStr64 valReg uTmp1 0)

theorem lenHostLoad_eq (w : Sbpf.MemWidth) (rd addrReg : BitVec 5) (byteOff : Nat) :
    lenHostLoad w byteOff = (emitHostLoad w rd addrReg byteOff).length := by
  cases w <;> unfold lenHostLoad emitHostLoad <;> dsimp only <;>
    split <;> simp [lenMovImm64_eq xTmp1]

theorem lenHostStore_eq (w : Sbpf.MemWidth) (valReg addrReg : BitVec 5) (byteOff : Nat) :
    lenHostStore w byteOff = (emitHostStore w valReg addrReg byteOff).length := by
  cases w <;> unfold lenHostStore lenHostLoad emitHostStore <;> dsimp only <;>
    split <;> simp [lenMovImm64_eq xTmp1]

theorem fastEmitHostLoad_eq (buf : ByteArray) (w : Sbpf.MemWidth) (rd addrReg : UInt32) (byteOff : Nat) :
    fastEmitHostLoad buf w rd addrReg byteOff =
      appendWordsLE buf (emitHostLoad w (BitVec.ofNat 5 rd.toNat) (BitVec.ofNat 5 addrReg.toNat) byteOff) := by
  cases w with
  | b1 =>
    unfold fastEmitHostLoad emitHostLoad; dsimp only; split
    · exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (by rw [fastLdrb_toBitVec, bv_ofNat_u32_ofNat_eq (by decide)])
    · rw [appendWordsLE_append, fastEmitMovImm64_eq]; simp only [appendWordsLE_cons, appendWordsLE_nil]
      apply pushWordLE_congr _ (by rw [fastLdrb_toBitVec]; rfl)
      exact pushWordLE_congr rfl (by rw [fastAddReg64_toBitVec]; rfl)
  | b2 =>
    unfold fastEmitHostLoad emitHostLoad; dsimp only; split
    · exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (by rw [fastLdrh_toBitVec, bv_ofNat_u32_ofNat_eq (by decide)])
    · rw [appendWordsLE_append, fastEmitMovImm64_eq]; simp only [appendWordsLE_cons, appendWordsLE_nil]
      apply pushWordLE_congr _ (by rw [fastLdrh_toBitVec]; rfl)
      exact pushWordLE_congr rfl (by rw [fastAddReg64_toBitVec]; rfl)
  | b4 =>
    unfold fastEmitHostLoad emitHostLoad; dsimp only; split
    · exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (by rw [fastLdr32_toBitVec, bv_ofNat_u32_ofNat_eq (by decide)])
    · rw [appendWordsLE_append, fastEmitMovImm64_eq]; simp only [appendWordsLE_cons, appendWordsLE_nil]
      apply pushWordLE_congr _ (by rw [fastLdr32_toBitVec]; rfl)
      exact pushWordLE_congr rfl (by rw [fastAddReg64_toBitVec]; rfl)
  | b8 =>
    unfold fastEmitHostLoad emitHostLoad; dsimp only; split
    · exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (by rw [fastLdr64_toBitVec, bv_ofNat_u32_ofNat_eq (by decide)])
    · rw [appendWordsLE_append, fastEmitMovImm64_eq]; simp only [appendWordsLE_cons, appendWordsLE_nil]
      apply pushWordLE_congr _ (by rw [fastLdr64_toBitVec]; rfl)
      exact pushWordLE_congr rfl (by rw [fastAddReg64_toBitVec]; rfl)

theorem fastEmitHostStore_eq (buf : ByteArray) (w : Sbpf.MemWidth) (valReg addrReg : UInt32) (byteOff : Nat) :
    fastEmitHostStore buf w valReg addrReg byteOff =
      appendWordsLE buf (emitHostStore w (BitVec.ofNat 5 valReg.toNat) (BitVec.ofNat 5 addrReg.toNat) byteOff) := by
  cases w with
  | b1 =>
    unfold fastEmitHostStore emitHostStore; dsimp only; split
    · exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (by rw [fastStrb_toBitVec, bv_ofNat_u32_ofNat_eq (by decide)])
    · rw [appendWordsLE_append, fastEmitMovImm64_eq]; simp only [appendWordsLE_cons, appendWordsLE_nil]
      apply pushWordLE_congr _ (by rw [fastStrb_toBitVec]; rfl)
      exact pushWordLE_congr rfl (by rw [fastAddReg64_toBitVec]; rfl)
  | b2 =>
    unfold fastEmitHostStore emitHostStore; dsimp only; split
    · exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (by rw [fastStrh_toBitVec, bv_ofNat_u32_ofNat_eq (by decide)])
    · rw [appendWordsLE_append, fastEmitMovImm64_eq]; simp only [appendWordsLE_cons, appendWordsLE_nil]
      apply pushWordLE_congr _ (by rw [fastStrh_toBitVec]; rfl)
      exact pushWordLE_congr rfl (by rw [fastAddReg64_toBitVec]; rfl)
  | b4 =>
    unfold fastEmitHostStore emitHostStore; dsimp only; split
    · exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (by rw [fastStr32_toBitVec, bv_ofNat_u32_ofNat_eq (by decide)])
    · rw [appendWordsLE_append, fastEmitMovImm64_eq]; simp only [appendWordsLE_cons, appendWordsLE_nil]
      apply pushWordLE_congr _ (by rw [fastStr32_toBitVec]; rfl)
      exact pushWordLE_congr rfl (by rw [fastAddReg64_toBitVec]; rfl)
  | b8 =>
    unfold fastEmitHostStore emitHostStore; dsimp only; split
    · exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (by rw [fastStr64_toBitVec, bv_ofNat_u32_ofNat_eq (by decide)])
    · rw [appendWordsLE_append, fastEmitMovImm64_eq]; simp only [appendWordsLE_cons, appendWordsLE_nil]
      apply pushWordLE_congr _ (by rw [fastStr64_toBitVec]; rfl)
      exact pushWordLE_congr rfl (by rw [fastAddReg64_toBitVec]; rfl)

@[inline] def lenWindowStart (minOff : Int) : Nat :=
  if minOff == 0 then 1
  else if 0 < minOff && minOff < 4096 then 1
  else if -4096 < minOff && minOff < 0 then 1
  else lenMovImm64 (sextInt64 minOff) + 1

@[inline] def fastEmitWindowStart (buf : ByteArray) (baseReg : UInt32) (minOff : Int) : ByteArray :=
  if minOff == 0 then pushWordLE buf (fastMovReg64 uTmp1 baseReg)
  else if 0 < minOff && minOff < 4096 then pushWordLE buf (fastAddImm64 uTmp1 baseReg minOff.toNat.toUInt32 0)
  else if -4096 < minOff && minOff < 0 then pushWordLE buf (fastSubImm64 uTmp1 baseReg (-minOff).toNat.toUInt32 0)
  else
    let buf := fastEmitMovImm64 buf uTmp1 (sextInt64 minOff)
    pushWordLE buf (fastAddReg64 uTmp1 baseReg uTmp1)

@[inline] def lenWindowCheck (minOff : Int) (span : Nat) (_writable stackOnly : Bool) : Nat :=
  if span < 4096 then
    let numReg := if stackOnly then 1 else 3
    lenWindowStart minOff + 3 + numReg * 11
  else 1

@[inline] private def fastEmitWinRegCheck (buf : ByteArray)
    (dstWin baseLoadW ptrOff lenOff spanImm12 doneRel : UInt32) : ByteArray :=
  buf
    |>.pushWordLE baseLoadW
    |>.pushWordLE (fastSubsReg64 uTmp2 uTmp1 uTmp3)
    |>.pushWordLE (fastBcond FastCond.lo 9)
    |>.pushWordLE (fastLdr64 uTmp3 uCtx lenOff)
    |>.pushWordLE (fastSubsImm64 uTmp3 uTmp3 spanImm12 0)
    |>.pushWordLE (fastBcond FastCond.lo 6)
    |>.pushWordLE (fastCmpReg64 uTmp2 uTmp3)
    |>.pushWordLE (fastBcond FastCond.hi 4)
    |>.pushWordLE (fastLdr64 uTmp3 uCtx ptrOff)
    |>.pushWordLE (fastAddReg64 dstWin uTmp3 uTmp2)
    |>.pushWordLE (fastB doneRel)

def fastEmitWindowCheck (buf : ByteArray) (_ver : Sbpf.Version)
    (dstWin baseReg : UInt32) (minOff : Int) (span : Nat) (_writable stackOnly : Bool) : ByteArray :=
  if span < 4096 then
    let spanU := span.toUInt32
    let buf := fastEmitWindowStart buf baseReg minOff
    let buf := buf |>.pushWordLE (fastMovz64 dstWin 0 0)
                   |>.pushWordLE (fastAddsImm64 uTmp2 uTmp1 spanU 0)
    if stackOnly then
      let buf := pushWordLE buf (fastBcond FastCond.cs 12)
      fastEmitWinRegCheck buf dstWin (fastMovz64 uTmp3 2 2) 25 26 spanU 1
    else
      let buf := pushWordLE buf (fastBcond FastCond.cs 34)
      let buf := fastEmitWinRegCheck buf dstWin (fastMovz64 uTmp3 2 2) 25 26 spanU 23
      let buf := fastEmitWinRegCheck buf dstWin (fastMovz64 uTmp3 4 2) 29 30 spanU 12
      fastEmitWinRegCheck buf dstWin (fastMovz64 uTmp3 3 2) 27 28 spanU 1
  else
    pushWordLE buf (fastMovz64 dstWin 0 0)

private theorem fastEmitWindowStart_eq_aux (buf : ByteArray) (baseReg : UInt32) (minOff : Int) :
    let startWords : List (BitVec 32) :=
      if minOff == 0 then [encodeMovReg64 xTmp1 (BitVec.ofNat 5 baseReg.toNat)]
      else if 0 < minOff && minOff < 4096 then
        [encodeAddImm64 xTmp1 (BitVec.ofNat 5 baseReg.toNat) (BitVec.ofNat 12 minOff.toNat) 0#1]
      else if -4096 < minOff && minOff < 0 then
        [encodeSubImm64 xTmp1 (BitVec.ofNat 5 baseReg.toNat) (BitVec.ofNat 12 (-minOff).toNat) 0#1]
      else
        emitMovImm64 xTmp1 (sextInt64 minOff) ++ [encodeAddReg64 xTmp1 (BitVec.ofNat 5 baseReg.toNat) xTmp1]
    fastEmitWindowStart buf baseReg minOff = appendWordsLE buf startWords ∧
    lenWindowStart minOff = startWords.length := by
  unfold fastEmitWindowStart lenWindowStart
  split
  · exact ⟨pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastOrrReg64_toBitVec uTmp1 31 baseReg 0 0), rfl⟩
  · split
    · exact ⟨pushWordLE_eq_appendWordsLE_singleton _ _ _ (by rw [fastAddImm64_toBitVec, bv_ofNat_u32_ofNat_eq (by decide)]; rfl), rfl⟩
    · split
      · exact ⟨pushWordLE_eq_appendWordsLE_singleton _ _ _ (by rw [fastSubImm64_toBitVec, bv_ofNat_u32_ofNat_eq (by decide)]; rfl), rfl⟩
      · simp only [appendWordsLE_append, List.length_append, List.length_cons, List.length_nil]
        refine ⟨?_, by rw [lenMovImm64_eq xTmp1]⟩
        rw [fastEmitMovImm64_eq]
        exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (fastAddReg64_toBitVec uTmp1 baseReg uTmp1 0 0)

theorem lenWindowCheck_eq (ver : Sbpf.Version) (dstWin baseReg : BitVec 5)
    (minOff : Int) (span : Nat) (writable stackOnly : Bool) :
    lenWindowCheck minOff span writable stackOnly =
      (emitWindowCheck ver dstWin baseReg minOff span writable stackOnly).length := by
  have hbase : BitVec.ofNat 5 baseReg.toNat.toUInt32.toNat = baseReg := bv_ofNat_u32_ofNat_toNat (by decide) baseReg
  have hs := (fastEmitWindowStart_eq_aux ByteArray.empty baseReg.toNat.toUInt32 minOff).2
  rw [hbase] at hs
  unfold lenWindowCheck emitWindowCheck
  by_cases hsp : span < 4096
  · cases stackOnly <;> simp [hsp, hs, emitWindowCheck.emitRegs]
  · simp [hsp]

theorem fastEmitWindowCheck_eq (buf : ByteArray) (ver : Sbpf.Version)
    (dstWin baseReg : UInt32) (minOff : Int) (span : Nat) (writable stackOnly : Bool) :
    fastEmitWindowCheck buf ver dstWin baseReg minOff span writable stackOnly =
      appendWordsLE buf
        (emitWindowCheck ver (BitVec.ofNat 5 dstWin.toNat) (BitVec.ofNat 5 baseReg.toNat) minOff span writable stackOnly) := by
  have hs := fastEmitWindowStart_eq_aux buf baseReg minOff
  have hchk : ∀ b (baseLoadW : UInt32) (baseLoadBv : BitVec 32) (ptrOff lenOff doneRel : UInt32) (doneInt : Int),
      BitVec.ofNat 32 baseLoadW.toNat = baseLoadBv →
      BitVec.ofNat 26 doneRel.toNat = BitVec.ofInt 26 doneInt →
      fastEmitWinRegCheck b dstWin baseLoadW ptrOff lenOff span.toUInt32 doneRel =
      appendWordsLE b [
        baseLoadBv,
        encodeSubsReg64 xTmp2 xTmp1 xTmp3,
        encodeBcond Cond.lo (BitVec.ofInt 19 9),
        encodeLdr64 xTmp3 xCtx (BitVec.ofNat 12 lenOff.toNat),
        encodeSubsImm64 xTmp3 xTmp3 (BitVec.ofNat 12 span) 0#1,
        encodeBcond Cond.lo (BitVec.ofInt 19 6),
        encodeCmpReg64 xTmp2 xTmp3,
        encodeBcond Cond.hi (BitVec.ofInt 19 4),
        encodeLdr64 xTmp3 xCtx (BitVec.ofNat 12 ptrOff.toNat),
        encodeAddReg64 (BitVec.ofNat 5 dstWin.toNat) xTmp3 xTmp2,
        encodeB (BitVec.ofInt 26 doneInt)
      ] := by
    intro b baseLoadW baseLoadBv ptrOff lenOff doneRel doneInt hbase hdone
    unfold fastEmitWinRegCheck
    simp only [appendWordsLE_cons, appendWordsLE_nil]
    apply pushWordLE_congr _ (by rw [fastB_toBitVec, hdone])
    apply pushWordLE_congr _ (by rw [fastAddReg64_toBitVec, bv_uTmp3, bv_uTmp2, bv_u2_0, bv_u6_0])
    apply pushWordLE_congr _ (by rw [fastLdr64_toBitVec, bv_uTmp3, bv_uCtx])
    apply pushWordLE_congr _ (by rw [fastBcond_toBitVec]; rfl)
    apply pushWordLE_congr _ (by dsimp only [encodeCmpReg64]; rw [fastSubsReg64_toBitVec, bv_u5_31, bv_uTmp2, bv_uTmp3, bv_u2_0, bv_u6_0])
    apply pushWordLE_congr _ (by rw [fastBcond_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastSubsImm64_toBitVec, bv_uTmp3, bv_ofNat_u32_ofNat_eq (by decide), bv_u1_0])
    apply pushWordLE_congr _ (by rw [fastLdr64_toBitVec, bv_uTmp3, bv_uCtx])
    apply pushWordLE_congr _ (by rw [fastBcond_toBitVec]; rfl)
    apply pushWordLE_congr _ (by rw [fastSubsReg64_toBitVec, bv_uTmp2, bv_uTmp1, bv_uTmp3, bv_u2_0, bv_u6_0])
    exact pushWordLE_congr rfl hbase
  have hhdr : ∀ b (k : UInt32) (ki : Int), BitVec.ofNat 19 k.toNat = BitVec.ofInt 19 ki →
      pushWordLE (pushWordLE (pushWordLE b (fastMovz64 dstWin 0 0)) (fastAddsImm64 uTmp2 uTmp1 span.toUInt32 0))
        (fastBcond FastCond.cs k) =
      appendWordsLE b [
        encodeMovz64 (BitVec.ofNat 5 dstWin.toNat) 0#16 0#2,
        encodeAddsImm64 xTmp2 xTmp1 (BitVec.ofNat 12 span) 0#1,
        encodeBcond Cond.cs (BitVec.ofInt 19 ki)
      ] := by
    intro b k ki hk
    simp only [appendWordsLE_cons, appendWordsLE_nil]
    apply pushWordLE_congr _ (by rw [fastBcond_toBitVec, hk]; rfl)
    apply pushWordLE_congr _ (by rw [fastAddsImm64_toBitVec, bv_uTmp2, bv_uTmp1, bv_ofNat_u32_ofNat_eq (by decide), bv_u1_0])
    exact pushWordLE_congr rfl (by rw [fastMovz64_toBitVec, bv_u16_0, bv_u2_0])
  unfold fastEmitWindowCheck emitWindowCheck
  by_cases hsp : span < 4096
  · simp only [hsp, ↓reduceIte]
    cases stackOnly with
    | true =>
      simp only [↓reduceIte, emitWindowCheck.emitRegs, List.length_cons, List.length_nil,
        show (25#12 == 13#12) = false from rfl, Bool.false_and, Bool.false_eq_true,
        appendWordsLE_append, appendWordsLE_nil]
      rw [hs.1, hhdr _ 12 (((0 + 1) * 11 : Nat) + 1) (by decide),
          hchk _ _ (encodeMovz64 xTmp3 2#16 2#2) 25 26 1 (((0 + 1) * 11 : Nat) - ((0 * 11 + 10 : Nat) : Int))
            (by rw [fastMovz64_toBitVec, bv_uTmp3, bv_u16_2, bv_u2_2]) (by decide),
          bv_u12_25, bv_u12_26]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, emitWindowCheck.emitRegs, List.length_cons, List.length_nil,
        show (25#12 == 13#12) = false from rfl, show (29#12 == 13#12) = false from rfl,
        show (27#12 == 13#12) = false from rfl, Bool.false_and,
        appendWordsLE_append, appendWordsLE_nil]
      rw [hs.1, hhdr _ 34 (((0 + 1 + 1 + 1) * 11 : Nat) + 1) (by decide),
          hchk _ _ (encodeMovz64 xTmp3 2#16 2#2) 25 26 23 (((0 + 1 + 1 + 1) * 11 : Nat) - ((0 * 11 + 10 : Nat) : Int))
            (by rw [fastMovz64_toBitVec, bv_uTmp3, bv_u16_2, bv_u2_2]) (by decide),
          hchk _ _ (encodeMovz64 xTmp3 4#16 2#2) 29 30 12 (((0 + 1 + 1 + 1) * 11 : Nat) - (((0 + 1) * 11 + 10 : Nat) : Int))
            (by rw [fastMovz64_toBitVec, bv_uTmp3, bv_u16_4, bv_u2_2]) (by decide),
          hchk _ _ (encodeMovz64 xTmp3 3#16 2#2) 27 28 1 (((0 + 1 + 1 + 1) * 11 : Nat) - (((0 + 1 + 1) * 11 + 10 : Nat) : Int))
            (by rw [fastMovz64_toBitVec, bv_uTmp3, bv_u16_3, bv_u2_2]) (by decide),
          bv_u12_25, bv_u12_26, bv_u12_29, bv_u12_30, bv_u12_27, bv_u12_28]
  · simp only [hsp, ↓reduceIte]
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _ (by rw [fastMovz64_toBitVec, bv_u16_0, bv_u2_0])

@[inline] def lenPrologue (hasCalls initWinRegs : Bool) : Nat :=
  (if hasCalls then 3 else 0) + 6 + (if initWinRegs then 2 else 0) + 1

@[inline] def fastEmitPrologue (buf : ByteArray) (hasCalls : Bool) (entryOff : Nat)
    (initWinRegs : Bool) : ByteArray :=
  let buf :=
    if hasCalls then
      buf |>.pushWordLE (fastStp64Pre 29 30 31 (0 - 2))
          |>.pushWordLE (fastStp64Pre uCallDepth 20 31 (0 - 2))
          |>.pushWordLE (fastMovz64 uCallDepth 0 0)
    else buf
  let buf := buf
    |>.pushWordLE (fastLdp64Signed 1 2 uCtx 0)
    |>.pushWordLE (fastLdp64Signed 3 4 uCtx 2)
    |>.pushWordLE (fastLdp64Signed 5 6 uCtx 4)
    |>.pushWordLE (fastLdp64Signed 7 8 uCtx 6)
    |>.pushWordLE (fastLdp64Signed 9 10 uCtx 8)
    |>.pushWordLE (fastLdp64Signed 11 uCu uCtx 10)
  let buf :=
    if initWinRegs then
      buf |>.pushWordLE (fastMovz64 uWin 0 0)
          |>.pushWordLE (fastMovz64 uSWin 0 0)
    else buf
  let preLen : Nat := (if hasCalls then 3 else 0) + 6 + (if initWinRegs then 2 else 0)
  pushWordLE buf (fastB (entryOff.toUInt32 - preLen.toUInt32))

@[inline] def lenEpilogues (hasCalls : Bool) : Nat :=
  15 + 7 + (if hasCalls then 6 else 0) + 1

@[inline] def fastEmitEpilogues (buf : ByteArray) (hasCalls : Bool) : ByteArray :=
  let buf := buf
    |>.pushWordLE (fastMovz64 uTmp1 0 0) |>.pushWordLE (fastB 14)
    |>.pushWordLE (fastMovz64 uTmp1 1 0) |>.pushWordLE (fastB 12)
    |>.pushWordLE (fastMovz64 uTmp1 2 0) |>.pushWordLE (fastB 10)
    |>.pushWordLE (fastMovz64 uTmp1 3 0) |>.pushWordLE (fastB 8)
    |>.pushWordLE (fastMovz64 uTmp1 4 0) |>.pushWordLE (fastB 6)
    |>.pushWordLE (fastMovz64 uTmp1 5 0) |>.pushWordLE (fastB 4)
    |>.pushWordLE (fastMovz64 uTmp1 6 0) |>.pushWordLE (fastB 2)
    |>.pushWordLE (fastMovz64 uTmp1 7 0)
    |>.pushWordLE (fastStp64Signed 1 2 uCtx 0)
    |>.pushWordLE (fastStp64Signed 3 4 uCtx 2)
    |>.pushWordLE (fastStp64Signed 5 6 uCtx 4)
    |>.pushWordLE (fastStp64Signed 7 8 uCtx 6)
    |>.pushWordLE (fastStp64Signed 9 10 uCtx 8)
    |>.pushWordLE (fastStp64Signed 11 uCu uCtx 10)
    |>.pushWordLE (fastStr32 uTmp1 uCtx 24)
  let buf :=
    if hasCalls then
      buf |>.pushWordLE (fastCbz64 uCallDepth 4)
          |>.pushWordLE (fastAddImm64 31 31 48 0)
          |>.pushWordLE (fastSubImm64 uCallDepth uCallDepth 1 0)
          |>.pushWordLE (fastB (0 - 3))
          |>.pushWordLE (fastLdp64Post uCallDepth 20 31 2)
          |>.pushWordLE (fastLdp64Post 29 30 31 2)
    else buf
  pushWordLE buf (fastRet 30)

theorem lenPrologue_eq (hasCalls : Bool) (entryOff : Nat) (initWinRegs : Bool) :
    lenPrologue hasCalls initWinRegs = (emitPrologue hasCalls entryOff initWinRegs).length := by
  cases hasCalls <;> cases initWinRegs <;> rfl

theorem lenEpilogues_eq (hasCalls : Bool) :
    lenEpilogues hasCalls = (emitEpilogues hasCalls).length := by
  cases hasCalls <;> rfl

theorem fastEmitPrologue_eq (buf : ByteArray) (hasCalls : Bool) (entryOff : Nat) (initWinRegs : Bool) :
    fastEmitPrologue buf hasCalls entryOff initWinRegs =
      appendWordsLE buf (emitPrologue hasCalls entryOff initWinRegs) := by
  cases hasCalls <;> cases initWinRegs <;>
  · unfold fastEmitPrologue emitPrologue
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append,
      List.cons_append, List.length_cons, List.length_nil, appendWordsLE_cons, appendWordsLE_nil]
    apply pushWordLE_congr _ (by
      rw [fastB_toBitVec, bv_ofNat_u32_sub_eq_ofInt (by decide : 26 ≤ 32)])
    repeat (apply pushWordLE_congr; rotate_left; decide)
    rfl

theorem fastEmitEpilogues_eq (buf : ByteArray) (hasCalls : Bool) :
    fastEmitEpilogues buf hasCalls = appendWordsLE buf (emitEpilogues hasCalls) := by
  cases hasCalls <;>
  · unfold fastEmitEpilogues emitEpilogues
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append,
      List.cons_append, appendWordsLE_cons, appendWordsLE_nil]
    repeat (apply pushWordLE_congr; rotate_left; decide)
    rfl

/-! ### 4.4 Full sBPF Instruction & Fused-Branch Streaming + Pass-1 Lengths -/

@[inline] def fastEmitHaltPcWords (buf : ByteArray) (pc : Nat) : ByteArray :=
  let lo16 : UInt32 := (pc % 65536).toUInt32
  let hi16 : UInt32 := ((pc / 65536) % 65536).toUInt32
  buf |>.pushWordLE (fastMovz64 uTmp2 lo16 0)
      |>.pushWordLE (fastMovk64 uTmp2 hi16 1)
      |>.pushWordLE (fastStr64 uTmp2 uCtx 24)

private theorem fastEmitHaltPcWords_eq (buf : ByteArray) (pc : Nat) :
    fastEmitHaltPcWords buf pc = appendWordsLE buf (emitHaltPcWords pc) := by
  unfold fastEmitHaltPcWords emitHaltPcWords; dsimp only [ByteArray.pushWordLE]
  simp only [appendWordsLE_cons, appendWordsLE_nil]
  apply pushWordLE_congr _ (by rw [fastStr64_toBitVec]; rfl)
  apply pushWordLE_congr _ (by rw [fastMovk64_toBitVec, bv_ofNat_u32_ofNat_eq (by decide)]; rfl)
  exact pushWordLE_congr rfl (by rw [fastMovz64_toBitVec, bv_ofNat_u32_ofNat_eq (by decide)]; rfl)

@[inline] def lenSbpfInsnAt (ver : Sbpf.Version) (hasCalls : Bool) (insn : Sbpf.Insn) : Nat :=
  match insn with
  | .alu64Imm _ _ _ | .alu64Reg _ _ _ | .alu32Imm _ _ _ | .alu32Reg _ _ _
  | .lddw _ _ | .endian _ _ => lenAluInsn ver insn
  | .ldx w _ _ off => lenMemTranslate false off + lenHostLoad w 0
  | .stx w _ _ off => lenMemTranslate true off + lenHostStore w 0
  | .stImm w _ off imm =>
    lenMemTranslate true off + lenMovImm64 (fastSext32To64 imm) + lenHostStore w 0
  | .ja _ => 1
  | .jcc64Imm cond _ _ imm =>
    if imm == 0 && (cond == .eq || cond == .ne) then 1
    else if cond != .set && imm.toUInt32 < 4096 then 2
    else lenMovImm64 (fastSext32To64 imm) + 2
  | .jcc64Reg _ _ _ _ => 2
  | .jcc32Imm cond _ _ imm =>
    if imm == 0 && (cond == .eq || cond == .ne) then 1
    else lenMovImm64 (fastSext32To64 imm) + 2
  | .jcc32Reg _ _ _ _ => 2
  | .callImm _ => (if ver.manualStackFrameBump then 10 else 11) + 1 + 4
  | .callSyscall _ => 28
  | .callReg _ => if ver.manualStackFrameBump then 40 else 41
  | .exit => if !hasCalls then 4 else 6

def fastEmitSbpfInsnAt (buf : ByteArray) (ver : Sbpf.Version) (hasCalls : Bool)
    (pc : Nat) (insn : Sbpf.Insn) (curOff : Nat) (pcMap : Array Nat) (ep : EpilogueOffs)
    (divTrapOff accTrapOff : Nat) : ByteArray :=
  let relU (tgt fromOff : Nat) : UInt32 := tgt.toUInt32 - fromOff.toUInt32
  match insn with
  | .alu64Imm _ _ _ | .alu64Reg _ _ _ | .alu32Imm _ _ _ | .alu32Reg _ _ _
  | .lddw _ _ | .endian _ _ =>
    fastEmitAluInsn buf ver insn (relU divTrapOff curOff)
  | .ldx w dst src off =>
    let buf := fastEmitMemTranslate buf ver w false (fastSbpfGpr src) off (relU accTrapOff curOff)
    fastEmitHostLoad buf w (fastSbpfGpr dst) uTmp1 0
  | .stx w dst src off =>
    let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr dst) off (relU accTrapOff curOff)
    fastEmitHostStore buf w (fastSbpfGpr src) uTmp1 0
  | .stImm w dst off imm =>
    let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr dst) off (relU accTrapOff curOff)
    let buf := fastEmitMovImm64 buf uTmp2 (fastSext32To64 imm)
    fastEmitHostStore buf w uTmp2 uTmp1 0
  | .ja off =>
    let tgtOff := pcMap[Sbpf.jumpTargetPc pc off]!
    pushWordLE buf (fastB (relU tgtOff curOff))
  | .jcc64Imm cond dst off imm =>
    let rd := fastSbpfGpr dst
    let tgtOff := pcMap[Sbpf.jumpTargetPc pc off]!
    if imm == 0 && cond == .eq then
      pushWordLE buf (fastCbz64 rd (relU tgtOff curOff))
    else if imm == 0 && cond == .ne then
      pushWordLE buf (fastCbnz64 rd (relU tgtOff curOff))
    else if cond != .set && imm.toUInt32 < 4096 then
      buf |>.pushWordLE (fastCmpImm64 rd imm.toUInt32)
          |>.pushWordLE (fastBcond (fastJmpCondToArmCond cond) (relU tgtOff (curOff + 1)))
    else
      let b := fastSext32To64 imm
      let iwLen := lenMovImm64 b
      let buf := fastEmitMovImm64 buf uTmp1 b
      let cmpW := if cond == .set then fastTstReg64 rd uTmp1 else fastCmpReg64 rd uTmp1
      buf |>.pushWordLE cmpW
          |>.pushWordLE (fastBcond (fastJmpCondToArmCond cond) (relU tgtOff (curOff + iwLen + 1)))
  | .jcc64Reg cond dst src off =>
    let rd := fastSbpfGpr dst
    let rs := fastSbpfGpr src
    let tgtOff := pcMap[Sbpf.jumpTargetPc pc off]!
    let cmpW := if cond == .set then fastTstReg64 rd rs else fastCmpReg64 rd rs
    buf |>.pushWordLE cmpW
        |>.pushWordLE (fastBcond (fastJmpCondToArmCond cond) (relU tgtOff (curOff + 1)))
  | .jcc32Imm cond dst off imm =>
    let rd := fastSbpfGpr dst
    let tgtOff := pcMap[Sbpf.jumpTargetPc pc off]!
    if imm == 0 && cond == .eq then
      pushWordLE buf (fastCbz32 rd (relU tgtOff curOff))
    else if imm == 0 && cond == .ne then
      pushWordLE buf (fastCbnz32 rd (relU tgtOff curOff))
    else
      let b := fastSext32To64 imm
      let iwLen := lenMovImm64 b
      let buf := fastEmitMovImm64 buf uTmp1 b
      let cmpW := if cond == .set then fastTstReg32 rd uTmp1 else fastCmpReg32 rd uTmp1
      buf |>.pushWordLE cmpW
          |>.pushWordLE (fastBcond (fastJmpCondToArmCond cond) (relU tgtOff (curOff + iwLen + 1)))
  | .jcc32Reg cond dst src off =>
    let rd := fastSbpfGpr dst
    let rs := fastSbpfGpr src
    let tgtOff := pcMap[Sbpf.jumpTargetPc pc off]!
    let cmpW := if cond == .set then fastTstReg32 rd rs else fastCmpReg32 rd rs
    buf |>.pushWordLE cmpW
        |>.pushWordLE (fastBcond (fastJmpCondToArmCond cond) (relU tgtOff (curOff + 1)))
  | .callImm tgtPc =>
    let tgtOff := pcMap[tgtPc]!
    let buf := buf
      |>.pushWordLE (fastCmpImm64 uCallDepth 63)
      |>.pushWordLE (fastBcond FastCond.lo 5)
    let buf := fastEmitHaltPcWords buf pc
    let buf := buf
      |>.pushWordLE (fastB (relU ep.callDepthExceeded (curOff + 5)))
      |>.pushWordLE (fastStp64Pre 7 8 31 (0 - 6))
      |>.pushWordLE (fastStp64Signed 9 10 31 2)
      |>.pushWordLE (fastStp64Signed 11 30 31 4)
      |>.pushWordLE (fastAddImm64 uCallDepth uCallDepth 1 0)
    let (buf, preLen) :=
      if ver.manualStackFrameBump then (buf, 10)
      else if ver.stackFrameGaps then (pushWordLE buf (fastAddImm64 11 11 2 1), 11)
      else (pushWordLE buf (fastAddImm64 11 11 1 1), 11)
    buf |>.pushWordLE (fastBl (relU tgtOff (curOff + preLen)))
        |>.pushWordLE (fastSubImm64 uCallDepth uCallDepth 1 0)
        |>.pushWordLE (fastLdp64Signed 11 30 31 4)
        |>.pushWordLE (fastLdp64Signed 9 10 31 2)
        |>.pushWordLE (fastLdp64Post 7 8 31 6)
  | .callSyscall hash =>
    let lo16 : UInt32 := hash &&& 0xFFFF
    let hi16 : UInt32 := hash >>> 16
    let buf := fastEmitHaltPcWords buf pc
    buf
      |>.pushWordLE (fastLdr64 uTmp2 uCtx 22)
      |>.pushWordLE (fastCbnz64 uTmp2 2)
      |>.pushWordLE (fastB (relU ep.syscallAbort (curOff + 5)))
      |>.pushWordLE (fastStp64Signed 1 2 uCtx 0)
      |>.pushWordLE (fastStp64Signed 3 4 uCtx 2)
      |>.pushWordLE (fastStp64Signed 5 6 uCtx 4)
      |>.pushWordLE (fastStp64Signed 7 8 uCtx 6)
      |>.pushWordLE (fastStp64Signed 9 10 uCtx 8)
      |>.pushWordLE (fastStp64Signed 11 uCu uCtx 10)
      |>.pushWordLE (fastStr32 31 uCtx 24)
      |>.pushWordLE (fastMovz64 uTmp1 lo16 0)
      |>.pushWordLE (fastMovk64 uTmp1 hi16 1)
      |>.pushWordLE (fastStr32 uTmp1 uCtx 25)
      |>.pushWordLE (fastStp64Pre uCtx 30 31 (0 - 2))
      |>.pushWordLE (fastBlr uTmp2)
      |>.pushWordLE (fastLdp64Post uCtx 30 31 2)
      |>.pushWordLE (fastLdp64Signed 1 2 uCtx 0)
      |>.pushWordLE (fastLdp64Signed 3 4 uCtx 2)
      |>.pushWordLE (fastLdp64Signed 5 6 uCtx 4)
      |>.pushWordLE (fastLdp64Signed 7 8 uCtx 6)
      |>.pushWordLE (fastLdp64Signed 9 10 uCtx 8)
      |>.pushWordLE (fastLdp64Signed 11 uCu uCtx 10)
      |>.pushWordLE (fastLdr32 uTmp1 uCtx 24)
      |>.pushWordLE (fastCbz32 uTmp1 2)
      |>.pushWordLE (fastB (relU ep.storeBack (curOff + 27)))
  | .callReg r =>
    appendWordsLE buf (emitCallRegAt ver pc r curOff ep)
  | .exit =>
    if !hasCalls then
      let buf := fastEmitHaltPcWords buf pc
      pushWordLE buf (fastB (relU ep.ok (curOff + 3)))
    else
      let buf := pushWordLE buf (fastCbnz64 uCallDepth 5)
      let buf := fastEmitHaltPcWords buf pc
      buf |>.pushWordLE (fastB (relU ep.ok (curOff + 4)))
          |>.pushWordLE (fastRet 30)

private theorem rel_nat_sub_eq_i32 (tgt cur : Nat) :
    tgt.toUInt32 - cur.toUInt32 = (Int32.ofInt ((tgt : Int) - (cur : Int))).toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  rw [UInt32.toBitVec_sub]
  exact bv32_ofNat_sub_eq_ofInt tgt cur

theorem lenSbpfInsnAt_eq (ver : Sbpf.Version) (hasCalls : Bool) (pc : Nat) (insn : Sbpf.Insn)
    (curOff remInBlk : Nat) (pcMap : Array Nat) (ep : EpilogueOffs)
    (divTrapOff accTrapOff : Nat) :
    lenSbpfInsnAt ver hasCalls insn =
      (emitSbpfInsnAt ver hasCalls pc insn curOff remInBlk pcMap ep divTrapOff accTrapOff).length := by
  cases insn with
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _
  | lddw _ _ | endian _ _ =>
    unfold lenSbpfInsnAt emitSbpfInsnAt; dsimp only
    exact lenAluInsn_eq ver _ _
  | ldx w dst src off =>
    unfold lenSbpfInsnAt emitSbpfInsnAt; dsimp only
    rw [List.length_append, lenMemTranslate_eq, lenHostLoad_eq]
  | stx w dst src off =>
    unfold lenSbpfInsnAt emitSbpfInsnAt; dsimp only
    rw [List.length_append, lenMemTranslate_eq, lenHostStore_eq]
  | stImm w dst off imm =>
    unfold lenSbpfInsnAt emitSbpfInsnAt; dsimp only
    simp only [List.length_append]
    rw [sext32To64_eq_fast, lenMemTranslate_eq, lenMovImm64_eq, lenHostStore_eq]
  | ja _ => rfl
  | jcc64Imm cond dst off imm =>
    unfold lenSbpfInsnAt emitSbpfInsnAt; dsimp only
    by_cases h1 : (imm == 0 && cond == .eq) = true
    · have h1a : (imm == 0) = true := (Bool.and_eq_true ..).mp h1 |>.1
      have h1b : (cond == .eq) = true := (Bool.and_eq_true ..).mp h1 |>.2
      simp [h1a, h1b]
    · by_cases h2 : (imm == 0 && cond == .ne) = true
      · cases cond <;> simp_all
      · have h1f : (imm == 0 && cond == .eq) = false := Bool.eq_false_iff.mpr h1
        have h2f : (imm == 0 && cond == .ne) = false := Bool.eq_false_iff.mpr h2
        have h12 : (imm == 0 && (cond == .eq || cond == .ne)) = false := by
          cases hi : (imm == 0) <;> cases hc1 : (cond == .eq) <;> cases hc2 : (cond == .ne) <;> simp_all
        simp only [h1f, h2f, h12, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : (cond != .set) = true ∧ imm.toUInt32 < 4096
        · have h3' := (i32_in_imm12_iff imm).mp h3.2
          simp [h3.1, h3.2, h3']
        · have h3a : ((cond != .set) && decide (imm.toUInt32 < 4096)) = false := by
            by_cases a : (cond != .set) = true <;> by_cases b : imm.toUInt32 < 4096 <;> simp_all
          have h3b : (((cond != .set) && decide (0 ≤ imm.toInt)) && decide (imm.toInt < 4096)) = false := by
            by_cases a : (cond != .set) = true <;> by_cases b : 0 ≤ imm.toInt <;> by_cases c : imm.toInt < 4096
            · exact absurd ⟨a, (i32_in_imm12_iff imm).mpr ⟨b, c⟩⟩ h3
            all_goals simp_all
          simp only [h3a, h3b, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
          rw [sext32To64_eq_fast, lenMovImm64_eq xTmp1]
  | jcc64Reg _ _ _ _ => rfl
  | jcc32Imm cond dst off imm =>
    unfold lenSbpfInsnAt emitSbpfInsnAt; dsimp only
    by_cases h1 : (imm == 0 && cond == .eq) = true
    · have h1a := ((Bool.and_eq_true ..).mp h1).1
      have h1b := ((Bool.and_eq_true ..).mp h1).2
      simp [h1a, h1b]
    · by_cases h2 : (imm == 0 && cond == .ne) = true
      · cases cond <;> simp_all
      · have h1f : (imm == 0 && cond == .eq) = false := Bool.eq_false_iff.mpr h1
        have h2f : (imm == 0 && cond == .ne) = false := Bool.eq_false_iff.mpr h2
        have h12 : (imm == 0 && (cond == .eq || cond == .ne)) = false := by
          cases hi : (imm == 0) <;> cases hc1 : (cond == .eq) <;> cases hc2 : (cond == .ne) <;> simp_all
        simp only [h1f, h2f, h12, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
        rw [sext32To64_eq_fast, lenMovImm64_eq xTmp1]
  | jcc32Reg _ _ _ _ => rfl
  | callImm _ => cases ver <;> rfl
  | callSyscall _ => rfl
  | callReg _ => cases ver <;> rfl
  | exit => cases hasCalls <;> rfl

private theorem fastEmitSbpfInsnAt_callImm (buf : ByteArray) (ver : Sbpf.Version) (hasCalls : Bool)
    (pc tgtPc curOff remInBlk : Nat) (pcMap : Array Nat) (ep : EpilogueOffs)
    (divTrapOff accTrapOff : Nat) :
    fastEmitSbpfInsnAt buf ver hasCalls pc (.callImm tgtPc) curOff pcMap ep divTrapOff accTrapOff =
      appendWordsLE buf
        (emitSbpfInsnAt ver hasCalls pc (.callImm tgtPc) curOff remInBlk pcMap ep divTrapOff accTrapOff) := by
  have hpre0 :
      pushWordLE (pushWordLE buf (fastCmpImm64 uCallDepth 63)) (fastBcond FastCond.lo 5) =
      appendWordsLE buf [
        encodeCmpImm64 xCallDepth 63#12,
        encodeBcond Cond.lo (BitVec.ofInt 19 5)
      ] := by
    simp only [appendWordsLE_cons, appendWordsLE_nil]
    apply pushWordLE_congr _ (by decide)
    exact pushWordLE_congr rfl (by decide)
  have hpre :
      pushWordLE (pushWordLE (pushWordLE (pushWordLE (pushWordLE
        (fastEmitHaltPcWords (pushWordLE (pushWordLE buf
          (fastCmpImm64 uCallDepth 63))
          (fastBcond FastCond.lo 5)) pc)
        (fastB (ep.callDepthExceeded.toUInt32 - (curOff + 5).toUInt32)))
        (fastStp64Pre 7 8 31 (0 - 6)))
        (fastStp64Signed 9 10 31 2))
        (fastStp64Signed 11 30 31 4))
        (fastAddImm64 uCallDepth uCallDepth 1 0) =
      appendWordsLE buf ([
        encodeCmpImm64 xCallDepth 63#12,
        encodeBcond Cond.lo (BitVec.ofInt 19 5)
      ] ++ emitHaltPcWords pc ++ [
        encodeB (BitVec.ofInt 26 ((ep.callDepthExceeded : Int) - ((curOff + 5 : Nat) : Int))),
        encodeStp64Pre (sbpfGpr 6) (sbpfGpr 7) 31#5 (BitVec.ofInt 7 (-6)),
        encodeStp64Signed (sbpfGpr 8) (sbpfGpr 9) 31#5 2#7,
        encodeStp64Signed (sbpfGpr 10) 30#5 31#5 4#7,
        encodeAddImm64 xCallDepth xCallDepth 1#12 0#1
      ]) := by
    rw [fastEmitHaltPcWords_eq, hpre0, ← appendWordsLE_append]
    simp only [appendWordsLE_append, appendWordsLE_cons, appendWordsLE_nil]
    apply pushWordLE_congr _ (by decide)
    apply pushWordLE_congr _ (by decide)
    apply pushWordLE_congr _ (by decide)
    apply pushWordLE_congr _ (by decide)
    exact pushWordLE_congr rfl (by rw [fastB_toBitVec, bv_ofNat_u32_sub_eq_ofInt (by decide : 26 ≤ 32)])
  have hpost : ∀ b (k : Nat),
      pushWordLE (pushWordLE (pushWordLE (pushWordLE (pushWordLE b
        (fastBl (pcMap[tgtPc]!.toUInt32 - (curOff + k).toUInt32)))
        (fastSubImm64 uCallDepth uCallDepth 1 0))
        (fastLdp64Signed 11 30 31 4))
        (fastLdp64Signed 9 10 31 2))
        (fastLdp64Post 7 8 31 6) =
      appendWordsLE b [
        encodeBl (BitVec.ofInt 26 ((pcMap[tgtPc]! : Int) - ((curOff + k : Nat) : Int))),
        encodeSubImm64 xCallDepth xCallDepth 1#12 0#1,
        encodeLdp64Signed (sbpfGpr 10) 30#5 31#5 4#7,
        encodeLdp64Signed (sbpfGpr 8) (sbpfGpr 9) 31#5 2#7,
        encodeLdp64Post (sbpfGpr 6) (sbpfGpr 7) 31#5 6#7
      ] := by
    intro b k
    simp only [appendWordsLE_cons, appendWordsLE_nil]
    apply pushWordLE_congr _ (by decide)
    apply pushWordLE_congr _ (by decide)
    apply pushWordLE_congr _ (by decide)
    apply pushWordLE_congr _ (by decide)
    exact pushWordLE_congr rfl (by rw [fastBl_toBitVec, bv_ofNat_u32_sub_eq_ofInt (by decide : 26 ≤ 32)])
  have hmid1 : ∀ b, pushWordLE b (fastAddImm64 11 11 1 1) =
      appendWordsLE b [encodeAddImm64 (sbpfGpr 10) (sbpfGpr 10) 1#12 1#1] := fun b =>
    pushWordLE_eq_appendWordsLE_singleton b _ _ (by decide)
  have hmid2 : ∀ b, pushWordLE b (fastAddImm64 11 11 2 1) =
      appendWordsLE b [encodeAddImm64 (sbpfGpr 10) (sbpfGpr 10) 2#12 1#1] := fun b =>
    pushWordLE_eq_appendWordsLE_singleton b _ _ (by decide)
  have hpcLen : (emitHaltPcWords pc).length = 3 := rfl
  unfold fastEmitSbpfInsnAt emitSbpfInsnAt; dsimp only [ByteArray.pushWordLE]
  cases ver.manualStackFrameBump
  · cases ver.stackFrameGaps
    · simp only [Bool.false_eq_true, ↓reduceIte, appendWordsLE_append]
      rw [hpre, hmid1, hpost _ 11]
      simp only [← appendWordsLE_append, List.append_assoc, List.length_append, hpcLen,
        List.length_cons, List.length_nil, Nat.reduceAdd, List.cons_append, List.nil_append]
    · simp only [Bool.false_eq_true, ↓reduceIte, appendWordsLE_append]
      rw [hpre, hmid2, hpost _ 11]
      simp only [← appendWordsLE_append, List.append_assoc, List.length_append, hpcLen,
        List.length_cons, List.length_nil, Nat.reduceAdd, List.cons_append, List.nil_append]
  · simp only [↓reduceIte, List.append_nil, appendWordsLE_append]
    rw [hpre, hpost _ 10]
    simp only [← appendWordsLE_append, List.append_assoc, List.length_append, hpcLen,
      List.length_cons, List.length_nil, Nat.reduceAdd, List.cons_append, List.nil_append]

private theorem fastEmitSbpfInsnAt_callSyscall (buf : ByteArray) (ver : Sbpf.Version) (hasCalls : Bool)
    (pc : Nat) (hash : UInt32) (curOff remInBlk : Nat) (pcMap : Array Nat) (ep : EpilogueOffs)
    (divTrapOff accTrapOff : Nat) :
    fastEmitSbpfInsnAt buf ver hasCalls pc (.callSyscall hash) curOff pcMap ep divTrapOff accTrapOff =
      appendWordsLE buf
        (emitSbpfInsnAt ver hasCalls pc (.callSyscall hash) curOff remInBlk pcMap ep divTrapOff accTrapOff) := by
  unfold fastEmitSbpfInsnAt emitSbpfInsnAt; dsimp only [ByteArray.pushWordLE]
  rw [fastEmitHaltPcWords_eq, appendWordsLE_append]
  simp only [appendWordsLE_cons, appendWordsLE_nil]
  have hlo : BitVec.ofNat 16 (hash &&& 0xFFFF).toNat = BitVec.ofNat 16 (hash.toNat % 65536) := by
    apply BitVec.eq_of_toNat_eq
    rw [UInt32.toNat_and]
    have hm : (0xFFFF : UInt32).toNat = 2 ^ 16 - 1 := by decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  have hhi : BitVec.ofNat 16 (hash >>> 16).toNat = BitVec.ofNat 16 (hash.toNat / 65536) := by
    apply BitVec.eq_of_toNat_eq
    rw [UInt32.toNat_shiftRight]
    have h16 : (16 : UInt32).toNat % 32 = 16 := by decide
    rw [h16, Nat.shiftRight_eq_div_pow]
  repeat (apply pushWordLE_congr; rotate_left; first
    | (rw [fastB_toBitVec, bv_ofNat_u32_sub_eq_ofInt (by decide : 26 ≤ 32)])
    | (rw [fastMovk64_toBitVec, hhi, bv_uTmp1, bv_u2_1])
    | (rw [fastMovz64_toBitVec, hlo, bv_uTmp1, bv_u2_0])
    | decide)
  rfl

/-- Universal exact byte-equivalence of `fastEmitSbpfInsnAt` against `Arm64.emitSbpfInsnAt`! -/
theorem fastEmitSbpfInsnAt_eq (buf : ByteArray) (ver : Sbpf.Version) (hasCalls : Bool)
    (pc : Nat) (insn : Sbpf.Insn) (curOff remInBlk : Nat) (pcMap : Array Nat) (ep : EpilogueOffs)
    (divTrapOff accTrapOff : Nat) :
    fastEmitSbpfInsnAt buf ver hasCalls pc insn curOff pcMap ep divTrapOff accTrapOff =
      appendWordsLE buf
        (emitSbpfInsnAt ver hasCalls pc insn curOff remInBlk pcMap ep divTrapOff accTrapOff) := by
  have hb : ∀ imm : Int32, fastSext32To64 imm = Sbpf.sext32To64 imm := fun imm => by
    rw [sext32To64_eq_fast]
  cases insn with
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _
  | lddw _ _ | endian _ _ =>
    unfold fastEmitSbpfInsnAt emitSbpfInsnAt; dsimp only
    rw [rel_nat_sub_eq_i32, fastEmitAluInsn_eq]
  | ldx w dst src off =>
    unfold fastEmitSbpfInsnAt emitSbpfInsnAt; dsimp only
    rw [appendWordsLE_append, rel_nat_sub_eq_i32, fastEmitMemTranslate_eq, fastEmitHostLoad_eq,
        fastSbpfGpr_eq, fastSbpfGpr_eq]
    rfl
  | stx w dst src off =>
    unfold fastEmitSbpfInsnAt emitSbpfInsnAt; dsimp only
    rw [appendWordsLE_append, rel_nat_sub_eq_i32, fastEmitMemTranslate_eq, fastEmitHostStore_eq,
        fastSbpfGpr_eq, fastSbpfGpr_eq]
    rfl
  | stImm w dst off imm =>
    unfold fastEmitSbpfInsnAt emitSbpfInsnAt; dsimp only
    simp only [appendWordsLE_append]
    rw [hb imm, rel_nat_sub_eq_i32, fastEmitMemTranslate_eq, fastEmitMovImm64_eq,
        fastEmitHostStore_eq, fastSbpfGpr_eq]
    rfl
  | ja off =>
    unfold fastEmitSbpfInsnAt emitSbpfInsnAt; dsimp only
    exact pushWordLE_eq_appendWordsLE_singleton _ _ _
      (by rw [fastB_toBitVec, bv_ofNat_u32_sub_eq_ofInt (by decide : 26 ≤ 32)])
  | jcc64Imm cond dst off imm =>
    unfold fastEmitSbpfInsnAt emitSbpfInsnAt; dsimp only
    by_cases h1 : (imm == 0 && cond == .eq) = true
    · simp only [h1, ↓reduceIte]
      exact pushWordLE_eq_appendWordsLE_singleton _ _ _
        (by rw [fastCbz64_toBitVec, fastSbpfGpr_eq, bv_ofNat_u32_sub_eq_ofInt (by decide : 19 ≤ 32)])
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (imm == 0 && cond == .ne) = true
      · simp only [h2, ↓reduceIte]
        exact pushWordLE_eq_appendWordsLE_singleton _ _ _
          (by rw [fastCbnz64_toBitVec, fastSbpfGpr_eq, bv_ofNat_u32_sub_eq_ofInt (by decide : 19 ≤ 32)])
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : (cond != .set) = true ∧ imm.toUInt32 < 4096
        · have h3' := (i32_in_imm12_iff imm).mp h3.2
          simp only [h3.1, h3.2, h3'.1, h3'.2, decide_true, Bool.and_self, ↓reduceIte,
            appendWordsLE_cons, appendWordsLE_nil]
          apply pushWordLE_congr _ (by
            rw [fastBcond_toBitVec, fastJmpCondToArmCond_eq, bv_ofNat_u32_sub_eq_ofInt (by decide : 19 ≤ 32)])
          exact pushWordLE_congr rfl (by
            rw [fastSubsImm64_toBitVec, fastSbpfGpr_eq, i32_imm12_toNat imm h3.2]; rfl)
        · have h3a : ((cond != .set) && decide (imm.toUInt32 < 4096)) = false := by
            by_cases a : (cond != .set) = true <;> by_cases b : imm.toUInt32 < 4096 <;> simp_all
          have h3b : (((cond != .set) && decide (0 ≤ imm.toInt)) && decide (imm.toInt < 4096)) = false := by
            by_cases a : (cond != .set) = true <;> by_cases b : 0 ≤ imm.toInt <;> by_cases c : imm.toInt < 4096
            · exact absurd ⟨a, (i32_in_imm12_iff imm).mpr ⟨b, c⟩⟩ h3
            all_goals simp_all
          simp only [h3a, h3b, Bool.false_eq_true, ↓reduceIte, appendWordsLE_append,
            appendWordsLE_cons, appendWordsLE_nil]
          rw [hb imm, lenMovImm64_eq xTmp1, fastEmitMovImm64_eq, bv_uTmp1]
          apply pushWordLE_congr _ (by
            rw [fastBcond_toBitVec, fastJmpCondToArmCond_eq, bv_ofNat_u32_sub_eq_ofInt (by decide : 19 ≤ 32)])
          apply pushWordLE_congr rfl
          by_cases hc : (cond == .set) = true
          · simp only [hc, ↓reduceIte]
            dsimp only [encodeTstReg64]
            rw [fastAndsReg64_toBitVec, fastSbpfGpr_eq, bv_uTmp1, bv_u5_31, bv_u2_0, bv_u6_0]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            dsimp only [encodeCmpReg64]
            rw [fastSubsReg64_toBitVec, fastSbpfGpr_eq, bv_uTmp1, bv_u5_31, bv_u2_0, bv_u6_0]
  | jcc64Reg cond dst src off =>
    unfold fastEmitSbpfInsnAt emitSbpfInsnAt; dsimp only
    simp only [appendWordsLE_cons, appendWordsLE_nil]
    apply pushWordLE_congr _ (by
      rw [fastBcond_toBitVec, fastJmpCondToArmCond_eq, bv_ofNat_u32_sub_eq_ofInt (by decide : 19 ≤ 32)])
    apply pushWordLE_congr rfl
    by_cases hc : (cond == .set) = true
    · simp only [hc, ↓reduceIte]
      dsimp only [encodeTstReg64]
      rw [fastAndsReg64_toBitVec, fastSbpfGpr_eq, fastSbpfGpr_eq, bv_u5_31, bv_u2_0, bv_u6_0]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      dsimp only [encodeCmpReg64]
      rw [fastSubsReg64_toBitVec, fastSbpfGpr_eq, fastSbpfGpr_eq, bv_u5_31, bv_u2_0, bv_u6_0]
  | jcc32Imm cond dst off imm =>
    unfold fastEmitSbpfInsnAt emitSbpfInsnAt; dsimp only
    by_cases h1 : (imm == 0 && cond == .eq) = true
    · simp only [h1, ↓reduceIte]
      exact pushWordLE_eq_appendWordsLE_singleton _ _ _
        (by rw [fastCbz32_toBitVec, fastSbpfGpr_eq, bv_ofNat_u32_sub_eq_ofInt (by decide : 19 ≤ 32)])
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (imm == 0 && cond == .ne) = true
      · simp only [h2, ↓reduceIte]
        exact pushWordLE_eq_appendWordsLE_singleton _ _ _
          (by rw [fastCbnz32_toBitVec, fastSbpfGpr_eq, bv_ofNat_u32_sub_eq_ofInt (by decide : 19 ≤ 32)])
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, appendWordsLE_append,
          appendWordsLE_cons, appendWordsLE_nil]
        rw [hb imm, lenMovImm64_eq xTmp1, fastEmitMovImm64_eq, bv_uTmp1]
        apply pushWordLE_congr _ (by
          rw [fastBcond_toBitVec, fastJmpCondToArmCond_eq, bv_ofNat_u32_sub_eq_ofInt (by decide : 19 ≤ 32)])
        apply pushWordLE_congr rfl
        by_cases hc : (cond == .set) = true
        · simp only [hc, ↓reduceIte]
          dsimp only [encodeTstReg32]
          rw [fastAndsReg32_toBitVec, fastSbpfGpr_eq, bv_uTmp1, bv_u5_31, bv_u2_0, bv_u6_0]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          dsimp only [encodeCmpReg32]
          rw [fastSubsReg32_toBitVec, fastSbpfGpr_eq, bv_uTmp1, bv_u5_31, bv_u2_0, bv_u6_0]
  | jcc32Reg cond dst src off =>
    unfold fastEmitSbpfInsnAt emitSbpfInsnAt; dsimp only
    simp only [appendWordsLE_cons, appendWordsLE_nil]
    apply pushWordLE_congr _ (by
      rw [fastBcond_toBitVec, fastJmpCondToArmCond_eq, bv_ofNat_u32_sub_eq_ofInt (by decide : 19 ≤ 32)])
    apply pushWordLE_congr rfl
    by_cases hc : (cond == .set) = true
    · simp only [hc, ↓reduceIte]
      dsimp only [encodeTstReg32]
      rw [fastAndsReg32_toBitVec, fastSbpfGpr_eq, fastSbpfGpr_eq, bv_u5_31, bv_u2_0, bv_u6_0]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      dsimp only [encodeCmpReg32]
      rw [fastSubsReg32_toBitVec, fastSbpfGpr_eq, fastSbpfGpr_eq, bv_u5_31, bv_u2_0, bv_u6_0]
  | callImm tgtPc =>
    exact fastEmitSbpfInsnAt_callImm buf ver hasCalls pc tgtPc curOff remInBlk pcMap ep divTrapOff accTrapOff
  | callSyscall hash =>
    exact fastEmitSbpfInsnAt_callSyscall buf ver hasCalls pc hash curOff remInBlk pcMap ep divTrapOff accTrapOff
  | callReg _ => rfl
  | exit =>
    cases hasCalls
    · unfold fastEmitSbpfInsnAt emitSbpfInsnAt; dsimp only
      simp only [Bool.not_false, ↓reduceIte, appendWordsLE_append]
      rw [fastEmitHaltPcWords_eq]
      exact pushWordLE_eq_appendWordsLE_singleton _ _ _
        (by rw [fastB_toBitVec, bv_ofNat_u32_sub_eq_ofInt (by decide : 26 ≤ 32)])
    · unfold fastEmitSbpfInsnAt emitSbpfInsnAt; dsimp only [ByteArray.pushWordLE]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, appendWordsLE_append,
        appendWordsLE_cons, appendWordsLE_nil]
      rw [fastEmitHaltPcWords_eq]
      apply pushWordLE_congr _ (by rw [fastRet_toBitVec]; rfl)
      apply pushWordLE_congr _ (by rw [fastB_toBitVec, bv_ofNat_u32_sub_eq_ofInt (by decide : 26 ≤ 32)])
      exact congrArg (appendWordsLE · _) (pushWordLE_congr rfl (by rw [fastCbnz64_toBitVec]; rfl))

/-! ### 4.5 Fused Branch & Optimized IR Op Streaming + Pass-1 Lengths -/

@[inline] def lenFusedBranchAt (ver : Sbpf.Version) (fb : FusedBranch) : Nat :=
  match fb with
  | .movJcc64Imm _ _ _ _ imm => lenMovImm64 (fastSext32To64 imm) + 3
  | .movJcc64Reg _ _ _ _ _   => 3
  | .movJcc32Imm _ _ _ _ imm => lenMovImm64 (fastSext32To64 imm) + 3
  | .movJcc32Reg _ _ _ _ _   => 3
  | .aluImmJcc64Imm op _ aluImm _ _ _ cmpImm =>
    1 + lenMovImm64 (fastSext32To64 aluImm) + lenAlu64Op ver op true + lenMovImm64 (fastSext32To64 cmpImm) + 3
  | .aluRegJcc64Imm op _ _ _ _ _ cmpImm =>
    1 + lenAlu64Op ver op false + lenMovImm64 (fastSext32To64 cmpImm) + 3
  | .aluImmJcc64Reg op _ aluImm _ _ _ _ =>
    1 + lenMovImm64 (fastSext32To64 aluImm) + lenAlu64Op ver op true + 3
  | .aluRegJcc64Reg op _ _ _ _ _ _ =>
    1 + lenAlu64Op ver op false + 3

def fastEmitFusedBranchAt (buf : ByteArray) (ver : Sbpf.Version)
    (fb : FusedBranch) (curOff : Nat) (pcMap : Array Nat) : ByteArray :=
  let relU (tgt fromOff : Nat) : UInt32 := tgt.toUInt32 - fromOff.toUInt32
  let emitCondJump64 (b : ByteArray) (cond : Sbpf.JmpCond) (lhs rhs : UInt32)
      (tgtPc fallPc off0 : Nat) : ByteArray :=
    let cmpW := if cond == .set then fastTstReg64 lhs rhs else fastCmpReg64 lhs rhs
    let tgtOff := pcMap[tgtPc]!
    let fallOff := pcMap[fallPc]!
    b |>.pushWordLE cmpW
      |>.pushWordLE (fastBcond (fastJmpCondToArmCond cond) (relU tgtOff (off0 + 1)))
      |>.pushWordLE (fastB (relU fallOff (off0 + 2)))
  let emitCondJump32 (b : ByteArray) (cond : Sbpf.JmpCond) (lhs rhs : UInt32)
      (tgtPc fallPc off0 : Nat) : ByteArray :=
    let cmpW := if cond == .set then fastTstReg32 lhs rhs else fastCmpReg32 lhs rhs
    let tgtOff := pcMap[tgtPc]!
    let fallOff := pcMap[fallPc]!
    b |>.pushWordLE cmpW
      |>.pushWordLE (fastBcond (fastJmpCondToArmCond cond) (relU tgtOff (off0 + 1)))
      |>.pushWordLE (fastB (relU fallOff (off0 + 2)))
  match fb with
  | .movJcc64Imm cond src tgt fall imm =>
    let immU := fastSext32To64 imm
    let buf := fastEmitMovImm64 buf uTmp1 immU
    emitCondJump64 buf cond (fastSbpfGpr src) uTmp1 tgt fall (curOff + lenMovImm64 immU)
  | .movJcc64Reg cond lhs rhs tgt fall =>
    emitCondJump64 buf cond (fastSbpfGpr lhs) (fastSbpfGpr rhs) tgt fall curOff
  | .movJcc32Imm cond src tgt fall imm =>
    let immU := fastSext32To64 imm
    let buf := fastEmitMovImm64 buf uTmp1 immU
    emitCondJump32 buf cond (fastSbpfGpr src) uTmp1 tgt fall (curOff + lenMovImm64 immU)
  | .movJcc32Reg cond lhs rhs tgt fall =>
    emitCondJump32 buf cond (fastSbpfGpr lhs) (fastSbpfGpr rhs) tgt fall curOff
  | .aluImmJcc64Imm op lhs aluImm cond tgt fall cmpImm =>
    let aU := fastSext32To64 aluImm
    let cU := fastSext32To64 cmpImm
    let preLen := 1 + lenMovImm64 aU + lenAlu64Op ver op true + lenMovImm64 cU
    let buf := pushWordLE buf (fastMovReg64 uTmp2 (fastSbpfGpr lhs))
    let buf := fastEmitMovImm64 buf uTmp1 aU
    let buf := fastEmitAlu64Op buf ver op true uTmp2 uTmp1 0
    let buf := fastEmitMovImm64 buf uTmp1 cU
    emitCondJump64 buf cond uTmp2 uTmp1 tgt fall (curOff + preLen)
  | .aluRegJcc64Imm op lhs rhs cond tgt fall cmpImm =>
    let cU := fastSext32To64 cmpImm
    let preLen := 1 + lenAlu64Op ver op false + lenMovImm64 cU
    let buf := pushWordLE buf (fastMovReg64 uTmp2 (fastSbpfGpr lhs))
    let buf := fastEmitAlu64Op buf ver op false uTmp2 (fastSbpfGpr rhs) 0
    let buf := fastEmitMovImm64 buf uTmp1 cU
    emitCondJump64 buf cond uTmp2 uTmp1 tgt fall (curOff + preLen)
  | .aluImmJcc64Reg op lhs aluImm cond rhs tgt fall =>
    let aU := fastSext32To64 aluImm
    let preLen := 1 + lenMovImm64 aU + lenAlu64Op ver op true
    let buf := pushWordLE buf (fastMovReg64 uTmp2 (fastSbpfGpr lhs))
    let buf := fastEmitMovImm64 buf uTmp1 aU
    let buf := fastEmitAlu64Op buf ver op true uTmp2 uTmp1 0
    emitCondJump64 buf cond uTmp2 (fastSbpfGpr rhs) tgt fall (curOff + preLen)
  | .aluRegJcc64Reg op lhs rhs1 cond rhs2 tgt fall =>
    let preLen := 1 + lenAlu64Op ver op false
    let buf := pushWordLE buf (fastMovReg64 uTmp2 (fastSbpfGpr lhs))
    let buf := fastEmitAlu64Op buf ver op false uTmp2 (fastSbpfGpr rhs1) 0
    emitCondJump64 buf cond uTmp2 (fastSbpfGpr rhs2) tgt fall (curOff + preLen)

theorem lenFusedBranchAt_eq (ver : Sbpf.Version) (fb : FusedBranch)
    (curOff : Nat) (pcMap : Array Nat) :
    lenFusedBranchAt ver fb = (emitFusedBranchAt ver fb curOff pcMap).length := by
  have hb : ∀ imm : Int32, fastSext32To64 imm = Sbpf.sext32To64 imm := fun imm => by
    rw [sext32To64_eq_fast]
  cases fb <;> unfold lenFusedBranchAt emitFusedBranchAt <;> dsimp only <;>
    simp only [hb, List.length_append, List.length_cons, List.length_nil,
      ← lenMovImm64_eq, ← lenAlu64Op_eq] <;> omega

theorem fastEmitFusedBranchAt_eq (buf : ByteArray) (ver : Sbpf.Version)
    (fb : FusedBranch) (curOff : Nat) (pcMap : Array Nat) :
    fastEmitFusedBranchAt buf ver fb curOff pcMap =
      appendWordsLE buf (emitFusedBranchAt ver fb curOff pcMap) := by
  have hb : ∀ imm : Int32, fastSext32To64 imm = Sbpf.sext32To64 imm := fun imm => by
    rw [sext32To64_eq_fast]
  have hcj64 : ∀ b (cond : Sbpf.JmpCond) (lhs rhs : UInt32) (tgtPc fallPc off0 : Nat),
      let cmpW := if cond == .set then fastTstReg64 lhs rhs else fastCmpReg64 lhs rhs
      pushWordLE (pushWordLE (pushWordLE b cmpW)
        (fastBcond (fastJmpCondToArmCond cond) (pcMap[tgtPc]!.toUInt32 - (off0 + 1).toUInt32)))
        (fastB (pcMap[fallPc]!.toUInt32 - (off0 + 2).toUInt32)) =
      appendWordsLE b [
        if cond == .set then encodeTstReg64 (BitVec.ofNat 5 lhs.toNat) (BitVec.ofNat 5 rhs.toNat)
        else encodeCmpReg64 (BitVec.ofNat 5 lhs.toNat) (BitVec.ofNat 5 rhs.toNat),
        encodeBcond (jmpCondToArmCond cond) (BitVec.ofInt 19 ((pcMap[tgtPc]! : Int) - ((off0 + 1 : Nat) : Int))),
        encodeB (BitVec.ofInt 26 ((pcMap[fallPc]! : Int) - ((off0 + 2 : Nat) : Int)))
      ] := by
    intro b cond lhs rhs tgtPc fallPc off0
    simp only [appendWordsLE_cons, appendWordsLE_nil]
    apply pushWordLE_congr _ (by rw [fastB_toBitVec, bv_ofNat_u32_sub_eq_ofInt (by decide : 26 ≤ 32)])
    apply pushWordLE_congr _ (by rw [fastBcond_toBitVec, fastJmpCondToArmCond_eq, bv_ofNat_u32_sub_eq_ofInt (by decide : 19 ≤ 32)])
    apply pushWordLE_congr rfl
    by_cases hc : (cond == .set) = true
    · simp only [hc, ↓reduceIte]
      dsimp only [encodeTstReg64]
      rw [fastAndsReg64_toBitVec, bv_u5_31, bv_u2_0, bv_u6_0]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      dsimp only [encodeCmpReg64]
      rw [fastSubsReg64_toBitVec, bv_u5_31, bv_u2_0, bv_u6_0]
  have hcj32 : ∀ b (cond : Sbpf.JmpCond) (lhs rhs : UInt32) (tgtPc fallPc off0 : Nat),
      let cmpW := if cond == .set then fastTstReg32 lhs rhs else fastCmpReg32 lhs rhs
      pushWordLE (pushWordLE (pushWordLE b cmpW)
        (fastBcond (fastJmpCondToArmCond cond) (pcMap[tgtPc]!.toUInt32 - (off0 + 1).toUInt32)))
        (fastB (pcMap[fallPc]!.toUInt32 - (off0 + 2).toUInt32)) =
      appendWordsLE b [
        if cond == .set then encodeTstReg32 (BitVec.ofNat 5 lhs.toNat) (BitVec.ofNat 5 rhs.toNat)
        else encodeCmpReg32 (BitVec.ofNat 5 lhs.toNat) (BitVec.ofNat 5 rhs.toNat),
        encodeBcond (jmpCondToArmCond cond) (BitVec.ofInt 19 ((pcMap[tgtPc]! : Int) - ((off0 + 1 : Nat) : Int))),
        encodeB (BitVec.ofInt 26 ((pcMap[fallPc]! : Int) - ((off0 + 2 : Nat) : Int)))
      ] := by
    intro b cond lhs rhs tgtPc fallPc off0
    simp only [appendWordsLE_cons, appendWordsLE_nil]
    apply pushWordLE_congr _ (by rw [fastB_toBitVec, bv_ofNat_u32_sub_eq_ofInt (by decide : 26 ≤ 32)])
    apply pushWordLE_congr _ (by rw [fastBcond_toBitVec, fastJmpCondToArmCond_eq, bv_ofNat_u32_sub_eq_ofInt (by decide : 19 ≤ 32)])
    apply pushWordLE_congr rfl
    by_cases hc : (cond == .set) = true
    · simp only [hc, ↓reduceIte]
      dsimp only [encodeTstReg32]
      rw [fastAndsReg32_toBitVec, bv_u5_31, bv_u2_0, bv_u6_0]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      dsimp only [encodeCmpReg32]
      rw [fastSubsReg32_toBitVec, bv_u5_31, bv_u2_0, bv_u6_0]
  have hmov2 : ∀ (b : ByteArray) (r : Reg),
      pushWordLE b (fastMovReg64 uTmp2 (fastSbpfGpr r)) =
        appendWordsLE b [encodeMovReg64 xTmp2 (sbpfGpr r.toNat)] := fun b r =>
    pushWordLE_eq_appendWordsLE_singleton _ _ _ (by
      dsimp only [encodeMovReg64]; rw [fastOrrReg64_toBitVec, fastSbpfGpr_eq, bv_uTmp2, bv_u5_31, bv_u2_0, bv_u6_0])
  have halu0 : ∀ (b : ByteArray) (op : Sbpf.AluOp) (isImm : Bool) (rsrc : UInt32),
      fastEmitAlu64Op b ver op isImm uTmp2 rsrc 0 =
        appendWordsLE b (emitAlu64Op ver op isImm xTmp2 (BitVec.ofNat 5 rsrc.toNat) 0) := fun b op isImm rsrc => by
    have h := fastEmitAlu64Op_eq b ver op isImm uTmp2 rsrc 0
    rw [bv_uTmp2] at h
    exact h
  cases fb with
  | movJcc64Imm cond src tgt fall imm =>
    unfold fastEmitFusedBranchAt emitFusedBranchAt; dsimp only [ByteArray.pushWordLE]
    simp only [hb, appendWordsLE_append]
    rw [lenMovImm64_eq xTmp1, fastEmitMovImm64_eq, bv_uTmp1, hcj64, fastSbpfGpr_eq, bv_uTmp1]
  | movJcc64Reg cond lhs rhs tgt fall =>
    unfold fastEmitFusedBranchAt emitFusedBranchAt; dsimp only [ByteArray.pushWordLE]
    rw [hcj64, fastSbpfGpr_eq, fastSbpfGpr_eq]
  | movJcc32Imm cond src tgt fall imm =>
    unfold fastEmitFusedBranchAt emitFusedBranchAt; dsimp only [ByteArray.pushWordLE]
    simp only [hb, appendWordsLE_append]
    rw [lenMovImm64_eq xTmp1, fastEmitMovImm64_eq, bv_uTmp1, hcj32, fastSbpfGpr_eq, bv_uTmp1]
  | movJcc32Reg cond lhs rhs tgt fall =>
    unfold fastEmitFusedBranchAt emitFusedBranchAt; dsimp only [ByteArray.pushWordLE]
    rw [hcj32, fastSbpfGpr_eq, fastSbpfGpr_eq]
  | aluImmJcc64Imm op lhs aluImm cond tgt fall cmpImm =>
    unfold fastEmitFusedBranchAt emitFusedBranchAt; dsimp only [ByteArray.pushWordLE]
    simp only [hb, appendWordsLE_append, List.length_append, List.length_cons, List.length_nil]
    rw [lenMovImm64_eq xTmp1, lenMovImm64_eq xTmp1, lenAlu64Op_eq ver op true xTmp2 xTmp1 0,
        hmov2, fastEmitMovImm64_eq, halu0, fastEmitMovImm64_eq, bv_uTmp1, hcj64, bv_uTmp2, bv_uTmp1]
  | aluRegJcc64Imm op lhs rhs cond tgt fall cmpImm =>
    unfold fastEmitFusedBranchAt emitFusedBranchAt; dsimp only [ByteArray.pushWordLE]
    simp only [hb, appendWordsLE_append, List.length_append, List.length_cons, List.length_nil]
    rw [lenMovImm64_eq xTmp1, lenAlu64Op_eq ver op false xTmp2 (sbpfGpr rhs.toNat) 0,
        hmov2, halu0, fastSbpfGpr_eq, fastEmitMovImm64_eq, bv_uTmp1, hcj64, bv_uTmp2, bv_uTmp1]
  | aluImmJcc64Reg op lhs aluImm cond rhs tgt fall =>
    unfold fastEmitFusedBranchAt emitFusedBranchAt; dsimp only [ByteArray.pushWordLE]
    simp only [hb, appendWordsLE_append, List.length_append, List.length_cons, List.length_nil]
    rw [lenMovImm64_eq xTmp1, lenAlu64Op_eq ver op true xTmp2 xTmp1 0,
        hmov2, fastEmitMovImm64_eq, halu0, bv_uTmp1, hcj64, bv_uTmp2, fastSbpfGpr_eq]
  | aluRegJcc64Reg op lhs rhs1 cond rhs2 tgt fall =>
    unfold fastEmitFusedBranchAt emitFusedBranchAt; dsimp only [ByteArray.pushWordLE]
    simp only [appendWordsLE_append, List.length_append, List.length_cons, List.length_nil]
    rw [lenAlu64Op_eq ver op false xTmp2 (sbpfGpr rhs1.toNat) 0,
        hmov2, halu0, fastSbpfGpr_eq, hcj64, bv_uTmp2, fastSbpfGpr_eq]

/-! ### 4.6 Optimized IR Op Lengths & Single-Buffer Streaming (`fastEmitIrOpAt`, `fastEmitIrOpHotAt`) -/

@[inline] def lenCuCheck (cost : Nat) : Nat :=
  if cost == 0 then 0 else if cost == 1 then 4 else 8

@[inline] def lenIrCuCheck (cost : Nat) : Nat :=
  if cost == 0 then 3 else if cost == 1 then 7 else 14

@[inline] def fastEmitCuCheck (buf : ByteArray) (cost curOff oocOff : Nat) : ByteArray :=
  let relU (tgt fromOff : Nat) : UInt32 := tgt.toUInt32 - fromOff.toUInt32
  if cost == 0 then buf
  else if cost == 1 then
    buf |>.pushWordLE (fastCmpImm64 uCu 0)
        |>.pushWordLE (fastBcond FastCond.gt 2)
        |>.pushWordLE (fastB (relU oocOff (curOff + 2)))
        |>.pushWordLE (fastSubImm64 uCu uCu 1 0)
  else
    buf |>.pushWordLE (fastCmpImm64 uCu 0)
        |>.pushWordLE (fastBcond FastCond.gt 2)
        |>.pushWordLE (fastB (relU oocOff (curOff + 2)))
        |>.pushWordLE (fastCmpImm64 uCu cost.toUInt32)
        |>.pushWordLE (fastBcond FastCond.ge 3)
        |>.pushWordLE (fastMovz64 uCu 0 0)
        |>.pushWordLE (fastB (relU oocOff (curOff + 6)))
        |>.pushWordLE (fastSubImm64 uCu uCu cost.toUInt32 0)

@[inline] def fastEmitIrCuCheck (buf : ByteArray) (pc cost curOff oocOff : Nat) : ByteArray :=
  let relU (tgt fromOff : Nat) : UInt32 := tgt.toUInt32 - fromOff.toUInt32
  let buf := fastEmitHaltPcWords buf pc
  let c0 := curOff + 3
  if cost == 0 then buf
  else if cost == 1 then
    buf |>.pushWordLE (fastCmpImm64 uCu 0)
        |>.pushWordLE (fastBcond FastCond.gt 2)
        |>.pushWordLE (fastB (relU oocOff (c0 + 2)))
        |>.pushWordLE (fastSubImm64 uCu uCu 1 0)
  else
    let buf := buf
      |>.pushWordLE (fastCmpImm64 uCu 0)
      |>.pushWordLE (fastBcond FastCond.gt 2)
      |>.pushWordLE (fastB (relU oocOff (c0 + 2)))
      |>.pushWordLE (fastCmpImm64 uCu cost.toUInt32)
      |>.pushWordLE (fastBcond FastCond.ge 6)
      |>.pushWordLE (fastMovz64 uCu 0 0)
    let buf := fastEmitHaltPcWords buf (pc + 1)
    buf |>.pushWordLE (fastB (relU oocOff (c0 + 9)))
        |>.pushWordLE (fastSubImm64 uCu uCu cost.toUInt32 0)

@[inline] def lenIrOpAt (ver : Sbpf.Version) (hasCalls : Bool) (op : IrOp)
    (activeWin : Option (Reg × Int × Bool)) (activeSWin : Option (Int × Bool)) : Nat :=
  let fastWrap (ok : Bool) (fLen sLen : Nat) : Nat :=
    if ok then 1 + fLen + 1 + sLen else sLen
  match op with
  | .sbpf insn => 7 + lenSbpfInsnAt ver hasCalls insn
  | .nop cost => lenIrCuCheck cost
  | .fusedCmpBranch fb cost => lenIrCuCheck cost + lenFusedBranchAt ver fb
  | .checkedWindow base minOff span writable body =>
    let chkLen := lenWindowCheck minOff span writable false
    let bodyLen := match body with
      | .load w _ b off =>
        let ok := b == base && decide (minOff ≤ off.toInt)
        let delta := (off.toInt - minOff).toNat
        fastWrap ok (lenHostLoad w delta) (lenMemTranslate false off + lenHostLoad w 0)
      | .storeReg w b _ off =>
        let ok := b == base && writable && decide (minOff ≤ off.toInt)
        let delta := (off.toInt - minOff).toNat
        fastWrap ok (lenHostStore w delta) (lenMemTranslate true off + lenHostStore w 0)
      | .storeImm w b off imm =>
        let ok := b == base && writable && decide (minOff ≤ off.toInt)
        let delta := (off.toInt - minOff).toNat
        let mLen := lenMovImm64 (fastSext32To64 imm)
        fastWrap ok (mLen + lenHostStore w delta) (lenMemTranslate true off + mLen + lenHostStore w 0)
    7 + chkLen + bodyLen
  | .fastMemLoad w _ base off =>
    let (ok, delta) := match activeWin with
      | some (b, minOff, _) => (b == base && decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    7 + fastWrap ok (lenHostLoad w delta) (lenMemTranslate false off + lenHostLoad w 0)
  | .fastMemStoreReg w base _ off =>
    let (ok, delta) := match activeWin with
      | some (b, minOff, wr) => (b == base && wr && decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    7 + fastWrap ok (lenHostStore w delta) (lenMemTranslate true off + lenHostStore w 0)
  | .fastMemStoreImm w base off imm =>
    let (ok, delta) := match activeWin with
      | some (b, minOff, wr) => (b == base && wr && decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    let mLen := lenMovImm64 (fastSext32To64 imm)
    7 + fastWrap ok (mLen + lenHostStore w delta) (lenMemTranslate true off + mLen + lenHostStore w 0)
  | .frameBump delta minOff span writable =>
    7 + lenAluInsn ver (.alu64Imm .add 10 delta) + lenWindowCheck minOff span writable true
  | .fastStackLoad w _ off =>
    let (ok, delta) := match activeSWin with
      | some (minOff, _) => (decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    7 + fastWrap ok (lenHostLoad w delta) (lenMemTranslate false off + lenHostLoad w 0)
  | .fastStackStoreReg w _ off =>
    let (ok, delta) := match activeSWin with
      | some (minOff, wr) => (wr && decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    7 + fastWrap ok (lenHostStore w delta) (lenMemTranslate true off + lenHostStore w 0)
  | .fastStackStoreImm w off imm =>
    let (ok, delta) := match activeSWin with
      | some (minOff, wr) => (wr && decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    let mLen := lenMovImm64 (fastSext32To64 imm)
    7 + fastWrap ok (mLen + lenHostStore w delta) (lenMemTranslate true off + mLen + lenHostStore w 0)

def fastEmitIrOpAt (buf : ByteArray) (ver : Sbpf.Version) (hasCalls : Bool)
    (pc : Nat) (op : IrOp) (curOff : Nat) (pcMap : Array Nat) (ep : EpilogueOffs)
    (activeWin : Option (Reg × Int × Bool)) (activeSWin : Option (Int × Bool)) : ByteArray :=
  let relU (tgt fromOff : Nat) : UInt32 := tgt.toUInt32 - fromOff.toUInt32
  match op with
  | .sbpf insn =>
    let buf := fastEmitIrCuCheck buf pc 1 curOff ep.outOfCompute
    fastEmitSbpfInsnAt buf ver hasCalls pc insn (curOff + 7) pcMap ep ep.divByZero ep.accessViolation
  | .nop cost =>
    fastEmitIrCuCheck buf pc cost curOff ep.outOfCompute
  | .fusedCmpBranch fb cost =>
    let cuLen := lenIrCuCheck cost
    let buf := fastEmitIrCuCheck buf pc cost curOff ep.outOfCompute
    fastEmitFusedBranchAt buf ver fb (curOff + cuLen) pcMap
  | .checkedWindow base minOff span writable body =>
    let buf := fastEmitIrCuCheck buf pc 1 curOff ep.outOfCompute
    let chkLen := lenWindowCheck minOff span writable false
    let buf := fastEmitWindowCheck buf ver uWin (fastSbpfGpr base) minOff span writable false
    let off1 := curOff + 7 + chkLen
    match body with
    | .load w dst b off =>
      let ok := b == base && decide (minOff ≤ off.toInt)
      let delta := (off.toInt - minOff).toNat
      let fLen := lenHostLoad w delta
      let sLen := lenMemTranslate false off + lenHostLoad w 0
      if ok then
        let buf := pushWordLE buf (fastCbz64 uWin (fLen + 2).toUInt32)
        let buf := fastEmitHostLoad buf w (fastSbpfGpr dst) uWin delta
        let buf := pushWordLE buf (fastB (sLen + 1).toUInt32)
        let buf := fastEmitMemTranslate buf ver w false (fastSbpfGpr b) off (relU ep.accessViolation (off1 + 1 + fLen + 1))
        fastEmitHostLoad buf w (fastSbpfGpr dst) uTmp1 0
      else
        let buf := fastEmitMemTranslate buf ver w false (fastSbpfGpr b) off (relU ep.accessViolation off1)
        fastEmitHostLoad buf w (fastSbpfGpr dst) uTmp1 0
    | .storeReg w b src off =>
      let ok := b == base && writable && decide (minOff ≤ off.toInt)
      let delta := (off.toInt - minOff).toNat
      let fLen := lenHostStore w delta
      let sLen := lenMemTranslate true off + lenHostStore w 0
      if ok then
        let buf := pushWordLE buf (fastCbz64 uWin (fLen + 2).toUInt32)
        let buf := fastEmitHostStore buf w (fastSbpfGpr src) uWin delta
        let buf := pushWordLE buf (fastB (sLen + 1).toUInt32)
        let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr b) off (relU ep.accessViolation (off1 + 1 + fLen + 1))
        fastEmitHostStore buf w (fastSbpfGpr src) uTmp1 0
      else
        let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr b) off (relU ep.accessViolation off1)
        fastEmitHostStore buf w (fastSbpfGpr src) uTmp1 0
    | .storeImm w b off imm =>
      let ok := b == base && writable && decide (minOff ≤ off.toInt)
      let delta := (off.toInt - minOff).toNat
      let immU := fastSext32To64 imm
      let mLen := lenMovImm64 immU
      let fLen := mLen + lenHostStore w delta
      let sLen := lenMemTranslate true off + mLen + lenHostStore w 0
      if ok then
        let buf := pushWordLE buf (fastCbz64 uWin (fLen + 2).toUInt32)
        let buf := fastEmitMovImm64 buf uTmp2 immU
        let buf := fastEmitHostStore buf w uTmp2 uWin delta
        let buf := pushWordLE buf (fastB (sLen + 1).toUInt32)
        let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr b) off (relU ep.accessViolation (off1 + 1 + fLen + 1))
        let buf := fastEmitMovImm64 buf uTmp2 immU
        fastEmitHostStore buf w uTmp2 uTmp1 0
      else
        let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr b) off (relU ep.accessViolation off1)
        let buf := fastEmitMovImm64 buf uTmp2 immU
        fastEmitHostStore buf w uTmp2 uTmp1 0
  | .fastMemLoad w dst base off =>
    let buf := fastEmitIrCuCheck buf pc 1 curOff ep.outOfCompute
    let off1 := curOff + 7
    let (ok, delta) := match activeWin with
      | some (b, minOff, _) => (b == base && decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    if ok then
      let fLen := lenHostLoad w delta
      let sLen := lenMemTranslate false off + lenHostLoad w 0
      let buf := pushWordLE buf (fastCbz64 uWin (fLen + 2).toUInt32)
      let buf := fastEmitHostLoad buf w (fastSbpfGpr dst) uWin delta
      let buf := pushWordLE buf (fastB (sLen + 1).toUInt32)
      let buf := fastEmitMemTranslate buf ver w false (fastSbpfGpr base) off (relU ep.accessViolation (off1 + 1 + fLen + 1))
      fastEmitHostLoad buf w (fastSbpfGpr dst) uTmp1 0
    else
      let buf := fastEmitMemTranslate buf ver w false (fastSbpfGpr base) off (relU ep.accessViolation off1)
      fastEmitHostLoad buf w (fastSbpfGpr dst) uTmp1 0
  | .fastMemStoreReg w base src off =>
    let buf := fastEmitIrCuCheck buf pc 1 curOff ep.outOfCompute
    let off1 := curOff + 7
    let (ok, delta) := match activeWin with
      | some (b, minOff, wr) => (b == base && wr && decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    if ok then
      let fLen := lenHostStore w delta
      let sLen := lenMemTranslate true off + lenHostStore w 0
      let buf := pushWordLE buf (fastCbz64 uWin (fLen + 2).toUInt32)
      let buf := fastEmitHostStore buf w (fastSbpfGpr src) uWin delta
      let buf := pushWordLE buf (fastB (sLen + 1).toUInt32)
      let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr base) off (relU ep.accessViolation (off1 + 1 + fLen + 1))
      fastEmitHostStore buf w (fastSbpfGpr src) uTmp1 0
    else
      let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr base) off (relU ep.accessViolation off1)
      fastEmitHostStore buf w (fastSbpfGpr src) uTmp1 0
  | .fastMemStoreImm w base off imm =>
    let buf := fastEmitIrCuCheck buf pc 1 curOff ep.outOfCompute
    let off1 := curOff + 7
    let (ok, delta) := match activeWin with
      | some (b, minOff, wr) => (b == base && wr && decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    let immU := fastSext32To64 imm
    let mLen := lenMovImm64 immU
    if ok then
      let fLen := mLen + lenHostStore w delta
      let sLen := lenMemTranslate true off + mLen + lenHostStore w 0
      let buf := pushWordLE buf (fastCbz64 uWin (fLen + 2).toUInt32)
      let buf := fastEmitMovImm64 buf uTmp2 immU
      let buf := fastEmitHostStore buf w uTmp2 uWin delta
      let buf := pushWordLE buf (fastB (sLen + 1).toUInt32)
      let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr base) off (relU ep.accessViolation (off1 + 1 + fLen + 1))
      let buf := fastEmitMovImm64 buf uTmp2 immU
      fastEmitHostStore buf w uTmp2 uTmp1 0
    else
      let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr base) off (relU ep.accessViolation off1)
      let buf := fastEmitMovImm64 buf uTmp2 immU
      fastEmitHostStore buf w uTmp2 uTmp1 0
  | .frameBump delta minOff span writable =>
    let buf := fastEmitIrCuCheck buf pc 1 curOff ep.outOfCompute
    let buf := fastEmitAluInsn buf ver (.alu64Imm .add 10 delta) 0
    fastEmitWindowCheck buf ver uSWin (fastSbpfGpr 10) minOff span writable true
  | .fastStackLoad w dst off =>
    let buf := fastEmitIrCuCheck buf pc 1 curOff ep.outOfCompute
    let off1 := curOff + 7
    let (ok, delta) := match activeSWin with
      | some (minOff, _) => (decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    if ok then
      let fLen := lenHostLoad w delta
      let sLen := lenMemTranslate false off + lenHostLoad w 0
      let buf := pushWordLE buf (fastCbz64 uSWin (fLen + 2).toUInt32)
      let buf := fastEmitHostLoad buf w (fastSbpfGpr dst) uSWin delta
      let buf := pushWordLE buf (fastB (sLen + 1).toUInt32)
      let buf := fastEmitMemTranslate buf ver w false (fastSbpfGpr 10) off (relU ep.accessViolation (off1 + 1 + fLen + 1))
      fastEmitHostLoad buf w (fastSbpfGpr dst) uTmp1 0
    else
      let buf := fastEmitMemTranslate buf ver w false (fastSbpfGpr 10) off (relU ep.accessViolation off1)
      fastEmitHostLoad buf w (fastSbpfGpr dst) uTmp1 0
  | .fastStackStoreReg w src off =>
    let buf := fastEmitIrCuCheck buf pc 1 curOff ep.outOfCompute
    let off1 := curOff + 7
    let (ok, delta) := match activeSWin with
      | some (minOff, wr) => (wr && decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    if ok then
      let fLen := lenHostStore w delta
      let sLen := lenMemTranslate true off + lenHostStore w 0
      let buf := pushWordLE buf (fastCbz64 uSWin (fLen + 2).toUInt32)
      let buf := fastEmitHostStore buf w (fastSbpfGpr src) uSWin delta
      let buf := pushWordLE buf (fastB (sLen + 1).toUInt32)
      let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr 10) off (relU ep.accessViolation (off1 + 1 + fLen + 1))
      fastEmitHostStore buf w (fastSbpfGpr src) uTmp1 0
    else
      let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr 10) off (relU ep.accessViolation off1)
      fastEmitHostStore buf w (fastSbpfGpr src) uTmp1 0
  | .fastStackStoreImm w off imm =>
    let buf := fastEmitIrCuCheck buf pc 1 curOff ep.outOfCompute
    let off1 := curOff + 7
    let (ok, delta) := match activeSWin with
      | some (minOff, wr) => (wr && decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    let immU := fastSext32To64 imm
    let mLen := lenMovImm64 immU
    if ok then
      let fLen := mLen + lenHostStore w delta
      let sLen := lenMemTranslate true off + mLen + lenHostStore w 0
      let buf := pushWordLE buf (fastCbz64 uSWin (fLen + 2).toUInt32)
      let buf := fastEmitMovImm64 buf uTmp2 immU
      let buf := fastEmitHostStore buf w uTmp2 uSWin delta
      let buf := pushWordLE buf (fastB (sLen + 1).toUInt32)
      let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr 10) off (relU ep.accessViolation (off1 + 1 + fLen + 1))
      let buf := fastEmitMovImm64 buf uTmp2 immU
      fastEmitHostStore buf w uTmp2 uTmp1 0
    else
      let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr 10) off (relU ep.accessViolation off1)
      let buf := fastEmitMovImm64 buf uTmp2 immU
      fastEmitHostStore buf w uTmp2 uTmp1 0

/-- Exact Pass-1 `(hotLen, coldLen)` word counts for `emitIrOpHotAt` with zero allocations. -/
@[inline] def lenIrOpHotAt (ver : Sbpf.Version) (hasCalls : Bool) (op : IrOp)
    (activeWin : Option (Reg × Int × Bool)) (activeSWin : Option (Int × Bool)) : Nat × Nat :=
  let ool (ok : Bool) (preLen fLen sLen : Nat) : Nat × Nat :=
    if ok then (preLen + 1 + fLen, sLen + 1) else (preLen + sLen, 0)
  match op with
  | .nop _ => (0, 0)
  | .sbpf insn => (lenSbpfInsnAt ver hasCalls insn, 0)
  | .fusedCmpBranch fb _ => (lenFusedBranchAt ver fb, 0)
  | .checkedWindow base minOff span writable body =>
    let chkLen := lenWindowCheck minOff span writable false
    match body with
    | .load w _ b off =>
      let ok := b == base && decide (minOff ≤ off.toInt)
      let delta := (off.toInt - minOff).toNat
      ool ok chkLen (lenHostLoad w delta) (lenMemTranslate false off + lenHostLoad w 0)
    | .storeReg w b _ off =>
      let ok := b == base && writable && decide (minOff ≤ off.toInt)
      let delta := (off.toInt - minOff).toNat
      ool ok chkLen (lenHostStore w delta) (lenMemTranslate true off + lenHostStore w 0)
    | .storeImm w b off imm =>
      let ok := b == base && writable && decide (minOff ≤ off.toInt)
      let delta := (off.toInt - minOff).toNat
      let mLen := lenMovImm64 (fastSext32To64 imm)
      ool ok chkLen (mLen + lenHostStore w delta) (lenMemTranslate true off + mLen + lenHostStore w 0)
  | .fastMemLoad w _ base off =>
    let (ok, delta) := match activeWin with
      | some (b, minOff, _) => (b == base && decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    ool ok 0 (lenHostLoad w delta) (lenMemTranslate false off + lenHostLoad w 0)
  | .fastMemStoreReg w base _ off =>
    let (ok, delta) := match activeWin with
      | some (b, minOff, wr) => (b == base && wr && decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    ool ok 0 (lenHostStore w delta) (lenMemTranslate true off + lenHostStore w 0)
  | .fastMemStoreImm w base off imm =>
    let (ok, delta) := match activeWin with
      | some (b, minOff, wr) => (b == base && wr && decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    let mLen := lenMovImm64 (fastSext32To64 imm)
    ool ok 0 (mLen + lenHostStore w delta) (lenMemTranslate true off + mLen + lenHostStore w 0)
  | .frameBump delta minOff span writable =>
    (lenAluInsn ver (.alu64Imm .add 10 delta) + lenWindowCheck minOff span writable true, 0)
  | .fastStackLoad w _ off =>
    let (ok, delta) := match activeSWin with
      | some (minOff, _) => (decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    ool ok 0 (lenHostLoad w delta) (lenMemTranslate false off + lenHostLoad w 0)
  | .fastStackStoreReg w _ off =>
    let (ok, delta) := match activeSWin with
      | some (minOff, wr) => (wr && decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    ool ok 0 (lenHostStore w delta) (lenMemTranslate true off + lenHostStore w 0)
  | .fastStackStoreImm w off imm =>
    let (ok, delta) := match activeSWin with
      | some (minOff, wr) => (wr && decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    let mLen := lenMovImm64 (fastSext32To64 imm)
    ool ok 0 (mLen + lenHostStore w delta) (lenMemTranslate true off + mLen + lenHostStore w 0)

/-- Emit ONLY the hot-path portion of an `IrOp` directly into `buf` (zero intermediate buffer). -/
def fastEmitIrOpHotOnly (buf : ByteArray) (ver : Sbpf.Version) (hasCalls : Bool)
    (pc : Nat) (op : IrOp) (curOff coldStubOff : Nat) (pcMap : Array Nat) (ep : EpilogueOffs)
    (divTrapOff accTrapOff : Nat)
    (activeWin : Option (Reg × Int × Bool)) (activeSWin : Option (Int × Bool)) : ByteArray :=
  let relU (tgt fromOff : Nat) : UInt32 := tgt.toUInt32 - fromOff.toUInt32
  match op with
  | .nop _ => buf
  | .sbpf insn =>
    fastEmitSbpfInsnAt buf ver hasCalls pc insn curOff pcMap ep divTrapOff accTrapOff
  | .fusedCmpBranch fb _ =>
    fastEmitFusedBranchAt buf ver fb curOff pcMap
  | .checkedWindow base minOff span writable body =>
    let chkLen := lenWindowCheck minOff span writable false
    let buf := fastEmitWindowCheck buf ver uWin (fastSbpfGpr base) minOff span writable false
    let cbzOff := curOff + chkLen
    match body with
    | .load w dst b off =>
      if b == base && decide (minOff ≤ off.toInt) then
        let buf := pushWordLE buf (fastCbz64 uWin (relU coldStubOff cbzOff))
        fastEmitHostLoad buf w (fastSbpfGpr dst) uWin (off.toInt - minOff).toNat
      else
        let buf := fastEmitMemTranslate buf ver w false (fastSbpfGpr b) off (relU accTrapOff cbzOff)
        fastEmitHostLoad buf w (fastSbpfGpr dst) uTmp1 0
    | .storeReg w b src off =>
      if b == base && writable && decide (minOff ≤ off.toInt) then
        let buf := pushWordLE buf (fastCbz64 uWin (relU coldStubOff cbzOff))
        fastEmitHostStore buf w (fastSbpfGpr src) uWin (off.toInt - minOff).toNat
      else
        let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr b) off (relU accTrapOff cbzOff)
        fastEmitHostStore buf w (fastSbpfGpr src) uTmp1 0
    | .storeImm w b off imm =>
      let immU := fastSext32To64 imm
      if b == base && writable && decide (minOff ≤ off.toInt) then
        let buf := pushWordLE buf (fastCbz64 uWin (relU coldStubOff cbzOff))
        let buf := fastEmitMovImm64 buf uTmp2 immU
        fastEmitHostStore buf w uTmp2 uWin (off.toInt - minOff).toNat
      else
        let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr b) off (relU accTrapOff cbzOff)
        let buf := fastEmitMovImm64 buf uTmp2 immU
        fastEmitHostStore buf w uTmp2 uTmp1 0
  | .fastMemLoad w dst base off =>
    let (ok, delta) := match activeWin with
      | some (b, minOff, _) => (b == base && decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    if ok then
      let buf := pushWordLE buf (fastCbz64 uWin (relU coldStubOff curOff))
      fastEmitHostLoad buf w (fastSbpfGpr dst) uWin delta
    else
      let buf := fastEmitMemTranslate buf ver w false (fastSbpfGpr base) off (relU accTrapOff curOff)
      fastEmitHostLoad buf w (fastSbpfGpr dst) uTmp1 0
  | .fastMemStoreReg w base src off =>
    let (ok, delta) := match activeWin with
      | some (b, minOff, wr) => (b == base && wr && decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    if ok then
      let buf := pushWordLE buf (fastCbz64 uWin (relU coldStubOff curOff))
      fastEmitHostStore buf w (fastSbpfGpr src) uWin delta
    else
      let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr base) off (relU accTrapOff curOff)
      fastEmitHostStore buf w (fastSbpfGpr src) uTmp1 0
  | .fastMemStoreImm w base off imm =>
    let (ok, delta) := match activeWin with
      | some (b, minOff, wr) => (b == base && wr && decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    let immU := fastSext32To64 imm
    if ok then
      let buf := pushWordLE buf (fastCbz64 uWin (relU coldStubOff curOff))
      let buf := fastEmitMovImm64 buf uTmp2 immU
      fastEmitHostStore buf w uTmp2 uWin delta
    else
      let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr base) off (relU accTrapOff curOff)
      let buf := fastEmitMovImm64 buf uTmp2 immU
      fastEmitHostStore buf w uTmp2 uTmp1 0
  | .frameBump delta minOff span writable =>
    let buf := fastEmitAluInsn buf ver (.alu64Imm .add 10 delta) 0
    fastEmitWindowCheck buf ver uSWin (fastSbpfGpr 10) minOff span writable true
  | .fastStackLoad w dst off =>
    let (ok, delta) := match activeSWin with
      | some (minOff, _) => (decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    if ok then
      let buf := pushWordLE buf (fastCbz64 uSWin (relU coldStubOff curOff))
      fastEmitHostLoad buf w (fastSbpfGpr dst) uSWin delta
    else
      let buf := fastEmitMemTranslate buf ver w false (fastSbpfGpr 10) off (relU accTrapOff curOff)
      fastEmitHostLoad buf w (fastSbpfGpr dst) uTmp1 0
  | .fastStackStoreReg w src off =>
    let (ok, delta) := match activeSWin with
      | some (minOff, wr) => (wr && decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    if ok then
      let buf := pushWordLE buf (fastCbz64 uSWin (relU coldStubOff curOff))
      fastEmitHostStore buf w (fastSbpfGpr src) uSWin delta
    else
      let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr 10) off (relU accTrapOff curOff)
      fastEmitHostStore buf w (fastSbpfGpr src) uTmp1 0
  | .fastStackStoreImm w off imm =>
    let (ok, delta) := match activeSWin with
      | some (minOff, wr) => (wr && decide (minOff ≤ off.toInt), (off.toInt - minOff).toNat)
      | none => (false, 0)
    let immU := fastSext32To64 imm
    if ok then
      let buf := pushWordLE buf (fastCbz64 uSWin (relU coldStubOff curOff))
      let buf := fastEmitMovImm64 buf uTmp2 immU
      fastEmitHostStore buf w uTmp2 uSWin delta
    else
      let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr 10) off (relU accTrapOff curOff)
      let buf := fastEmitMovImm64 buf uTmp2 immU
      fastEmitHostStore buf w uTmp2 uTmp1 0

/-- Emit ONLY the out-of-line cold window-miss stub for an `IrOp` directly into `buf`. -/
def fastEmitIrOpColdOnly (buf : ByteArray) (ver : Sbpf.Version)
    (op : IrOp) (curOff coldStubOff accTrapOff : Nat)
    (activeWin : Option (Reg × Int × Bool)) (activeSWin : Option (Int × Bool)) : ByteArray :=
  let relU (tgt fromOff : Nat) : UInt32 := tgt.toUInt32 - fromOff.toUInt32
  match op with
  | .checkedWindow base minOff span writable body =>
    let chkLen := lenWindowCheck minOff span writable false
    let cbzOff := curOff + chkLen
    match body with
    | .load w dst b off =>
      if b == base && decide (minOff ≤ off.toInt) then
        let fLen := lenHostLoad w (off.toInt - minOff).toNat
        let sLen := lenMemTranslate false off + lenHostLoad w 0
        let buf := fastEmitMemTranslate buf ver w false (fastSbpfGpr b) off (relU accTrapOff coldStubOff)
        let buf := fastEmitHostLoad buf w (fastSbpfGpr dst) uTmp1 0
        pushWordLE buf (fastB (relU (cbzOff + 1 + fLen) (coldStubOff + sLen)))
      else buf
    | .storeReg w b src off =>
      if b == base && writable && decide (minOff ≤ off.toInt) then
        let fLen := lenHostStore w (off.toInt - minOff).toNat
        let sLen := lenMemTranslate true off + lenHostStore w 0
        let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr b) off (relU accTrapOff coldStubOff)
        let buf := fastEmitHostStore buf w (fastSbpfGpr src) uTmp1 0
        pushWordLE buf (fastB (relU (cbzOff + 1 + fLen) (coldStubOff + sLen)))
      else buf
    | .storeImm w b off imm =>
      if b == base && writable && decide (minOff ≤ off.toInt) then
        let immU := fastSext32To64 imm
        let mLen := lenMovImm64 immU
        let fLen := mLen + lenHostStore w (off.toInt - minOff).toNat
        let sLen := lenMemTranslate true off + mLen + lenHostStore w 0
        let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr b) off (relU accTrapOff coldStubOff)
        let buf := fastEmitMovImm64 buf uTmp2 immU
        let buf := fastEmitHostStore buf w uTmp2 uTmp1 0
        pushWordLE buf (fastB (relU (cbzOff + 1 + fLen) (coldStubOff + sLen)))
      else buf
  | .fastMemLoad w dst base off =>
    match activeWin with
    | some (b, minOff, _) =>
      if b == base && decide (minOff ≤ off.toInt) then
        let fLen := lenHostLoad w (off.toInt - minOff).toNat
        let sLen := lenMemTranslate false off + lenHostLoad w 0
        let buf := fastEmitMemTranslate buf ver w false (fastSbpfGpr base) off (relU accTrapOff coldStubOff)
        let buf := fastEmitHostLoad buf w (fastSbpfGpr dst) uTmp1 0
        pushWordLE buf (fastB (relU (curOff + 1 + fLen) (coldStubOff + sLen)))
      else buf
    | none => buf
  | .fastMemStoreReg w base src off =>
    match activeWin with
    | some (b, minOff, wr) =>
      if b == base && wr && decide (minOff ≤ off.toInt) then
        let fLen := lenHostStore w (off.toInt - minOff).toNat
        let sLen := lenMemTranslate true off + lenHostStore w 0
        let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr base) off (relU accTrapOff coldStubOff)
        let buf := fastEmitHostStore buf w (fastSbpfGpr src) uTmp1 0
        pushWordLE buf (fastB (relU (curOff + 1 + fLen) (coldStubOff + sLen)))
      else buf
    | none => buf
  | .fastMemStoreImm w base off imm =>
    match activeWin with
    | some (b, minOff, wr) =>
      if b == base && wr && decide (minOff ≤ off.toInt) then
        let immU := fastSext32To64 imm
        let mLen := lenMovImm64 immU
        let fLen := mLen + lenHostStore w (off.toInt - minOff).toNat
        let sLen := lenMemTranslate true off + mLen + lenHostStore w 0
        let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr base) off (relU accTrapOff coldStubOff)
        let buf := fastEmitMovImm64 buf uTmp2 immU
        let buf := fastEmitHostStore buf w uTmp2 uTmp1 0
        pushWordLE buf (fastB (relU (curOff + 1 + fLen) (coldStubOff + sLen)))
      else buf
    | none => buf
  | .fastStackLoad w dst off =>
    match activeSWin with
    | some (minOff, _) =>
      if decide (minOff ≤ off.toInt) then
        let fLen := lenHostLoad w (off.toInt - minOff).toNat
        let sLen := lenMemTranslate false off + lenHostLoad w 0
        let buf := fastEmitMemTranslate buf ver w false (fastSbpfGpr 10) off (relU accTrapOff coldStubOff)
        let buf := fastEmitHostLoad buf w (fastSbpfGpr dst) uTmp1 0
        pushWordLE buf (fastB (relU (curOff + 1 + fLen) (coldStubOff + sLen)))
      else buf
    | none => buf
  | .fastStackStoreReg w src off =>
    match activeSWin with
    | some (minOff, wr) =>
      if wr && decide (minOff ≤ off.toInt) then
        let fLen := lenHostStore w (off.toInt - minOff).toNat
        let sLen := lenMemTranslate true off + lenHostStore w 0
        let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr 10) off (relU accTrapOff coldStubOff)
        let buf := fastEmitHostStore buf w (fastSbpfGpr src) uTmp1 0
        pushWordLE buf (fastB (relU (curOff + 1 + fLen) (coldStubOff + sLen)))
      else buf
    | none => buf
  | .fastStackStoreImm w off imm =>
    match activeSWin with
    | some (minOff, wr) =>
      if wr && decide (minOff ≤ off.toInt) then
        let immU := fastSext32To64 imm
        let mLen := lenMovImm64 immU
        let fLen := mLen + lenHostStore w (off.toInt - minOff).toNat
        let sLen := lenMemTranslate true off + mLen + lenHostStore w 0
        let buf := fastEmitMemTranslate buf ver w true (fastSbpfGpr 10) off (relU accTrapOff coldStubOff)
        let buf := fastEmitMovImm64 buf uTmp2 immU
        let buf := fastEmitHostStore buf w uTmp2 uTmp1 0
        pushWordLE buf (fastB (relU (curOff + 1 + fLen) (coldStubOff + sLen)))
      else buf
    | none => buf
  | _ => buf

end VerifiedFastEmitters

/-! ## 5. Single-Buffer `O(N)` Unboxed 2-Pass ARMv8-A JIT Compilers (`fastCompileSbpfArm64`, `fastCompileIrArm64`) -/

section FastCompilers

@[inline] private def sbpfInsnEndsUncond : Sbpf.Insn → Bool
  | .ja _ | .exit | .callReg _ => true
  | _ => false

/-- Zero-allocation Pass-1 measurement of one sBPF basic block's exact ARMv8-A word count. -/
private def measureSbpfBlock (prog : Sbpf.VerifiedProgram) (hasCalls : Bool)
    (blk : Sbpf.BasicBlock) : Nat × Bool × Bool × Nat × Nat := Id.run do
  let cost := blk.insnCount
  let mut fastBodyLen : Nat := 0
  let mut trapStubLen : Nat := 0
  let mut lastUncond : Bool := false
  let mut pc := blk.startPc
  let mut idx : Nat := 0
  while pc < blk.endPc do
    match prog.insns[pc]! with
    | none => pc := pc + 1
    | some insn =>
      let iLen := lenSbpfInsnAt prog.version hasCalls insn
      fastBodyLen := fastBodyLen + iLen
      let rem := cost - 1 - idx
      if insnCanDivTrap insn then
        trapStubLen := trapStubLen + (if rem > 0 then 2 else 1)
      if rem > 0 && insnCanAccTrap insn then trapStubLen := trapStubLen + 2
      lastUncond := sbpfInsnEndsUncond insn
      idx := idx + 1
      pc := pc + insn.slots
  let fallsOffEnd := blk.endPc ≥ prog.numSlots && !lastUncond
  let useCoalesced := cost > 0 && cost < 4096
  let totalWords :=
    if !useCoalesced then
      cost * 4 + fastBodyLen + (if fallsOffEnd then 1 else 0)
    else
      let fallWordLen := if fallsOffEnd then 1 else 0
      let skipColdLen := if lastUncond || fallsOffEnd then 0 else 1
      let slowLen := 1 + cost * 4 + fastBodyLen + fallWordLen
      2 + fastBodyLen + fallWordLen + skipColdLen + trapStubLen + slowLen
  return (totalWords, fallsOffEnd, lastUncond, fastBodyLen, trapStubLen)

/-- Stream one sBPF basic block directly into pre-allocated `buf` (zero intermediate lists/arrays!). -/
private def fastEmitSbpfBlock (buf : ByteArray) (prog : Sbpf.VerifiedProgram) (hasCalls : Bool)
    (blk : Sbpf.BasicBlock) (blkStartOff : Nat) (pcMap : Array Nat) (ep : EpilogueOffs)
    (nextBlkOff : Nat) (fallsOffEnd lastUncond : Bool) (fastBodyLen trapStubLen : Nat) : ByteArray := Id.run do
  let relU (tgt fromOff : Nat) : UInt32 := tgt.toUInt32 - fromOff.toUInt32
  let cost := blk.insnCount
  let useCoalesced := cost > 0 && cost < 4096
  let mut out := buf
  if !useCoalesced then
    let mut cur := blkStartOff
    let mut pc := blk.startPc
    while pc < blk.endPc do
      match prog.insns[pc]! with
      | none => pc := pc + 1
      | some insn =>
        out := fastEmitCuCheck out 1 cur ep.outOfCompute
        cur := cur + 4
        let iLen := lenSbpfInsnAt prog.version hasCalls insn
        out := fastEmitSbpfInsnAt out prog.version hasCalls pc insn cur pcMap ep ep.divByZero ep.accessViolation
        cur := cur + iLen
        pc := pc + insn.slots
    if fallsOffEnd then
      out := pushWordLE out (fastB (relU ep.executionOverrun cur))
    return out

  let fallWordLen := if fallsOffEnd then 1 else 0
  let skipColdLen := if lastUncond || fallsOffEnd then 0 else 1
  let stubBase := blkStartOff + 2 + fastBodyLen + fallWordLen + skipColdLen
  let slowStartOff := stubBase + trapStubLen

  -- 1. Coalesced CU header (2 words)
  out := out
    |>.pushWordLE (fastSubsImm64 uCu uCu cost.toUInt32 0)
    |>.pushWordLE (fastBcond FastCond.lt (relU slowStartOff (blkStartOff + 1)))

  -- 2. Hot fast-path body (streamed directly into `out`, tracking trap stub cursor inline!)
  let mut cur := blkStartOff + 2
  let mut trapCur := stubBase
  let mut pc := blk.startPc
  let mut idx : Nat := 0
  while pc < blk.endPc do
    match prog.insns[pc]! with
    | none => pc := pc + 1
    | some insn =>
      let rem := cost - 1 - idx
      let mut divOff := ep.divByZero
      let mut accOff := ep.accessViolation
      if insnCanDivTrap insn then
        divOff := trapCur
        trapCur := trapCur + (if rem > 0 then 2 else 1)
      if rem > 0 && insnCanAccTrap insn then
        accOff := trapCur
        trapCur := trapCur + 2
      let iLen := lenSbpfInsnAt prog.version hasCalls insn
      out := fastEmitSbpfInsnAt out prog.version hasCalls pc insn cur pcMap ep divOff accOff
      cur := cur + iLen
      idx := idx + 1
      pc := pc + insn.slots

  -- 3. Tail jump
  if fallsOffEnd then
    out := pushWordLE out (fastB (relU ep.executionOverrun cur))
  else if skipColdLen == 1 then
    out := pushWordLE out (fastB (relU nextBlkOff cur))

  -- 4. Mid-block trap CU-restore stubs
  if trapStubLen > 0 then
    let mut sCur := stubBase
    let mut pc2 := blk.startPc
    let mut idx2 : Nat := 0
    while pc2 < blk.endPc do
      match prog.insns[pc2]! with
      | none => pc2 := pc2 + 1
      | some insn =>
        let rem := cost - 1 - idx2
        if insnCanDivTrap insn then
          if rem > 0 then
            out := out
              |>.pushWordLE (fastAddImm64 uCu uCu rem.toUInt32 0)
              |>.pushWordLE (fastB (relU ep.divByZero (sCur + 1)))
            sCur := sCur + 2
          else
            out := pushWordLE out (fastB (relU ep.divByZero sCur))
            sCur := sCur + 1
        if rem > 0 && insnCanAccTrap insn then
          out := out
            |>.pushWordLE (fastAddImm64 uCu uCu rem.toUInt32 0)
            |>.pushWordLE (fastB (relU ep.accessViolation (sCur + 1)))
          sCur := sCur + 2
        idx2 := idx2 + 1
        pc2 := pc2 + insn.slots

  -- 5. Slow-path CU exhaustion fallback
  out := pushWordLE out (fastAddImm64 uCu uCu cost.toUInt32 0)
  let mut slowCur := slowStartOff + 1
  let mut pc3 := blk.startPc
  while pc3 < blk.endPc do
    match prog.insns[pc3]! with
    | none => pc3 := pc3 + 1
    | some insn =>
      out := fastEmitCuCheck out 1 slowCur ep.outOfCompute
      slowCur := slowCur + 4
      let iLen := lenSbpfInsnAt prog.version hasCalls insn
      out := fastEmitSbpfInsnAt out prog.version hasCalls pc3 insn slowCur pcMap ep ep.divByZero ep.accessViolation
      slowCur := slowCur + iLen
      pc3 := pc3 + insn.slots
  if fallsOffEnd then
    out := pushWordLE out (fastB (relU ep.executionOverrun slowCur))
  return out

/-- **Single-Buffer `O(N)` Unboxed `UInt32` ARMv8-A sBPF JIT Compiler (`fastCompileSbpfArm64`):**
    Zero `List (BitVec 32)` cons allocations, zero `BitVec` boxing, zero per-block arrays,
    and one exact-capacity `ByteArray` preallocation! Produces byte-identical native code to
    `Trjitt.Emit.Arm64.compileSbpfArm64`. -/
def fastCompileSbpfArm64 (prog : Sbpf.VerifiedProgram) : ByteArray := Id.run do
  let hasCalls := programHasCalls prog
  let proLen := lenPrologue hasCalls false
  let nBlks := prog.blocks.size

  -- Pass 1: Zero-allocation exact block offset measurement
  let mut pcMap : Array Nat := Array.replicate (prog.numSlots + 1) 0
  let mut blkOffs : Array Nat := Array.emptyWithCapacity nBlks
  let mut blkMeta : Array (Bool × Bool × Nat × Nat) := Array.emptyWithCapacity nBlks
  let mut cursor : Nat := proLen
  for bIdx in [0:nBlks] do
    let blk := prog.blocks[bIdx]!
    blkOffs := blkOffs.push cursor
    pcMap := pcMap.set! blk.startPc cursor
    let (wLen, fallsOffEnd, lastUncond, fastBodyLen, trapStubLen) := measureSbpfBlock prog hasCalls blk
    blkMeta := blkMeta.push (fallsOffEnd, lastUncond, fastBodyLen, trapStubLen)
    cursor := cursor + wLen

  let epBase := cursor
  let ep : EpilogueOffs := {
    ok                := epBase + 0
    outOfCompute      := epBase + 2
    divByZero         := epBase + 4
    accessViolation   := epBase + 6
    callDepthExceeded := epBase + 8
    invalidCallTarget := epBase + 10
    executionOverrun  := epBase + 12
    syscallAbort      := epBase + 14
    storeBack         := epBase + 15
  }
  let totalWords := epBase + lenEpilogues hasCalls

  -- Pass 2: Stream all words straight into ONE pre-allocated `ByteArray`!
  let entryOff := pcMap[prog.entryPc]!
  let mut buf := ByteArray.emptyWithCapacity (totalWords * 4)
  buf := fastEmitPrologue buf hasCalls entryOff false
  for bIdx in [0:nBlks] do
    let blk := prog.blocks[bIdx]!
    let curOff := blkOffs[bIdx]!
    let nextOff := if bIdx + 1 < nBlks then blkOffs[bIdx + 1]! else ep.executionOverrun
    let (fallsOffEnd, lastUncond, fastBodyLen, trapStubLen) := blkMeta[bIdx]!
    buf := fastEmitSbpfBlock buf prog hasCalls blk curOff pcMap ep nextOff fallsOffEnd lastUncond fastBodyLen trapStubLen
  buf := fastEmitEpilogues buf hasCalls
  return buf

/-- Compact flat metadata for one IR basic block (eliminates `List (Nat × IrOp)` allocations). -/
private structure IrBlockSpan where
  startPc     : Nat
  endPc       : Nat
  totalCost   : Nat
  fallsOffEnd : Bool
  endsUncond  : Bool
  fastBodyLen : Nat
  trapStubLen : Nat
  coldMemLen  : Nat
  slowLen     : Nat
  blkWords    : Nat
  deriving Inhabited

/-- Linear `O(N)` Pass-1 partition + zero-allocation exact block word measurement for `IrProg`. -/
private def partitionAndMeasureIrBlocks (prog : IrProg) (hasCalls : Bool) :
    Array IrBlockSpan × Array Nat × Array Nat × Nat := Id.run do
  let proLen := lenPrologue hasCalls true
  let mut spans : Array IrBlockSpan := #[]
  let mut blkOffs : Array Nat := #[]
  let mut pcMap : Array Nat := Array.replicate (prog.numSlots + 1) 0
  let mut cursor : Nat := proLen
  let mut cur : Nat := 0
  while cur < prog.numSlots do
    match prog.ops[cur]! with
    | none => cur := cur + 1
    | some _ =>
      let startPc := cur
      let mut totalCost : Nat := 0
      let mut lastUncond : Bool := false
      let mut stop := false
      -- First scan end of block & totalCost
      while cur < prog.numSlots && !stop do
        match prog.ops[cur]! with
        | none => cur := cur + 1
        | some op =>
          totalCost := totalCost + irOpCuCost op
          lastUncond := irOpEndsUncond op
          let nextPc := cur + irOpSlotAdvance op
          cur := nextPc
          if irOpIsTerminator op then
            stop := true
          else if cur < prog.numSlots && prog.isLeader[cur]! then
            stop := true
      let endPc := cur
      let fallsOffEnd := endPc ≥ prog.numSlots && !lastUncond
      let useCoalesced := totalCost > 0 && totalCost < 4096

      -- Measure exact hot/cold/trap/slow word counts directly from `prog.ops[startPc..endPc)`
      let mut aw : Option (Reg × Int × Bool) := none
      let mut asw : Option (Int × Bool) := none
      let mut fastBodyLen : Nat := 0
      let mut trapStubLen : Nat := 0
      let mut coldMemLen : Nat := 0
      let mut slowBodyLen : Nat := 0
      let mut rem := totalCost
      let mut p := startPc
      while p < endPc do
        match prog.ops[p]! with
        | none => p := p + 1
        | some op =>
          rem := rem - irOpCuCost op
          if useCoalesced then
            let (hLen, cLen) := lenIrOpHotAt prog.version hasCalls op aw asw
            fastBodyLen := fastBodyLen + hLen
            coldMemLen := coldMemLen + cLen
            if irOpCanDivTrap op then
              trapStubLen := trapStubLen + (if rem > 0 then 2 else 1)
            if rem > 0 && irOpCanAccTrap op then trapStubLen := trapStubLen + 2
          slowBodyLen := slowBodyLen + lenIrOpAt prog.version hasCalls op aw asw
          let (aw', asw') := updateIrWin op aw asw
          aw := aw'
          asw := asw'
          p := p + irOpSlotAdvance op

      let fallWordLen := if fallsOffEnd then 1 else 0
      let slowLen := (if useCoalesced then 1 else 0) + slowBodyLen + fallWordLen
      let blkWords :=
        if !useCoalesced then slowLen
        else
          let skipColdLen := if lastUncond || fallsOffEnd then 0 else 1
          2 + fastBodyLen + fallWordLen + skipColdLen + trapStubLen + coldMemLen + slowLen

      pcMap := pcMap.set! startPc cursor
      blkOffs := blkOffs.push cursor
      spans := spans.push {
        startPc, endPc, totalCost, fallsOffEnd, endsUncond := lastUncond,
        fastBodyLen, trapStubLen, coldMemLen, slowLen, blkWords
      }
      cursor := cursor + blkWords
  return (spans, blkOffs, pcMap, cursor)

/-- Stream one IR basic block directly into pre-allocated `buf` (zero lists, zero per-block arrays!). -/
private def fastEmitIrBlock (buf : ByteArray) (prog : IrProg) (hasCalls : Bool)
    (sp : IrBlockSpan) (blkStartOff : Nat) (pcMap : Array Nat) (ep : EpilogueOffs)
    (nextBlkOff : Nat) : ByteArray := Id.run do
  let relU (tgt fromOff : Nat) : UInt32 := tgt.toUInt32 - fromOff.toUInt32
  let useCoalesced := sp.totalCost > 0 && sp.totalCost < 4096
  let mut out := buf
  if !useCoalesced then
    let mut aw : Option (Reg × Int × Bool) := none
    let mut asw : Option (Int × Bool) := none
    let mut cur := blkStartOff
    let mut p := sp.startPc
    while p < sp.endPc do
      match prog.ops[p]! with
      | none => p := p + 1
      | some op =>
        let iLen := lenIrOpAt prog.version hasCalls op aw asw
        out := fastEmitIrOpAt out prog.version hasCalls p op cur pcMap ep aw asw
        cur := cur + iLen
        let (aw', asw') := updateIrWin op aw asw
        aw := aw'
        asw := asw'
        p := p + irOpSlotAdvance op
    if sp.fallsOffEnd then
      out := pushWordLE out (fastB (relU ep.executionOverrun cur))
    return out

  let fallWordLen := if sp.fallsOffEnd then 1 else 0
  let skipColdLen := if sp.endsUncond || sp.fallsOffEnd then 0 else 1
  let trapBase := blkStartOff + 2 + sp.fastBodyLen + fallWordLen + skipColdLen
  let coldMemBase := trapBase + sp.trapStubLen
  let slowStartOff := coldMemBase + sp.coldMemLen

  -- 1. Coalesced CU header (2 words)
  out := out
    |>.pushWordLE (fastSubsImm64 uCu uCu sp.totalCost.toUInt32 0)
    |>.pushWordLE (fastBcond FastCond.lt (relU slowStartOff (blkStartOff + 1)))

  -- 2. Hot straight-line body
  let mut aw : Option (Reg × Int × Bool) := none
  let mut asw : Option (Int × Bool) := none
  let mut cur := blkStartOff + 2
  let mut trapCur := trapBase
  let mut coldCur := coldMemBase
  let mut rem := sp.totalCost
  let mut p := sp.startPc
  while p < sp.endPc do
    match prog.ops[p]! with
    | none => p := p + 1
    | some op =>
      rem := rem - irOpCuCost op
      let mut divOff := ep.divByZero
      let mut accOff := ep.accessViolation
      if irOpCanDivTrap op then
        divOff := trapCur
        trapCur := trapCur + (if rem > 0 then 2 else 1)
      if rem > 0 && irOpCanAccTrap op then
        accOff := trapCur
        trapCur := trapCur + 2
      let (hLen, cLen) := lenIrOpHotAt prog.version hasCalls op aw asw
      let cOff := if cLen > 0 then coldCur else 0
      out := fastEmitIrOpHotOnly out prog.version hasCalls p op cur cOff pcMap ep divOff accOff aw asw
      cur := cur + hLen
      coldCur := coldCur + cLen
      let (aw', asw') := updateIrWin op aw asw
      aw := aw'
      asw := asw'
      p := p + irOpSlotAdvance op

  -- 3. Tail jump
  if sp.fallsOffEnd then
    out := pushWordLE out (fastB (relU ep.executionOverrun cur))
  else if skipColdLen == 1 then
    out := pushWordLE out (fastB (relU nextBlkOff cur))

  -- 4. Cold pool region 1: mid-block trap CU-restore stubs
  if sp.trapStubLen > 0 then
    let mut sCur := trapBase
    let mut rem2 := sp.totalCost
    let mut p2 := sp.startPc
    while p2 < sp.endPc do
      match prog.ops[p2]! with
      | none => p2 := p2 + 1
      | some op =>
        rem2 := rem2 - irOpCuCost op
        if irOpCanDivTrap op then
          if rem2 > 0 then
            out := out
              |>.pushWordLE (fastAddImm64 uCu uCu rem2.toUInt32 0)
              |>.pushWordLE (fastB (relU ep.divByZero (sCur + 1)))
            sCur := sCur + 2
          else
            out := pushWordLE out (fastB (relU ep.divByZero sCur))
            sCur := sCur + 1
        if rem2 > 0 && irOpCanAccTrap op then
          out := out
            |>.pushWordLE (fastAddImm64 uCu uCu rem2.toUInt32 0)
            |>.pushWordLE (fastB (relU ep.accessViolation (sCur + 1)))
          sCur := sCur + 2
        p2 := p2 + irOpSlotAdvance op

  -- 5. Cold pool region 2: out-of-line window-miss memory-translation stubs
  if sp.coldMemLen > 0 then
    let mut aw3 : Option (Reg × Int × Bool) := none
    let mut asw3 : Option (Int × Bool) := none
    let mut cur3 := blkStartOff + 2
    let mut trapCur3 := trapBase
    let mut coldCur3 := coldMemBase
    let mut rem3 := sp.totalCost
    let mut p3 := sp.startPc
    while p3 < sp.endPc do
      match prog.ops[p3]! with
      | none => p3 := p3 + 1
      | some op =>
        rem3 := rem3 - irOpCuCost op
        let mut accOff := ep.accessViolation
        if irOpCanDivTrap op then
          trapCur3 := trapCur3 + (if rem3 > 0 then 2 else 1)
        if rem3 > 0 && irOpCanAccTrap op then
          accOff := trapCur3
          trapCur3 := trapCur3 + 2
        let (hLen, cLen) := lenIrOpHotAt prog.version hasCalls op aw3 asw3
        if cLen > 0 then
          out := fastEmitIrOpColdOnly out prog.version op cur3 coldCur3 accOff aw3 asw3
          coldCur3 := coldCur3 + cLen
        cur3 := cur3 + hLen
        let (aw', asw') := updateIrWin op aw3 asw3
        aw3 := aw'
        asw3 := asw'
        p3 := p3 + irOpSlotAdvance op

  -- 6. Cold pool region 3: exact per-op CU exhaustion slow path
  out := pushWordLE out (fastAddImm64 uCu uCu sp.totalCost.toUInt32 0)
  let mut aw4 : Option (Reg × Int × Bool) := none
  let mut asw4 : Option (Int × Bool) := none
  let mut slowCur := slowStartOff + 1
  let mut p4 := sp.startPc
  while p4 < sp.endPc do
    match prog.ops[p4]! with
    | none => p4 := p4 + 1
    | some op =>
      let iLen := lenIrOpAt prog.version hasCalls op aw4 asw4
      out := fastEmitIrOpAt out prog.version hasCalls p4 op slowCur pcMap ep aw4 asw4
      slowCur := slowCur + iLen
      let (aw', asw') := updateIrWin op aw4 asw4
      aw4 := aw'
      asw4 := asw'
      p4 := p4 + irOpSlotAdvance op
  if sp.fallsOffEnd then
    out := pushWordLE out (fastB (relU ep.executionOverrun slowCur))
  return out

/-- **Single-Buffer `O(N)` Unboxed `UInt32` Optimizing IR ARMv8-A JIT Compiler (`fastCompileIrArm64`):**
    Zero `List (BitVec 32)` cons allocations, zero per-block arrays, and one exact-capacity
    `ByteArray` preallocation! Produces byte-identical native code to
    `Trjitt.Emit.Arm64.compileIrArm64`. -/
def fastCompileIrArm64 (prog : IrProg) : ByteArray := Id.run do
  let hasCalls := prog.ops.any fun o => match o with
    | some (.sbpf (.callImm _)) | some (.sbpf (.callSyscall _)) => true
    | _ => false
  let (spans, blkOffs, pcMap0, epBase) := partitionAndMeasureIrBlocks prog hasCalls
  let ep : EpilogueOffs := {
    ok                := epBase + 0
    outOfCompute      := epBase + 2
    divByZero         := epBase + 4
    accessViolation   := epBase + 6
    callDepthExceeded := epBase + 8
    invalidCallTarget := epBase + 10
    executionOverrun  := epBase + 12
    syscallAbort      := epBase + 14
    storeBack         := epBase + 15
  }
  let pcMap := pcMap0.set! prog.numSlots ep.executionOverrun
  let totalWords := epBase + lenEpilogues hasCalls
  let nBlks := spans.size

  let entryOff := pcMap[prog.entryPc]!
  let mut buf := ByteArray.emptyWithCapacity (totalWords * 4)
  buf := fastEmitPrologue buf hasCalls entryOff true
  for bIdx in [0:nBlks] do
    let sp := spans[bIdx]!
    let curOff := blkOffs[bIdx]!
    let nextOff := if bIdx + 1 < nBlks then blkOffs[bIdx + 1]! else ep.executionOverrun
    buf := fastEmitIrBlock buf prog hasCalls sp curOff pcMap ep nextOff
  buf := fastEmitEpilogues buf hasCalls
  return buf

end FastCompilers

/-! ## 6. `@[csimp]` Linear-Time In-Place FBIP Optimization Passes (`O(N)`, Zero Array Copies!) -/

section FastPasses

/-! ### 6.1 Zero-Alloc `fastRegDeadAt` (`@[csimp]` for `Peephole.regDeadAt`) -/

/-- Zero-allocation bounded-depth CFG dead-register check (eliminates `List Nat` allocation in
    `opSuccPcs` on every CFG step!). -/
def fastRegDeadAt (ops : Array (Option IrOp)) (d : Reg) : Nat → Nat → Bool
  | 0, _ => false
  | depth + 1, pc =>
    match ops[pc]! with
    | none => false
    | some op =>
      if opReadsReg op d then false
      else if opKillsReg op d then true
      else
        match op with
        | .sbpf insn =>
          match insn with
          | .lddw _ _ => fastRegDeadAt ops d depth (pc + 2)
          | .ja off   => fastRegDeadAt ops d depth (jumpTargetPc pc off)
          | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off
          | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
            fastRegDeadAt ops d depth (jumpTargetPc pc off) && fastRegDeadAt ops d depth (pc + 1)
          | .callImm _ | .callSyscall _ | .callReg _ | .exit => false
          | .alu64Imm _ _ _ | .alu64Reg _ _ _ | .alu32Imm _ _ _ | .alu32Reg _ _ _
          | .endian _ _ | .ldx _ _ _ _ | .stx _ _ _ _ | .stImm _ _ _ _ =>
            fastRegDeadAt ops d depth (pc + 1)
        | .fusedCmpBranch fb _ =>
          match fb with
          | .movJcc64Imm _ _ tgt ft _       | .movJcc64Reg _ _ _ tgt ft
          | .movJcc32Imm _ _ tgt ft _       | .movJcc32Reg _ _ _ tgt ft
          | .aluImmJcc64Imm _ _ _ _ tgt ft _ | .aluRegJcc64Imm _ _ _ _ tgt ft _
          | .aluImmJcc64Reg _ _ _ _ _ tgt ft | .aluRegJcc64Reg _ _ _ _ _ tgt ft =>
            fastRegDeadAt ops d depth tgt && fastRegDeadAt ops d depth ft
        | .nop _ | .checkedWindow _ _ _ _ _ | .fastMemLoad _ _ _ _ | .fastMemStoreReg _ _ _ _
        | .fastMemStoreImm _ _ _ _ | .frameBump _ _ _ _ | .fastStackLoad _ _ _
        | .fastStackStoreReg _ _ _ | .fastStackStoreImm _ _ _ =>
          fastRegDeadAt ops d depth (pc + 1)

theorem fastRegDeadAt_eq_aux (ops : Array (Option IrOp)) (d : Reg) :
    ∀ (depth pc : Nat), fastRegDeadAt ops d depth pc = regDeadAt ops d depth pc
  | 0, _ => rfl
  | depth + 1, pc => by
    unfold fastRegDeadAt regDeadAt
    cases ops[pc]! with
    | none => rfl
    | some op =>
      dsimp only
      split
      · rfl
      · split
        · rfl
        · cases op with
          | sbpf insn =>
            cases insn <;>
              simp [opSuccPcs, insnSuccPcs, fastRegDeadAt_eq_aux ops d depth]
          | fusedCmpBranch fb _ =>
            cases fb <;>
              simp [opSuccPcs, fusedBranchSuccs, fastRegDeadAt_eq_aux ops d depth]
          | _ =>
            simp [opSuccPcs, fastRegDeadAt_eq_aux ops d depth]

@[csimp] theorem regDeadAt_eq_fast : Trjitt.Pass.Peephole.regDeadAt = fastRegDeadAt := by
  funext ops d depth pc
  exact (fastRegDeadAt_eq_aux ops d depth pc).symm

/-! ### 6.2 In-Place `RC=1` `fastFuseCmpBranch` (`@[csimp]` for `Peephole.fuseCmpBranch`) -/

/-- Zero-copy in-place backward fusion sweep over uniquely owned `ops` (eliminates `Option IrProg`
    refcount-2 array copies on every fusion site!). -/
def fastFuseCmpBranchOps (numSlots : Nat) : Nat → Array (Option IrOp) → Array (Option IrOp)
  | 0, ops => ops
  | k + 1, ops =>
    let ops1 :=
      if k + 1 < numSlots && k + 1 < ops.size then
        match ops[k]!, ops[k + 1]! with
        | some op0, some op1 =>
          match tryFusePair ops k op0 op1 with
          | some (_, fb) => ops.set! k (some (.fusedCmpBranch fb 2))
          | none => ops
        | _, _ => ops
      else ops
    fastFuseCmpBranchOps numSlots k ops1

def fastFuseCmpBranch (prog : IrProg) : IrProg :=
  let { version, entryPc, numSlots, ops, isLeader } := prog
  { version, entryPc, numSlots, ops := fastFuseCmpBranchOps numSlots ops.size ops, isLeader }

def fastPeephole (prog : IrProg) : IrProg :=
  fastFuseCmpBranch (elimIdentities prog)

private theorem fastFuseCmpBranchOps_eq :
    ∀ (k : Nat) (prog : IrProg),
      { prog with ops := fastFuseCmpBranchOps prog.numSlots k prog.ops } = fuseCmpBranchAux k prog
  | 0, prog => rfl
  | k + 1, prog => by
    unfold fastFuseCmpBranchOps fuseCmpBranchAux tryFuseAt
    by_cases hlt : (decide (k + 1 < prog.numSlots) && decide (k + 1 < prog.ops.size)) = true
    · simp only [hlt, ↓reduceIte]
      cases h0 : prog.ops[k]! with
      | none =>
        simp only
        exact fastFuseCmpBranchOps_eq k prog
      | some op0 =>
        cases h1 : prog.ops[k + 1]! with
        | none =>
          simp only
          exact fastFuseCmpBranchOps_eq k prog
        | some op1 =>
          cases hpair : tryFusePair prog.ops k op0 op1 with
          | none =>
            simp only [hpair]
            exact fastFuseCmpBranchOps_eq k prog
          | some pair =>
            simp only [hpair]
            exact fastFuseCmpBranchOps_eq k { prog with ops := prog.ops.set! k (some (.fusedCmpBranch pair.2 2)) }
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
      exact fastFuseCmpBranchOps_eq k prog

@[csimp] theorem fuseCmpBranch_eq_fast : Trjitt.Pass.Peephole.fuseCmpBranch = fastFuseCmpBranch := by
  funext prog
  unfold Trjitt.Pass.Peephole.fuseCmpBranch fastFuseCmpBranch
  cases prog
  exact (fastFuseCmpBranchOps_eq _ _).symm

@[csimp] theorem peephole_eq_fast : Trjitt.Pass.Peephole.peephole = fastPeephole := by
  funext prog
  unfold Trjitt.Pass.Peephole.peephole fastPeephole
  rw [fuseCmpBranch_eq_fast]

/-! ### 6.3 Linear-Time `O(N)` `fastWindowedRce` (`@[csimp]` for `WindowedRce.windowedRce`) -/

/-- Linear `O(K)` reverse-accumulating window scanner (eliminates `O(K^2)` `sites ++ [(pc, fop)]`!). -/
def fastScanWindowRun (ops : Array (Option IrOp)) (isLeader : Array Bool)
    (base : Reg) (minOff maxEnd : Int) (writable : Bool)
    (revSites : List (Nat × FastMemOp)) :
    Nat → Nat → (Int × Int × Bool × List (Nat × FastMemOp))
  | 0, _ => (minOff, maxEnd, writable, revSites.reverse)
  | rem + 1, pc =>
    if pc ≥ ops.size || isLeader[pc]! then
      (minOff, maxEnd, writable, revSites.reverse)
    else
      match ops[pc]! with
      | none => (minOff, maxEnd, writable, revSites.reverse)
      | some op =>
        if opEndsStraightLine op then
          (minOff, maxEnd, writable, revSites.reverse)
        else
          match extractMemAccess op with
          | some (b, off, width, isWrite, fop) =>
            if b == base then
              let newMin := min off minOff
              let accEnd := off + (width : Int)
              let newMax := max accEnd maxEnd
              if newMax - newMin ≤ (maxWindowSpan : Int) then
                let revSites' := (pc, fop) :: revSites
                let wr' := writable || isWrite
                if opWritesReg op base then
                  (newMin, newMax, wr', revSites'.reverse)
                else
                  fastScanWindowRun ops isLeader base newMin newMax wr' revSites' rem (pc + 1)
              else
                (minOff, maxEnd, writable, revSites.reverse)
            else if opWritesReg op base then
              (minOff, maxEnd, writable, revSites.reverse)
            else
              fastScanWindowRun ops isLeader base minOff maxEnd writable revSites rem (pc + 1)
          | none =>
            if opWritesReg op base then
              (minOff, maxEnd, writable, revSites.reverse)
            else
              fastScanWindowRun ops isLeader base minOff maxEnd writable revSites rem (pc + 1)

def fastWindowedRceAux (isLeader : Array Bool) : Nat → Nat → Array (Option IrOp) → Array (Option IrOp)
  | 0, _, ops => ops
  | fuel + 1, pc, ops =>
    if pc ≥ ops.size then ops
    else
      match ops[pc]! with
      | some op =>
        match extractMemAccess op with
        | some (base, off, width, isWrite, leadBody) =>
          if opWritesReg op base then
            fastWindowedRceAux isLeader fuel (pc + 1) ops
          else
            let (minOff, maxEnd, wr, sites) :=
              fastScanWindowRun ops isLeader base off (off + (width : Int)) isWrite [] fuel (pc + 1)
            if sites.isEmpty then
              fastWindowedRceAux isLeader fuel (pc + 1) ops
            else
              let span := (maxEnd - minOff).toNat
              let ops1 := ops.set! pc (some (.checkedWindow base minOff span wr leadBody))
              let ops2 := applyFollowSites ops1 sites
              fastWindowedRceAux isLeader fuel (pc + 1) ops2
        | none => fastWindowedRceAux isLeader fuel (pc + 1) ops
      | none => fastWindowedRceAux isLeader fuel (pc + 1) ops

def fastWindowedRce (prog : IrProg) : IrProg :=
  let { version, entryPc, numSlots, ops, isLeader } := prog
  { version, entryPc, numSlots, ops := fastWindowedRceAux isLeader ops.size 0 ops, isLeader }

private theorem fastScanWindowRun_eq (ops : Array (Option IrOp)) (isLeader : Array Bool) (base : Reg) :
    ∀ (rem pc : Nat) (minOff maxEnd : Int) (wr : Bool) (revSites : List (Nat × FastMemOp)),
      fastScanWindowRun ops isLeader base minOff maxEnd wr revSites rem pc =
        scanWindowRun ops isLeader base minOff maxEnd wr revSites.reverse rem pc
  | 0, _, _, _, _, _ => rfl
  | rem + 1, pc, minOff, maxEnd, wr, revSites => by
    unfold fastScanWindowRun scanWindowRun
    split
    · rfl
    · cases ops[pc]! with
      | none => rfl
      | some op =>
        dsimp only; split
        · rfl
        · cases extractMemAccess op with
          | none =>
            dsimp only; split
            · rfl
            · exact fastScanWindowRun_eq ops isLeader base rem (pc + 1) minOff maxEnd wr revSites
          | some tuple =>
            rcases tuple with ⟨b, off, width, isWrite, fop⟩
            dsimp only; split
            · split
              · split
                · simp [List.reverse_cons]
                · rw [fastScanWindowRun_eq ops isLeader base rem (pc + 1), List.reverse_cons]
              · rfl
            · split
              · rfl
              · exact fastScanWindowRun_eq ops isLeader base rem (pc + 1) minOff maxEnd wr revSites

private theorem fastWindowedRceAux_eq (isLeader : Array Bool) :
    ∀ (fuel pc : Nat) (ops : Array (Option IrOp)),
      fastWindowedRceAux isLeader fuel pc ops = windowedRceAux isLeader fuel pc ops
  | 0, _, _ => rfl
  | fuel + 1, pc, ops => by
    unfold fastWindowedRceAux windowedRceAux
    split
    · rfl
    · cases ops[pc]! with
      | none => exact fastWindowedRceAux_eq isLeader fuel (pc + 1) ops
      | some op =>
        dsimp only
        cases extractMemAccess op with
        | none => exact fastWindowedRceAux_eq isLeader fuel (pc + 1) ops
        | some tuple =>
          rcases tuple with ⟨base, off, width, isWrite, leadBody⟩
          dsimp only; split
          · exact fastWindowedRceAux_eq isLeader fuel (pc + 1) ops
          · rw [fastScanWindowRun_eq ops isLeader base fuel (pc + 1) off (off + (width : Int)) isWrite []]
            simp only [List.reverse_nil]
            by_cases hempty : (scanWindowRun ops isLeader base off (off + (width : Int)) isWrite [] fuel (pc + 1)).2.2.2.isEmpty = true
            · simp only [hempty]
              exact fastWindowedRceAux_eq isLeader fuel (pc + 1) ops
            · simp only [hempty]
              exact fastWindowedRceAux_eq isLeader fuel (pc + 1) _

@[csimp] theorem windowedRce_eq_fast : Trjitt.Pass.WindowedRce.windowedRce = fastWindowedRce := by
  funext prog
  unfold Trjitt.Pass.WindowedRce.windowedRce fastWindowedRce
  cases prog
  dsimp only
  rw [fastWindowedRceAux_eq]

/-! ### 6.4 Linear-Time `O(N)` `fastDynamicFrame` (`@[csimp]` for `DynamicFrame.dynamicFrame`) -/

/-- Linear `O(K)` reverse-accumulating stack-frame scanner (eliminates `O(K^2)` `sites ++ [(pc, sop)]`!). -/
def fastScanStackRun (ops : Array (Option IrOp)) (isLeader : Array Bool)
    (hasAcc : Bool) (minOff maxEnd : Int) (writable : Bool)
    (revSites : List (Nat × StackAccessOp)) :
    Nat → Nat → (Bool × Int × Int × Bool × List (Nat × StackAccessOp))
  | 0, _ => (hasAcc, minOff, maxEnd, writable, revSites.reverse)
  | rem + 1, pc =>
    if pc ≥ ops.size || isLeader[pc]! then
      (hasAcc, minOff, maxEnd, writable, revSites.reverse)
    else
      match ops[pc]! with
      | none => (hasAcc, minOff, maxEnd, writable, revSites.reverse)
      | some op =>
        if opStopsStackRun op then
          (hasAcc, minOff, maxEnd, writable, revSites.reverse)
        else
          match extractStackAccess op with
          | some (off, width, isWrite, sop) =>
            let accEnd := off + (width : Int)
            let newMin := cond hasAcc (min off minOff) off
            let newMax := cond hasAcc (max accEnd maxEnd) accEnd
            if newMax - newMin ≤ (maxStackWindowSpan : Int) then
              fastScanStackRun ops isLeader true newMin newMax (writable || isWrite)
                ((pc, sop) :: revSites) rem (pc + 1)
            else
              (hasAcc, minOff, maxEnd, writable, revSites.reverse)
          | none =>
            match op with
            | .sbpf (.lddw _ _) => (hasAcc, minOff, maxEnd, writable, revSites.reverse)
            | _ => fastScanStackRun ops isLeader hasAcc minOff maxEnd writable revSites rem (pc + 1)

def fastDynamicFrameAux (isLeader : Array Bool) : Nat → Nat → Array (Option IrOp) → Array (Option IrOp)
  | 0, _, ops => ops
  | fuel + 1, pc, ops =>
    if pc ≥ ops.size then ops
    else
      match ops[pc]! with
      | some (.sbpf (.alu64Imm .add dst delta)) =>
        if dst == 10 then
          let (hasAcc, minOff, maxEnd, wr, sites) :=
            fastScanStackRun ops isLeader false 0 0 false [] fuel (pc + 1)
          if hasAcc then
            let span := (maxEnd - minOff).toNat
            let ops1 := ops.set! pc (some (.frameBump delta minOff span wr))
            let ops2 := applyStackSites ops1 sites
            fastDynamicFrameAux isLeader fuel (pc + 1) ops2
          else
            fastDynamicFrameAux isLeader fuel (pc + 1) ops
        else
          fastDynamicFrameAux isLeader fuel (pc + 1) ops
      | _ => fastDynamicFrameAux isLeader fuel (pc + 1) ops

def fastDynamicFrame (prog : IrProg) : IrProg :=
  if prog.version.manualStackFrameBump then
    let { version, entryPc, numSlots, ops, isLeader } := prog
    { version, entryPc, numSlots, ops := fastDynamicFrameAux isLeader ops.size 0 ops, isLeader }
  else
    prog

private theorem fastScanStackRun_eq (ops : Array (Option IrOp)) (isLeader : Array Bool) :
    ∀ (rem pc : Nat) (hasAcc : Bool) (minOff maxEnd : Int) (wr : Bool)
      (revSites : List (Nat × StackAccessOp)),
      fastScanStackRun ops isLeader hasAcc minOff maxEnd wr revSites rem pc =
        scanStackRun ops isLeader hasAcc minOff maxEnd wr revSites.reverse rem pc
  | 0, _, _, _, _, _, _ => rfl
  | rem + 1, pc, hasAcc, minOff, maxEnd, wr, revSites => by
    unfold fastScanStackRun scanStackRun
    split
    · rfl
    · cases ops[pc]! with
      | none => rfl
      | some op =>
        dsimp only; split
        · rfl
        · cases extractStackAccess op with
          | none =>
            dsimp only
            cases op with
            | sbpf insn =>
              cases insn with
              | lddw _ _ => rfl
              | _ => exact fastScanStackRun_eq ops isLeader rem (pc + 1) hasAcc minOff maxEnd wr revSites
            | _ => exact fastScanStackRun_eq ops isLeader rem (pc + 1) hasAcc minOff maxEnd wr revSites
          | some tuple =>
            rcases tuple with ⟨off, width, isWrite, sop⟩
            dsimp only; split
            · rw [fastScanStackRun_eq ops isLeader rem (pc + 1), List.reverse_cons]
            · rfl

private theorem fastDynamicFrameAux_eq (isLeader : Array Bool) :
    ∀ (fuel pc : Nat) (ops : Array (Option IrOp)),
      fastDynamicFrameAux isLeader fuel pc ops = dynamicFrameAux isLeader fuel pc ops
  | 0, _, _ => rfl
  | fuel + 1, pc, ops => by
    unfold fastDynamicFrameAux dynamicFrameAux
    split
    · rfl
    · cases ops[pc]! with
      | none => exact fastDynamicFrameAux_eq isLeader fuel (pc + 1) ops
      | some op =>
        cases op with
        | sbpf insn =>
          cases insn with
          | alu64Imm aop dst delta =>
            cases aop with
            | add =>
              dsimp only; split
              · rw [fastScanStackRun_eq ops isLeader fuel (pc + 1) false 0 0 false []]
                simp only [List.reverse_nil]
                by_cases hacc : (scanStackRun ops isLeader false 0 0 false [] fuel (pc + 1)).1 = true
                · simp only [hacc]
                  exact fastDynamicFrameAux_eq isLeader fuel (pc + 1) _
                · simp only [hacc]
                  exact fastDynamicFrameAux_eq isLeader fuel (pc + 1) ops
              · exact fastDynamicFrameAux_eq isLeader fuel (pc + 1) ops
            | _ => exact fastDynamicFrameAux_eq isLeader fuel (pc + 1) ops
          | _ => exact fastDynamicFrameAux_eq isLeader fuel (pc + 1) ops
        | _ => exact fastDynamicFrameAux_eq isLeader fuel (pc + 1) ops

@[csimp] theorem dynamicFrame_eq_fast : Trjitt.Pass.DynamicFrame.dynamicFrame = fastDynamicFrame := by
  funext prog
  unfold Trjitt.Pass.DynamicFrame.dynamicFrame fastDynamicFrame
  cases prog
  dsimp only
  split
  · rw [fastDynamicFrameAux_eq]
  · rfl

/-! ### 6.5 Composed `@[csimp]` `optimizeIr` & `optimizeSbpf` -/

def fastOptimizeIr (prog : IrProg) : IrProg :=
  fastDynamicFrame (fastWindowedRce (fastPeephole prog))

def fastOptimizeSbpf (prog : VerifiedProgram) : IrProg :=
  fastOptimizeIr (liftSbpf prog)

@[csimp] theorem optimizeIr_eq_fast : Trjitt.Pass.Pipeline.optimizeIr = fastOptimizeIr := by
  funext prog
  unfold Trjitt.Pass.Pipeline.optimizeIr fastOptimizeIr
  rw [peephole_eq_fast, windowedRce_eq_fast, dynamicFrame_eq_fast]

@[csimp] theorem optimizeSbpf_eq_fast : Trjitt.Pass.Pipeline.optimizeSbpf = fastOptimizeSbpf := by
  funext prog
  unfold Trjitt.Pass.Pipeline.optimizeSbpf fastOptimizeSbpf
  rw [optimizeIr_eq_fast]

end FastPasses

/-! ## 7. Compile-Time 3-Axiom Allowlist Gates (`#trjitt_verify_axioms`) -/

#trjitt_verify_axioms sext32To64_eq_fast
#trjitt_verify_axioms fastAddImm64_eq
#trjitt_verify_axioms fastSubImm64_eq
#trjitt_verify_axioms fastAddReg64_eq
#trjitt_verify_axioms fastSubReg64_eq
#trjitt_verify_axioms fastAndReg64_eq
#trjitt_verify_axioms fastOrrReg64_eq
#trjitt_verify_axioms fastEorReg64_eq
#trjitt_verify_axioms fastMovz64_eq
#trjitt_verify_axioms fastMovk64_eq
#trjitt_verify_axioms fastLdr64_eq
#trjitt_verify_axioms fastStr64_eq
#trjitt_verify_axioms fastLdp64Signed_eq
#trjitt_verify_axioms fastStp64Signed_eq
#trjitt_verify_axioms fastB_eq
#trjitt_verify_axioms fastBcond_eq
#trjitt_verify_axioms fastCbz64_eq
#trjitt_verify_axioms fastRet_eq
#trjitt_verify_axioms wordsToBytes_eq_fastWordsToBytes
#trjitt_verify_axioms fastEmitMovImm64_eq
#trjitt_verify_axioms fastEmitGuardedDiv64_eq
#trjitt_verify_axioms fastEmitGuardedDiv32_eq
#trjitt_verify_axioms fastEmitAlu64Op_eq
#trjitt_verify_axioms fastEmitAlu32Op_eq
#trjitt_verify_axioms fastEmitEndian_eq
#trjitt_verify_axioms fastEmitConstUdiv64_eq
#trjitt_verify_axioms fastEmitConstUmod64_eq
#trjitt_verify_axioms fastEmitConstUdiv32_eq
#trjitt_verify_axioms fastEmitConstUmod32_eq
#trjitt_verify_axioms fastEmitAluInsn_eq
#trjitt_verify_axioms fastCompileAluBlock_eq
#trjitt_verify_axioms fastEmitMemTranslate_eq
#trjitt_verify_axioms fastEmitHostLoad_eq
#trjitt_verify_axioms fastEmitHostStore_eq
#trjitt_verify_axioms fastEmitWindowCheck_eq
#trjitt_verify_axioms fastEmitPrologue_eq
#trjitt_verify_axioms fastEmitEpilogues_eq
#trjitt_verify_axioms fastEmitSbpfInsnAt_eq
#trjitt_verify_axioms fastEmitFusedBranchAt_eq
#trjitt_verify_axioms regDeadAt_eq_fast
#trjitt_verify_axioms fuseCmpBranch_eq_fast
#trjitt_verify_axioms peephole_eq_fast
#trjitt_verify_axioms windowedRce_eq_fast
#trjitt_verify_axioms dynamicFrame_eq_fast
#trjitt_verify_axioms optimizeIr_eq_fast
#trjitt_verify_axioms optimizeSbpf_eq_fast

end Trjitt.FastEmit
