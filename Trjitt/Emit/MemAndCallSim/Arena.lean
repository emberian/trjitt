import ZellicX86.Spec.Word
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Pass.Ir

/-!
# Pure-Kernel Little-Endian Roundtrip & Disjoint Canonical LA48 Arena (`Trjitt.Emit.MemAndCallSim.Arena`)

ISA-independent foundation for `Trjitt.Emit.MemAndCallSim`:
- Symbolic 8-lane little-endian pack/unpack roundtrip (`∀ x : UInt64`, `0 bv_decide`).
- `ByteArray` `writeBytesLE` / `readRegionBytes` bit-level correspondence across `1 / 2 / 4 / 8`-byte widths.
- Canonical LA48 `HostSpan`, 7-span `NativeArena`, and `NativeArenaDisjoint` invariants shared by
  both `LNSym` (ARMv8-A) and `ZellicX86` (x86-64) native memory and call/syscall simulation theorems.
-/

namespace Trjitt.Emit.MemAndCallSim

open BitVec
open Trjitt.Sbpf
open Trjitt.Pass.Ir

/-! ## 1. Pure-Kernel Symbolic 8-Lane Little-Endian Roundtrip & `ByteArray` Lemmas (`0 bv_decide`) -/

section LittleEndianBridge

@[simp] theorem memWidth_bytes_b1 : MemWidth.b1.bytes.toNat = 1 := rfl
@[simp] theorem memWidth_bytes_b2 : MemWidth.b2.bytes.toNat = 2 := rfl
@[simp] theorem memWidth_bytes_b4 : MemWidth.b4.bytes.toNat = 4 := rfl
@[simp] theorem memWidth_bytes_b8 : MemWidth.b8.bytes.toNat = 8 := rfl

/-- Parameterized 8-lane little-endian `UInt64` unpack/repack operator over arbitrary 64-bit
lane masks `m0..m7`. -/
def u64LaneRepack (m0 m1 m2 m3 m4 m5 m6 m7 : BitVec 64) (x : UInt64) : UInt64 :=
  let n := x.toNat
  UInt64.ofNat
    ((n &&& m0.toNat) |||
     (((n >>> 8) &&& m1.toNat) <<< 8) |||
     (((n >>> 16) &&& m2.toNat) <<< 16) |||
     (((n >>> 24) &&& m3.toNat) <<< 24) |||
     (((n >>> 32) &&& m4.toNat) <<< 32) |||
     (((n >>> 40) &&& m5.toNat) <<< 40) |||
     (((n >>> 48) &&& m6.toNat) <<< 48) |||
     (((n >>> 56) &&& m7.toNat) <<< 56))

private theorem lane_testBit (n : Nat) (m : BitVec 64) (off : Nat)
    (hno : m.toNat < 2 ^ (64 - off)) (hoff : off ≤ 64) (i : Nat) :
    Nat.testBit (((n >>> off) &&& m.toNat) <<< off) i =
      (Nat.testBit n i && (m <<< off).getLsbD i) := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight, BitVec.getLsbD_shiftLeft]
  by_cases hi64 : i < 64
  · by_cases hlt : i < off
    · have hnotle : ¬ off ≤ i := Nat.not_le_of_lt hlt
      simp [hi64, hlt, hnotle]
    · have hle : off ≤ i := Nat.le_of_not_lt hlt
      have hsub64 : i - off < 64 := by omega
      rw [decide_eq_true hle, decide_eq_true hi64, decide_eq_false hlt, Bool.not_false,
          Bool.true_and, Bool.true_and, Bool.true_and, Nat.add_sub_of_le hle,
          BitVec.getLsbD_eq_getElem hsub64, BitVec.getElem_eq_testBit_toNat]
  · have hge : 64 ≤ i := Nat.le_of_not_lt hi64
    rw [decide_eq_false hi64, Bool.false_and, Bool.false_and, Bool.and_false]
    by_cases hle : off ≤ i
    · have hm0 : m.toNat.testBit (i - off) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hno (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hle, hm0]
    · simp [hle]

/-- **Universal Symbolic 8-Lane Little-Endian Roundtrip (`u64_symbolic_8lane_roundtrip`):**
For ANY 8 lane masks `m0..m7` that do not overflow past bit 63 and whose shifted union covers
all 64 wire positions (`0xFFFF_FFFF_FFFF_FFFF#64`), unpacking and repacking is the identity
across **ALL `2^64` values of `x : UInt64`** (`0 bv_decide`, pure-kernel `Nat.testBit`). -/
theorem u64_symbolic_8lane_roundtrip
    (m0 m1 m2 m3 m4 m5 m6 m7 : BitVec 64)
    (h0 : m0.toNat < 2 ^ 64) (h1 : m1.toNat < 2 ^ 56)
    (h2 : m2.toNat < 2 ^ 48) (h3 : m3.toNat < 2 ^ 40)
    (h4 : m4.toNat < 2 ^ 32) (h5 : m5.toNat < 2 ^ 24)
    (h6 : m6.toNat < 2 ^ 16) (h7 : m7.toNat < 2 ^ 8)
    (hcov : (((((((m0 ||| (m1 <<< 8)) ||| (m2 <<< 16)) ||| (m3 <<< 24)) |||
                 (m4 <<< 32)) ||| (m5 <<< 40)) ||| (m6 <<< 48)) ||| (m7 <<< 56)) =
            0xFFFFFFFFFFFFFFFF#64) :
    ∀ (x : UInt64), u64LaneRepack m0 m1 m2 m3 m4 m5 m6 m7 x = x := by
  intro x
  unfold u64LaneRepack
  dsimp only
  have hnat :
      ((x.toNat &&& m0.toNat) |||
       (((x.toNat >>> 8) &&& m1.toNat) <<< 8) |||
       (((x.toNat >>> 16) &&& m2.toNat) <<< 16) |||
       (((x.toNat >>> 24) &&& m3.toNat) <<< 24) |||
       (((x.toNat >>> 32) &&& m4.toNat) <<< 32) |||
       (((x.toNat >>> 40) &&& m5.toNat) <<< 40) |||
       (((x.toNat >>> 48) &&& m6.toNat) <<< 48) |||
       (((x.toNat >>> 56) &&& m7.toNat) <<< 56)) = x.toNat := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hl0 : Nat.testBit (x.toNat &&& m0.toNat) i = (Nat.testBit x.toNat i && m0.getLsbD i) := by
      rw [Nat.testBit_and]
      by_cases hi64 : i < 64
      · rw [BitVec.getLsbD_eq_getElem hi64, BitVec.getElem_eq_testBit_toNat]
      · have hge : 64 ≤ i := Nat.le_of_not_lt hi64
        have hm0 : m0.toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by omega) hge))
        rw [hm0, BitVec.getLsbD_of_ge m0 i hge]
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
        Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
        hl0,
        lane_testBit x.toNat m1 8 h1 (by omega) i,
        lane_testBit x.toNat m2 16 h2 (by omega) i,
        lane_testBit x.toNat m3 24 h3 (by omega) i,
        lane_testBit x.toNat m4 32 h4 (by omega) i,
        lane_testBit x.toNat m5 40 h5 (by omega) i,
        lane_testBit x.toNat m6 48 h6 (by omega) i,
        lane_testBit x.toNat m7 56 h7 (by omega) i]
    have hbit := congrArg (fun w => w.getLsbD i) hcov
    simp only [BitVec.getLsbD_or] at hbit
    have hfactor : ∀ (b p q : Bool), ((b && p) || (b && q)) = (b && (p || q)) := by
      intro b p q; cases b <;> cases p <;> cases q <;> rfl
    rw [hfactor, hfactor, hfactor, hfactor, hfactor, hfactor, hfactor, hbit]
    by_cases hi64 : i < 64
    · have hall : (0xFFFFFFFFFFFFFFFF#64).getLsbD i = true := by
        rw [BitVec.getLsbD_ofNat, decide_eq_true hi64, Bool.true_and]
        have h264 : (0xFFFFFFFFFFFFFFFF : Nat) = 2 ^ 64 - 1 := by decide
        rw [h264, Nat.testBit_two_pow_sub_one, decide_eq_true hi64]
      rw [hall, Bool.and_true]
    · have hge : 64 ≤ i := Nat.le_of_not_lt hi64
      have hhi : x.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toBitVec.isLt (Nat.pow_le_pow_right (by omega) hge))
      rw [hhi, Bool.false_and]
  rw [hnat, UInt64.ofNat_toNat]

/-- Canonical 8-byte `0xFF` instantiation of `u64_symbolic_8lane_roundtrip`. -/
theorem u64_canonical_8byte_roundtrip (x : UInt64) :
    u64LaneRepack 0xFF#64 0xFF#64 0xFF#64 0xFF#64 0xFF#64 0xFF#64 0xFF#64 0xFF#64 x = x :=
  u64_symbolic_8lane_roundtrip 0xFF#64 0xFF#64 0xFF#64 0xFF#64 0xFF#64 0xFF#64 0xFF#64 0xFF#64
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) x

/-- Width-masked low bits of a 64-bit value written/read at `MemWidth`. -/
def maskWidth (w : MemWidth) (val : UInt64) : UInt64 :=
  match w with
  | .b1 => val &&& 0xFF
  | .b2 => val &&& 0xFFFF
  | .b4 => val &&& 0xFFFFFFFF
  | .b8 => val

/-- Byte `k` (`0 ≤ k < 8`) extracted from a `UInt64` in little-endian order. -/
@[inline] def u64ByteLE (val : UInt64) (k : Nat) : UInt8 :=
  ((val >>> (8 * k).toUInt64) &&& 0xFF).toUInt8

private theorem bv_getLsbD_shr_bv {n : Nat} (a b : BitVec n) (j : Nat) :
    (a >>> b).getLsbD j = a.getLsbD (b.toNat + j) :=
  BitVec.getLsbD_ushiftRight a b.toNat j

private theorem bv_getLsbD_shl_bv {n : Nat} (a b : BitVec n) (j : Nat) :
    (a <<< b).getLsbD j = (decide (j < n) && !decide (j < b.toNat) && a.getLsbD (j - b.toNat)) :=
  BitVec.getLsbD_shiftLeft a b.toNat

theorem u64ByteLE_toBitVec (val : UInt64) (k : Nat) (hk : k < 8) :
    (u64ByteLE val k).toBitVec = val.toBitVec.extractLsb' (k * 8) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hsh : ((8 * k).toUInt64.toBitVec % 64).toNat = 8 * k := by
    have h1 : (8 * k).toUInt64.toNat = 8 * k := by
      simp only [Nat.toUInt64, UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_umod, show (64 : BitVec 64).toNat = 64 by decide]
    change (8 * k).toUInt64.toNat % 64 = 8 * k
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  have hmask : (255#64).getLsbD j = true := by
    rw [BitVec.getLsbD_ofNat, decide_eq_true (by omega), Bool.true_and]
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hj
  have hcast : (u64ByteLE val k).toBitVec = ((val >>> (8 * k).toUInt64 &&& 0xFF).toBitVec).setWidth 8 := rfl
  rw [hcast, BitVec.getLsbD_setWidth, UInt64.toBitVec_and, UInt64.toBitVec_shiftRight,
      BitVec.getLsbD_and, bv_getLsbD_shr_bv, BitVec.getLsbD_extractLsb']
  simp only [hj, decide_true, Bool.true_and, show (0xFF : UInt64).toBitVec = 255#64 from rfl,
             hmask, Bool.and_true, Nat.mul_comm k 8, hsh]

theorem byteArray_get!_set!_self (b : ByteArray) (i : Nat) (v : UInt8) (hi : i < b.size) :
    (b.set! i v).get! i = v := by
  cases b with
  | mk data =>
    change ((data.set! i v)[i]!) = v
    have hi' : i < data.size := hi
    simp [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, hi']

theorem byteArray_get!_set!_ne (b : ByteArray) (i j : Nat) (v : UInt8) (hne : i ≠ j) :
    (b.set! i v).get! j = b.get! j := by
  cases b with
  | mk data =>
    change ((data.set! i v)[j]!) = data[j]!
    by_cases hi : i < data.size
    · by_cases hj : j < data.size
      · simp [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, hi, hj, hne]
      · have hj' : ¬ j < (data.setIfInBounds i v).size := by simp [hj]
        simp [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, hj, hj']
    · simp [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hi]

theorem byteArray_get!_writeBytesLE (b : ByteArray) (off : Nat) (w : MemWidth) (val : UInt64)
    (hbounds : off + w.bytes.toNat ≤ b.size) (i : Nat) :
    (writeBytesLE b off w val).get! i =
      if off ≤ i ∧ i < off + w.bytes.toNat then
        u64ByteLE val (i - off)
      else
        b.get! i := by
  cases w with
  | b1 =>
    simp only [memWidth_bytes_b1, writeBytesLE] at hbounds ⊢
    by_cases h0 : i = off
    · subst h0
      rw [byteArray_get!_set!_self b i _ (by omega)]
      simp [u64ByteLE]
    · rw [byteArray_get!_set!_ne b off i _ (Ne.symm h0)]
      have hnot : ¬ (off ≤ i ∧ i < off + 1) := by omega
      simp [hnot]
  | b2 =>
    simp only [memWidth_bytes_b2, writeBytesLE] at hbounds ⊢
    by_cases h1 : i = off + 1
    · subst h1
      rw [byteArray_get!_set!_self _ _ _ (by simp [ByteArray.size_set!]; omega)]
      have hsub : off + 1 - off = 1 := by omega
      simp [u64ByteLE, hsub]
    · rw [byteArray_get!_set!_ne _ (off + 1) i _ (Ne.symm h1)]
      by_cases h0 : i = off
      · subst h0
        rw [byteArray_get!_set!_self b i _ (by omega)]
        simp [u64ByteLE]
      · rw [byteArray_get!_set!_ne b off i _ (Ne.symm h0)]
        have hnot : ¬ (off ≤ i ∧ i < off + 2) := by omega
        simp [hnot]
  | b4 =>
    simp only [memWidth_bytes_b4, writeBytesLE] at hbounds ⊢
    by_cases h3 : i = off + 3
    · subst h3
      rw [byteArray_get!_set!_self _ _ _ (by simp [ByteArray.size_set!]; omega)]
      have hsub : off + 3 - off = 3 := by omega
      simp [u64ByteLE, hsub]
    · rw [byteArray_get!_set!_ne _ (off + 3) i _ (Ne.symm h3)]
      by_cases h2 : i = off + 2
      · subst h2
        rw [byteArray_get!_set!_self _ _ _ (by simp [ByteArray.size_set!]; omega)]
        have hsub : off + 2 - off = 2 := by omega
        simp [u64ByteLE, hsub]
      · rw [byteArray_get!_set!_ne _ (off + 2) i _ (Ne.symm h2)]
        by_cases h1 : i = off + 1
        · subst h1
          rw [byteArray_get!_set!_self _ _ _ (by simp [ByteArray.size_set!]; omega)]
          have hsub : off + 1 - off = 1 := by omega
          simp [u64ByteLE, hsub]
        · rw [byteArray_get!_set!_ne _ (off + 1) i _ (Ne.symm h1)]
          by_cases h0 : i = off
          · subst h0
            rw [byteArray_get!_set!_self b i _ (by omega)]
            simp [u64ByteLE]
          · rw [byteArray_get!_set!_ne b off i _ (Ne.symm h0)]
            have hnot : ¬ (off ≤ i ∧ i < off + 4) := by omega
            simp [hnot]
  | b8 =>
    simp only [memWidth_bytes_b8, writeBytesLE] at hbounds ⊢
    by_cases h7 : i = off + 7
    · subst h7
      rw [byteArray_get!_set!_self _ _ _ (by simp [ByteArray.size_set!]; omega)]
      have hsub : off + 7 - off = 7 := by omega
      simp [u64ByteLE, hsub]
    · rw [byteArray_get!_set!_ne _ (off + 7) i _ (Ne.symm h7)]
      by_cases h6 : i = off + 6
      · subst h6
        rw [byteArray_get!_set!_self _ _ _ (by simp [ByteArray.size_set!]; omega)]
        have hsub : off + 6 - off = 6 := by omega
        simp [u64ByteLE, hsub]
      · rw [byteArray_get!_set!_ne _ (off + 6) i _ (Ne.symm h6)]
        by_cases h5 : i = off + 5
        · subst h5
          rw [byteArray_get!_set!_self _ _ _ (by simp [ByteArray.size_set!]; omega)]
          have hsub : off + 5 - off = 5 := by omega
          simp [u64ByteLE, hsub]
        · rw [byteArray_get!_set!_ne _ (off + 5) i _ (Ne.symm h5)]
          by_cases h4 : i = off + 4
          · subst h4
            rw [byteArray_get!_set!_self _ _ _ (by simp [ByteArray.size_set!]; omega)]
            have hsub : off + 4 - off = 4 := by omega
            simp [u64ByteLE, hsub]
          · rw [byteArray_get!_set!_ne _ (off + 4) i _ (Ne.symm h4)]
            by_cases h3 : i = off + 3
            · subst h3
              rw [byteArray_get!_set!_self _ _ _ (by simp [ByteArray.size_set!]; omega)]
              have hsub : off + 3 - off = 3 := by omega
              simp [u64ByteLE, hsub]
            · rw [byteArray_get!_set!_ne _ (off + 3) i _ (Ne.symm h3)]
              by_cases h2 : i = off + 2
              · subst h2
                rw [byteArray_get!_set!_self _ _ _ (by simp [ByteArray.size_set!]; omega)]
                have hsub : off + 2 - off = 2 := by omega
                simp [u64ByteLE, hsub]
              · rw [byteArray_get!_set!_ne _ (off + 2) i _ (Ne.symm h2)]
                by_cases h1 : i = off + 1
                · subst h1
                  rw [byteArray_get!_set!_self _ _ _ (by simp [ByteArray.size_set!]; omega)]
                  have hsub : off + 1 - off = 1 := by omega
                  simp [u64ByteLE, hsub]
                · rw [byteArray_get!_set!_ne _ (off + 1) i _ (Ne.symm h1)]
                  by_cases h0 : i = off
                  · subst h0
                    rw [byteArray_get!_set!_self b i _ (by omega)]
                    simp [u64ByteLE]
                  · rw [byteArray_get!_set!_ne b off i _ (Ne.symm h0)]
                    have hnot : ¬ (off ≤ i ∧ i < off + 8) := by omega
                    simp [hnot]

private theorem u8_toUInt16_toBitVec (x : UInt8) : x.toUInt16.toBitVec = x.toBitVec.setWidth 16 := rfl
private theorem u8_toUInt32_toBitVec' (x : UInt8) : x.toUInt32.toBitVec = x.toBitVec.setWidth 32 := rfl
private theorem u8_toUInt64_toBitVec (x : UInt8) : x.toUInt64.toBitVec = x.toBitVec.setWidth 64 := rfl
private theorem u16_toUInt64_toBitVec (x : UInt16) : x.toUInt64.toBitVec = x.toBitVec.setWidth 64 := rfl
private theorem u32_toUInt64_toBitVec (x : UInt32) : x.toUInt64.toBitVec = x.toBitVec.setWidth 64 := rfl

private theorem readU32LE_getLsbD (b : ByteArray) (off i : Nat) (hi : i < 32) :
    (readU32LE b off).toBitVec.getLsbD i = (b.get! (off + i / 8)).toBitVec.getLsbD (i % 8) := by
  unfold readU32LE
  rw [UInt32.toBitVec_or, UInt32.toBitVec_or, UInt32.toBitVec_or,
      UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftLeft,
      u8_toUInt32_toBitVec', u8_toUInt32_toBitVec', u8_toUInt32_toBitVec', u8_toUInt32_toBitVec']
  have hs8 : ((8 : UInt32).toBitVec % 32).toNat = 8 := by decide
  have hs16 : ((16 : UInt32).toBitVec % 32).toNat = 16 := by decide
  have hs24 : ((24 : UInt32).toBitVec % 32).toNat = 24 := by decide
  simp only [BitVec.getLsbD_or, bv_getLsbD_shl_bv, BitVec.getLsbD_setWidth,
             hs8, hs16, hs24, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · have hd : i / 8 = 0 := by omega
    have hm : i % 8 = i := by omega
    simp [h8, show i < 16 by omega, show i < 24 by omega, hd, hm]
  · by_cases h16 : i < 16
    · have hd : i / 8 = 1 := by omega
      have hm : i % 8 = i - 8 := by omega
      have hf0 : (b.get! off).toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ i (by omega)
      simp [h8, h16, show i < 24 by omega, show i - 8 < 32 by omega, hd, hm, hf0]
    · by_cases h24 : i < 24
      · have hd : i / 8 = 2 := by omega
        have hm : i % 8 = i - 16 := by omega
        have hf0 : (b.get! off).toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ i (by omega)
        have hf1 : (b.get! (off + 1)).toBitVec.getLsbD (i - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
        simp [h8, h16, h24, show i - 16 < 32 by omega, hd, hm, hf0, hf1]
      · have hd : i / 8 = 3 := by omega
        have hm : i % 8 = i - 24 := by omega
        have hf0 : (b.get! off).toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ i (by omega)
        have hf1 : (b.get! (off + 1)).toBitVec.getLsbD (i - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
        have hf2 : (b.get! (off + 2)).toBitVec.getLsbD (i - 16) = false := BitVec.getLsbD_of_ge _ _ (by omega)
        simp [h8, h16, h24, show i - 24 < 32 by omega, hd, hm, hf0, hf1, hf2]

/-- Pure-kernel bit-level characterization of `readRegionBytes` across all widths `1/2/4/8`. -/
theorem readRegionBytes_getLsbD (r : Sbpf.MemRegion) (w : MemWidth) (off i : Nat) (hi : i < 64) :
    (readRegionBytes r w off).toBitVec.getLsbD i =
      (decide (i < w.bytes.toNat * 8) && (r.data.get! (off + i / 8)).toBitVec.getLsbD (i % 8)) := by
  cases w with
  | b1 =>
    simp only [readRegionBytes, memWidth_bytes_b1, u8_toUInt64_toBitVec, BitVec.getLsbD_setWidth,
               hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · have hd : i / 8 = 0 := by omega
      have hm : i % 8 = i := by omega
      simp [h8, hd, hm]
    · have hf : (r.data.get! off).toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ i (by omega)
      simp [h8, hf]
  | b2 =>
    have hs8 : ((8 : UInt16).toBitVec % 16).toNat = 8 := by decide
    simp only [readRegionBytes, readU16LE, memWidth_bytes_b2, u16_toUInt64_toBitVec,
               UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft,
               u8_toUInt16_toBitVec, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, bv_getLsbD_shl_bv,
               hs8, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · have hd : i / 8 = 0 := by omega
      have hm : i % 8 = i := by omega
      simp [h8, show i < 16 by omega, hd, hm]
    · by_cases h16 : i < 16
      · have hd : i / 8 = 1 := by omega
        have hm : i % 8 = i - 8 := by omega
        have hf0 : (r.data.get! off).toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ i (by omega)
        simp [h8, h16, show i - 8 < 16 by omega, hd, hm, hf0]
      · simp [h16]
  | b4 =>
    simp only [readRegionBytes, memWidth_bytes_b4, u32_toUInt64_toBitVec, BitVec.getLsbD_setWidth,
               hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · simp only [show i < 4 * 8 by omega, decide_true, Bool.true_and]
      exact readU32LE_getLsbD r.data off i h32
    · have hf : (readU32LE r.data off).toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ i (by omega)
      simp [show ¬ (i < 4 * 8) by omega, hf]
  | b8 =>
    have hs32 : ((32 : UInt64).toBitVec % 64).toNat = 32 := by decide
    simp only [readRegionBytes, readU64LE, memWidth_bytes_b8,
               UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, u32_toUInt64_toBitVec,
               BitVec.getLsbD_or, bv_getLsbD_shl_bv, BitVec.getLsbD_setWidth,
               hs32, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · simp only [h32, decide_true, Bool.not_true, Bool.false_and, Bool.or_false,
                 show i < 8 * 8 by omega, Bool.true_and]
      exact readU32LE_getLsbD r.data off i h32
    · have hf : (readU32LE r.data off).toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ i (by omega)
      have hsub : i - 32 < 32 := by omega
      have hsub64 : i - 32 < 64 := by omega
      have hadd : off + 4 + (i - 32) / 8 = off + i / 8 := by omega
      have hmod : (i - 32) % 8 = i % 8 := by omega
      simp only [h32, hf, hsub64, decide_false, decide_true, Bool.not_false, Bool.true_and, Bool.false_or,
                 show i < 8 * 8 by omega]
      rw [readU32LE_getLsbD r.data (off + 4) (i - 32) hsub, hadd, hmod]

/-- **Universal `1/2/4/8`-Byte `GuestMem` Write-Then-Read Roundtrip (`readRegionBytes_writeBytesLE`):**
Writing `val` at width `w` via `writeBytesLE` and reading it back via `readRegionBytes` yields
`maskWidth w val` for EVERY `r`, `w`, `off`, and `val : UInt64`! -/
theorem readRegionBytes_writeBytesLE (r : Sbpf.MemRegion) (off : Nat) (w : MemWidth) (val : UInt64)
    (hbounds : off + w.bytes.toNat ≤ r.data.size) :
    readRegionBytes { r with data := writeBytesLE r.data off w val } w off = maskWidth w val := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [readRegionBytes_getLsbD _ w off i hi]
  by_cases hlt : i < w.bytes.toNat * 8
  · have hdiv : i / 8 < w.bytes.toNat := by omega
    have hbyte := byteArray_get!_writeBytesLE r.data off w val hbounds (off + i / 8)
    have hin : off ≤ off + i / 8 ∧ off + i / 8 < off + w.bytes.toNat := by omega
    simp only [hin, _root_.and_self, ↓reduceIte, Nat.add_sub_cancel_left] at hbyte
    rw [decide_eq_true hlt, Bool.true_and, hbyte,
        u64ByteLE_toBitVec val (i / 8) (by cases w <;> simp at hdiv ⊢ <;> omega),
        BitVec.getLsbD_extractLsb']
    have hmod8 : i % 8 < 8 := Nat.mod_lt i (by decide)
    have hmul : i / 8 * 8 + i % 8 = i := by omega
    simp only [hmod8, decide_true, Bool.true_and, hmul]
    cases w with
    | b1 =>
      simp only [maskWidth, UInt64.toBitVec_and, BitVec.getLsbD_and]
      have hm : (0xFF : UInt64).toBitVec.getLsbD i = true := by
        change (BitVec.ofNat 64 (2 ^ 8 - 1)).getLsbD i = true
        rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
        simp [hi, show i < 8 by simp at hlt; omega]
      rw [hm, Bool.and_true]
    | b2 =>
      simp only [maskWidth, UInt64.toBitVec_and, BitVec.getLsbD_and]
      have hm : (0xFFFF : UInt64).toBitVec.getLsbD i = true := by
        change (BitVec.ofNat 64 (2 ^ 16 - 1)).getLsbD i = true
        rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
        simp [hi, show i < 16 by simp at hlt; omega]
      rw [hm, Bool.and_true]
    | b4 =>
      simp only [maskWidth, UInt64.toBitVec_and, BitVec.getLsbD_and]
      have hm : (0xFFFFFFFF : UInt64).toBitVec.getLsbD i = true := by
        change (BitVec.ofNat 64 (2 ^ 32 - 1)).getLsbD i = true
        rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
        simp [hi, show i < 32 by simp at hlt; omega]
      rw [hm, Bool.and_true]
    | b8 => rfl
  · rw [decide_eq_false hlt, Bool.false_and]
    cases w with
    | b1 =>
      simp only [maskWidth, UInt64.toBitVec_and, BitVec.getLsbD_and]
      have hm : (0xFF : UInt64).toBitVec.getLsbD i = false := by
        change (BitVec.ofNat 64 (2 ^ 8 - 1)).getLsbD i = false
        rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
        simp [hi, show ¬ (i < 8) by simp at hlt; omega]
      rw [hm, Bool.and_false]
    | b2 =>
      simp only [maskWidth, UInt64.toBitVec_and, BitVec.getLsbD_and]
      have hm : (0xFFFF : UInt64).toBitVec.getLsbD i = false := by
        change (BitVec.ofNat 64 (2 ^ 16 - 1)).getLsbD i = false
        rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
        simp [hi, show ¬ (i < 16) by simp at hlt; omega]
      rw [hm, Bool.and_false]
    | b4 =>
      simp only [maskWidth, UInt64.toBitVec_and, BitVec.getLsbD_and]
      have hm : (0xFFFFFFFF : UInt64).toBitVec.getLsbD i = false := by
        change (BitVec.ofNat 64 (2 ^ 32 - 1)).getLsbD i = false
        rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
        simp [hi, show ¬ (i < 32) by simp at hlt; omega]
      rw [hm, Bool.and_false]
    | b8 =>
      simp at hlt; omega

end LittleEndianBridge

/-! ## 3. Canonical LA48 `NativeArenaDisjoint` & 4-Region `GuestMem` Non-Aliasing Bridge -/

section DisjointArena

/-- Canonical LA48 user-space address ceiling (`2^47 = 0x0000_8000_0000_0000`). -/
abbrev la48UserLimit : Nat := 2 ^ 47

/-- Contiguous host virtual-memory byte span `[base, base + len)`. -/
structure HostSpan where
  base : BitVec 64
  len  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Every byte in `[sp.base, sp.base + sp.len)` lies strictly in canonical `< 2^47` LA48 user space
(never wraps around 64 bits and is canonical on both LA48 and LA57 x86-64 / ARMv8-A). -/
def HostSpan.canonicalLa48 (sp : HostSpan) : Prop :=
  sp.base.toNat + sp.len < la48UserLimit

/-- Half-open intervals `[a.base, a.base + a.len)` and `[b.base, b.base + b.len)` are disjoint. -/
def HostSpan.disjoint (a b : HostSpan) : Prop :=
  a.base.toNat + a.len ≤ b.base.toNat ∨ b.base.toNat + b.len ≤ a.base.toNat

theorem HostSpan.disjoint_symm {a b : HostSpan} (h : a.disjoint b) : b.disjoint a :=
  h.symm

theorem HostSpan.canonicalLa48_implies_x86_canonical {sp : HostSpan}
    (hcan : sp.canonicalLa48) (la57 : Bool) {i : Nat} (hi : i < sp.len) :
    ZellicX86.Addr.canonical la57 (ZellicX86.Addr.add sp.base i) = true := by
  unfold HostSpan.canonicalLa48 la48UserLimit at hcan
  unfold ZellicX86.Addr.add ZellicX86.Addr.canonical
  have hlt : sp.base.toNat + i < 2 ^ 47 := by omega
  have hadd : (sp.base + BitVec.ofNat 64 i).toNat = sp.base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  cases la57 with
  | false =>
    have htop : (sp.base + BitVec.ofNat 64 i) >>> 47 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, hadd, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt hlt
    simp [htop]
  | true =>
    have htop : (sp.base + BitVec.ofNat 64 i) >>> 56 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, hadd, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (by omega)
    simp [htop]

/-- Complete 7-span native JIT arena layout:
1. W^X executable JIT code buffer `[codeBase, codeBase + codeBytes)`
2. `TrjittNativeCtx` ABI struct `[ctxBase, ctxBase + 248)`
3. Host call-frame stack `[spBase, spBase + spSize)` (with `spTop = spBase + spSize`)
4. Guest `rodata` `[rodataPtr, rodataPtr + rodataLen)` (read-only)
5. Guest `stack` `[stackPtr, stackPtr + stackLen)` (writable iff `stackWritable`)
6. Guest `heap` `[heapPtr, heapPtr + heapLen)` (writable iff `heapWritable`)
7. Guest `input` `[inputPtr, inputPtr + inputLen)` (writable iff `inputWritable`). -/
structure NativeArena where
  codeBase  : BitVec 64
  codeBytes : Nat
  ctxBase   : BitVec 64
  spBase    : BitVec 64
  spSize    : Nat
  rodataPtr : BitVec 64
  rodataLen : Nat
  stackPtr  : BitVec 64
  stackLen  : Nat
  heapPtr   : BitVec 64
  heapLen   : Nat
  inputPtr  : BitVec 64
  inputLen  : Nat
  stackWritable : Bool := true
  heapWritable  : Bool := true
  inputWritable : Bool := true
  deriving DecidableEq, Repr, Inhabited

def NativeArena.codeSpan (a : NativeArena) : HostSpan := ⟨a.codeBase, a.codeBytes⟩
def NativeArena.ctxSpan (a : NativeArena) : HostSpan := ⟨a.ctxBase, 248⟩
def NativeArena.hostSpSpan (a : NativeArena) : HostSpan := ⟨a.spBase, a.spSize⟩
def NativeArena.rodataSpan (a : NativeArena) : HostSpan := ⟨a.rodataPtr, a.rodataLen⟩
def NativeArena.stackSpan (a : NativeArena) : HostSpan := ⟨a.stackPtr, a.stackLen⟩
def NativeArena.heapSpan (a : NativeArena) : HostSpan := ⟨a.heapPtr, a.heapLen⟩
def NativeArena.inputSpan (a : NativeArena) : HostSpan := ⟨a.inputPtr, a.inputLen⟩

def NativeArena.regionPtr (a : NativeArena) : MemRegionId → BitVec 64
  | .stack  => a.stackPtr
  | .input  => a.inputPtr
  | .heap   => a.heapPtr
  | .rodata => a.rodataPtr

def NativeArena.regionLen (a : NativeArena) : MemRegionId → Nat
  | .stack  => a.stackLen
  | .input  => a.inputLen
  | .heap   => a.heapLen
  | .rodata => a.rodataLen

/-- Whether guest region `rid` accepts stores (`rodata` never does). -/
def NativeArena.regionWritable (a : NativeArena) : MemRegionId → Bool
  | .stack  => a.stackWritable
  | .input  => a.inputWritable
  | .heap   => a.heapWritable
  | .rodata => false

/-- The length native stores are checked against (`TrjittNativeCtx.{stack,heap,input}_wlen`):
the region length when it is writable, `0` (every store misses) when it is not. -/
def NativeArena.regionWriteLen (a : NativeArena) (rid : MemRegionId) : Nat :=
  if a.regionWritable rid then a.regionLen rid else 0

def NativeArena.regionSpan (a : NativeArena) (rid : MemRegionId) : HostSpan :=
  ⟨a.regionPtr rid, a.regionLen rid⟩

/-- Ordered list of all 7 spans in a `NativeArena`. -/
def NativeArena.allSpans (a : NativeArena) : List HostSpan :=
  [a.codeSpan, a.ctxSpan, a.hostSpSpan, a.rodataSpan, a.stackSpan, a.heapSpan, a.inputSpan]

@[simp] theorem NativeArena.allSpans_length (a : NativeArena) : a.allSpans.length = 7 := rfl
@[simp] theorem NativeArena.ctxSpan_len (a : NativeArena) : a.ctxSpan.len = 248 := rfl

/-- **Canonical LA48 Disjoint Arena Invariant (`NativeArenaDisjoint`):**
Every one of the 7 spans (`code`, `ctx[248]`, `hostStack`, `rodata`, `stack`, `heap`, `input`)
lies strictly below `2^47` (LA48 canonical user space) AND every pair of distinct spans is
strictly disjoint! -/
def NativeArenaDisjoint (a : NativeArena) : Prop :=
  (∀ i (hi : i < a.allSpans.length), a.allSpans[i].canonicalLa48) ∧
  (∀ i j (hi : i < a.allSpans.length) (hj : j < a.allSpans.length),
    i ≠ j → a.allSpans[i].disjoint a.allSpans[j])

def regionSpanIdx : MemRegionId → Fin 7
  | .rodata => ⟨3, by decide⟩
  | .stack  => ⟨4, by decide⟩
  | .heap   => ⟨5, by decide⟩
  | .input  => ⟨6, by decide⟩

theorem NativeArena.regionSpan_eq_allSpans (a : NativeArena) (rid : MemRegionId) :
    a.regionSpan rid = a.allSpans[(regionSpanIdx rid).val]'(by simp [NativeArena.allSpans_length]) := by
  cases rid <;> rfl

theorem NativeArenaDisjoint.region_canonical {a : NativeArena} (hd : NativeArenaDisjoint a) (rid : MemRegionId) :
    (a.regionSpan rid).canonicalLa48 := by
  rw [NativeArena.regionSpan_eq_allSpans a rid]
  exact hd.1 (regionSpanIdx rid).val (by simp [NativeArena.allSpans_length])

theorem NativeArenaDisjoint.code_canonical {a : NativeArena} (hd : NativeArenaDisjoint a) :
    a.codeSpan.canonicalLa48 := hd.1 0 (by simp [NativeArena.allSpans_length])

theorem NativeArenaDisjoint.ctx_canonical {a : NativeArena} (hd : NativeArenaDisjoint a) :
    a.ctxSpan.canonicalLa48 := hd.1 1 (by simp [NativeArena.allSpans_length])

theorem NativeArenaDisjoint.hostSp_canonical {a : NativeArena} (hd : NativeArenaDisjoint a) :
    a.hostSpSpan.canonicalLa48 := hd.1 2 (by simp [NativeArena.allSpans_length])

theorem NativeArenaDisjoint.region_disjoint_ctx {a : NativeArena} (hd : NativeArenaDisjoint a) (rid : MemRegionId) :
    (a.regionSpan rid).disjoint a.ctxSpan := by
  rw [NativeArena.regionSpan_eq_allSpans a rid]
  exact hd.2 (regionSpanIdx rid).val 1
    (by simp [NativeArena.allSpans_length])
    (by simp [NativeArena.allSpans_length])
    (by cases rid <;> decide)

theorem NativeArenaDisjoint.region_disjoint_code {a : NativeArena} (hd : NativeArenaDisjoint a) (rid : MemRegionId) :
    (a.regionSpan rid).disjoint a.codeSpan := by
  rw [NativeArena.regionSpan_eq_allSpans a rid]
  exact hd.2 (regionSpanIdx rid).val 0
    (by simp [NativeArena.allSpans_length])
    (by simp [NativeArena.allSpans_length])
    (by cases rid <;> decide)

theorem NativeArenaDisjoint.region_disjoint_hostSp {a : NativeArena} (hd : NativeArenaDisjoint a) (rid : MemRegionId) :
    (a.regionSpan rid).disjoint a.hostSpSpan := by
  rw [NativeArena.regionSpan_eq_allSpans a rid]
  exact hd.2 (regionSpanIdx rid).val 2
    (by simp [NativeArena.allSpans_length])
    (by simp [NativeArena.allSpans_length])
    (by cases rid <;> decide)

theorem NativeArenaDisjoint.region_disjoint_region {a : NativeArena} (hd : NativeArenaDisjoint a)
    {r1 r2 : MemRegionId} (hne : r1 ≠ r2) :
    (a.regionSpan r1).disjoint (a.regionSpan r2) := by
  rw [NativeArena.regionSpan_eq_allSpans a r1, NativeArena.regionSpan_eq_allSpans a r2]
  exact hd.2 (regionSpanIdx r1).val (regionSpanIdx r2).val
    (by simp [NativeArena.allSpans_length])
    (by simp [NativeArena.allSpans_length])
    (by cases r1 <;> cases r2 <;> simp [regionSpanIdx] at hne ⊢ <;> decide)

theorem NativeArenaDisjoint.hostSp_disjoint_ctx {a : NativeArena} (hd : NativeArenaDisjoint a) :
    a.hostSpSpan.disjoint a.ctxSpan :=
  hd.2 2 1 (by simp [NativeArena.allSpans_length]) (by simp [NativeArena.allSpans_length]) (by decide)

theorem NativeArenaDisjoint.hostSp_disjoint_code {a : NativeArena} (hd : NativeArenaDisjoint a) :
    a.hostSpSpan.disjoint a.codeSpan :=
  hd.2 2 0 (by simp [NativeArena.allSpans_length]) (by simp [NativeArena.allSpans_length]) (by decide)

theorem NativeArenaDisjoint.hostSp_disjoint_region {a : NativeArena} (hd : NativeArenaDisjoint a) (rid : MemRegionId) :
    a.hostSpSpan.disjoint (a.regionSpan rid) :=
  (hd.region_disjoint_hostSp rid).symm

theorem NativeArenaDisjoint.ctx_disjoint_region {a : NativeArena} (hd : NativeArenaDisjoint a) (rid : MemRegionId) :
    a.ctxSpan.disjoint (a.regionSpan rid) :=
  (hd.region_disjoint_ctx rid).symm

theorem NativeArenaDisjoint.ctx_disjoint_hostSp {a : NativeArena} (hd : NativeArenaDisjoint a) :
    a.ctxSpan.disjoint a.hostSpSpan :=
  hd.hostSp_disjoint_ctx.symm

theorem NativeArenaDisjoint.ctx_disjoint_code {a : NativeArena} (hd : NativeArenaDisjoint a) :
    a.ctxSpan.disjoint a.codeSpan :=
  hd.2 1 0 (by simp [NativeArena.allSpans_length]) (by simp [NativeArena.allSpans_length]) (by decide)


theorem memRegion_offsetOf_bounds {r : Sbpf.MemRegion} {vaddr len : UInt64} {off : Nat}
    (h : r.offsetOf vaddr len = some off) :
    off + len.toNat ≤ r.data.size := by
  unfold MemRegion.offsetOf at h
  split at h
  · dsimp only at h
    split at h
    · injection h with h; subst h; assumption
    · cases h
  · cases h

/-! ### Concrete Non-Vacuity Arena, VM & `LiveWindow` Witness (`0 sorry`, `0 bv_decide`) -/

/-- Concrete 7-span canonical LA48 `NativeArena` witnessing `NativeArenaDisjoint` + 64-frame host stack. -/
def witnessArena : NativeArena :=
  { codeBase  := 0x00100000#64
    codeBytes := 4096
    ctxBase   := 0x00200000#64
    spBase    := 0x00300000#64
    spSize    := 4096
    rodataPtr := 0x00400000#64
    rodataLen := 64
    stackPtr  := 0x00500000#64
    stackLen  := 4096
    heapPtr   := 0x00600000#64
    heapLen   := 4096
    inputPtr  := 0x00700000#64
    inputLen  := 4096 }

/-- Concrete `Sbpf.VmState` with standard Solana virtual addresses (`0x1_0000_0000`..`0x4_0000_0000`)
and zero-initialized guest memory matching `witnessArena`. -/
def witnessVm : Sbpf.VmState :=
  { pc := 0
    regs := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000000]
    mem :=
      { rodata := ⟨0x100000000, ByteArray.mk (Array.replicate 64 0), false⟩
        stack  := ⟨0x200000000, ByteArray.mk (Array.replicate 4096 0), true⟩
        heap   := ⟨0x300000000, ByteArray.mk (Array.replicate 4096 0), true⟩
        input  := ⟨0x400000000, ByteArray.mk (Array.replicate 4096 0), true⟩ }
    frames := #[]
    cu := 100000 }

/-- Concrete writable stack `LiveWindow` valid over `witnessVm`. -/
def witnessWin : LiveWindow :=
  { region := .stack, baseReg := 10, baseVal := 0x200000000, minOff := 0, span := 64, hostOff := 0, writable := true }

theorem witnessArena_disjoint : NativeArenaDisjoint witnessArena := by
  refine ⟨fun i hi => ?_, fun i j hi hj hne => ?_⟩
  · match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [NativeArena.allSpans, witnessArena, NativeArena.codeSpan, NativeArena.ctxSpan,
                 NativeArena.hostSpSpan, NativeArena.rodataSpan, NativeArena.stackSpan,
                 NativeArena.heapSpan, NativeArena.inputSpan,
                 List.getElem_cons_zero, List.getElem_cons_succ, HostSpan.canonicalLa48, la48UserLimit]
      decide
    | _ + 7 => simp [NativeArena.allSpans_length] at hi; omega
  · match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => exact absurd rfl hne
    | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6
    | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6
    | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6
    | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6
    | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6
    | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 =>
      simp only [NativeArena.allSpans, witnessArena, NativeArena.codeSpan, NativeArena.ctxSpan,
                 NativeArena.hostSpSpan, NativeArena.rodataSpan, NativeArena.stackSpan,
                 NativeArena.heapSpan, NativeArena.inputSpan,
                 List.getElem_cons_zero, List.getElem_cons_succ, HostSpan.disjoint]
      decide
    | _ + 7, _ => simp [NativeArena.allSpans_length] at hi; omega
    | _, _ + 7 => simp [NativeArena.allSpans_length] at hj; omega

theorem witnessWin_valid : WinValid witnessVm witnessWin := by
  refine ⟨rfl, by decide, by decide, ?_, fun _ => ⟨rfl, by decide⟩, trivial⟩
  show (witnessVm.mem.stack).offsetOf (0x200000000 + sextInt64 0) (UInt64.ofNat 64) = some 0
  unfold MemRegion.offsetOf witnessVm
  have hsz : (ByteArray.mk (Array.replicate 4096 0)).size = 4096 := by simp [ByteArray.size]
  simp only [hsz]
  decide

/-- **Concrete Non-Vacuity Witness (`nativeArenaDisjoint_nonVacuous_witness`):**
Proves `NativeArenaDisjoint`, `64 * 48 ≤ spSize`, 16-byte aligned `spTop`, and `WinValid` are
jointly satisfiable by a concrete canonical LA48 arena and sBPF VM state! -/
theorem nativeArenaDisjoint_nonVacuous_witness :
    ∃ (arena : NativeArena) (vm : Sbpf.VmState) (lw : LiveWindow),
      NativeArenaDisjoint arena ∧
      64 * 48 ≤ arena.spSize ∧
      (arena.spBase + BitVec.ofNat 64 arena.spSize).toNat % 16 = 0 ∧
      WinValid vm lw :=
  ⟨witnessArena, witnessVm, witnessWin, witnessArena_disjoint, by decide, by decide, witnessWin_valid⟩

end DisjointArena

end Trjitt.Emit.MemAndCallSim
