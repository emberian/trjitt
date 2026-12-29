-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatFwdNibbles
import Trjitt.Tactics.OpenPrivate

/-!
# The first word of a slot, field by field

What `tagOf`, `opOf`, `dstOf`, `srcOf`, `offOf` read of `packLo`, and that the words `forward` writes are `packLo` of the new fields.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Fwd

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Ir.IrOpView (packLo packHi byte0 byte1 byte2 byte3 half2 half3)

open_private Trjitt.FastByteSlab.u32_shl_getLsbD Trjitt.FastByteSlab.u32_shr_getLsbD Trjitt.FastByteSlab.u32_toUInt8_getLsbD Trjitt.FastByteSlab.u8_toUInt32_getLsbD from Trjitt.FastByteSlab
open_private Trjitt.Ir.IrOpView.packLo_getLsbD from Trjitt.Ir.PackedCodec

theorem shl32 (x s : UInt32) (hs : s.toNat < 32) (i : Nat) (hi : i < 32) : (x <<< s).toBitVec.getLsbD i = (decide (s.toNat ≤ i) && x.toBitVec.getLsbD (i - s.toNat)) :=
  u32_shl_getLsbD x s hs i hi
theorem shr32 (x s : UInt32) (hs : s.toNat < 32) (i : Nat) : (x >>> s).toBitVec.getLsbD i = x.toBitVec.getLsbD (s.toNat + i) :=
  u32_shr_getLsbD x s hs i
theorem b32to8 (x : UInt32) (i : Nat) (hi : i < 8) : x.toUInt8.toBitVec.getLsbD i = x.toBitVec.getLsbD i :=
  u32_toUInt8_getLsbD x i hi
theorem b8to32 (x : UInt8) (i : Nat) : x.toUInt32.toBitVec.getLsbD i = (decide (i < 8) && x.toBitVec.getLsbD i) :=
  u8_toUInt32_getLsbD x i
theorem b32to16 (x : UInt32) (i : Nat) (hi : i < 16) : x.toUInt16.toBitVec.getLsbD i = x.toBitVec.getLsbD i := by
  have h : x.toUInt16.toBitVec = x.toBitVec.setWidth 16 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt32.toNat_toUInt16 _
  rw [h, BitVec.getLsbD_setWidth]; simp [hi]
theorem pack_bit (b0 b1 b2 b3 : UInt8) (a b : UInt16) (i : Nat) (hi : i < 64) : (packLo b0 b1 b2 b3 a b).toBitVec.getLsbD i =
    if i < 8 then b0.toBitVec.getLsbD i else if i < 16 then b1.toBitVec.getLsbD (i - 8) else if i < 24 then b2.toBitVec.getLsbD (i - 16) else if i < 32 then b3.toBitVec.getLsbD (i - 24)
    else if i < 48 then a.toBitVec.getLsbD (i - 32) else b.toBitVec.getLsbD (i - 48) :=
  packLo_getLsbD b0 b1 b2 b3 a b i hi
/-- A number has no bits above its size. -/
theorem high_zero (x : UInt32) (n : Nat) (h : x.toNat < 2 ^ n) (i : Nat) (hi : n ≤ i) : x.toBitVec.getLsbD i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))

theorem ext64 {a b : UInt64} (h : ∀ i < 64, a.toBitVec.getLsbD i = b.toBitVec.getLsbD i) : a = b := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i hi => h i hi)
theorem ext32 {a b : UInt32} (h : ∀ i < 32, a.toBitVec.getLsbD i = b.toBitVec.getLsbD i) : a = b := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i hi => h i hi)

/-! ## Fields -/

section
variable (b0 b1 b2 b3 : UInt8) (a b : UInt16)

theorem and32 (x y : UInt32) (i : Nat) : (x &&& y).toBitVec.getLsbD i = (x.toBitVec.getLsbD i && y.toBitVec.getLsbD i) := by rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
theorem or32 (x y : UInt32) (i : Nat) : (x ||| y).toBitVec.getLsbD i = (x.toBitVec.getLsbD i || y.toBitVec.getLsbD i) := by rw [UInt32.toBitVec_or, BitVec.getLsbD_or]
theorem and64 (x y : UInt64) (i : Nat) : (x &&& y).toBitVec.getLsbD i = (x.toBitVec.getLsbD i && y.toBitVec.getLsbD i) := by rw [UInt64.toBitVec_and, BitVec.getLsbD_and]
theorem or64 (x y : UInt64) (i : Nat) : (x ||| y).toBitVec.getLsbD i = (x.toBitVec.getLsbD i || y.toBitVec.getLsbD i) := by rw [UInt64.toBitVec_or, BitVec.getLsbD_or]
theorem ff_bit : ∀ k : Fin 32, (0xFF : UInt32).toBitVec.getLsbD k.val = decide (k.val < 8) := by decide

theorem tag_pack : tagOf (packLo b0 b1 b2 b3 a b) = b0.toUInt32 := ext32 fun i hi => by
  unfold tagOf
  rw [and32, ff_bit ⟨i, hi⟩, to32 _ _ hi, pack_bit _ _ _ _ _ _ _ (by omega), b8to32]
  by_cases h : i < 8 <;> simp [h]
theorem op_pack : opOf (packLo b0 b1 b2 b3 a b) = b1.toUInt32 := ext32 fun i hi => by
  show (HShiftRight.hShiftRight (packLo b0 b1 b2 b3 a b).toUInt32 (8 : UInt32) &&& 0xFF).toBitVec.getLsbD i = _
  rw [and32, ff_bit ⟨i, hi⟩, shr32 _ _ (by decide), b8to32, show (8 : UInt32).toNat = 8 from rfl]
  by_cases h : i < 8
  · rw [to32 _ _ (by omega), pack_bit _ _ _ _ _ _ _ (by omega)]
    simp [h, show ¬ (8 + i < 8) by omega, show 8 + i < 16 by omega]
  · simp [h]
theorem dst_pack : dstOf (packLo b0 b1 b2 b3 a b) = b2.toUInt32 := ext32 fun i hi => by
  show (HShiftRight.hShiftRight (packLo b0 b1 b2 b3 a b).toUInt32 (16 : UInt32) &&& 0xFF).toBitVec.getLsbD i = _
  rw [and32, ff_bit ⟨i, hi⟩, shr32 _ _ (by decide), b8to32, show (16 : UInt32).toNat = 16 from rfl]
  by_cases h : i < 8
  · rw [to32 _ _ (by omega), pack_bit _ _ _ _ _ _ _ (by omega)]
    simp [h, show ¬ (16 + i < 8) by omega, show ¬ (16 + i < 16) by omega, show 16 + i < 24 by omega]
  · simp [h]
theorem src_pack : srcOf (packLo b0 b1 b2 b3 a b) = b3.toUInt32 := ext32 fun i hi => by
  show (HShiftRight.hShiftRight (packLo b0 b1 b2 b3 a b).toUInt32 (24 : UInt32)).toBitVec.getLsbD i = _
  rw [shr32 _ _ (by decide), b8to32, show (24 : UInt32).toNat = 24 from rfl]
  by_cases h : i < 8
  · rw [to32 _ _ (by omega), pack_bit _ _ _ _ _ _ _ (by omega)]
    simp [h, show ¬ (24 + i < 8) by omega, show ¬ (24 + i < 16) by omega, show ¬ (24 + i < 24) by omega, show 24 + i < 32 by omega]
  · simp [h]; omega
theorem off_pack : offOf (packLo b0 b1 b2 b3 a b) = a.toInt16.toInt32.toUInt32 := by
  show (half2 (packLo b0 b1 b2 b3 a b)).toInt16.toInt32.toUInt32 = _
  rw [IrOpView.half2_packLo]
theorem key_pack (h : b1 < 32) : keyOf (packLo b0 b1 b2 b3 a b) = 0x0B02 ↔ b0 = 2 ∧ b1 = 11 := by
  have e : keyOf (packLo b0 b1 b2 b3 a b) = b0.toUInt32 ||| (b1.toUInt32 <<< 8) := ext32 fun i hi => by
    unfold keyOf
    have hF : ∀ k : Fin 32, (0xFFFF : UInt32).toBitVec.getLsbD k.val = decide (k.val < 16) := by decide
    rw [and32, hF ⟨i, hi⟩, to32 _ _ hi, pack_bit b0 b1 b2 b3 a b i (by omega), or32, shl32 _ _ (by decide) _ hi, b8to32, b8to32, show (8 : UInt32).toNat = 8 from rfl]
    by_cases h8 : i < 8
    · simp [h8, show i < 16 by omega, show ¬ (8 ≤ i) by omega]
    · by_cases h16 : i < 16
      · simp [h8, h16, show 8 ≤ i by omega, show i - 8 < 8 by omega]
      · simp [h8, h16, show ¬ (i - 8 < 8) by omega]
  rw [e]
  constructor
  · intro h
    have h1 : b0 = 2 := by
      have := congrArg UInt32.toUInt8 h
      have k : (b0.toUInt32 ||| (b1.toUInt32 <<< 8)).toUInt8 = b0 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i hi => by
        rw [b32to8 _ _ hi, or32, shl32 _ _ (by decide) _ (by omega), b8to32]
        rw [show (8 : UInt32).toNat = 8 from rfl]; simp [hi, show ¬ (8 ≤ i) by omega])
      rw [k] at this; exact this
    refine ⟨h1, ?_⟩
    have := congrArg (fun x : UInt32 => (x >>> 8).toUInt8) h
    have k : ((b0.toUInt32 ||| (b1.toUInt32 <<< 8)) >>> 8).toUInt8 = b1 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i hi => by
      rw [b32to8 _ _ hi, shr32 _ _ (by decide), or32, shl32 _ _ (by decide) _ (by show 8 + i < 32; omega), b8to32, b8to32, show (8 : UInt32).toNat = 8 from rfl]
      simp [hi, show ¬ (8 + i < 8) by omega])
    simp only [k] at this; exact this
  · rintro ⟨rfl, rfl⟩; rfl

/-! ## Words written -/

theorem small8 {r : UInt32} (h : r < 16) (i : Nat) (hi : 8 ≤ i) : r.toBitVec.getLsbD i = false := high_zero r 8 (Nat.lt_trans (lt16 h) (by decide)) i hi

theorem withSrc_pack {r : UInt32} (h : r < 16) : withSrc (packLo b0 b1 b2 b3 a b) r = packLo b0 b1 b2 r.toUInt8 a b := ext64 fun i hi => by
  have hF : ∀ k : Fin 64, (0xFFFFFFFF00FFFFFF : UInt64).toBitVec.getLsbD k.val = !decide (24 ≤ k.val ∧ k.val < 32) := by decide
  show ((packLo b0 b1 b2 b3 a b &&& 0xFFFFFFFF00FFFFFF) ||| HShiftLeft.hShiftLeft r.toUInt64 (24 : UInt64)).toBitVec.getLsbD i = _
  rw [or64, and64, hF ⟨i, hi⟩, shl64 _ _ (by decide) _ hi, pack_bit _ _ _ _ _ _ _ hi, pack_bit _ _ _ _ _ _ _ hi, to64, show (24 : UInt64).toNat = 24 from rfl]
  by_cases h1 : i < 24
  · simp [h1, show ¬ (24 ≤ i) by omega]
  · by_cases h2 : i < 32
    · rw [b32to8 r (i - 24) (by omega)]; simp [h1, h2, show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show 24 ≤ i by omega, show i - 24 < 32 by omega]
    · rw [small8 h _ (by omega)]; simp [h1, h2, show ¬ (i < 8) by omega, show ¬ (i < 16) by omega]
theorem withDst_pack {r : UInt32} (h : r < 16) : withDst (packLo b0 b1 b2 b3 a b) r = packLo b0 b1 r.toUInt8 b3 a b := ext64 fun i hi => by
  have hF : ∀ k : Fin 64, (0xFFFFFFFFFF00FFFF : UInt64).toBitVec.getLsbD k.val = !decide (16 ≤ k.val ∧ k.val < 24) := by decide
  show ((packLo b0 b1 b2 b3 a b &&& 0xFFFFFFFFFF00FFFF) ||| HShiftLeft.hShiftLeft r.toUInt64 (16 : UInt64)).toBitVec.getLsbD i = _
  rw [or64, and64, hF ⟨i, hi⟩, shl64 _ _ (by decide) _ hi, pack_bit _ _ _ _ _ _ _ hi, pack_bit _ _ _ _ _ _ _ hi, to64, show (16 : UInt64).toNat = 16 from rfl]
  by_cases h1 : i < 16
  · simp [h1, show ¬ (16 ≤ i) by omega]
  · by_cases h2 : i < 24
    · rw [b32to8 r (i - 16) (by omega)]; simp [h1, h2, show ¬ (i < 8) by omega, show 16 ≤ i by omega, show i - 16 < 32 by omega]
    · rw [small8 h _ (by omega)]; simp [h1, h2, show ¬ (i < 8) by omega]
theorem withOff_pack (off : UInt32) : withOff (packLo b0 b1 b2 b3 a b) off = packLo b0 b1 b2 b3 off.toUInt16 b := ext64 fun i hi => by
  have hF : ∀ k : Fin 64, (0xFFFF0000FFFFFFFF : UInt64).toBitVec.getLsbD k.val = !decide (32 ≤ k.val ∧ k.val < 48) := by decide
  show ((packLo b0 b1 b2 b3 a b &&& 0xFFFF0000FFFFFFFF) ||| HShiftLeft.hShiftLeft (off &&& 0xFFFF).toUInt64 (32 : UInt64)).toBitVec.getLsbD i = _
  rw [or64, and64, hF ⟨i, hi⟩, shl64 _ _ (by decide) _ hi, pack_bit _ _ _ _ _ _ _ hi, pack_bit _ _ _ _ _ _ _ hi, to64, show (32 : UInt64).toNat = 32 from rfl, and32]
  have hG : ∀ k : Nat, (0xFFFF : UInt32).toBitVec.getLsbD k = decide (k < 16) := fun k => by
    by_cases hk : k < 32
    · exact (by decide : ∀ k : Fin 32, (0xFFFF : UInt32).toBitVec.getLsbD k.val = decide (k.val < 16)) ⟨k, hk⟩
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp; omega
  rw [hG]
  by_cases h1 : i < 32
  · simp [h1, show ¬ (32 ≤ i) by omega]
  · by_cases h2 : i < 48
    · rw [b32to16 _ _ (by omega)]; simp [h1, h2, show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show ¬ (i < 24) by omega, show 32 ≤ i by omega, show i - 32 < 32 by omega, show i - 32 < 16 by omega]
    · simp [h1, h2, show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show ¬ (i < 24) by omega, show ¬ (i - 32 < 16) by omega]

theorem zero8 (i : Nat) : (0 : UInt8).toBitVec.getLsbD i = false := by simp
theorem zero16 (i : Nat) : (0 : UInt16).toBitVec.getLsbD i = false := by simp
end

theorem and_ffff (x : UInt32) (i : Nat) : (x &&& 0xFFFF).toBitVec.getLsbD i = (decide (i < 16) && x.toBitVec.getLsbD i) := by
  rw [and32]
  by_cases hk : i < 32
  · rw [(by decide : ∀ k : Fin 32, (0xFFFF : UInt32).toBitVec.getLsbD k.val = decide (k.val < 16)) ⟨i, hk⟩, Bool.and_comm]
  · rw [BitVec.getLsbD_of_ge _ _ (show 32 ≤ i by omega)]; simp

/-- A register move made of a frame load. -/
theorem mov_word {d r : UInt32} (hd : d < 16) :
    (0x0B02 : UInt64) ||| (HShiftLeft.hShiftLeft d (16 : UInt32)).toUInt64 ||| (HShiftLeft.hShiftLeft r (24 : UInt32)).toUInt64 = packLo 2 11 d.toUInt8 r.toUInt8 0 0 := ext64 fun i hi => by
  have hF : ∀ k : Fin 64, (0x0B02 : UInt64).toBitVec.getLsbD k.val = if k.val < 8 then (2 : UInt8).toBitVec.getLsbD k.val else if k.val < 16 then (11 : UInt8).toBitVec.getLsbD (k.val - 8) else false := by decide
  rw [or64, or64, hF ⟨i, hi⟩, pack_bit _ _ _ _ _ _ _ hi, to64, to64]
  by_cases h32 : i < 32
  · rw [shl32 _ _ (by decide) _ h32, shl32 _ _ (by decide) _ h32, show (16 : UInt32).toNat = 16 from rfl, show (24 : UInt32).toNat = 24 from rfl]
    by_cases h8 : i < 8
    · simp [h8, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega]
    · by_cases h16 : i < 16
      · simp [h8, h16, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega]
      · by_cases h24 : i < 24
        · rw [b32to8 d (i - 16) (by omega)]; simp [h8, h16, h24, h32, show 16 ≤ i by omega, show ¬ (24 ≤ i) by omega]
        · rw [b32to8 r (i - 24) (by omega), small8 hd (i - 16) (by omega)]; simp [h8, h16, h24, h32, show 24 ≤ i by omega]
  · simp [h32, show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show ¬ (i < 24) by omega]

/-- An access to the frame: tag, width, register, offset. -/
theorem frame_word {t w r off : UInt32} (ht : t.toNat < 32) (hw : w < 16) (hr : r < 16) :
    t.toUInt64 ||| (HShiftLeft.hShiftLeft w (8 : UInt32) ||| HShiftLeft.hShiftLeft r (16 : UInt32)).toUInt64 ||| HShiftLeft.hShiftLeft (off &&& 0xFFFF).toUInt64 (32 : UInt64) =
      packLo t.toUInt8 w.toUInt8 r.toUInt8 0 off.toUInt16 0 := ext64 fun i hi => by
  rw [or64, or64, pack_bit _ _ _ _ _ _ _ hi, to64, to64, shl64 _ _ (by decide) _ hi, to64, and_ffff, show (32 : UInt64).toNat = 32 from rfl]
  have ht0 := high_zero t 5 ht
  by_cases h32 : i < 32
  · rw [or32, shl32 _ _ (by decide) _ h32, shl32 _ _ (by decide) _ h32, show (16 : UInt32).toNat = 16 from rfl, show (8 : UInt32).toNat = 8 from rfl]
    by_cases h8 : i < 8
    · rw [b32to8 t i (by omega)]; simp [h8, h32, show ¬ (16 ≤ i) by omega, show ¬ (8 ≤ i) by omega, show ¬ (32 ≤ i) by omega]
    · rw [ht0 i (by omega)]
      by_cases h16 : i < 16
      · rw [b32to8 w (i - 8) (by omega)]; simp [h8, h16, h32, show ¬ (16 ≤ i) by omega, show 8 ≤ i by omega, show ¬ (32 ≤ i) by omega]
      · rw [small8 hw (i - 8) (by omega)]
        by_cases h24 : i < 24
        · rw [b32to8 r (i - 16) (by omega)]; simp [h8, h16, h24, h32, show 16 ≤ i by omega, show ¬ (32 ≤ i) by omega]
        · rw [small8 hr (i - 16) (by omega)]; simp [h8, h16, h24, h32, show ¬ (32 ≤ i) by omega]
  · by_cases h48 : i < 48
    · rw [b32to16 _ _ (by omega)]
      simp [h32, h48, show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show ¬ (i < 24) by omega, show 32 ≤ i by omega, show i - 32 < 32 by omega, show i - 32 < 16 by omega]
    · simp [h32, h48, show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show ¬ (i < 24) by omega, show ¬ (i - 32 < 16) by omega]

theorem small_shift {ws v : UInt32} (hs : ws < 2) (hv : v < 4) : ∀ i, (HShiftLeft.hShiftLeft (ws ||| HShiftLeft.hShiftLeft v (1 : UInt32)) (8 : UInt32)).toBitVec.getLsbD i =
    (decide (8 ≤ i ∧ i < 16) && ((ws.toUInt8 &&& (1 : UInt8)) ||| (v.toUInt8 <<< (1 : UInt8))).toBitVec.getLsbD (i - 8)) := by
  have h : ∀ (a : Fin 2) (b : Fin 4) (i : Fin 32), (HShiftLeft.hShiftLeft (a.val.toUInt32 ||| HShiftLeft.hShiftLeft b.val.toUInt32 (1 : UInt32)) (8 : UInt32)).toBitVec.getLsbD i.val =
    (decide (8 ≤ i.val ∧ i.val < 16) && ((a.val.toUInt32.toUInt8 &&& (1 : UInt8)) ||| (b.val.toUInt32.toUInt8 <<< (1 : UInt8))).toBitVec.getLsbD (i.val - 8)) := by decide
  intro i
  by_cases hi : i < 32
  · have := h ⟨ws.toNat, UInt32.lt_iff_toNat_lt.mp hs⟩ ⟨v.toNat, UInt32.lt_iff_toNat_lt.mp hv⟩ ⟨i, hi⟩
    simp only [u32_ofNat] at this; exact this
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp; omega

/-- An access through a window: the tag goes up by 18, window and width share a byte, the distance sits on top. -/
theorem window_word (b0 b1 b2 b3 : UInt8) (a b : UInt16) {ws delta : UInt32} (h0 : b0 < 32) (h1 : b1 < 4) (hs : ws < 2) (hd : delta.toNat < 2 ^ 16) :
    (packLo b0 b1 b2 b3 a b &&& 0x0000FFFFFFFF0000) ||| (tagOf (packLo b0 b1 b2 b3 a b) + 18).toUInt64 |||
      (HShiftLeft.hShiftLeft (ws ||| HShiftLeft.hShiftLeft (opOf (packLo b0 b1 b2 b3 a b)) (1 : UInt32)) (8 : UInt32)).toUInt64 ||| HShiftLeft.hShiftLeft delta.toUInt64 (48 : UInt64) =
      packLo (b0 + 18) ((ws.toUInt8 &&& (1 : UInt8)) ||| (b1 <<< (1 : UInt8))) b2 b3 a delta.toUInt16 := ext64 fun i hi => by
  have hF : ∀ k : Fin 64, (0x0000FFFFFFFF0000 : UInt64).toBitVec.getLsbD k.val = decide (16 ≤ k.val ∧ k.val < 48) := by decide
  have h0' : b0.toNat < 32 := UInt8.lt_iff_toNat_lt.mp h0
  have ht : (b0.toUInt32 + 18).toUInt8 = b0 + 18 := by
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt32.toNat_add, UInt8.toNat_toUInt32, UInt8.toNat_add]
    show (b0.toNat + 18) % 2 ^ 32 % 2 ^ 8 = (b0.toNat + 18) % 2 ^ 8; omega
  have ht0 := high_zero (b0.toUInt32 + 18) 8 (by rw [UInt32.toNat_add, UInt8.toNat_toUInt32]; show (b0.toNat + 18) % 2 ^ 32 < 256; omega)
  have hv : b1.toUInt32 < 4 := by rw [UInt32.lt_iff_toNat_lt, UInt8.toNat_toUInt32]; exact UInt8.lt_iff_toNat_lt.mp h1
  have hd0 := high_zero delta 16 hd
  rw [tag_pack, op_pack, or64, or64, or64, and64, hF ⟨i, hi⟩, to64, to64, small_shift hs hv, shl64 _ _ (by decide) _ hi, to64, pack_bit _ _ _ _ _ _ _ hi, pack_bit _ _ _ _ _ _ _ hi,
    show (48 : UInt64).toNat = 48 from rfl, ← ht, UInt8.toUInt8_toUInt32]
  by_cases h8 : i < 8
  · rw [b32to8 _ _ h8]; simp [h8, show i < 32 by omega, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (48 ≤ i) by omega]
  · rw [ht0 i (by omega)]
    by_cases h16 : i < 16
    · simp [h8, h16, show i < 32 by omega, show 8 ≤ i by omega, show ¬ (16 ≤ i) by omega, show ¬ (48 ≤ i) by omega]
    · by_cases h48 : i < 48
      · simp [h8, h16, h48, show 16 ≤ i by omega, show ¬ (48 ≤ i) by omega]
      · rw [b32to16 _ _ (by omega)]
        simp [h8, h16, h48, show ¬ (i < 24) by omega, show ¬ (i < 32) by omega, show 48 ≤ i by omega, show i - 48 < 32 by omega]

end Trjitt.Ir.FlatOptimizer.Fwd
