import Trjitt.Ir.QuickFrontWord
import Trjitt.Ir.QuickFrontStep3

/-! # An access in `lower`, and in main's fold and frame lowering -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

/-- What `lower` writes for an access, and whether it notes it as one that may use a window. -/
def accWord (ver : Version) (cf m : UInt64) (t : ByteArray) (opc d s : UInt8) (off : UInt16) : UInt64 × Bool :=
  let kind := kindE ver opc
  let head := headE ver opc
  let width := ((entryOf ver opc ▷ 8).toUInt8).toUInt32
  let b := if kind == 0 then s else d
  let o := if kind == 0 then d else if kind == 1 then s else 0
  if bit m b.toUInt64 then
    let lo :=
      let x := r32 t (b.toUInt32 ◁ 2) + signed off
      let other := if kind == 0 then dstIn o else srcIn o
      if x + 0x8000 < 0x10000 then
        if framed cf x width then (head + 14) ||| dstIn o ||| offIn x.toUInt16
        else head ||| other ||| (if kind == 0 then srcIn 10 else dstIn 10) ||| offIn x.toUInt16 ||| ((cf &&& 0x10000) ◁ 32)
      else head ||| other ||| (if kind == 0 then srcIn b else dstIn b) ||| offIn off ||| 0x1000000000000
    (lo &&& 0xFFFFFFFFFFFF, lo ▷ 48 != 0)
  else if b == 10 && framed cf (signed off) width then ((head + 14) ||| dstIn o ||| offIn off, false)
  else (head ||| dstIn d ||| srcIn (if kind == 2 then 0 else s) ||| offIn off, b < 10 || cf &&& 0x10000 != 0)

theorem low48 (b0 b1 b2 b3 : UInt8) (a b : UInt16) :
    IrOpView.packLo b0 b1 b2 b3 a b &&& 0xFFFFFFFFFFFF = IrOpView.packLo b0 b1 b2 b3 a 0 ∧ (IrOpView.packLo b0 b1 b2 b3 a b ▷ 48 != 0) = (b != 0) := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt; have h4 := a.toNat_lt; have h5 := b.toNat_lt
  constructor
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, show (0xFFFFFFFFFFFF : UInt64).toNat = 2 ^ 48 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, packLo_nat, packLo_nat,
      show (0 : UInt16).toNat = 0 from rfl]
    omega
  · have : (IrOpView.packLo b0 b1 b2 b3 a b ▷ 48).toNat = b.toNat := by
      show (IrOpView.packLo b0 b1 b2 b3 a b >>> 48).toNat = _
      rw [UInt64.toNat_shiftRight, show (48 : UInt64).toNat % 64 = 48 from rfl, Nat.shiftRight_eq_div_pow, packLo_nat]; omega
    rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, Decidable.not_iff_not]
    constructor
    · intro h; apply UInt16.toNat_inj.mp; rw [← this, h]; rfl
    · rintro rfl; exact UInt64.toNat_inj.mp this

theorem pack_top (b0 b1 b2 b3 : UInt8) (a : UInt16) (b : UInt16) (x : UInt64) (hx : x = b.toUInt64 <<< 48) :
    IrOpView.packLo b0 b1 b2 b3 a 0 ||| x = IrOpView.packLo b0 b1 b2 b3 a b := by
  subst hx; unfold IrOpView.packLo; rw [show (0 : UInt16).toUInt64 <<< 48 = 0 by decide, or0]

/-- The head of a frame access. -/
theorem head14 (ver : Version) (opc : UInt8) (hk : kindE ver opc < 3) (he : entryOf ver opc ≠ 0) (o : UInt8) (x : UInt16) :
    ((headE ver opc + 14) ||| dstIn o ||| offIn x) = IrOpView.packLo (kindE ver opc + 21) (subE ver opc) o 0 x 0 := by
  have K := kindOk ver opc
  obtain ⟨ht, hs, -⟩ := K.acc hk he
  have hs := UInt8.lt_iff_toNat_lt.mp hs
  have hk := UInt8.lt_iff_toNat_lt.mp hk
  have : headE ver opc + 14 = (kindE ver opc + 21).toUInt64 ||| ((subE ver opc).toUInt64 ◁ 8) := by
    have e : ∀ a b : UInt8, (a.toUInt64 ||| (b.toUInt64 ◁ 8)) = IrOpView.packLo a b 0 0 0 0 := fun a b => by
      rw [← pack_fields, dst0, src0, off0, or0, or0, or0]
    rw [K.head, ht, e, e]
    apply UInt64.toNat_inj.mp
    have k3 : (3 : UInt8).toNat = 3 := rfl
    have k4 : (4 : UInt8).toNat = 4 := rfl
    rw [UInt64.toNat_add, packLo_nat, packLo_nat, UInt8.toNat_add, UInt8.toNat_add]
    simp only [show (0 : UInt8).toNat = 0 from rfl, show (0 : UInt16).toNat = 0 from rfl, show (14 : UInt64).toNat = 14 from rfl,
      show (21 : UInt8).toNat = 21 from rfl, show (7 : UInt8).toNat = 7 from rfl]
    omega
  rw [this, ← pack_fields, src0, or0]

theorem fr_acc (ver : Version) (cfg : AgaveConfig) {k : UInt8} (hk : k < 3) (w d s : UInt8) (x : UInt16) :
    fr ver cfg (IrOpView.packLo (k + 7) w d s x 0) =
      if (if k == 0 then s else d) = 10 ∧ FusedPipeline.frameMin ver cfg ≤ Int16.ofUInt16 x ∧ Int16.ofUInt16 x ≤ FusedPipeline.negWidth w then
        IrOpView.packLo (k + 21) w (if k == 0 then d else if k == 1 then s else 0) 0 x 0
      else IrOpView.packLo (k + 7) w d s x 0 := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := u8_all (P := fun k => k < 3 → k = 0 ∨ k = 1 ∨ k = 2) (by decide +kernel) k hk
  unfold fr FusedPipeline.fusedOff
  simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, IrOpView.byte3_packLo, IrOpView.half2_packLo]
  rcases hk' with rfl | rfl | rfl <;> rfl

theorem cand_pack (win10 : Bool) {k : UInt8} (hk : k < 3) (w d s : UInt8) (x : UInt16) :
    isCand win10 (IrOpView.packLo (k + 7) w d s x 0) = ((if k == 0 then s else d) < 10 || win10) := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := u8_all (P := fun k => k < 3 → k = 0 ∨ k = 1 ∨ k = 2) (by decide +kernel) k hk
  unfold isCand evOf
  simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, IrOpView.byte3_packLo, IrOpView.half2_packLo]
  rcases hk' with rfl | rfl | rfl
  · simp only [show (0 : UInt8) + 7 - 7 < 3 by decide, show ((0 : UInt8) + 7 == 7) = true by decide, show ((0 : UInt8) == 0) = true by decide, ↓reduceIte]
    cases h : (decide (s < 10) || win10) <;> simp
  · simp only [show (1 : UInt8) + 7 - 7 < 3 by decide, show ((1 : UInt8) + 7 == 7) = false by decide, show ((1 : UInt8) == 0) = false by decide, ↓reduceIte,
      Bool.false_eq_true]
    cases h : (decide (d < 10) || win10) <;> simp
  · simp only [show (2 : UInt8) + 7 - 7 < 3 by decide, show ((2 : UInt8) + 7 == 7) = false by decide, show ((2 : UInt8) == 0) = false by decide, ↓reduceIte,
      Bool.false_eq_true]
    cases h : (decide (d < 10) || win10) <;> simp

theorem cand_frame (win10 : Bool) {k : UInt8} (hk : k < 3) (w d s : UInt8) (x : UInt16) : isCand win10 (IrOpView.packLo (k + 21) w d s x 0) = false := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := u8_all (P := fun k => k < 3 → k = 0 ∨ k = 1 ∨ k = 2) (by decide +kernel) k hk
  unfold isCand evOf
  simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, IrOpView.byte3_packLo, IrOpView.half2_packLo]
  rcases hk' with rfl | rfl | rfl <;> rfl

/-- The signed offset of a sum that the offset can hold. -/
theorem signed_trunc {x : UInt32} (h : x + 0x8000 < 0x10000) : signed x.toUInt16 = x := by
  have h1 := UInt32.lt_iff_toNat_lt.mp h
  rw [UInt32.toNat_add, show (0x8000 : UInt32).toNat = 32768 from rfl, show (0x10000 : UInt32).toNat = 65536 from rfl] at h1
  have h2 := signed_toNat x.toUInt16
  have h3 := s16 x.toUInt16
  rw [UInt32.toNat_toUInt16] at h3
  have := x.toNat_lt
  apply UInt32.toNat_inj.mp
  split at h3 <;> omega

/-- `lower` writes the access as main's fold and frame lowering leave it, and notes it if main's runs would take it. `w` is the word behind the fold. -/
theorem acc_eq (ver : Version) (cfg : AgaveConfig) (hcr : Bool) (m : UInt64) (t : ByteArray) {opc d s : UInt8} (off : UInt16)
    (hk : kindE ver opc < 3) (he : entryOf ver opc ≠ 0) (hm : bit m 10 = false) (hd : d ≤ 10) (hs : s ≤ 10) (h2 : kindE ver opc = 2 → True) :
    let k := kindE ver opc
    let b := if k == 0 then s else d
    let s' := if k == 2 then 0 else s
    let w := if Through m t b off then IrOpView.packLo (k + 7) (subE ver opc) (if k == 0 then d else 10) (if k == 0 then 10 else s') (farOff t b off) 0
      else IrOpView.packLo (k + 7) (subE ver opc) d s' off 0
    accWord ver (configOf ver cfg hcr) m t opc d s off = (fr ver cfg w, isCand (!cfg.enableStackFrameGaps) (fr ver cfg w)) := by
  intro k b s' w
  have K := kindOk ver opc
  obtain ⟨ht, hsub, hwd⟩ := K.acc hk he
  have hwin : (configOf ver cfg hcr &&& 0x10000 != 0) = !cfg.enableStackFrameGaps := by rw [cf_win]; cases cfg.enableStackFrameGaps <;> rfl
  have hwin2 : (configOf ver cfg hcr &&& 0x10000) ◁ 32 = (if cfg.enableStackFrameGaps then (0 : UInt16) else 1).toUInt64 <<< 48 := by
    rw [cf_win]; cases cfg.enableStackFrameGaps <;> decide
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := u8_all (P := fun k => k < 3 → k = 0 ∨ k = 1 ∨ k = 2) (by decide +kernel) k hk
  have hb10 : b ≤ 10 := by show (if k == 0 then s else d) ≤ 10; split <;> assumption
  have hb : ¬ b < 10 → b = 10 := fun h => UInt8.toNat_inj.mp (by
    have h1 := UInt8.le_iff_toNat_le.mp hb10
    have h2 := mt UInt8.lt_iff_toNat_lt.mpr h
    have e : (10 : UInt8).toNat = 10 := rfl
    omega)
  -- the words with two registers, whatever the kind
  have hword : ∀ (o r : UInt8) (x : UInt16), o = (if k == 0 then d else if k == 1 then s else 0) →
      (headE ver opc ||| (if k == 0 then dstIn o else srcIn o) ||| (if k == 0 then srcIn r else dstIn r) ||| offIn x) =
        IrOpView.packLo (k + 7) (subE ver opc) (if k == 0 then d else r) (if k == 0 then r else s') x 0 := by
    intro o r x ho
    subst ho
    rw [← ht, ← head_fields]
    rcases hk' with h | h | h <;> simp only [s', h]
    · rfl
    · show headE ver opc ||| srcIn s ||| dstIn r ||| offIn x = headE ver opc ||| dstIn r ||| srcIn s ||| offIn x
      rw [UInt64.or_assoc (headE ver opc), UInt64.or_comm (srcIn s), ← UInt64.or_assoc]
    · show headE ver opc ||| srcIn 0 ||| dstIn r ||| offIn x = headE ver opc ||| dstIn r ||| srcIn 0 ||| offIn x
      rw [src0, or0, or0]
  have hself : (if k == 0 then d else b) = d ∧ (if k == 0 then b else s') = s' := by
    rcases hk' with h | h | h <;> simp only [b, s', h] <;> exact ⟨rfl, rfl⟩
  have hbase : ∀ x y z : UInt8, (if k == 0 then (if k == 0 then x else y) else (if k == 0 then z else x)) = x := by intro x y z; cases (k == 0) <;> rfl
  have hreg : ∀ x y : UInt8, (if k == 0 then (if k == 0 then d else x) else if k == 1 then (if k == 0 then y else s') else 0) = (if k == 0 then d else if k == 1 then s else 0) := by
    intro x y; rcases hk' with h | h | h <;> simp only [s', h] <;> rfl
  have hreg' : (if k == 0 then d else if k == 1 then s' else 0) = (if k == 0 then d else if k == 1 then s else 0) := by
    rcases hk' with h | h | h <;> simp only [s', h] <;> rfl
  have hbd : (if k == 0 then s' else d) = b := by rcases hk' with h | h | h <;> simp only [b, s', h] <;> rfl
  unfold accWord
  dsimp only
  rw [hwd]
  show (if bit m b.toUInt64 = true then _ else _) = _
  by_cases hbit : bit m b.toUInt64 = true
  · have hblt : b < 10 := Classical.byContradiction fun h => by rw [hb h] at hbit; exact Bool.false_ne_true (hm.symm.trans hbit)
    rw [ite_eq_left hbit]
    by_cases hx : r32 t (b.toUInt32 ◁ 2) + signed off + 0x8000 < 0x10000
    · have hT : Through m t b off := ⟨hblt, hbit, hx⟩
      have hw : w = IrOpView.packLo (k + 7) (subE ver opc) (if k == 0 then d else 10) (if k == 0 then 10 else s') (farOff t b off) 0 := ite_eq_left hT
      have hf := framed_eq ver cfg hcr (farOff t b off) hsub
      rw [show signed (farOff t b off) = r32 t (b.toUInt32 ◁ 2) + signed off from signed_trunc hx] at hf
      rw [hw, fr_acc ver cfg hk, hbase, hreg]
      show (let lo := if r32 t (b.toUInt32 ◁ 2) + signed off + 0x8000 < 0x10000 then _ else _; (lo &&& 0xFFFFFFFFFFFF, lo ▷ 48 != 0)) = _
      rw [ite_eq_left hx, hf]
      by_cases hin : FusedPipeline.frameMin ver cfg ≤ Int16.ofUInt16 (farOff t b off) ∧ Int16.ofUInt16 (farOff t b off) ≤ FusedPipeline.negWidth (subE ver opc)
      · rw [ite_eq_left (decide_eq_true hin), ite_eq_left (show (10 : UInt8) = 10 ∧ FusedPipeline.frameMin ver cfg ≤ Int16.ofUInt16 (farOff t b off) ∧ Int16.ofUInt16 (farOff t b off) ≤ FusedPipeline.negWidth (subE ver opc) from ⟨rfl, hin⟩), cand_frame _ hk]
        dsimp only
        rw [head14 ver opc hk he, (low48 _ _ _ _ _ _).1, (low48 _ _ _ _ _ _).2]
        rfl
      · rw [ite_eq_right (fun h => hin (of_decide_eq_true h)), ite_eq_right (show ¬ ((10 : UInt8) = 10 ∧ FusedPipeline.frameMin ver cfg ≤ Int16.ofUInt16 (farOff t b off) ∧ Int16.ofUInt16 (farOff t b off) ≤ FusedPipeline.negWidth (subE ver opc)) from fun h => hin h.2), cand_pack _ hk, hbase]
        dsimp only
        rw [hword _ _ _ rfl, pack_top _ _ _ _ _ _ _ hwin2, (low48 _ _ _ _ _ _).1, (low48 _ _ _ _ _ _).2]
        cases cfg.enableStackFrameGaps <;> rfl
    · have hT : ¬ Through m t b off := fun h => hx h.2.2
      have hw : w = IrOpView.packLo (k + 7) (subE ver opc) d s' off 0 := ite_eq_right hT
      rw [hw, fr_acc ver cfg hk, hbd]
      have hne : ¬ b = 10 := fun h => absurd (h ▸ hblt) (by decide)
      rw [ite_eq_right (show ¬ (b = 10 ∧ FusedPipeline.frameMin ver cfg ≤ Int16.ofUInt16 off ∧ Int16.ofUInt16 off ≤ FusedPipeline.negWidth (subE ver opc)) from fun h => hne h.1), cand_pack _ hk, hbd]
      show (let lo := if r32 t (b.toUInt32 ◁ 2) + signed off + 0x8000 < 0x10000 then _ else _; (lo &&& 0xFFFFFFFFFFFF, lo ▷ 48 != 0)) = _
      rw [ite_eq_right hx]
      dsimp only
      rw [hword _ _ _ rfl, hself.1, hself.2, pack_top _ _ _ _ _ 1 _ (by decide), (low48 _ _ _ _ _ _).1, (low48 _ _ _ _ _ _).2, decide_eq_true hblt]
      rfl
  · rw [ite_eq_right hbit]
    have hT : ¬ Through m t b off := fun h => hbit h.2.1
    have hw : w = IrOpView.packLo (k + 7) (subE ver opc) d s' off 0 := ite_eq_right hT
    rw [hw, fr_acc ver cfg hk, hbd, hreg']
    show (if (b == 10 && framed _ _ _) = true then _ else _) = _
    rw [framed_eq ver cfg hcr off hsub]
    by_cases hin : b = 10 ∧ FusedPipeline.frameMin ver cfg ≤ Int16.ofUInt16 off ∧ Int16.ofUInt16 off ≤ FusedPipeline.negWidth (subE ver opc)
    · rw [ite_eq_left (by rw [beq_iff_eq.mpr hin.1, decide_eq_true hin.2]; rfl), ite_eq_left hin, cand_frame _ hk, head14 ver opc hk he]
    · rw [ite_eq_right (fun h => hin (by simpa using h)), ite_eq_right hin, cand_pack _ hk, hbd, head_fields, ht]
      show (_, (decide (b < 10) || (configOf ver cfg hcr &&& 0x10000 != 0))) = _
      rw [hwin]

end Trjitt.Ir.QuickFront.Fuse
